// Apple M4 Metal GPU Differential Oracle Runner for `met4L` DeepSeek-V2-Lite Decode Verification
//
// Reads 16-integer vectors from stdin:
//   c0 c1 c2 c3 x0 x1 x2 x3 scale bias row cols lane o blk cached_len
// Dispatches a real Metal compute kernel on the Apple M4 GPU using the EXACT bitmask,
// factored dequant-dot, 64-group index, blocked row, and split-KV formulas from `kernels/dsv2.metal`,
// and prints `[ u, dot, grp, wrow, t0, t1 ]` per vector for `rattle-gate oracle`.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct OracleInput {
    uint32_t c0, c1, c2, c3;
    uint32_t x0, x1, x2, x3;
    uint32_t scale, bias;
    uint32_t row, cols, lane;
    uint32_t o, blk, cached_len;
};

struct OracleOutput {
    uint32_t packed_u16;
    uint32_t dot_val;
    uint32_t group_id;
    uint32_t weight_row;
    uint32_t slice_t0;
    uint32_t slice_t1;
};

static const char *kMetalSource = R"METAL(
#include <metal_stdlib>
using namespace metal;

struct OracleInput {
    uint c0, c1, c2, c3;
    uint x0, x1, x2, x3;
    uint scale, bias;
    uint row, cols, lane;
    uint o, blk, cached_len;
};

struct OracleOutput {
    uint packed_u16;
    uint dot_val;
    uint group_id;
    uint weight_row;
    uint slice_t0;
    uint slice_t1;
};

kernel void dsv2_oracle_verify(const device OracleInput *in [[buffer(0)]],
                               device OracleOutput *out [[buffer(1)]],
                               constant uint &n_vecs [[buffer(2)]],
                               uint gid [[thread_position_in_grid]]) {
    if (gid >= n_vecs) return;
    OracleInput v = in[gid];

    // 1. Pack 4 Q4 nibbles into one ushort (`kernels/dsv2.metal:17-19, 98`)
    ushort u = ushort((v.c0 & 0xfu) | ((v.c1 & 0xfu) << 4) | ((v.c2 & 0xfu) << 8) | ((v.c3 & 0xfu) << 12));

    // 2. Exact `dsv2_q4_mv` in-place masked nibble pre-scaled dot product (`kernels/dsv2.metal:90-105`)
    ulong xs = ulong(v.x0) + ulong(v.x1) + ulong(v.x2) + ulong(v.x3);
    ulong xp0 = 4096ul * ulong(v.x0);
    ulong xp1 = 256ul * ulong(v.x1);
    ulong xp2 = 16ul * ulong(v.x2);
    ulong xp3 = ulong(v.x3);
    ulong d_scaled = xp0 * ulong(u & 0x000fu)
                   + xp1 * ulong(u & 0x00f0u)
                   + xp2 * ulong(u & 0x0f00u)
                   + xp3 * ulong(u & 0xf000u);
    ulong dot = (ulong(v.scale) * d_scaled + 4096ul * ulong(v.bias) * xs) / 4096ul;

    // 3. 64-element Q4 group index at end of lane's 16-element load (`j = 15`, `kernels/dsv2.metal:97, 105`)
    ulong e_end = ulong(v.row) * ulong(v.cols) + ulong(v.lane) * 16ul + 15ul;
    uint grp = uint(e_end / 64ul);

    // 4. Blocked weight row (`blk_rows = 2 * blk, blk_off = 16`, `kernels/dsv2.metal:23, 36-37, 126`)
    uint b = v.o / v.blk;
    uint wrow = b * (v.blk * 2u) + 16u + (v.o % v.blk);

    // 5. `dsv2_mla_attn` Split-KV slice bounds (`splits = 4, s = lane % 4`, `kernels/dsv2.metal:376-377`)
    uint splits = 4u;
    uint s = v.lane % 4u;
    uint P = v.cached_len;
    uint chunk = (P + splits - 1u) / splits;
    uint t0 = min(P, s * chunk);
    uint t1 = min(P, t0 + chunk);

    out[gid] = OracleOutput{ uint(u), uint(dot), grp, wrow, t0, t1 };
}
)METAL";

int main() {
    @autoreleasepool {
        std::vector<OracleInput> inputs;
        std::string line;
        while (std::getline(std::cin, line)) {
            std::istringstream iss(line);
            OracleInput in{};
            if (!(iss >> in.c0 >> in.c1 >> in.c2 >> in.c3
                      >> in.x0 >> in.x1 >> in.x2 >> in.x3
                      >> in.scale >> in.bias
                      >> in.row >> in.cols >> in.lane
                      >> in.o >> in.blk >> in.cached_len)) {
                continue;
            }
            inputs.push_back(in);
        }
        if (inputs.empty()) {
            return 0;
        }

        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) {
            std::cerr << "m4_metal_oracle: MTLCreateSystemDefaultDevice() returned nil\n";
            return 2;
        }
        NSError *err = nil;
        NSString *src = [NSString stringWithUTF8String:kMetalSource];
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) {
            std::cerr << "m4_metal_oracle: shader compile error: "
                      << [[err localizedDescription] UTF8String] << "\n";
            return 2;
        }
        id<MTLFunction> fn = [lib newFunctionWithName:@"dsv2_oracle_verify"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) {
            std::cerr << "m4_metal_oracle: pipeline error: "
                      << [[err localizedDescription] UTF8String] << "\n";
            return 2;
        }

        uint32_t n = static_cast<uint32_t>(inputs.size());
        id<MTLBuffer> inBuf = [dev newBufferWithBytes:inputs.data()
                                               length:inputs.size() * sizeof(OracleInput)
                                              options:MTLResourceStorageModeShared];
        id<MTLBuffer> outBuf = [dev newBufferWithLength:inputs.size() * sizeof(OracleOutput)
                                                options:MTLResourceStorageModeShared];

        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:inBuf offset:0 atIndex:0];
        [enc setBuffer:outBuf offset:0 atIndex:1];
        [enc setBytes:&n length:sizeof(n) atIndex:2];
        NSUInteger tgSize = std::min<NSUInteger>(64, pso.maxTotalThreadsPerThreadgroup);
        [enc dispatchThreads:MTLSizeMake(n, 1, 1) threadsPerThreadgroup:MTLSizeMake(tgSize, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        if (cb.status != MTLCommandBufferStatusCompleted) {
            std::cerr << "m4_metal_oracle: GPU command buffer failed\n";
            return 2;
        }

        const auto *outs = static_cast<const OracleOutput *>([outBuf contents]);
        for (uint32_t i = 0; i < n; i++) {
            const auto &o = outs[i];
            std::cout << "[" << o.packed_u16 << "," << o.dot_val << "," << o.group_id
                      << "," << o.weight_row << "," << o.slice_t0 << "," << o.slice_t1 << "]\n";
        }
    }
    return 0;
}
