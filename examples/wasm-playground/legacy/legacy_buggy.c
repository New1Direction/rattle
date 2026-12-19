// Handwritten legacy C11 implementation with a subtle signed INT8 zero-extension bug:
//   - Positive weights/activations `0..127` pass all naive unit tests (`[1, 2] · [3, 4] == 11`).
//   - Negative two's-complement INT8 bytes `>= 128` (e.g. `255 == -1`) are zero-extended as
//     `+255` instead of sign-extended `(int32_t)(int8_t)w[i] == -1`!
#include <stdint.h>

uint32_t crc32_ieee_fast(const uint8_t *bytes, uint32_t bytes_len, uint32_t n) {
    uint32_t lim = n < bytes_len ? n : bytes_len;
    uint32_t crc = 0xFFFFFFFFU;
    for (uint32_t i = 0; i < lim; i++) {
        crc ^= (uint32_t)bytes[i];
        for (int b = 0; b < 8; b++) {
            crc = (crc & 1U) ? ((crc >> 1) ^ 0xEDB88320U) : (crc >> 1);
        }
    }
    return crc ^ 0xFFFFFFFFU;
}

uint32_t xor_stream_bytes(
    const uint8_t *pt,
    uint32_t pt_len,
    const uint8_t *ks,
    uint32_t ks_len,
    uint32_t n,
    uint8_t *out,
    uint32_t out_cap
) {
    uint32_t lim = pt_len < ks_len ? pt_len : ks_len;
    if (n < lim) lim = n;
    uint32_t wlim = lim < out_cap ? lim : out_cap;
    for (uint32_t i = 0; i < wlim; i++) {
        out[i] = (uint8_t)(pt[i] ^ ks[i]);
    }
    return lim;
}

uint32_t int8_dot_i32(
    const uint8_t *w,
    uint32_t w_len,
    const uint8_t *x,
    uint32_t x_len,
    uint32_t n
) {
    uint32_t lim = w_len < x_len ? w_len : x_len;
    if (n < lim) lim = n;
    uint32_t acc = 0;
    for (uint32_t i = 0; i < lim; i++) {
        // BUG: forgot `(int32_t)(int8_t)` before multiplying quantized INT8 bytes!
        acc += (uint32_t)w[i] * (uint32_t)x[i];
    }
    return acc;
}
