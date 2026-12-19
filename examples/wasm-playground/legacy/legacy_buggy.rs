// Handwritten legacy Rust implementation with a subtle `u8 as i32` zero-extension bug
// (`w[i] as i32` instead of `w[i] as i8 as i32`).
pub type Word = u32;

pub fn crc32_ieee_fast(bytes: &[u8], n: Word) -> Word {
    let lim = (n as usize).min(bytes.len());
    let mut crc: u32 = 0xFFFF_FFFF;
    for &b in &bytes[..lim] {
        crc ^= b as u32;
        for _ in 0..8 {
            crc = if (crc & 1) != 0 {
                (crc >> 1) ^ 0xEDB8_8320
            } else {
                crc >> 1
            };
        }
    }
    crc ^ 0xFFFF_FFFF
}

pub fn xor_stream_bytes(pt: &[u8], ks: &[u8], n: Word, out: &mut [u8]) -> Word {
    let lim = (n as usize).min(pt.len()).min(ks.len());
    let wlim = lim.min(out.len());
    for i in 0..wlim {
        out[i] = pt[i] ^ ks[i];
    }
    lim as Word
}

pub fn int8_dot_i32(w: &[u8], x: &[u8], n: Word) -> Word {
    let lim = (n as usize).min(w.len()).min(x.len());
    let mut acc: i32 = 0;
    for i in 0..lim {
        // BUG: `u8 as i32` zero-extends `[128..=255]` instead of `w[i] as i8 as i32`!
        acc = acc.wrapping_add((w[i] as i32).wrapping_mul(x[i] as i32));
    }
    acc as Word
}
