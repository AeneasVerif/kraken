// Seed v0..v7 with non-zero bits to verify 64-bit arrangements zero the upper 64 bits.
movi v0.16b, #0xff
movi v1.16b, #0xff
movi v2.16b, #0xff
movi v3.16b, #0xff

// 8-bit lanes (64-bit and 128-bit)
movi v0.8b, #0x5a
movi v4.16b, #0xa5
movi v5.16b, #0

// 16-bit lanes with optional lsl #8
movi v1.4h, #0x12
movi v2.4h, #0x34, lsl #8
movi v6.8h, #0x56, lsl #0
movi v7.8h, #0x78, lsl #8

// 32-bit lanes with lsl #0, #8, #16, #24
movi v3.2s, #0x11, lsl #8
movi v8.2s, #0x22, lsl #24
movi v9.4s, #0x33
movi v10.4s, #0x44, lsl #16
movi v11.4s, #0x55, lsl #24

// 64-bit lanes (byte mask)
movi v12.2d, #0
movi v13.2d, #0x00ff00ff00ff00ff
movi v14.2d, #0xff000000000000ff
movi v15.2d, #0xffffffffffffffff
