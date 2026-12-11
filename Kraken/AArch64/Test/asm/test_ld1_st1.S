// Allocate 128-byte stack buffer (16-byte aligned) and initialize via arithmetic offsets
sub sp, sp, #128
str x0, [sp, #8*0]
str x1, [sp, #8*1]
str x2, [sp, #8*(0+2)]
str x3, [sp, #8*(1+2)]
stp x4, x5, [sp, #16+16]
stp x6, x7, [sp, #32+16]
stp x8, x9, [sp, #48+16]
stp x10, x11, [sp, #64+16]

// Load 4x128-bit registers with immediate post-index
mov x12, sp
ld1 {v25.2d, v26.2d, v27.2d, v28.2d}, [x12], #64

// Load 2x128-bit registers with register post-index
mov x13, #32
ld1 {v29.2d, v30.2d}, [x12], x13

// Load 1x128-bit register with no writeback, and wrap-around 3-reg 64-bit load (zeros high 64 bits)
movi v31.16b, #0xff
movi v0.16b, #0xff
movi v1.16b, #0xff
ld1 {v24.16b}, [x12]
ld1 {v31.8b, v0.8b, v1.8b}, [sp], #24

// Store back with 4-reg post-index, 2-reg no-writeback, and 2-reg wrap-around register post-index
sub sp, sp, #24
mov x14, sp
st1 {v25.2d, v26.2d, v27.2d, v28.2d}, [x14], #64
st1 {v29.2d, v30.2d}, [x14]
st1 {v31.1d, v0.1d}, [x14], x13

// Read back into GPRs to verify memory contents too
ldp x15, x16, [sp, #0]
ldp x17, x18, [sp, #64]
add sp, sp, #128
