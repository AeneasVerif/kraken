// Pre-fill vector registers to verify 64-bit arrangements zero upper 64 bits.
movi v0.16b, #0xff
movi v2.16b, #0xff
movi v4.16b, #0xff

dup v0.8b, w1
dup v1.16b, w1
dup v2.4h, w2
dup v3.8h, w2
dup v4.2s, w3
dup v5.4s, w3
dup v6.2d, x4
dup v7.2d, xzr
dup v8.16b, wzr
