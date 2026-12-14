# Undefined flags: n, z, c, v

// BTI landing pads change nothing
bti
bti c
bti j
bti jc

// Without FEAT_PAuth (Kraken's initial state, and the `cortex-a57` CPU the harness runs qemu with),
// the PAC hints are `nop`s: signing leaves x30 unchanged, and so does authenticating a value whose
// PAC field is not that of x30 and sp, which fails with FEAT_PAuth and key A enabled
mov x30, #0x1234
movk x30, #0x40, lsl #16
paciasp
mov x1, x30
pacibsp
mov x2, x30
movk x30, #0x2a, lsl #48
autiasp
mov x3, x30
autibsp
