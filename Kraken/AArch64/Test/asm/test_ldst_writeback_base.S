# Undefined flags: n, z, c, v

// Pre/post-indexed loads and stores whose base is a general-purpose register (x9) rather than sp.
// Every stored value is loaded again, and the final x9 shows the last writeback.
sub sp, sp, #64
mov x9, sp

// Pre-index store at sp + 16 (x9 = sp + 16), then post-index store with a negative offset, also at
// sp + 16 (x9 = sp + 8)
str x1, [x9, #16]!
ldr x10, [sp, #16]
str x2, [x9], #-8
ldr x11, [sp, #16]

// Post-index loads walking up the frame: sp + 8, then sp + 16 (x9 = sp + 24)
ldr x12, [x9], #8
ldr x13, [x9], #8

// Pre-index pair store at sp + 40 (x9 = sp + 40), post-index pair load of it with a negative offset
// (x9 = sp + 24), then pre-index pair load of sp + 8 (x9 = sp + 8)
stp x3, x4, [x9, #16]!
ldp x14, x15, [x9], #-16
ldp x16, x17, [x9, #-16]!

// Post-index halfword store at sp + 8 (x9 = sp + 11), then pre-index byte store at sp + 12
// (x9 = sp + 12)
strh w6, [x9], #3
strb w5, [x9, #1]!

// Post-index signed byte load of sp + 12 (x9 = sp + 8), pre-index byte load of sp + 9 (x9 = sp + 9),
// post-index signed halfword load of sp + 9 (x9 = sp + 7), then pre-index signed word load of
// sp + 8 (x9 = sp + 8)
ldrsb w21, [x9], #-4
ldrb w18, [x9, #1]!
ldrsh x19, [x9], #-2
ldrsw x20, [x9, #1]!

// Pre-index word pair store at sp + 16 (x9 = sp + 16), post-index signed word pair load of it
// (x9 = sp + 24)
stp w7, w8, [x9, #8]!
ldpsw x22, x23, [x9], #8

add sp, sp, #64
