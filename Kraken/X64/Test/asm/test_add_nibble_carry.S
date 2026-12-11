# Test: addb with a carry out of bit 3 sets AF and leaves CF clear.
# The Sail model gets both flags wrong here: Kraken/X64/Sail/Counterexamples.lean.
movb $0x0f, %al
movb $0x01, %bl
addb %bl, %al
# Expected: rax = 0x10, AF = 1, CF = 0
