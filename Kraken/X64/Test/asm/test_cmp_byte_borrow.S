# Test: cmpb with a borrow out of bit 7, and none out of bit 3, sets CF and leaves AF clear.
# The Sail model leaves CF clear here: Kraken/X64/Sail/Counterexamples.lean.
movb $0x00, %al
movb $0x10, %bl
cmpb %bl, %al
# Expected: rax = 0, CF = 1, AF = 0
