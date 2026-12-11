# Test: popw loads 2 bytes and moves rsp up by 2.
# The Sail model has no 16-bit pop: Kraken/X64/Sail/Counterexamples.lean.
pushq $0x11223344
popw %bx
# Expected: rbx = 0x3344, rsp = initial rsp - 6
