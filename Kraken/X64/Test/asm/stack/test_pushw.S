# Test: pushw moves rsp down by 2 and stores 2 bytes.
# The Sail model moves rsp by 8 here: Kraken/X64/Sail/Counterexamples.lean.
movq $0x1122334455667788, %rbx
pushw %bx
movw (%rsp), %cx
# Expected: rsp = initial rsp - 2, rcx = 0x7788
