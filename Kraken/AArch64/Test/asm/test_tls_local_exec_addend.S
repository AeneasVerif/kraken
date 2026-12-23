# Resolved: tprel arr = 0x1ff8

// Local-exec TLS with an addend: TPREL(arr + 12) = 0x2004 crosses a 4 KiB boundary, so the carry
// reaches :tprel_hi12:, which GNU as and Clang encode with lsl #12.
mrs x1, tpidr_el0
add x0, x1, :tprel_hi12:arr+12
add x0, x0, :tprel_lo12_nc:arr+12
add x3, x1, :tprel_lo12_nc:arr-8

.pushsection .tbss, "awT", @nobits
.zero 0x1fe8
arr:
.zero 16
.popsection
