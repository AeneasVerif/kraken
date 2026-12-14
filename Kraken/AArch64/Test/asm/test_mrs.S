# Undefined flags: n, z, c, v

// TPIDR_EL0 is 0 in Kraken's initial state, and the harness clears it before the test code
mrs x1, tpidr_el0
mrs xzr, tpidr_el0
