// KrakenASL kvm guest: a minimal bare-metal AArch64 image that runs hardware tests at EL0 under
// EL1 configurations of our choosing (see translate/README.md, "Running on hardware", and kvm.py,
// which writes the input, reads the output and documents the layouts).
//
// It is entered at EL1 with the MMU off, at the first byte of the image, loaded at RAM_BASE. It
// builds identity-mapped page tables for itself (Normal write-back memory, EL1 only), turns the
// MMU on, and then, for each test of the input: maps the test's 64 KiB chunks at EL0 (code
// read-only and executable, data read-write and not executable; nothing else is mapped at EL0),
// writes the test's words and data memory, sets SCTLR_EL1 and TCR_EL1 as the test asks, loads
// the registers, NZCV and SP_EL0, and returns to EL0 at the test's address. The first exception
// from EL0 (the landing pad's BRK, or a fault) ends the test: the handler records the registers,
// ESR_EL1, FAR_EL1, ELR_EL1, SPSR_EL1 and SP_EL0, and the data memory is copied out. At the end
// it powers off with PSCI SYSTEM_OFF (HVC). No devices, no interrupts, no timer.
//
// Assembled with no linker: everything is PC-relative within one section, or an absolute
// constant, so the section's bytes are the image (kvm.py extracts them from an ELF or Mach-O
// object and checks that the section has no relocations). The syntax is the common subset of
// GNU as and LLVM's assembler.

.equ RAM_BASE,   0x40000000
.equ IN_HDR,     0x40400000      // input header: magic, count, start
.equ IN_REC,     0x40401000      // input records, REC_SIZE bytes each
.equ OUT_HDR,    0x41000000      // output header
.equ OUT_REC,    0x41001000      // result records, REC_SIZE bytes each
.equ PT_L0,      0x43000000
.equ PT_L1,      0x43001000
.equ PT_L2K,     0x43002000      // RAM: 32 blocks of 2 MiB
.equ PT_L2U,     0x43003000      // EL0: the first GiB of addresses
.equ PT_L3,      0x43004000      // NL3 tables for EL0's chunks
.equ NL3,        8
.equ POOL,       0x43100000      // NCHUNK chunks of 64 KiB backing EL0's mappings
.equ NCHUNK,     8
.equ SAVE,       0x43e00000      // the kernel's callee-saved registers and SP during a test
.equ STACK_TOP,  0x44000000
.equ REC_SIZE,   1024
.equ IN_MAGIC,   0x4e49564b4c53414b
.equ OUT_MAGIC,  0x314d564b4c53414b
.equ VERSION,    1

// The kernel's own SCTLR_EL1 (Linux's INIT_SCTLR_EL1_MMU_ON: M C SA SA0 SED EOS I DZE UCT nTWE
// TSCXT IESB EIS SPAN UCI nTLSMD LSMAOE ITFSB EPAN) and TCR_EL1 (T0SZ 16, inner/outer write-back,
// inner shareable, 4 KiB granule, TTBR1 walks disabled, 32-bit physical addresses, TBI0 clear). A
// test's TCR_EL1 must equal it except for TBI0 (bit 37).
.equ KSCTLR,     0x0200002034f4d91d
.equ KTCR,       0x0000000080903510
.equ TBI0,       0x0000002000000000
.equ MAIR,       0xff
.equ RAM_BLOCK,  0x0040000040000701  // RAM_BASE as a 2 MiB block: Normal, EL1 RW, inner
                                     // shareable, AF, UXN
.equ PAGE_CODE,  0x00200000000007c3  // 4 KiB page: Normal, RO at EL0 and EL1, AF, PXN
.equ PAGE_DATA,  0x0060000000000743  // 4 KiB page: Normal, RW at EL0 and EL1, AF, PXN, UXN
.equ PSCI_OFF,   0x84000008

// Input record (u64 index): 0 SCTLR_EL1, 1 TCR_EL1, 2 PC, 3 SP_EL0, 4 SPSR_EL1, 5 membase,
// 6 chunks, 7 words, 8-15 chunk addresses (bit 0 set: data), 16-31 (address, word) pairs,
// 32-62 X0-X30, 64-95 the data memory (256 bytes).
// Result record (u64 index): 0 status (1 synchronous, 2 IRQ, 3 FIQ, 4 SError, 16 + n: the input
// was rejected, reason n), 1 ESR_EL1, 2 FAR_EL1, 3 ELR_EL1, 4 SPSR_EL1, 5 SP_EL0, 6 SCTLR_EL1 and
// 7 TCR_EL1 as read back before the return to EL0, 8-38 X0-X30, 40-71 the data memory.

.macro mov64 r, v
    movz \r, #((\v) & 0xffff)
    movk \r, #(((\v) >> 16) & 0xffff), lsl #16
    movk \r, #(((\v) >> 32) & 0xffff), lsl #32
    movk \r, #(((\v) >> 48) & 0xffff), lsl #48
.endm

.macro fatal_vec n
    .balign 128
    mov x0, #\n
    b fatal
.endm

.macro el0_vec n
    .balign 128
    stp x0, x1, [sp, #64]
    mov x0, #\n
    b el0_exc
.endm

.text
.balign 4096
image:
    b start

    .balign 2048
vectors:
    fatal_vec 0          // current EL, SP_EL0
    fatal_vec 1
    fatal_vec 2
    fatal_vec 3
    fatal_vec 4          // current EL, SP_ELx
    fatal_vec 5
    fatal_vec 6
    fatal_vec 7
    el0_vec 1            // lower EL, AArch64: synchronous, IRQ, FIQ, SError
    el0_vec 2
    el0_vec 3
    el0_vec 4
    fatal_vec 12         // lower EL, AArch32
    fatal_vec 13
    fatal_vec 14
    fatal_vec 15
    .balign 128

// An exception from EL0: x0 the status, X0 and X1 already saved; SP is the result record.
el0_exc:
    stp x2, x3, [sp, #80]
    stp x4, x5, [sp, #96]
    stp x6, x7, [sp, #112]
    stp x8, x9, [sp, #128]
    stp x10, x11, [sp, #144]
    stp x12, x13, [sp, #160]
    stp x14, x15, [sp, #176]
    stp x16, x17, [sp, #192]
    stp x18, x19, [sp, #208]
    stp x20, x21, [sp, #224]
    stp x22, x23, [sp, #240]
    stp x24, x25, [sp, #256]
    stp x26, x27, [sp, #272]
    stp x28, x29, [sp, #288]
    str x30, [sp, #304]
    str x0, [sp, #0]
    mov64 x1, KSCTLR
    msr sctlr_el1, x1
    isb
    mrs x1, esr_el1
    str x1, [sp, #8]
    mrs x1, far_el1
    str x1, [sp, #16]
    mrs x1, elr_el1
    str x1, [sp, #24]
    mrs x1, spsr_el1
    str x1, [sp, #32]
    mrs x1, sp_el0
    str x1, [sp, #40]
    mov64 x1, SAVE
    ldr x2, [x1, #96]
    mov sp, x2
    ldp x19, x20, [x1, #0]
    ldp x21, x22, [x1, #16]
    ldp x23, x24, [x1, #32]
    ldp x25, x26, [x1, #48]
    ldp x27, x28, [x1, #64]
    ldp x29, x30, [x1, #80]
    ret

// enter_el0(x0 = input record, x1 = result record): runs the test; returns (from el0_exc) once
// EL0 takes an exception, with the callee-saved registers and SP as they were.
enter_el0:
    mov64 x2, SAVE
    stp x19, x20, [x2, #0]
    stp x21, x22, [x2, #16]
    stp x23, x24, [x2, #32]
    stp x25, x26, [x2, #48]
    stp x27, x28, [x2, #64]
    stp x29, x30, [x2, #80]
    mov x3, sp
    str x3, [x2, #96]
    ldr x4, [x0, #16]
    msr elr_el1, x4
    ldr x4, [x0, #24]
    msr sp_el0, x4
    ldr x4, [x0, #32]
    msr spsr_el1, x4
    ldr x3, [x0, #0]
    mov sp, x1
    msr sctlr_el1, x3
    isb
    mrs x4, sctlr_el1
    str x4, [x1, #48]
    mrs x4, tcr_el1
    str x4, [x1, #56]
    add x30, x0, #256
    ldp x0, x1, [x30, #0]
    ldp x2, x3, [x30, #16]
    ldp x4, x5, [x30, #32]
    ldp x6, x7, [x30, #48]
    ldp x8, x9, [x30, #64]
    ldp x10, x11, [x30, #80]
    ldp x12, x13, [x30, #96]
    ldp x14, x15, [x30, #112]
    ldp x16, x17, [x30, #128]
    ldp x18, x19, [x30, #144]
    ldp x20, x21, [x30, #160]
    ldp x22, x23, [x30, #176]
    ldp x24, x25, [x30, #192]
    ldp x26, x27, [x30, #208]
    ldp x28, x29, [x30, #224]
    ldr x30, [x30, #240]
    eret

// An exception the kernel did not expect (x0: the vector, or 0x99 for a wrong entry EL).
fatal:
    mov64 x1, OUT_HDR
    mov x2, #2
    str x2, [x1, #8]
    mrs x2, esr_el1
    str x2, [x1, #24]
    mrs x2, elr_el1
    str x2, [x1, #32]
    mrs x2, far_el1
    str x2, [x1, #40]
    str x0, [x1, #168]
poweroff:
    dsb sy
    mov64 x0, PSCI_OFF
    hvc #0
1:  wfi
    b 1b

// zero(x0 = address, x1 = bytes, a multiple of 16)
zero:
    stp xzr, xzr, [x0], #16
    subs x1, x1, #16
    b.ne zero
    ret

// copy(x0 = destination, x1 = source, x2 = bytes, non-zero), bytewise
copy:
    ldrb w3, [x1], #1
    strb w3, [x0], #1
    subs x2, x2, #1
    b.ne copy
    ret

// chunk_pa(x0 = address) -> x0 = its backing address, or 0 if no chunk of the current test
// (x20 = input record) holds it. Clobbers x1-x4.
chunk_pa:
    ldr x1, [x20, #48]
    add x2, x20, #64
    mov64 x3, POOL
1:  cbz x1, 2f
    ldr x4, [x2], #8
    and x4, x4, #~0xffff
    eor x4, x4, x0
    cmp x4, #0x10000
    b.lo 3f
    add x3, x3, #0x10000
    sub x1, x1, #1
    b 1b
2:  mov x0, #0
    ret
3:  add x0, x3, x4
    ret

start:
    mrs x0, CurrentEL
    cmp x0, #4
    b.eq 1f
    mov x0, #0x99
    b fatal
1:  mov64 x0, STACK_TOP
    mov sp, x0
    adr x0, vectors
    msr vbar_el1, x0
    mov x0, #(3 << 20)                  // CPACR_EL1.FPEN: no FP/SIMD traps
    msr cpacr_el1, x0
    isb
    // page tables: L0[0] -> L1; L1[0] -> L2U (EL0), L1[1] -> L2K (RAM)
    mov64 x0, PT_L0
    mov x1, #0x4000
    bl zero
    mov64 x0, PT_L0
    mov64 x1, PT_L1
    orr x2, x1, #3
    str x2, [x0]
    mov64 x2, PT_L2U
    orr x2, x2, #3
    str x2, [x1]
    mov64 x2, PT_L2K
    orr x3, x2, #3
    str x3, [x1, #8]
    mov64 x3, RAM_BLOCK
    mov x4, #32
2:  str x3, [x2], #8
    add x3, x3, #0x200000
    subs x4, x4, #1
    b.ne 2b
    dsb ish
    mov x0, #MAIR
    msr mair_el1, x0
    mov64 x0, KTCR
    msr tcr_el1, x0
    mov64 x0, PT_L0
    msr ttbr0_el1, x0
    isb
    tlbi vmalle1
    ic iallu
    dsb ish
    isb
    mov64 x0, KSCTLR
    msr sctlr_el1, x0
    isb
    // the output header
    mov64 x19, OUT_HDR
    mov x0, x19
    mov x1, #0x1000
    bl zero
    mov64 x0, OUT_MAGIC
    str x0, [x19, #0]
    mrs x0, midr_el1
    str x0, [x19, #48]
    mrs x0, mpidr_el1
    str x0, [x19, #56]
    mrs x0, s3_0_c0_c0_6                // REVIDR_EL1
    str x0, [x19, #64]
    mrs x0, s3_0_c0_c7_0                // ID_AA64MMFR0_EL1
    str x0, [x19, #72]
    mrs x0, s3_0_c0_c7_1                // ID_AA64MMFR1_EL1
    str x0, [x19, #80]
    mrs x0, s3_0_c0_c7_2                // ID_AA64MMFR2_EL1
    str x0, [x19, #88]
    mrs x0, s3_0_c0_c4_0                // ID_AA64PFR0_EL1
    str x0, [x19, #96]
    mrs x0, s3_0_c0_c4_1                // ID_AA64PFR1_EL1
    str x0, [x19, #104]
    mrs x0, s3_0_c0_c6_0                // ID_AA64ISAR0_EL1
    str x0, [x19, #112]
    mrs x0, s3_0_c0_c6_1                // ID_AA64ISAR1_EL1
    str x0, [x19, #120]
    mrs x0, s3_0_c0_c6_2                // ID_AA64ISAR2_EL1
    str x0, [x19, #128]
    mrs x0, ctr_el0
    str x0, [x19, #136]
    mrs x0, sctlr_el1
    str x0, [x19, #144]
    mov x0, #VERSION
    str x0, [x19, #160]
    // the input
    mov64 x0, IN_HDR
    ldr x1, [x0]
    mov64 x2, IN_MAGIC
    cmp x1, x2
    b.eq 3f
    mov x0, #0x98
    b fatal
3:  ldr x24, [x0, #8]                   // count
    ldr x19, [x0, #16]                  // the first test to run

next_test:
    mov64 x25, OUT_HDR
    str x19, [x25, #16]
    str x19, [x25, #152]
    cmp x19, x24
    b.hs done
    mov64 x20, IN_REC
    mov64 x21, OUT_REC
    mov x0, #REC_SIZE
    madd x20, x19, x0, x20
    madd x21, x19, x0, x21
    mov x0, x21
    mov x1, #REC_SIZE
    bl zero
    // checks: TCR_EL1 is the kernel's but for TBI0; at most NCHUNK chunks and 8 words
    ldr x0, [x20, #8]
    and x0, x0, #~TBI0
    mov64 x1, KTCR
    cmp x0, x1
    mov x26, #17
    b.ne reject
    ldr x0, [x20, #48]
    cmp x0, #NCHUNK
    mov x26, #18
    b.hi reject
    ldr x0, [x20, #56]
    cmp x0, #8
    mov x26, #19
    b.hi reject
    // EL0's page tables: L2U empty, then each chunk in an L3 table
    mov64 x0, PT_L2U
    mov x1, #0x1000
    bl zero
    mov x22, #0                         // L3 tables used
    mov x23, #0                         // chunk
4:  ldr x0, [x20, #48]
    cmp x23, x0
    b.hs 7f
    add x0, x20, #64
    ldr x27, [x0, x23, lsl #3]          // chunk address | data
    and x28, x27, #~0xffff
    mov x26, #20
    tst x27, #0xfffe
    b.ne reject
    mov x26, #21
    lsr x0, x28, #30                    // the first GiB only
    cbnz x0, reject
    mov64 x0, POOL
    add x0, x0, x23, lsl #16
    mov x29, x0                         // backing
    mov x1, #0x10000
    bl zero
    mov64 x0, PT_L2U
    ubfx x1, x28, #21, #9
    add x0, x0, x1, lsl #3              // &L2U[i]
    ldr x2, [x0]
    cbnz x2, 5f
    cmp x22, #NL3
    mov x26, #22
    b.hs reject
    mov64 x2, PT_L3
    add x2, x2, x22, lsl #12
    add x22, x22, #1
    mov x3, x0                          // (zero clobbers x0 and x1 only)
    mov x0, x2
    mov x1, #0x1000
    bl zero
    orr x2, x2, #3
    str x2, [x3]
5:  and x2, x2, #~0xfff                 // the L3 table
    ubfx x1, x28, #12, #9
    add x2, x2, x1, lsl #3              // &L3[j]
    mov64 x3, PAGE_CODE
    mov64 x4, PAGE_DATA
    tst x27, #1
    csel x3, x4, x3, ne
    orr x3, x3, x29
    mov x4, #16
6:  str x3, [x2], #8
    add x3, x3, #0x1000
    subs x4, x4, #1
    b.ne 6b
    add x23, x23, #1
    b 4b
7:  // the data memory, in a data chunk
    ldr x0, [x20, #40]
    bl chunk_pa
    mov x26, #23
    cbz x0, reject
    mov x23, x0                         // its backing (for the copy back)
    add x1, x20, #512
    mov x2, #256
    bl copy
    // the words
    mov x27, #0
8:  ldr x0, [x20, #56]
    cmp x27, x0
    b.hs 9f
    add x28, x20, #128
    add x28, x28, x27, lsl #4
    ldr x0, [x28]
    bl chunk_pa
    mov x26, #24
    cbz x0, reject
    ldr x1, [x28, #8]
    str w1, [x0]
    dc cvau, x0
    add x27, x27, #1
    b 8b
9:  dsb ish
    ic iallu
    ldr x0, [x20, #8]
    msr tcr_el1, x0
    isb
    tlbi vmalle1
    dsb ish
    isb
    mov x0, x20
    mov x1, x21
    bl enter_el0
    add x0, x21, #320
    mov x1, x23
    mov x2, #256
    bl copy
    add x19, x19, #1
    b next_test

reject:                                 // x26: the reason
    str x26, [x21, #0]
    add x19, x19, #1
    b next_test

done:
    mov64 x0, OUT_HDR
    mov x1, #1
    str x1, [x0, #8]
    b poweroff
