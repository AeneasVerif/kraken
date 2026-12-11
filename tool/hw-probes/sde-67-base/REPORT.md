# Intel SDE: `67` ignored for `[base]` operands

A bug report for Intel SDE, to be filed on the Intel Community "Intel® ISA Extensions" forum (SDE
has no public bug tracker). `RATCHET.md` lists it among the known disagreements, and
`../addr32-base.c` checks the same behaviour on a processor.

**Title:** SDE 10.13.1: 67h address-size override ignored for `[base]` operands of LZCNT, TZCNT,
SHA256* and EVEX instructions

---

**Environment**

- Intel SDE 10.13.1 external, Linux x86-64, GNU as/ld 2.47.
- Reproduced with no chip option and with `-hsw`, `-skl`, `-icl` and `-spr`.

**Summary**

In 64-bit mode with a 67h (address-size) prefix, the effective address is the low 32 bits of
base + index·scale + displacement. For some instructions, SDE instead uses the full 64-bit base
register. This happens when the memory operand is a base register alone, with no index and a zero
displacement (`[r13d]`, `[esi]`, `[r12d]` via SIB, and so on). If the upper half of the base register
is nonzero, SDE either crashes itself or reports a read from the untruncated address. The LZCNT
reproducer below runs correctly on hardware.

**Reproducer 1: LZCNT, SDE crashes** (`lzcnt.S`)

```asm
        .data
buf:    .fill 64, 1, 0x5c
        .text
        .globl _start
_start: movabsq $0x0000000100100000, %r13   # r13d = buf; bit 32 set
        addr32 lzcnt (%r13d), %ebx          # 67 f3 41 0f bd 5d 00
        movl    $60, %eax
        xorl    %edi, %edi
        syscall
```

```
as -o t.o lzcnt.S && ld -Ttext=0x400000 -Tdata=0x100000 -o t t.o
./t                 # exits 0 on hardware
sde64 -spr -- ./t
```

Expected: exit status 0. The instruction reads `buf` at 0x00100000, the low 32 bits of R13.

Actual (excerpt):

```
C: [tid:...] Tool (or Pin) caused signal 11 at PC 0x7f...
C: [tid:...] Location may be in in-lined analysis code, try re-running with '-inline 0' to debug it
Segmentation fault (core dumped)
```

**Reproducer 2: EVEX, read from the untruncated address** (`evex.S`)

The same program with the `lzcnt` line replaced by:

```asm
        addr32 vpaddd (%r13d), %zmm2, %zmm1     # 67 62 d1 6d 48 fe 4d 00
```

`sde64 -spr -- ./t` prints:

```
SDE ERROR: Could not read memory at location 0x100100000 nbytes= 64
```

0x100100000 is the full R13. The correct address is 0x00100000.

**Scope (all with `-spr`)**

| Operand, with bits 63:32 of a register nonzero | LZCNT, TZCNT, SHA256MSG1/MSG2/RNDS2, EVEX | MOV, BSR, POPCNT, ADCX, legacy SSE, VEX, BMI1/BMI2 |
|---|---|---|
| `[base]`, ModRM or SIB encoding, junk in the base | **wrong** (crash or bad read) | correct |
| `[base + disp8]` or `[base + disp32]`, nonzero displacement, junk in the base | correct | correct |
| `[base + index*s]`, junk in the base, the index or both | correct | correct |
| `[disp32 + index*s]`, junk in the index | correct | correct |
| any shape where the 32-bit sum wraps past 2^32 | correct | correct |

- **EVEX instructions checked:** VPADDD, VMOVDQU32 (zmm and xmm17), VMOVDQA32, VPTERNLOGD, VPRORD,
  VPERMI2Q, VPSHUFB and VINSERTI64X4. Loads report "Could not read memory"; VPERMI2Q, VPSHUFB and
  VINSERTI64X4 crash SDE.
- **Hardware check:** the legacy cases were confirmed on an AMD processor, which truncates the
  address as the SDM requires for a 32-bit address size in 64-bit mode. We had no AVX-512 hardware
  to run the EVEX case on.
- **Pattern:** the affected instructions look like ones SDE emulates in software rather than
  executes natively. That is a guess from the pattern; we have not confirmed it.

Found while comparing a formal x86-64 semantics against hardware and SDE.
