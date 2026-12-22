# Hardware probes

Small standalone programs that check one processor behaviour that the spec, the manuals, and
Kraken disagree about. Each one prints the processor it ran on, every case, and a summary line, and
exits 0 when the processor matches the expectation stated at the top of the file.

(`bugfinders/KrakenSDM/tool/hw-probes/` has the probes for GAP-1 and GAP-7.)

Each needs only an x86-64 Linux machine with GCC or Clang, and must run natively on real silicon:
Intel SDE runs these instructions natively rather than emulating them, so an SDE run says nothing
new about Intel processors.

## `shift-cf.c`: CF after an 8- or 16-bit `shl`/`shr` by at least the operand size

For a masked count from the operand size to 31, the SDM's Operation pseudocode, Intel's
machine-readable spec, and AMD's APM Vol. 3 make CF the last bit shifted out:
- at count = size, the operand's low bit (`shl`) or high bit (`shr`);
- above it, 0.

The SDM's "Flags Affected" text calls CF undefined there, and so does Kraken. The probe covers:
- every count from the size to 31, by `cl`, and a selection by immediate;
- CF clear and set beforehand;
- six operand values.

It compares CF and the result (always 0) with the pseudocode. OF is printed but not checked, since
everyone leaves it undefined for counts above 1.

### Build

Needs an x86-64 Linux machine with GCC or Clang:

```
cc -O2 -mno-red-zone -Wall -static -o shift-cf bugfinders/KrakenSDM/probes/shift-cf.c
```

`-mno-red-zone` is required: the inline assembly pushes and pops RFLAGS. `-static` is optional,
and makes the binary easy to copy to another machine.

### Run

```
./shift-cf > shift-cf.out; echo "exit $?"
head -1 shift-cf.out    # the processor: vendor, CPUID signature, brand string
tail -1 shift-cf.out    # summary: number of cases and mismatches
grep MISMATCH shift-cf.out
```

Exit status:
- 0 means the processor matches the pseudocode in every case;
- 1 means at least one line is marked `MISMATCH`.

### Reporting

Record the first line (vendor, CPUID signature, brand string) and the summary line. On a mismatch,
also record the `MISMATCH` lines. The outcome decides whether Kraken should define CF in this case
or keep it undefined.

## `rep-addr32-zero.c`: a zero-count `rep movs`/`rep stos` at a 32-bit address size

`GAPS.md`, GAP-14. With `ECX` zero, the SDM says an `addr32 rep movs`/`rep stos` (prefix `67`)
writes no register. Processors differ, and three behaviours are reported (Linux KVM commit
428e3d08574b, kraken PR #247):
- **A**: nothing written (AMD);
- **B**: `RCX`'s upper half cleared (older Intel);
- **C**: `RCX`'s and the pointer registers' upper halves cleared (`RSI` and `RDI` for `movs`, `RDI`
  for `stos`; recent Intel).

The spec model's errata override allows exactly A, B and C. Kraken allows A and C, not B
(kraken#252). The count is zero, so no memory is accessed.

### Build

```
cc -O2 -Wall -static -o rep-addr32-zero bugfinders/KrakenSDM/probes/rep-addr32-zero.c
```

`-static` is optional, and makes the binary easy to copy to another machine.

### Run

```
./rep-addr32-zero > rep-addr32-zero.out; echo "exit $?"
cat rep-addr32-zero.out
```

It prints the processor (vendor, CPUID signature, brand string), then one line per instruction:
whether `RCX`, `RSI` and `RDI` kept their upper halves, and the behaviour (A, B, C or `other`) for
the eight `movs`/`stos` lines. `lods`, `scas` and `cmps` are printed for comparison only. Exit status:
- 0 means every `movs`/`stos` line is A, B or C;
- 1 means at least one is `other`, which the errata override does not allow.

### Reporting

Record the whole output (12 lines). Behaviour B on any processor is a measured case of the outcome
Kraken lacks (kraken#252); `other` would mean the errata override itself is too narrow.
