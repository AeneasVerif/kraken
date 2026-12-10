module

/-
Reproducer for **KP-01** (kraken_bugs_ledger.md, Issue #310):
`Kraken/X64/PrintIntel.lean` omits `OFFSET` on `ShiftCountExpr.imm8`, `rorx`, and all 8 immediate
`AvxOperation` instructions (`pshufd`, `palignr`, `pblendw`, `vprord`, `vpsrld`, `vpternlogd`,
`vshufps`, `vinserti64x4`). Under `.intel_syntax noprefix`, a bare symbol is a memory operand or
register/size keyword, causing silent misassembly.
-/

import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

-- Expected: symbolic immediates in AVX imm8, shift imm8, and `rorx` include `OFFSET`.
#guard
  let s1 := toString (Instr.avx .W64 .W128 (.pshufd (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.label "sym")))
  let s2 := toString (Instr.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.label "sym"))))
  let s3 := toString (Instr.regular .W64 .W64 (.rorx (.low .rbx .W64) (.reg (.low .rax .W64)) (.label "sym")))
  (s1.splitOn "OFFSET").length > 1 && (s2.splitOn "OFFSET").length > 1 && (s3.splitOn "OFFSET").length > 1
