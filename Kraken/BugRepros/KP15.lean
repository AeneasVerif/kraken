module

/-
Reproducer for **KP-15** (kraken_bugs_ledger.md):
`Kraken/X64/Parser/Elab.lean` erases EVEX `vmovdqa64` and `vmovdqu8`/`16`/`64` into VEX
`.vmovdqa` / `.vmovdqu`, so both `PrintATT` and `PrintIntel` emit VEX mnemonics (`vmovdqa`/`vmovdqu`)
with `%zmm` registers that both GNU `as` and Clang strictly reject.
-/

import Kraken.X64.Parser
import Kraken.X64.PrintATT
import Kraken.X64.PrintIntel
meta import Kraken.X64.Parser
meta import Kraken.X64.PrintATT
meta import Kraken.X64.PrintIntel

open Kraken.X64.Parser

-- Expected: 512-bit ZMM `vmovdqu`/`vmovdqa64` must emit EVEX mnemonics (`vmovdqu64`/`vmovdqa64`), not VEX `vmovdqu`/`vmovdqa`.
#guard
  let sIntel := toString (Instr.avx .W64 .W512 (.vmovdqu (.avx (.zmm .mm0)) (.avx (.zmm .mm1))))
  let sAtt   := Kraken.X64.toATT ⸨prog| vmovdqa64 %zmm1, %zmm0 ⸩
  sIntel != "vmovdqu zmm0, zmm1" && (sAtt.splitOn "vmovdqa64").length > 1
