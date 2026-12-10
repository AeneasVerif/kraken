module

/-
Reproducer for **KP-14** (kraken_bugs_ledger.md):
Multiple printer/round-trip defects on `main`:
- `PrintIntel` prints `.sub (.label "L_a") (.int64 (-4))` as `(L_a - -4)` (rejected by Clang)
- `PrintATT` prints `.sub (.label "L_a") (.int64 (-4))` as `L_a--4` (triggers `KB-14` `--` comment!)
- `.word 3 (.int64 0x123456)` emits invalid `.3byte` in both printers
- empty `.byteArray ByteArray.empty` emits invalid `.byte `
-/

import Kraken.X64.PrintATT
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintATT
meta import Kraken.X64.PrintIntel

open Kraken.X64

-- Expected: no `- -` / `--`, no invalid `.3byte`, and no empty `.byte ` directive.
#guard
  let sIntelSub := ConstExpr.toStr (.sub (.label "L_a") (.int64 (-4)))
  let sAttSub   := ATT.const (.sub (.label "L_a") (.int64 (-4)))
  let sWord3    := ATT.directive (.word 3 (.int64 0x123456))
  let sEmpty    := toString ((.byteArray ByteArray.empty : Directive))
  (sIntelSub.splitOn "- -").length == 1 &&
  (sAttSub.splitOn "--").length == 1 &&
  !(sWord3.startsWith ".3byte") &&
  sEmpty != ".byte "
