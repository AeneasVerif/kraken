module

/-
Reproducer for **KP-11** (kraken_bugs_ledger.md, Issue #300):
`Operation.nop 0` is constrained to `0 < instrSize` by `Layout.instrSize_pos`, yet `PrintIntel`
emits `.nops 0` (0 bytes in GAS, rejected by Clang) and `PrintATT` emits `nop 0` (which GAS
assembles as an 8-byte `nopl 0x0` memory read with warning!).
-/

import Kraken.X64.PrintATT
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintATT
meta import Kraken.X64.PrintIntel

open Kraken.X64

-- Expected: `.nop 0` must not emit `.nops 0` (Intel) or `nop 0` (AT&T memory-deref `nopl`).
#guard
  toString (Instr.regular .W64 .W64 (.nop 0)) != ".nops 0" &&
  ATT.operation .W64 (w := .W64) (.nop 0) != "nop 0"
