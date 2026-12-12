/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.IselPair
import LeanQbe.T.Arm64.IselPairLemmas5
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainFlat
import LeanQbe.T.Driver
import LeanQbeTest.T.KissatSrcCorpusCommon
import LeanQbeTest.T.Arm64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.IselPair
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.IselPairLemmas6
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# AArch64 Post-ISel Adjacent `STR`/`LDR` -> `STP`/`LDP` Pairing Tests

Verifies `LeanQbe.T.Arm64.IselPair` and `LeanQbe.T.Arm64.IselPairLemmas5`:
1. Positive pairing (`W64`/`W32`, GPR/`SP`, reversed offset order, `XZR`/`WZR` stores,
   7-bit scaled offset bounds `[-512, 504]` / `[-256, 252]`, greedy non-overlapping triples).
2. Negative hazard checks (`LDP` `rt1 == rt2` including `XZR`/`WZR`, `LDP` `rt1 == base`
   in forward and reversed order, unaligned/out-of-range/non-adjacent/expression/indexed
   offsets, base mismatches, width mismatches, mixed `STR`/`LDR`, intervening labels/nops).
3. Post-lowering `pairDirs` label preservation, pair compression, and full `Arm64.AsmV2`
   `encodeInstr` / `decodeWord` roundtrip checks + `#print axioms` audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64IselPairTest

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.Arm64DirPreds

/-! ## Helpers -/

def gpr (w : RegWidth) (r : XReg) : RegOrZr w := .low (.reg r) w
def zr (w : RegWidth) : RegOrZr w := .low .XZR w
def baseReg (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def baseSp : RegOrSp .W64 := .low .SP .W64

def strD (w : RegWidth) (rt : RegOrZr w) (b : RegOrSp .W64) (off : Int) : Directive :=
  .instr ⟨w, .STR rt (mkUnindexedImm b (Int64.ofInt off))⟩

def ldrD (w : RegWidth) (rt : RegOrZr w) (b : RegOrSp .W64) (off : Int) : Directive :=
  .instr ⟨w, .LDR rt (.addr (mkUnindexedImm b (Int64.ofInt off)))⟩

def stpD (w : RegWidth) (t1 t2 : RegOrZr w) (b : RegOrSp .W64) (off : Int) : Directive :=
  .instr ⟨w, .STP t1 t2 (mkUnindexedImm b (Int64.ofInt off))⟩

def ldpD (w : RegWidth) (t1 t2 : RegOrZr w) (b : RegOrSp .W64) (off : Int) : Directive :=
  .instr ⟨w, .LDP t1 t2 (mkUnindexedImm b (Int64.ofInt off))⟩

def nopD : Directive := .instr ⟨.W64, .NOP⟩

def strIdxD (w : RegWidth) (rt : RegOrZr w) (rb ri : XReg) (zext : Bool)
    (amt : MemExtendAmount) : Directive :=
  .instr ⟨w, .STR rt (mkIndexedAddr rb ri zext amt)⟩

def ldrIdxD (w : RegWidth) (rt : RegOrZr w) (rb ri : XReg) (zext : Bool)
    (amt : MemExtendAmount) : Directive :=
  .instr ⟨w, .LDR rt (.addr (mkIndexedAddr rb ri zext amt))⟩

def movzD (d : XReg) (imm : Int) : Directive :=
  .instr ⟨.W64, .MOVZ (gpr .W64 d) (.int64 (Int64.ofInt imm)) .LSL0⟩

def movnD (d : XReg) (imm : Int) : Directive :=
  .instr ⟨.W64, .MOVN (gpr .W64 d) (.int64 (Int64.ofInt imm)) .LSL0⟩

def orriD (d : XReg) (imm : Int) : Directive :=
  .instr ⟨.W64, .ORR_i (baseReg d) (zr .W64) (.int64 (Int64.ofInt imm))⟩

def isStpD : Directive → Bool
  | .instr ⟨_, .STP ..⟩ => true
  | _ => false

def isLdpD : Directive → Bool
  | .instr ⟨_, .LDP ..⟩ => true
  | _ => false

/-! ## 1. Positive `pairDirs` pairing checks (`W64` & `W32`, GPR & `SP`, reversed, `ZR`, bounds) -/

#guard pairDirs [strD .W64 (gpr .W64 .X1) (baseReg .X10) 0,
    strD .W64 (gpr .W64 .X2) (baseReg .X10) 8] ==
  [stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) (baseReg .X10) 0]

#guard pairDirs [ldrD .W64 (gpr .W64 .X1) (baseReg .X10) 0,
    ldrD .W64 (gpr .W64 .X2) (baseReg .X10) 8] ==
  [ldpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) (baseReg .X10) 0]

#guard pairDirs [strD .W64 (gpr .W64 .X3) baseSp 16,
    strD .W64 (gpr .W64 .X4) baseSp 24] ==
  [stpD .W64 (gpr .W64 .X3) (gpr .W64 .X4) baseSp 16]

#guard pairDirs [ldrD .W64 (gpr .W64 .X3) baseSp 16,
    ldrD .W64 (gpr .W64 .X4) baseSp 24] ==
  [ldpD .W64 (gpr .W64 .X3) (gpr .W64 .X4) baseSp 16]

#guard pairDirs [strD .W32 (gpr .W32 .X1) (baseReg .X10) 0,
    strD .W32 (gpr .W32 .X2) (baseReg .X10) 4] ==
  [stpD .W32 (gpr .W32 .X1) (gpr .W32 .X2) (baseReg .X10) 0]

#guard pairDirs [ldrD .W32 (gpr .W32 .X1) baseSp 8,
    ldrD .W32 (gpr .W32 .X2) baseSp 12] ==
  [ldpD .W32 (gpr .W32 .X1) (gpr .W32 .X2) baseSp 8]

-- Reversed offset order swaps transfer registers and anchors at `#lo`.
#guard pairDirs [strD .W64 (gpr .W64 .X2) (baseReg .X10) 24,
    strD .W64 (gpr .W64 .X1) (baseReg .X10) 16] ==
  [stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) (baseReg .X10) 16]

#guard pairDirs [ldrD .W32 (gpr .W32 .X2) baseSp 12,
    ldrD .W32 (gpr .W32 .X1) baseSp 8] ==
  [ldpD .W32 (gpr .W32 .X1) (gpr .W32 .X2) baseSp 8]

-- Duplicate `XZR`/`WZR` allowed on `STP`, plus `src == base` on `STP`, plus `rt2 == base` on `LDP`.
#guard pairDirs [strD .W64 (zr .W64) baseSp 0, strD .W64 (zr .W64) baseSp 8] ==
  [stpD .W64 (zr .W64) (zr .W64) baseSp 0]

#guard pairDirs [strD .W32 (zr .W32) (baseReg .X10) 4,
    strD .W32 (zr .W32) (baseReg .X10) 8] ==
  [stpD .W32 (zr .W32) (zr .W32) (baseReg .X10) 4]

#guard pairDirs [strD .W64 (gpr .W64 .X10) (baseReg .X10) 0,
    strD .W64 (gpr .W64 .X11) (baseReg .X10) 8] ==
  [stpD .W64 (gpr .W64 .X10) (gpr .W64 .X11) (baseReg .X10) 0]

#guard pairDirs [ldrD .W64 (gpr .W64 .X11) (baseReg .X10) 0,
    ldrD .W64 (gpr .W64 .X10) (baseReg .X10) 8] ==
  [ldpD .W64 (gpr .W64 .X11) (gpr .W64 .X10) (baseReg .X10) 0]

-- Signed 7-bit scaled offset limits (`W64`: `[-512, 504]`, `W32`: `[-256, 252]`).
#guard pairDirs [strD .W64 (gpr .W64 .X1) (baseReg .X10) (-512),
    strD .W64 (gpr .W64 .X2) (baseReg .X10) (-504)] ==
  [stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) (baseReg .X10) (-512)]

#guard pairDirs [ldrD .W64 (gpr .W64 .X1) baseSp 504,
    ldrD .W64 (gpr .W64 .X2) baseSp 512] ==
  [ldpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 504]

#guard pairDirs [strD .W32 (gpr .W32 .X1) baseSp (-256),
    strD .W32 (gpr .W32 .X2) baseSp (-252)] ==
  [stpD .W32 (gpr .W32 .X1) (gpr .W32 .X2) baseSp (-256)]

#guard pairDirs [ldrD .W32 (gpr .W32 .X1) (baseReg .X10) 252,
    ldrD .W32 (gpr .W32 .X2) (baseReg .X10) 256] ==
  [ldpD .W32 (gpr .W32 .X1) (gpr .W32 .X2) (baseReg .X10) 252]

-- Greedy non-overlapping triple and skipping an unpaired prefix.
#guard pairDirs [strD .W64 (gpr .W64 .X1) baseSp 0,
    strD .W64 (gpr .W64 .X2) baseSp 8,
    strD .W64 (gpr .W64 .X3) baseSp 16] ==
  [stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 0,
   strD .W64 (gpr .W64 .X3) baseSp 16]

#guard pairDirs [strD .W64 (gpr .W64 .X0) baseSp 0,
    strD .W64 (gpr .W64 .X1) baseSp 24,
    strD .W64 (gpr .W64 .X2) baseSp 32] ==
  [strD .W64 (gpr .W64 .X0) baseSp 0,
   stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 24]

/-! ## 2. Negative hazard & boundary checks (`pairDirs` must leave untouched) -/

-- `LDP` destination overlap (`rt1 == rt2`, including `XZR`/`WZR`).
#guard let ds := [ldrD .W64 (gpr .W64 .X1) (baseReg .X10) 0,
    ldrD .W64 (gpr .W64 .X1) (baseReg .X10) 8]
  pairDirs ds == ds

#guard let ds := [ldrD .W32 (gpr .W32 .X3) baseSp 0,
    ldrD .W32 (gpr .W32 .X3) baseSp 4]
  pairDirs ds == ds

#guard let ds := [ldrD .W64 (zr .W64) baseSp 0, ldrD .W64 (zr .W64) baseSp 8]
  pairDirs ds == ds

-- `LDP` `rt1 == base` hazard (`W64` & `W32`, forward and reversed offset order).
#guard let ds := [ldrD .W64 (gpr .W64 .X10) (baseReg .X10) 0,
    ldrD .W64 (gpr .W64 .X11) (baseReg .X10) 8]
  pairDirs ds == ds

#guard let ds := [ldrD .W64 (gpr .W64 .X10) (baseReg .X10) 8,
    ldrD .W64 (gpr .W64 .X11) (baseReg .X10) 0]
  pairDirs ds == ds

#guard let ds := [ldrD .W32 (gpr .W32 .X10) (baseReg .X10) 0,
    ldrD .W32 (gpr .W32 .X11) (baseReg .X10) 4]
  pairDirs ds == ds

-- Out-of-range and unaligned offsets.
#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp (-520),
    strD .W64 (gpr .W64 .X2) baseSp (-512)]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 512,
    strD .W64 (gpr .W64 .X2) baseSp 520]
  pairDirs ds == ds

#guard let ds := [strD .W32 (gpr .W32 .X1) baseSp (-260),
    strD .W32 (gpr .W32 .X2) baseSp (-256)]
  pairDirs ds == ds

#guard let ds := [strD .W32 (gpr .W32 .X1) baseSp 256,
    strD .W32 (gpr .W32 .X2) baseSp 260]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 4,
    strD .W64 (gpr .W64 .X2) baseSp 12]
  pairDirs ds == ds

#guard let ds := [ldrD .W32 (gpr .W32 .X1) baseSp 2,
    ldrD .W32 (gpr .W32 .X2) baseSp 6]
  pairDirs ds == ds

-- Non-adjacent, equal offsets, different base, different width, or mixed load/store.
#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 0,
    strD .W64 (gpr .W64 .X2) baseSp 16]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 0,
    strD .W64 (gpr .W64 .X2) baseSp 0]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) (baseReg .X10) 0,
    strD .W64 (gpr .W64 .X2) (baseReg .X11) 8]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 0,
    strD .W32 (gpr .W32 .X2) baseSp 4]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 0,
    ldrD .W64 (gpr .W64 .X2) baseSp 8]
  pairDirs ds == ds

-- Non-`int64` expr, `.Pre`/`.Post`, `.reg` address modes, and intervening label/`NOP`.
#guard let aAdd : AddrExpr :=
    { base := baseSp, off := .imm { imm := .add (.int64 0) (.int64 8), index := none } }
  let ds : List Directive :=
    [strD .W64 (gpr .W64 .X1) baseSp 0, .instr ⟨.W64, .STR (gpr .W64 .X2) aAdd⟩]
  pairDirs ds == ds

#guard let aPre : AddrExpr :=
    { base := baseSp, off := .imm { imm := .int64 0, index := some .Pre } }
  let ds : List Directive :=
    [.instr ⟨.W64, .STR (gpr .W64 .X1) aPre⟩, strD .W64 (gpr .W64 .X2) baseSp 8]
  pairDirs ds == ds

#guard let aPost : AddrExpr :=
    { base := baseSp, off := .imm { imm := .int64 0, index := some .Post } }
  let ds : List Directive :=
    [.instr ⟨.W64, .STR (gpr .W64 .X1) aPost⟩, strD .W64 (gpr .W64 .X2) baseSp 8]
  pairDirs ds == ds

#guard let aReg : AddrExpr :=
    { base := baseSp
      off := .reg { reg := ⟨.W32, .low (.reg .X3) .W32⟩, ext := { type := .UXTW, amount := .E0 } } }
  let ds : List Directive :=
    [ldrD .W64 (gpr .W64 .X1) baseSp 0, .instr ⟨.W64, .LDR (gpr .W64 .X2) (.addr aReg)⟩]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 0, .label "L",
    strD .W64 (gpr .W64 .X2) baseSp 8]
  pairDirs ds == ds

#guard let ds := [strD .W64 (gpr .W64 .X1) baseSp 0, nopD,
    strD .W64 (gpr .W64 .X2) baseSp 8]
  pairDirs ds == ds

/-! ## 2b. Three-instruction `3 -> 2` indexed, constant-hoist, and commuting pairing checks -/

-- Indexed `3 -> 2` positive: `.W32`/`.W64`, `STR`/`LDR`, `LSL` (`zext=false`) and
-- `UXTW` (`zext=true`), both `+sc` (in-order) and `-sc` (reversed).
#guard pairDirs
    [ strIdxD .W32 (gpr .W32 .X3) .X1 .X2 false .E2
    , mkAddIdxX16 .X1 .X2 false .E2
    , strD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ] ==
  [ mkAddIdxX16 .X1 .X2 false .E2
  , stpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]

#guard pairDirs
    [ strIdxD .W64 (gpr .W64 .X3) .X1 .X2 false .E3
    , mkAddIdxX16 .X1 .X2 false .E3
    , strD .W64 (gpr .W64 .X4) (baseReg .X16) 8 ] ==
  [ mkAddIdxX16 .X1 .X2 false .E3
  , stpD .W64 (gpr .W64 .X3) (gpr .W64 .X4) (baseReg .X16) 0 ]

#guard pairDirs
    [ strIdxD .W32 (gpr .W32 .X3) .X1 .X2 true .E2
    , mkAddIdxX16 .X1 .X2 true .E2
    , strD .W32 (gpr .W32 .X4) (baseReg .X16) (-4) ] ==
  [ mkAddIdxX16 .X1 .X2 true .E2
  , stpD .W32 (gpr .W32 .X4) (gpr .W32 .X3) (baseReg .X16) (-4) ]

#guard pairDirs
    [ strIdxD .W64 (gpr .W64 .X3) .X1 .X2 true .E3
    , mkAddIdxX16 .X1 .X2 true .E3
    , strD .W64 (gpr .W64 .X4) (baseReg .X16) 8 ] ==
  [ mkAddIdxX16 .X1 .X2 true .E3
  , stpD .W64 (gpr .W64 .X3) (gpr .W64 .X4) (baseReg .X16) 0 ]

#guard pairDirs
    [ ldrIdxD .W32 (gpr .W32 .X3) .X1 .X2 false .E2
    , mkAddIdxX16 .X1 .X2 false .E2
    , ldrD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ] ==
  [ mkAddIdxX16 .X1 .X2 false .E2
  , ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]

#guard pairDirs
    [ ldrIdxD .W64 (gpr .W64 .X3) .X1 .X2 false .E3
    , mkAddIdxX16 .X1 .X2 false .E3
    , ldrD .W64 (gpr .W64 .X4) (baseReg .X16) (-8) ] ==
  [ mkAddIdxX16 .X1 .X2 false .E3
  , ldpD .W64 (gpr .W64 .X4) (gpr .W64 .X3) (baseReg .X16) (-8) ]

#guard pairDirs
    [ ldrIdxD .W32 (gpr .W32 .X3) .X1 .X2 true .E2
    , mkAddIdxX16 .X1 .X2 true .E2
    , ldrD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ] ==
  [ mkAddIdxX16 .X1 .X2 true .E2
  , ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]

#guard pairDirs
    [ ldrIdxD .W64 (gpr .W64 .X3) .X1 .X2 true .E3
    , mkAddIdxX16 .X1 .X2 true .E3
    , ldrD .W64 (gpr .W64 .X4) (baseReg .X16) 8 ] ==
  [ mkAddIdxX16 .X1 .X2 true .E3
  , ldpD .W64 (gpr .W64 .X3) (gpr .W64 .X4) (baseReg .X16) 0 ]

-- Indexed `3 -> 2` negative aliasing & flag-setting guards:
-- `t1 = rb` on `LDR`, `t1 = ri` on `LDR`, `t1 = X16` on `STR` and `LDR`, `t1 = t2` on `LDR`,
-- `rb = X16`, `ri = X16`, and flag-setting `ADDS_s`.
#guard let ds :=
    [ ldrIdxD .W32 (gpr .W32 .X1) .X1 .X2 false .E2
    , mkAddIdxX16 .X1 .X2 false .E2
    , ldrD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ]
  pairDirs ds == ds

#guard let ds :=
    [ ldrIdxD .W64 (gpr .W64 .X2) .X1 .X2 true .E3
    , mkAddIdxX16 .X1 .X2 true .E3
    , ldrD .W64 (gpr .W64 .X4) (baseReg .X16) 8 ]
  pairDirs ds == ds

#guard let ds :=
    [ strIdxD .W32 (gpr .W32 .X16) .X1 .X2 false .E2
    , mkAddIdxX16 .X1 .X2 false .E2
    , strD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ]
  pairDirs ds == ds

#guard let ds :=
    [ ldrIdxD .W64 (gpr .W64 .X16) .X1 .X2 false .E3
    , mkAddIdxX16 .X1 .X2 false .E3
    , ldrD .W64 (gpr .W64 .X4) (baseReg .X16) 8 ]
  pairDirs ds == ds

#guard let ds :=
    [ ldrIdxD .W32 (gpr .W32 .X3) .X1 .X2 false .E2
    , mkAddIdxX16 .X1 .X2 false .E2
    , ldrD .W32 (gpr .W32 .X3) (baseReg .X16) 4 ]
  pairDirs ds == ds

#guard let ds :=
    [ strIdxD .W32 (gpr .W32 .X3) .X16 .X2 false .E2
    , mkAddIdxX16 .X16 .X2 false .E2
    , strD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ]
  pairDirs ds == ds

#guard let ds :=
    [ strIdxD .W32 (gpr .W32 .X3) .X1 .X16 false .E2
    , mkAddIdxX16 .X1 .X16 false .E2
    , strD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ]
  pairDirs ds == ds

#guard let ds : List Directive :=
    [ strIdxD .W32 (gpr .W32 .X3) .X1 .X2 false .E2
    , .instr ⟨.W64, .ADDS_s (gpr .W64 .X16) (gpr .W64 .X1)
        { reg := gpr .W64 .X2, amount := 2, shift := .LSL }⟩
    , strD .W32 (gpr .W32 .X4) (baseReg .X16) 4 ]
  pairDirs ds == ds

-- Constant-load hoist `3 -> 2` (`MOVZ`/`MOVN`/`ORR_i` before `STR` pair) + negative guards.
#guard pairDirs
    [ strD .W32 (gpr .W32 .X3) (baseReg .X10) 0
    , movzD .X17 42
    , strD .W32 (gpr .W32 .X17) (baseReg .X10) 4 ] ==
  [ movzD .X17 42
  , stpD .W32 (gpr .W32 .X3) (gpr .W32 .X17) (baseReg .X10) 0 ]

#guard pairDirs
    [ strD .W64 (gpr .W64 .X3) baseSp 16
    , movnD .X17 0
    , strD .W64 (gpr .W64 .X17) baseSp 24 ] ==
  [ movnD .X17 0
  , stpD .W64 (gpr .W64 .X3) (gpr .W64 .X17) baseSp 16 ]

#guard pairDirs
    [ strD .W64 (gpr .W64 .X3) (baseReg .X10) 8
    , orriD .X17 0xFF
    , strD .W64 (gpr .W64 .X17) (baseReg .X10) 0 ] ==
  [ orriD .X17 0xFF
  , stpD .W64 (gpr .W64 .X17) (gpr .W64 .X3) (baseReg .X10) 0 ]

#guard let ds :=
    [ strD .W64 (gpr .W64 .X17) (baseReg .X10) 0
    , movzD .X17 1
    , strD .W64 (gpr .W64 .X17) (baseReg .X10) 8 ]
  pairDirs ds == ds

#guard let ds :=
    [ strD .W64 (gpr .W64 .X3) (baseReg .X10) 0
    , movzD .X10 1
    , strD .W64 (gpr .W64 .X4) (baseReg .X10) 8 ]
  pairDirs ds == ds

-- Non-contiguous commuting `LDR; LDR; LDR` and disjoint same-base `STR; STR; STR` + guards.
#guard pairDirs
    [ ldrD .W64 (gpr .W64 .X1) baseSp 0
    , ldrD .W64 (gpr .W64 .X2) baseSp 24
    , ldrD .W64 (gpr .W64 .X3) baseSp 8 ] ==
  [ ldrD .W64 (gpr .W64 .X2) baseSp 24
  , ldpD .W64 (gpr .W64 .X1) (gpr .W64 .X3) baseSp 0 ]

#guard pairDirs
    [ strD .W64 (gpr .W64 .X1) baseSp 0
    , strD .W64 (gpr .W64 .X2) baseSp 24
    , strD .W64 (gpr .W64 .X3) baseSp 8 ] ==
  [ strD .W64 (gpr .W64 .X2) baseSp 24
  , stpD .W64 (gpr .W64 .X1) (gpr .W64 .X3) baseSp 0 ]

-- `d1` writes `X10` (base of `d2`), so `d2` cannot hoist left; `d3` commutes left past `d2`
-- (`sinkMid = true`) so `d2` still reads the updated `X10`.
#guard pairDirs
    [ ldrD .W64 (gpr .W64 .X10) baseSp 0
    , ldrD .W64 (gpr .W64 .X2) (baseReg .X10) 0
    , ldrD .W64 (gpr .W64 .X3) baseSp 8 ] ==
  [ ldpD .W64 (gpr .W64 .X10) (gpr .W64 .X3) baseSp 0
  , ldrD .W64 (gpr .W64 .X2) (baseReg .X10) 0 ]

-- When `d3` also shares `d2`'s destination (`X2`), neither direction commutes -> untouched.
#guard let ds :=
    [ ldrD .W64 (gpr .W64 .X10) baseSp 0
    , ldrD .W64 (gpr .W64 .X2) (baseReg .X10) 0
    , ldrD .W64 (gpr .W64 .X2) baseSp 8 ]
  pairDirs ds == ds

#guard let ds :=
    [ strD .W64 (gpr .W64 .X1) (baseReg .X10) 0
    , strD .W64 (gpr .W64 .X2) (baseReg .X10) 4
    , strD .W64 (gpr .W64 .X3) (baseReg .X10) 8 ]
  pairDirs ds == ds

#guard let ds :=
    [ strD .W64 (gpr .W64 .X1) (baseReg .X10) 0
    , strD .W64 (gpr .W64 .X2) (baseReg .X11) 24
    , strD .W64 (gpr .W64 .X3) (baseReg .X10) 8 ]
  pairDirs ds == ds

/-! ## 3. `Arm64.AsmV2` `encodeInstr` / `decodeWord` roundtrip on paired instructions -/

private def rNoneLbl : String → Except String Int := fun _ => .error "none"
private def rNonePool : ConstExpr → Except String Int := fun _ => .error "none"

private def sampleStp64Neg : Instr :=
  ⟨.W64, .STP (gpr .W64 .X1) (gpr .W64 .X2) (mkUnindexedImm (baseReg .X10) (Int64.ofInt (-512)))⟩

private def sampleStp64SpMax : Instr :=
  ⟨.W64, .STP (zr .W64) (gpr .W64 .X3) (mkUnindexedImm baseSp (Int64.ofInt 504))⟩

private def sampleLdp32Gpr : Instr :=
  ⟨.W32, .LDP (gpr .W32 .X4) (gpr .W32 .X5) (mkUnindexedImm (baseReg .X10) (Int64.ofInt (-256)))⟩

private def sampleLdp32SpMax : Instr :=
  ⟨.W32, .LDP (gpr .W32 .X6) (gpr .W32 .X7) (mkUnindexedImm baseSp (Int64.ofInt 252))⟩

private theorem pair_roundtrip_of_ok (ins : Instr)
    (hok : (encodeInstr rNoneLbl rNonePool ins).isOk = true) :
    ∃ w, encodeInstr rNoneLbl rNonePool ins = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  cases he : encodeInstr rNoneLbl rNonePool ins with
  | error e => rw [he] at hok; cases hok
  | ok w =>
    have ⟨dec, hdec, hm⟩ := encodeInstr_sound rNoneLbl rNonePool 0 (fun _ => none) (fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins w he
    exact ⟨w, rfl, dec, hdec, hm⟩

theorem stp64Neg_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleStp64Neg = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleStp64Neg 0 (fun _ => none) (fun _ => none) :=
  pair_roundtrip_of_ok sampleStp64Neg (by decide)

theorem stp64SpMax_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleStp64SpMax = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleStp64SpMax 0 (fun _ => none) (fun _ => none) :=
  pair_roundtrip_of_ok sampleStp64SpMax (by decide)

theorem ldp32Gpr_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleLdp32Gpr = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleLdp32Gpr 0 (fun _ => none) (fun _ => none) :=
  pair_roundtrip_of_ok sampleLdp32Gpr (by decide)

theorem ldp32SpMax_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleLdp32SpMax = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleLdp32SpMax 0 (fun _ => none) (fun _ => none) :=
  pair_roundtrip_of_ok sampleLdp32SpMax (by decide)

private meta def checkPairedDirsRoundtrip (name : String) (dirs : List Directive) : MetaM Unit := do
  for d in dirs do
    match d with
    | .instr ins =>
      let w ← match encodeInstr (fun _ => .ok 0) (fun _ => .ok 0) ins with
        | .ok w => pure w
        | .error e => throwError "{name}: encodeInstr failed: {e}"
      if (decodeWord w).isNone then
        throwError "{name}: decodeWord returned none for {repr ins}"
    | _ => pure ()

run_meta do
  let pairedSamples := pairDirs
    [ strD .W64 (gpr .W64 .X2) (baseReg .X10) (-504)
    , strD .W64 (gpr .W64 .X1) (baseReg .X10) (-512)
    , ldrD .W64 (gpr .W64 .X3) baseSp 504
    , ldrD .W64 (gpr .W64 .X4) baseSp 512
    , strD .W32 (zr .W32) (baseReg .X10) (-256)
    , strD .W32 (zr .W32) (baseReg .X10) (-252)
    , ldrD .W32 (gpr .W32 .X5) baseSp 252
    , ldrD .W32 (gpr .W32 .X6) baseSp 256 ]
  if countDirs isStpD pairedSamples != 2 || countDirs isLdpD pairedSamples != 2 then
    throwError "pairedSamples expected 2 stp + 2 ldp, got {pairedSamples.length}"
  checkPairedDirsRoundtrip "pairedSamples" pairedSamples

/-! ## 4. Lowered code pairing, label preservation & binary roundtrip -/

private meta def readU32LE (bs : ByteArray) (off : Nat) : BitVec 32 :=
  let b0 := bs[off]!.toNat
  let b1 := bs[off + 1]!.toNat
  let b2 := bs[off + 2]!.toNat
  let b3 := bs[off + 3]!.toNat
  BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

meta def pairStructFn : Fn :=
  ⟨"pairStruct", [i64, i64, i64], [i64], fun _ _ (p, a, b, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 8)) fun (p8, ()) =>
    .store (.var a) (.var p) <|
    .store (.var b) (.var p8) <|
    .load i64 (.var p) fun v0 =>
    .load i64 (.var p8) fun v1 =>
    .let_ (op2 (.add i64) (.var v0) (.var v1)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

meta def pairLoadFn : Fn :=
  ⟨"pairLoad", [i64], [i64], fun _ _ (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 8)) fun (p8, ()) =>
    .load i64 (.var p) fun v0 =>
    .load i64 (.var p8) fun v1 =>
    .let_ (op2 (.add i64) (.var v0) (.var v1)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

meta def pairDescIdxLoadFn : Fn :=
  ⟨"pairDescIdxLoad", [i64, i64], [i32], fun _ _ (p, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var p) (.var sc)) fun (b, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4)) fun (b4, ()) =>
    .load i32 (.var b4) fun v1 =>
    .load i32 (.var b) fun v0 =>
    .let_ (op2 (.add i32) (.var v0) (.var v1)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

meta def pairDescIdxStoreFn : Fn :=
  ⟨"pairDescIdxStore", [i64, i64, i32, i32], [i64], fun _ _ (p, i, a, b, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var p) (.var sc)) fun (base, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 4)) fun (b4, ()) =>
    .store (.var a) (.var b4) <|
    .store (.var b) (.var base) <|
    .ret (.imm 0, ())⟩

-- Non-zero indexed displacements reject in `armAddrIdxValid` (zero `.X16` `add` traps).
#guard (armLoadAddrScr [] none i32 (.reg .X3)
  (.baseIdxDisp (.reg .X1) (.reg .X2) .s4 4)).isNone
#guard (armStoreAddrScr [] none i32 (.gpr (.reg .X3))
  (.baseIdxDisp (.reg .X1) (.reg .X2) .s4 4)).isNone
#guard (armLoadZextIdxAddrScr [] none i32 (.reg .X3) (.reg .X1) (.reg .X2) .s4 4).isNone
#guard (armStoreZextIdxAddrScr [] none i32 (.gpr (.reg .X3)) (.reg .X1) (.reg .X2) .s4 4).isNone

-- `armLeaArithScr` / `armLeaArithZextScr` (`rd := X5`, `disp = 0`) + descending/ascending
-- `.baseDisp` accesses (`#4`/`#0`) pair cleanly via `pairDirs` without touching `.X16`.
#guard match armLeaArithScr none 64 (some (.reg .X1)) (.reg .X2) .s4 0 (.reg .X5) with
  | some (ca, _, _) =>
    match armLoadAddrScr [] none i32 (.reg .X3) (.baseDisp (.reg .X5) 4),
          armLoadAddrScr [] none i32 (.reg .X4) (.baseDisp (.reg .X5) 0) with
    | some (c1, _, _, _), some (c2, _, _, _) =>
      pairDirs (ca ++ c1 ++ c2) ==
        [ .instr (armAddIdxShiftI false .X5 .X1 .X2 .s4)
        , ldpD .W32 (gpr .W32 .X4) (gpr .W32 .X3) (baseReg .X5) 0 ]
    | _, _ => false
  | none => false

#guard match armLeaArithScr none 64 (some (.reg .X1)) (.reg .X2) .s4 0 (.reg .X5) with
  | some (ca, _, _) =>
    match armStoreAddrScr [] none i32 (.gpr (.reg .X3)) (.baseDisp (.reg .X5) 4),
          armStoreAddrScr [] none i32 (.gpr (.reg .X4)) (.baseDisp (.reg .X5) 0) with
    | some (c1, _, _, _), some (c2, _, _, _) =>
      pairDirs (ca ++ c1 ++ c2) ==
        [ .instr (armAddIdxShiftI false .X5 .X1 .X2 .s4)
        , stpD .W32 (gpr .W32 .X4) (gpr .W32 .X3) (baseReg .X5) 0 ]
    | _, _ => false
  | none => false

#guard match armLeaArithScr none 64 (some (.reg .X1)) (.reg .X2) .s4 0 (.reg .X5) with
  | some (ca, _, _) =>
    match armLoadAddrScr [] none i32 (.reg .X3) (.baseDisp (.reg .X5) 0),
          armLoadAddrScr [] none i32 (.reg .X4) (.baseDisp (.reg .X5) 4) with
    | some (c1, _, _, _), some (c2, _, _, _) =>
      pairDirs (ca ++ c1 ++ c2) ==
        [ .instr (armAddIdxShiftI false .X5 .X1 .X2 .s4)
        , ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X5) 0 ]
    | _, _ => false
  | none => false

#guard match armLeaArithScr none 64 (some (.reg .X1)) (.reg .X2) .s4 0 (.reg .X5) with
  | some (ca, _, _) =>
    match armStoreAddrScr [] none i32 (.gpr (.reg .X3)) (.baseDisp (.reg .X5) 0),
          armStoreAddrScr [] none i32 (.gpr (.reg .X4)) (.baseDisp (.reg .X5) 4) with
    | some (c1, _, _, _), some (c2, _, _, _) =>
      pairDirs (ca ++ c1 ++ c2) ==
        [ .instr (armAddIdxShiftI false .X5 .X1 .X2 .s4)
        , stpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X5) 0 ]
    | _, _ => false
  | none => false

#guard match armLeaArithZextScr none (some (.reg .X1)) (.reg .X2) 2 0 (.reg .X5) with
  | some (ca, _, _) =>
    match armLoadAddrScr [] none i32 (.reg .X3) (.baseDisp (.reg .X5) 0),
          armLoadAddrScr [] none i32 (.reg .X4) (.baseDisp (.reg .X5) 4) with
    | some (c1, _, _, _), some (c2, _, _, _) =>
      pairDirs (ca ++ c1 ++ c2) ==
        [ .instr (armAddIdxShiftI true .X5 .X1 .X2 .s4)
        , ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X5) 0 ]
    | _, _ => false
  | none => false

#guard match armLeaArithZextScr none (some (.reg .X1)) (.reg .X2) 2 0 (.reg .X5) with
  | some (ca, _, _) =>
    match armStoreAddrScr [] none i32 (.gpr (.reg .X3)) (.baseDisp (.reg .X5) 0),
          armStoreAddrScr [] none i32 (.gpr (.reg .X4)) (.baseDisp (.reg .X5) 4) with
    | some (c1, _, _, _), some (c2, _, _, _) =>
      pairDirs (ca ++ c1 ++ c2) ==
        [ .instr (armAddIdxShiftI true .X5 .X1 .X2 .s4)
        , stpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X5) 0 ]
    | _, _ => false
  | none => false

-- Hardware `disp = 0` indexed `LDR`/`STR` (`LSL` & `UXTW`) + `ADD X16` + `[X16, #4]`
-- pairs via `pairStep3Idx?`.
#guard match armLoadAddrScr [] none i32 (.reg .X3) (.baseIdxDisp (.reg .X1) (.reg .X2) .s4 0),
          armLoadAddrScr [] none i32 (.reg .X4) (.baseDisp (.reg .X16) 4) with
  | some (c1, _, _, _), some (c2, _, _, _) =>
    pairDirs (c1 ++ [.instr (armAddIdxShiftI false .X16 .X1 .X2 .s4)] ++ c2) ==
      [ .instr (armAddIdxShiftI false .X16 .X1 .X2 .s4)
      , ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]
  | _, _ => false

#guard match armStoreAddrScr [] none i32 (.gpr (.reg .X3))
            (.baseIdxDisp (.reg .X1) (.reg .X2) .s4 0),
          armStoreAddrScr [] none i32 (.gpr (.reg .X4)) (.baseDisp (.reg .X16) 4) with
  | some (c1, _, _, _), some (c2, _, _, _) =>
    pairDirs (c1 ++ [.instr (armAddIdxShiftI false .X16 .X1 .X2 .s4)] ++ c2) ==
      [ .instr (armAddIdxShiftI false .X16 .X1 .X2 .s4)
      , stpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]
  | _, _ => false

#guard match armLoadZextIdxAddrScr [] none i32 (.reg .X3) (.reg .X1) (.reg .X2) .s4 0,
          armLoadAddrScr [] none i32 (.reg .X4) (.baseDisp (.reg .X16) 4) with
  | some (c1, _, _, _), some (c2, _, _, _) =>
    pairDirs (c1 ++ [.instr (armAddIdxShiftI true .X16 .X1 .X2 .s4)] ++ c2) ==
      [ .instr (armAddIdxShiftI true .X16 .X1 .X2 .s4)
      , ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]
  | _, _ => false

#guard match armStoreZextIdxAddrScr [] none i32 (.gpr (.reg .X3)) (.reg .X1) (.reg .X2) .s4 0,
          armStoreAddrScr [] none i32 (.gpr (.reg .X4)) (.baseDisp (.reg .X16) 4) with
  | some (c1, _, _, _), some (c2, _, _, _) =>
    pairDirs (c1 ++ [.instr (armAddIdxShiftI true .X16 .X1 .X2 .s4)] ++ c2) ==
      [ .instr (armAddIdxShiftI true .X16 .X1 .X2 .s4)
      , stpD .W32 (gpr .W32 .X3) (gpr .W32 .X4) (baseReg .X16) 0 ]
  | _, _ => false

meta def pairAscIdxLoadFn : Fn :=
  ⟨"pairAscIdxLoad", [i64, i64], [i32], fun _ _ (p, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var p) (.var sc)) fun (b, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4)) fun (b4, ()) =>
    .load i32 (.var b) fun v0 =>
    .load i32 (.var b4) fun v1 =>
    .let_ (op2 (.add i32) (.var v0) (.var v1)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

meta def pairAscIdxStoreFn : Fn :=
  ⟨"pairAscIdxStore", [i64, i64, i32, i32], [i64], fun _ _ (p, i, a, b, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var p) (.var sc)) fun (base, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 4)) fun (b4, ()) =>
    .store (.var a) (.var base) <|
    .store (.var b) (.var b4) <|
    .ret (.imm 0, ())⟩

#guard armChk [pairStructFn, pairLoadFn, pairDescIdxLoadFn, pairDescIdxStoreFn,
    pairAscIdxLoadFn, pairAscIdxStoreFn]
#guard (pairDirs (armCode [pairStructFn, pairLoadFn])).filterMap dirLabelOf? ==
  (armCode [pairStructFn, pairLoadFn]).filterMap dirLabelOf?

private meta def armIsaUnpaired : Isa := { armIsa with postPair? := some armLayoutDirs }

run_meta do
  let core22 := Examples.Kissat.Src.Dimacs.fns ++ Examples.Kissat.Src.Arena.fns ++
    Examples.Kissat.Src.Heap.fns ++ Examples.Kissat.Src.Backtrack.fns
  let fns := core22 ++ [pairStructFn, pairLoadFn]
  let orig := armCodeWith armIsaUnpaired fns
  let paired := armCode fns
  if paired != pairDirs orig then
    throwError "compileModule armIsa did not match pairDirs of unpaired output"
  if paired.filterMap dirLabelOf? != orig.filterMap dirLabelOf? then
    throwError "pairDirs altered label sequence"
  let stpPaired := countDirs isStpD paired - countDirs isStpD orig
  let ldpPaired := countDirs isLdpD paired - countDirs isLdpD orig
  if paired.length ≥ orig.length || (stpPaired + ldpPaired == 0) then
    throwError "expected pairDirs compression (orig={orig.length}, paired={paired.length})"
  for (fn, wantStp, wantLdp) in
      [ (pairStructFn, true, false), (pairLoadFn, false, true)
      , (pairDescIdxStoreFn, true, false), (pairDescIdxLoadFn, false, true)
      , (pairAscIdxStoreFn, true, false), (pairAscIdxLoadFn, false, true) ] do
    let h := Fn.computeHints armIsa armLegalTarget fn
    let fnOut ← match compileFn armIsa armLegalTarget h fn with
      | .ok ds => pure ds
      | .error e => throwError "compileFn armIsa failed on {fn.name}: {e}"
    let flatOut ← match compileFlatFn armIsa armLegalTarget h (Driver.toFlatFn fn) with
      | .ok ds => pure ds
      | .error e => throwError "compileFlatFn armIsa failed on {fn.name}: {e}"
    if wantStp && countDirs isStpD fnOut == 0 then
      throwError "compileFn armIsa did not emit STP on {fn.name}"
    if wantLdp && countDirs isLdpD fnOut == 0 then
      throwError "compileFn armIsa did not emit LDP on {fn.name}"
    if flatOut != fnOut then
      throwError "compileFlatFn armIsa disagreed with compileFn armIsa on {fn.name}"
  let globals := fns.map (·.name)
  let lm ← match lowerDirectives globals paired false true with
    | .ok o => pure o
    | .error e => throwError "lowerDirectives failed on paired KissatSrc+pairStruct: {e}"
  let text := lm.blob.bytes
  let mut off := 0
  while off < lm.blob.codeEnd do
    let w := readU32LE text off
    if (decodeWord w).isNone then
      throwError "decodeWord failed at paired+0x{off}: {w}"
    off := off + 4
  IO.println (s!"OK (Arm64IselPairTest): orig={orig.length}, paired={paired.length}, " ++
    s!"+stp={stpPaired}, +ldp={ldpPaired}")

/-! ## 4b. Wave-9 Peepholes (`pairDupAddIdxClob?`, `pairDupAddIdxSame?`, `pairStep3Add?`,
`selfOrrStep?` 64->32 ALU + `UBFM` `lsr`) & `Arm64.AsmV2` Encode/Decode Roundtrip -/

def addIdxLslD (rd rb ri : XReg) (sh : Int) : Directive :=
  .instr ⟨.W64, .ADD_s (gpr .W64 rd) (gpr .W64 rb)
    { reg := gpr .W64 ri, amount := Int64.ofInt sh, shift := .LSL }⟩

def addIdxUxtwD (rd rb ri : XReg) (amt : ExtendAmount) : Directive :=
  .instr ⟨.W64, .ADD_e (baseReg rd) (baseReg rb)
    (.ext { reg := ⟨.W32, gpr .W32 ri⟩, ext := { type := .UXTW, amount := amt } })⟩

-- 1a. `pairDupAddIdxClob?`: `kissat_minimize_literal` (`244ccc..244cd8`), `4 -> 2`
#guard pairDirs [addIdxLslD .X3 .X10 .X1 3, ldrD .W32 (gpr .W32 .X3) (baseReg .X3) 0,
    addIdxLslD .X5 .X10 .X1 3, ldrD .W32 (gpr .W32 .X7) (baseReg .X5) 4] ==
  [addIdxLslD .X5 .X10 .X1 3, ldpD .W32 (gpr .W32 .X3) (gpr .W32 .X7) (baseReg .X5) 0]

-- 1b. `pairDupAddIdxClob?`: `kissat_pop_watch` (`rd2 == rb`!), `4 -> 2`
#guard pairDirs [addIdxLslD .X5 .X8 .X1 3, ldrD .W32 (gpr .W32 .X5) (baseReg .X5) 0,
    addIdxLslD .X8 .X8 .X1 3, ldrD .W32 (gpr .W32 .X6) (baseReg .X8) 4] ==
  [addIdxLslD .X8 .X8 .X1 3, ldpD .W32 (gpr .W32 .X5) (gpr .W32 .X6) (baseReg .X8) 0]

-- 1c. `pairDupAddIdxClob?`: `UXTW` variant (`kissat_has_binary`), `4 -> 2`
#guard pairDirs [addIdxUxtwD .X0 .X3 .X4 .E3, ldrD .W32 (gpr .W32 .X0) (baseReg .X0) 0,
    addIdxUxtwD .X3 .X3 .X4 .E3, ldrD .W32 (gpr .W32 .X4) (baseReg .X3) 4] ==
  [addIdxUxtwD .X3 .X3 .X4 .E3, ldpD .W32 (gpr .W32 .X0) (gpr .W32 .X4) (baseReg .X3) 0]

-- 1d. `pairDupAddIdxClob?` negative: `rd1 == rb` must NOT fire
#guard pairDupAddIdxClob? [addIdxLslD .X8 .X8 .X1 3, ldrD .W32 (gpr .W32 .X8) (baseReg .X8) 0,
    addIdxLslD .X5 .X8 .X1 3, ldrD .W32 (gpr .W32 .X6) (baseReg .X5) 4] == none

-- 1e. `pairDupAddIdxClob?` negative: duplicate `LDP` dest (`t1 == t2`) must NOT fire
#guard pairDupAddIdxClob? [addIdxLslD .X5 .X8 .X1 3, ldrD .W32 (gpr .W32 .X5) (baseReg .X5) 0,
    addIdxLslD .X8 .X8 .X1 3, ldrD .W32 (gpr .W32 .X5) (baseReg .X8) 4] == none

-- 2a. `pairDupAddIdxSame?`: same `rd` adjacent `LDR` (`kissat_prioritize_binaries`), `4 -> 2`
#guard pairDirs [addIdxLslD .X1 .X14 .X11 3, ldrD .W32 (gpr .W32 .X4) (baseReg .X1) 0,
    addIdxLslD .X1 .X14 .X11 3, ldrD .W32 (gpr .W32 .X5) (baseReg .X1) 4] ==
  [addIdxLslD .X1 .X14 .X11 3, ldpD .W32 (gpr .W32 .X4) (gpr .W32 .X5) (baseReg .X1) 0]

-- 2b. `pairDupAddIdxSame?`: same `rd` adjacent `STR`, `4 -> 2`
#guard pairDirs [addIdxLslD .X1 .X14 .X11 3, strD .W32 (gpr .W32 .X4) (baseReg .X1) 0,
    addIdxLslD .X1 .X14 .X11 3, strD .W32 (gpr .W32 .X5) (baseReg .X1) 4] ==
  [addIdxLslD .X1 .X14 .X11 3, stpD .W32 (gpr .W32 .X4) (gpr .W32 .X5) (baseReg .X1) 0]

-- 2c. `pairDupAddIdxSame?`: gapped redundant `ADD_idx` (`forward_subsume`), `5 -> 4`
#guard pairDirs [addIdxLslD .X9 .X19 .X2 3, ldrD .W32 (gpr .W32 .X0) (baseReg .X9) 0,
    strD .W32 (gpr .W32 .X0) (baseReg .X4) 0, addIdxLslD .X9 .X19 .X2 3,
    ldrD .W32 (gpr .W32 .X0) (baseReg .X9) 4] ==
  [addIdxLslD .X9 .X19 .X2 3, ldrD .W32 (gpr .W32 .X0) (baseReg .X9) 0,
   strD .W32 (gpr .W32 .X0) (baseReg .X4) 0, ldrD .W32 (gpr .W32 .X0) (baseReg .X9) 4]

-- 2d. `pairDupAddIdxSame?` negative: intervening write to `rb` must NOT fire
#guard pairDupAddIdxSame? [addIdxLslD .X9 .X19 .X2 3, ldrD .W32 (gpr .W32 .X19) (baseReg .X9) 0,
    addIdxLslD .X9 .X19 .X2 3, ldrD .W32 (gpr .W32 .X0) (baseReg .X9) 4] == none

-- 3a. `pairStep3Add?`: nonzero offset on `[rd, #4]` rebased to `[rb, #16]`
#guard pairDirs [mkAddImm64 .X2 .X4 12, strD .W32 (gpr .W32 .X23) (baseReg .X2) 4,
    strD .W32 (gpr .W32 .X6) (baseReg .X4) 20] ==
  [mkAddImm64 .X2 .X4 12, stpD .W32 (gpr .W32 .X23) (gpr .W32 .X6) (baseReg .X4) 16]

-- 3b. `pairStep3Add?`: reverse order `STR` (`[rb, #16]` then `[rd, #0]`)
#guard pairDirs [mkAddImm64 .X2 .X4 12, strD .W32 (gpr .W32 .X6) (baseReg .X4) 16,
    strD .W32 (gpr .W32 .X23) (baseReg .X2) 0] ==
  [mkAddImm64 .X2 .X4 12, stpD .W32 (gpr .W32 .X23) (gpr .W32 .X6) (baseReg .X4) 12]

-- 3c. `pairStep3Add?`: reverse order `LDR` (`[rb, #16]` then `[rd, #0]`)
#guard pairDirs [mkAddImm64 .X2 .X4 12, ldrD .W32 (gpr .W32 .X6) (baseReg .X4) 16,
    ldrD .W32 (gpr .W32 .X23) (baseReg .X2) 0] ==
  [mkAddImm64 .X2 .X4 12, ldpD .W32 (gpr .W32 .X23) (gpr .W32 .X6) (baseReg .X4) 12]

-- 3d. `pairStep3Add?` negative: reverse order `LDR` clobbering `rd` must NOT fire
#guard pairStep3Add? (mkAddImm64 .X2 .X4 12) (ldrD .W32 (gpr .W32 .X2) (baseReg .X4) 16)
    (ldrD .W32 (gpr .W32 .X23) (baseReg .X2) 0) == none

-- 4a. `selfOrrStep?`: 64->32 `ADD_e .imm`, `SUB_e .imm`, `ADD_e .UXTW`, `ADD_s`/`ORR_s`/`ORR_i`,
-- and `UBFM` `lsr` narrowing
#guard pairDirs [mkAddImm64 .X2 .X0 1, mkSelfMov32 .X2] ==
  [.instr ⟨.W32, .ADD_e (.low (.reg .X2) .W32) (.low (.reg .X0) .W32)
    (.imm { imm := .int64 1, shift := .S0 })⟩]
#guard pairDirs [mkSubImm64 .X2 .X0 1, mkSelfMov32 .X2] ==
  [.instr ⟨.W32, .SUB_e (.low (.reg .X2) .W32) (.low (.reg .X0) .W32)
    (.imm { imm := .int64 1, shift := .S0 })⟩]
#guard pairDirs [addIdxUxtwD .X24 .X24 .X0 .E0, mkSelfMov32 .X24] ==
  [.instr ⟨.W32, .ADD_s (gpr .W32 .X24) (gpr .W32 .X24)
    { reg := gpr .W32 .X0, amount := 0, shift := .LSL }⟩]
#guard pairDirs [.instr ⟨.W64, .ORR_s (gpr .W64 .X1) (gpr .W64 .X24)
    { reg := gpr .W64 .X28, amount := 1, shift := .LSL }⟩, mkSelfMov32 .X1] ==
  [.instr ⟨.W32, .ORR_s (gpr .W32 .X1) (gpr .W32 .X24)
    { reg := gpr .W32 .X28, amount := 1, shift := .LSL }⟩]
#guard pairDirs [.instr ⟨.W64, .ORR_i (baseReg .X0) (gpr .W64 .X8) (.int64 1)⟩,
    mkSelfMov32 .X0] ==
  [.instr ⟨.W32, .ORR_i (.low (.reg .X0) .W32) (gpr .W32 .X8) (.int64 1)⟩]
#guard pairDirs [.instr ⟨.W64, .UBFM (gpr .W64 .X0) (gpr .W64 .X0) 16 63⟩, mkSelfMov32 .X0] ==
  [.instr ⟨.W64, .UBFM (gpr .W64 .X0) (gpr .W64 .X0) 16 47⟩]
-- Negative: `ADD_s` with `amount = 32` or `LSR` must NOT narrow
#guard selfOrrStep? (.instr ⟨.W64, .ADD_s (gpr .W64 .X1) (gpr .W64 .X2)
    { reg := gpr .W64 .X3, amount := 32, shift := .LSL }⟩) (mkSelfMov32 .X1) == none
#guard selfOrrStep? (.instr ⟨.W64, .ADD_s (gpr .W64 .X1) (gpr .W64 .X2)
    { reg := gpr .W64 .X3, amount := 1, shift := .LSR }⟩) (mkSelfMov32 .X1) == none

-- 4b. `Arm64.AsmV2` encode + decode roundtrip for ALL new Wave-9 peephole outputs
run_meta do
  let wave9Seq : List Directive :=
    pairDirs [addIdxLslD .X3 .X10 .X1 3, ldrD .W32 (gpr .W32 .X3) (baseReg .X3) 0,
              addIdxLslD .X5 .X10 .X1 3, ldrD .W32 (gpr .W32 .X7) (baseReg .X5) 4] ++
    pairDirs [addIdxUxtwD .X0 .X3 .X4 .E3, ldrD .W32 (gpr .W32 .X0) (baseReg .X0) 0,
              addIdxUxtwD .X3 .X3 .X4 .E3, ldrD .W32 (gpr .W32 .X4) (baseReg .X3) 4] ++
    pairDirs [addIdxLslD .X1 .X14 .X11 3, strD .W32 (gpr .W32 .X4) (baseReg .X1) 0,
              addIdxLslD .X1 .X14 .X11 3, strD .W32 (gpr .W32 .X5) (baseReg .X1) 4] ++
    pairDirs [mkAddImm64 .X2 .X4 12, strD .W32 (gpr .W32 .X6) (baseReg .X4) 16,
              strD .W32 (gpr .W32 .X23) (baseReg .X2) 0] ++
    pairDirs [mkAddImm64 .X2 .X0 1, mkSelfMov32 .X2] ++
    pairDirs [mkSubImm64 .X2 .X0 1, mkSelfMov32 .X2] ++
    pairDirs [addIdxUxtwD .X24 .X24 .X0 .E0, mkSelfMov32 .X24] ++
    pairDirs [.instr ⟨.W64, .ADD_s (gpr .W64 .X0) (gpr .W64 .X0)
                { reg := gpr .W64 .X24, amount := 0, shift := .LSL }⟩, mkSelfMov32 .X0] ++
    pairDirs [.instr ⟨.W64, .SUB_s (gpr .W64 .X0) (gpr .W64 .X0)
                { reg := gpr .W64 .X20, amount := 0, shift := .LSL }⟩, mkSelfMov32 .X0] ++
    pairDirs [.instr ⟨.W64, .ORR_s (gpr .W64 .X1) (gpr .W64 .X24)
                { reg := gpr .W64 .X28, amount := 1, shift := .LSL }⟩, mkSelfMov32 .X1] ++
    pairDirs [.instr ⟨.W64, .ORR_i (baseReg .X0) (gpr .W64 .X8) (.int64 1)⟩, mkSelfMov32 .X0] ++
    pairDirs [.instr ⟨.W64, .UBFM (gpr .W64 .X0) (gpr .W64 .X0) 16 63⟩, mkSelfMov32 .X0]
  let lm ← match lowerDirectives ["wave9_test"] (.label "wave9_test" :: wave9Seq) false true with
    | .ok o => pure o
    | .error e => throwError "lowerDirectives failed on Wave-9 peephole outputs: {e}"
  let mut off := 0
  while off < lm.blob.codeEnd do
    let w := readU32LE lm.blob.bytes off
    if (decodeWord w).isNone then
      throwError "decodeWord failed on Wave-9 output at +0x{off}: {w}"
    off := off + 4
  IO.println s!"OK (Wave-9 AsmV2 roundtrip): {wave9Seq.length} directives, {lm.blob.codeEnd} bytes"

/-! ## 5. End-to-end semantic correctness witness & axiom audit (`<= std3`) -/

theorem armTarget_postPairOk : PostPairOk armTarget := inferInstance

theorem arm64_lowerFn_pair_correct (host : armMach.Host) (hints : armIsa.Hints) (E : Rega.Ext)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf)
    (hl : Rega.lowerFn armIsa hints E f = .ok origCode)
    (hc : (pairDirs origCode).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armIsa hints E ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armIsa hints E + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n) :
    armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  lowerFn_pair_correct host hints E f Γ n nX bound hwf hl hc hu hfr hn hcal hex

#assert_std3 LeanQbe.T.Arm64.pairDirs_filterMap_label
#assert_std3 LeanQbe.T.Arm64.label_mem_pairDirs_iff
#assert_std3 LeanQbe.T.Arm64.pairStep3_effects_iff
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_correct
#assert_std3 LeanQbeTest.T.Arm64IselPairTest.stp64Neg_roundtrip
#assert_std3 LeanQbeTest.T.Arm64IselPairTest.ldp32Gpr_roundtrip
#assert_std3 LeanQbeTest.T.Arm64IselPairTest.armTarget_postPairOk
#assert_std3 LeanQbeTest.T.Arm64IselPairTest.arm64_lowerFn_pair_correct

end LeanQbeTest.T.Arm64IselPairTest
