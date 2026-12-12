/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.IselPair
import LeanQbe.T.Arm64.IselPairLemmas5
import LeanQbe.T.Arm64.BlockLayoutLemmas
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.SpillEmit
import LeanQbe.T.MainFlat
import LeanQbe.T.Driver
import LeanQbeTest.T.KissatSrcCorpusCommon
import LeanQbeTest.T.Arm64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.IselPair
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.SpillEmit
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# AArch64 Wave-3 PR-A9 Generalized `LDP`/`STP` Pairing & Anchoring Tests

Verifies:
1. Stack-slot move ordering (`Spill.sortParSlotMoves`) sorting non-overlapping `.st`/`.ld` runs
   by ascending slot index while preserving aliasing boundaries.
2. Bounded `k ≤ 6` commuting scan and 2-pass windowed pairing (`pairWindow?` / `pairGapSplit?`)
   across ALU ops, disjoint same-base memory ops, `LDP`/`STP`, and non-pair loads + negative
   RAW/WAR/WAW/aliasing/control-flow guards.
3. Duplicate `ADD_s`/`ADD_e` indexed-address CSE + `LDP`/`STP` pairing (`pairDupAddIdx?`),
   including the `kissat_search_propagate` `ad20..ad30` pattern, `r2 == rd2` mov elision,
   `STR` variants, and negative clobber guards.
4. Out-of-range struct-cluster anchoring Modes 3A (self-anchored `LDR`), 3B (killed-register
   anchor), and 3C (reversible `ADD`/`SUB` anchor) + negative range/net-savings guards.
5. `Arm64.AsmV2` `encodeInstr` / `decodeWord` roundtrip verification on every emitted A9
   instruction and compiled functions + `#print axioms` audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64A9LdpStpTest

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.Arm64DirPreds

/-! ## Helpers -/

def gpr (w : RegWidth) (r : XReg) : RegOrZr w := .low (.reg r) w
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

def addImmD (d rn : XReg) (imm : Int) : Directive :=
  mkAddImm64 d rn (Int64.ofInt imm)

def subImmD (d rn : XReg) (imm : Int) : Directive :=
  mkSubImm64 d rn (Int64.ofInt imm)

def addUxtwD (rd rb ri : XReg) (amt : ExtendAmount) : Directive :=
  .instr ⟨.W64, .ADD_e (baseReg rd) (baseReg rb)
    (.ext { reg := ⟨.W32, gpr .W32 ri⟩, ext := { type := .UXTW, amount := amt } })⟩

def addLslD (rd rb ri : XReg) (sh : Int) : Directive :=
  .instr ⟨.W64, .ADD_s (gpr .W64 rd) (gpr .W64 rb)
    { reg := gpr .W64 ri, amount := Int64.ofInt sh, shift := .LSL }⟩

def add32D (rd r1 r2 : XReg) : Directive :=
  .instr ⟨.W32, .ADD_s (gpr .W32 rd) (gpr .W32 r1)
    { reg := gpr .W32 r2, amount := 0, shift := .LSL }⟩

def movzD (d : XReg) (imm : Int) : Directive :=
  .instr ⟨.W64, .MOVZ (gpr .W64 d) (.int64 (Int64.ofInt imm)) .LSL0⟩

def ldrbD (d rb : XReg) (off : Int) : Directive :=
  .instr ⟨.W32, .LDRB (gpr .W32 d) (mkUnindexedImm (baseReg rb) (Int64.ofInt off))⟩

def retD : Directive := .instr ⟨.W64, .RET (gpr .W64 .X30)⟩

def isStpD : Directive → Bool
  | .instr ⟨_, .STP ..⟩ => true
  | _ => false

def isLdpD : Directive → Bool
  | .instr ⟨_, .LDP ..⟩ => true
  | _ => false

/-! ## 1. Ascending Stack-Slot Move Ordering (`Spill.sortParSlotMoves`) -/

#guard
  let mvs : List armIsa.Move :=
    [.st 3 (.reg .X4), .st 0 (.reg .X1), .st 2 (.reg .X3), .st 1 (.reg .X2)]
  Spill.sortParSlotMoves mvs ==
    [.st 0 (.reg .X1), .st 1 (.reg .X2), .st 2 (.reg .X3), .st 3 (.reg .X4)]

#guard
  let mvs : List armIsa.Move :=
    [.ld (.reg .X4) 3, .ld (.reg .X1) 0, .ld (.reg .X2) 1, .ld (.reg .X3) 2]
  Spill.sortParSlotMoves mvs ==
    [.ld (.reg .X1) 0, .ld (.reg .X2) 1, .ld (.reg .X3) 2, .ld (.reg .X4) 3]

-- Aliasing boundary: duplicate slot `.st` or duplicate dest `.ld` splits the run.
#guard
  let mvs : List armIsa.Move :=
    [.st 2 (.reg .X3), .st 0 (.reg .X1), .st 2 (.reg .X5), .st 1 (.reg .X2)]
  Spill.sortParSlotMoves mvs ==
    [.st 0 (.reg .X1), .st 2 (.reg .X3), .st 1 (.reg .X2), .st 2 (.reg .X5)]

-- Mixed `.st`, `.mov`, and `.ld` keep phase boundaries intact while sorting each run.
#guard
  let mvs : List armIsa.Move :=
    [.st 4 (.reg .X2), .st 3 (.reg .X1), .mov (.reg .X9) (.reg .X0),
     .ld (.reg .X7) 6, .ld (.reg .X6) 5]
  Spill.sortParSlotMoves mvs ==
    [.st 3 (.reg .X1), .st 4 (.reg .X2), .mov (.reg .X9) (.reg .X0),
     .ld (.reg .X6) 5, .ld (.reg .X7) 6]

/-! ## 2. Bounded `k ≤ 6` Commuting Scan & 2-Pass `pairWindow?` -/

-- Gap k=2 ALU instructions between matching W64 stores (sinks mid so rest can keep pairing).
#guard pairDirs
    [ strD .W64 (gpr .W64 .X1) baseSp 0
    , add32D .X5 .X6 .X7
    , add32D .X8 .X5 .X7
    , strD .W64 (gpr .W64 .X2) baseSp 8 ] ==
  [ stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 0
  , add32D .X5 .X6 .X7
  , add32D .X8 .X5 .X7 ]

-- Gap k=3 ALU where `c2` depends on `mid` (`X2` written by `add32D`), so `c1` commutes right.
#guard pairDirs
    [ strD .W64 (gpr .W64 .X1) baseSp 0
    , add32D .X2 .X6 .X7
    , add32D .X8 .X2 .X7
    , strD .W64 (gpr .W64 .X2) baseSp 8 ] ==
  [ add32D .X2 .X6 .X7
  , add32D .X8 .X2 .X7
  , stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 0 ]

-- Gap k=6 ALU instructions (maximum commuting window).
#guard
  let mid := [ add32D .X10 .X11 .X12, add32D .X13 .X10 .X12, add32D .X14 .X13 .X12
             , add32D .X15 .X14 .X12, add32D .X9 .X15 .X12, add32D .X8 .X9 .X12 ]
  let orig := strD .W64 (gpr .W64 .X1) baseSp 16 :: mid ++ [strD .W64 (gpr .W64 .X2) baseSp 24]
  pairDirs orig == stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 16 :: mid

-- Load-load commuting across a non-pair narrow load (`LDRB`) on a distinct base!
#guard pairDirs
    [ ldrD .W32 (gpr .W32 .X1) (baseReg .X10) 0
    , ldrbD .X5 .X11 3
    , ldrD .W32 (gpr .W32 .X2) (baseReg .X10) 4 ] ==
  [ ldpD .W32 (gpr .W32 .X1) (gpr .W32 .X2) (baseReg .X10) 0
  , ldrbD .X5 .X11 3 ]

-- 2-pass `pairWindow?` interleaving `[#0, #24, #8, #32]` -> TWO `STP`s!
#guard pairDirs
    [ strD .W64 (gpr .W64 .X1) baseSp 0
    , strD .W64 (gpr .W64 .X3) baseSp 24
    , strD .W64 (gpr .W64 .X2) baseSp 8
    , strD .W64 (gpr .W64 .X4) baseSp 32 ] ==
  [ stpD .W64 (gpr .W64 .X1) (gpr .W64 .X2) baseSp 0
  , stpD .W64 (gpr .W64 .X3) (gpr .W64 .X4) baseSp 24 ]

-- Negative hazard guards:
-- (a) ALU reads `LDR` destination (`X1`) AND writes `X2` base -> neither direction commutes!
#guard
  let ds :=
    [ ldrD .W64 (gpr .W64 .X1) (baseReg .X10) 0
    , add32D .X10 .X1 .X7
    , ldrD .W64 (gpr .W64 .X2) (baseReg .X10) 8 ]
  pairDirs ds == ds

-- (b) Overlapping same-base store between two loads must NOT commute.
#guard
  let ds :=
    [ ldrD .W64 (gpr .W64 .X1) baseSp 0
    , strD .W64 (gpr .W64 .X5) baseSp 4
    , ldrD .W64 (gpr .W64 .X2) baseSp 8 ]
  pairDirs ds == ds

-- (c) Different non-SP bases with a store must NOT commute (potential heap aliasing).
#guard
  let ds :=
    [ strD .W64 (gpr .W64 .X1) (baseReg .X10) 0
    , ldrD .W64 (gpr .W64 .X5) (baseReg .X11) 0
    , strD .W64 (gpr .W64 .X2) (baseReg .X10) 8 ]
  pairDirs ds == ds

-- (d) Branch / label between candidates must NOT be crossed.
#guard
  let ds :=
    [ strD .W64 (gpr .W64 .X1) baseSp 0
    , .instr ⟨.W64, .CBZ (gpr .W64 .X5) (.label "L")⟩
    , strD .W64 (gpr .W64 .X2) baseSp 8 ]
  pairDirs ds == ds

/-! ## 3. Duplicate `ADD_idx` CSE + Pairing (`pairDupAddIdx?`) -/

-- Exact `kissat_search_propagate` `ad20..ad30` pattern (`uxtw #2`): saves 1 insn + emits `LDP`.
#guard pairDirs
    [ addUxtwD .X4 .X1 .X0 .E2
    , ldrD .W32 (gpr .W32 .X2) (baseReg .X4) 0
    , addUxtwD .X7 .X1 .X0 .E2
    , ldrD .W32 (gpr .W32 .X3) (baseReg .X7) 4 ] ==
  [ addUxtwD .X4 .X1 .X0 .E2
  , ldpD .W32 (gpr .W32 .X2) (gpr .W32 .X3) (baseReg .X4) 0
  , mkMov64 .X7 .X4 ]

-- `r2 == rd2` (`X7` overwritten by second `LDR`): elides `mov` completely (saves 2 insns!).
#guard pairDirs
    [ addLslD .X4 .X1 .X0 3
    , ldrD .W64 (gpr .W64 .X2) (baseReg .X4) 0
    , addLslD .X7 .X1 .X0 3
    , ldrD .W64 (gpr .W64 .X7) (baseReg .X7) 8 ] ==
  [ addLslD .X4 .X1 .X0 3
  , ldpD .W64 (gpr .W64 .X2) (gpr .W64 .X7) (baseReg .X4) 0 ]

-- `STR` variant where `s2 == rd2`: `mkMov64` placed BEFORE `STP` so `X7` holds address!
#guard pairDirs
    [ addLslD .X4 .X1 .X0 3
    , strD .W64 (gpr .W64 .X2) (baseReg .X4) 0
    , addLslD .X7 .X1 .X0 3
    , strD .W64 (gpr .W64 .X7) (baseReg .X7) 8 ] ==
  [ addLslD .X4 .X1 .X0 3
  , mkMov64 .X7 .X4
  , stpD .W64 (gpr .W64 .X2) (gpr .W64 .X7) (baseReg .X4) 0 ]

-- Negative guard: intervening op clobbers index `X0`, so second `ADD` is NOT duplicate!
#guard
  let ds :=
    [ addUxtwD .X4 .X1 .X0 .E2
    , add32D .X0 .X0 .X5
    , ldrD .W32 (gpr .W32 .X2) (baseReg .X4) 0
    , addUxtwD .X7 .X1 .X0 .E2
    , ldrD .W32 (gpr .W32 .X3) (baseReg .X7) 4 ]
  pairDirs ds == ds

/-! ## 4. Out-of-Range Struct-Cluster Anchoring (`pairAnchorCluster?`) -/

-- Mode 3A (self-anchored `LDR` cluster): 4 OOB `.W32` loads (`#280..#292`) -> `ADD + 2 LDP`.
#guard pairDirs
    [ ldrD .W32 (gpr .W32 .X2) (baseReg .X1) 280
    , ldrD .W32 (gpr .W32 .X3) (baseReg .X1) 284
    , ldrD .W32 (gpr .W32 .X4) (baseReg .X1) 288
    , ldrD .W32 (gpr .W32 .X5) (baseReg .X1) 292 ] ==
  [ addImmD .X5 .X1 280
  , ldpD .W32 (gpr .W32 .X2) (gpr .W32 .X3) (baseReg .X5) 0
  , ldpD .W32 (gpr .W32 .X4) (gpr .W32 .X5) (baseReg .X5) 8 ]

-- Mode 3A with scrambled offsets (`#288, #280, #284, #292`) still anchors & pairs both!
#guard
  let out := pairDirs
    [ ldrD .W32 (gpr .W32 .X4) (baseReg .X1) 288
    , ldrD .W32 (gpr .W32 .X2) (baseReg .X1) 280
    , ldrD .W32 (gpr .W32 .X3) (baseReg .X1) 284
    , ldrD .W32 (gpr .W32 .X5) (baseReg .X1) 292 ]
  out.length == 3 && countDirs isLdpD out == 2

-- Mode 3B (killed-register anchoring): 4 OOB `.W64` stores (`#600..#624`) + `movz x16, #0` + `ldr`.
#guard pairDirs
    [ strD .W64 (gpr .W64 .X2) (baseReg .X1) 600
    , strD .W64 (gpr .W64 .X3) (baseReg .X1) 608
    , strD .W64 (gpr .W64 .X4) (baseReg .X1) 616
    , strD .W64 (gpr .W64 .X5) (baseReg .X1) 624
    , movzD .X16 0
    , ldrD .W64 (gpr .W64 .X0) baseSp 0 ] ==
  [ addImmD .X16 .X1 600
  , stpD .W64 (gpr .W64 .X2) (gpr .W64 .X3) (baseReg .X16) 0
  , stpD .W64 (gpr .W64 .X4) (gpr .W64 .X5) (baseReg .X16) 16
  , movzD .X16 0
  , ldrD .W64 (gpr .W64 .X0) baseSp 0 ]

-- Mode 3C (reversible `ADD`/`SUB` anchor): 6 OOB `.W64` stores (`#512..#552`) before `RET`.
#guard pairDirs
    [ strD .W64 (gpr .W64 .X2) (baseReg .X1) 512
    , strD .W64 (gpr .W64 .X3) (baseReg .X1) 520
    , strD .W64 (gpr .W64 .X4) (baseReg .X1) 528
    , strD .W64 (gpr .W64 .X5) (baseReg .X1) 536
    , strD .W64 (gpr .W64 .X6) (baseReg .X1) 544
    , strD .W64 (gpr .W64 .X7) (baseReg .X1) 552
    , retD ] ==
  [ addImmD .X1 .X1 512
  , stpD .W64 (gpr .W64 .X2) (gpr .W64 .X3) (baseReg .X1) 0
  , stpD .W64 (gpr .W64 .X4) (gpr .W64 .X5) (baseReg .X1) 16
  , stpD .W64 (gpr .W64 .X6) (gpr .W64 .X7) (baseReg .X1) 32
  , subImmD .X1 .X1 512
  , retD ]

-- Negative anchor guards: only 4 OOB stores before `RET` (2 + 2 = 4, zero savings) -> untouched.
#guard
  let ds :=
    [ strD .W64 (gpr .W64 .X2) (baseReg .X1) 512
    , strD .W64 (gpr .W64 .X3) (baseReg .X1) 520
    , strD .W64 (gpr .W64 .X4) (baseReg .X1) 528
    , strD .W64 (gpr .W64 .X5) (baseReg .X1) 536
    , retD ]
  pairDirs ds == ds

-- Negative anchor guard: offset ≥ 4096 exceeds 12-bit unshifted `ADD` immediate -> untouched.
#guard
  let ds :=
    [ ldrD .W64 (gpr .W64 .X2) (baseReg .X1) 4096
    , ldrD .W64 (gpr .W64 .X3) (baseReg .X1) 4104
    , ldrD .W64 (gpr .W64 .X4) (baseReg .X1) 4112
    , ldrD .W64 (gpr .W64 .X5) (baseReg .X1) 4120 ]
  pairDirs ds == ds

/-! ## 5. `Arm64.AsmV2` `encodeInstr` / `decodeWord` Roundtrip Verification -/

private def rNoneLbl : String → Except String Int := fun _ => .error "none"
private def rNonePool : ConstExpr → Except String Int := fun _ => .error "none"

private def sampleAddImm : Instr :=
  ⟨.W64, .ADD_e (baseReg .X16) (baseReg .X1) (.imm { imm := .int64 600, shift := .S0 })⟩

private def sampleSubImm : Instr :=
  ⟨.W64, .SUB_e (baseReg .X1) (baseReg .X1) (.imm { imm := .int64 512, shift := .S0 })⟩

private def sampleMov64 : Instr :=
  ⟨.W64, .ORR_s (gpr .W64 .X7) (.low .XZR .W64) { reg := gpr .W64 .X4, amount := 0, shift := .LSL }⟩

private theorem a9_roundtrip_of_ok (ins : Instr)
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

theorem addImm64_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleAddImm = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleAddImm 0 (fun _ => none) (fun _ => none) :=
  a9_roundtrip_of_ok sampleAddImm (by decide)

theorem subImm64_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleSubImm = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleSubImm 0 (fun _ => none) (fun _ => none) :=
  a9_roundtrip_of_ok sampleSubImm (by decide)

theorem mov64_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleMov64 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleMov64 0 (fun _ => none) (fun _ => none) :=
  a9_roundtrip_of_ok sampleMov64 (by decide)

private meta def checkDirsEncodeDecode (name : String) (dirs : List Directive) : MetaM Unit := do
  for d in dirs do
    match d with
    | .instr ins =>
      let w ← match encodeInstr (fun _ => .ok 0) (fun _ => .ok 0) ins with
        | .ok w => pure w
        | .error e => throwError "{name}: encodeInstr failed on {repr ins}: {e}"
      if (decodeWord w).isNone then
        throwError "{name}: decodeWord failed on {repr ins}"
    | _ => pure ()

private meta def readU32LE (bs : ByteArray) (off : Nat) : BitVec 32 :=
  let b0 := bs[off]!.toNat
  let b1 := bs[off + 1]!.toNat
  let b2 := bs[off + 2]!.toNat
  let b3 := bs[off + 3]!.toNat
  BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

/-- Function exercising OOB struct stores (`#512..#552`), triggering Mode 3C anchoring! -/
meta def oobStore6Fn : Fn :=
  ⟨"oobStore6", [i64, i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (p, v0, v1, v2, v3, v4, v5, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 512)) fun (a0, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 520)) fun (a1, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 528)) fun (a2, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 536)) fun (a3, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 544)) fun (a4, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 552)) fun (a5, ()) =>
      .store (.var v0) (.var a0) <|
      .store (.var v1) (.var a1) <|
      .store (.var v2) (.var a2) <|
      .store (.var v3) (.var a3) <|
      .store (.var v4) (.var a4) <|
      .store (.var v5) (.var a5) <|
      .ret (.imm 0, ())⟩

/-- Function exercising OOB struct loads (`#280..#292`), triggering Mode 3A anchoring! -/
meta def oobLoad4Fn : Fn :=
  ⟨"oobLoad4", [i64], [i32], fun _ _ (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 280)) fun (a0, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 284)) fun (a1, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 288)) fun (a2, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 292)) fun (a3, ()) =>
    .load i32 (.var a0) fun v0 =>
    .load i32 (.var a1) fun v1 =>
    .load i32 (.var a2) fun v2 =>
    .load i32 (.var a3) fun v3 =>
    .let_ (op2 (.add i32) (.var v0) (.var v1)) fun (s0, ()) =>
    .let_ (op2 (.add i32) (.var v2) (.var v3)) fun (s1, ()) =>
    .let_ (op2 (.add i32) (.var s0) (.var s1)) fun (tot, ()) =>
    .ret (.var tot, ())⟩

run_meta do
  -- Verify every synthetic A9 emitted sequence encodes and decodes cleanly in AsmV2.
  checkDirsEncodeDecode "gap_window" (pairDirs
    [ strD .W64 (gpr .W64 .X1) baseSp 0, strD .W64 (gpr .W64 .X3) baseSp 24
    , strD .W64 (gpr .W64 .X2) baseSp 8, strD .W64 (gpr .W64 .X4) baseSp 32 ])
  checkDirsEncodeDecode "dup_add_idx" (pairDirs
    [ addUxtwD .X4 .X1 .X0 .E2, ldrD .W32 (gpr .W32 .X2) (baseReg .X4) 0
    , addUxtwD .X7 .X1 .X0 .E2, ldrD .W32 (gpr .W32 .X3) (baseReg .X7) 4 ])
  checkDirsEncodeDecode "anchor_self" (pairDirs
    [ ldrD .W32 (gpr .W32 .X2) (baseReg .X1) 280, ldrD .W32 (gpr .W32 .X3) (baseReg .X1) 284
    , ldrD .W32 (gpr .W32 .X4) (baseReg .X1) 288, ldrD .W32 (gpr .W32 .X5) (baseReg .X1) 292 ])
  checkDirsEncodeDecode "anchor_killed" (pairDirs
    [ strD .W64 (gpr .W64 .X2) (baseReg .X1) 600, strD .W64 (gpr .W64 .X3) (baseReg .X1) 608
    , strD .W64 (gpr .W64 .X4) (baseReg .X1) 616, strD .W64 (gpr .W64 .X5) (baseReg .X1) 624
    , movzD .X16 0, ldrD .W64 (gpr .W64 .X0) baseSp 0 ])
  checkDirsEncodeDecode "anchor_rev" (pairDirs
    [ strD .W64 (gpr .W64 .X2) (baseReg .X1) 512, strD .W64 (gpr .W64 .X3) (baseReg .X1) 520
    , strD .W64 (gpr .W64 .X4) (baseReg .X1) 528, strD .W64 (gpr .W64 .X5) (baseReg .X1) 536
    , strD .W64 (gpr .W64 .X6) (baseReg .X1) 544, strD .W64 (gpr .W64 .X7) (baseReg .X1) 552
    , retD ])
  -- End-to-end compile & ELF lower on OOB struct functions + Kissat Src core.
  let fns := LeanQbeTest.T.KissatSrcCorpusCommon.srcCoreModule.fns ++ [oobStore6Fn, oobLoad4Fn]
  for fn in [oobStore6Fn, oobLoad4Fn] do
    let h := Fn.computeHints armIsa armLegalTarget fn
    let fnOut ← match compileFn armIsa armLegalTarget h fn with
      | .ok ds => pure ds
      | .error e => throwError "compileFn failed on {fn.name}: {e}"
    let flatOut ← match compileFlatFn armIsa armLegalTarget h (Driver.toFlatFn fn) with
      | .ok ds => pure ds
      | .error e => throwError "compileFlatFn failed on {fn.name}: {e}"
    if flatOut != fnOut then
      throwError "compileFlatFn disagreed with compileFn on {fn.name}"
    if fn.name == "oobStore6" && countDirs isStpD fnOut < 3 then
      throwError "expected >= 3 STP in oobStore6, got {countDirs isStpD fnOut}"
    if fn.name == "oobLoad4" && countDirs isLdpD fnOut < 2 then
      throwError "expected >= 2 LDP in oobLoad4, got {countDirs isLdpD fnOut}"
  let compiled := armCode fns
  let globals := fns.map (·.name)
  let lm ← match lowerDirectives globals compiled false true with
    | .ok o => pure o
    | .error e => throwError "lowerDirectives failed on A9 suite: {e}"
  let text := lm.blob.bytes
  let mut off := 0
  while off < lm.blob.codeEnd do
    let w := readU32LE text off
    if (decodeWord w).isNone then
      throwError "decodeWord failed at A9+0x{off}: {w}"
    off := off + 4
  IO.println s!"OK (Arm64A9LdpStpTest): {lm.blob.codeEnd / 4} encoded words verified"

/-! ## 6. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.pairBlock_effects_iff
#assert_std3 LeanQbe.T.Arm64.pairBlock_isPureDir
#assert_std3 LeanQbe.T.Arm64.pairDirs_filterMap_label
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_correct
#assert_std3 LeanQbe.T.Arm64.arm_lowerFn_layout_pair_correct
#assert_std3 LeanQbeTest.T.Arm64A9LdpStpTest.addImm64_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A9LdpStpTest.subImm64_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A9LdpStpTest.mov64_roundtrip

end LeanQbeTest.T.Arm64A9LdpStpTest
