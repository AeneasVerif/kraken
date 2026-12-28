/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrXyzzDbl
import Kraken.RISCV.Regs

/-!
# XYZZ Mixed Addition (`xyzz_madd`, `0x00d2..0x015c`)

Exact constant-time `XyzzExec` specification for `xyzz_madd(a0 = isHi)`:
calls `get_col`, stashes `(y2_ptr, neg, skip_yz, ra)` in FIFO1 (`x17`), conditionally negates
`y2`, computes the Montgomery-domain XYZZ mixed addition `xyzzMaddMont`, and skips the final
`Y`/`ZZZ` tail iff `skip_yz = (!isHi && j == 0)` (public loop-counter predicate).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Algebraic Equivalence with `xyzzMaddMont` -/

/-- `xyzz_madd` computes `X3 = ((R^2 - HHH) - Q) - Q` and `U2 = ZZ * x2`, matching `xyzzMaddMont`
on every component mod `p256`. -/
theorem xyzzMadd_seq_eq_xyzzMaddMont (X Y ZZ ZZZ x2 y2 : Nat) :
    let u2 := montMul ZZ x2
    let h := fpSub u2 X
    let s2 := montMul y2 ZZZ
    let r := fpSub s2 Y
    let hh := montSqr h
    let hhh := montMul h hh
    let zz3 := montMul ZZ hh
    let q := montMul hh X
    let x3 := fpSub (fpSub (fpSub (montSqr r) hhh) q) q
    let zzz3 := montMul ZZZ hhh
    let y3 := fpSub (montMul r (fpSub q x3)) (montMul Y hhh)
    (⟨x3, y3, zz3, zzz3⟩ : XyzzPt) = xyzzMaddMont ⟨X, Y, ZZ, ZZZ⟩ x2 y2 := by
  dsimp only [xyzzMaddMont]
  have hltS : ∀ a b, fpSub a b < p256 := fun _ _ => Nat.mod_lt _ p256_pos'
  have hltM : ∀ a b, montMul a b < p256 := fun _ _ => Nat.mod_lt _ p256_pos'
  have hcomm : ∀ a b, toFpD (montMul a b) = toFpD (montMul b a) := fun a b => by
    simp only [toFpD_montMul]; grobner
  have hU2 : toFpD (montMul ZZ x2) = toFpD (montMul x2 ZZ) := hcomm ZZ x2
  have hH : toFpD (fpSub (montMul ZZ x2) X) = toFpD (fpSub (montMul x2 ZZ) X) := by
    simp only [toFpD_sub, hU2]
  have hHH : toFpD (montSqr (fpSub (montMul ZZ x2) X)) =
      toFpD (montSqr (fpSub (montMul x2 ZZ) X)) := by
    simp only [toFpD_montSqr, hH]
  have hHHH : toFpD (montMul (fpSub (montMul ZZ x2) X) (montSqr (fpSub (montMul ZZ x2) X))) =
      toFpD (montMul (fpSub (montMul x2 ZZ) X) (montSqr (fpSub (montMul x2 ZZ) X))) := by
    simp only [toFpD_montMul, hH, hHH]
  have hQ : toFpD (montMul (montSqr (fpSub (montMul ZZ x2) X)) X) =
      toFpD (montMul X (montSqr (fpSub (montMul x2 ZZ) X))) := by
    simp only [toFpD_montMul, hHH]; grobner
  have hX3 : ∀ r' h1 h2 q1 q2, toFpD h1 = toFpD h2 → toFpD q1 = toFpD q2 →
      toFpD (fpSub (fpSub (fpSub (montSqr r') h1) q1) q1) =
        toFpD (fpSub (fpSub (montSqr r') h2) (fpAdd q2 q2)) := by
    intro r' h1 h2 q1 q2 hh hq
    simp only [toFpD_add, toFpD_sub, hh, hq]; grobner
  have hX3eq := hX3 (fpSub (montMul y2 ZZZ) Y) _ _ _ _ hHHH hQ
  have hY3 : ∀ r' q1 q2 x1 x2 y1 y2, toFpD q1 = toFpD q2 → toFpD x1 = toFpD x2 →
      toFpD y1 = toFpD y2 →
      toFpD (fpSub (montMul r' (fpSub q1 x1)) y1) =
        toFpD (fpSub (montMul r' (fpSub q2 x2)) y2) := by
    intro r' q1 q2 x1 x2 y1 y2 hq hx hy
    simp only [toFpD_sub, toFpD_montMul, hq, hx, hy]
  have hYhhh : toFpD (montMul Y (montMul (fpSub (montMul ZZ x2) X)
      (montSqr (fpSub (montMul ZZ x2) X)))) =
      toFpD (montMul Y (montMul (fpSub (montMul x2 ZZ) X)
      (montSqr (fpSub (montMul x2 ZZ) X)))) := by
    simp only [toFpD_montMul, hHHH]
  have hx := eq_of_toFpD_eq (hltS _ _) (hltS _ _) hX3eq
  have hy := eq_of_toFpD_eq (hltS _ _) (hltS _ _)
    (hY3 (fpSub (montMul y2 ZZZ) Y) _ _ _ _ _ _ hQ hX3eq hYhhh)
  have hzzFp : toFpD (montMul ZZ (montSqr (fpSub (montMul ZZ x2) X))) =
      toFpD (montMul ZZ (montSqr (fpSub (montMul x2 ZZ) X))) := by
    simp only [toFpD_montMul, hHH]
  have hzzzFp : toFpD (montMul ZZZ (montMul (fpSub (montMul ZZ x2) X)
      (montSqr (fpSub (montMul ZZ x2) X)))) =
      toFpD (montMul ZZZ (montMul (fpSub (montMul x2 ZZ) X)
      (montSqr (fpSub (montMul x2 ZZ) X)))) := by
    simp only [toFpD_montMul, hHHH]
  have hzz := eq_of_toFpD_eq (hltM _ _) (hltM _ _) hzzFp
  have hzzz := eq_of_toFpD_eq (hltM _ _) (hltM _ _) hzzzFp
  exact (XyzzPt.mk.injEq ..).mpr ⟨hx, hy, hzz, hzzz⟩

/-! ## 2. Instruction Specs, Static Checks & PC Trace (`0x00d2..0x015c`) -/

noncomputable def maddPre1 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 64)⟩),
   (2, ⟨.ADD .x12 .x0 .x14⟩)]
noncomputable def maddPre2 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def maddPre4 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 96)⟩)]
noncomputable def maddPre5 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 32)⟩)]
noncomputable def maddPre6 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 128)⟩)]
noncomputable def maddPre7 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre8 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 64)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre9 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def maddPre10 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 160)⟩)]
noncomputable def maddPre11 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def maddPre12 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre13 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre14 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 96)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def maddPre15 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩),
   (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def maddPre16 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre17 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def maddPre18 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x11 .x2 (.int64 160)⟩), (2, ⟨.ADD .x12 .x0 .x10⟩)]

private theorem madd_checks_1 :
    checkHalfSpecs 0xd2 [(2, ⟨.ADD .x5 .x0 .x1⟩)] = true ∧
    checkHalfSpecs 0xd4 [(2, ⟨.JAL .x1 (.int64 (-204))⟩)] = true ∧
    checkHalfSpecs 0xd6 [(4, ⟨.ADDI .x12 .x14 (.int64 32)⟩)] = true ∧
    checkBioIoOp 0xda 2 (.ADD .x17 .x0 .x12) = true ∧
    checkBioIoOp 0xdc 2 (.ADD .x17 .x0 .x15) = true ∧
    checkBioIoOp 0xde 2 (.ADD .x17 .x0 .x13) = true ∧
    checkBioIoOp 0xe0 2 (.ADD .x17 .x0 .x5) = true ∧
    checkHalfSpecs 0xe2 maddPre1 = true ∧
      checkHalfSpecs 0xe8 [(2, ⟨.JAL .x1 (.int64 340)⟩)] = true ∧
    checkHalfSpecs 0xea maddPre2 = true ∧
      checkHalfSpecs 0xee [(2, ⟨.JAL .x1 (.int64 1230)⟩)] = true ∧
    checkHalfSpecs 0xf0 [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩)] = true ∧
    checkBioIoOp 0xf2 2 (.ADD .x11 .x0 .x17) = true ∧
    checkBioIoOp 0xf4 2 (.ADD .x12 .x0 .x17) = true ∧
    checkHalfSpecs 0xf6 [(2, ⟨.JAL .x1 (.int64 1414)⟩)] = true ∧
    checkHalfSpecs 0xf8 maddPre4 = true ∧
      checkHalfSpecs 0xfc [(2, ⟨.JAL .x1 (.int64 318)⟩)] = true ∧
    checkHalfSpecs 0xfe maddPre5 = true ∧
      checkHalfSpecs 0x102 [(2, ⟨.JAL .x1 (.int64 1210)⟩)] = true := by
  decide +kernel

private theorem madd_checks_2 :
    checkHalfSpecs 0x104 maddPre6 = true ∧
      checkHalfSpecs 0x108 [(2, ⟨.JAL .x1 (.int64 300)⟩)] = true ∧
    checkHalfSpecs 0x10a maddPre7 = true ∧
      checkHalfSpecs 0x10e [(2, ⟨.JAL .x1 (.int64 300)⟩)] = true ∧
    checkHalfSpecs 0x110 maddPre8 = true ∧
      checkHalfSpecs 0x114 [(2, ⟨.JAL .x1 (.int64 294)⟩)] = true ∧
    checkHalfSpecs 0x116 maddPre9 = true ∧
      checkHalfSpecs 0x11a [(2, ⟨.JAL .x1 (.int64 288)⟩)] = true ∧
    checkHalfSpecs 0x11c maddPre10 = true ∧
      checkHalfSpecs 0x120 [(2, ⟨.JAL .x1 (.int64 276)⟩)] = true ∧
    checkHalfSpecs 0x122 maddPre11 = true ∧
      checkHalfSpecs 0x126 [(2, ⟨.JAL .x1 (.int64 1174)⟩)] = true ∧
    checkHalfSpecs 0x128 maddPre12 = true ∧
      checkHalfSpecs 0x12c [(2, ⟨.JAL .x1 (.int64 1168)⟩)] = true ∧
    checkHalfSpecs 0x12e maddPre13 = true ∧
      checkHalfSpecs 0x132 [(2, ⟨.JAL .x1 (.int64 1162)⟩)] = true := by
  decide +kernel

private theorem madd_checks_3 :
    checkBioIoOp 0x134 2 (.ADD .x13 .x0 .x17) = true ∧
    checkHalfSpecs 0x136 [(2, ⟨.BNE .x13 .x0 (.int64 34)⟩)] = true ∧
    checkHalfSpecs 0x138 maddPre14 = true ∧
      checkHalfSpecs 0x13c [(2, ⟨.JAL .x1 (.int64 254)⟩)] = true ∧
    checkHalfSpecs 0x13e maddPre15 = true ∧
      checkHalfSpecs 0x144 [(2, ⟨.JAL .x1 (.int64 1144)⟩)] = true ∧
    checkHalfSpecs 0x146 maddPre16 = true ∧
      checkHalfSpecs 0x14a [(2, ⟨.JAL .x1 (.int64 240)⟩)] = true ∧
    checkHalfSpecs 0x14c maddPre17 = true ∧
      checkHalfSpecs 0x150 [(2, ⟨.JAL .x1 (.int64 234)⟩)] = true ∧
    checkHalfSpecs 0x152 maddPre18 = true ∧
      checkHalfSpecs 0x156 [(2, ⟨.JAL .x1 (.int64 1126)⟩)] = true ∧
    checkBioIoOp 0x158 2 (.ADD .x1 .x0 .x17) = true ∧
    checkHalfSpecs 0x15a [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem madd_pcs_pure_1 :
    checkPcsValidPureFast [0xd2] = true ∧ checkPcsValidPureFast [0xd4] = true ∧
    checkPcsValidPureFast [0xd6] = true ∧
    checkPcsValidPureFast (blockPcs 0xe2 maddPre1) = true ∧ checkPcsValidPureFast [0xe8] = true ∧
    checkPcsValidPureFast (blockPcs 0xea maddPre2) = true ∧ checkPcsValidPureFast [0xee] = true ∧
    checkPcsValidPureFast [0xf0] = true ∧ checkPcsValidPureFast [0xf6] = true ∧
    checkPcsValidPureFast (blockPcs 0xf8 maddPre4) = true ∧ checkPcsValidPureFast [0xfc] = true ∧
    checkPcsValidPureFast (blockPcs 0xfe maddPre5) = true ∧ checkPcsValidPureFast [0x102] = true :=
      by
  decide +kernel

private theorem madd_pcs_pure_2 :
    checkPcsValidPureFast (blockPcs 0x104 maddPre6) = true ∧ checkPcsValidPureFast [0x108] = true ∧
    checkPcsValidPureFast (blockPcs 0x10a maddPre7) = true ∧ checkPcsValidPureFast [0x10e] = true ∧
    checkPcsValidPureFast (blockPcs 0x110 maddPre8) = true ∧ checkPcsValidPureFast [0x114] = true ∧
    checkPcsValidPureFast (blockPcs 0x116 maddPre9) = true ∧ checkPcsValidPureFast [0x11a] = true ∧
    checkPcsValidPureFast (blockPcs 0x11c maddPre10) = true ∧ checkPcsValidPureFast [0x120] = true ∧
    checkPcsValidPureFast (blockPcs 0x122 maddPre11) = true ∧ checkPcsValidPureFast [0x126] = true ∧
    checkPcsValidPureFast (blockPcs 0x128 maddPre12) = true ∧ checkPcsValidPureFast [0x12c] = true ∧
    checkPcsValidPureFast (blockPcs 0x12e maddPre13) = true ∧
      checkPcsValidPureFast [0x132] = true := by
  decide +kernel

private theorem madd_pcs_pure_3 :
    checkPcsValidPureFast [0x136] = true ∧
    checkPcsValidPureFast (blockPcs 0x138 maddPre14) = true ∧ checkPcsValidPureFast [0x13c] = true ∧
    checkPcsValidPureFast (blockPcs 0x13e maddPre15) = true ∧ checkPcsValidPureFast [0x144] = true ∧
    checkPcsValidPureFast (blockPcs 0x146 maddPre16) = true ∧ checkPcsValidPureFast [0x14a] = true ∧
    checkPcsValidPureFast (blockPcs 0x14c maddPre17) = true ∧ checkPcsValidPureFast [0x150] = true ∧
    checkPcsValidPureFast (blockPcs 0x152 maddPre18) = true ∧ checkPcsValidPureFast [0x156] = true ∧
    checkPcsValidPureFast [0x15a] = true := by decide +kernel

/-- PC trace of `xyzz_madd` part 1 (`0xe2..0x104`: calls 1..5). -/
noncomputable def xyzzMaddPart1Pcs : List (BitVec 32) :=
  (((blockPcs 0xe2 maddPre1).map (BitVec.ofNat 32) ++ [0xe8#32]) ++ feMulPcs) ++
  (((blockPcs 0xea maddPre2).map (BitVec.ofNat 32) ++ [0xee#32]) ++ feSubPcs) ++
  [0xf0#32, 0xf2#32, 0xf4#32] ++ ([0xf6#32] ++ feCnegPPcs) ++
  (((blockPcs 0xf8 maddPre4).map (BitVec.ofNat 32) ++ [0xfc#32]) ++ feMulIpPcs) ++
  (((blockPcs 0xfe maddPre5).map (BitVec.ofNat 32) ++ [0x102#32]) ++ feSubPcs)

/-- PC trace of `xyzz_madd` part 2 (`0x104..0x134`: calls 6..13). -/
noncomputable def xyzzMaddPart2Pcs : List (BitVec 32) :=
  (((blockPcs 0x104 maddPre6).map (BitVec.ofNat 32) ++ [0x108#32]) ++ feSqrPcs) ++
  (((blockPcs 0x10a maddPre7).map (BitVec.ofNat 32) ++ [0x10e#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x110 maddPre8).map (BitVec.ofNat 32) ++ [0x114#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x116 maddPre9).map (BitVec.ofNat 32) ++ [0x11a#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x11c maddPre10).map (BitVec.ofNat 32) ++ [0x120#32]) ++ feSqrPcs) ++
  (((blockPcs 0x122 maddPre11).map (BitVec.ofNat 32) ++ [0x126#32]) ++ feSubPcs) ++
  (((blockPcs 0x128 maddPre12).map (BitVec.ofNat 32) ++ [0x12c#32]) ++ feSubPcs) ++
  (((blockPcs 0x12e maddPre13).map (BitVec.ofNat 32) ++ [0x132#32]) ++ feSubPcs)

/-- PC trace of `xyzz_madd` tail (`0x138..0x158`: calls 14..18, executed iff `skipYz = false`). -/
noncomputable def xyzzMaddTailPcs : List (BitVec 32) :=
  (((blockPcs 0x138 maddPre14).map (BitVec.ofNat 32) ++ [0x13c#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x13e maddPre15).map (BitVec.ofNat 32) ++ [0x144#32]) ++ feSubPcs) ++
  (((blockPcs 0x146 maddPre16).map (BitVec.ofNat 32) ++ [0x14a#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x14c maddPre17).map (BitVec.ofNat 32) ++ [0x150#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x152 maddPre18).map (BitVec.ofNat 32) ++ [0x156#32]) ++ feSubPcs)

/-- Exact PC trace of `xyzz_madd` parameterized solely by public `skipYz : Bool`! -/
noncomputable def xyzzMaddPcs (skipYz : Bool) : List (BitVec 32) :=
  [0xd2#32, 0xd4#32] ++ getColPcs ++ [0xd6#32, 0xda#32, 0xdc#32, 0xde#32, 0xe0#32] ++
  xyzzMaddPart1Pcs ++ xyzzMaddPart2Pcs ++ [0x134#32, 0x136#32] ++
  (if skipYz then [] else xyzzMaddTailPcs) ++ [0x158#32, 0x15a#32]

theorem xyzzMaddPart1Pcs_length : xyzzMaddPart1Pcs.length = 1763 := by
  simp only [xyzzMaddPart1Pcs, List.length_append, List.length_map, blockPcs_length,
    List.length_cons, List.length_nil, feMulPcs_length, feSubPcs_length, feCnegPPcs_length,
    feMulIpPcs_length, maddPre1, maddPre2, maddPre4, maddPre5]

theorem xyzzMaddPart2Pcs_length : xyzzMaddPart2Pcs.length = 4131 := by
  simp only [xyzzMaddPart2Pcs, List.length_append, List.length_map, blockPcs_length,
    List.length_cons, List.length_nil, feSqrPcs_length, feMulIpPcs_length, feSubPcs_length,
    maddPre6, maddPre7, maddPre8, maddPre9, maddPre10, maddPre11, maddPre12, maddPre13]

theorem xyzzMaddTailPcs_length : xyzzMaddTailPcs.length = 2496 := by
  simp only [xyzzMaddTailPcs, List.length_append, List.length_map, blockPcs_length,
    List.length_cons, List.length_nil, feMulIpPcs_length, feSubPcs_length,
    maddPre14, maddPre15, maddPre16, maddPre17, maddPre18]

theorem xyzzMaddPcs_length (skipYz : Bool) :
    (xyzzMaddPcs skipYz).length = if skipYz then 5957 else 8453 := by
  cases skipYz <;>
    simp only [xyzzMaddPcs, List.length_append, List.length_cons, List.length_nil,
      getColPcs_length, xyzzMaddPart1Pcs_length, xyzzMaddPart2Pcs_length, xyzzMaddTailPcs_length,
      Bool.false_eq_true, ↓reduceIte]

/-! ## 3. Part 1 (`0xe2..0x104`), Part 2 (`0x104..0x134`), Tail (`0x138..0x158`), & Full Exec -/

private theorem xyzzMadd_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi neg : Bool} {idx : Fin 8} {restF1 : List (BitVec 32)}
    (hxOff : tbl2x4WordOff isHi idx + 8 ≤ 264) (hyOff : tbl2x4WordOff isHi idx + 8 + 8 ≤ 264)
    (hrel : XyzzRel c₀ sh₀ regs st 0xe2) (hsp : regs.get .x2 = 0x0efc#32)
    (ha4 : regs.get .x14 = (MemSrc.rodata (tbl2x4WordOff isHi idx) hxOff).baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries =
      (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr ::
      (if neg then 1#32 else 0#32) :: restF1) :
    let x2M := evalWords32 (tbl2x4XWords isHi idx)
    let y2M := evalWords32 (tbl2x4YWords isHi idx)
    let y2S := if neg then fpOpp y2M else y2M
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 1763 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzMaddPart1Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x104 ∧ r₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 0 (by omega) = slotMod st 0 (by omega) ∧
      slotMod st₁ 8 (by omega) = slotMod st 8 (by omega) ∧
      slotMod st₁ 16 (by omega) = slotMod st 16 (by omega) ∧
      slotMod st₁ 24 (by omega) = slotMod st 24 (by omega) ∧
      slotMod st₁ 32 (by omega) =
        fpSub (montMul (slotMod st 16 (by omega)) x2M) (slotMod st 0 (by omega)) ∧
      slotMod st₁ 40 (by omega) =
        fpSub (montMul y2S (slotMod st 24 (by omega))) (slotMod st 8 (by omega)) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = restF1 ∧
      (sh₁.fifos.get 2).entries = [] ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  have hc := madd_checks_1
  have hp := madd_pcs_pure_1
  have htbl := tbl2x4_entry_spec isHi idx
  let sX : MemSrc := .rodata (tbl2x4WordOff isHi idx) hxOff
  let sY : MemSrc := .rodata (tbl2x4WordOff isHi idx + 8) hyOff
  -- Call 1 (`0xe2..0xea`): T0 = fe_mul(ZZ, x2)
  obtain ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, a0_1, m1, d1, hi1, f0_1, f2_1, ho1⟩ :=
    xyzz_call_feMul (dst := 32) (src1 := 16) (s2 := sX) (pcJal := 0xe8) (imm := 340)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.1 hp.2.2.2.1 hc.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.1 (by decide) hrel
      (by
        simp only [maddPre1, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, hsp, ha4, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, sX]⟩) hf0 hf2
  -- Call 2 (`0xea..0xf0`): T0 = fe_sub(T0, X) (reuses a0)
  obtain ⟨c2, sh2, r2, st2, e2, rel2, sp2, _, m2, d2, hi2, f0_2, f2_2, ho2⟩ :=
    xyzz_call_feSub (dst := 32) (s1 := .stack 32 (by omega)) (s2 := .stack 0 (by omega))
      (pcJal := 0xee) (imm := 1230) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 (by decide) rel1
      (by
        simp only [maddPre2, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp1, a0_1, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp1],
          by simp [RegFile.get_set_of_ne, a0_1],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_1 f2_1
  -- `0xf0`: `addi a0, sp, 160`; `0xf2`: `mv a1, x17`; `0xf4`: `mv a2, x17`; `0xf6`: `jal fe_cneg_p`
  have hxF0 : execPureBlock r2 st2 0xf0 [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩)] =
      some (r2.set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 40)), st2, [.fetch 0xf0#32 2]) := by
    simp only [execPureBlock, execPureOp, sp2, List.append_nil]
    rfl
  obtain ⟨c2a, sh2a, e2a, rel2a, fif2a⟩ := xyzz_exec_pureBlock (pcEnd := 0xf2) rel2
    (by decide) (by decide) (by decide) (by decide)
    hc.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hxF0
  have hf1_2a : (sh2a.fifos.get 1).entries =
      sY.baseAddr :: (if neg then 1#32 else 0#32) :: restF1 := by
    rw [fif2a, ho2 1 (by decide) (by decide), ho1 1 (by decide) (by decide), hf1]
  obtain ⟨c2b, sh2b, e2b, rel2b, hf1_2b, ho2b⟩ := xyzz_fifoPop_ex (fid := 1)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) rel2a hf1_2a
  obtain ⟨c2c, sh2c, e2c, rel2c, hf1_2c, ho2c⟩ := xyzz_fifoPop_ex (fid := 1)
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) rel2b hf1_2b
  have hsYeval : sY.eval st2 = evalWords32 (tbl2x4YWords isHi idx) :=
    memSrc_eval_tbl2x4Y st2 isHi idx hyOff
  have hsYlt : sY.eval st2 < p256 := by rw [hsYeval]; exact htbl.2.2.1
  obtain ⟨c3, sh3, r3, st3, e3, rel3, sp3, _, m3, d3, hi3, fif3⟩ :=
    xyzz_call_feCnegP_jal (dst := 40) (s := sY) (neg := neg) (pcJal := 0xf6) (imm := 1414)
      (by omega) (by trivial) hsYlt (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 (by decide) rel2c
      (by simp [RegFile.get_set_of_ne, sp2]) (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same]) (by simp [RegFile.get_set_same])
  -- Call 4 (`0xf8..0xfe`): T1 = fe_mul_ip(T1, ZZZ)
  obtain ⟨c4, sh4, r4, st4, _, e4, rel4, sp4, a0_4, m4, d4, hi4, f0_4, f2_4, ho4⟩ :=
    xyzz_call_feMulIp (dst := 40) (s2 := .stack 24 (by omega)) (pcJal := 0xfc) (imm := 318)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel3
      (by
        simp only [maddPre4, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp3, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp3],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩)
      (by rw [fif3, ho2c 0 (by decide), ho2b 0 (by decide), fif2a, f0_2])
      (by rw [fif3, ho2c 2 (by decide), ho2b 2 (by decide), fif2a, f2_2])
  -- Call 5 (`0xfe..0x104`): T1 = fe_sub(T1, Y) (reuses a0)
  obtain ⟨c5, sh5, r5, st5, e5, rel5, sp5, _, m5, d5, hi5, f0_5, f2_5, ho5⟩ :=
    xyzz_call_feSub (dst := 40) (s1 := .stack 40 (by omega)) (s2 := .stack 8 (by omega))
      (pcJal := 0x102) (imm := 1210) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hp.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) rel4
      (by
        simp only [maddPre5, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp4, a0_4, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp4],
          by simp [RegFile.get_set_of_ne, a0_4],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_4 f2_4
  simp only [MemSrc.eval_stack] at m2 m4 m5
  change slotMod st2 32 _ = fpSub (slotMod st1 32 _) (slotMod st1 0 _) at m2
  change slotMod st4 40 _ = montMul (slotMod st3 40 _) (slotMod st3 24 _) at m4
  change slotMod st5 40 _ = fpSub (slotMod st4 40 _) (slotMod st4 8 _) at m5
  have hsXeval : sX.eval st % p256 = evalWords32 (tbl2x4XWords isHi idx) := by
    rw [memSrc_eval_tbl2x4X st isHi idx hxOff, Nat.mod_eq_of_lt htbl.1]
  rw [hsXeval] at m1
  rw [hsYeval] at m3
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec e1 e2) e2a) (xyzz_one_exec e2b))
      (xyzz_one_exec e2c)) e3) e4) e5
  refine ⟨c5, sh5, r5, st5, _,
    fun clks hcl => by
      simpa only [xyzzMaddPart1Pcs, blockPcs, List.map, List.nil_append, List.append_nil,
        List.append_assoc, List.cons_append] using hExAll clks hcl,
    rel5, sp5, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi5 i hi, hi4 i hi, hi3 i hi, hi2 i hi, hi1 i hi],
    f0_5, by rw [ho5 1 (by decide) (by decide), ho4 1 (by decide) (by decide), fif3, hf1_2c],
    f2_5, by rw [ho5 3 (by decide) (by decide), ho4 3 (by decide) (by decide), fif3,
      ho2c 3 (by decide), ho2b 3 (by decide), fif2a, ho2 3 (by decide) (by decide),
      ho1 3 (by decide) (by decide)]⟩
  · rw [d5 0 _ (Or.inr (by omega)), d4 0 _ (Or.inr (by omega)), d3 0 _ (Or.inr (by omega)),
      d2 0 _ (Or.inr (by omega)), d1 0 _ (Or.inr (by omega))]
  · rw [d5 8 _ (Or.inr (by omega)), d4 8 _ (Or.inr (by omega)), d3 8 _ (Or.inr (by omega)),
      d2 8 _ (Or.inr (by omega)), d1 8 _ (Or.inr (by omega))]
  · rw [d5 16 _ (Or.inr (by omega)), d4 16 _ (Or.inr (by omega)), d3 16 _ (Or.inr (by omega)),
      d2 16 _ (Or.inr (by omega)), d1 16 _ (Or.inr (by omega))]
  · rw [d5 24 _ (Or.inr (by omega)), d4 24 _ (Or.inr (by omega)), d3 24 _ (Or.inr (by omega)),
      d2 24 _ (Or.inr (by omega)), d1 24 _ (Or.inr (by omega))]
  · rw [d5 32 _ (Or.inr (by omega)), d4 32 _ (Or.inr (by omega)), d3 32 _ (Or.inr (by omega)),
      m2, m1, d1 0 _ (Or.inr (by omega))]
  · rw [m5, m4, m3, d3 24 _ (Or.inr (by omega)), d2 24 _ (Or.inr (by omega)),
      d1 24 _ (Or.inr (by omega)), d4 8 _ (Or.inr (by omega)), d3 8 _ (Or.inr (by omega)),
      d2 8 _ (Or.inr (by omega)), d1 8 _ (Or.inr (by omega))]

private theorem xyzzMadd_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x104) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let X := slotMod st 0 (by omega)
    let Y := slotMod st 8 (by omega)
    let ZZ := slotMod st 16 (by omega)
    let ZZZ := slotMod st 24 (by omega)
    let h := slotMod st 32 (by omega)
    let r := slotMod st 40 (by omega)
    let hh := montSqr h
    let hhh := montMul h hh
    let zz3 := montMul ZZ hh
    let q := montMul hh X
    let x3 := fpSub (fpSub (fpSub (montSqr r) hhh) q) q
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 4131 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzMaddPart2Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x134 ∧ r₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 0 (by omega) = x3 ∧
      slotMod st₁ 8 (by omega) = Y ∧
      slotMod st₁ 16 (by omega) = zz3 ∧
      slotMod st₁ 24 (by omega) = ZZZ ∧
      slotMod st₁ 32 (by omega) = hhh ∧
      slotMod st₁ 40 (by omega) = r ∧
      slotMod st₁ 48 (by omega) = q ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := madd_checks_2
  have hp := madd_pcs_pure_2
  -- Call 6 (`0x104..0x10a`): T2 = fe_sqr(T0)
  obtain ⟨c6, sh6, r6, st6, _, e6, rel6, sp6, _, m6, d6, hi6, f0_6, f2_6, ho6⟩ :=
    xyzz_call_feSqr (dst := 48) (src := 32) (pcJal := 0x108) (imm := 300)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.1 hp.1 hc.2.1 hp.2.1 (by decide) hrel
      (by
        simp only [maddPre6, execPureBlock, execPureOp, RegFile.get_set_of_ne, hsp, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_same]⟩) hf0 hf2
  -- Call 7 (`0x10a..0x110`): T0 = fe_mul_ip(T0, T2)
  obtain ⟨c7, sh7, r7, st7, _, e7, rel7, sp7, _, m7, d7, hi7, f0_7, f2_7, ho7⟩ :=
    xyzz_call_feMulIp (dst := 32) (s2 := .stack 48 (by omega)) (pcJal := 0x10e) (imm := 300)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.1 hp.2.2.1 hc.2.2.2.1 hp.2.2.2.1 (by decide) rel6
      (by
        simp only [maddPre7, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp6, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp6],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_6 f2_6
  -- Call 8 (`0x110..0x116`): ZZ = fe_mul_ip(ZZ, T2)
  obtain ⟨c8, sh8, r8, st8, _, e8, rel8, sp8, _, m8, d8, hi8, f0_8, f2_8, ho8⟩ :=
    xyzz_call_feMulIp (dst := 16) (s2 := .stack 48 (by omega)) (pcJal := 0x114) (imm := 294)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.1 hp.2.2.2.2.1 hc.2.2.2.2.2.1 hp.2.2.2.2.2.1 (by decide) rel7
      (by
        simp only [maddPre8, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp7, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp7],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_7 f2_7
  -- Call 9 (`0x116..0x11c`): T2 = fe_mul_ip(T2, X)
  obtain ⟨c9, sh9, r9, st9, _, e9, rel9, sp9, _, m9, d9, hi9, f0_9, f2_9, ho9⟩ :=
    xyzz_call_feMulIp (dst := 48) (s2 := .stack 0 (by omega)) (pcJal := 0x11a) (imm := 288)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 (by decide) rel8
      (by
        simp only [maddPre9, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp8, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp8],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_8 f2_8
  -- Call 10 (`0x11c..0x122`): X = fe_sqr(T1)
  obtain ⟨c10, sh10, r10, st10, _, e10, rel10, sp10, a0_10, m10, d10, hi10, f0_10, f2_10, ho10⟩ :=
    xyzz_call_feSqr (dst := 0) (src := 40) (pcJal := 0x120) (imm := 276)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1 (by decide) rel9
      (by
        simp only [maddPre10, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp9, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp9],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_same]⟩) f0_9 f2_9
  -- Call 11 (`0x122..0x128`): X = fe_sub(X, T0) (reuses a0)
  obtain ⟨c11, sh11, r11, st11, e11, rel11, sp11, a0_11, m11, d11, hi11, f0_11, f2_11, ho11⟩ :=
    xyzz_call_feSub (dst := 0) (s1 := .stack 0 (by omega)) (s2 := .stack 32 (by omega))
      (pcJal := 0x126) (imm := 1174) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel10
      (by
        simp only [maddPre11, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp10, a0_10, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp10],
          by simp [RegFile.get_set_of_ne, a0_10],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_10 f2_10
  -- Call 12 (`0x128..0x12e`): X = fe_sub(X, T2) (reuses a0)
  obtain ⟨c12, sh12, r12, st12, e12, rel12, sp12, a0_12, m12, d12, hi12, f0_12, f2_12, ho12⟩ :=
    xyzz_call_feSub (dst := 0) (s1 := .stack 0 (by omega)) (s2 := .stack 48 (by omega))
      (pcJal := 0x12c) (imm := 1168) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel11
      (by
        simp only [maddPre12, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp11, a0_11, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp11],
          by simp [RegFile.get_set_of_ne, a0_11],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_11 f2_11
  -- Call 13 (`0x12e..0x134`): X = fe_sub(X, T2) (reuses a0)
  obtain ⟨c13, sh13, r13, st13, e13, rel13, sp13, _, m13, d13, hi13, f0_13, f2_13, ho13⟩ :=
    xyzz_call_feSub (dst := 0) (s1 := .stack 0 (by omega)) (s2 := .stack 48 (by omega))
      (pcJal := 0x132) (imm := 1162) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) rel12
      (by
        simp only [maddPre13, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp12, a0_12, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp12],
          by simp [RegFile.get_set_of_ne, a0_12],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_12 f2_12
  simp only [MemSrc.eval_stack] at m7 m8 m9 m11 m12 m13
  change slotMod st7 32 _ = montMul (slotMod st6 32 _) (slotMod st6 48 _) at m7
  change slotMod st8 16 _ = montMul (slotMod st7 16 _) (slotMod st7 48 _) at m8
  change slotMod st9 48 _ = montMul (slotMod st8 48 _) (slotMod st8 0 _) at m9
  change slotMod st11 0 _ = fpSub (slotMod st10 0 _) (slotMod st10 32 _) at m11
  change slotMod st12 0 _ = fpSub (slotMod st11 0 _) (slotMod st11 48 _) at m12
  change slotMod st13 0 _ = fpSub (slotMod st12 0 _) (slotMod st12 48 _) at m13
  have hQ9 : slotMod st9 48 (by omega) =
      montMul (montSqr (slotMod st 32 (by omega))) (slotMod st 0 (by omega)) := by
    rw [m9, d8 48 _ (Or.inl (by omega)), d7 48 _ (Or.inl (by omega)), m6,
      d8 0 _ (Or.inr (by omega)), d7 0 _ (Or.inr (by omega)), d6 0 _ (Or.inr (by omega))]
  have hHHH7 : slotMod st7 32 (by omega) =
      montMul (slotMod st 32 (by omega)) (montSqr (slotMod st 32 (by omega))) := by
    rw [m7, d6 32 _ (Or.inr (by omega)), m6]
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec e6 e7) e8) e9) e10) e11) e12) e13
  refine ⟨c13, sh13, r13, st13, _,
    fun clks hcl => by simpa only [xyzzMaddPart2Pcs, List.append_assoc] using hExAll clks hcl,
    rel13, sp13, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi13 i hi, hi12 i hi, hi11 i hi, hi10 i hi, hi9 i hi, hi8 i hi,
      hi7 i hi, hi6 i hi],
    f0_13, f2_13, fun fid h0 h2 => by rw [ho13 fid h0 h2, ho12 fid h0 h2, ho11 fid h0 h2,
      ho10 fid h0 h2, ho9 fid h0 h2, ho8 fid h0 h2, ho7 fid h0 h2, ho6 fid h0 h2]⟩
  · rw [m13, d12 48 _ (Or.inl (by omega)), d11 48 _ (Or.inl (by omega)),
      d10 48 _ (Or.inl (by omega)), hQ9, m12, d11 48 _ (Or.inl (by omega)),
      d10 48 _ (Or.inl (by omega)), hQ9, m11, m10,
      d9 40 _ (Or.inr (by omega)), d8 40 _ (Or.inl (by omega)), d7 40 _ (Or.inl (by omega)),
      d6 40 _ (Or.inr (by omega)), d10 32 _ (Or.inl (by omega)), d9 32 _ (Or.inr (by omega)),
      d8 32 _ (Or.inl (by omega)), hHHH7]
  · rw [d13 8 _ (Or.inl (by omega)), d12 8 _ (Or.inl (by omega)), d11 8 _ (Or.inl (by omega)),
      d10 8 _ (Or.inl (by omega)), d9 8 _ (Or.inr (by omega)), d8 8 _ (Or.inr (by omega)),
      d7 8 _ (Or.inr (by omega)), d6 8 _ (Or.inr (by omega))]
  · rw [d13 16 _ (Or.inl (by omega)), d12 16 _ (Or.inl (by omega)), d11 16 _ (Or.inl (by omega)),
      d10 16 _ (Or.inl (by omega)), d9 16 _ (Or.inr (by omega)), m8,
      d7 16 _ (Or.inr (by omega)), d6 16 _ (Or.inr (by omega)),
      d7 48 _ (Or.inl (by omega)), m6]
  · rw [d13 24 _ (Or.inl (by omega)), d12 24 _ (Or.inl (by omega)), d11 24 _ (Or.inl (by omega)),
      d10 24 _ (Or.inl (by omega)), d9 24 _ (Or.inr (by omega)), d8 24 _ (Or.inl (by omega)),
      d7 24 _ (Or.inr (by omega)), d6 24 _ (Or.inr (by omega))]
  · rw [d13 32 _ (Or.inl (by omega)), d12 32 _ (Or.inl (by omega)), d11 32 _ (Or.inl (by omega)),
      d10 32 _ (Or.inl (by omega)), d9 32 _ (Or.inr (by omega)), d8 32 _ (Or.inl (by omega)), hHHH7]
  · rw [d13 40 _ (Or.inl (by omega)), d12 40 _ (Or.inl (by omega)), d11 40 _ (Or.inl (by omega)),
      d10 40 _ (Or.inl (by omega)), d9 40 _ (Or.inr (by omega)), d8 40 _ (Or.inl (by omega)),
      d7 40 _ (Or.inl (by omega)), d6 40 _ (Or.inr (by omega))]
  · rw [d13 48 _ (Or.inl (by omega)), d12 48 _ (Or.inl (by omega)), d11 48 _ (Or.inl (by omega)),
      d10 48 _ (Or.inl (by omega)), hQ9]

private theorem xyzzMadd_tail {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x138) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let X3 := slotMod st 0 (by omega)
    let Y := slotMod st 8 (by omega)
    let ZZ3 := slotMod st 16 (by omega)
    let ZZZ := slotMod st 24 (by omega)
    let hhh := slotMod st 32 (by omega)
    let r := slotMod st 40 (by omega)
    let q := slotMod st 48 (by omega)
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 2496 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzMaddTailPcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x158 ∧ r₁.get .x2 = 0x0efc#32 ∧
      stackXyzzPt st₁ =
        ⟨X3, fpSub (montMul r (fpSub q X3)) (montMul Y hhh), ZZ3, montMul ZZZ hhh⟩ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := madd_checks_3.2.2
  have hp := madd_pcs_pure_3.2
  -- Call 14 (`0x138..0x13e`): ZZZ = fe_mul_ip(ZZZ, T0)
  obtain ⟨c14, sh14, r14, st14, _, e14, rel14, sp14, _, m14, d14, hi14, f0_14, f2_14, ho14⟩ :=
    xyzz_call_feMulIp (dst := 24) (s2 := .stack 32 (by omega)) (pcJal := 0x13c) (imm := 254)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.1 hp.1 hc.2.1 hp.2.1 (by decide) hrel
      (by
        simp only [maddPre14, execPureBlock, execPureOp, RegFile.get_set_of_ne, hsp, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) hf0 hf2
  -- Call 15 (`0x13e..0x146`): T2 = fe_sub(T2, X)
  obtain ⟨c15, sh15, r15, st15, e15, rel15, sp15, _, m15, d15, hi15, f0_15, f2_15, ho15⟩ :=
    xyzz_call_feSub (dst := 48) (s1 := .stack 48 (by omega)) (s2 := .stack 0 (by omega))
      (pcJal := 0x144) (imm := 1144) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.1 hp.2.2.1 hc.2.2.2.1 hp.2.2.2.1 (by decide) rel14
      (by
        simp only [maddPre15, execPureBlock, execPureOp, RegFile.get_set_same,
          RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, sp14, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp14],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_14 f2_14
  -- Call 16 (`0x146..0x14c`): T1 = fe_mul_ip(T1, T2)
  obtain ⟨c16, sh16, r16, st16, _, e16, rel16, sp16, _, m16, d16, hi16, f0_16, f2_16, ho16⟩ :=
    xyzz_call_feMulIp (dst := 40) (s2 := .stack 48 (by omega)) (pcJal := 0x14a) (imm := 240)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.1 hp.2.2.2.2.1 hc.2.2.2.2.2.1 hp.2.2.2.2.2.1 (by decide) rel15
      (by
        simp only [maddPre16, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp15, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp15],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_15 f2_15
  -- Call 17 (`0x14c..0x152`): Y = fe_mul_ip(Y, T0)
  obtain ⟨c17, sh17, r17, st17, _, e17, rel17, sp17, a0_17, m17, d17, hi17, f0_17, f2_17, ho17⟩ :=
    xyzz_call_feMulIp (dst := 8) (s2 := .stack 32 (by omega)) (pcJal := 0x150) (imm := 234)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 (by decide) rel16
      (by
        simp only [maddPre17, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp16, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp16],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_16 f2_16
  -- Call 18 (`0x152..0x158`): Y = fe_sub(T1, Y) (reuses a0)
  obtain ⟨c18, sh18, r18, st18, e18, rel18, sp18, _, m18, d18, hi18, f0_18, f2_18, ho18⟩ :=
    xyzz_call_feSub (dst := 8) (s1 := .stack 40 (by omega)) (s2 := .stack 8 (by omega))
      (pcJal := 0x156) (imm := 1126) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1 (by decide) rel17
      (by
        simp only [maddPre18, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp17, a0_17, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp17],
          by simp [RegFile.get_set_of_ne, a0_17],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_17 f2_17
  simp only [MemSrc.eval_stack] at m14 m15 m16 m17 m18
  change slotMod st14 24 _ = montMul (slotMod st 24 _) (slotMod st 32 _) at m14
  change slotMod st15 48 _ = fpSub (slotMod st14 48 _) (slotMod st14 0 _) at m15
  change slotMod st16 40 _ = montMul (slotMod st15 40 _) (slotMod st15 48 _) at m16
  change slotMod st17 8 _ = montMul (slotMod st16 8 _) (slotMod st16 32 _) at m17
  change slotMod st18 8 _ = fpSub (slotMod st17 40 _) (slotMod st17 8 _) at m18
  have hPt : stackXyzzPt st18 =
      ⟨slotMod st 0 (by omega),
       fpSub (montMul (slotMod st 40 (by omega))
         (fpSub (slotMod st 48 (by omega)) (slotMod st 0 (by omega))))
         (montMul (slotMod st 8 (by omega)) (slotMod st 32 (by omega))),
       slotMod st 16 (by omega),
       montMul (slotMod st 24 (by omega)) (slotMod st 32 (by omega))⟩ := by
    unfold stackXyzzPt
    refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [d18 0 _ (Or.inr (by omega)), d17 0 _ (Or.inr (by omega)), d16 0 _ (Or.inr (by omega)),
        d15 0 _ (Or.inr (by omega)), d14 0 _ (Or.inr (by omega))]
    · rw [m18, d17 40 _ (Or.inl (by omega)), m16, d15 40 _ (Or.inr (by omega)),
        d14 40 _ (Or.inl (by omega)), m15, d14 48 _ (Or.inl (by omega)),
        d14 0 _ (Or.inr (by omega)), m17, d16 8 _ (Or.inr (by omega)),
        d15 8 _ (Or.inr (by omega)), d14 8 _ (Or.inr (by omega)),
        d16 32 _ (Or.inr (by omega)), d15 32 _ (Or.inr (by omega)), d14 32 _ (Or.inl (by omega))]
    · rw [d18 16 _ (Or.inl (by omega)), d17 16 _ (Or.inl (by omega)), d16 16 _ (Or.inr (by omega)),
        d15 16 _ (Or.inr (by omega)), d14 16 _ (Or.inr (by omega))]
    · rw [d18 24 _ (Or.inl (by omega)), d17 24 _ (Or.inl (by omega)), d16 24 _ (Or.inr (by omega)),
        d15 24 _ (Or.inr (by omega)), m14]
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e14 e15) e16) e17) e18
  exact ⟨c18, sh18, r18, st18, _,
    fun clks hcl => by simpa only [xyzzMaddTailPcs, List.append_assoc] using hExAll clks hcl,
    rel18, sp18, hPt,
    fun i hi => by rw [hi18 i hi, hi17 i hi, hi16 i hi, hi15 i hi, hi14 i hi],
    f0_18, f2_18, fun fid h0 h2 => by rw [ho18 fid h0 h2, ho17 fid h0 h2, ho16 fid h0 h2,
      ho15 fid h0 h2, ho14 fid h0 h2]⟩

/-- Full `XyzzExec` spec for `xyzz_madd(a0 = isHi)` (`0x00d2..0x015c`, secret-independent PC trace
`xyzzMaddPcs (!isHi && decide (j = 0))`): updates `(X, Y, ZZ, ZZZ)` to
`xyzzMaddMont (stackXyzzPt st) x2M y2S` when `skipYz = false`, or updates `(X, ZZ)` to its
`(.X, .ZZ)` components when `skipYz = true`. -/
theorem xyzzMadd_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi : Bool} {j raPc : Nat}
    (hj : j < 32) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0xd2)
    (hsp : regs.get .x2 = 0x0efc#32)
    (ha0 : regs.get .x10 = if isHi then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hjSt : st ⟨56, by omega⟩ = BitVec.ofNat 32 j)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let B := evalStack8 st 57 (by omega)
    let bits := combColBits B isHi j
    let idx := combColIdx bits
    let neg := combColNeg bits
    let skipYz := !isHi && decide (j = 0)
    let x2M := evalWords32 (tbl2x4XWords isHi idx)
    let y2M := evalWords32 (tbl2x4YWords isHi idx)
    let y2S := if neg then fpOpp y2M else y2M
    let outPt := xyzzMaddMont (stackXyzzPt st) x2M y2S
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = (if skipYz then 5957 else 8453) →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops (xyzzMaddPcs skipYz)) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ raPc ∧
      (if skipYz then
        slotMod st₁ 0 (by omega) = outPt.X ∧ slotMod st₁ 16 (by omega) = outPt.ZZ
       else stackXyzzPt st₁ = outPt) ∧
      regs₁.get .x2 = 0x0efc#32 ∧ regs₁.get .x1 = BitVec.ofNat 32 raPc ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  have hc1 := madd_checks_1
  have hc3 := madd_checks_3
  have hp1 := madd_pcs_pure_1
  have hp3 := madd_pcs_pure_3
  let B := evalStack8 st 57 (by omega)
  let bits := combColBits B isHi j
  let idx := combColIdx bits
  let neg := combColNeg bits
  let skipYz := !isHi && decide (j = 0)
  have hxOff : tbl2x4WordOff isHi idx + 8 ≤ 264 := by
    unfold tbl2x4WordOff; have := idx.isLt
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hyOff : tbl2x4WordOff isHi idx + 8 + 8 ≤ 264 := by
    unfold tbl2x4WordOff; have := idx.isLt
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  -- `0xd2`: `mv t0, ra`; `0xd4`: `jal ra, get_col`
  have hxD2 : execPureBlock regs st 0xd2 [(2, ⟨.ADD .x5 .x0 .x1⟩)] =
      some (regs.set .x5 (BitVec.ofNat 32 raPc), st, [.fetch 0xd2#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, hra, List.append_nil]
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc1.1 hp1.1 hc1.2.1 hp1.2.1 (by decide) hrel₀ _ hxD2
  -- `get_col` (`0x8..0x54`, 52 steps, returns to `0xd6`)
  obtain ⟨cB, shB, rB, eB, relB, hB14, hB15, hB13, hBpr, fifB⟩ :=
    getCol_exec (isHi := isHi) (j := j) (raPc := 0xd6) hj (by decide) (by decide) relA
      (by simp [RegFile.get_set_of_ne, hsp]) (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_same]) hjSt
  -- `0xd6`: `addi a2, a4, 32`
  have ha2eq : (MemSrc.rodata (tbl2x4WordOff isHi idx) hxOff).baseAddr +
      (32 : Int64).toBitVec.setWidth 32 =
      (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr := by
    simp only [MemSrc.baseAddr]
    have h32 : (32 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 32 := by decide
    rw [h32, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * tbl2x4WordOff isHi idx + 32 = 4 * (tbl2x4WordOff isHi idx + 8) by omega]
  have hxD6 : execPureBlock rB st 0xd6 [(4, ⟨.ADDI .x12 .x14 (.int64 32)⟩)] =
      some (rB.set .x12 (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr, st,
        [.fetch 0xd6#32 4]) := by
    simp only [execPureBlock, execPureOp, List.append_nil]
    rw [hB14, ha2eq]
  obtain ⟨cC, shC, eC, relC, fifC⟩ := xyzz_exec_pureBlock (pcEnd := 0xda) relB
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.1 hp1.2.2.1 hxD6
  -- `0xda..0xe2`: 4 pushes to FIFO1 (`a2`, `a5`, `a3`, `t0`)
  have hf1C : (shC.fifos.get 1).entries = [] := by rw [fifC, fifB, fifA, hf1]
  obtain ⟨cD1, shD1, eD1, relD1, hf1D1, hoD1⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.1
    (by decide) (by decide) relC (by simp [hf1C, bioFifoDepth])
  obtain ⟨cD2, shD2, eD2, relD2, hf1D2, hoD2⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.2.1
    (by decide) (by decide) relD1 (by simp [hf1D1, hf1C, bioFifoDepth])
  obtain ⟨cD3, shD3, eD3, relD3, hf1D3, hoD3⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.2.2.1
    (by decide) (by decide) relD2 (by simp [hf1D2, hf1D1, hf1C, bioFifoDepth])
  obtain ⟨cD4, shD4, eD4, relD4, hf1D4, hoD4⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.2.2.2.1
    (by decide) (by decide) relD3 (by simp [hf1D3, hf1D2, hf1D1, hf1C, bioFifoDepth])
  have hf1D4_eq : (shD4.fifos.get 1).entries =
      [(MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr,
       if neg then 1#32 else 0#32,
       if skipYz then 1#32 else 0#32,
       BitVec.ofNat 32 raPc] := by
    rw [hf1D4, hf1D3, hf1D2, hf1D1, hf1C]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, List.nil_append, List.cons_append]
    rw [hB15, hB13, hBpr .x5 (by simp)]
    simp [RegFile.get_set_of_ne, RegFile.get_set_same, neg, skipYz, bits, B]
  -- Part 1 (`0xe2..0x104`, 1,763 steps) + Part 2 (`0x104..0x134`, 4,131 steps)
  have hspD4 : (rB.set .x12 (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr).get .x2 =
      0x0efc#32 := by
    rw [RegFile.get_set_of_ne _ (by decide), hBpr .x2 (by simp)]
    simp [RegFile.get_set_of_ne, hsp]
  have ha4D4 : (rB.set .x12 (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr).get .x14 =
      (MemSrc.rodata (tbl2x4WordOff isHi idx) hxOff).baseAddr := by
    rw [RegFile.get_set_of_ne _ (by decide), hB14]
  obtain ⟨cE, shE, rE, stE, _, eE, relE, spE, hE0, hE8, hE16, hE24, hE32, hE40, hEhi,
    f0E, f1E, f2E, f3E⟩ :=
    xyzzMadd_part1 hxOff hyOff relD4 hspD4 ha4D4
      (by rw [hoD4 0 (by decide), hoD3 0 (by decide), hoD2 0 (by decide), hoD1 0 (by decide),
        fifC, fifB, fifA, hf0])
      (by rw [hoD4 2 (by decide), hoD3 2 (by decide), hoD2 2 (by decide), hoD1 2 (by decide),
        fifC, fifB, fifA, hf2]) hf1D4_eq
  obtain ⟨cF, shF, rF, stF, _, eF, relF, spF, hF0, hF8, hF16, hF24, hF32, hF40, hF48, hFhi,
    f0F, f2F, hoF⟩ := xyzzMadd_part2 relE spE f0E f2E
  -- `0x134`: `mv a3, x17` (pop `skipYz`); `0x136`: `bnez a3, 0x158`
  have hf1F : (shF.fifos.get 1).entries =
      (if skipYz then 1#32 else 0#32) :: [BitVec.ofNat 32 raPc] := by
    rw [hoF 1 (by decide) (by decide), f1E]
  obtain ⟨cG, shG, eG, relG, hf1G, hoG⟩ := xyzz_fifoPop_ex (fid := 1) hc3.1
    (by decide) (by decide) (by decide) relF hf1F
  have hfd136 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc3.2.1).1
  have htaken : decide ((rF.set .x13 (if skipYz then 1#32 else 0#32)).get .x13 ≠
      (rF.set .x13 (if skipYz then 1#32 else 0#32)).get .x0) = skipYz := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
    cases skipYz <;> decide
  have hbr := ct_step_branch
    (d := ⟨rF.set .x13 (if skipYz then 1#32 else 0#32), mkXyzzKgMem stF, {}⟩)
    (tgt := 0x158) (taken := skipYz) (by decide) (by decide) (by decide) hfd136
    (Or.inr (Or.inl ⟨.x13, .x0, 34, rfl, htaken, by decide⟩))
  have hbrP : checkLeakValidPure [.fetch 0x136#32 2, .branch skipYz] = true :=
    checkLeakValidPure_of_fetch_mem hp3.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hExPre :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec eA eB) eC) (xyzz_one_exec eD1))
      (xyzz_one_exec eD2)) (xyzz_one_exec eD3)) (xyzz_one_exec eD4)) eE) eF) (xyzz_one_exec eG)
  have hAlg := xyzzMadd_seq_eq_xyzzMaddMont (slotMod st 0 (by omega)) (slotMod st 8 (by omega))
    (slotMod st 16 (by omega)) (slotMod st 24 (by omega)) (evalWords32 (tbl2x4XWords isHi idx))
    (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
     else evalWords32 (tbl2x4YWords isHi idx))
  -- Split on PUBLIC `skipYz : Bool`
  by_cases hsk : skipYz = true
  · -- `skipYz = true`: branch taken to `0x158`, pop `ra`, `ret`
    have hbr' : CtReach ⟨⟨rF.set .x13 (if skipYz then 1#32 else 0#32), mkXyzzKgMem stF, {}⟩,
        Int64.ofNat 0x136⟩
        ⟨⟨rF.set .x13 (if skipYz then 1#32 else 0#32), mkXyzzKgMem stF, {}⟩, Int64.ofNat 0x158⟩
        [.fetch 0x136#32 2, .branch skipYz] :=
      ctReach_cast hbr rfl (by simp [hsk]) rfl
    obtain ⟨cH, shH, eH, relH, fifH⟩ := xyzzExec_of_ctReach relG hbr' hbrP (by decide) (by decide)
    have hf1H : (shH.fifos.get 1).entries = [BitVec.ofNat 32 raPc] := by rw [fifH, hf1G]
    obtain ⟨cJ, shJ, eJ, relJ, hf1J, hoJ⟩ := xyzz_fifoPop_ex (fid := 1)
      hc3.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) relH hf1H
    obtain ⟨cK, shK, eK, relK, fifK⟩ := xyzz_exec_ret (pc := 0x15a) (by decide) (by decide)
      hraLt hraEv hc3.2.2.2.2.2.2.2.2.2.2.2.2.2 hp3.2.2.2.2.2.2.2.2.2.2.2
      relJ (by simp [RegFile.get_set_same])
    have hXZZ : slotMod stF 0 (by omega) =
        (xyzzMaddMont (stackXyzzPt st) (evalWords32 (tbl2x4XWords isHi idx))
          (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
           else evalWords32 (tbl2x4YWords isHi idx))).X ∧
        slotMod stF 16 (by omega) =
        (xyzzMaddMont (stackXyzzPt st) (evalWords32 (tbl2x4XWords isHi idx))
          (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
           else evalWords32 (tbl2x4YWords isHi idx))).ZZ := by
      have hX := congrArg XyzzPt.X hAlg
      have hZZ := congrArg XyzzPt.ZZ hAlg
      dsimp only at hX hZZ
      exact ⟨by rw [hF0, hE0, hE32, hE40]; exact hX,
        by rw [hF16, hE16, hE32]; exact hZZ⟩
    have eH' : ∀ clks : List (BitVec 30), clks.length = 1 →
        XyzzExec cG shG clks cH shH [] [0x136#32] := fun clks hcl => by
      simpa only [fetchPcsOfLeak] using eH clks (by simpa [fetchPcsOfLeak] using hcl)
    have hExAll :=
      xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec hExPre eH') (xyzz_one_exec eJ)) eK
    have hsk' : (!isHi && decide (j = 0)) = true := hsk
    exact ⟨cK, shK, (rF.set .x13 (if skipYz then 1#32 else 0#32)).set .x1 (BitVec.ofNat 32 raPc),
      stF, _,
      fun clks hcl => by
        rw [hsk'] at hcl ⊢
        simpa only [xyzzMaddPcs, ↓reduceIte, blockPcs, List.map,
          List.nil_append, List.append_nil, List.append_assoc,
            List.cons_append] using hExAll clks hcl,
      relK, by rw [hsk']; simpa only [↓reduceIte] using hXZZ,
      by simp [RegFile.get_set_of_ne, spF], by simp [RegFile.get_set_same],
      fun i hi => by rw [hFhi i hi, hEhi i hi],
      by rw [fifK, hoJ 0 (by decide), fifH, hoG 0 (by decide), f0F],
      by rw [fifK, hf1J],
      by rw [fifK, hoJ 2 (by decide), fifH, hoG 2 (by decide), f2F],
      by rw [fifK, hoJ 3 (by decide), fifH, hoG 3 (by decide), hoF 3 (by decide) (by decide),
        f3E, hoD4 3 (by decide), hoD3 3 (by decide), hoD2 3 (by decide), hoD1 3 (by decide),
        fifC, fifB, fifA]⟩
  · -- `skipYz = false`: fall through to `0x138`, run tail (`2,496` steps), pop `ra`, `ret`
    have hskF : skipYz = false := Bool.eq_false_iff.mpr hsk
    have hsk' : (!isHi && decide (j = 0)) = false := hskF
    have hbr' : CtReach ⟨⟨rF.set .x13 (if skipYz then 1#32 else 0#32), mkXyzzKgMem stF, {}⟩,
        Int64.ofNat 0x136⟩
        ⟨⟨rF.set .x13 (if skipYz then 1#32 else 0#32), mkXyzzKgMem stF, {}⟩, Int64.ofNat 0x138⟩
        [.fetch 0x136#32 2, .branch skipYz] :=
      ctReach_cast hbr rfl (by simp [hskF]) rfl
    obtain ⟨cH, shH, eH, relH, fifH⟩ := xyzzExec_of_ctReach relG hbr' hbrP (by decide) (by decide)
    obtain ⟨cI, shI, rI, stI, _, eI, relI, spI, hIPt, hIhi, f0I, f2I, hoI⟩ :=
      xyzzMadd_tail relH (by simp [RegFile.get_set_of_ne, spF])
        (by rw [fifH, hoG 0 (by decide), f0F]) (by rw [fifH, hoG 2 (by decide), f2F])
    have hf1I : (shI.fifos.get 1).entries = [BitVec.ofNat 32 raPc] := by
      rw [hoI 1 (by decide) (by decide), fifH, hf1G]
    obtain ⟨cJ, shJ, eJ, relJ, hf1J, hoJ⟩ := xyzz_fifoPop_ex (fid := 1)
      hc3.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) relI hf1I
    obtain ⟨cK, shK, eK, relK, fifK⟩ := xyzz_exec_ret (pc := 0x15a) (by decide) (by decide)
      hraLt hraEv hc3.2.2.2.2.2.2.2.2.2.2.2.2.2 hp3.2.2.2.2.2.2.2.2.2.2.2
      relJ (by simp [RegFile.get_set_same])
    have hPtEq : stackXyzzPt stI =
        xyzzMaddMont (stackXyzzPt st) (evalWords32 (tbl2x4XWords isHi idx))
          (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
           else evalWords32 (tbl2x4YWords isHi idx)) := by
      rw [hIPt, hF0, hF8, hF16, hF24, hF32, hF40, hF48, hE0, hE8, hE16, hE24, hE32, hE40]
      exact hAlg
    have eH' : ∀ clks : List (BitVec 30), clks.length = 1 →
        XyzzExec cG shG clks cH shH [] [0x136#32] := fun clks hcl => by
      simpa only [fetchPcsOfLeak] using eH clks (by simpa [fetchPcsOfLeak] using hcl)
    have hExAll :=
      xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec hExPre eH') eI)
        (xyzz_one_exec eJ)) eK
    exact ⟨cK, shK, rI.set .x1 (BitVec.ofNat 32 raPc), stI, _,
      fun clks hcl => by
        rw [hsk'] at hcl ⊢
        simpa only [xyzzMaddPcs, Bool.false_eq_true, ↓reduceIte, blockPcs, List.map,
          List.nil_append, List.append_nil, List.append_assoc,
            List.cons_append] using hExAll clks hcl,
      relK, by rw [hsk']; simpa only [Bool.false_eq_true, ↓reduceIte] using hPtEq,
      by simp [RegFile.get_set_of_ne, spI], by simp [RegFile.get_set_same],
      fun i hi => by rw [hIhi i hi, hFhi i hi, hEhi i hi],
      by rw [fifK, hoJ 0 (by decide), f0I], by rw [fifK, hf1J],
      by rw [fifK, hoJ 2 (by decide), f2I],
      by rw [fifK, hoJ 3 (by decide), hoI 3 (by decide) (by decide), fifH, hoG 3 (by decide),
        hoF 3 (by decide) (by decide), f3E, hoD4 3 (by decide), hoD3 3 (by decide),
        hoD2 3 (by decide), hoD1 3 (by decide), fifC, fifB, fifA]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
