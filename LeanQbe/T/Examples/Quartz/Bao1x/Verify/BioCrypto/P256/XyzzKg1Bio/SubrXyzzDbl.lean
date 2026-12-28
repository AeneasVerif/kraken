/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.XyzzCallKit
import Kraken.RISCV.Regs

/-!
# XYZZ Point Doubling (`xyzz_dbl`, `0x54..0xd2`)

Exact 7,968-step 100% constant-time `XyzzExec` specification for `xyzz_dbl` (`0x54..0xd2`,
18 field calls), proving the updated 4-slot XYZZ tuple `(X, Y, ZZ, ZZZ)` equals `xyzzDblMont`
mod `p256` while preserving `sp`, `ra`, `st[56..64]` (`j, B`), and all FIFOs.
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

/-! ## 1. Algebraic Equivalence with `xyzzDblMont` -/

/-- `xyzz_dbl` computes `M = (X + ZZ) * (3*(X - ZZ))` and `X3 = (M^2 - S) - S`, matching
`xyzzDblMont` on every component mod `p256`. -/
theorem xyzzDbl_seq_eq_xyzzDblMont (X Y ZZ ZZZ : Nat) :
    let u := fpAdd Y Y
    let v := montSqr u
    let w := montMul u v
    let zzz3 := montMul ZZZ w
    let yw := montMul Y w
    let xPzz := fpAdd X ZZ
    let xMzz := fpSub X ZZ
    let zz3 := montMul ZZ v
    let s := montMul v X
    let xMzz2 := fpAdd xMzz xMzz
    let xMzz3 := fpAdd xMzz xMzz2
    let m := montMul xPzz xMzz3
    let m2 := montSqr m
    let x3a := fpSub m2 s
    let x3 := fpSub x3a s
    let sMx3 := fpSub s x3
    let ms := montMul sMx3 m
    let y3 := fpSub ms yw
    (⟨x3, y3, zz3, zzz3⟩ : XyzzPt) = xyzzDblMont ⟨X, Y, ZZ, ZZZ⟩ := by
  dsimp only [xyzzDblMont]
  have hltS : ∀ a b, fpSub a b < p256 := fun _ _ => Nat.mod_lt _ p256_pos'
  have hltM : ∀ a b, montMul a b < p256 := fun _ _ => Nat.mod_lt _ p256_pos'
  have hcomm : ∀ a b, toFpD (montMul a b) = toFpD (montMul b a) := fun a b => by
    simp only [toFpD_montMul]; grobner
  have hM : toFpD (montMul (fpAdd X ZZ) (fpAdd (fpSub X ZZ) (fpAdd (fpSub X ZZ) (fpSub X ZZ)))) =
      toFpD (fpAdd (fpAdd (montMul (fpAdd X ZZ) (fpSub X ZZ)) (montMul (fpAdd X ZZ) (fpSub X ZZ)))
        (montMul (fpAdd X ZZ) (fpSub X ZZ))) := by
    simp only [toFpD_add, toFpD_montMul]; grobner
  have hS : toFpD (montMul (montSqr (fpAdd Y Y)) X) = toFpD (montMul X (montSqr (fpAdd Y Y))) :=
    hcomm _ _
  have hX3 : ∀ m1 m2 s1 s2, toFpD m1 = toFpD m2 → toFpD s1 = toFpD s2 →
      toFpD (fpSub (fpSub (montSqr m1) s1) s1) = toFpD (fpSub (montSqr m2) (fpAdd s2 s2)) := by
    intro m1 m2 s1 s2 hm hs
    simp only [toFpD_add, toFpD_sub, toFpD_montSqr, hm, hs]; grobner
  have hX3eq := hX3 _ _ _ _ hM hS
  have hY3 : ∀ m1 m2 s1 s2 x1 x2 y1 y2, toFpD m1 = toFpD m2 → toFpD s1 = toFpD s2 →
      toFpD x1 = toFpD x2 → toFpD y1 = toFpD y2 →
      toFpD (fpSub (montMul (fpSub s1 x1) m1) y1) =
        toFpD (fpSub (montMul m2 (fpSub s2 x2)) y2) := by
    intro m1 m2 s1 s2 x1 x2 y1 y2 hm hs hx hy
    simp only [toFpD_sub, toFpD_montMul, hm, hs, hx, hy]
    grobner
  have hx := eq_of_toFpD_eq (hltS _ _) (hltS _ _) hX3eq
  have hy := eq_of_toFpD_eq (hltS _ _) (hltS _ _)
    (hY3 _ _ _ _ _ _ _ _ hM hS hX3eq
      (hcomm Y (montMul (fpAdd Y Y) (montSqr (fpAdd Y Y)))))
  have hzz := eq_of_toFpD_eq (hltM _ _) (hltM _ _) (hcomm ZZ (montSqr (fpAdd Y Y)))
  have hzzz := eq_of_toFpD_eq (hltM _ _) (hltM _ _)
    (hcomm ZZZ (montMul (fpAdd Y Y) (montSqr (fpAdd Y Y))))
  exact (XyzzPt.mk.injEq ..).mpr ⟨hx, hy, hzz, hzzz⟩

/-! ## 2. Instruction Specs, Static Checks & PC Trace (`0x54..0xd2`) -/

noncomputable def dblPre1 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 32)⟩),
   (2, ⟨.ADD .x12 .x0 .x11⟩)]
noncomputable def dblPre2 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 128)⟩)]
noncomputable def dblPre3 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre4 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 96)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def dblPre5 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def dblPre6 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADD .x11 .x0 .x2⟩),
   (2, ⟨.ADDI .x12 .x2 (.int64 64)⟩)]
noncomputable def dblPre7 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x11 .x0 .x2⟩),
   (2, ⟨.ADDI .x12 .x2 (.int64 64)⟩)]
noncomputable def dblPre8 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 64)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre9 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def dblPre10 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 192)⟩),
   (2, ⟨.ADD .x12 .x0 .x11⟩)]
noncomputable def dblPre11 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩),
   (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def dblPre12 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def dblPre13 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 128)⟩)]
noncomputable def dblPre14 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x2⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre15 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x2⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre16 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩),
   (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def dblPre17 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def dblPre18 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 160)⟩),
   (2, ⟨.ADD .x12 .x0 .x10⟩)]

private theorem dbl_checks_1 :
    checkBioIoOp 0x54 2 (.ADD .x17 .x0 .x1) = true ∧
    checkHalfSpecs 0x56 dblPre1 = true ∧
      checkHalfSpecs 0x5c [(2, ⟨.JAL .x1 (.int64 1312)⟩)] = true ∧
    checkHalfSpecs 0x5e dblPre2 = true ∧ checkHalfSpecs 0x62 [(2, ⟨.JAL .x1 (.int64 466)⟩)] = true ∧
    checkHalfSpecs 0x64 dblPre3 = true ∧ checkHalfSpecs 0x68 [(2, ⟨.JAL .x1 (.int64 466)⟩)] = true ∧
    checkHalfSpecs 0x6a dblPre4 = true ∧ checkHalfSpecs 0x6e [(2, ⟨.JAL .x1 (.int64 460)⟩)] = true ∧
    checkHalfSpecs 0x70 dblPre5 = true ∧ checkHalfSpecs 0x74 [(2, ⟨.JAL .x1 (.int64 454)⟩)] = true ∧
    checkHalfSpecs 0x76 dblPre6 = true ∧
      checkHalfSpecs 0x7c [(2, ⟨.JAL .x1 (.int64 1280)⟩)] = true ∧
    checkHalfSpecs 0x7e dblPre7 = true ∧
      checkHalfSpecs 0x84 [(2, ⟨.JAL .x1 (.int64 1336)⟩)] = true ∧
    checkHalfSpecs 0x86 dblPre8 = true ∧ checkHalfSpecs 0x8a [(2, ⟨.JAL .x1 (.int64 432)⟩)] = true ∧
    checkHalfSpecs 0x8c dblPre9 = true ∧
      checkHalfSpecs 0x90 [(2, ⟨.JAL .x1 (.int64 426)⟩)] = true := by
  decide +kernel

private theorem dbl_checks_2 :
    checkHalfSpecs 0x92 dblPre10 = true ∧
      checkHalfSpecs 0x98 [(2, ⟨.JAL .x1 (.int64 1252)⟩)] = true ∧
    checkHalfSpecs 0x9a dblPre11 = true ∧
      checkHalfSpecs 0xa0 [(2, ⟨.JAL .x1 (.int64 1244)⟩)] = true ∧
    checkHalfSpecs 0xa2 dblPre12 = true ∧
      checkHalfSpecs 0xa6 [(2, ⟨.JAL .x1 (.int64 404)⟩)] = true ∧
    checkHalfSpecs 0xa8 dblPre13 = true ∧
      checkHalfSpecs 0xac [(2, ⟨.JAL .x1 (.int64 392)⟩)] = true ∧
    checkHalfSpecs 0xae dblPre14 = true ∧
      checkHalfSpecs 0xb2 [(2, ⟨.JAL .x1 (.int64 1290)⟩)] = true ∧
    checkHalfSpecs 0xb4 dblPre15 = true ∧
      checkHalfSpecs 0xb8 [(2, ⟨.JAL .x1 (.int64 1284)⟩)] = true ∧
    checkHalfSpecs 0xba dblPre16 = true ∧
      checkHalfSpecs 0xc0 [(2, ⟨.JAL .x1 (.int64 1276)⟩)] = true ∧
    checkHalfSpecs 0xc2 dblPre17 = true ∧
      checkHalfSpecs 0xc4 [(2, ⟨.JAL .x1 (.int64 374)⟩)] = true ∧
    checkHalfSpecs 0xc6 dblPre18 = true ∧
      checkHalfSpecs 0xcc [(2, ⟨.JAL .x1 (.int64 1264)⟩)] = true ∧
    checkBioIoOp 0xce 2 (.ADD .x1 .x0 .x17) = true ∧
    checkHalfSpecs 0xd0 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem dbl_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x56 dblPre1) = true ∧ checkPcsValidPureFast [0x5c] = true ∧
    checkPcsValidPureFast (blockPcs 0x5e dblPre2) = true ∧ checkPcsValidPureFast [0x62] = true ∧
    checkPcsValidPureFast (blockPcs 0x64 dblPre3) = true ∧ checkPcsValidPureFast [0x68] = true ∧
    checkPcsValidPureFast (blockPcs 0x6a dblPre4) = true ∧ checkPcsValidPureFast [0x6e] = true ∧
    checkPcsValidPureFast (blockPcs 0x70 dblPre5) = true ∧ checkPcsValidPureFast [0x74] = true ∧
    checkPcsValidPureFast (blockPcs 0x76 dblPre6) = true ∧ checkPcsValidPureFast [0x7c] = true ∧
    checkPcsValidPureFast (blockPcs 0x7e dblPre7) = true ∧ checkPcsValidPureFast [0x84] = true ∧
    checkPcsValidPureFast (blockPcs 0x86 dblPre8) = true ∧ checkPcsValidPureFast [0x8a] = true ∧
    checkPcsValidPureFast (blockPcs 0x8c dblPre9) = true ∧ checkPcsValidPureFast [0x90] = true ∧
    checkPcsValidPureFast (blockPcs 0x92 dblPre10) = true ∧ checkPcsValidPureFast [0x98] = true ∧
    checkPcsValidPureFast (blockPcs 0x9a dblPre11) = true ∧ checkPcsValidPureFast [0xa0] = true ∧
    checkPcsValidPureFast (blockPcs 0xa2 dblPre12) = true ∧ checkPcsValidPureFast [0xa6] = true ∧
    checkPcsValidPureFast (blockPcs 0xa8 dblPre13) = true ∧ checkPcsValidPureFast [0xac] = true ∧
    checkPcsValidPureFast (blockPcs 0xae dblPre14) = true ∧ checkPcsValidPureFast [0xb2] = true ∧
    checkPcsValidPureFast (blockPcs 0xb4 dblPre15) = true ∧ checkPcsValidPureFast [0xb8] = true ∧
    checkPcsValidPureFast (blockPcs 0xba dblPre16) = true ∧ checkPcsValidPureFast [0xc0] = true ∧
    checkPcsValidPureFast (blockPcs 0xc2 dblPre17) = true ∧ checkPcsValidPureFast [0xc4] = true ∧
    checkPcsValidPureFast (blockPcs 0xc6 dblPre18) = true ∧ checkPcsValidPureFast [0xcc] = true ∧
    checkPcsValidPureFast [0xd0] = true := by decide +kernel

/-- Secret-independent PC trace of `xyzz_dbl` part 1 (`0x56..0x92`, 5,010 steps). -/
noncomputable def xyzzDblPart1Pcs : List (BitVec 32) :=
  (((blockPcs 0x56 dblPre1).map (BitVec.ofNat 32) ++ [0x5c#32]) ++ feAddPcs) ++
  (((blockPcs 0x5e dblPre2).map (BitVec.ofNat 32) ++ [0x62#32]) ++ feSqrPcs) ++
  (((blockPcs 0x64 dblPre3).map (BitVec.ofNat 32) ++ [0x68#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x6a dblPre4).map (BitVec.ofNat 32) ++ [0x6e#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x70 dblPre5).map (BitVec.ofNat 32) ++ [0x74#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x76 dblPre6).map (BitVec.ofNat 32) ++ [0x7c#32]) ++ feAddPcs) ++
  (((blockPcs 0x7e dblPre7).map (BitVec.ofNat 32) ++ [0x84#32]) ++ feSubPcs) ++
  (((blockPcs 0x86 dblPre8).map (BitVec.ofNat 32) ++ [0x8a#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x8c dblPre9).map (BitVec.ofNat 32) ++ [0x90#32]) ++ feMulIpPcs)

/-- Secret-independent PC trace of `xyzz_dbl` part 2 (`0x92..0xce`, 2,955 steps). -/
noncomputable def xyzzDblPart2Pcs : List (BitVec 32) :=
  (((blockPcs 0x92 dblPre10).map (BitVec.ofNat 32) ++ [0x98#32]) ++ feAddPcs) ++
  (((blockPcs 0x9a dblPre11).map (BitVec.ofNat 32) ++ [0xa0#32]) ++ feAddPcs) ++
  (((blockPcs 0xa2 dblPre12).map (BitVec.ofNat 32) ++ [0xa6#32]) ++ feMulIpPcs) ++
  (((blockPcs 0xa8 dblPre13).map (BitVec.ofNat 32) ++ [0xac#32]) ++ feSqrPcs) ++
  (((blockPcs 0xae dblPre14).map (BitVec.ofNat 32) ++ [0xb2#32]) ++ feSubPcs) ++
  (((blockPcs 0xb4 dblPre15).map (BitVec.ofNat 32) ++ [0xb8#32]) ++ feSubPcs) ++
  (((blockPcs 0xba dblPre16).map (BitVec.ofNat 32) ++ [0xc0#32]) ++ feSubPcs) ++
  (((blockPcs 0xc2 dblPre17).map (BitVec.ofNat 32) ++ [0xc4#32]) ++ feMulIpPcs) ++
  (((blockPcs 0xc6 dblPre18).map (BitVec.ofNat 32) ++ [0xcc#32]) ++ feSubPcs)

/-- Exact secret-independent PC trace of `xyzz_dbl` (`0x54..0xd2`, 7,968 steps). -/
noncomputable def xyzzDblPcs : List (BitVec 32) :=
  [0x54#32] ++ xyzzDblPart1Pcs ++ xyzzDblPart2Pcs ++ [0xce#32, 0xd0#32]

theorem xyzzDblPcs_length : xyzzDblPcs.length = 7968 := by
  simp only [xyzzDblPcs, xyzzDblPart1Pcs, xyzzDblPart2Pcs, List.length_append, List.length_map,
    blockPcs_length, List.length_cons, List.length_nil, feAddPcs_length, feSubPcs_length,
    feMulIpPcs_length, feSqrPcs_length, dblPre1, dblPre2, dblPre3, dblPre4, dblPre5, dblPre6,
    dblPre7, dblPre8, dblPre9, dblPre10, dblPre11, dblPre12, dblPre13, dblPre14, dblPre15,
    dblPre16, dblPre17, dblPre18]

/-! ## 3. Part 1 (`0x56..0x92`), Part 2 (`0x92..0xce`), and Full `xyzzDbl_exec` -/

private theorem xyzzDbl_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x56) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let X := slotMod st 0 (by omega)
    let Y := slotMod st 8 (by omega)
    let ZZ := slotMod st 16 (by omega)
    let ZZZ := slotMod st 24 (by omega)
    let u := fpAdd Y Y
    let v := montSqr u
    let w := montMul u v
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 5010 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzDblPart1Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x92 ∧ r₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 8 (by omega) = montMul Y w ∧
      slotMod st₁ 16 (by omega) = montMul ZZ v ∧
      slotMod st₁ 24 (by omega) = montMul ZZZ w ∧
      slotMod st₁ 32 (by omega) = fpAdd X ZZ ∧
      slotMod st₁ 40 (by omega) = montMul v X ∧
      slotMod st₁ 48 (by omega) = fpSub X ZZ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := dbl_checks_1
  have hp := dbl_pcs_pure
  -- Call 1 (`0x56..0x5e`): T0 = fe_add(Y, Y)
  obtain ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, _, m1, d1, hi1, f0_1, f2_1, ho1⟩ :=
    xyzz_call_feAdd (dst := 32) (src1 := 8) (src2 := 8) (pcJal := 0x5c) (imm := 1312)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.1 hp.1 hc.2.2.1 hp.2.1 (by decide) hrel
      (by
        simp only [dblPre1, execPureBlock, execPureOp, RegFile.get_set_same,
          RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, hsp, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same]⟩) hf0 hf2
  -- Call 2 (`0x5e..0x64`): T1 = fe_sqr(T0)
  obtain ⟨c2, sh2, r2, st2, _, e2, rel2, sp2, _, m2, d2, hi2, f0_2, f2_2, ho2⟩ :=
    xyzz_call_feSqr (dst := 40) (src := 32) (pcJal := 0x62) (imm := 466)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.1 hp.2.2.1 hc.2.2.2.2.1 hp.2.2.2.1 (by decide) rel1
      (by
        simp only [dblPre2, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp1, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp1],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_same]⟩)
      f0_1 f2_1
  -- Call 3 (`0x64..0x6a`): T0 = fe_mul_ip(T0, T1)
  obtain ⟨c3, sh3, r3, st3, _, e3, rel3, sp3, _, m3, d3, hi3, f0_3, f2_3, ho3⟩ :=
    xyzz_call_feMulIp (dst := 32) (s2 := .stack 40 (by omega)) (pcJal := 0x68) (imm := 466)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.1 hp.2.2.2.2.1 hc.2.2.2.2.2.2.1 hp.2.2.2.2.2.1 (by decide) rel2
      (by
        simp only [dblPre3, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp2, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp2],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_2 f2_2
  -- Call 4 (`0x6a..0x70`): ZZZ = fe_mul_ip(ZZZ, T0)
  obtain ⟨c4, sh4, r4, st4, _, e4, rel4, sp4, _, m4, d4, hi4, f0_4, f2_4, ho4⟩ :=
    xyzz_call_feMulIp (dst := 24) (s2 := .stack 32 (by omega)) (pcJal := 0x6e) (imm := 460)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 (by decide) rel3
      (by
        simp only [dblPre4, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp3, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp3],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_3 f2_3
  -- Call 5 (`0x70..0x76`): Y = fe_mul_ip(Y, T0)
  obtain ⟨c5, sh5, r5, st5, _, e5, rel5, sp5, _, m5, d5, hi5, f0_5, f2_5, ho5⟩ :=
    xyzz_call_feMulIp (dst := 8) (s2 := .stack 32 (by omega)) (pcJal := 0x74) (imm := 454)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
      (by decide) rel4
      (by
        simp only [dblPre5, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp4, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp4],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_4 f2_4
  -- Call 6 (`0x76..0x7e`): T0 = fe_add(X, ZZ)
  obtain ⟨c6, sh6, r6, st6, _, e6, rel6, sp6, _, m6, d6, hi6, f0_6, f2_6, ho6⟩ :=
    xyzz_call_feAdd (dst := 32) (src1 := 0) (src2 := 16) (pcJal := 0x7c) (imm := 1280)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel5
      (by
        simp only [dblPre6, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp5, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp5],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same]⟩) f0_5 f2_5
  -- Call 7 (`0x7e..0x86`): T2 = fe_sub(X, ZZ)
  obtain ⟨c7, sh7, r7, st7, e7, rel7, sp7, _, m7, d7, hi7, f0_7, f2_7, ho7⟩ :=
    xyzz_call_feSub (dst := 48) (s1 := .stack 0 (by omega)) (s2 := .stack 16 (by omega))
      (pcJal := 0x84) (imm := 1336) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel6
      (by
        simp only [dblPre7, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp6, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp6],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_6 f2_6
  -- Call 8 (`0x86..0x8c`): ZZ = fe_mul_ip(ZZ, T1)
  obtain ⟨c8, sh8, r8, st8, _, e8, rel8, sp8, _, m8, d8, hi8, f0_8, f2_8, ho8⟩ :=
    xyzz_call_feMulIp (dst := 16) (s2 := .stack 40 (by omega)) (pcJal := 0x8a) (imm := 432)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel7
      (by
        simp only [dblPre8, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp7, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp7],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_7 f2_7
  -- Call 9 (`0x8c..0x92`): T1 = fe_mul_ip(T1, X)
  obtain ⟨c9, sh9, r9, st9, _, e9, rel9, sp9, _, m9, d9, hi9, f0_9, f2_9, ho9⟩ :=
    xyzz_call_feMulIp (dst := 40) (s2 := .stack 0 (by omega)) (pcJal := 0x90) (imm := 426)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel8
      (by
        simp only [dblPre9, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp8, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp8],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_8 f2_8
  simp only [MemSrc.eval_stack] at m3 m4 m5 m7 m8 m9
  change slotMod st3 32 _ = montMul (slotMod st2 32 _) (slotMod st2 40 _) at m3
  change slotMod st4 24 _ = montMul (slotMod st3 24 _) (slotMod st3 32 _) at m4
  change slotMod st5 8 _ = montMul (slotMod st4 8 _) (slotMod st4 32 _) at m5
  change slotMod st7 48 _ = fpSub (slotMod st6 0 _) (slotMod st6 16 _) at m7
  change slotMod st8 16 _ = montMul (slotMod st7 16 _) (slotMod st7 40 _) at m8
  change slotMod st9 40 _ = montMul (slotMod st8 40 _) (slotMod st8 0 _) at m9
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e1 e2) e3) e4) e5) e6) e7) e8) e9
  refine ⟨c9, sh9, r9, st9, _,
    fun clks hcl => by simpa only [xyzzDblPart1Pcs, List.append_assoc] using hExAll clks hcl,
    rel9, sp9, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi9 i hi, hi8 i hi, hi7 i hi, hi6 i hi, hi5 i hi, hi4 i hi, hi3 i hi,
      hi2 i hi, hi1 i hi],
    f0_9, f2_9, fun fid h0 h2 => by rw [ho9 fid h0 h2, ho8 fid h0 h2, ho7 fid h0 h2,
      ho6 fid h0 h2, ho5 fid h0 h2, ho4 fid h0 h2, ho3 fid h0 h2, ho2 fid h0 h2, ho1 fid h0 h2]⟩
  · rw [d9 8 _ (Or.inr (by omega)), d8 8 _ (Or.inr (by omega)), d7 8 _ (Or.inr (by omega)),
      d6 8 _ (Or.inr (by omega)), m5, d4 8 _ (Or.inr (by omega)), d3 8 _ (Or.inr (by omega)),
      d2 8 _ (Or.inr (by omega)), d1 8 _ (Or.inr (by omega)), d4 32 _ (Or.inl (by omega)),
      m3, d2 32 _ (Or.inr (by omega)), m2, m1]
  · rw [d9 16 _ (Or.inr (by omega)), m8, d7 16 _ (Or.inr (by omega)), d6 16 _ (Or.inr (by omega)),
      d5 16 _ (Or.inl (by omega)), d4 16 _ (Or.inr (by omega)), d3 16 _ (Or.inr (by omega)),
      d2 16 _ (Or.inr (by omega)), d1 16 _ (Or.inr (by omega)),
      d7 40 _ (Or.inr (by omega)), d6 40 _ (Or.inl (by omega)), d5 40 _ (Or.inl (by omega)),
      d4 40 _ (Or.inl (by omega)), d3 40 _ (Or.inl (by omega)), m2, m1]
  · rw [d9 24 _ (Or.inr (by omega)), d8 24 _ (Or.inl (by omega)), d7 24 _ (Or.inr (by omega)),
      d6 24 _ (Or.inr (by omega)), d5 24 _ (Or.inl (by omega)), m4,
      d3 24 _ (Or.inr (by omega)), d2 24 _ (Or.inr (by omega)), d1 24 _ (Or.inr (by omega)),
      m3, d2 32 _ (Or.inr (by omega)), m2, m1]
  · rw [d9 32 _ (Or.inr (by omega)), d8 32 _ (Or.inl (by omega)), d7 32 _ (Or.inr (by omega)),
      m6, d5 0 _ (Or.inr (by omega)), d4 0 _ (Or.inr (by omega)), d3 0 _ (Or.inr (by omega)),
      d2 0 _ (Or.inr (by omega)), d1 0 _ (Or.inr (by omega)),
      d5 16 _ (Or.inl (by omega)), d4 16 _ (Or.inr (by omega)), d3 16 _ (Or.inr (by omega)),
      d2 16 _ (Or.inr (by omega)), d1 16 _ (Or.inr (by omega))]
  · rw [m9, d8 40 _ (Or.inl (by omega)), d7 40 _ (Or.inr (by omega)), d6 40 _ (Or.inl (by omega)),
      d5 40 _ (Or.inl (by omega)), d4 40 _ (Or.inl (by omega)), d3 40 _ (Or.inl (by omega)),
      m2, m1, d8 0 _ (Or.inr (by omega)), d7 0 _ (Or.inr (by omega)), d6 0 _ (Or.inr (by omega)),
      d5 0 _ (Or.inr (by omega)), d4 0 _ (Or.inr (by omega)), d3 0 _ (Or.inr (by omega)),
      d2 0 _ (Or.inr (by omega)), d1 0 _ (Or.inr (by omega))]
  · rw [d9 48 _ (Or.inl (by omega)), d8 48 _ (Or.inl (by omega)), m7,
      d6 0 _ (Or.inr (by omega)), d5 0 _ (Or.inr (by omega)), d4 0 _ (Or.inr (by omega)),
      d3 0 _ (Or.inr (by omega)), d2 0 _ (Or.inr (by omega)), d1 0 _ (Or.inr (by omega)),
      d6 16 _ (Or.inr (by omega)), d5 16 _ (Or.inl (by omega)), d4 16 _ (Or.inr (by omega)),
      d3 16 _ (Or.inr (by omega)), d2 16 _ (Or.inr (by omega)), d1 16 _ (Or.inr (by omega))]

private theorem xyzzDbl_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x92) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let yw := slotMod st 8 (by omega)
    let zz3 := slotMod st 16 (by omega)
    let zzz3 := slotMod st 24 (by omega)
    let xPzz := slotMod st 32 (by omega)
    let s := slotMod st 40 (by omega)
    let xMzz := slotMod st 48 (by omega)
    let m := montMul xPzz (fpAdd xMzz (fpAdd xMzz xMzz))
    let x3 := fpSub (fpSub (montSqr m) s) s
    let y3 := fpSub (montMul (fpSub s x3) m) yw
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 2955 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzDblPart2Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0xce ∧ r₁.get .x2 = 0x0efc#32 ∧
      stackXyzzPt st₁ = ⟨x3, y3, zz3, zzz3⟩ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := dbl_checks_2
  have hp := dbl_pcs_pure.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Call 10 (`0x92..0x9a`): X = fe_add(T2, T2)
  obtain ⟨c10, sh10, r10, st10, _, e10, rel10, sp10, _, m10, d10, hi10, f0_10, f2_10, ho10⟩ :=
    xyzz_call_feAdd (dst := 0) (src1 := 48) (src2 := 48) (pcJal := 0x98) (imm := 1252)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.1 hp.1 hc.2.1 hp.2.1 (by decide) hrel
      (by
        simp only [dblPre10, execPureBlock, execPureOp, RegFile.get_set_same,
          RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, hsp, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same]⟩) hf0 hf2
  -- Call 11 (`0x9a..0xa2`): T2 = fe_add(T2, X)
  obtain ⟨c11, sh11, r11, st11, _, e11, rel11, sp11, _, m11, d11, hi11, f0_11, f2_11, ho11⟩ :=
    xyzz_call_feAdd (dst := 48) (src1 := 48) (src2 := 0) (pcJal := 0xa0) (imm := 1244)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.1 hp.2.2.1 hc.2.2.2.1 hp.2.2.2.1 (by decide) rel10
      (by
        simp only [dblPre11, execPureBlock, execPureOp, RegFile.get_set_same,
          RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, sp10, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp10],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same]⟩) f0_10 f2_10
  -- Call 12 (`0xa2..0xa8`): T0 = fe_mul_ip(T0, T2)
  obtain ⟨c12, sh12, r12, st12, _, e12, rel12, sp12, _, m12, d12, hi12, f0_12, f2_12, ho12⟩ :=
    xyzz_call_feMulIp (dst := 32) (s2 := .stack 48 (by omega)) (pcJal := 0xa6) (imm := 404)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.1 hp.2.2.2.2.1 hc.2.2.2.2.2.1 hp.2.2.2.2.2.1 (by decide) rel11
      (by
        simp only [dblPre12, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp11, ne_eq,
          reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp11],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_11 f2_11
  -- Call 13 (`0xa8..0xae`): X = fe_sqr(T0)
  obtain ⟨c13, sh13, r13, st13, _, e13, rel13, sp13, a0_13, m13, d13, hi13, f0_13, f2_13, ho13⟩ :=
    xyzz_call_feSqr (dst := 0) (src := 32) (pcJal := 0xac) (imm := 392)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 (by decide) rel12
      (by
        simp only [dblPre13, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp12, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp12],
          by simp [RegFile.get_set_of_ne], by simp [RegFile.get_set_same]⟩)
      f0_12 f2_12
  -- Call 14 (`0xae..0xb4`): X = fe_sub(X, T1) (reuses a0)
  obtain ⟨c14, sh14, r14, st14, e14, rel14, sp14, a0_14, m14, d14, hi14, f0_14, f2_14, ho14⟩ :=
    xyzz_call_feSub (dst := 0) (s1 := .stack 0 (by omega)) (s2 := .stack 40 (by omega))
      (pcJal := 0xb2) (imm := 1290) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1 (by decide) rel13
      (by
        simp only [dblPre14, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp13, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp13],
          by simp [RegFile.get_set_of_ne, a0_13],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_13 f2_13
  -- Call 15 (`0xb4..0xba`): X = fe_sub(X, T1) (reuses a0)
  obtain ⟨c15, sh15, r15, st15, e15, rel15, sp15, _, m15, d15, hi15, f0_15, f2_15, ho15⟩ :=
    xyzz_call_feSub (dst := 0) (s1 := .stack 0 (by omega)) (s2 := .stack 40 (by omega))
      (pcJal := 0xb8) (imm := 1284) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel14
      (by
        simp only [dblPre15, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
          BitVec.zero_add, sp14, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp14],
          by simp [RegFile.get_set_of_ne, a0_14],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_14 f2_14
  -- Call 16 (`0xba..0xc2`): T1 = fe_sub(T1, X)
  obtain ⟨c16, sh16, r16, st16, e16, rel16, sp16, a0_16, m16, d16, hi16, f0_16, f2_16, ho16⟩ :=
    xyzz_call_feSub (dst := 40) (s1 := .stack 40 (by omega)) (s2 := .stack 0 (by omega))
      (pcJal := 0xc0) (imm := 1276) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel15
      (by
        simp only [dblPre16, execPureBlock, execPureOp, RegFile.get_set_same,
          RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, sp15, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp15],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_15 f2_15
  -- Call 17 (`0xc2..0xc6`): T1 = fe_mul_ip(T1, T0) (reuses a0)
  obtain ⟨c17, sh17, r17, st17, _, e17, rel17, sp17, _, m17, d17, hi17, f0_17, f2_17, ho17⟩ :=
    xyzz_call_feMulIp (dst := 40) (s2 := .stack 32 (by omega)) (pcJal := 0xc4) (imm := 374)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rel16
      (by
        simp only [dblPre17, execPureBlock, execPureOp, sp16]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp16],
          by simp [RegFile.get_set_of_ne, a0_16],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_16 f2_16
  -- Call 18 (`0xc6..0xce`): Y = fe_sub(T1, Y)
  obtain ⟨c18, sh18, r18, st18, e18, rel18, sp18, _, m18, d18, hi18, f0_18, f2_18, ho18⟩ :=
    xyzz_call_feSub (dst := 8) (s1 := .stack 40 (by omega)) (s2 := .stack 8 (by omega))
      (pcJal := 0xcc) (imm := 1264) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide) rel17
      (by
        simp only [dblPre18, execPureBlock, execPureOp, RegFile.get_set_same,
          RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, sp17, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp17],
          by simp [RegFile.get_set_of_ne],
          by simp [RegFile.get_set_of_ne, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, MemSrc.baseAddr]⟩) f0_17 f2_17
  simp only [MemSrc.eval_stack] at m12 m14 m15 m16 m17 m18
  change slotMod st12 32 _ = montMul (slotMod st11 32 _) (slotMod st11 48 _) at m12
  change slotMod st14 0 _ = fpSub (slotMod st13 0 _) (slotMod st13 40 _) at m14
  change slotMod st15 0 _ = fpSub (slotMod st14 0 _) (slotMod st14 40 _) at m15
  change slotMod st16 40 _ = fpSub (slotMod st15 40 _) (slotMod st15 0 _) at m16
  change slotMod st17 40 _ = montMul (slotMod st16 40 _) (slotMod st16 32 _) at m17
  change slotMod st18 8 _ = fpSub (slotMod st17 40 _) (slotMod st17 8 _) at m18
  have hS13 : slotMod st13 40 (by omega) = slotMod st 40 (by omega) := by
    rw [d13 40 _ (Or.inl (by omega)), d12 40 _ (Or.inl (by omega)),
      d11 40 _ (Or.inr (by omega)), d10 40 _ (Or.inl (by omega))]
  have hM : slotMod st12 32 (by omega) =
      montMul (slotMod st 32 (by omega))
        (fpAdd (slotMod st 48 (by omega))
          (fpAdd (slotMod st 48 (by omega)) (slotMod st 48 (by omega)))) := by
    rw [m12, d11 32 _ (Or.inr (by omega)), d10 32 _ (Or.inl (by omega)), m11,
      d10 48 _ (Or.inl (by omega)), m10]
  have hX15 : slotMod st15 0 (by omega) =
      fpSub (fpSub (montSqr (slotMod st12 32 (by omega))) (slotMod st 40 (by omega)))
        (slotMod st 40 (by omega)) := by
    rw [m15, d14 40 _ (Or.inl (by omega)), hS13, m14, hS13, m13]
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e10 e11) e12) e13) e14) e15) e16) e17) e18
  have hX18 : slotMod st18 0 (by omega) =
      fpSub (fpSub (montSqr (slotMod st12 32 (by omega))) (slotMod st 40 (by omega)))
        (slotMod st 40 (by omega)) := by
    rw [d18 0 _ (Or.inr (by omega)), d17 0 _ (Or.inr (by omega)), d16 0 _ (Or.inr (by omega)),
      hX15]
  have hY18 : slotMod st18 8 (by omega) =
      fpSub (montMul (fpSub (slotMod st 40 (by omega)) (slotMod st18 0 (by omega)))
        (slotMod st12 32 (by omega))) (slotMod st 8 (by omega)) := by
    rw [m18, d17 8 _ (Or.inr (by omega)), d16 8 _ (Or.inr (by omega)),
      d15 8 _ (Or.inl (by omega)), d14 8 _ (Or.inl (by omega)), d13 8 _ (Or.inl (by omega)),
      d12 8 _ (Or.inr (by omega)), d11 8 _ (Or.inr (by omega)), d10 8 _ (Or.inl (by omega)),
      m17, d16 32 _ (Or.inr (by omega)), d15 32 _ (Or.inl (by omega)),
      d14 32 _ (Or.inl (by omega)), d13 32 _ (Or.inl (by omega)), m16,
      d15 40 _ (Or.inl (by omega)), d14 40 _ (Or.inl (by omega)), hS13, hX18, hX15]
  have hZZ18 : slotMod st18 16 (by omega) = slotMod st 16 (by omega) := by
    rw [d18 16 _ (Or.inl (by omega)), d17 16 _ (Or.inr (by omega)), d16 16 _ (Or.inr (by omega)),
      d15 16 _ (Or.inl (by omega)), d14 16 _ (Or.inl (by omega)), d13 16 _ (Or.inl (by omega)),
      d12 16 _ (Or.inr (by omega)), d11 16 _ (Or.inr (by omega)), d10 16 _ (Or.inl (by omega))]
  have hZZZ18 : slotMod st18 24 (by omega) = slotMod st 24 (by omega) := by
    rw [d18 24 _ (Or.inl (by omega)), d17 24 _ (Or.inr (by omega)), d16 24 _ (Or.inr (by omega)),
      d15 24 _ (Or.inl (by omega)), d14 24 _ (Or.inl (by omega)), d13 24 _ (Or.inl (by omega)),
      d12 24 _ (Or.inr (by omega)), d11 24 _ (Or.inr (by omega)), d10 24 _ (Or.inl (by omega))]
  have hPt18 : stackXyzzPt st18 =
      ⟨fpSub (fpSub (montSqr (montMul (slotMod st 32 (by omega))
        (fpAdd (slotMod st 48 (by omega))
          (fpAdd (slotMod st 48 (by omega)) (slotMod st 48 (by omega))))))
        (slotMod st 40 (by omega))) (slotMod st 40 (by omega)),
       fpSub (montMul (fpSub (slotMod st 40 (by omega))
         (fpSub (fpSub (montSqr (montMul (slotMod st 32 (by omega))
           (fpAdd (slotMod st 48 (by omega))
             (fpAdd (slotMod st 48 (by omega)) (slotMod st 48 (by omega))))))
           (slotMod st 40 (by omega))) (slotMod st 40 (by omega))))
         (montMul (slotMod st 32 (by omega))
           (fpAdd (slotMod st 48 (by omega))
             (fpAdd (slotMod st 48 (by omega)) (slotMod st 48 (by omega))))))
         (slotMod st 8 (by omega)),
       slotMod st 16 (by omega), slotMod st 24 (by omega)⟩ := by
    unfold stackXyzzPt
    exact (XyzzPt.mk.injEq ..).mpr
      ⟨by rw [hX18, hM], by rw [hY18, hX18, hM], hZZ18, hZZZ18⟩
  exact ⟨c18, sh18, r18, st18, _,
    fun clks hcl => by simpa only [xyzzDblPart2Pcs, List.append_assoc] using hExAll clks hcl,
    rel18, sp18, hPt18,
    fun i hi => by rw [hi18 i hi, hi17 i hi, hi16 i hi, hi15 i hi, hi14 i hi, hi13 i hi,
      hi12 i hi, hi11 i hi, hi10 i hi],
    f0_18, f2_18, fun fid h0 h2 => by rw [ho18 fid h0 h2, ho17 fid h0 h2, ho16 fid h0 h2,
      ho15 fid h0 h2, ho14 fid h0 h2, ho13 fid h0 h2, ho12 fid h0 h2, ho11 fid h0 h2,
      ho10 fid h0 h2]⟩

/-- Full `XyzzExec` spec for `xyzz_dbl` (`0x54..0xd2`, 7,968 steps, 100% constant-time):
replaces `(X, Y, ZZ, ZZZ)` with `xyzzDblMont (stackXyzzPt st)` mod `p256`, preserving `sp`, `ra`,
`st[56..64]` (`j, B`), and all FIFOs. -/
theorem xyzzDbl_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {raPc : Nat}
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x54)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 7968 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzDblPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ raPc ∧
      stackXyzzPt st₁ = xyzzDblMont (stackXyzzPt st) ∧
      regs₁.get .x2 = 0x0efc#32 ∧ regs₁.get .x1 = BitVec.ofNat 32 raPc ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  have hc1 := dbl_checks_1
  have hc2 := dbl_checks_2
  have hp := dbl_pcs_pure
  obtain ⟨cA, shA, eA, relA, hf1A, hoA⟩ := xyzz_fifoPush_ex (fid := 1) hc1.1 (by decide)
    (by decide) hrel₀ (by simp [hf1, bioFifoDepth])
  obtain ⟨cB, shB, rB, stB, opsB, eB, relB, hBsp, hB8, hB16, hB24, hB32, hB40, hB48,
    hBhi, hf0B, hf2B, hoB⟩ := xyzzDbl_part1 relA hsp (by rw [hoA 0 (by decide), hf0])
      (by rw [hoA 2 (by decide), hf2])
  obtain ⟨cC, shC, rC, stC, opsC, eC, relC, hCsp, hCPt, hChi, hf0C, hf2C, hoC⟩ :=
    xyzzDbl_part2 relB hBsp hf0B hf2B
  have hf1C : (shC.fifos.get 1).entries = [BitVec.ofNat 32 raPc] := by
    rw [hoC 1 (by decide) (by decide), hoB 1 (by decide) (by decide), hf1A, hf1, hra]; rfl
  obtain ⟨cD, shD, eD, relD, hf1D, hoD⟩ := xyzz_fifoPop_ex (fid := 1)
    hc2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) relC hf1C
  obtain ⟨cE, shE, eE, relE, fifE⟩ := xyzz_exec_ret (pc := 0xd0) (by decide) (by decide) hraLt hraEv
    hc2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    relD (by simp [RegFile.get_set_same])
  have hPtEq : stackXyzzPt stC = xyzzDblMont (stackXyzzPt st) := by
    rw [hCPt, hB8, hB16, hB24, hB32, hB40, hB48]
    exact xyzzDbl_seq_eq_xyzzDblMont (slotMod st 0 _) (slotMod st 8 _)
      (slotMod st 16 _) (slotMod st 24 _)
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_one_exec eA) eB) eC) (xyzz_one_exec eD)) eE
  exact ⟨cE, shE, rC.set .x1 (BitVec.ofNat 32 raPc), stC, _,
    fun clks hcl => by
      simpa only [xyzzDblPcs, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
        using hExAll clks hcl,
    relE, hPtEq,
    by simp [RegFile.get_set_of_ne, hCsp], by simp [RegFile.get_set_same],
    fun i hi => by rw [hChi i hi, hBhi i hi],
    by rw [fifE, hoD 0 (by decide), hf0C], by rw [fifE, hf1D],
    by rw [fifE, hoD 2 (by decide), hf2C],
    by rw [fifE, hoD 3 (by decide), hoC 3 (by decide) (by decide),
        hoB 3 (by decide) (by decide), hoA 3 (by decide)]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
