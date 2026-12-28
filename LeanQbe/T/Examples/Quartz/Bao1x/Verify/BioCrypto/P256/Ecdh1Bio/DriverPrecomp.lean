/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverPrecompPart1

/-!
# 1-Core P-256 ECDH: Precomputation Part 2 (`0x00a2..0x010a`) & Full `ecdh_precomp_exec`

Completes `_start` precomputation (`0x0028..0x010a`):
1. 3-step backward Z-recovery (`0x00a2..0x00d8`) normalizing `T[3]=4P`, `T[2]=3P`, `T[1]=2P`
   via `bc_bwd_pt` into full `Tbl4Rep (.pt x y) T'`.
2. Top-window `w = 85` constant-time initialization (`0x00d8..0x010a`): `ct_scan_tbl`, `copy16`,
   `zero8`, `cmov8_r`, and `iter := 84` at `0xc(sp)`.
3. Top-level `ecdh_precomp_exec` (`0x0028..0x010a`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem slots9At_eq (sp0 : BitVec 32) (S : Fin 9 → Fe8) :
    slots9At sp0 S =
      (fe8At (sp0 + 0x20#32) (S 0) ⋆ fe8At (sp0 + 0x40#32) (S 1) ⋆
       fe8At (sp0 + 0x60#32) (S 2) ⋆ fe8At (sp0 + 0x80#32) (S 3) ⋆
       fe8At (sp0 + 0xa0#32) (S 4) ⋆ fe8At (sp0 + 0xc0#32) (S 5) ⋆
       fe8At (sp0 + 0xe0#32) (S 6) ⋆ fe8At (sp0 + 0x100#32) (S 7) ⋆
       fe8At (sp0 + 0x120#32) (S 8)) := rfl

private theorem bcBwdPt_eval01_eq (A B : Fin 9 → Nat)
    (h2 : A 2 = B 2) (h3 : A 3 = B 3) (h7 : A 7 = B 7) :
    evalBc9Fp bcBwdPtProg A 0 = evalBc9Fp bcBwdPtProg B 0 ∧
    evalBc9Fp bcBwdPtProg A 1 = evalBc9Fp bcBwdPtProg B 1 := by
  dsimp only [bcBwdPtProg, evalBc9Fp, evalBc9OpFp]
  simp only [show (0 : Fin 9) ≠ 7 by decide, show (1 : Fin 9) ≠ 7 by decide,
    show (0 : Fin 9) ≠ 1 by decide, show (2 : Fin 9) ≠ 5 by decide,
    show (3 : Fin 9) ≠ 5 by decide, show (5 : Fin 9) ≠ 0 by decide,
    show (3 : Fin 9) ≠ 0 by decide, ↓reduceIte, h2, h3, h7, and_self]

private theorem if_sep_pull (b : Bool) (A B C : Mem 32 → Prop) :
    (if b then A ⋆ (B ⋆ C) else B ⋆ C) = (B ⋆ (if b then A ⋆ C else C)) := by
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ac_rfl

private theorem bwd_transfer {S' E : Fin 9 → Nat} {xi yi Zprev : Nat} {doCopyH : Bool}
    (hE : ∀ i, fromMont (S' i) % p256 = E i % p256)
    (h0 : FpCong (E 0 : Int) xi) (h1 : FpCong (E 1 : Int) (2 * (yi : Int)))
    (h7 : doCopyH = true → FpCong ((Zprev : Int) * (E 7 : Int)) 1) :
    FpCong (fromMont (S' 0) : Int) xi ∧ FpCong (fromMont (S' 1) : Int) (2 * (yi : Int)) ∧
    (doCopyH = true → FpCong ((Zprev : Int) * fromMont (S' 7)) 1) := by
  have hc : ∀ i, FpCong (fromMont (S' i) : Int) (E i : Int) := fun i => by
    unfold FpCong; rw [← Int.natCast_emod, ← Int.natCast_emod, hE i]
  exact ⟨fpCong_trans (hc 0) h0, fpCong_trans (hc 1) h1,
    fun h => fpCong_trans (fpCong_mul (fpCong_refl _) (hc 7)) (h7 h)⟩

private theorem bwd_step_math {S1 S2 : Fin 9 → Fe8} {tx ty hFe : Fe8} {doCopyH : Bool}
    {Z Zprev xi yi : Nat}
    (h2 : S1 2 = tx) (h3 : S1 3 = ty) (h8 : doCopyH = true → S1 8 = hFe)
    (hS2 : ∀ i, (S2 i).val % p256 = evalBc9Mont bcBwdPtProg (fun j => (S1 j).val) i % p256)
    (hrep : Pt2Y.represents ⟨fromMont tx.val, fromMont ty.val, Z⟩ (.pt xi yi))
    (hinv : FpCong ((Z : Int) * fromMont (S1 7).val) 1)
    (hZeq : doCopyH = true → FpCong (Z : Int) ((Zprev : Int) * fromMont hFe.val)) :
    FpCong (fromMont (S2 0).val : Int) xi ∧
    FpCong (fromMont (S2 1).val : Int) (2 * (yi : Int)) ∧
    (doCopyH = true → FpCong ((Zprev : Int) * fromMont (S2 7).val) 1) := by
  have hE := fun i => pt2Y_representsMont_evalBc9 (S := fun j => (S1 j).val)
    (S' := fun j => (S2 j).val) bcBwdPtProg hS2 i
  cases doCopyH
  · let S1' : Fin 9 → Nat := fun j => if j = 8 then 1 else fromMont (S1 j).val
    have hS1'2 : S1' 2 = fromMont (S1 2).val := by
      dsimp only [S1']; rw [ite_eq_right (show (2 : Fin 9) ≠ 8 by decide)]
    have hS1'3 : S1' 3 = fromMont (S1 3).val := by
      dsimp only [S1']; rw [ite_eq_right (show (3 : Fin 9) ≠ 8 by decide)]
    have hS1'7 : S1' 7 = fromMont (S1 7).val := by
      dsimp only [S1']; rw [ite_eq_right (show (7 : Fin 9) ≠ 8 by decide)]
    have hS1'8 : S1' 8 = 1 := by dsimp only [S1']; rw [ite_eq_left rfl]
    have hsp := bcBwdPt_spec (S := S1') (Z := Z) (Zprev := Z) (x := xi) (y := yi)
      (by rw [hS1'2, hS1'3, h2, h3]; exact hrep)
      (by rw [hS1'7]; exact hinv)
      (by rw [hS1'8, Int.natCast_one, Int.mul_one])
    have ⟨h0eq, h1eq⟩ := bcBwdPt_eval01_eq (fun j => fromMont (S1 j).val) S1'
      hS1'2.symm hS1'3.symm hS1'7.symm
    exact bwd_transfer (S' := fun j => (S2 j).val)
      (E := evalBc9Fp bcBwdPtProg (fun j => fromMont (S1 j).val)) hE
      (by rw [h0eq]; exact hsp.1) (by rw [h1eq]; exact hsp.2.1) (fun h => nomatch h)
  · have hsp := bcBwdPt_spec (S := fun j => fromMont (S1 j).val) (Z := Z) (Zprev := Zprev)
      (x := xi) (y := yi) (by rw [h2, h3]; exact hrep) hinv (by rw [h8 rfl]; exact hZeq rfl)
    exact bwd_transfer (S' := fun j => (S2 j).val)
      (E := evalBc9Fp bcBwdPtProg (fun j => fromMont (S1 j).val)) hE
      hsp.1 hsp.2.1 (fun _ => hsp.2.2)

/-! ## 1. Public Trace Builders (`0x00a2..0x010a`) -/

noncomputable def precompBwdPreLeak (tPtr hPtr : BitVec 32) (doCopyH : Bool) : LeakTrace 32 :=
  [.fetch 0xa2#32 2, .load (ecdhSp0 + 12#32) .W32, .fetch 0xa4#32 2, .fetch 0xa6#32 2, .jump] ++
  copy16Leak tPtr (ecdhSp0 + 0x60#32) 0xa8#32 ++
  [.fetch 0xa8#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0xaa#32 2,
   .fetch 0xac#32 4, .branch (!doCopyH)] ++
  if doCopyH then
    [.fetch 0xb0#32 2, .fetch 0xb2#32 2, .jump] ++ copy8Leak hPtr (ecdhSp0 + 0x120#32) 0xb4#32
  else []

noncomputable def precompBwdPostLeak (tPtr : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0xbe#32 2, .fetch 0xc0#32 2, .load (ecdhSp0 + 12#32) .W32, .fetch 0xc2#32 2, .jump] ++
  copy16Leak (ecdhSp0 + 0x20#32) tPtr 0xc4#32 ++
  [.fetch 0xc4#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0xc6#32 2,
   .fetch 0xc8#32 2, .store (ecdhSp0 + 24#32) .W32,
   .fetch 0xca#32 2, .load (ecdhSp0 + 12#32) .W32, .fetch 0xcc#32 4,
   .fetch 0xd0#32 2, .store (ecdhSp0 + 12#32) .W32,
   .fetch 0xd2#32 2, .fetch 0xd4#32 4, .branch taken]

noncomputable def precompBwdIterPcsObs (tPtr hPtr : BitVec 32) (doCopyH taken : Bool) :
    List (BitVec 32) × List BioObsStep :=
  let preL := precompBwdPreLeak tPtr hPtr doCopyH
  let (bp, bo) := runBcPcsObs ecdhSp0 0x0cb4#32 0xbe#32 bcBwdPtProg
  let postL := precompBwdPostLeak tPtr taken
  (fetchPcsOfLeak preL ++ [0xb4#32, 0xb8#32, 0xbc#32] ++ bp ++ fetchPcsOfLeak postL,
   obsTraceOfLeak preL ++ [mkStepObs 0xb4#32, mkStepObs 0xb8#32, mkStepObs 0xbc#32] ++ bo ++
    obsTraceOfLeak postL)

noncomputable def precompTopWinLeak : LeakTrace 32 :=
  [.fetch 0xd8#32 4, .load (ecdhSp0 + 0x2bc#32) .W32,
   .fetch 0xdc#32 2, .fetch 0xde#32 2, .fetch 0xe0#32 2, .fetch 0xe2#32 4,
   .fetch 0xe6#32 2, .store (ecdhSp0 + 24#32) .W32, .fetch 0xe8#32 2, .jump] ++
  ctScanTblLeak ecdhSp0 0xea#32 ++
  [.fetch 0xea#32 2, .fetch 0xec#32 2, .fetch 0xee#32 2, .jump] ++
  copy16Leak (ecdhSp0 + 0x80#32) (ecdhSp0 + 0x20#32) 0xf0#32 ++
  [.fetch 0xf0#32 2, .fetch 0xf2#32 2, .jump] ++
  zero8Leak (ecdhSp0 + 0x60#32) 0xf4#32 ++
  [.fetch 0xf4#32 2, .load (ecdhSp0 + 24#32) .W32,
   .fetch 0xf6#32 4, .fetch 0xfa#32 4, .fetch 0xfe#32 2, .fetch 0x100#32 2, .jump] ++
  cmov8RLeak (ecdhSp0 + 0x60#32) 0x102#32 ++
  [.fetch 0x102#32 4, .fetch 0x106#32 2, .fetch 0x108#32 2, .store (ecdhSp0 + 12#32) .W32]

noncomputable def ecdhPrecompPcsObs : List (BitVec 32) × List BioObsStep :=
  let (p1, o1) := precompPart1PcsObs
  let (b1p, b1o) := precompBwdIterPcsObs (ecdhSp0 + 0x200#32) (ecdhSp0 + 0x260#32) true true
  let (b2p, b2o) := precompBwdIterPcsObs (ecdhSp0 + 0x1c0#32) (ecdhSp0 + 0x240#32) true true
  let (b3p, b3o) := precompBwdIterPcsObs (ecdhSp0 + 0x180#32) (ecdhSp0 + 0x220#32) false false
  (p1 ++ b1p ++ b2p ++ b3p ++ fetchPcsOfLeak precompTopWinLeak,
   o1 ++ b1o ++ b2o ++ b3o ++ obsTraceOfLeak precompTopWinLeak)

/-! ## 2. Pure Backward-Step & Top-Window Specs -/

private theorem precompBwdPre_pure {tPtr hPtr : BitVec 32} {doCopyH : Bool}
    {tx ty s2 s3 s8 hFe : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (htAl : isAligned .W32 tPtr = true) (hhAl : isAligned .W32 hPtr = true)
    (hblt : hPtr.slt (ecdhSp0 + 0x240#32) = !doCopyH)
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆
      (if doCopyH then fe8At hPtr hFe ⋆ R else R)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0xb4 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
          fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
          fe8At (ecdhSp0 + 0x60#32) tx ⋆ fe8At (ecdhSp0 + 0x80#32) ty ⋆
          fe8At (ecdhSp0 + 0x120#32) (if doCopyH then hFe else s8) ⋆
          (if doCopyH then fe8At hPtr hFe ⋆ R else R))) ∧
        st.leak = [] ++ precompBwdPreLeak tPtr hPtr doCopyH) ⟨⟨d, pcAt 0#32 0xa2⟩, []⟩ := by
  let RestH : Mem 32 → Prop := if doCopyH then fe8At hPtr hFe ⋆ R else R
  refine reloc_lw_off (pcOff := 0xa2) (sz := 2) (off := 12) (rd := .a0) (rs1 := .sp) (v := tPtr)
    (R := Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
      fe8At (ecdhSp0 + 0x60#32) s2 ⋆ fe8At (ecdhSp0 + 0x80#32) s3 ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆ RestH)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; dsimp only [RestH]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp]; exact ecdhSp0_off_aligned 12 (by decide)) ?_
  refine ecdh_aluBlock_step (off := 0xa4) (byteLen := 2)
    [(2, .ADDI .a1 .sp (.int64 0x60))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0xa6) (sz := 2) (rd := .ra) (delta := 0x7da)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC16 : pcAt 0#32 (((0xa6 : Nat) : Int) + (0x7da : Int64).toInt).toNat =
      pcAt 0x880#32 0 := by unfold pcAt; decide
  rw [hpcC16]
  have h80eq : ecdhSp0 + 0x60#32 + 32#32 = ecdhSp0 + 0x80#32 := by decide
  refine eventually_trans _ _ _ _
    (ecdh_copy16_spec (srcPtr := tPtr) (dstPtr := ecdhSp0 + 0x60#32)
      (sx := tx) (sy := ty) (dx := s2) (dy := s3)
      (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x120#32) s8 ⋆ RestH)
      htAl (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true])
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp]; rfl)
      (by rw [h80eq]; dsimp only [RestH]; exact sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, _, _, hsp1, _, hdm1, hlk1⟩ => ?_
  have hpcA8 : st1.ms.pc = pcAt 0#32 0xa8 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpcA8 hsp1' hdm1 hlk1
  subst hpcA8
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  rw [h80eq] at hdm1
  refine reloc_lw_off (pcOff := 0xa8) (sz := 2) (off := 24) (rd := .a0) (rs1 := .sp) (v := hPtr)
    (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
      fe8At (ecdhSp0 + 0x60#32) tx ⋆ fe8At (ecdhSp0 + 0x80#32) ty ⋆
      fe8At (ecdhSp0 + 0x120#32) s8 ⋆ RestH)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1']; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hsp1']; exact ecdhSp0_off_aligned 24 (by decide)) ?_
  refine ecdh_aluBlock_step (off := 0xaa) (byteLen := 2)
    [(2, .ADDI .a4 .sp (.int64 0x240))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp2 : (evalAluOps (rf1.set .a0 hPtr) [(2, .ADDI .a4 .sp (.int64 0x240))]).get .sp =
    ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1']
  have ha0_2 : (evalAluOps (rf1.set .a0 hPtr) [(2, .ADDI .a4 .sp (.int64 0x240))]).get .a0 = hPtr :=
    by
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have ha4_2 : (evalAluOps (rf1.set .a0 hPtr) [(2, .ADDI .a4 .sp (.int64 0x240))]).get .a4 =
      ecdhSp0 + 0x240#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hsp1']; rfl
  refine reloc_blt_step (off := 0xac) (sz := 4) (rs1 := .a0) (rs2 := .a4) (delta := 8)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [ha0_2, ha4_2, hblt]
  cases doCopyH
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    refine .done _ ⟨⟨by dsimp only [pcAt]; decide, hsp2, sep_of_ac (by ac_rfl) hdm1⟩, ?_⟩
    rw [hlk1, hsp, hsp1']
    dsimp only [precompBwdPreLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [RestH] at hdm1
    simp only [↓reduceIte] at hdm1
    refine ecdh_aluBlock_step (off := 0xb0) (byteLen := 2)
      [(2, .ADDI .a1 .sp (.int64 0x120))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine reloc_jal_step (off := 0xb2) (sz := 2) (rd := .ra) (delta := 0x7d2)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    have hpcC8 : pcAt 0#32 (((0xb2 : Nat) : Int) + (0x7d2 : Int64).toInt).toNat =
        pcAt 0x884#32 0 := by unfold pcAt; decide
    rw [hpcC8]
    refine eventually_trans _ _ _ _
      (ecdh_copy8_spec (srcPtr := hPtr) (dstPtr := ecdhSp0 + 0x120#32) (src := hFe) (old := s8)
        (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
          fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
          fe8At (ecdhSp0 + 0x60#32) tx ⋆ fe8At (ecdhSp0 + 0x80#32) ty ⋆ R)
        hhAl (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide)]
            dsimp only [evalAluOps, evalAluOp32]
            simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true])
        (by rw [RegFile.get_set_of_ne _ (by decide)]
            dsimp only [evalAluOps, evalAluOp32]
            simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true, hsp1']; rfl)
        (sep_of_ac (by ac_rfl) hdm1))
      fun st2 ⟨hpc2, _, _, hsp3, _, hdm2, hlk2⟩ => ?_
    refine .done _ ⟨⟨by rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide,
      by rw [hsp3, RegFile.get_set_of_ne _ (by decide)]
         dsimp only [evalAluOps, evalAluOp32]
         simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1'],
      sep_of_ac (by ac_rfl) hdm2⟩, ?_⟩
    rw [hlk2, hlk1, hsp, hsp1', RegFile.get_set_same _ (by decide)]
    dsimp only [precompBwdPreLeak, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
      Bool.not_true, ↓reduceIte]

private theorem precompBwdPost_pure {tPtr hPtr : BitVec 32} {taken : Bool}
    {s0 s1 tx ty : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (htAl : isAligned .W32 tPtr = true)
    (htaken : (tPtr - 0x40#32 != ecdhSp0 + 0x140#32) = taken)
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = (if taken then pcAt 0#32 0xa2 else pcAt 0#32 0xd8) ∧
        st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (tPtr - 0x40#32)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (hPtr - 0x20#32)).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
          fe8At tPtr s0 ⋆ fe8At (tPtr + 32#32) s1 ⋆ R)) ∧
        st.leak = [] ++ precompBwdPostLeak tPtr taken) ⟨⟨d, pcAt 0#32 0xbe⟩, []⟩ := by
  refine ecdh_aluBlock_step (off := 0xbe) (byteLen := 2)
    [(2, .ADDI .a0 .sp (.int64 0x20))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp1 : (evalAluOps d.regs [(2, .ADDI .a0 .sp (.int64 0x20))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp]
  have ha0_1 : (evalAluOps d.regs [(2, .ADDI .a0 .sp (.int64 0x20))]).get .a0 =
      ecdhSp0 + 0x20#32 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp]; rfl
  refine reloc_lw_off (pcOff := 0xc0) (sz := 2) (off := 12) (rd := .a1) (rs1 := .sp) (v := tPtr)
    (R := Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp1]; exact ecdhSp0_off_aligned 12 (by decide)) ?_
  refine reloc_jal_step (off := 0xc2) (sz := 2) (rd := .ra) (delta := 0x7be)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC16 : pcAt 0#32 (((0xc2 : Nat) : Int) + (0x7be : Int64).toInt).toNat =
      pcAt 0x880#32 0 := by unfold pcAt; decide
  rw [hpcC16]
  have h40eq : ecdhSp0 + 0x20#32 + 32#32 = ecdhSp0 + 0x40#32 := by decide
  refine eventually_trans _ _ _ _
    (ecdh_copy16_spec (srcPtr := ecdhSp0 + 0x20#32) (dstPtr := tPtr)
      (sx := s0) (sy := s1) (dx := tx) (dy := ty)
      (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆ R)
      (by decide) htAl
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0_1])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by rw [h40eq]; exact sep_of_ac (by ac_rfl) hmem))
    fun st1 ⟨hpc1, _, _, hsp1', _, hdm1, hlk1⟩ => ?_
  have hpcC4 : st1.ms.pc = pcAt 0#32 0xc4 := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2 : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1', RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpcC4 hsp2 hdm1 hlk1
  subst hpcC4
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  rw [h40eq] at hdm1
  refine reloc_lw_off (pcOff := 0xc4) (sz := 2) (off := 24) (rd := .a3) (rs1 := .sp) (v := hPtr)
    (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
      fe8At tPtr s0 ⋆ fe8At (tPtr + 32#32) s1 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hsp2]; exact ecdhSp0_off_aligned 24 (by decide)) ?_
  refine ecdh_aluBlock_step (off := 0xc6) (byteLen := 2)
    [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp3 : (evalAluOps (rf1.set .a3 hPtr) [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]).get .sp =
      ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2]
  have ha3_3 : (evalAluOps (rf1.set .a3 hPtr) [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]).get .a3 =
      hPtr - 0x20#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
    have : (-0x20 : Int64).toBitVec.setWidth 32 = -0x20#32 := by decide
    rw [this]; exact (BitVec.sub_eq_add_neg hPtr 0x20#32).symm
  refine reloc_sw_off (pcOff := 0xc8) (sz := 2) (off := 24) (rs2 := .a3) (rs1 := .sp) (old := hPtr)
    (R := Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
      fe8At tPtr s0 ⋆ fe8At (tPtr + 32#32) s1 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3]; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hsp3]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm2 hdm2 => ?_
  rw [hsp3, ha3_3] at hdm2
  refine reloc_lw_off (pcOff := 0xca) (sz := 2) (off := 12) (rd := .a3) (rs1 := .sp) (v := tPtr)
    (R := Eq ((UInt32.ofBitVec (hPtr - 0x20#32)).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
      fe8At tPtr s0 ⋆ fe8At (tPtr + 32#32) s1 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3]; exact sep_of_ac (by ac_rfl) hdm2)
    (by rw [hsp3]; exact ecdhSp0_off_aligned 12 (by decide)) ?_
  refine ecdh_aluBlock_step (off := 0xcc) (byteLen := 4)
    [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp4 : (evalAluOps ((evalAluOps (rf1.set .a3 hPtr)
      [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]).set .a3 tPtr)
      [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2]
  have ha3_4 : (evalAluOps ((evalAluOps (rf1.set .a3 hPtr)
      [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]).set .a3 tPtr)
      [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).get .a3 = tPtr - 0x40#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
    have : (-0x40 : Int64).toBitVec.setWidth 32 = -0x40#32 := by decide
    rw [this]; exact (BitVec.sub_eq_add_neg tPtr 0x40#32).symm
  refine reloc_sw_off (pcOff := 0xd0) (sz := 2) (off := 12) (rs2 := .a3) (rs1 := .sp) (old := tPtr)
    (R := Eq ((UInt32.ofBitVec (hPtr - 0x20#32)).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0 ⋆ fe8At (ecdhSp0 + 0x40#32) s1 ⋆
      fe8At tPtr s0 ⋆ fe8At (tPtr + 32#32) s1 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4]; exact sep_of_ac (by ac_rfl) hdm2)
    (by rw [hsp4]; exact ecdhSp0_off_aligned 12 (by decide)) fun dm3 hdm3 => ?_
  rw [hsp4, ha3_4] at hdm3
  refine ecdh_aluBlock_step (off := 0xd2) (byteLen := 2)
    [(2, .ADDI .a4 .sp (.int64 0x140))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hbne : ((evalAluOps (evalAluOps ((evalAluOps (rf1.set .a3 hPtr)
      [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]).set .a3 tPtr)
      [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]) [(2, .ADDI .a4 .sp (.int64 0x140))]).get .a3 !=
      (evalAluOps (evalAluOps ((evalAluOps (rf1.set .a3 hPtr)
      [(2, .ADDI .a3 .a3 (.int64 (-0x20)))]).set .a3 tPtr)
      [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]) [(2, .ADDI .a4 .sp (.int64 0x140))]).get .a4) =
        taken := by
    change (((evalAluOps _ [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).set .a4
        ((evalAluOps _ [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).get .sp +
          (0x140 : Int64).toBitVec.setWidth 32)).get .a3 !=
      ((evalAluOps _ [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).set .a4
        ((evalAluOps _ [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).get .sp +
          (0x140 : Int64).toBitVec.setWidth 32)).get .a4) = taken
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha3_4, hsp4]
    exact htaken
  refine reloc_bne_step (off := 0xd4) (sz := 4) (rs1 := .a3) (rs2 := .a4) (delta := -50)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbne]
  refine .done _ ⟨⟨by cases taken <;> (dsimp only [pcAt]; decide),
    by change ((evalAluOps _ [(4, .ADDI .a3 .a3 (.int64 (-0x40)))]).set .a4 _).get .sp = ecdhSp0
       rw [RegFile.get_set_of_ne _ (by decide), hsp4],
    sep_of_ac (by ac_rfl) hdm3⟩, ?_⟩
  rw [hlk1, hsp1, hsp2, hsp3, hsp4]
  dsimp only [precompBwdPostLeak, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

private theorem precompTopWin_pure {old4 oldC old18 : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {kFe : Fe8} {d : MachineData 32}
    {R : Mem 32 → Prop} (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ R) :
    let m := booth3Acc kFe.val 85
    let res : Fe8 × Fe8 :=
      if h : 1 ≤ m ∧ m ≤ 4 then T ⟨m - 1, by omega⟩ else (fe8Zero, fe8Zero)
    let s2' : Fe8 := if m = 0 then fe8Zero else constRModPFe8
    let S' : Fin 9 → Fe8 := fun i =>
      match i.val with
      | 0 => res.1 | 1 => res.2 | 2 => s2' | 3 => res.1 | 4 => res.2 | _ => S i
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x10a ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 84#32).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 m)).At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
          fe8At 0x0bf0#32 constRModPFe8 ⋆ R)) ∧
        st.leak = [] ++ precompTopWinLeak) ⟨⟨d, pcAt 0#32 0xd8⟩, []⟩ := by
  dsimp only
  have ⟨hmEq, hmLe2⟩ := topWin_eq_booth3Acc85 kFe
  have hmBv : (((kFe.l7.ushiftRight 16).ushiftRight 14) + 1#32).ushiftRight 1 =
      BitVec.ofNat 32 (booth3Acc kFe.val 85) := by
    apply BitVec.eq_of_toNat_eq; rw [hmEq, BitVec.toNat_ofNat]; omega
  -- Extract kFe.l7 at sp + 0x2bc = (sp + 0x2a0) + 28
  have hkSplit : fe8At (ecdhSp0 + 0x2a0#32) kFe =
      (Eq ((UInt32.ofBitVec kFe.l0).At (ecdhSp0 + 0x2a0#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l1).At (ecdhSp0 + 0x2a4#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l2).At (ecdhSp0 + 0x2a8#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l3).At (ecdhSp0 + 0x2ac#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l4).At (ecdhSp0 + 0x2b0#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l5).At (ecdhSp0 + 0x2b4#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l6).At (ecdhSp0 + 0x2b8#32)) ⋆
       Eq ((UInt32.ofBitVec kFe.l7).At (ecdhSp0 + 0x2bc#32))) := by
    rcases kFe with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
    unfold fe8At
    simp only [BitVec.add_assoc,
      show (0x2a0#32 + 4#32 : BitVec 32) = 0x2a4#32 by decide,
      show (0x2a0#32 + 8#32 : BitVec 32) = 0x2a8#32 by decide,
      show (0x2a0#32 + 12#32 : BitVec 32) = 0x2ac#32 by decide,
      show (0x2a0#32 + 16#32 : BitVec 32) = 0x2b0#32 by decide,
      show (0x2a0#32 + 20#32 : BitVec 32) = 0x2b4#32 by decide,
      show (0x2a0#32 + 24#32 : BitVec 32) = 0x2b8#32 by decide,
      show (0x2a0#32 + 28#32 : BitVec 32) = 0x2bc#32 by decide,
      Std.ExtHashMap.sep_assoc]
  let kLo : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec kFe.l0).At (ecdhSp0 + 0x2a0#32)) ⋆
    Eq ((UInt32.ofBitVec kFe.l1).At (ecdhSp0 + 0x2a4#32)) ⋆
    Eq ((UInt32.ofBitVec kFe.l2).At (ecdhSp0 + 0x2a8#32)) ⋆
    Eq ((UInt32.ofBitVec kFe.l3).At (ecdhSp0 + 0x2ac#32)) ⋆
    Eq ((UInt32.ofBitVec kFe.l4).At (ecdhSp0 + 0x2b0#32)) ⋆
    Eq ((UInt32.ofBitVec kFe.l5).At (ecdhSp0 + 0x2b4#32)) ⋆
    Eq ((UInt32.ofBitVec kFe.l6).At (ecdhSp0 + 0x2b8#32))
  refine reloc_lw_off (pcOff := 0xd8) (sz := 4) (off := 0x2bc) (rd := .a3) (rs1 := .sp) (v :=
    kFe.l7)
    (R := Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆ kLo ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; rw [hkSplit] at hmem; dsimp only [kLo]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp]; exact ecdhSp0_off_aligned 0x2bc (by decide)) ?_
  let twOps : List (Nat × Operation) :=
    [(2, .SRLI .a3 .a3 16), (2, .SRLI .a3 .a3 14),
     (2, .ADDI .a3 .a3 (.int64 1)), (4, .SRLI .a0 .a3 1)]
  refine ecdh_aluBlock_step (off := 0xdc) (byteLen := 10) twOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp1 : (evalAluOps (d.regs.set .a3 kFe.l7) twOps).get .sp = ecdhSp0 := by
    dsimp only [twOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  have ha0_1 : (evalAluOps (d.regs.set .a3 kFe.l7) twOps).get .a0 =
      BitVec.ofNat 32 (booth3Acc kFe.val 85) := by
    dsimp only [twOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
    exact hmBv
  refine reloc_sw_off (pcOff := 0xe6) (sz := 2) (off := 24) (rs2 := .a0) (rs1 := .sp) (old := old18)
    (R := Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp1]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm1 hdm1 => ?_
  rw [hsp1, ha0_1] at hdm1
  refine reloc_jal_step (off := 0xe8) (sz := 2) (rd := .ra) (delta := 0x180)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCt : pcAt 0#32 (((0xe8 : Nat) : Int) + (0x180 : Int64).toInt).toNat =
      pcAt 0x268#32 0 := by unfold pcAt; decide
  rw [hpcCt]
  refine eventually_trans _ _ _ _
    (ecdh_ctScanTbl_spec (sp0 := ecdhSp0) (oldRa := old4) (mag := booth3Acc kFe.val 85)
      (s3old := S 3) (s4old := S 4) (tbl := T)
      (R := Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Acc kFe.val 85))).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
        fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by omega) ecdhSp0_aligned
      (by rw [RegFile.get_set_of_ne _ (by decide), hsp1])
      (by rw [RegFile.get_set_of_ne _ (by decide), ha0_1])
      (by rw [slots9At_eq] at hdm1; unfold tbl4At at hdm1; exact sep_of_ac (by ac_rfl) hdm1))
    fun st1 ⟨hpc1, hsp2, _, hdm2, hlk1⟩ => ?_
  have hpcEa : st1.ms.pc = pcAt 0#32 0xea := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st1 with ⟨⟨⟨rf1, dm2, cs1⟩, pc1⟩, _⟩; dsimp only at hpcEa hsp2 hdm2 hlk1
  subst hpcEa
  rw [RegFile.get_set_same _ (by decide)] at hdm2 hlk1
  have heaEq : (0#32 + BitVec.ofNat 32 (0xe8 + 2) : BitVec 32) = 0xea#32 := by decide
  rw [heaEq] at hdm2 hlk1
  let res : Fe8 × Fe8 :=
    if h : 1 ≤ booth3Acc kFe.val 85 ∧ booth3Acc kFe.val 85 ≤ 4 then
      T ⟨booth3Acc kFe.val 85 - 1, by omega⟩
    else (fe8Zero, fe8Zero)
  refine ecdh_aluBlock_step (off := 0xea) (byteLen := 4)
    [(2, .ADDI .a0 .sp (.int64 0x80)), (2, .ADDI .a1 .sp (.int64 0x20))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0xee) (sz := 2) (rd := .ra) (delta := 0x792)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcC16 : pcAt 0#32 (((0xee : Nat) : Int) + (0x792 : Int64).toInt).toNat =
      pcAt 0x880#32 0 := by unfold pcAt; decide
  rw [hpcC16]
  have ha0eq : ecdhSp0 + 0x80#32 + 32#32 = ecdhSp0 + 0xa0#32 := by decide
  have h40eq : ecdhSp0 + 0x20#32 + 32#32 = ecdhSp0 + 0x40#32 := by decide
  refine eventually_trans _ _ _ _
    (ecdh_copy16_spec (srcPtr := ecdhSp0 + 0x80#32) (dstPtr := ecdhSp0 + 0x20#32)
      (sx := res.1) (sy := res.2) (dx := S 0) (dy := S 1)
      (R := Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Acc kFe.val 85))).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
        fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by decide) (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2]; rfl)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2]; rfl)
      (by rw [ha0eq, h40eq]; dsimp only [res]; unfold tbl4At; exact sep_of_ac (by ac_rfl) hdm2))
    fun st2 ⟨hpc2, _, _, hsp3, _, hdm3, hlk2⟩ => ?_
  have hpcF0 : st2.ms.pc = pcAt 0#32 0xf0 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp3' : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp3]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2]
  rcases st2 with ⟨⟨⟨rf2, dm3, cs2⟩, pc2⟩, _⟩; dsimp only at hpcF0 hsp3' hdm3 hlk2
  subst hpcF0
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  rw [ha0eq, h40eq] at hdm3
  refine ecdh_aluBlock_step (off := 0xf0) (byteLen := 2)
    [(2, .ADDI .a0 .sp (.int64 0x60))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0xf2) (sz := 2) (rd := .ra) (delta := 0x772)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcZ8 : pcAt 0#32 (((0xf2 : Nat) : Int) + (0x772 : Int64).toInt).toNat =
      pcAt 0x864#32 0 := by unfold pcAt; decide
  rw [hpcZ8]
  refine eventually_trans _ _ _ _
    (ecdh_zero8_spec (dstPtr := ecdhSp0 + 0x60#32) (old := S 2)
      (R := Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Acc kFe.val 85))).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) res.1 ⋆ fe8At (ecdhSp0 + 0x40#32) res.2 ⋆
        fe8At (ecdhSp0 + 0x80#32) res.1 ⋆ fe8At (ecdhSp0 + 0xa0#32) res.2 ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by decide)
      (by dsimp only [evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp3']; rfl)
      (sep_of_ac (by ac_rfl) hdm3))
    fun st3 ⟨hpc3, hsp4, _, hdm4, hlk3⟩ => ?_
  have hpcF4 : st3.ms.pc = pcAt 0#32 0xf4 := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp4' : st3.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp4]; dsimp only [evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp3']
  rcases st3 with ⟨⟨⟨rf3, dm4, cs3⟩, pc3⟩, _⟩; dsimp only at hpcF4 hsp4' hdm4 hlk3
  subst hpcF4
  rw [RegFile.get_set_same _ (by decide)] at hlk3
  refine reloc_lw_off (pcOff := 0xf4) (sz := 2) (off := 24) (rd := .a3) (rs1 := .sp)
    (v := BitVec.ofNat 32 (booth3Acc kFe.val 85))
    (R := Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) res.1 ⋆ fe8At (ecdhSp0 + 0x40#32) res.2 ⋆
      fe8At (ecdhSp0 + 0x60#32) fe8Zero ⋆
      fe8At (ecdhSp0 + 0x80#32) res.1 ⋆ fe8At (ecdhSp0 + 0xa0#32) res.2 ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
      fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4']; exact sep_of_ac (by ac_rfl) hdm4)
    (by rw [hsp4']; exact ecdhSp0_off_aligned 24 (by decide)) ?_
  let maskOps : List (Nat × Operation) :=
    [(4, .SLTU .t0 .x0 .a3), (4, .SUB .t0 .x0 .t0), (2, .ADDI .a0 .sp (.int64 0x60))]
  refine ecdh_aluBlock_step (off := 0xf6) (byteLen := 10) maskOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let mask : BitVec 32 := if booth3Acc kFe.val 85 = 0 then 0#32 else 0xffffffff#32
  have ht0M : (evalAluOps (rf3.set .a3 (BitVec.ofNat 32 (booth3Acc kFe.val 85))) maskOps).get .t0 =
      mask := by
    dsimp only [maskOps, mask, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
      ne_eq, reduceCtorEq, not_false_eq_true]
    rcases (by
      omega : booth3Acc kFe.val 85 = 0 ∨ booth3Acc kFe.val 85 = 1 ∨
        booth3Acc kFe.val 85 = 2) with h | h | h <;> (rw [h]; decide)
  refine reloc_jal_step (off := 0x100) (sz := 2) (rd := .ra) (delta := 0x774)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCm : pcAt 0#32 (((0x100 : Nat) : Int) + (0x774 : Int64).toInt).toNat =
      pcAt 0x874#32 0 := by unfold pcAt; decide
  rw [hpcCm]
  refine eventually_trans _ _ _ _
    (ecdh_cmov8R_spec (dstPtr := ecdhSp0 + 0x60#32) (mask := mask) (dst := fe8Zero)
      (R := Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec oldC).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Acc kFe.val 85))).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) res.1 ⋆ fe8At (ecdhSp0 + 0x40#32) res.2 ⋆
        fe8At (ecdhSp0 + 0x80#32) res.1 ⋆ fe8At (ecdhSp0 + 0xa0#32) res.2 ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
      (by dsimp only [mask]; split <;> simp) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [maskOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp4']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide), ht0M])
      (sep_of_ac (by ac_rfl) hdm4))
    fun st4 ⟨hpc4, hsp5, _, _, hdm5, hlk4⟩ => ?_
  have hpc102 : st4.ms.pc = pcAt 0#32 0x102 := by
    rw [hpc4, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp5' : st4.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp5, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [maskOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp4']
  rcases st4 with ⟨⟨⟨rf4, dm5, cs4⟩, pc4⟩, _⟩; dsimp only at hpc102 hsp5' hdm5 hlk4
  subst hpc102
  rw [RegFile.get_set_same _ (by decide)] at hlk4
  let iterOps : List (Nat × Operation) :=
    [(4, .ADDI .a3 .x0 (.int64 0x55)), (2, .ADDI .a3 .a3 (.int64 (-1)))]
  refine ecdh_aluBlock_step (off := 0x102) (byteLen := 6) iterOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp6 : (evalAluOps rf4 iterOps).get .sp = ecdhSp0 := by
    dsimp only [iterOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp5']
  have ha3_6 : (evalAluOps rf4 iterOps).get .a3 = 84#32 := by
    dsimp only [iterOps, evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide), RegFile.get_x0]
    decide
  have hselEq : (if mask == 0#32 then fe8Zero else constRModPFe8) =
      (if booth3Acc kFe.val 85 = 0 then fe8Zero else constRModPFe8) := by
    dsimp only [mask]; by_cases h0 : booth3Acc kFe.val 85 = 0 <;> simp [h0]
  rw [hselEq] at hdm5
  refine reloc_sw_off (pcOff := 0x108) (sz := 2) (off := 12) (rs2 := .a3) (rs1 := .sp) (old := oldC)
    (R := Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Acc kFe.val 85))).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) res.1 ⋆ fe8At (ecdhSp0 + 0x40#32) res.2 ⋆
      fe8At (ecdhSp0 + 0x60#32) (if booth3Acc kFe.val 85 = 0 then fe8Zero else constRModPFe8) ⋆
      fe8At (ecdhSp0 + 0x80#32) res.1 ⋆ fe8At (ecdhSp0 + 0xa0#32) res.2 ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
      fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp6]; exact sep_of_ac (by ac_rfl) hdm5)
    (by rw [hsp6]; exact ecdhSp0_off_aligned 12 (by decide)) fun dm6 hdm6 => ?_
  rw [hsp6, ha3_6] at hdm6
  refine .done _ ⟨⟨rfl, hsp6, by
    have hS' : slots9At ecdhSp0 (fun i : Fin 9 =>
        match i.val with
        | 0 => res.1 | 1 => res.2
        | 2 => if booth3Acc kFe.val 85 = 0 then fe8Zero else constRModPFe8
        | 3 => res.1 | 4 => res.2 | _ => S i) =
        (fe8At (ecdhSp0 + 0x20#32) res.1 ⋆ fe8At (ecdhSp0 + 0x40#32) res.2 ⋆
         fe8At (ecdhSp0 + 0x60#32) (if booth3Acc kFe.val 85 = 0 then fe8Zero else constRModPFe8) ⋆
         fe8At (ecdhSp0 + 0x80#32) res.1 ⋆ fe8At (ecdhSp0 + 0xa0#32) res.2 ⋆
         fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
         fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8)) := rfl
    dsimp only [res] at hS' hdm6 ⊢; rw [hS']; exact sep_of_ac (by ac_rfl) hdm6⟩, ?_⟩
  rw [hlk4, hlk3, hlk2, hlk1, hsp, hsp1, hsp4', hsp6]
  dsimp only [precompTopWinLeak, twOps, maskOps, iterOps, aluBlockLeak, blockByteSize]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-! ## 3. Leak Certs & Reusable Backward Iteration + Full `ecdh_precomp_exec` -/

private theorem ecdhPureLeakOk_precompBwdPre {tPtr hPtr : BitVec 32} {doCopyH : Bool} :
    EcdhPureLeakOk (precompBwdPreLeak tPtr hPtr doCopyH) := by
  unfold precompBwdPreLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h))
    (ecdhPureLeakOk_copy16 (by decide)))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h))) ?_
  cases doCopyH
  · simp [EcdhPureLeakOk]
  · refine EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copy8 (by decide))

private theorem ecdhPureLeakOk_precompBwdPost {tPtr : BitVec 32} {taken : Bool}
    (htRng : 0x0d30 ≤ tPtr.toNat ∧ tPtr.toNat + 64 ≤ 0x1000) :
    EcdhPureLeakOk (precompBwdPostLeak tPtr taken) := by
  unfold precompBwdPostLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h))
    (ecdhPureLeakOk_copy16 htRng))
    (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun a _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide))

private theorem ecdhPureLeakOk_precompTopWin : EcdhPureLeakOk precompTopWinLeak := by
  unfold precompTopWinLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; decide))
      (ecdhPureLeakOk_ctScanTbl (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_copy16 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_zero8 (by decide)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_cmov8R (by decide)))
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; decide))

private theorem precompBwdIter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {tPtr hPtr r0 r1 r2 w0 w4 savedT6 w10 w14 w1C : BitVec 32}
    {doCopyH taken : Bool} {S : Fin 9 → Fe8} {tx ty hFe : Fe8} {R : Mem 32 → Prop}
    {Z Zprev xi yi : Nat}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0xa2) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (htAl : isAligned .W32 tPtr = true) (hhAl : isAligned .W32 hPtr = true)
    (htRng : 0x0d30 ≤ tPtr.toNat ∧ tPtr.toNat + 64 ≤ 0x1000)
    (hblt : hPtr.slt (ecdhSp0 + 0x240#32) = !doCopyH)
    (htaken : (tPtr - 0x40#32 != ecdhSp0 + 0x140#32) = taken)
    (hrep : Pt2Y.represents ⟨fromMont tx.val, fromMont ty.val, Z⟩ (.pt xi yi))
    (hinv : FpCong ((Z : Int) * fromMont (S 7).val) 1)
    (hZeq : doCopyH = true → FpCong (Z : Int) ((Zprev : Int) * fromMont hFe.val))
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 tPtr w10 w14 hPtr w1C ⋆ slots9At ecdhSp0 S ⋆
      fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
      (if doCopyH then fe8At hPtr hFe ⋆ ecdhRodataAt ⋆ R else ecdhRodataAt ⋆ R))
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := precompBwdIterPcsObs tPtr hPtr doCopyH taken
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = (if taken then pcAt 0#32 0xa2 else pcAt 0#32 0xd8) ∧
      ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' : BitVec 32) (S' : Fin 9 → Fe8) (nx ny : Fe8),
        FpCong (fromMont nx.val : Int) xi ∧ FpCong (fromMont ny.val : Int) (2 * (yi : Int)) ∧
        (doCopyH = true → FpCong ((Zprev : Int) * fromMont (S' 7).val) 1) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt w0' 0xbe#32 savedT6 (tPtr - 0x40#32) w10 w14 (hPtr - 0x20#32) w1C ⋆
          slots9At ecdhSp0 S' ⋆ fe8At tPtr nx ⋆ fe8At (tPtr + 32#32) ny ⋆
          (if doCopyH then fe8At hPtr hFe ⋆ ecdhRodataAt ⋆ R else ecdhRodataAt ⋆ R)) := by
  dsimp only [precompBwdIterPcsObs]
  generalize hbc : runBcPcsObs ecdhSp0 0x0cb4#32 0xbe#32 bcBwdPtProg = bcPO
  simp only [List.append_assoc]
  rw [show (if doCopyH then fe8At hPtr hFe ⋆ ecdhRodataAt ⋆ R else ecdhRodataAt ⋆ R) =
      (ecdhRodataAt ⋆ (if doCopyH then fe8At hPtr hFe ⋆ R else R)) by
        cases doCopyH <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ac_rfl] at hmem
  let Rh : Mem 32 → Prop := if doCopyH then fe8At hPtr hFe ⋆ R else R
  let Rbase : Mem 32 → Prop :=
    feMulFrameAt ecdhSp0 r0 r1 r2 ⋆ Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
    Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
    fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
    fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ ecdhRodataAt ⋆ R
  have hPre := EcdhRun.of_pure (L := precompBwdPreLeak tPtr hPtr doCopyH)
    (P := fun ms => ms.pc = pcAt 0#32 0xb4 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
        fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆
        fe8At (ecdhSp0 + 0x60#32) tx ⋆ fe8At (ecdhSp0 + 0x80#32) ty ⋆
        fe8At (ecdhSp0 + 0x120#32) (if doCopyH then hFe else S 8) ⋆
        (if doCopyH then fe8At hPtr hFe ⋆ Rbase else Rbase)))
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0xa2#32) hrel₀ hpc]; decide))
    (by rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp hmem; subst hpc
        exact precompBwdPre_pure (s2 := S 2) (s3 := S 3) (s8 := S 8) (R := Rbase)
          htAl hhAl hblt hsp (by
            unfold ecdhHdrAt at hmem; rw [slots9At_eq] at hmem
            dsimp only [Rbase]
            rw [if_sep_pull doCopyH (fe8At hPtr hFe)
              (feMulFrameAt ecdhSp0 r0 r1 r2 ⋆ Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
               Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
               Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
               Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
               Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
               Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
               fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
               fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
               fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ ecdhRodataAt) R]
            exact sep_of_ac (by ac_rfl) hmem))
    ecdhPureLeakOk_precompBwdPre (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hPre.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hsp1, hdm1⟩, hff1⟩ => ?_
  have hAu := ecdhRun_auipc_addi_at (off := 0xb4) (rd := .a0) (hi := 1) (lo := -1024)
    (addr := 0x0cb4#32) hrel1 hdom1 him1 hpc1 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hpc2, hdm2, hrf2, hff2⟩ => ?_
  have hJal := ecdhRun_jal_at (off := 0xbc) (sz := 2) (target := 0x2d8) (delta := 0x21c)
    hrel2 hdom2 him2 hpc2 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨hpc3, hdm3, hrf3, hff3⟩ => ?_
  let S1 : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => S 0 | 1 => S 1 | 2 => tx | 3 => ty | 4 => S 4
    | 5 => S 5 | 6 => S 6 | 7 => S 7 | _ => if doCopyH then hFe else S 8
  have hra3 : ks3.data.regs.get .ra = 0xbe#32 := by
    rw [hrf3, RegFile.get_set_same _ (by decide)]
  let Rro : Mem 32 → Prop :=
    fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
    fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
    hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
    hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16]
  let Rbc : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec tPtr).At (ecdhSp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec hPtr).At (ecdhSp0 + 24#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    fe8At tPtr tx ⋆ fe8At (tPtr + 32#32) ty ⋆ Rro ⋆ Rh
  have hBc := ecdh_runBc_exec (sp0 := ecdhSp0) (progPtr := 0x0cb4#32)
    (oldRa := r0) (oldOut := r1) (oldA := r2) (oldSlot0 := w0) (oldSlot4 := w4)
    (ops := bcBwdPtProg) (S := S1) (R := Rbc)
    hrel3 hdom3 him3 hpc3 ecdhSp0_aligned (by decide) ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra3]; decide))
    (by rw [hrf3, RegFile.get_set_of_ne _ (by decide), hrf2,
          RegFile.get_set_of_ne _ (by decide), hsp1])
    (by rw [hrf3, RegFile.get_set_of_ne _ (by decide), hrf2, RegFile.get_set_same _ (by decide)])
    (by rw [hdm3, hdm2]
        have hS1 : slots9At ecdhSp0 S1 =
            (fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
             fe8At (ecdhSp0 + 0x60#32) tx ⋆ fe8At (ecdhSp0 + 0x80#32) ty ⋆
             fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
             fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
             fe8At (ecdhSp0 + 0x120#32) (if doCopyH then hFe else S 8)) := rfl
        dsimp only [Rbase] at hdm1
        rw [if_sep_pull doCopyH (fe8At hPtr hFe)
          (feMulFrameAt ecdhSp0 r0 r1 r2 ⋆ Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
           Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
           Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
           Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
           Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
           Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
           fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
           fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
           fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
             ecdhRodataAt) R] at hdm1
        unfold ecdhRodataAt at hdm1
        rw [hS1]; dsimp only [Rbc, Rro, Rh]
        exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hff3, hff2, hff1, hf0]) (by rw [hff3, hff2, hff1, hf1])
  rw [hra3, hbc] at hBc
  refine hBc.trans fun c4 sh4 ks4 hrel4 hdom4 him4
      ⟨hpc4, hsp4, _, hf04, hf14, hf24, hf34, S2, fRa4, fOut4, fA4, finPtr4, hS2, hdm4⟩ => ?_
  have hpcBe : ks4.pc = pcAt 0#32 0xbe := by rw [hpc4]; unfold pcAt; decide
  have hbwd0 := bwd_step_math (S1 := S1) (S2 := S2) (tx := tx) (ty := ty) (hFe := hFe)
    (doCopyH := doCopyH) (Z := Z) (Zprev := Zprev) (xi := xi) (yi := yi)
    rfl rfl (fun h => by dsimp only [S1]; rw [h]; rfl) hS2 hrep hinv hZeq
  let Rpost : Mem 32 → Prop :=
    feMulFrameAt ecdhSp0 fRa4 fOut4 fA4 ⋆
    Eq ((UInt32.ofBitVec finPtr4).At ecdhSp0) ⋆
    Eq ((UInt32.ofBitVec 0xbe#32).At (ecdhSp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    fe8At (ecdhSp0 + 0x60#32) (S2 2) ⋆ fe8At (ecdhSp0 + 0x80#32) (S2 3) ⋆
    fe8At (ecdhSp0 + 0xa0#32) (S2 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S2 5) ⋆
    fe8At (ecdhSp0 + 0xe0#32) (S2 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S2 7) ⋆
    fe8At (ecdhSp0 + 0x120#32) (S2 8) ⋆ ecdhRodataAt ⋆ Rh
  have hPost := EcdhRun.of_pure (L := precompBwdPostLeak tPtr taken)
    (P := fun ms => ms.pc = (if taken then pcAt 0#32 0xa2 else pcAt 0#32 0xd8) ∧
      ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec (tPtr - 0x40#32)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (hPtr - 0x20#32)).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (S2 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S2 1) ⋆
        fe8At tPtr (S2 0) ⋆ fe8At (tPtr + 32#32) (S2 1) ⋆ Rpost))
    hrel4 hdom4 him4
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0xbe#32) hrel4 hpcBe]; decide))
    (by rcases ks4 with ⟨d4, pc4⟩; dsimp only at hpcBe hsp4 hdm4; subst hpcBe
        exact precompBwdPost_pure (s0 := S2 0) (s1 := S2 1) (tx := tx) (ty := ty)
          htAl htaken hsp4 (by
          rw [slots9At_eq] at hdm4; dsimp only [Rbc, Rro] at hdm4
          dsimp only [Rpost]; unfold ecdhRodataAt
          exact sep_of_ac (by ac_rfl) hdm4))
    (ecdhPureLeakOk_precompBwdPost htRng)
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases taken <;> decide))
  refine hPost.conseq fun ks5 sh5 ⟨⟨hpc5, hsp5, hdm5⟩, hff5⟩ =>
    ⟨hpc5, hsp5, by rw [hff5, hf04], by rw [hff5, hf14],
      by rw [hff5, hf24, hff3, hff2, hff1], by rw [hff5, hf34, hff3, hff2, hff1],
      fRa4, fOut4, fA4, finPtr4, S2, S2 0, S2 1, hbwd0.1, hbwd0.2.1, hbwd0.2.2, by
        rw [show (if doCopyH then fe8At hPtr hFe ⋆ ecdhRodataAt ⋆ R else ecdhRodataAt ⋆ R) =
            (ecdhRodataAt ⋆ (if doCopyH then fe8At hPtr hFe ⋆ R else R)) by
              cases doCopyH <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ac_rfl]
        unfold ecdhHdrAt; rw [slots9At_eq]; dsimp only [Rpost, Rh] at hdm5
        exact sep_of_ac (by ac_rfl) hdm5⟩

/-- **Full `_start` Precomputation (`0x0028..0x010a`):**
Produces normalized affine 2Y-scaled table `Tbl4Rep (.pt x y) T'`, top-window accumulator
`Pt2Y.representsMont ⟨S' 0, S' 1, S' 2⟩ (affScalarMul (booth3Acc kFe.val 85) (.pt x y))`,
and `0xc(sp) = 84#32` ready to enter the 85-iteration signed Booth `w=3` main loop at `0x010a`. -/
theorem ecdh_precomp_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {r0 r1 r2 w0 w4 savedT6 wC w10 w14 w18 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    {x y : Nat}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x28) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hxEq : (S 2).val = x) (hyEq : (S 3).val = y)
    (hP : (AffPt.pt x y).onCurve) (hOrd : affScalarMul n256 (.pt x y) = .inf)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 wC w10 w14 w18 w1C ⋆ slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := ecdhPrecompPcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x10a ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' w18' : BitVec 32) (S' : Fin 9 → Fe8) (T' : Fin 4 → Fe8 × Fe8)
        (h1Fe h2Fe : Fe8),
        Tbl4Rep (.pt x y) T' ∧
        Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩
          (affScalarMul (booth3Acc kFe.val 85) (.pt x y)) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt w0' 0xea#32 savedT6 84#32 w10 w14 w18' w1C ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T' ⋆
          fe8At (ecdhSp0 + 0x240#32) h1Fe ⋆ fe8At (ecdhSp0 + 0x260#32) h2Fe ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
          ecdhRodataAt ⋆ R) := by
  dsimp only [ecdhPrecompPcsObs]
  generalize hp1 : precompPart1PcsObs = p1PO
  generalize hb1 : precompBwdIterPcsObs (ecdhSp0 + 0x200#32) (ecdhSp0 + 0x260#32) true true = b1PO
  generalize hb2 : precompBwdIterPcsObs (ecdhSp0 + 0x1c0#32) (ecdhSp0 + 0x240#32) true true = b2PO
  generalize hb3 : precompBwdIterPcsObs (ecdhSp0 + 0x180#32) (ecdhSp0 + 0x220#32) false false = b3PO
  simp only [List.append_assoc]
  have hP1 := ecdh_precompPart1_exec hrel₀ hdom₀ him₀ hpc hsp hxEq hyEq hP hOrd hmem hf0 hf1
  rw [hp1] at hP1
  refine hP1.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0_1, r1_1, r2_1, w0_1, w4_1, S1, T1, h1Fe, h2Fe,
        Z2, Z3, Z4, x2, y2, x3, y3, x4, y4, h2eq, h2oc, h3eq, h3oc, h4eq, h4oc,
        hx1C, h2yC, h2P, h3P, h4P, hZ3c, hZ4c, hZ4Inv, hdm1⟩ => ?_
  -- Bwd iter 1: T[3] (4P) at sp+0x200, H2 at sp+0x260
  have h220 : ecdhSp0 + 0x200#32 + 32#32 = ecdhSp0 + 0x220#32 := by decide
  have hB1 := precompBwdIter_exec (tPtr := ecdhSp0 + 0x200#32) (hPtr := ecdhSp0 + 0x260#32)
    (r0 := r0_1) (r1 := r1_1) (r2 := r2_1) (w0 := w0_1) (w4 := w4_1)
    (savedT6 := savedT6) (w10 := w10) (w14 := w14) (w1C := w1C)
    (doCopyH := true) (taken := true) (S := S1) (tx := (T1 3).1) (ty := (T1 3).2) (hFe := h2Fe)
    (R := fe8At (ecdhSp0 + 0x140#32) (T1 0).1 ⋆ fe8At (ecdhSp0 + 0x160#32) (T1 0).2 ⋆
      fe8At (ecdhSp0 + 0x180#32) (T1 1).1 ⋆ fe8At (ecdhSp0 + 0x1a0#32) (T1 1).2 ⋆
      fe8At (ecdhSp0 + 0x1c0#32) (T1 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T1 2).2 ⋆
      fe8At (ecdhSp0 + 0x240#32) h1Fe ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
      fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
    (Z := Z4) (Zprev := Z3) (xi := x4) (yi := y4)
    hrel1 hdom1 him1 hpc1 hsp1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h4P hZ4Inv (fun _ => hZ4c)
    (by unfold tbl4At at hdm1; rw [h220]; simp only [↓reduceIte]; exact sep_of_ac (by ac_rfl) hdm1)
    hf01 hf11
  rw [hb1] at hB1
  refine hB1.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hsp2, hf02, hf12, hf22, hf32, r0_2, r1_2, r2_2, w0_2, S2, t3x, t3y,
        ht3x, ht3y, hZ3Inv, hdm2⟩ => ?_
  simp only [↓reduceIte] at hpc2 hdm2
  rw [h220, show ecdhSp0 + 0x200#32 - 0x40#32 = ecdhSp0 + 0x1c0#32 by decide,
    show ecdhSp0 + 0x260#32 - 0x20#32 = ecdhSp0 + 0x240#32 by decide] at hdm2
  -- Bwd iter 2: T[2] (3P) at sp+0x1c0, H1 at sp+0x240
  have h1e0 : ecdhSp0 + 0x1c0#32 + 32#32 = ecdhSp0 + 0x1e0#32 := by decide
  have hB2 := precompBwdIter_exec (tPtr := ecdhSp0 + 0x1c0#32) (hPtr := ecdhSp0 + 0x240#32)
    (r0 := r0_2) (r1 := r1_2) (r2 := r2_2) (w0 := w0_2) (w4 := 0xbe#32)
    (savedT6 := savedT6) (w10 := w10) (w14 := w14) (w1C := w1C)
    (doCopyH := true) (taken := true) (S := S2) (tx := (T1 2).1) (ty := (T1 2).2) (hFe := h1Fe)
    (R := fe8At (ecdhSp0 + 0x140#32) (T1 0).1 ⋆ fe8At (ecdhSp0 + 0x160#32) (T1 0).2 ⋆
      fe8At (ecdhSp0 + 0x180#32) (T1 1).1 ⋆ fe8At (ecdhSp0 + 0x1a0#32) (T1 1).2 ⋆
      fe8At (ecdhSp0 + 0x200#32) t3x ⋆ fe8At (ecdhSp0 + 0x220#32) t3y ⋆
      fe8At (ecdhSp0 + 0x260#32) h2Fe ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
      fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
    (Z := Z3) (Zprev := Z2) (xi := x3) (yi := y3)
    hrel2 hdom2 him2 hpc2 hsp2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3P (hZ3Inv rfl) (fun _ => hZ3c)
    (by rw [h1e0]; simp only [↓reduceIte]; exact sep_of_ac (by ac_rfl) hdm2)
    hf02 hf12
  rw [hb2] at hB2
  refine hB2.trans fun c3 sh3 ks3 hrel3 hdom3 him3
      ⟨hpc3, hsp3, hf03, hf13, hf23, hf33, r0_3, r1_3, r2_3, w0_3, S3, t2x, t2y,
        ht2x, ht2y, hZ2Inv, hdm3⟩ => ?_
  simp only [↓reduceIte] at hpc3 hdm3
  rw [h1e0, show ecdhSp0 + 0x1c0#32 - 0x40#32 = ecdhSp0 + 0x180#32 by decide,
    show ecdhSp0 + 0x240#32 - 0x20#32 = ecdhSp0 + 0x220#32 by decide] at hdm3
  -- Bwd iter 3: T[1] (2P) at sp+0x180, hPtr = sp+0x220 < sp+0x240 (doCopyH = false, taken = false)
  have h1a0 : ecdhSp0 + 0x180#32 + 32#32 = ecdhSp0 + 0x1a0#32 := by decide
  have hB3 := precompBwdIter_exec (tPtr := ecdhSp0 + 0x180#32) (hPtr := ecdhSp0 + 0x220#32)
    (r0 := r0_3) (r1 := r1_3) (r2 := r2_3) (w0 := w0_3) (w4 := 0xbe#32)
    (savedT6 := savedT6) (w10 := w10) (w14 := w14) (w1C := w1C)
    (doCopyH := false) (taken := false) (S := S3) (tx := (T1 1).1) (ty := (T1 1).2) (hFe := fe8Zero)
    (R := fe8At (ecdhSp0 + 0x140#32) (T1 0).1 ⋆ fe8At (ecdhSp0 + 0x160#32) (T1 0).2 ⋆
      fe8At (ecdhSp0 + 0x1c0#32) t2x ⋆ fe8At (ecdhSp0 + 0x1e0#32) t2y ⋆
      fe8At (ecdhSp0 + 0x200#32) t3x ⋆ fe8At (ecdhSp0 + 0x220#32) t3y ⋆
      fe8At (ecdhSp0 + 0x240#32) h1Fe ⋆ fe8At (ecdhSp0 + 0x260#32) h2Fe ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
    (Z := Z2) (Zprev := Z2) (xi := x2) (yi := y2)
    hrel3 hdom3 him3 hpc3 hsp3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h2P (hZ2Inv rfl) (fun h => nomatch h)
    (by rw [h1a0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact sep_of_ac (by ac_rfl) hdm3)
    hf03 hf13
  rw [hb3] at hB3
  refine hB3.trans fun c4 sh4 ks4 hrel4 hdom4 him4
      ⟨hpc4, hsp4, hf04, hf14, hf24, hf34, r0_4, r1_4, r2_4, w0_4, S4, t1x, t1y,
        ht1x, ht1y, _, hdm4⟩ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4 hdm4
  rw [h1a0] at hdm4
  let Tfin : Fin 4 → Fe8 × Fe8 := fun i =>
    match i.val with
    | 0 => T1 0 | 1 => (t1x, t1y) | 2 => (t2x, t2y) | _ => (t3x, t3y)
  have hTfin : Tbl4Rep (.pt x y) Tfin := fun j => by
    rcases j with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact ⟨x, y, affScalarMul_one, hP, hx1C, h2yC⟩
    · exact ⟨x2, y2, h2eq, h2oc, ht1x, ht1y⟩
    · exact ⟨x3, y3, h3eq, h3oc, ht2x, ht2y⟩
    · exact ⟨x4, y4, h4eq, h4oc, ht3x, ht3y⟩
  -- Top window w = 85 (0xd8..0x10a)
  let Rtop : Mem 32 → Prop :=
    feMulFrameAt ecdhSp0 r0_4 r1_4 r2_4 ⋆ Eq ((UInt32.ofBitVec w0_4).At ecdhSp0) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    fe8At (ecdhSp0 + 0x240#32) h1Fe ⋆ fe8At (ecdhSp0 + 0x260#32) h2Fe ⋆
    fe8At (ecdhSp0 + 0x280#32) b2 ⋆
    fe8At 0x0c10#32 constR2ModPFe8 ⋆ fe8At 0x0c30#32 constE0MontFe8 ⋆
    fe8At 0x0c50#32 constE0FinFe8 ⋆ hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
    hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
    hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R
  let m := booth3Acc kFe.val 85
  let res : Fe8 × Fe8 :=
    if h : 1 ≤ m ∧ m ≤ 4 then Tfin ⟨m - 1, by omega⟩ else (fe8Zero, fe8Zero)
  let s2' : Fe8 := if m = 0 then fe8Zero else constRModPFe8
  let Sfin : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => res.1 | 1 => res.2 | 2 => s2' | 3 => res.1 | 4 => res.2 | _ => S4 i
  have hTop := EcdhRun.of_pure (L := precompTopWinLeak)
    (P := fun ms => ms.pc = pcAt 0#32 0x10a ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec 0xea#32).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec 84#32).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 m)).At (ecdhSp0 + 24#32)) ⋆
        slots9At ecdhSp0 Sfin ⋆ tbl4At Tfin ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
        fe8At 0x0bf0#32 constRModPFe8 ⋆ Rtop))
    hrel4 hdom4 him4
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0xd8#32) hrel4 hpc4]; decide))
    (by rcases ks4 with ⟨d4, pc4⟩; dsimp only at hpc4 hsp4 hdm4; subst hpc4
        exact precompTopWin_pure (old4 := 0xbe#32) (oldC := ecdhSp0 + 0x180#32 - 0x40#32)
          (old18 := ecdhSp0 + 0x220#32 - 0x20#32) (S := S4) (T := Tfin) (kFe := kFe)
          (R := Rtop) hsp4 (by
          unfold ecdhHdrAt ecdhRodataAt at hdm4; unfold tbl4At Tfin; dsimp only [Rtop]
          exact sep_of_ac (by ac_rfl) hdm4))
    ecdhPureLeakOk_precompTopWin (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  have hTopRep : Pt2Y.representsMont ⟨(Sfin 0).val, (Sfin 1).val, (Sfin 2).val⟩
      (affScalarMul (booth3Acc kFe.val 85) (.pt x y)) := by
    have ⟨_, hmLe2⟩ := topWin_eq_booth3Acc85 kFe
    refine topWin_representsMont (rFe := constRModPFe8) hTfin kFe.val_lt (by decide) ?_ rfl
    dsimp only [Sfin, res, m]
    by_cases h0 : booth3Acc kFe.val 85 = 0
    · rw [ite_eq_left h0]; simp [h0]
    · rw [ite_eq_right h0]
      have h14 : 1 ≤ booth3Acc kFe.val 85 ∧ booth3Acc kFe.val 85 ≤ 4 := by omega
      simp [h14]
  refine hTop.conseq fun ks5 sh5 ⟨⟨hpc5, hsp5, hdm5⟩, hff5⟩ =>
    ⟨hpc5, hsp5, by rw [hff5, hf04], by rw [hff5, hf14],
      by rw [hff5, hf24, hf23, hf22, hf21], by rw [hff5, hf34, hf33, hf32, hf31],
      r0_4, r1_4, r2_4, w0_4, BitVec.ofNat 32 m, Sfin, Tfin, h1Fe, h2Fe, hTfin, hTopRep, by
        unfold ecdhHdrAt ecdhRodataAt; dsimp only [Rtop] at hdm5
        exact sep_of_ac (by ac_rfl) hdm5⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
