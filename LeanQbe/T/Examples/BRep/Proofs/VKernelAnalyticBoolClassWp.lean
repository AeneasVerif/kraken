/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolGradWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Classifier, Ray-Parity, & Escalation WP Proofs (`9`, `10`, `12`)
  (`BRep/Proofs/VKernelAnalyticBoolClassWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
9. `vkab_classify_point_csg_wp`
10. `vkab_ray_classify_point_wp`
12. `vkab_detect_escalation_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `VkabWord64Slots`, `array64`, & Indexing Lemmas -/

public theorem vkab_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkab_bv64_mul_off (base i : BitVec 64) (stride : Nat) :
    base + i * BitVec.ofNat 64 stride = base + BitVec.ofNat 64 (stride * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

public theorem vkab_word64Slots_append (base : BitVec 64) (a b : Nat) :
    VkabWord64Slots base (a + b) =
      (VkabWord64Slots base a ⋆ VkabWord64Slots (base + BitVec.ofNat 64 (8 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabWord64Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabWord64Slots]
    rw [ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * k) = base + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_word64Slots_of_array64 {base : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base ws ⋆ R) m) :
    (VkabWord64Slots base ws.length ⋆ R) m := by
  induction ws generalizing base m R with
  | nil => simpa [array64, VkabWord64Slots] using hm
  | cons w rest ih =>
    simp only [array64, List.length_cons, VkabWord64Slots] at hm ⊢
    have h1 := ih (base := base + 8#64) (R := cell64 base w ⋆ R)
      (by have h8 : (8 : BitVec 64) = 8#64 := rfl; rw [h8] at hm; fperm hm)
    obtain ⟨m1, m2, hu, hdj, hC, hRest⟩ :=
      sep_iff.mp (fperm% h1 : (cell64 base w ⋆ (VkabWord64Slots (base + 8#64) rest.length ⋆ R)) m)
    have hEx : ((fun mx => ∃ v : BitVec 64, cell64 base v mx) ⋆
        (VkabWord64Slots (base + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hRest⟩
    fperm hEx

public theorem vkab_word64Slots_one_store {p : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabWord64Slots p 1 ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p v ⋆ R) (storeMem m i64 p v) := by
  simp only [VkabWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hR⟩ :=
    sep_iff.mp (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ R) m)
  exact store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)

public theorem vkab_array64_append (base : BitVec 64) (xs ys : List (BitVec 64)) :
    array64 base (xs ++ ys) =
      (array64 base xs ⋆ array64 (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, array64]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, array64]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    rw [h8, ih (base + 8#64)]
    have hptr : base + 8#64 + BitVec.ofNat 64 (8 * rest.length) =
        base + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkab_array64_load {base : BitVec 64} {ws : List (BitVec 64)}
    {i : Nat} (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  have hsp : ws = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by
    calc ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
      _ = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  rw [hsp, vkab_array64_append, List.length_take_of_le (by omega)] at hm
  simp only [array64] at hm
  exact loadVal_cell64 (fperm% hm : (cell64 (base + BitVec.ofNat 64 (8 * i)) (ws[i]'hi) ⋆ _) m)

private theorem vkab_frame_load64 {P R : Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → loadVal mR i64 a = some v) :
    loadVal m i64 a = some v := by
  obtain ⟨m1, m2, hu, hdj, hP, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  exact loadVal_frame hEq (hR m2 hRm)

private theorem vkab_frame_load32 {P R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → loadVal mR i32 a = some v) :
    loadVal m i32 a = some v := by
  obtain ⟨m1, m2, hu, hdj, hP, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  exact loadVal_frame hEq (hR m2 hRm)

private theorem vkab_surfRoAt_frame_c {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {s : VkabSurfModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkabSurfRoAt p s mR) : VkabSurfRoAt p s m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hIn, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
    l16⟩
  exact ⟨hIn, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15, loadVal_frame hEq l16⟩

/-! ## 2. Function `12`: `brep_vkab_detect_escalation_wp` -/

private theorem vkab_esc_br_fold_step (brs : List VkabSsiBranchInModel) (b : Nat)
    (hb : b < brs.length) :
    let br := brs[b]'hb
    let acc := (brs.take b).foldl (fun acc x =>
      let a1 := if 2 ≤ x.maxJetOrd then acc ||| vkabEscHigherJet else acc
      let a1t := if (x.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
      let a2 := if (x.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
      if (x.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2) 0
    let a1 := if 2 ≤ br.maxJetOrd then acc ||| vkabEscHigherJet else acc
    let a1t := if (br.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
    let a2 := if (br.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
    (if (br.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2) =
    (brs.take (b + 1)).foldl (fun acc x =>
      let a1 := if 2 ≤ x.maxJetOrd then acc ||| vkabEscHigherJet else acc
      let a1t := if (x.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
      let a2 := if (x.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
      if (x.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2) 0 := by
  rw [List.take_succ_eq_append_getElem hb, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkab_esc_vt_fold_step (init : Nat) (vts : List VkabVertInModel) (v : Nat)
    (hv : v < vts.length) :
    let acc := (vts.take v).foldl
      (fun a x => if 3 ≤ x.surfValence then a ||| vkabEscTripleVert else a) init
    (if 3 ≤ (vts[v]'hv).surfValence then acc ||| vkabEscTripleVert else acc) =
    (vts.take (v + 1)).foldl
      (fun a x => if 3 ≤ x.surfValence then a ||| vkabEscTripleVert else a) init := by
  rw [List.take_succ_eq_append_getElem hv, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkab_bv64_or_ofNat (a b : Nat) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.or_mod_two_pow (n := 64) (a := a) (b := b)).symm

private theorem vkab_bv64_and_ofNat (a b : Nat) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.and_mod_two_pow (n := 64) (a := a) (b := b)).symm

private theorem vkab_bv64_and_ne0_iff {a k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 a &&& BitVec.ofNat 64 k) ≠ 0#64 ↔ (a &&& k) ≠ 0 := by
  rw [vkab_bv64_and_ofNat]
  have hlt : (a &&& k) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_right) hk
  constructor
  · intro h h0; apply h; rw [h0]
  · intro h h0; apply h
    have := congrArg BitVec.toNat h0
    rw [vkab_bv64_ofNat_toNat hlt] at this; exact this

/-- 12. `brep_vkab_detect_escalation`: Fast-Path (`0`) vs Total CAD Escalation bitmask. -/
public theorem vkab_detect_escalation_wp (Γ : Env) :
    ∀ xs m Q X, vkabDetectEscalationSpec xs m Q X →
      Func.wp Γ brep_vkab_detect_escalation.body xs m Q X := by
  dsimp [brep_vkab_detect_escalation, vkabDetectEscalationSpec]
  rintro ⟨bPtr, nBr, vPtr, nVt, outPtr, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ | ⟨hOutNe, brs, vts, R, hBrLen, hVtLen, hBPtr, hVPtr, hMem, hRro, hQ⟩)
  · unfold Func.wp brep_vkab_detect_escalation_body; sym => fsteps_nogrp
  · dsimp only at hBrLen hVtLen hBPtr hVPtr hOutNe
    let wf := brs.length ≤ vkabMaxCount ∧ vts.length ≤ vkabMaxCount ∧
      ∀ b ∈ brs, 1 ≤ b.maxJetOrd ∧ b.maxJetOrd ≤ atotalMaxJetOrd
    have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate) →
        (rc = BitVec.ofNat 64 vkabOk ↔ wf) →
        (wf → (cell64 outPtr (BitVec.ofNat 64 (vkabEscalationMask brs vts)) ⋆ R) m') →
        (¬ wf → m' = m) → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : VkabHold (¬ wf → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (Or.inr rfl) (vkab_fail3_iff hN)
        (fun h => absurd h hN) (fun _ => rfl)⟩
    have hBrRo : ∀ (i : Nat) (hi : i < brs.length),
        VkabSsiBranchInRoAt (bPtr + BitVec.ofNat 64 (32 * i)) (brs[i]'hi) m := fun i hi => by
      obtain ⟨m1, m2, hu, hdj, hP, hRm⟩ := sep_iff.mp hMem
      have hEq : (Eq m2 ⋆ VkabWord64Slots outPtr 1) m := by
        have h1 : (VkabWord64Slots outPtr 1 ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
        fperm h1
      rcases (hRro m2 hRm).1 i hi with ⟨h1, h2, h3, h4, l0, l1, l2, l3⟩
      exact ⟨h1, h2, h3, h4, loadVal_frame hEq l0, loadVal_frame hEq l1,
        loadVal_frame hEq l2, loadVal_frame hEq l3⟩
    have hVtRo : ∀ (i : Nat) (hi : i < vts.length),
        VkabVertInRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (vts[i]'hi) m := fun i hi => by
      obtain ⟨m1, m2, hu, hdj, hP, hRm⟩ := sep_iff.mp hMem
      have hEq : (Eq m2 ⋆ VkabWord64Slots outPtr 1) m := by
        have h1 : (VkabWord64Slots outPtr 1 ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
        fperm h1
      rcases (hRro m2 hRm).2 i hi with ⟨h1, h2, h3, h4, l0, l1, l2, l3⟩
      exact ⟨h1, h2, h3, h4, loadVal_frame hEq l0, loadVal_frame hEq l1,
        loadVal_frame hEq l2, loadVal_frame hEq l3⟩
    unfold Func.wp brep_vkab_detect_escalation_body
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
          exact hF3.val fun h => by have := h.1; unfold vkabMaxCount at this; omega
      · ftactic =>
          have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
          exact hF3.val fun h => by have := h.2.1; unfold vkabMaxCount at this; omega
      · ftactic =>
          rename_i _ hBrLe0
          have hVtLe0 := hc
          have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
          have hBrLe : brs.length ≤ vkabMaxCount := by unfold vkabMaxCount; omega
          have hVtLe : vts.length ≤ vkabMaxCount := by unfold vkabMaxCount; omega
          apply wp_join_group (ts := []) (P := fun () ml => m = ml)
          · rintro _Jn ⟨⟩ _ rfl
            dsimp only [Blocks.get]
            apply wp_join_group (ts := []) (P := fun () ml => m = ml)
            · rintro _Jn2 ⟨⟩ _ rfl
              let stepBr : Nat → VkabSsiBranchInModel → Nat := fun acc x =>
                let a1 := if 2 ≤ x.maxJetOrd then acc ||| vkabEscHigherJet else acc
                let a1t := if (x.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
                let a2 := if (x.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
                if (x.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2
              floop_inv
                (inv := fun (msk, b, ()) ml =>
                  m = ml ∧ b.toNat ≤ brs.length ∧
                  msk = BitVec.ofNat 64 ((brs.take b.toNat).foldl stepBr 0) ∧
                  ∀ (j : Nat) (hj : j < b.toNat) (hjL : j < brs.length),
                    let br := brs[j]'hjL
                    1 ≤ br.maxJetOrd ∧ br.maxJetOrd ≤ atotalMaxJetOrd)
                (μ := fun (_, b, ()) => brs.length - b.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _, rfl, fun _ hj _ => by simp at hj⟩
              · rename_i ih hbLe hMsk hPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hbLt : b.toNat < brs.length := by omega
                      have hb1 := vkab_bv64_add1_toNat (x := b) (by omega)
                      obtain ⟨_, hOrd64, hFl64, _, _, lOrd, lFl, _⟩ := hBrRo b.toNat hbLt
                      have hOrdN := vkab_bv64_ofNat_toNat hOrd64
                      have hAddr := vkab_bv64_mul_off bPtr b 32
                      rw [← hAddr] at lOrd lFl
                      sym =>
                        fsteps_nogrp; ftactic => apply vkab_wp_load64 lOrd
                        fsteps_nogrp; ftactic => apply vkab_wp_load64 lFl
                        fsteps_nogrp
                        · ftactic =>
                            have h0 : (brs[b.toNat]'hbLt).maxJetOrd = 0 := by
                              have := congrArg BitVec.toNat hc; rw [hOrdN] at this; exact this
                            exact hF3.val fun h => by
                              have := (h.2.2 _ (List.getElem_mem hbLt)).1; omega
                        · ftactic =>
                            have h8 : (8 : BitVec 64).toNat = 8 := rfl
                            exact hF3.val fun h => by
                              have := (h.2.2 _ (List.getElem_mem hbLt)).2
                              unfold atotalMaxJetOrd at this; omega
                        · ftactic =>
                            rename_i hOrdNe0
                            have h8 : (8 : BitVec 64).toNat = 8 := rfl
                            have hOrdLo : 1 ≤ (brs[b.toNat]'hbLt).maxJetOrd := by
                              have hne : (brs[b.toNat]'hbLt).maxJetOrd ≠ 0 :=
                                fun h0 => hOrdNe0 (by rw [h0]; rfl)
                              omega
                            have hOrdHi : (brs[b.toNat]'hbLt).maxJetOrd ≤ atotalMaxJetOrd := by
                              unfold atotalMaxJetOrd; omega
                            let a0 := (brs.take b.toNat).foldl stepBr 0
                            let br := brs[b.toNat]'hbLt
                            let a1 := if 2 ≤ br.maxJetOrd then a0 ||| vkabEscHigherJet else a0
                            let a1t := if (br.flags &&& vkabBrTangent) ≠ 0 then
                              a1 ||| vkabEscHigherJet else a1
                            let a2 := if (br.flags &&& vkabBrCusp) ≠ 0 then
                              a1t ||| vkabEscCusp else a1t
                            let a3 := if (br.flags &&& vkabBrCoincident) ≠ 0 then
                              a2 ||| vkabEscCoincident else a2
                            apply wp_join_group (ts := [i64])
                              (P := fun (m1, ()) ml => m = ml ∧ m1 = BitVec.ofNat 64 a1)
                            · rintro _J1 ⟨m1, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                              sym =>
                                fsteps_nogrp; ftactic =>
                                apply wp_join_group (ts := [i64])
                                  (P := fun (m1t, ()) ml => m = ml ∧ m1t = BitVec.ofNat 64 a1t)
                                · rintro _J1t ⟨m1t, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                    apply wp_join_group (ts := [i64])
                                      (P := fun (m2, ()) ml => m = ml ∧ m2 = BitVec.ofNat 64 a2)
                                    · rintro _J2 ⟨m2, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                        apply wp_join_group (ts := [i64])
                                          (P := fun (m3, ()) ml => m = ml ∧ m3 = BitVec.ofNat 64 a3)
                                        · rintro _J3 ⟨m3, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => omega
                                            · ftactic =>
                                                have hSt := vkab_esc_br_fold_step brs b.toNat hbLt
                                                refine ⟨rfl, by omega, ?_, fun j hj hjL => ?_⟩
                                                · rw [hb1]; exact congrArg (BitVec.ofNat 64) hSt
                                                · by_cases hjb : j = b.toNat
                                                  · subst hjb; exact ⟨hOrdLo, hOrdHi⟩
                                                  · exact hPrev j (by omega) hjL
                                        · intro _J3 _hJ3
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hne : (br.flags &&& vkabBrCoincident) ≠ 0 :=
                                                  (vkab_bv64_and_ne0_iff (k := 8) (by decide)).mp hc
                                                exact ⟨rfl, by dsimp only [a3]
                                                               simp only [hne]
                                                               exact vkab_bv64_or_ofNat a2 4⟩
                                            · ftactic =>
                                                have hz : ¬ (br.flags &&& vkabBrCoincident) ≠ 0 :=
                                                  fun h =>
                                                    ((vkab_bv64_and_ne0_iff (k := 8)
                                                      (by decide)).mpr h) hc
                                                exact ⟨rfl, by dsimp only [a3]
                                                               simp only [hz, ↓reduceIte]⟩
                                    · intro _J2 _hJ2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hne : (br.flags &&& vkabBrCusp) ≠ 0 :=
                                              (vkab_bv64_and_ne0_iff (k := 4) (by decide)).mp hc
                                            exact ⟨rfl, by dsimp only [a2]; simp only [hne]
                                                           exact vkab_bv64_or_ofNat a1t 2⟩
                                        · ftactic =>
                                            have hz : ¬ (br.flags &&& vkabBrCusp) ≠ 0 := fun h =>
                                              ((vkab_bv64_and_ne0_iff (k := 4)
                                                (by decide)).mpr h) hc
                                            exact ⟨rfl, by
                                              dsimp only [a2]; simp only [hz, ↓reduceIte]⟩
                                · intro _J1t _hJ1t
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hne : (br.flags &&& vkabBrTangent) ≠ 0 :=
                                          (vkab_bv64_and_ne0_iff (k := 2) (by decide)).mp hc
                                        exact ⟨rfl, by dsimp only [a1t]; simp only [hne]
                                                       exact vkab_bv64_or_ofNat a1 1⟩
                                    · ftactic =>
                                        have hz : ¬ (br.flags &&& vkabBrTangent) ≠ 0 := fun h =>
                                          ((vkab_bv64_and_ne0_iff (k := 2) (by decide)).mpr h) hc
                                        exact ⟨rfl, by dsimp only [a1t]; simp only [hz, ↓reduceIte]⟩
                            · intro _J1 _hJ1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have h2 : (2 : BitVec 64).toNat = 2 := rfl
                                    have hge : 2 ≤ br.maxJetOrd := by dsimp only [br]; omega
                                    exact ⟨rfl, by dsimp only [a1, a0]
                                                   simp only [hge, ↓reduceIte, hMsk]
                                                   exact vkab_bv64_or_ofNat a0 1⟩
                                · ftactic =>
                                    have h2 : (2 : BitVec 64).toNat = 2 := rfl
                                    have hlt : ¬ 2 ≤ br.maxJetOrd := by dsimp only [br]; omega
                                    exact ⟨rfl, by dsimp only [a1, a0]
                                                   simp only [hlt, ↓reduceIte, hMsk]⟩
                  · ftactic =>
                      have hbEq : b.toNat = brs.length := by omega
                      rw [hbEq, List.take_length] at hMsk
                      have hAllBr : ∀ x ∈ brs, 1 ≤ x.maxJetOrd ∧ x.maxJetOrd ≤ atotalMaxJetOrd := by
                        intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                        exact hPrev j (by omega) hj
                      have hWf : wf := ⟨hBrLe, hVtLe, hAllBr⟩
                      let m1Init := brs.foldl stepBr 0
                      floop_inv
                        (inv := fun (msk2, v, ()) ml =>
                          m = ml ∧ v.toNat ≤ vts.length ∧
                          msk2 = BitVec.ofNat 64 ((vts.take v.toNat).foldl
                            (fun a x => if 3 ≤ x.surfValence then a ||| vkabEscTripleVert else a)
                            m1Init))
                        (μ := fun (_, v, ()) => vts.length - v.toNat)
                      · fjump; exact ⟨rfl, Nat.zero_le _, hMsk⟩
                      · rename_i ih2 hvLe hMsk2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hvLt : v.toNat < vts.length := by omega
                              have hv1 := vkab_bv64_add1_toNat (x := v) (by omega)
                              obtain ⟨_, hVal64, _, _, _, lVal, _, _⟩ := hVtRo v.toNat hvLt
                              have hValN := vkab_bv64_ofNat_toNat hVal64
                              have hAddr := vkab_bv64_mul_off vPtr v 32
                              rw [← hAddr] at lVal
                              let accV := (vts.take v.toNat).foldl
                                (fun a x =>
                                  if 3 ≤ x.surfValence then a ||| vkabEscTripleVert else a)
                                m1Init
                              let nxtV := if 3 ≤ (vts[v.toNat]'hvLt).surfValence then
                                accV ||| vkabEscTripleVert else accV
                              apply wp_join_group (ts := [i64])
                                (P := fun (mn, ()) ml => m = ml ∧ mn = BitVec.ofNat 64 nxtV)
                              · rintro _Jv ⟨mn, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => omega
                                  · ftactic =>
                                      have hSt := vkab_esc_vt_fold_step m1Init vts v.toNat hvLt
                                      refine ⟨rfl, by omega, ?_⟩
                                      rw [hv1]; exact congrArg (BitVec.ofNat 64) hSt
                              · intro _Jv _hJv
                                sym =>
                                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lVal
                                  fsteps_nogrp
                                  · ftactic =>
                                      have h3 : (3 : BitVec 64).toNat = 3 := rfl
                                      have hge : 3 ≤ (vts[v.toNat]'hvLt).surfValence := by omega
                                      exact ⟨rfl, by dsimp only [nxtV, accV]
                                                     simp only [hge, ↓reduceIte, hMsk2]
                                                     exact vkab_bv64_or_ofNat accV 8⟩
                                  · ftactic =>
                                      have h3 : (3 : BitVec 64).toNat = 3 := rfl
                                      have hlt : ¬ 3 ≤ (vts[v.toNat]'hvLt).surfValence := by omega
                                      exact ⟨rfl, by dsimp only [nxtV, accV]
                                                     simp only [hlt, ↓reduceIte, hMsk2]⟩
                          · ftactic =>
                              have hvEq : v.toNat = vts.length := by omega
                              rw [hvEq, List.take_length] at hMsk2
                              obtain ⟨stOut, hmOut⟩ := vkab_word64Slots_one_store
                                (BitVec.ofNat 64 (vkabEscalationMask brs vts)) hMem
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [hMsk2]
                                  apply vkab_wp_store64 stOut
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hHold.val 1#64 _ (Or.inl rfl)
                                        ⟨fun _ => hWf, fun _ => rfl⟩
                                        (fun _ => hmOut) (fun hN => absurd hWf hN)
            · intro _Jn2 _hJn2
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
          · intro _Jn _hJn
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => rfl

#assert_std3 vkab_detect_escalation_wp

/-! ## 3. Shared Mutable Array & CSG Helper Lemmas -/

public theorem vkab_word64Slots_store_at {base : BitVec 64} {ws : List (BitVec 64)}
    {rem : Nat} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆
           VkabWord64Slots (base + BitVec.ofNat 64 (8 * ws.length)) (rem + 1) ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * ws.length)) ∧
    (array64 base (ws ++ [v]) ⋆
     VkabWord64Slots (base + BitVec.ofNat 64 (8 * (ws.length + 1))) rem ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * ws.length)) v) := by
  simp only [VkabWord64Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w0, hC⟩, hRest⟩ :=
    sep_iff.mp (fperm% hm :
      ((fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (8 * ws.length)) w mx) ⋆
       (array64 base ws ⋆
        VkabWord64Slots (base + BitVec.ofNat 64 (8 * ws.length) + 8#64) rem ⋆ R)) m)
  obtain ⟨hOk, hSt⟩ := store_cell64 v (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)
  refine ⟨hOk, ?_⟩
  have hptr : base + BitVec.ofNat 64 (8 * ws.length) + 8#64 =
      base + BitVec.ofNat 64 (8 * (ws.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hptr] at hSt
  rw [vkab_array64_append]; simp only [array64]
  fperm hSt

private theorem vkab_eval_csg_aux_append (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (xs ys : List VkabCsgNodeModel) (acc : List Int) :
    vkabEvalCsgAux surfs pt (xs ++ ys) acc =
      vkabEvalCsgAux surfs pt ys (vkabEvalCsgAux surfs pt xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append, vkabEvalCsgAux, ih]

private theorem vkab_eval_csg_aux_len (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (xs : List VkabCsgNodeModel) (acc : List Int) :
    (vkabEvalCsgAux surfs pt xs acc).length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [vkabEvalCsgAux]
  | cons x rest ih =>
    simp only [vkabEvalCsgAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem vkab_eval_csg_step_range (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (acc : List Int) (nd : VkabCsgNodeModel) (hAcc : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) :
    -1 ≤ vkabEvalCsgNodeStep surfs pt acc nd ∧ vkabEvalCsgNodeStep surfs pt acc nd ≤ 1 := by
  have hGet : ∀ k : Nat, -1 ≤ acc.getD k 1 ∧ acc.getD k 1 ≤ 1 := fun k => by
    simp only [List.getD]
    by_cases hk : k < acc.length
    · rw [List.getElem?_eq_getElem hk]; exact hAcc _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; dsimp only [Option.getD]; omega
  unfold vkabEvalCsgNodeStep
  by_cases h0 : nd.op = vkabCsgLeaf
  · simp only [h0, ↓reduceIte]
    have hBase : -1 ≤ vkabSurfEvalSign (surfs.getD nd.leftIdx default) pt.x pt.y pt.z nd.rightIdx ∧
        vkabSurfEvalSign (surfs.getD nd.leftIdx default) pt.x pt.y pt.z nd.rightIdx ≤ 1 := by
      unfold vkabSurfEvalSign vkabIntSign
      by_cases hi : nd.rightIdx = 0 <;> simp only [hi, ↓reduceIte]
      · split <;> (try split) <;> omega
      · split <;> (try split) <;> omega
    by_cases hs : nd.hasSlab = 0
    · simp only [hs, ↓reduceIte]; exact hBase
    · simp only [hs, ↓reduceIte]; split <;> (try split) <;> (try split) <;> omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : nd.op = vkabCsgUnion
    · simp only [h1, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
      split <;> omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : nd.op = vkabCsgInter
      · simp only [h2, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
        split <;> omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : nd.op = vkabCsgDiff
        · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
          split <;> omega
        · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; omega

private theorem vkab_eval_csg_aux_range (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (xs : List VkabCsgNodeModel) (acc : List Int) (hAcc : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) :
    ∀ v ∈ vkabEvalCsgAux surfs pt xs acc, -1 ≤ v ∧ v ≤ 1 := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons x rest ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hAcc v h1
    · rw [List.mem_singleton.mp h2]; exact vkab_eval_csg_step_range surfs pt acc x hAcc

private theorem vkab_eval_csg_take_succ (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (nodes : List VkabCsgNodeModel) (i : Nat) (hi : i < nodes.length) :
    vkabEvalCsgAux surfs pt (nodes.take (i + 1)) [] =
      vkabEvalCsgAux surfs pt (nodes.take i) [] ++
        [vkabEvalCsgNodeStep surfs pt
          (vkabEvalCsgAux surfs pt (nodes.take i) []) (nodes[i]'hi)] := by
  rw [List.take_succ_eq_append_getElem hi, vkab_eval_csg_aux_append]
  rfl

public theorem vkab_sep_eq_weaken {P R : Mem 64 → Prop} {m mR : Mem 64}
    (hm : (P ⋆ Eq mR) m) (hR : R mR) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hR⟩

public theorem vkab_bv64_slt_iff {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt, decide_eq_true_eq, vkab_bv64_ofInt_toInt ha, vkab_bv64_ofInt_toInt hb]

public theorem vkab_bv64_slt_lt {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b)
    (h : (BitVec.ofInt 64 a).toInt < (BitVec.ofInt 64 b).toInt) : a < b := by
  rw [vkab_bv64_ofInt_toInt ha, vkab_bv64_ofInt_toInt hb] at h; exact h

public theorem vkab_bv64_slt_not_lt {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b)
    (h : ¬ (BitVec.ofInt 64 a).toInt < (BitVec.ofInt 64 b).toInt) : ¬ a < b := by
  rw [vkab_bv64_ofInt_toInt ha, vkab_bv64_ofInt_toInt hb] at h; exact h

public theorem vkab_bv64_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkab_bv64_ofInt_sub, Int.zero_sub]

public theorem vkab_surfRoAt_of_eq {P : Mem 64 → Prop} {m mR : Mem 64}
    {p : BitVec 64} {s : VkabSurfModel}
    (hm : (P ⋆ Eq mR) m) (hS : VkabSurfRoAt p s mR) : VkabSurfRoAt p s m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hS with ⟨hIn, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  exact ⟨hIn, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15, loadVal_frame hEq l16⟩

private theorem vkab_csg_getD_eq {xs : List Int} {k : Nat} (hk : k < xs.length) :
    xs.getD k 1 = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem vkab_csg_surf_getD_eq {xs : List VkabSurfModel} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem vkab_csg_range_inI64 {v : Int} (h : -1 ≤ v ∧ v ≤ 1) : vkabInI64 v := by
  unfold vkabInI64; omega

private theorem vkab_csg_leaf_sign_range (s : VkabSurfModel) (px py pz : Int) (inw : Nat) :
    -1 ≤ vkabSurfEvalSign s px py pz inw ∧ vkabSurfEvalSign s px py pz inw ≤ 1 := by
  unfold vkabSurfEvalSign vkabIntSign
  by_cases hi0 : inw = 0 <;> simp only [hi0, ↓reduceIte] <;> (split <;> (try split) <;> omega)

private theorem vkab_csg_mod64 {n : Nat} (h : n < 2 ^ 64) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt h

private theorem vkab_csg_binop_ok {surfs : List VkabSurfModel} {pt : VkabPt3Model}
    {acc : List Int} {nd : VkabCsgNodeModel} {i : Nat}
    (hLen : acc.length = i) (hL : nd.leftIdx < i) (hR : nd.rightIdx < i) :
    (nd.op = vkabCsgUnion →
      VkabCsgNodeValid surfs.length i nd ∧
      vkabEvalCsgNodeStep surfs pt acc nd =
        if acc[nd.rightIdx]'(by omega) < acc[nd.leftIdx]'(by omega)
        then acc[nd.rightIdx]'(by omega) else acc[nd.leftIdx]'(by omega)) ∧
    (nd.op = vkabCsgInter →
      VkabCsgNodeValid surfs.length i nd ∧
      vkabEvalCsgNodeStep surfs pt acc nd =
        if acc[nd.leftIdx]'(by omega) < acc[nd.rightIdx]'(by omega)
        then acc[nd.rightIdx]'(by omega) else acc[nd.leftIdx]'(by omega)) ∧
    (nd.op = vkabCsgDiff →
      VkabCsgNodeValid surfs.length i nd ∧
      vkabEvalCsgNodeStep surfs pt acc nd =
        if acc[nd.leftIdx]'(by omega) < -(acc[nd.rightIdx]'(by omega))
        then -(acc[nd.rightIdx]'(by omega)) else acc[nd.leftIdx]'(by omega)) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · unfold VkabCsgNodeValid vkabEvalCsgNodeStep
    simp only [h1, show vkabCsgUnion ≠ vkabCsgLeaf by decide, ↓reduceIte]
    rw [vkab_csg_getD_eq (by omega : nd.leftIdx < acc.length),
      vkab_csg_getD_eq (by omega : nd.rightIdx < acc.length)]
    exact ⟨⟨hL, hR⟩, rfl⟩
  · unfold VkabCsgNodeValid vkabEvalCsgNodeStep
    simp only [h2, show vkabCsgInter ≠ vkabCsgLeaf by decide,
      show vkabCsgInter ≠ vkabCsgUnion by decide, ↓reduceIte]
    rw [vkab_csg_getD_eq (by omega : nd.leftIdx < acc.length),
      vkab_csg_getD_eq (by omega : nd.rightIdx < acc.length)]
    exact ⟨⟨hL, hR⟩, rfl⟩
  · unfold VkabCsgNodeValid vkabEvalCsgNodeStep
    simp only [h3, show vkabCsgDiff ≠ vkabCsgLeaf by decide,
      show vkabCsgDiff ≠ vkabCsgUnion by decide,
      show vkabCsgDiff ≠ vkabCsgInter by decide, ↓reduceIte]
    rw [vkab_csg_getD_eq (by omega : nd.leftIdx < acc.length),
      vkab_csg_getD_eq (by omega : nd.rightIdx < acc.length)]
    exact ⟨⟨hL, hR⟩, rfl⟩

private theorem vkab_bv64_slt_false {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false) : ¬ a < b :=
  fun hlt => by rw [(vkab_bv64_slt_iff ha hb).mpr hlt] at h; cases h

private theorem vkab_bv64_sle_iff {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle, decide_eq_true_eq, vkab_bv64_ofInt_toInt ha, vkab_bv64_ofInt_toInt hb]

private theorem vkab_csg_slt_select_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofInt 64 (if a < b then a else b), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), ()))
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), ())))) m := by
  apply wp_join_group (ts := [i64])
    (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (if a < b then a else b))
  · rintro _J ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _J _hJ
    sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, by simp only [(vkab_bv64_slt_iff ha hb).mp hc, ↓reduceIte]⟩
    · ftactic => exact ⟨rfl, by simp only [vkab_bv64_slt_false ha hb hc, ↓reduceIte]⟩

private theorem vkab_csg_sgt_select_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a b : Int} (ha : vkabInI64 a) (hb : vkabInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofInt 64 (if b < a then a else b), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), ()))
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), ())))) m := by
  apply wp_join_group (ts := [i64])
    (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (if b < a then a else b))
  · rintro _J ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _J _hJ
    sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, by simp only [(vkab_bv64_slt_iff hb ha).mp hc, ↓reduceIte]⟩
    · ftactic => exact ⟨rfl, by simp only [vkab_bv64_slt_false hb ha hc, ↓reduceIte]⟩

private theorem vkab_csg_finish_wp {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m ml mR : Mem 64} {scrPtr outPtr : BitVec 64} {sol : VkabSolidDescModel} {pt : VkabPt3Model}
    {R : Mem 64 → Prop} {scrCap : BitVec 64}
    (hNnPos : 0 < sol.nodes.length) (hNnLe : sol.nodes.length ≤ vkabMaxNodes)
    (hSolOk : VkabSolidDescValid sol) (hPx : vkabInCoord pt.x) (hPy : vkabInCoord pt.y)
    (hPz : vkabInCoord pt.z) (hCapLe : sol.nodes.length ≤ scrCap.toNat) (hRm : R mR)
    (hMemL : (array64 scrPtr ((vkabEvalCsgAux sol.surfs pt sol.nodes []).map (BitVec.ofInt 64)) ⋆
      VkabWord64Slots outPtr 1 ⋆ Eq mR) ml)
    (hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate ∨
       rc = BitVec.ofNat 64 vkabErrCapacity) →
      (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
        sol.nodes.length ≤ scrCap.toNat →
        rc = BitVec.ofNat 64 vkabOk ∧
        (VkabWord64Slots scrPtr sol.nodes.length ⋆
         cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') →
      (sol.nodes.length > scrCap.toNat ∧ 0 < sol.surfs.length ∧
        sol.surfs.length ≤ vkabMaxCount ∧ 0 < sol.nodes.length ∧
        sol.nodes.length ≤ vkabMaxNodes →
        rc = BitVec.ofNat 64 vkabErrCapacity ∧ m' = m) →
      (rc = BitVec.ofNat 64 vkabOk →
        VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
        sol.nodes.length ≤ scrCap.toNat ∧
        (VkabWord64Slots scrPtr sol.nodes.length ⋆
         cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') →
      Q (rc, ()) m')) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var (BitVec.ofNat 64 sol.nodes.length), Arg.imm 1, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p1.fst, Arg.imm 8, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scrPtr, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) fun fin =>
       Expr.group (sig := [[]])
         (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil)
         (fun Js =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                       args := (Arg.var fin, Arg.imm 0, ()) } fun c1 =>
           Expr.jnz (Arg.var c1.fst)
             (Expr.store (t := i64) (Arg.imm 1) (Arg.var outPtr) (Expr.jump Js.fst ()))
             (Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
               (fun Js2 =>
                 Expr.let_ { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                             args := (Arg.var fin, Arg.imm 0, ()) } fun c2 =>
                 Expr.jnz (Arg.var c2.fst)
                   (Expr.store (t := i64) (Arg.imm 0) (Arg.var outPtr) (Expr.jump Js2.fst ()))
                   (Expr.store (t := i64) (Arg.imm 2) (Arg.var outPtr) (Expr.jump Js2.fst ()))))))
      ml := by
  let acc := vkabEvalCsgAux sol.surfs pt sol.nodes []
  have hAccLen : acc.length = sol.nodes.length := by
    dsimp only [acc]; rw [vkab_eval_csg_aux_len, List.length_nil, Nat.zero_add]
  have hAccRng : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1 :=
    vkab_eval_csg_aux_range _ _ _ [] (fun _ h => by cases h)
  have hLastAcc : sol.nodes.length - 1 < acc.length := by omega
  have hLastLt : sol.nodes.length - 1 < (acc.map (BitVec.ofInt 64)).length := by
    rw [List.length_map]; exact hLastAcc
  have hnnN : (BitVec.ofNat 64 sol.nodes.length).toNat = sol.nodes.length :=
    vkab_bv64_ofNat_toNat (by unfold vkabMaxNodes at hNnLe; omega)
  have lFin := vkab_array64_load hLastLt (fperm% hMemL :
    (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆ (VkabWord64Slots outPtr 1 ⋆ Eq mR)) ml)
  have hFinAddr : scrPtr + (BitVec.ofNat 64 sol.nodes.length - 1#64) * 8#64 =
      scrPtr + BitVec.ofNat 64 (8 * (sol.nodes.length - 1)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hsub : (BitVec.ofNat 64 sol.nodes.length - 1#64).toNat = sol.nodes.length - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hnnN]; exact hNnPos)), hnnN]; rfl
    rw [BitVec.toNat_mul, hsub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : 8 % 2 ^ 64 = 8 := by decide
    rw [this, Nat.mul_comm]
  rw [← hFinAddr, List.getElem_map] at lFin
  let finV : Int := acc[sol.nodes.length - 1]'hLastAcc
  have hFinI := vkab_csg_range_inI64 (hAccRng _ (List.getElem_mem hLastAcc))
  have hFinCls : vkabClassifyPointCsg sol pt =
      if finV < 0 then vkabClassInside
      else if 0 < finV then vkabClassOutside else vkabClassOnBoundary := by
    unfold vkabClassifyPointCsg; dsimp only [finV, acc]; rw [vkab_csg_getD_eq hLastAcc]
  have hScrSlots := vkab_word64Slots_of_array64 (fperm% hMemL :
    (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆ (VkabWord64Slots outPtr 1 ⋆ Eq mR)) ml)
  rw [List.length_map, hAccLen] at hScrSlots
  have hStoreP : ∀ (cls : Nat), cls = vkabClassifyPointCsg sol pt →
      storeOk ml i64 outPtr ∧
      (VkabWord64Slots scrPtr sol.nodes.length ⋆
       cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R)
        (storeMem ml i64 outPtr (BitVec.ofNat 64 cls)) := fun cls hCls => by
    subst hCls
    obtain ⟨stO, hO⟩ := vkab_word64Slots_one_store
      (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) (fperm% hScrSlots :
      (VkabWord64Slots outPtr 1 ⋆ (VkabWord64Slots scrPtr sol.nodes.length ⋆ Eq mR)) ml)
    have hmR := vkab_sep_eq_weaken (fperm% hO :
      ((VkabWord64Slots scrPtr sol.nodes.length ⋆
        cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt))) ⋆ Eq mR) _) hRm
    exact ⟨stO, by fperm hmR⟩
  clear hMemL hScrSlots hRm hAccRng hAccLen hnnN hFinAddr
  have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lFin
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [])
    (P := fun () m' => (VkabWord64Slots scrPtr sol.nodes.length ⋆
      cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m')
  · rintro _Jf ⟨⟩ m' hm'
    sym => fsteps_nogrp; ftactic =>
    exact hHold.val 1#64 m' (Or.inl rfl) (fun _ => ⟨rfl, hm'⟩) (fun h => by omega)
      (fun _ => ⟨hSolOk, hPx, hPy, hPz, hCapLe, hm'⟩)
  · intro _Jf _hJf
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hNeg : finV < 0 := (vkab_bv64_slt_iff hFinI h0I).mp hc
        obtain ⟨stO, hO⟩ := hStoreP 1 (by rw [hFinCls]; simp only [hNeg, ↓reduceIte])
        apply vkab_wp_store64_arg stO; sym => fsteps_nogrp; ftactic => exact hO
    · ftactic =>
        have hGe0 : ¬ finV < 0 := vkab_bv64_slt_false hFinI h0I hc
        apply wp_join_group (ts := [])
          (P := fun () m' => (VkabWord64Slots scrPtr sol.nodes.length ⋆
            cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m')
        · rintro _Jf2 ⟨⟩ m' hm'; sym => fsteps_nogrp; ftactic => exact hm'
        · intro _Jf2 _hJf2
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hPos : 0 < finV := (vkab_bv64_slt_iff h0I hFinI).mp hc
              obtain ⟨stO, hO⟩ := hStoreP 0 (by rw [hFinCls]; simp only [hGe0, hPos, ↓reduceIte])
              apply vkab_wp_store64_arg stO; sym => fsteps_nogrp; ftactic => exact hO
          · ftactic =>
              have hLe0 : ¬ 0 < finV := vkab_bv64_slt_false h0I hFinI hc
              obtain ⟨stO, hO⟩ := hStoreP 2 (by rw [hFinCls]; simp only [hGe0, hLe0, ↓reduceIte])
              apply vkab_wp_store64_arg stO; sym => fsteps_nogrp; ftactic => exact hO

private theorem vkab_csg_slab_if_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {lzV zLo zHi : Int} (hLzI : vkabInI64 lzV)
    (hzloI : vkabInI64 zLo) (hzhiI : vkabInI64 zHi)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont :
      let slabS : Int :=
        if lzV < zLo ∨ zHi < lzV then 1
        else if lzV = zLo ∨ lzV = zHi then 0 else -1
      wp Γ Q X (body (BitVec.ofInt 64 slabS, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 lzV), Arg.var (BitVec.ofInt 64 zLo), ()) }
          fun c1 =>
          Expr.jnz (Arg.var c1.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                         args := (Arg.var (BitVec.ofInt 64 lzV),
                                  Arg.var (BitVec.ofInt 64 zHi), ()) }
             fun c2 =>
             Expr.jnz (Arg.var c2.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
               (Expr.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun s3 => Expr.jump Js.fst (Arg.var s3.fst, ())) Blocks.nil)
                 (fun Js3 =>
                   Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                               args := (Arg.var (BitVec.ofInt 64 lzV),
                                        Arg.var (BitVec.ofInt 64 zLo),
                                        ()) } fun c3 =>
                   Expr.jnz (Arg.var c3.fst) (Expr.jump Js3.fst (Arg.imm 0, ()))
                     (Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofInt 64 lzV),
                                           Arg.var (BitVec.ofInt 64 zHi), ()) } fun c4 =>
                      Expr.jnz (Arg.var c4.fst) (Expr.jump Js3.fst (Arg.imm 0, ()))
                        (Expr.jump Js3.fst (Arg.var ((0 : BitVec 64) - 1), ())))))))) m := by
  let slabS : Int :=
    if lzV < zLo ∨ zHi < lzV then 1 else if lzV = zLo ∨ lzV = zHi then 0 else -1
  apply wp_join_group (ts := [i64]) (P := fun (ss, ()) ml => m = ml ∧ ss = BitVec.ofInt 64 slabS)
  · rintro _Js ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _Js _hJs
    sym =>
    fsteps_nogrp
    · ftactic =>
        have h1l : lzV < zLo := (vkab_bv64_slt_iff hLzI hzloI).mp hc
        exact ⟨rfl, by dsimp only [slabS]; simp only [Or.inl h1l, ↓reduceIte]; rfl⟩
    · ftactic =>
        have h2l : zHi < lzV := (vkab_bv64_slt_iff hzhiI hLzI).mp hc
        exact ⟨rfl, by dsimp only [slabS]; simp only [Or.inr h2l, ↓reduceIte]; rfl⟩
    ftactic =>
    rename_i hN1
    have hNo : ¬ (lzV < zLo ∨ zHi < lzV) := by
      have := vkab_bv64_slt_false hLzI hzloI hN1; have := vkab_bv64_slt_false hzhiI hLzI hc; omega
    apply wp_join_group (ts := [i64]) (P := fun (s3, ()) ml => m = ml ∧ s3 = BitVec.ofInt 64 slabS)
    · rintro _Js3 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
    · intro _Js3 _hJs3
      sym =>
      fsteps_nogrp
      · ftactic =>
          have he1 : lzV = zLo := (vkab_bv64_ofInt_eq_iff hLzI hzloI).mp hc
          exact ⟨rfl, by dsimp only [slabS]; simp only [hNo, Or.inl he1, ↓reduceIte]; rfl⟩
      · ftactic =>
          have he2 : lzV = zHi := (vkab_bv64_ofInt_eq_iff hLzI hzhiI).mp hc
          exact ⟨rfl, by dsimp only [slabS]; simp only [hNo, Or.inr he2, ↓reduceIte]; rfl⟩
      ftactic =>
      rename_i hNe1
      have hNe : ¬ (lzV = zLo ∨ lzV = zHi) := fun h => by
        rcases h with h | h
        · exact hNe1 ((vkab_bv64_ofInt_eq_iff hLzI hzloI).mpr h)
        · exact hc ((vkab_bv64_ofInt_eq_iff hLzI hzhiI).mpr h)
      exact ⟨rfl, by dsimp only [slabS]; simp only [hNo, hNe, ↓reduceIte]; rfl⟩

private theorem vkab_csg_comp_ok {surfs : List VkabSurfModel} {pt : VkabPt3Model}
    {acc : List Int} {nd : VkabCsgNodeModel} {i : Nat}
    (hLen : acc.length = i) (hL : nd.leftIdx < i) (hOp : nd.op = vkabCsgComp) :
    VkabCsgNodeValid surfs.length i nd ∧
    vkabEvalCsgNodeStep surfs pt acc nd = -(acc[nd.leftIdx]'(by omega)) := by
  unfold VkabCsgNodeValid vkabEvalCsgNodeStep
  simp only [hOp, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
    show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, or_self, ↓reduceIte]
  rw [vkab_csg_getD_eq (by omega : nd.leftIdx < acc.length)]; exact ⟨hL, rfl⟩

private theorem vkab_csg_bad_binop {ns i : Nat} {nd : VkabCsgNodeModel}
    (hOp : nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3) (hBad : i ≤ nd.leftIdx ∨ i ≤ nd.rightIdx) :
    ¬ VkabCsgNodeValid ns i nd := by
  unfold VkabCsgNodeValid
  have hNe0 : nd.op ≠ 0 := by omega
  simp only [hNe0, hOp, ↓reduceIte]; omega

private theorem vkab_csg_bad_comp {ns i : Nat} {nd : VkabCsgNodeModel}
    (hOp : nd.op = 4) (hBad : i ≤ nd.leftIdx) : ¬ VkabCsgNodeValid ns i nd := by
  unfold VkabCsgNodeValid
  simp only [hOp, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
    show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, or_self, ↓reduceIte]; omega

private theorem vkab_csg_leaf_slab_facts {sol : VkabSolidDescModel} {pt : VkabPt3Model}
    {i : Nat} {hiLt : i < sol.nodes.length}
    (hOp0 : (sol.nodes[i]'hiLt).op = vkabCsgLeaf)
    (hlLt : (sol.nodes[i]'hiLt).leftIdx < sol.surfs.length)
    (hrLe : (sol.nodes[i]'hiLt).rightIdx ≤ 1)
    (hsl1 : (sol.nodes[i]'hiLt).hasSlab = 1)
    (hzloI : vkabInI64 (sol.nodes[i]'hiLt).zLo) (hzhiI : vkabInI64 (sol.nodes[i]'hiLt).zHi)
    (hzLt : (sol.nodes[i]'hiLt).zLo < (sol.nodes[i]'hiLt).zHi)
    (hSv : VkabSurfValid (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt))
    (hPx : vkabInCoord pt.x) (hPy : vkabInCoord pt.y) (hPz : vkabInCoord pt.z) (acc : List Int) :
    let nd := sol.nodes[i]'hiLt
    let s := sol.surfs[nd.leftIdx]'hlLt
    let lzV : Int := (pt.x - s.cx) * s.wx + (pt.y - s.cy) * s.wy + (pt.z - s.cz) * s.wz
    let baseV := vkabSurfEvalSign s pt.x pt.y pt.z nd.rightIdx
    let slabS : Int :=
      if lzV < nd.zLo ∨ nd.zHi < lzV then 1
      else if lzV = nd.zLo ∨ lzV = nd.zHi then 0 else -1
    vkabInI64 lzV ∧ vkabInI64 baseV ∧ vkabInI64 slabS ∧
    ((BitVec.ofInt 64 pt.x - BitVec.ofInt 64 s.cx) * BitVec.ofInt 64 s.wx +
     (BitVec.ofInt 64 pt.y - BitVec.ofInt 64 s.cy) * BitVec.ofInt 64 s.wy +
     (BitVec.ofInt 64 pt.z - BitVec.ofInt 64 s.cz) * BitVec.ofInt 64 s.wz =
     BitVec.ofInt 64 lzV) ∧
    vkabEvalCsgNodeStep sol.surfs pt acc nd = (if baseV < slabS then slabS else baseV) ∧
    VkabCsgNodeValid sol.surfs.length i nd ∧
    (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default)) := by
  dsimp only
  have hLzB := (vkab_surf_local_bounds hSv hPx hPy hPz).2.2
  refine ⟨by unfold vkabInI64; omega,
    vkab_csg_range_inI64 (vkab_csg_leaf_sign_range _ pt.x pt.y pt.z _),
    by unfold vkabInI64; split <;> (try split) <;> omega,
    by simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add],
    ?_, ?_, fun _ => by rw [vkab_csg_surf_getD_eq hlLt]; exact hSv⟩
  · unfold vkabEvalCsgNodeStep
    simp only [hOp0, hsl1, ↓reduceIte, vkab_csg_surf_getD_eq hlLt]; rfl
  · unfold VkabCsgNodeValid; simp only [hOp0, hsl1, ↓reduceIte]
    exact ⟨hlLt, hrLe, by omega, fun _ => ⟨hzloI, hzhiI, hzLt⟩⟩

private theorem vkab_csg_unpack_slots {scrPtr outPtr : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkabWord64Slots scrPtr n ⋆ VkabWord64Slots outPtr 1 ⋆ R) m) :
    ∃ mR, R mR ∧ (VkabWord64Slots scrPtr n ⋆ VkabWord64Slots outPtr 1 ⋆ Eq mR) m := by
  obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hm :
    ((VkabWord64Slots scrPtr n ⋆ VkabWord64Slots outPtr 1) ⋆ R) m)
  exact ⟨mR, hRm, by have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1⟩

private theorem vkab_csg_node_loads {nPtr : BitVec 64} {nodes : List VkabCsgNodeModel}
    {i : BitVec 64} {P : Mem 64 → Prop} {mR ml : Mem 64} (hiLt : i.toNat < nodes.length)
    (hNA : ∀ (k : Nat) (hk : k < nodes.length),
      VkabCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * k)) (nodes[k]'hk) mR)
    (hm : (P ⋆ Eq mR) ml) :
    let nd := nodes[i.toNat]'hiLt
    let p := nPtr + i * 64#64
    nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
    vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi ∧
    loadVal ml i64 p = some (BitVec.ofNat 64 nd.op) ∧
    loadVal ml i64 (p + 8#64) = some (BitVec.ofNat 64 nd.leftIdx) ∧
    loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 nd.rightIdx) ∧
    loadVal ml i64 (p + 24#64) = some (BitVec.ofNat 64 nd.hasSlab) ∧
    loadVal ml i64 (p + 32#64) = some (BitVec.ofInt 64 nd.zLo) ∧
    loadVal ml i64 (p + 40#64) = some (BitVec.ofInt 64 nd.zHi) := by
  have hEq : (Eq mR ⋆ P) ml := by fperm hm
  obtain ⟨h1, h2, h3, h4, h5, h6, l1, l2, l3, l4, l5, l6⟩ := hNA i.toNat hiLt
  have hOff := vkab_bv64_mul_off nPtr i 64
  have r1 := loadVal_frame hEq l1; have r2 := loadVal_frame hEq l2
  have r3 := loadVal_frame hEq l3; have r4 := loadVal_frame hEq l4
  have r5 := loadVal_frame hEq l5; have r6 := loadVal_frame hEq l6
  rw [← hOff] at r1 r2 r3 r4 r5 r6
  exact ⟨h1, h2, h3, h4, h5, h6, r1, r2, r3, r4, r5, r6⟩

/-- 9. `brep_vkab_classify_point_csg`: exact non-recursive bottom-up CSG DAG classifier. -/
public theorem vkab_classify_point_csg_wp (Γ : Env)
    (hSign : Γ.Has "brep_vkab_eval_surf_sign" vkabEvalSurfSignSpec) :
    ∀ xs m Q X, vkabClassifyPointCsgSpec xs m Q X →
      Func.wp Γ brep_vkab_classify_point_csg.body xs m Q X := by
  dsimp [brep_vkab_classify_point_csg, vkabClassifyPointCsgSpec]
  rintro ⟨solPtr, ptPtr, scrPtr, scrCap, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSolNe, hPtNe, hScrNe, hOutNe, sol, pt, R, hSolRo0, hPtRo0, hRro, hSlots, hQ⟩)
  · unfold Func.wp brep_vkab_classify_point_csg_body
    rcases hNull with rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  dsimp only at hSolNe hPtNe hScrNe hOutNe hSolRo0 hPtRo0 hRro hSlots
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
      (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
        sol.nodes.length ≤ scrCap.toNat → rc = 1#64 ∧
        (VkabWord64Slots scrPtr sol.nodes.length ⋆
         cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') →
      (sol.nodes.length > scrCap.toNat ∧ 0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
        0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes → rc = 5#64 ∧ m' = m) →
      (rc = 1#64 → VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧
        vkabInCoord pt.z ∧ sol.nodes.length ≤ scrCap.toNat ∧
        (VkabWord64Slots scrPtr sol.nodes.length ⋆
         cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkabHold (∀ m' : Mem 64,
      ¬ (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
         sol.nodes.length ≤ scrCap.toNat) →
      ¬ (sol.nodes.length > scrCap.toNat ∧ 0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
         0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes) → Q (3#64, ()) m') :=
    ⟨fun m' hN1 hN2 => hHold.val 3#64 m' (Or.inr (Or.inl rfl))
      (fun h => absurd h hN1) (fun h => absurd h hN2) (fun h => by cases h)⟩
  rcases hSolRo0 with ⟨sPtr0, nPtr0, hsNe0, hnNe0, hsL, hnL, lsP0, lns0, lnP0, lnn0, hSA0, hNA0⟩
  clear hSA0 hNA0; rcases hPtRo0 with ⟨hpxI, hpyI, hpzI, lpx, lpy, lpz⟩
  have hnsN : (BitVec.ofNat 64 sol.surfs.length).toNat = sol.surfs.length :=
    vkab_bv64_ofNat_toNat (by omega)
  have hnnN : (BitVec.ofNat 64 sol.nodes.length).toNat = sol.nodes.length :=
    vkab_bv64_ofNat_toNat (by omega)
  unfold Func.wp brep_vkab_classify_point_csg_body
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lns0
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lnn0
  fsteps_nogrp
  · ftactic =>
      have h0 : sol.surfs.length = 0 := by
        have := congrArg BitVec.toNat hc; rw [hnsN] at this; exact this
      exact hF3.val m (fun h => by have := h.1.1; omega) (fun h => by omega)
  · ftactic =>
      have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
      rw [vkab_csg_mod64 (by omega), h16k] at hc
      exact hF3.val m (fun h => by have := h.1.2.1; unfold vkabMaxCount at this; omega)
        (fun h => by omega)
  · ftactic =>
      have h0 : sol.nodes.length = 0 := by
        have := congrArg BitVec.toNat hc; rw [hnnN] at this; exact this
      exact hF3.val m (fun h => by have := h.1.2.2.1; omega) (fun h => by omega)
  · ftactic =>
      have h256 : (256 : BitVec 64).toNat = 256 := rfl
      rw [vkab_csg_mod64 (by omega), h256] at hc
      exact hF3.val m (fun h => by have := h.1.2.2.2.1; unfold vkabMaxNodes at this; omega)
        (fun h => by omega)
  ftactic =>
  rename_i hcS0 hcP0 hcSc0 hcO0 hNsNe0 hNsLe0 hNnNe0
  have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
  have h256 : (256 : BitVec 64).toNat = 256 := rfl
  rw [vkab_csg_mod64 (by omega), h16k] at hNsLe0; rw [vkab_csg_mod64 (by omega), h256] at hc
  have hNsPos : 0 < sol.surfs.length := Nat.pos_of_ne_zero fun h0 => hNsNe0 (by rw [h0]; rfl)
  have hNsLe : sol.surfs.length ≤ vkabMaxCount := by unfold vkabMaxCount; omega
  have hNnPos : 0 < sol.nodes.length := Nat.pos_of_ne_zero fun h0 => hNnNe0 (by rw [h0]; rfl)
  have hNnLe : sol.nodes.length ≤ vkabMaxNodes := by unfold vkabMaxNodes; omega
  clear hcS0 hcP0 hcSc0 hcO0 hNsNe0 hNsLe0 hNnNe0 hc h16k h256 hSolNe hPtNe hScrNe hOutNe
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lsP0
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lnP0
  fsteps_nogrp
  · ftactic => exact hHold.val 5#64 m (Or.inr (Or.inr rfl)) (fun h => by omega)
                 (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
  ftactic =>
  rename_i hcSp0 hcNp0; have hCapLe : sol.nodes.length ≤ scrCap.toNat := by omega
  obtain ⟨mR, hRm, hMem⟩ := vkab_csg_unpack_slots (hSlots hCapLe)
  rcases (hRro mR hRm).1 with ⟨sPtr, nPtr, hS1, hN1, hSL1, hNL1, lsPR, lnsR, lnPR, lnnR,
    ⟨hSA1, hSA⟩, hNA⟩
  clear hS1 hN1 hSL1 hNL1 lnsR lnnR hSA1 hcSp0 hcNp0 hc hSlots hRro
    lsP0 lnP0 lns0 lnn0 hsNe0 hnNe0 sPtr0 nPtr0
  have hEqR0 : (Eq mR ⋆
      (VkabWord64Slots scrPtr sol.nodes.length ⋆ VkabWord64Slots outPtr 1)) m := by fperm hMem
  have lsP := loadVal_frame hEqR0 lsPR; have lnP := loadVal_frame hEqR0 lnPR; clear hEqR0 lsPR lnPR
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lpx
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lpy
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lpz
  fsteps_nogrp
  · ftactic =>
      exact hF3.val m (fun h => by
        have := vkab_bv64_shift_fail hpxI (B := 16384) (by decide) hc
        have := h.2.1; unfold vkabInCoord vkabCoordBound at this; omega) (fun h => by omega)
  · ftactic =>
      exact hF3.val m (fun h => by
        have := vkab_bv64_shift_fail hpyI (B := 16384) (by decide) hc
        have := h.2.2.1; unfold vkabInCoord vkabCoordBound at this; omega) (fun h => by omega)
  · ftactic =>
      exact hF3.val m (fun h => by
        have := vkab_bv64_shift_fail hpzI (B := 16384) (by decide) hc
        have := h.2.2.2.1; unfold vkabInCoord vkabCoordBound at this; omega) (fun h => by omega)
  ftactic =>
  rename_i hpxOk hpyOk
  have hPx : vkabInCoord pt.x := vkab_bv64_shift_ok hpxI (B := 16384) (by decide) hpxOk
  have hPy : vkabInCoord pt.y := vkab_bv64_shift_ok hpyI (B := 16384) (by decide) hpyOk
  have hPz : vkabInCoord pt.z := vkab_bv64_shift_ok hpzI (B := 16384) (by decide) hc
  have hF3' : VkabHold (∀ m' : Mem 64, ¬ VkabSolidDescValid sol → Q (3#64, ()) m') :=
    ⟨fun m' hNv => hF3.val m' (fun h => hNv h.1) (fun h => by omega)⟩
  clear hF3 hpxOk hpyOk hc lpx lpy lpz hsL hnL hnsN hnnN
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lsP
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lnP
  fsteps_nogrp; ftactic =>
  clear lsP lnP
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sol.nodes.length ∧
      let acc := vkabEvalCsgAux sol.surfs pt (sol.nodes.take i.toNat) []
      (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆
       VkabWord64Slots (scrPtr + BitVec.ofNat 64 (8 * i.toNat)) (sol.nodes.length - i.toNat) ⋆
       VkabWord64Slots outPtr 1 ⋆ Eq mR) ml ∧
      (∀ (j : Nat) (hj : j < i.toNat) (hjN : j < sol.nodes.length),
        let nd := sol.nodes[j]'hjN
        VkabCsgNodeValid sol.surfs.length j nd ∧
        (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default))))
    (μ := fun (i, ()) => sol.nodes.length - i.toNat)
  · fjump
    refine ⟨Nat.zero_le _, ?_, fun _ hj _ => by simp at hj⟩
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    simp only [h0N, List.take_zero, vkabEvalCsgAux, List.map_nil,
      array64, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMem
  · rename_i i ml ih hiLe hMemL hPrev
    sym =>
    fsteps_nogrp
    · ftactic =>
      have hiLt : i.toNat < sol.nodes.length := by omega
      have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
      let acc := vkabEvalCsgAux sol.surfs pt (sol.nodes.take i.toNat) []
      let nd := sol.nodes[i.toNat]'hiLt; let stepV := vkabEvalCsgNodeStep sol.surfs pt acc nd
      have hAccLen : acc.length = i.toNat := by
        dsimp only [acc]; rw [vkab_eval_csg_aux_len, List.length_nil, Nat.zero_add,
          List.length_take_of_le (by omega)]
      have hAccRng : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1 :=
        vkab_eval_csg_aux_range _ _ _ [] (fun _ h => by cases h)
      obtain ⟨hop64, hl64, hr64, hsl64, hzloI, hzhiI, lop, ll, lr, lsl, lzlo, lzhi⟩ :=
        vkab_csg_node_loads hiLt hNA (fperm% hMemL)
      have hopN := vkab_bv64_ofNat_toNat hop64; have hlN := vkab_bv64_ofNat_toNat hl64
      have hrN := vkab_bv64_ofNat_toNat hr64; have hslN := vkab_bv64_ofNat_toNat hsl64
      have hOpEq : ∀ k : Nat, k < 2 ^ 64 →
          (BitVec.ofNat 64 nd.op = BitVec.ofNat 64 k ↔ nd.op = k) := fun k hk =>
        ⟨fun h => by have := congrArg BitVec.toNat h
                     rw [hopN, vkab_bv64_ofNat_toNat hk] at this; exact this, fun h => by rw [h]⟩
      have hLoadAcc : ∀ (idx : Nat) (hIdx : idx < i.toNat),
          loadVal ml i64 (scrPtr + BitVec.ofNat 64 idx * 8) =
            some (BitVec.ofInt 64 (acc[idx]'(by omega))) := fun idx hIdx => by
        have hlt : idx < (acc.map (BitVec.ofInt 64)).length := by rw [List.length_map]; omega
        have l := vkab_array64_load hlt (fperm% hMemL :
          (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆ _) ml)
        rw [List.getElem_map] at l
        have ha := vkab_bv64_mul_off scrPtr (BitVec.ofNat 64 idx) 8
        rw [vkab_bv64_ofNat_toNat (by omega)] at ha
        change loadVal ml i64 (scrPtr + BitVec.ofNat 64 idx * 8#64) = _; rw [ha]; exact l
      sym =>
      fsteps_nogrp; ftactic => apply vkab_wp_load64 lop
      fsteps_nogrp; ftactic => apply vkab_wp_load64 ll
      fsteps_nogrp; ftactic => apply vkab_wp_load64 lr
      fsteps_nogrp; ftactic =>
      clear lop ll lr
      let Pnd : Tup Val [i64] → Mem 64 → Prop := fun (res, ()) ml' =>
        ml = ml' ∧ res = BitVec.ofInt 64 stepV ∧
        VkabCsgNodeValid sol.surfs.length i.toNat nd ∧
        (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default))
      apply wp_join_group (ts := [i64]) (P := Pnd)
      · rintro _Jr ⟨res, ⟨⟩⟩ _ ⟨rfl, rfl, hNdV, hLeafS⟩
        have hRem : sol.nodes.length - i.toNat = (sol.nodes.length - (i.toNat + 1)) + 1 := by omega
        rw [hRem] at hMemL
        have hMapL : (acc.map (BitVec.ofInt 64)).length = i.toNat := by
          rw [List.length_map, hAccLen]
        have hPre : (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆
            VkabWord64Slots (scrPtr + BitVec.ofNat 64 (8 * (acc.map (BitVec.ofInt 64)).length))
              ((sol.nodes.length - (i.toNat + 1)) + 1) ⋆
            (VkabWord64Slots outPtr 1 ⋆ Eq mR)) ml := by rw [hMapL]; fperm hMemL
        obtain ⟨stOk, hPost⟩ := vkab_word64Slots_store_at (BitVec.ofInt 64 stepV) hPre
        rw [hMapL] at stOk hPost
        have hSaddr := vkab_bv64_mul_off scrPtr i 8; rw [← hSaddr] at stOk hPost
        sym =>
        fsteps_nogrp; ftactic => apply vkab_wp_store64 stOk
        fsteps_nogrp
        · ftactic => omega
        · ftactic =>
          refine ⟨by omega, ?_, fun j hj hjN => ?_⟩
          · rw [hi1, vkab_eval_csg_take_succ _ _ _ _ hiLt, List.map_append, List.map_singleton]
            dsimp only [acc, stepV, nd] at hPost; fperm hPost
          · by_cases hji : j = i.toNat
            · subst hji; exact ⟨hNdV, hLeafS⟩
            · exact hPrev j (by omega) hjN
      · intro _Jr _hJr
        have hBadNd : VkabHold (¬ VkabCsgNodeValid sol.surfs.length i.toNat nd → Q (3#64, ()) ml) :=
          ⟨fun hN => hF3'.val ml fun h => hN (h.2.2.2.2 i.toNat hiLt).1⟩
        clear hMem hPrev ih hHold hCapLe hRm hNA
        sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i h0; have hOp0 : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp h0
            rw [vkab_csg_mod64 (by omega), vkab_csg_mod64 hl64] at hc
            exact hBadNd.val (by simp [VkabCsgNodeValid, hOp0]; dsimp only [nd]; omega)
        · ftactic =>
            rename_i h0 _; have hOp0 : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp h0
            have h1 : (1 : BitVec 64).toNat = 1 := rfl; rw [vkab_csg_mod64 hr64, h1] at hc
            exact hBadNd.val (by simp [VkabCsgNodeValid, hOp0]; dsimp only [nd]; omega)
        · ftactic =>
            rename_i h0 hlLt0; have hOp0 : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp h0
            have h1 : (1 : BitVec 64).toNat = 1 := rfl
            rw [vkab_csg_mod64 (by omega), vkab_csg_mod64 hl64] at hlLt0
            rw [vkab_csg_mod64 hr64, h1] at hc
            have hlLt : nd.leftIdx < sol.surfs.length := by dsimp only [nd]; omega
            have hrLe : nd.rightIdx ≤ 1 := by dsimp only [nd]; omega
            obtain ⟨hSptrNe, hSroR⟩ := hSA nd.leftIdx hlLt
            have hSro := vkab_surfRoAt_of_eq (fperm% hMemL : (_ ⋆ Eq mR) ml) hSroR
            have hSaddr := vkab_bv64_mul_off sPtr (BitVec.ofNat 64 nd.leftIdx) 128
            rw [hlN] at hSaddr; rw [← hSaddr] at hSro hSptrNe
            clear h0 hlLt0 hc hLoadAcc hAccRng hAccLen hSA hMemL hSaddr hSroR
            apply wp_call_of_spec; apply hSign; dsimp only [vals, Arg.val, vkabEvalSurfSignSpec]
            refine Or.inr ⟨hSptrNe, sol.surfs[nd.leftIdx]'hlLt, hSro, fun r hOkR hErrR => ?_⟩
            rw [vkab_bv64_ofInt_toInt hpxI, vkab_bv64_ofInt_toInt hpyI,
              vkab_bv64_ofInt_toInt hpzI, hrN] at hOkR hErrR
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hNv : ¬ VkabSurfValid (sol.surfs[nd.leftIdx]'hlLt) := fun hv => by
                  have hrE := hOkR ⟨hrLe, hv, hPx, hPy, hPz⟩; rw [hrE] at hc
                  have hRg := vkab_csg_leaf_sign_range (sol.surfs[nd.leftIdx]'hlLt)
                    pt.x pt.y pt.z nd.rightIdx
                  have := congrArg BitVec.toInt hc
                  rw [vkab_bv64_ofInt_toInt (vkab_csg_range_inI64 hRg)] at this
                  have h2i : (2 : BitVec 64).toInt = 2 := rfl; rw [h2i] at this; omega
                exact hF3'.val ml fun h => hNv (by
                  have h2 := (h.2.2.2.2 i.toNat hiLt).2 hOp0
                  rw [vkab_csg_surf_getD_eq hlLt] at h2; exact h2)
            ftactic =>
            have hSv : VkabSurfValid (sol.surfs[nd.leftIdx]'hlLt) :=
              Classical.byContradiction fun hNv => hc (hErrR fun h => hNv h.2.1)
            have hrEq := hOkR ⟨hrLe, hSv, hPx, hPy, hPz⟩; subst hrEq
            clear hOkR hErrR hc hSptrNe hF3'
            apply wp_join_group (ts := [i64]) (P := Pnd)
            · rintro _Jsl ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
            · intro _Jsl _hJsl
              sym =>
              fsteps_nogrp; ftactic => apply vkab_wp_load64 lsl
              fsteps_nogrp
              · ftactic =>
                  have hslNe : nd.hasSlab ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                  sym =>
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lsl
                  fsteps_nogrp
                  · ftactic =>
                      have h1b : (1 : BitVec 64).toNat = 1 := rfl
                      rw [vkab_csg_mod64 hsl64, h1b] at hc
                      exact hBadNd.val (by simp [VkabCsgNodeValid, hOp0]; dsimp only [nd]; omega)
                  ftactic =>
                  have h1b : (1 : BitVec 64).toNat = 1 := rfl; rw [vkab_csg_mod64 hsl64, h1b] at hc
                  have hsl1 : nd.hasSlab = 1 := by dsimp only [nd] at hslNe ⊢; omega
                  sym =>
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lzlo
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lzhi
                  fsteps_nogrp
                  · ftactic =>
                      have hGe : nd.zHi ≤ nd.zLo := (vkab_bv64_sle_iff hzhiI hzloI).mp hc
                      exact hBadNd.val fun h1v => by
                        unfold VkabCsgNodeValid at h1v; simp only [hOp0, ↓reduceIte] at h1v
                        have := h1v.2.2.2 hsl1; omega
                  ftactic =>
                  have hzLt : nd.zLo < nd.zHi := by
                    have : ¬ nd.zHi ≤ nd.zLo := fun h => by
                      rw [(vkab_bv64_sle_iff hzhiI hzloI).mpr h] at hc; cases hc
                    omega
                  rcases hSro with ⟨_, _, _, _, lcx, lcy, lcz, _, _, _, _, _, _,
                    lwx, lwy, lwz, _, _⟩
                  obtain ⟨hLzI, hBaseI, hSlabI, hLzEq, hStV, hNdOk, hLsOk⟩ :=
                    vkab_csg_leaf_slab_facts hOp0 hlLt hrLe hsl1 hzloI hzhiI hzLt hSv
                      hPx hPy hPz acc
                  sym =>
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcx
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lwx
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcy
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lwy
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lcz
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 lwz
                  fsteps_nogrp; ftactic =>
                  rw [hLzEq]; apply vkab_csg_slab_if_wp hLzI hzloI hzhiI
                  apply vkab_csg_sgt_select_wp hSlabI hBaseI; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by dsimp only [stepV]; rw [hStV], hNdOk, hLsOk⟩
              · ftactic =>
                  have hsl0 : nd.hasSlab = 0 := by
                    have := congrArg BitVec.toNat hc; rw [hslN] at this; exact this
                  refine ⟨rfl, ?_, ?_, fun _ => by rw [vkab_csg_surf_getD_eq hlLt]; exact hSv⟩
                  · dsimp only [stepV]; unfold vkabEvalCsgNodeStep
                    simp only [hOp0, hsl0, ↓reduceIte, vkab_csg_surf_getD_eq hlLt]; rfl
                  · unfold VkabCsgNodeValid; simp only [hOp0, hsl0, ↓reduceIte]
                    exact ⟨hlLt, hrLe, by omega, fun h => by omega⟩
        · ftactic =>
            have hN0 : nd.op ≠ vkabCsgLeaf := fun h => hc ((hOpEq 0 (by decide)).mpr h)
            clear hSA hMemL hSign lsl lzlo lzhi hzloI hzhiI hsl64 hslN hpxI hpyI hpzI hPx hPy hPz
              hF3' hc
            apply wp_join_group (ts := [i64]) (P := Pnd)
            · rintro _Je ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
            · intro _Je _hJe
              sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i h1; rw [vkab_csg_mod64 hl64] at hc
                  exact hBadNd.val (vkab_csg_bad_binop (Or.inl ((hOpEq 1 (by decide)).mp h1))
                    (Or.inl (by dsimp only [nd]; omega)))
              · ftactic =>
                  rename_i h1 _; rw [vkab_csg_mod64 hr64] at hc
                  exact hBadNd.val (vkab_csg_bad_binop (Or.inl ((hOpEq 1 (by decide)).mp h1))
                    (Or.inr (by dsimp only [nd]; omega)))
              · ftactic =>
                  rename_i h1 hlOk; rw [vkab_csg_mod64 hl64] at hlOk; rw [vkab_csg_mod64 hr64] at hc
                  have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                  have hrI : nd.rightIdx < i.toNat := by dsimp only [nd]; omega
                  obtain ⟨hNdOk, hStV⟩ := (vkab_csg_binop_ok (surfs := sol.surfs) (pt := pt)
                    hAccLen hlI hrI).1 ((hOpEq 1 (by decide)).mp h1)
                  have hSaI := vkab_csg_range_inI64
                    (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hlI)))
                  have hSbI := vkab_csg_range_inI64
                    (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hrI)))
                  sym =>
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 (hLoadAcc nd.leftIdx hlI)
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 (hLoadAcc nd.rightIdx hrI)
                  fsteps_nogrp; ftactic =>
                  apply vkab_csg_slt_select_wp hSbI hSaI; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by dsimp only [stepV]; rw [hStV], hNdOk, fun h => absurd h hN0⟩
              · ftactic =>
                  have hN1 : nd.op ≠ vkabCsgUnion := fun h => hc ((hOpEq 1 (by decide)).mpr h)
                  clear hc
                  apply wp_join_group (ts := [i64]) (P := Pnd)
                  · rintro _Je2 ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
                  · intro _Je2 _hJe2
                    sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i h2; rw [vkab_csg_mod64 hl64] at hc
                        exact hBadNd.val (vkab_csg_bad_binop
                          (Or.inr (Or.inl ((hOpEq 2 (by decide)).mp h2)))
                          (Or.inl (by dsimp only [nd]; omega)))
                    · ftactic =>
                        rename_i h2 _; rw [vkab_csg_mod64 hr64] at hc
                        exact hBadNd.val (vkab_csg_bad_binop
                          (Or.inr (Or.inl ((hOpEq 2 (by decide)).mp h2)))
                          (Or.inr (by dsimp only [nd]; omega)))
                    · ftactic =>
                        rename_i h2 hlOk; rw [vkab_csg_mod64 hl64] at hlOk
                        rw [vkab_csg_mod64 hr64] at hc
                        have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                        have hrI : nd.rightIdx < i.toNat := by dsimp only [nd]; omega
                        obtain ⟨hNdOk, hStV⟩ := (vkab_csg_binop_ok (surfs := sol.surfs) (pt := pt)
                          hAccLen hlI hrI).2.1 ((hOpEq 2 (by decide)).mp h2)
                        have hSaI := vkab_csg_range_inI64
                          (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hlI)))
                        have hSbI := vkab_csg_range_inI64
                          (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hrI)))
                        sym =>
                        fsteps_nogrp
                        ftactic => apply vkab_wp_load64 (hLoadAcc nd.leftIdx hlI)
                        fsteps_nogrp; ftactic => apply vkab_wp_load64 (hLoadAcc nd.rightIdx hrI)
                        fsteps_nogrp; ftactic =>
                        apply vkab_csg_sgt_select_wp hSbI hSaI; sym => fsteps_nogrp; ftactic =>
                        exact ⟨rfl, by dsimp only [stepV]; rw [hStV], hNdOk, fun h => absurd h hN0⟩
                    · ftactic =>
                        have hN2 : nd.op ≠ vkabCsgInter := fun h => hc ((hOpEq 2 (by decide)).mpr h)
                        clear hc
                        apply wp_join_group (ts := [i64]) (P := Pnd)
                        · rintro _Je3 ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
                        · intro _Je3 _hJe3
                          sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i h3; rw [vkab_csg_mod64 hl64] at hc
                              exact hBadNd.val (vkab_csg_bad_binop
                                (Or.inr (Or.inr ((hOpEq 3 (by decide)).mp h3)))
                                (Or.inl (by dsimp only [nd]; omega)))
                          · ftactic =>
                              rename_i h3 _; rw [vkab_csg_mod64 hr64] at hc
                              exact hBadNd.val (vkab_csg_bad_binop
                                (Or.inr (Or.inr ((hOpEq 3 (by decide)).mp h3)))
                                (Or.inr (by dsimp only [nd]; omega)))
                          · ftactic =>
                              rename_i h3 hlOk; rw [vkab_csg_mod64 hl64] at hlOk
                              rw [vkab_csg_mod64 hr64] at hc
                              have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                              have hrI : nd.rightIdx < i.toNat := by dsimp only [nd]; omega
                              obtain ⟨hNdOk, hStV⟩ := (vkab_csg_binop_ok (surfs := sol.surfs)
                                (pt := pt) hAccLen hlI hrI).2.2 ((hOpEq 3 (by decide)).mp h3)
                              have hSaI := vkab_csg_range_inI64
                                (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hlI)))
                              have hSbR := hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hrI))
                              have hNSbI :
                                  vkabInI64 (-(acc[nd.rightIdx]'(by rw [hAccLen]; exact hrI))) :=
                                by unfold vkabInI64; omega
                              sym =>
                              fsteps_nogrp
                              ftactic => apply vkab_wp_load64 (hLoadAcc nd.leftIdx hlI)
                              fsteps_nogrp
                              ftactic => apply vkab_wp_load64 (hLoadAcc nd.rightIdx hrI)
                              fsteps_nogrp; ftactic =>
                              rw [vkab_bv64_neg_ofInt]
                              apply vkab_csg_sgt_select_wp hNSbI hSaI
                              sym => fsteps_nogrp; ftactic =>
                              exact ⟨rfl, by dsimp only [stepV]; rw [hStV],
                                hNdOk, fun h => absurd h hN0⟩
                          · ftactic =>
                              rename_i _ h4; rw [vkab_csg_mod64 hl64] at hc
                              exact hBadNd.val (vkab_csg_bad_comp ((hOpEq 4 (by decide)).mp h4)
                                (by dsimp only [nd]; omega))
                          · ftactic =>
                              rename_i _ h4; rw [vkab_csg_mod64 hl64] at hc
                              have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                              obtain ⟨hNdOk, hStV⟩ := vkab_csg_comp_ok (surfs := sol.surfs)
                                (pt := pt) hAccLen hlI ((hOpEq 4 (by decide)).mp h4)
                              sym =>
                              fsteps_nogrp
                              ftactic => apply vkab_wp_load64 (hLoadAcc nd.leftIdx hlI)
                              fsteps_nogrp; ftactic =>
                              rw [vkab_bv64_neg_ofInt]
                              exact ⟨rfl, by dsimp only [stepV]; rw [hStV],
                                hNdOk, fun h => absurd h hN0⟩
                          · ftactic =>
                              rename_i h3
                              have hN3 : nd.op ≠ vkabCsgDiff :=
                                fun h => h3 ((hOpEq 3 (by decide)).mpr h)
                              have hN4 : nd.op ≠ vkabCsgComp :=
                                fun h => hc ((hOpEq 4 (by decide)).mpr h)
                              exact hBadNd.val (by
                                unfold VkabCsgNodeValid
                                simp only [hN0, hN1, hN2, hN3, hN4, ↓reduceIte]; exact id)
    · ftactic =>
      have hiEq : i.toNat = sol.nodes.length := by omega
      rw [hiEq, List.take_length, Nat.sub_self] at hMemL
      have hMemL' : (array64 scrPtr ((vkabEvalCsgAux sol.surfs pt sol.nodes []).map
            (BitVec.ofInt 64)) ⋆ VkabWord64Slots outPtr 1 ⋆ Eq mR) ml := by
        change (array64 scrPtr _ ⋆ emp ⋆ VkabWord64Slots outPtr 1 ⋆ Eq mR) ml at hMemL
        fperm hMemL
      exact vkab_csg_finish_wp hNnPos hNnLe
        ⟨hNsPos, hNsLe, hNnPos, hNnLe, fun j hj => hPrev j (by omega) hj⟩
        hPx hPy hPz hCapLe hRm hMemL' hHold

#assert_std3 vkab_classify_point_csg_wp

/-! ## 4. Function `10`: `brep_vkab_ray_classify_point_wp` -/

private theorem vkab_rayOutSlot_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabRayOutSlot p ⋆ R) m) :
    (VkabGradOutSlot p ⋆ VkabI128Slot (p + 64#64) ⋆ VkabWord64Slots (p + 80#64) 2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, harr⟩, hR⟩ := sep_iff.mp hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hlen)
  have h1 : (array64 p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
      (array64 (p + 64#64) [w8, w9] ⋆ array64 (p + 80#64) [w10, w11])) m1 := by
    have ha1 := vkab_array64_append p [w0, w1, w2, w3, w4, w5, w6, w7] [w8, w9, w10, w11]
    have ha2 := vkab_array64_append (p + 64#64) [w8, w9] [w10, w11]
    have hp2 : p + 64#64 + BitVec.ofNat 64 (8 * ([w8, w9] : List (BitVec 64)).length) =
        p + 80#64 := by rw [BitVec.add_assoc]; rfl
    change array64 p ([w0, w1, w2, w3, w4, w5, w6, w7] ++ [w8, w9, w10, w11]) m1 at harr
    rw [ha1] at harr
    change (array64 p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
      array64 (p + 64#64) ([w8, w9] ++ [w10, w11])) m1 at harr
    rw [ha2, hp2] at harr; exact harr
  obtain ⟨ma, mb, hua, hdja, hGa, hbc⟩ := sep_iff.mp h1
  obtain ⟨mb1, mb2, hub, hdjb, hDb, hWb⟩ := sep_iff.mp hbc
  have hG : VkabGradOutSlot p ma := ⟨[w0, w1, w2, w3, w4, w5, w6, w7], rfl, hGa⟩
  have hD : VkabI128Slot (p + 64#64) mb1 := by
    simp only [array64] at hDb
    have h8 : p + 64#64 + (8 : BitVec 64) = p + 64#64 + 8#64 := rfl
    rw [h8] at hDb; exact ⟨w8, w9, by fperm hDb⟩
  have hW : VkabWord64Slots (p + 80#64) 2 mb2 := by
    have h0 : (array64 (p + 80#64) [w10, w11] ⋆ emp) mb2 := by fperm hWb
    have h1w := vkab_word64Slots_of_array64 h0; fperm h1w
  have hAll : (VkabGradOutSlot p ⋆
      (VkabI128Slot (p + 64#64) ⋆ VkabWord64Slots (p + 80#64) 2)) m1 :=
    sep_iff.mpr ⟨ma, mb, hua, hdja, hG, sep_iff.mpr ⟨mb1, mb2, hub, hdjb, hD, hW⟩⟩
  have hFin := sep_iff.mpr ⟨m1, m2, hu, hdj, hAll, hR⟩; fperm hFin

private theorem vkab_gradOutAt_to_slot {p : BitVec 64} {g : VkabGradOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabGradOutAt p g ⋆ R) m) :
    (VkabGradOutSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hg⟩, hR⟩ := sep_iff.mp hm
  have hg' : (VkabI128At p g.gx ⋆ (VkabI128At (p + 16#64) g.gy ⋆
      (VkabI128At (p + 32#64) g.gz ⋆ (cell64 (p + 48#64) (BitVec.ofInt 64 g.sign) ⋆
        cell64 (p + 56#64) (BitVec.ofNat 64 g.flags))))) m1 := by fperm hg
  obtain ⟨mx, myz, hux, hdjx, ⟨_, _, hgx⟩, hyz⟩ := sep_iff.mp hg'
  obtain ⟨my, mzs, huy, hdjy, ⟨_, _, hgy⟩, hzs⟩ := sep_iff.mp hyz
  obtain ⟨mz, msf, huz, hdjz, ⟨_, _, hgz⟩, hsf⟩ := sep_iff.mp hzs
  have hArr : array64 p
      [BitVec.ofNat 64 g.gx.lo, BitVec.ofInt 64 g.gx.hi, BitVec.ofNat 64 g.gy.lo,
       BitVec.ofInt 64 g.gy.hi, BitVec.ofNat 64 g.gz.lo, BitVec.ofInt 64 g.gz.hi,
       BitVec.ofInt 64 g.sign, BitVec.ofNat 64 g.flags] m1 := by
    simp only [array64]
    have h1 := sep_iff.mpr ⟨mx, myz, hux, hdjx, hgx,
      sep_iff.mpr ⟨my, mzs, huy, hdjy, hgy, sep_iff.mpr ⟨mz, msf, huz, hdjz, hgz, hsf⟩⟩⟩
    have hp0 : p + (8 : BitVec 64) = p + 8#64 := rfl
    have hp1 : p + 8#64 + (8 : BitVec 64) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hp2 : p + 16#64 + (8 : BitVec 64) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have hp3 : p + 24#64 + (8 : BitVec 64) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have hp4 : p + 32#64 + (8 : BitVec 64) = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    have hp5 : p + 40#64 + (8 : BitVec 64) = p + 48#64 := by rw [BitVec.add_assoc]; rfl
    have hp6 : p + 48#64 + (8 : BitVec 64) = p + 56#64 := by rw [BitVec.add_assoc]; rfl
    have hp7 : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have hp8 : p + 32#64 + 8#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6]; rw [hp7, hp8] at h1; fperm h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, rfl, hArr⟩, hR⟩

private theorem vkab_i128At_to_slot {p : BitVec 64} {x : VkabI128Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabI128At p x ⋆ R) m) :
    (VkabI128Slot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hx⟩, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofNat 64 x.lo, BitVec.ofInt 64 x.hi, hx⟩, hR⟩

private theorem vkab_ray_mul_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem vkab_ray_grad_tight {s : VkabSurfModel} {px py pz : Int}
    (hs : VkabSurfValid s) (hx : vkabInCoord px) (hy : vkabInCoord py) (hz : vkabInCoord pz) :
    let (gx, gy, gz) := vkabSurfGradVec s px py pz
    (-(2 ^ 105 : Int) ≤ gx ∧ gx ≤ 2 ^ 105) ∧
    (-(2 ^ 105 : Int) ≤ gy ∧ gy ≤ 2 ^ 105) ∧
    (-(2 ^ 105 : Int) ≤ gz ∧ gz ≤ 2 ^ 105) := by
  have hb := vkab_surf_local_bounds hs hx hy hz
  obtain ⟨_, _, _, _, _, _, _, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2, _⟩ := hs
  unfold vkabInCoord vkabCoordBound vkabInFrame vkabFrameScaleMaxI at *
  dsimp only [vkabSurfGradVec, vkabSurfLocalCoords] at hb ⊢
  obtain ⟨_, _, _, hlx, hly, hlz, hrho2, hlz2, hsr1, hsr2⟩ := hb
  have hW : ∀ glx gly glz : Int,
      (-2 ^ 90 ≤ glx ∧ glx ≤ 2 ^ 90) → (-2 ^ 90 ≤ gly ∧ gly ≤ 2 ^ 90) →
      (-2 ^ 90 ≤ glz ∧ glz ≤ 2 ^ 90) →
      (-(2 ^ 105 : Int) ≤ glx * s.ux + gly * s.vx + glz * s.wx ∧
        glx * s.ux + gly * s.vx + glz * s.wx ≤ 2 ^ 105) ∧
      (-(2 ^ 105 : Int) ≤ glx * s.uy + gly * s.vy + glz * s.wy ∧
        glx * s.uy + gly * s.vy + glz * s.wy ≤ 2 ^ 105) ∧
      (-(2 ^ 105 : Int) ≤ glx * s.uz + gly * s.vz + glz * s.wz ∧
        glx * s.uz + gly * s.vz + glz * s.wz ≤ 2 ^ 105) := fun glx gly glz h1 h2 h3 => by
    have := vkab_ray_mul_bound h1 hux; have := vkab_ray_mul_bound h2 hvx
    have := vkab_ray_mul_bound h3 hwx; have := vkab_ray_mul_bound h1 huy
    have := vkab_ray_mul_bound h2 hvy; have := vkab_ray_mul_bound h3 hwy
    have := vkab_ray_mul_bound h1 huz; have := vkab_ray_mul_bound h2 hvz
    have := vkab_ray_mul_bound h3 hwz
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  split
  · exact hW 0 0 1 (by omega) (by omega) (by omega)
  · split
    · exact hW _ _ 0 (by omega) (by omega) (by omega)
    · split
      · have hr2_2 := vkab_ray_mul_bound hr2 hr2; have hr1_2 := vkab_ray_mul_bound hr1 hr1
        have := vkab_ray_mul_bound hr2_2 hlx; have := vkab_ray_mul_bound hr2_2 hly
        have := vkab_ray_mul_bound hr1_2 hlz
        exact hW _ _ _ (by omega) (by omega) (by omega)
      · split
        · exact hW _ _ _ (by omega) (by omega) (by omega)
        · have hsr1_2 := vkab_ray_mul_bound hsr1 hsr1; have hsr2_2 := vkab_ray_mul_bound hsr2 hsr2
          have hqxy : -(2 ^ 60 : Int) ≤
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) -
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ∧
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) -
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ≤ 2 ^ 60 := by omega
          have hqz : -(2 ^ 60 : Int) ≤
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) +
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ∧
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
              ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
              ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
              ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) +
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ≤ 2 ^ 60 := by omega
          have := vkab_ray_mul_bound hlx hqxy; have := vkab_ray_mul_bound hly hqxy
          have := vkab_ray_mul_bound hlz hqz
          exact hW _ _ _ (by omega) (by omega) (by omega)

private theorem vkab_ray_trim_take_succ (hits : List VkabRayHitModel) (i : Nat)
    (hi : i < hits.length) :
    vkabRayTrimHitCount (hits.take (i + 1)) =
      vkabRayTrimHitCount (hits.take i) + if (hits[i]'hi).inTrim = 1 then 1 else 0 := by
  unfold vkabRayTrimHitCount
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  by_cases h1 : (hits[i]'hi).inTrim = 1
  · simp [h1]
  · simp [h1]

private theorem vkab_ray_dot3_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {outPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {s : VkabSurfModel} {hx hy hz dx dy dz : Int}
    {k : Expr Val Cont rs}
    (hFma : Γ.Has "brep_vkab_i128_add_mul64" vkabI128AddMul64Spec)
    (hSv : VkabSurfValid s) (hHx : vkabInCoord hx) (hHy : vkabInCoord hy) (hHz : vkabInCoord hz)
    (hDx : vkabInRayDir dx) (hDy : vkabInRayDir dy) (hDz : vkabInRayDir dz)
    (hm : (VkabGradOutAt outPtr (vkabComputeGradOut s hx hy hz) ⋆
           VkabI128Slot (outPtr + 64#64) ⋆ R) m)
    (hk : ∀ m' : Mem 64,
      let gv := vkabSurfGradVec s hx hy hz
      let dot := gv.1 * dx + gv.2.1 * dy + gv.2.2 * dz
      (-(2 ^ 127 : Int) ≤ dot ∧ dot < 2 ^ 127) →
      (VkabGradOutAt outPtr (vkabComputeGradOut s hx hy hz) ⋆
       VkabI128At (outPtr + 64#64) (vkabI128OfInt dot) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm 0) (Arg.var (outPtr + 64#64))
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 72, ()) }
        fun p1 => Expr.store (t := i64) (Arg.imm 0) (Arg.var p1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 64, ()) }
         fun pD1 => Expr.load i64 (Arg.var outPtr) fun lx0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 8, ()) }
         fun pxh => Expr.load i64 (Arg.var pxh.fst) fun lx1 =>
         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
           (Arg.var pD1.fst, Arg.var lx0, Arg.var lx1, Arg.var (BitVec.ofInt 64 dx), ()) fun _ =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 64, ()) } fun pD2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 16, ()) }
         fun pyl => Expr.load i64 (Arg.var pyl.fst) fun ly0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 24, ()) }
         fun pyh => Expr.load i64 (Arg.var pyh.fst) fun ly1 =>
         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
           (Arg.var pD2.fst, Arg.var ly0, Arg.var ly1, Arg.var (BitVec.ofInt 64 dy), ()) fun _ =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 64, ()) } fun pD3 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 32, ()) }
         fun pzl => Expr.load i64 (Arg.var pzl.fst) fun lz0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 40, ()) }
         fun pzh => Expr.load i64 (Arg.var pzh.fst) fun lz1 =>
         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
           (Arg.var pD3.fst, Arg.var lz0, Arg.var lz1, Arg.var (BitVec.ofInt 64 dz), ()) fun _ =>
         k))) m := by
  have hGt := vkab_ray_grad_tight hSv hHx hHy hHz
  rcases hG : vkabSurfGradVec s hx hy hz with ⟨gx, gy, gz⟩
  rw [hG] at hGt; obtain ⟨hgxB, hgyB, hgzB⟩ := hGt
  unfold vkabInRayDir vkabRayDirBound at hDx hDy hDz
  have hDxI : vkabInI64 dx := by unfold vkabInI64; omega
  have hDyI : vkabInI64 dy := by unfold vkabInI64; omega
  have hDzI : vkabInI64 dz := by unfold vkabInI64; omega
  have hGxV := vkab_i128OfInt_val (v := gx) (by omega) (by omega)
  have hGyV := vkab_i128OfInt_val (v := gy) (by omega) (by omega)
  have hGzV := vkab_i128OfInt_val (v := gz) (by omega) (by omega)
  have hmx := vkab_ray_mul_bound hgxB hDx
  have hmy := vkab_ray_mul_bound hgyB hDy
  have hmz := vkab_ray_mul_bound hgzB hDz
  have hGxhB : -(2 ^ 45 : Int) ≤ (vkabI128OfInt gx).hi ∧ (vkabI128OfInt gx).hi ≤ 2 ^ 45 := by
    have := hGxV.1; unfold vkabI128Val at this; have := hGxV.2.1; omega
  have hGyhB : -(2 ^ 45 : Int) ≤ (vkabI128OfInt gy).hi ∧ (vkabI128OfInt gy).hi ≤ 2 ^ 45 := by
    have := hGyV.1; unfold vkabI128Val at this; have := hGyV.2.1; omega
  have hGzhB : -(2 ^ 45 : Int) ≤ (vkabI128OfInt gz).hi ∧ (vkabI128OfInt gz).hi ≤ 2 ^ 45 := by
    have := hGzV.1; unfold vkabI128Val at this; have := hGzV.2.1; omega
  have hAhx := vkab_ray_mul_bound hGxhB hDx
  have hAhy := vkab_ray_mul_bound hGyhB hDy
  have hAhz := vkab_ray_mul_bound hGzhB hDz
  have hZero : (VkabI128Slot (outPtr + 64#64) ⋆
      (VkabGradOutAt outPtr (vkabComputeGradOut s hx hy hz) ⋆ R)) m := by fperm hm
  obtain ⟨mD, mRest, huD, hdjD, ⟨w0, w1, hDcells⟩, hRest⟩ := sep_iff.mp hZero
  have hDsep : (cell64 (outPtr + 64#64) w0 ⋆
      (cell64 (outPtr + 64#64 + 8#64) w1 ⋆ Eq mRest)) m := by
    have h1 := sep_iff.mpr ⟨mD, mRest, huD, hdjD, hDcells, rfl⟩; fperm h1
  obtain ⟨st0, hm1⟩ := store_cell64 0#64 hDsep
  have hp72 : outPtr + 64#64 + 8#64 = outPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [hp72] at hm1
  obtain ⟨st1, hm2⟩ := store_cell64 0#64 (fperm% hm1 :
    (cell64 (outPtr + 72#64) w1 ⋆ (cell64 (outPtr + 64#64) 0#64 ⋆ Eq mRest)) _)
  have hmDot0 : (VkabI128At (outPtr + 64#64) (vkabI128OfInt 0) ⋆
      (VkabGradOutAt outPtr (vkabComputeGradOut s hx hy hz) ⋆ R))
      (storeMem (storeMem m i64 (outPtr + 64#64) 0#64) i64 (outPtr + 72#64) 0#64) := by
    have h1 := vkab_sep_eq_weaken (fperm% hm2 :
      ((cell64 (outPtr + 64#64) 0#64 ⋆ cell64 (outPtr + 72#64) 0#64) ⋆ Eq mRest) _) hRest
    obtain ⟨ma, mb, hua, hdja, hcells, hb⟩ := sep_iff.mp h1
    rw [← hp72] at hcells
    exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by decide, ⟨by decide, by decide⟩, hcells⟩, hb⟩
  have hLoads : ∀ (m' : Mem 64) (P : Mem 64 → Prop),
      (P ⋆ (VkabGradOutAt outPtr (vkabComputeGradOut s hx hy hz) ⋆ R)) m' →
      loadVal m' i64 outPtr = some (BitVec.ofNat 64 (vkabI128OfInt gx).lo) ∧
      loadVal m' i64 (outPtr + 8#64) = some (BitVec.ofInt 64 (vkabI128OfInt gx).hi) ∧
      loadVal m' i64 (outPtr + 16#64) = some (BitVec.ofNat 64 (vkabI128OfInt gy).lo) ∧
      loadVal m' i64 (outPtr + 24#64) = some (BitVec.ofInt 64 (vkabI128OfInt gy).hi) ∧
      loadVal m' i64 (outPtr + 32#64) = some (BitVec.ofNat 64 (vkabI128OfInt gz).lo) ∧
      loadVal m' i64 (outPtr + 40#64) = some (BitVec.ofInt 64 (vkabI128OfInt gz).hi) := by
    intro m' P hm'
    obtain ⟨_, _, _, _, _, hGR⟩ := sep_iff.mp hm'
    have hGsep : (VkabGradOutAt outPtr (vkabComputeGradOut s hx hy hz) ⋆ (P ⋆ R)) m' := by
      fperm hm'
    obtain ⟨mg, mr, hug, hdjg, ⟨_, _, hgg⟩, hrm⟩ := sep_iff.mp hGsep
    have hEqg : (Eq mg ⋆ (P ⋆ R)) m' := sep_iff.mpr ⟨mg, mr, hug, hdjg, rfl, hrm⟩
    unfold vkabComputeGradOut at hgg; rw [hG] at hgg; dsimp only at hgg
    have hgg' : (VkabI128At outPtr (vkabI128OfInt gx) ⋆
        (VkabI128At (outPtr + 16#64) (vkabI128OfInt gy) ⋆
         (VkabI128At (outPtr + 32#64) (vkabI128OfInt gz) ⋆
          (cell64 (outPtr + 48#64) (BitVec.ofInt 64 (vkabIntSign (vkabSurfEvalRaw s hx hy hz))) ⋆
           cell64 (outPtr + 56#64)
             (BitVec.ofNat 64 (if gx ≠ 0 ∨ gy ≠ 0 ∨ gz ≠ 0 then 1 else 0)))))) mg := by fperm hgg
    obtain ⟨mx, myz, hux, hdjx, ⟨_, _, hcx⟩, hyz⟩ := sep_iff.mp hgg'
    obtain ⟨my, mzs, huy, hdjy, ⟨_, _, hcy⟩, hzs⟩ := sep_iff.mp hyz
    obtain ⟨mz, msf, huz, hdjz, ⟨_, _, hcz⟩, _⟩ := sep_iff.mp hzs
    have hcx' : (cell64 outPtr (BitVec.ofNat 64 (vkabI128OfInt gx).lo) ⋆
        cell64 (outPtr + 8#64) (BitVec.ofInt 64 (vkabI128OfInt gx).hi) ⋆ Eq myz) mg :=
      by have h := sep_iff.mpr ⟨mx, myz, hux, hdjx, hcx, rfl⟩; fperm h
    have hcy' : (cell64 (outPtr + 16#64) (BitVec.ofNat 64 (vkabI128OfInt gy).lo) ⋆
        cell64 (outPtr + 16#64 + 8#64) (BitVec.ofInt 64 (vkabI128OfInt gy).hi) ⋆ Eq mzs) myz :=
      by have h := sep_iff.mpr ⟨my, mzs, huy, hdjy, hcy, rfl⟩; fperm h
    have hcz' : (cell64 (outPtr + 32#64) (BitVec.ofNat 64 (vkabI128OfInt gz).lo) ⋆
        cell64 (outPtr + 32#64 + 8#64) (BitVec.ofInt 64 (vkabI128OfInt gz).hi) ⋆ Eq msf) mzs :=
      by have h := sep_iff.mpr ⟨mz, msf, huz, hdjz, hcz, rfl⟩; fperm h
    have hEqy : (Eq myz ⋆ Eq mx) mg := by
      have h := sep_iff.mpr ⟨mx, myz, hux, hdjx, rfl, rfl⟩; fperm h
    have hEqz : (Eq mzs ⋆ Eq my) myz := by
      have h := sep_iff.mpr ⟨my, mzs, huy, hdjy, rfl, rfl⟩; fperm h
    have hp24 : outPtr + 16#64 + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    have hp40 : outPtr + 32#64 + 8#64 = outPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
    have hly1 : loadVal myz i64 (outPtr + 24#64) =
        some (BitVec.ofInt 64 (vkabI128OfInt gy).hi) := by
      rw [hp24] at hcy'; exact loadVal_cell64 (fperm% hcy' : (cell64 (outPtr + 24#64) _ ⋆ _) myz)
    have hlz1 : loadVal mzs i64 (outPtr + 40#64) =
        some (BitVec.ofInt 64 (vkabI128OfInt gz).hi) := by
      rw [hp40] at hcz'; exact loadVal_cell64 (fperm% hcz' : (cell64 (outPtr + 40#64) _ ⋆ _) mzs)
    refine ⟨loadVal_frame hEqg (loadVal_cell64 (fperm% hcx' : (cell64 outPtr _ ⋆ _) mg)),
      loadVal_frame hEqg (loadVal_cell64 (fperm% hcx' : (cell64 (outPtr + 8#64) _ ⋆ _) mg)),
      loadVal_frame hEqg (loadVal_frame hEqy (loadVal_cell64 (fperm% hcy' :
        (cell64 (outPtr + 16#64) _ ⋆ _) myz))),
      loadVal_frame hEqg (loadVal_frame hEqy hly1),
      loadVal_frame hEqg (loadVal_frame hEqy (loadVal_frame hEqz (loadVal_cell64 (fperm% hcz' :
        (cell64 (outPtr + 32#64) _ ⋆ _) mzs)))),
      loadVal_frame hEqg (loadVal_frame hEqy (loadVal_frame hEqz hlz1))⟩
  have hGxE : (BitVec.ofInt 64 (vkabI128OfInt gx).hi).toInt * (2 ^ 64 : Int) +
      ((BitVec.ofNat 64 (vkabI128OfInt gx).lo).toNat : Int) = gx := by
    rw [vkab_bv64_ofInt_toInt hGxV.2.2, vkab_bv64_ofNat_toNat hGxV.2.1]; exact hGxV.1
  have hGyE : (BitVec.ofInt 64 (vkabI128OfInt gy).hi).toInt * (2 ^ 64 : Int) +
      ((BitVec.ofNat 64 (vkabI128OfInt gy).lo).toNat : Int) = gy := by
    rw [vkab_bv64_ofInt_toInt hGyV.2.2, vkab_bv64_ofNat_toNat hGyV.2.1]; exact hGyV.1
  have hGzE : (BitVec.ofInt 64 (vkabI128OfInt gz).hi).toInt * (2 ^ 64 : Int) +
      ((BitVec.ofNat 64 (vkabI128OfInt gz).lo).toNat : Int) = gz := by
    rw [vkab_bv64_ofInt_toInt hGzV.2.2, vkab_bv64_ofNat_toNat hGzV.2.1]; exact hGzV.1
  clear hm hZero mD mRest huD hdjD hDcells hRest hDsep hm1 hm2
  apply vkab_wp_store64_arg st0
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_store64_arg st1
  fsteps_nogrp; ftactic =>
  obtain ⟨lx0, lx1, _, _, _, _⟩ := hLoads _ _ hmDot0
  apply vkab_wp_load64 lx0
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lx1
  fsteps_nogrp; ftactic =>
  apply vkab_fma1_wp hFma hmDot0 (by omega) (by omega) hGxE (vkab_bv64_ofInt_toInt hDxI)
    (by omega) (by omega) (by rw [vkab_bv64_ofInt_toInt hGxV.2.2]; omega)
    (by rw [vkab_bv64_ofInt_toInt hGxV.2.2]; omega)
  intro m1 hm1
  obtain ⟨_, _, ly0, ly1, _, _⟩ := hLoads _ _ hm1
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 ly0
  fsteps_nogrp; ftactic => apply vkab_wp_load64 ly1
  fsteps_nogrp; ftactic =>
  apply vkab_fma1_wp hFma hm1 (by omega) (by omega) hGyE (vkab_bv64_ofInt_toInt hDyI)
    (by omega) (by omega) (by rw [vkab_bv64_ofInt_toInt hGyV.2.2]; omega)
    (by rw [vkab_bv64_ofInt_toInt hGyV.2.2]; omega)
  intro m2 hm2
  obtain ⟨_, _, _, _, lz0, lz1⟩ := hLoads _ _ hm2
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lz0
  fsteps_nogrp; ftactic => apply vkab_wp_load64 lz1
  fsteps_nogrp; ftactic =>
  apply vkab_fma1_wp hFma hm2 (by omega) (by omega) hGzE (vkab_bv64_ofInt_toInt hDzI)
    (by omega) (by omega) (by rw [vkab_bv64_ofInt_toInt hGzV.2.2]; omega)
    (by rw [vkab_bv64_ofInt_toInt hGzV.2.2]; omega)
  intro m3 hm3
  rw [Int.zero_add] at hm3
  have hk' := hk m3
  rw [hG] at hk'; dsimp only at hk'
  exact hk' (by omega) (by fperm hm3)

private def VkabRayHitOk (surfs : List VkabSurfModel) (hits : List VkabRayHitModel)
    (ray : VkabRayQueryModel) (j : Nat) (hjH : j < hits.length) : Prop :=
  let h := hits[j]'hjH
  h.surfId < surfs.length ∧ 0 < h.tNum ∧ h.tNum ≤ vkabCoordBound ∧
  1 ≤ h.tDen ∧ h.tDen ≤ vkabFrameScaleMax ∧ h.inTrim ≤ 1 ∧
  vkabInCoord h.hitX ∧ vkabInCoord h.hitY ∧ vkabInCoord h.hitZ ∧
  (∀ (hp : 0 < j),
    let prev := hits[j - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hjH)
    prev.tNum * (h.tDen : Int) < h.tNum * (prev.tDen : Int)) ∧
  (h.tDen : Int) * (h.hitX - ray.px) = h.tNum * ray.dx ∧
  (h.tDen : Int) * (h.hitY - ray.py) = h.tNum * ray.dy ∧
  (h.tDen : Int) * (h.hitZ - ray.pz) = h.tNum * ray.dz ∧
  let s := surfs.getD h.surfId default
  VkabSurfValid s ∧ vkabSurfEvalRaw s h.hitX h.hitY h.hitZ = 0 ∧
  let (gx, gy, gz) := vkabSurfGradVec s h.hitX h.hitY h.hitZ
  gx * ray.dx + gy * ray.dy + gz * ray.dz ≠ 0

private theorem vkab_ray_finish_wp {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {ml mR : Mem 64} {outPtr trimCnt : BitVec 64}
    {surfs : List VkabSurfModel} {hits : List VkabRayHitModel} {ray : VkabRayQueryModel}
    {R : Mem 64 → Prop}
    (hNhLe : hits.length ≤ vkabMaxHits) (hAllOk : VkabRayClassifyValid surfs hits ray)
    (hTrim : trimCnt.toNat = vkabRayTrimHitCount hits) (hRm : R mR)
    (hMemL : (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆
      VkabWord64Slots (outPtr + 80#64) 2 ⋆ Eq mR) ml)
    (hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64) → (rc = 1#64 ↔ VkabRayClassifyValid surfs hits ray) →
      (rc = 1#64 → (VkabRayOutAt outPtr (vkabRayTrimHitCount hits % 2)
        (vkabRayTrimHitCount hits) ⋆ R) m') → Q (rc, ()) m')) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var trimCnt) (Arg.var (outPtr + 88#64))
       (Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                    args := (Arg.var trimCnt, Arg.imm 1, ()) }
        fun p2 => Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outPtr, Arg.imm 80, ()) }
        fun p3 => Expr.store (t := i64) (Arg.var p2.fst) (Arg.var p3.fst)
          (Expr.ret (Arg.imm 1, ())))) ml := by
  have hCntLt : vkabRayTrimHitCount hits < 2 ^ 64 := by
    unfold vkabRayTrimHitCount
    have := List.length_filter_le (fun h : VkabRayHitModel => h.inTrim == 1) hits
    unfold vkabMaxHits at hNhLe; omega
  have hTcEq : trimCnt = BitVec.ofNat 64 (vkabRayTrimHitCount hits) := by
    apply BitVec.eq_of_toNat_eq; rw [hTrim, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCntLt]
  have hModLt : vkabRayTrimHitCount hits % 2 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hModEq : trimCnt &&& 1#64 = BitVec.ofNat 64 (vkabRayTrimHitCount hits % 2) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hTrim]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hModLt]
  have hSlots2 : (VkabWord64Slots (outPtr + 80#64) 1 ⋆ VkabWord64Slots (outPtr + 88#64) 1 ⋆
      (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆ Eq mR)) ml := by
    have hsp := vkab_word64Slots_append (outPtr + 80#64) 1 1
    have hp88 : outPtr + 80#64 + 8#64 = outPtr + 88#64 := by rw [BitVec.add_assoc]; rfl
    rw [hp88] at hsp; rw [hsp] at hMemL; fperm hMemL
  obtain ⟨stCnt, hm1⟩ := vkab_word64Slots_one_store trimCnt
    (fperm% hSlots2 : (VkabWord64Slots (outPtr + 88#64) 1 ⋆ _) ml)
  obtain ⟨stCls, hm2⟩ := vkab_word64Slots_one_store (trimCnt &&& 1#64)
    (fperm% hm1 : (VkabWord64Slots (outPtr + 80#64) 1 ⋆ _) _)
  clear hMemL hSlots2 hm1
  apply vkab_wp_store64 stCnt
  sym =>
  fsteps_nogrp; ftactic => apply vkab_wp_store64 stCls
  fsteps_nogrp; ftactic =>
  let mFin := storeMem (storeMem ml i64 (outPtr + 88#64) trimCnt) i64 (outPtr + 80#64)
    (trimCnt &&& 1#64)
  have hm2' : (cell64 (outPtr + 80#64) (BitVec.ofNat 64 (vkabRayTrimHitCount hits % 2)) ⋆
      (cell64 (outPtr + 88#64) (BitVec.ofNat 64 (vkabRayTrimHitCount hits)) ⋆
       (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆ Eq mR))) mFin := by
    rw [← hModEq, ← hTcEq]; fperm hm2
  have hOutAt : (VkabRayOutAt outPtr (vkabRayTrimHitCount hits % 2)
      (vkabRayTrimHitCount hits) ⋆ Eq mR) mFin := by
    obtain ⟨ma, mb, hua, hdja, hcells, rfl⟩ := sep_iff.mp (fperm% hm2' :
      ((VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆
        cell64 (outPtr + 80#64) (BitVec.ofNat 64 (vkabRayTrimHitCount hits % 2)) ⋆
        cell64 (outPtr + 88#64) (BitVec.ofNat 64 (vkabRayTrimHitCount hits))) ⋆ Eq mR) mFin)
    exact sep_iff.mpr ⟨ma, mR, hua, hdja, ⟨hModLt, hCntLt, hcells⟩, rfl⟩
  exact hHold.val 1#64 mFin (Or.inl rfl) ⟨fun _ => hAllOk, fun _ => rfl⟩
    (fun _ => vkab_sep_eq_weaken hOutAt hRm)

private theorem vkab_ray_mono_cmp {ptn tn : Int} {ptd td : Nat}
    (h1 : 0 < ptn ∧ ptn ≤ vkabCoordBound) (h2 : 1 ≤ ptd ∧ ptd ≤ vkabFrameScaleMax)
    (h3 : 0 < tn ∧ tn ≤ vkabCoordBound) (h4 : 1 ≤ td ∧ td ≤ vkabFrameScaleMax) :
    ((BitVec.ofInt 64 ptn * BitVec.ofNat 64 td).sle
      (BitVec.ofInt 64 tn * BitVec.ofNat 64 ptd) = false ↔
     tn * (ptd : Int) < ptn * (td : Int)) ∧
    ((BitVec.ofInt 64 tn * BitVec.ofNat 64 ptd).sle
      (BitVec.ofInt 64 ptn * BitVec.ofNat 64 td) = true ↔
     tn * (ptd : Int) ≤ ptn * (td : Int)) := by
  have he1 : BitVec.ofNat 64 td = BitVec.ofInt 64 (td : Int) := rfl
  have he2 : BitVec.ofNat 64 ptd = BitVec.ofInt 64 (ptd : Int) := rfl
  rw [he1, he2, vkab_bv64_ofInt_mul, vkab_bv64_ofInt_mul]
  unfold vkabCoordBound vkabFrameScaleMax at *
  have := vkab_ray_mul_bound (a := ptn) (b := (td : Int)) (A := 16384) (B := 1024)
    (by omega) (by omega)
  have := vkab_ray_mul_bound (a := tn) (b := (ptd : Int)) (A := 16384) (B := 1024)
    (by omega) (by omega)
  have hI1 : vkabInI64 (ptn * (td : Int)) := by unfold vkabInI64; omega
  have hI2 : vkabInI64 (tn * (ptd : Int)) := by unfold vkabInI64; omega
  refine ⟨⟨fun h => by
      have hN : ¬ ptn * (td : Int) ≤ tn * (ptd : Int) := fun hle => by
        rw [(vkab_bv64_sle_iff hI1 hI2).mpr hle] at h; cases h
      omega, fun hlt => by
      rcases h : (BitVec.ofInt 64 (ptn * (td : Int))).sle
        (BitVec.ofInt 64 (tn * (ptd : Int))) with _ | _
      · rfl
      · have := (vkab_bv64_sle_iff hI1 hI2).mp h; omega⟩,
    vkab_bv64_sle_iff hI2 hI1⟩

private theorem vkab_ray_dot_loads_and_back {outPtr : BitVec 64} {g : VkabGradOutModel}
    {dotV : Int} {P : Mem 64 → Prop} {mD : Mem 64}
    (hmD : (VkabGradOutAt outPtr g ⋆ VkabI128At (outPtr + 64#64) (vkabI128OfInt dotV) ⋆ P) mD) :
    loadVal mD i64 (outPtr + 64#64) = some (BitVec.ofNat 64 (vkabI128OfInt dotV).lo) ∧
    loadVal mD i64 (outPtr + 72#64) = some (BitVec.ofInt 64 (vkabI128OfInt dotV).hi) ∧
    (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆ P) mD := by
  obtain ⟨md, mr, hud, hdjd, ⟨_, _, hdc⟩, hmr⟩ := sep_iff.mp (fperm% hmD :
    (VkabI128At (outPtr + 64#64) (vkabI128OfInt dotV) ⋆ (VkabGradOutAt outPtr g ⋆ P)) mD)
  have hEqd : (Eq md ⋆ (VkabGradOutAt outPtr g ⋆ P)) mD :=
    sep_iff.mpr ⟨md, mr, hud, hdjd, rfl, hmr⟩
  have hp72 : outPtr + 64#64 + 8#64 = outPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [hp72] at hdc
  have h1 := vkab_gradOutAt_to_slot (fperm% hmD :
    (VkabGradOutAt outPtr g ⋆ (VkabI128At (outPtr + 64#64) (vkabI128OfInt dotV) ⋆ P)) mD)
  have h2 := vkab_i128At_to_slot (fperm% h1 :
    (VkabI128At (outPtr + 64#64) (vkabI128OfInt dotV) ⋆ (VkabGradOutSlot outPtr ⋆ P)) mD)
  exact ⟨loadVal_frame hEqd (loadVal_cell64 hdc),
    loadVal_frame hEqd (loadVal_cell64 (fperm% hdc : (cell64 (outPtr + 72#64) _ ⋆ _) md)),
    by fperm h2⟩

/-- 10. `brep_vkab_ray_classify_point`: exact algebraic ray-casting parity & transversality. -/
public theorem vkab_ray_classify_point_wp (Γ : Env)
    (hGrad : Γ.Has "brep_vkab_eval_surf_grad" vkabEvalSurfGradSpec)
    (hFma : Γ.Has "brep_vkab_i128_add_mul64" vkabI128AddMul64Spec) :
    ∀ xs m Q X, vkabRayClassifyPointSpec xs m Q X →
      Func.wp Γ brep_vkab_ray_classify_point.body xs m Q X := by
  dsimp [brep_vkab_ray_classify_point, vkabRayClassifyPointSpec]
  rintro ⟨sPtr, nSurfs, hPtr, nHits, rayPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSNe, hRNe, hONe, surfs, hits, ray, R, hSLen, hHLen, hHPtr, hSlot0, hRro, hQ⟩)
  · unfold Func.wp brep_vkab_ray_classify_point_body
    rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  dsimp only at hSNe hRNe hONe hSLen hHLen hHPtr hSlot0 hRro
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64) → (rc = 1#64 ↔ VkabRayClassifyValid surfs hits ray) →
      (rc = 1#64 → (VkabRayOutAt outPtr (vkabRayTrimHitCount hits % 2)
        (vkabRayTrimHitCount hits) ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkabHold (∀ m' : Mem 64, ¬ VkabRayClassifyValid surfs hits ray → Q (3#64, ()) m') :=
    ⟨fun m' hN => hHold.val 3#64 m' (Or.inr rfl) (vkab_fail3_iff hN) (fun h => by cases h)⟩
  obtain ⟨mO, mR, huO, hdjO, hOm, hRm⟩ := sep_iff.mp hSlot0
  have hMem : (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆
      VkabWord64Slots (outPtr + 80#64) 2 ⋆ Eq mR) m :=
    vkab_rayOutSlot_split (sep_iff.mpr ⟨mO, mR, huO, hdjO, hOm, rfl⟩)
  obtain ⟨⟨hSL56, hSA⟩, ⟨hpxI, hpyI, hpzI, hdxI, hdyI, hdzI,
      lpxR, lpyR, lpzR, ldxR, ldyR, ldzR⟩, hHA⟩ := hRro mR hRm
  have hEq0 : (Eq mR ⋆ (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆
      VkabWord64Slots (outPtr + 80#64) 2)) m := by fperm hMem
  have lpx := loadVal_frame hEq0 lpxR; have lpy := loadVal_frame hEq0 lpyR
  have lpz := loadVal_frame hEq0 lpzR; have ldx := loadVal_frame hEq0 ldxR
  have ldy := loadVal_frame hEq0 ldyR; have ldz := loadVal_frame hEq0 ldzR
  clear hSlot0 mO huO hdjO hOm hRro hEq0 lpxR lpyR lpzR ldxR ldyR ldzR
  unfold Func.wp brep_vkab_ray_classify_point_body
  sym =>
  fsteps_nogrp
  · ftactic =>
      have h0 : surfs.length = 0 := by rw [hSLen]; exact congrArg BitVec.toNat hc
      exact hF3.val m fun h => by have := h.1; omega
  · ftactic =>
      have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
      exact hF3.val m fun h => by have := h.2.1; unfold vkabMaxCount at this; omega
  · ftactic =>
      have h256 : (256 : BitVec 64).toNat = 256 := rfl
      exact hF3.val m fun h => by have := h.2.2.1; unfold vkabMaxHits at this; omega
  ftactic =>
  rename_i hc1 hc2 hc3 hNsNe0 hNsLe0
  have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
  have h256 : (256 : BitVec 64).toNat = 256 := rfl; have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have hNsPos : 0 < surfs.length :=
    Nat.pos_of_ne_zero fun h0 => hNsNe0 (by apply BitVec.eq_of_toNat_eq; omega)
  have hNsLe : surfs.length ≤ vkabMaxCount := by unfold vkabMaxCount; omega
  have hNhLe : hits.length ≤ vkabMaxHits := by unfold vkabMaxHits; omega
  clear hc1 hc2 hc3 hNsNe0 hNsLe0 hc h16k h256 h0N hSNe hRNe hSL56
  apply wp_join_group (ts := []) (P := fun () ml => m = ml)
  · rintro _Jh ⟨⟩ _ rfl
    sym =>
    fsteps_nogrp; ftactic => apply vkab_wp_load64 lpx
    fsteps_nogrp; ftactic => apply vkab_wp_load64 lpy
    fsteps_nogrp; ftactic => apply vkab_wp_load64 lpz
    fsteps_nogrp; ftactic => apply vkab_wp_load64 ldx
    fsteps_nogrp; ftactic => apply vkab_wp_load64 ldy
    fsteps_nogrp; ftactic => apply vkab_wp_load64 ldz
    fsteps_nogrp
    · ftactic =>
        exact hF3.val m fun h => by
          have := vkab_bv64_shift_fail hpxI (B := 16384) (by decide) hc
          have := h.2.2.2.1; unfold vkabInCoord vkabCoordBound at this; omega
    · ftactic =>
        exact hF3.val m fun h => by
          have := vkab_bv64_shift_fail hpyI (B := 16384) (by decide) hc
          have := h.2.2.2.2.1; unfold vkabInCoord vkabCoordBound at this; omega
    · ftactic =>
        exact hF3.val m fun h => by
          have := vkab_bv64_shift_fail hpzI (B := 16384) (by decide) hc
          have := h.2.2.2.2.2.1; unfold vkabInCoord vkabCoordBound at this; omega
    · ftactic =>
        exact hF3.val m fun h => by
          have := vkab_bv64_shift_fail hdxI (B := 1024) (by decide) hc
          have := h.2.2.2.2.2.2.1; unfold vkabInRayDir vkabRayDirBound at this; omega
    · ftactic =>
        exact hF3.val m fun h => by
          have := vkab_bv64_shift_fail hdyI (B := 1024) (by decide) hc
          have := h.2.2.2.2.2.2.2.1; unfold vkabInRayDir vkabRayDirBound at this; omega
    · ftactic =>
        exact hF3.val m fun h => by
          have := vkab_bv64_shift_fail hdzI (B := 1024) (by decide) hc
          have := h.2.2.2.2.2.2.2.2.1; unfold vkabInRayDir vkabRayDirBound at this; omega
    ftactic =>
    rename_i hpxO hpyO hpzO hdxO hdyO
    have hPx : vkabInCoord ray.px := by
      have := vkab_bv64_shift_ok hpxI (B := 16384) (by decide) hpxO; unfold vkabInCoord; omega
    have hPy : vkabInCoord ray.py := by
      have := vkab_bv64_shift_ok hpyI (B := 16384) (by decide) hpyO; unfold vkabInCoord; omega
    have hPz : vkabInCoord ray.pz := by
      have := vkab_bv64_shift_ok hpzI (B := 16384) (by decide) hpzO; unfold vkabInCoord; omega
    have hDx : vkabInRayDir ray.dx := by
      have := vkab_bv64_shift_ok hdxI (B := 1024) (by decide) hdxO; unfold vkabInRayDir; omega
    have hDy : vkabInRayDir ray.dy := by
      have := vkab_bv64_shift_ok hdyI (B := 1024) (by decide) hdyO; unfold vkabInRayDir; omega
    have hDz : vkabInRayDir ray.dz := by
      have := vkab_bv64_shift_ok hdzI (B := 1024) (by decide) hc; unfold vkabInRayDir; omega
    clear hpxO hpyO hpzO hdxO hdyO hc lpx lpy lpz ldx ldy ldz hHPtr
    apply wp_join_group (ts := [])
      (P := fun () ml => m = ml ∧ (ray.dx ≠ 0 ∨ ray.dy ≠ 0 ∨ ray.dz ≠ 0))
    · rintro _Jd ⟨⟩ _ ⟨rfl, hDirNz⟩
      floop_inv
        (inv := fun (trimCnt, prevNum, prevDen, i, ()) ml =>
          i.toNat ≤ hits.length ∧
          trimCnt.toNat = vkabRayTrimHitCount (hits.take i.toNat) ∧
          (∀ (hp : 0 < i.toNat) (hL : i.toNat - 1 < hits.length),
            prevNum = BitVec.ofInt 64 (hits[i.toNat - 1]'hL).tNum ∧
            prevDen = BitVec.ofNat 64 (hits[i.toNat - 1]'hL).tDen) ∧
          (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆
           VkabWord64Slots (outPtr + 80#64) 2 ⋆ Eq mR) ml ∧
          (∀ (j : Nat) (hj : j < i.toNat) (hjH : j < hits.length),
            VkabRayHitOk surfs hits ray j hjH))
        (μ := fun (_, _, _, i, ()) => hits.length - i.toNat)
      · fjump
        exact ⟨Nat.zero_le _, rfl, fun hp _ => by simp at hp, hMem, fun _ hj _ => by simp at hj⟩
      · rename_i ml ih hiLe hTrim hPrevPD hMemL hPrev
        sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < hits.length := by omega
          have hi1 := vkab_bv64_add1_toNat (x := i) (by omega); let h := hits[i.toNat]'hiLt
          have hEqRL : (Eq mR ⋆ (VkabGradOutSlot outPtr ⋆ VkabI128Slot (outPtr + 64#64) ⋆
              VkabWord64Slots (outPtr + 80#64) 2)) ml := by fperm hMemL
          obtain ⟨hsid64, _, htnI, htd64, hhxI, hhyI, hhzI, hit64,
            lsidR, _, ltnR, ltdR, lhxR, lhyR, lhzR, litR⟩ := hHA i.toNat hiLt
          have hHaddr := vkab_bv64_mul_off hPtr i 64
          have lsid := loadVal_frame hEqRL lsidR; rw [← hHaddr] at lsid
          have ltn := loadVal_frame hEqRL ltnR; rw [← hHaddr] at ltn
          have ltd := loadVal_frame hEqRL ltdR; rw [← hHaddr] at ltd
          have lhx := loadVal_frame hEqRL lhxR; rw [← hHaddr] at lhx
          have lhy := loadVal_frame hEqRL lhyR; rw [← hHaddr] at lhy
          have lhz := loadVal_frame hEqRL lhzR; rw [← hHaddr] at lhz
          have lit := loadVal_frame hEqRL litR; rw [← hHaddr] at lit
          have hsidN := vkab_bv64_ofNat_toNat hsid64; have htdN := vkab_bv64_ofNat_toNat htd64
          have hitN := vkab_bv64_ofNat_toNat hit64
          have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
          have h16kI : vkabInI64 16384 := ⟨by decide, by decide⟩
          clear lsidR ltnR ltdR lhxR lhyR lhzR litR hHaddr hEqRL hc
          sym =>
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lsid
          fsteps_nogrp; ftactic => apply vkab_wp_load64 ltn
          fsteps_nogrp; ftactic => apply vkab_wp_load64 ltd
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lhx
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lhy
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lhz
          fsteps_nogrp; ftactic => apply vkab_wp_load64 lit
          fsteps_nogrp
          · ftactic => rw [vkab_csg_mod64 hsid64] at hc
                       exact hF3.val ml fun hv => by
                         have := (hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).1; omega
          · ftactic => have hle0 : h.tNum ≤ 0 := (vkab_bv64_sle_iff htnI h0I).mp hc
                       exact hF3.val ml fun hv => by
                         have := (hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.1
                         dsimp only [h] at hle0; omega
          · ftactic => have hgt : 16384 < h.tNum := (vkab_bv64_slt_iff h16kI htnI).mp hc
                       exact hF3.val ml fun hv => by
                         have := (hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.1
                         unfold vkabCoordBound at this; dsimp only [h] at hgt; omega
          · ftactic => have h0 : h.tDen = 0 := by
                         have := congrArg BitVec.toNat hc; rw [htdN] at this; exact this
                       exact hF3.val ml fun hv => by
                         have := (hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.1
                         dsimp only [h] at h0; omega
          · ftactic => have h1k : (1024 : BitVec 64).toNat = 1024 := rfl
                       rw [vkab_csg_mod64 htd64, h1k] at hc
                       exact hF3.val ml fun hv => by
                         have := (hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.1
                         unfold vkabFrameScaleMax at this; omega
          · ftactic => have h1 : (1 : BitVec 64).toNat = 1 := rfl
                       rw [vkab_csg_mod64 hit64, h1] at hc
                       exact hF3.val ml fun hv => by
                         have := (hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2.1; omega
          ftactic =>
          rename_i hSidOk hTnPos0 hTnLe0 hTdNe0 hTdLe0
          have h1k : (1024 : BitVec 64).toNat = 1024 := rfl
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          rw [vkab_csg_mod64 hsid64] at hSidOk; rw [vkab_csg_mod64 htd64, h1k] at hTdLe0
          rw [vkab_csg_mod64 hit64, h1] at hc
          have hSidLt : h.surfId < surfs.length := by dsimp only [h]; omega
          have hTnPos : 0 < h.tNum := by
            have : ¬ h.tNum ≤ 0 := fun hle => by
              change (BitVec.ofInt 64 h.tNum).sle (BitVec.ofInt 64 0) = false at hTnPos0
              rw [(vkab_bv64_sle_iff htnI h0I).mpr hle] at hTnPos0; cases hTnPos0
            omega
          have hTnLe : h.tNum ≤ vkabCoordBound := by
            have := vkab_bv64_slt_false h16kI htnI hTnLe0; unfold vkabCoordBound
            dsimp only [h] at this ⊢; omega
          have hTdPos : 1 ≤ h.tDen :=
            Nat.pos_of_ne_zero fun h0 => hTdNe0 (by rw [h0]; rfl)
          have hTdLe : h.tDen ≤ vkabFrameScaleMax := by
            unfold vkabFrameScaleMax; dsimp only [h]; omega
          have hItLe : h.inTrim ≤ 1 := by dsimp only [h]; omega
          clear lsid ltn ltd lhx lhy lhz lit hSidOk hTnPos0 hTnLe0 hTdNe0 hTdLe0 hc h1k h1
            hpxI hpyI hpzI hdxI hdyI hdzI
          apply wp_join_group (ts := []) (P := fun () ml' => ml = ml' ∧
            ∀ (hp : 0 < i.toNat),
              let prev := hits[i.toNat - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hiLt)
              prev.tNum * (h.tDen : Int) < h.tNum * (prev.tDen : Int))
          · rintro _Jp ⟨⟩ _ ⟨rfl, hMono⟩
            have htdEq : BitVec.ofNat 64 h.tDen = BitVec.ofInt 64 (h.tDen : Int) := rfl
            sym =>
            fsteps_nogrp
            · ftactic =>
                exact hF3.val ml fun hv => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEqX, _⟩ :=
                    hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt
                  rw [htdEq] at hc; simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul] at hc
                  exact hc (congrArg (BitVec.ofInt 64) hEqX)
            · ftactic =>
                exact hF3.val ml fun hv => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hEqY, _⟩ :=
                    hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt
                  rw [htdEq] at hc; simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul] at hc
                  exact hc (congrArg (BitVec.ofInt 64) hEqY)
            · ftactic =>
                exact hF3.val ml fun hv => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEqZ, _⟩ :=
                    hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt
                  rw [htdEq] at hc; simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul] at hc
                  exact hc (congrArg (BitVec.ofInt 64) hEqZ)
            ftactic =>
            rename_i hEqXbv hEqYbv; have hEqZbv := hc; clear hc
            obtain ⟨hSpNe, hSroR⟩ := hSA h.surfId hSidLt
            have hSaddr := vkab_bv64_mul_off sPtr (BitVec.ofNat 64 h.surfId) 128
            rw [hsidN] at hSaddr; rw [← hSaddr] at hSroR hSpNe
            have hSro := vkab_surfRoAt_of_eq (fperm% hMemL : (_ ⋆ Eq mR) ml) hSroR
            apply wp_call_of_spec; apply hGrad; dsimp only [vals, Arg.val, vkabEvalSurfGradSpec]
            refine Or.inr ⟨hONe, hSpNe, surfs[h.surfId]'hSidLt,
              VkabI128Slot (outPtr + 64#64) ⋆ VkabWord64Slots (outPtr + 80#64) 2 ⋆ Eq mR,
              by fperm hMemL, hSro, fun m' hm' => vkab_surfRoAt_of_eq (fperm% hm' : (_ ⋆ Eq mR) m')
                hSroR, fun rcG mG hOkG hErrG => ?_⟩
            rw [vkab_bv64_ofInt_toInt hhxI, vkab_bv64_ofInt_toInt hhyI,
              vkab_bv64_ofInt_toInt hhzI] at hOkG hErrG
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hBad : ¬ (VkabSurfValid (surfs[h.surfId]'hSidLt) ∧
                    vkabInCoord h.hitX ∧ vkabInCoord h.hitY ∧ vkabInCoord h.hitZ) := fun hok =>
                  hc (hOkG hok).1
                exact hF3.val mG fun hv => by
                  obtain ⟨_, _, _, _, _, _, hHx, hHy, hHz, _, _, _, _, hSv, _⟩ :=
                    hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt
                  rw [vkab_csg_surf_getD_eq hSidLt] at hSv; exact hBad ⟨hSv, hHx, hHy, hHz⟩
            ftactic =>
            have hGok : VkabSurfValid (surfs[h.surfId]'hSidLt) ∧
                vkabInCoord h.hitX ∧ vkabInCoord h.hitY ∧ vkabInCoord h.hitZ :=
              Classical.byContradiction fun hN => by
                have := (hErrG hN).1; rw [this] at hc; cases hc
            obtain ⟨hSv, hHx, hHy, hHz⟩ := hGok
            have hmG := (hOkG ⟨hSv, hHx, hHy, hHz⟩).2
            clear hOkG hErrG hc hSro hSaddr hSpNe hSroR
            have hLineEq :
                (h.tDen : Int) * (h.hitX - ray.px) = h.tNum * ray.dx ∧
                (h.tDen : Int) * (h.hitY - ray.py) = h.tNum * ray.dy ∧
                (h.tDen : Int) * (h.hitZ - ray.pz) = h.tNum * ray.dz := by
              rw [htdEq] at hEqXbv hEqYbv hEqZbv
              simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul] at hEqXbv hEqYbv hEqZbv
              unfold vkabInCoord vkabCoordBound vkabInRayDir vkabRayDirBound at *
              have := vkab_ray_mul_bound (a := (h.tDen : Int)) (b := h.hitX - ray.px)
                (A := 1024) (B := 32768) (by omega) (by omega)
              have := vkab_ray_mul_bound (a := (h.tDen : Int)) (b := h.hitY - ray.py)
                (A := 1024) (B := 32768) (by omega) (by omega)
              have := vkab_ray_mul_bound (a := (h.tDen : Int)) (b := h.hitZ - ray.pz)
                (A := 1024) (B := 32768) (by omega) (by omega)
              have := vkab_ray_mul_bound (a := h.tNum) (b := ray.dx) (A := 16384) (B := 1024)
                (by omega) (by omega)
              have := vkab_ray_mul_bound (a := h.tNum) (b := ray.dy) (A := 16384) (B := 1024)
                (by omega) (by omega)
              have := vkab_ray_mul_bound (a := h.tNum) (b := ray.dz) (A := 16384) (B := 1024)
                (by omega) (by omega)
              exact ⟨(vkab_bv64_ofInt_eq_iff (by unfold vkabInI64; omega)
                  (by unfold vkabInI64; omega)).mp hEqXbv,
                (vkab_bv64_ofInt_eq_iff (by unfold vkabInI64; omega)
                  (by unfold vkabInI64; omega)).mp hEqYbv,
                (vkab_bv64_ofInt_eq_iff (by unfold vkabInI64; omega)
                  (by unfold vkabInI64; omega)).mp hEqZbv⟩
            clear hEqXbv hEqYbv hEqZbv
            have lSgn : loadVal mG i64 (outPtr + 48#64) =
                some (BitVec.ofInt 64 (vkabIntSign
                  (vkabSurfEvalRaw (surfs[h.surfId]'hSidLt) h.hitX h.hitY h.hitZ))) := by
              obtain ⟨mg, mr, hug, hdjg, ⟨_, _, hgg⟩, hmr⟩ := sep_iff.mp hmG
              have hEqg : (Eq mg ⋆ (VkabI128Slot (outPtr + 64#64) ⋆
                  VkabWord64Slots (outPtr + 80#64) 2 ⋆ Eq mR)) mG :=
                sep_iff.mpr ⟨mg, mr, hug, hdjg, rfl, hmr⟩
              exact loadVal_frame hEqg (loadVal_cell64 (fperm% hgg :
                (cell64 (outPtr + 48#64) _ ⋆ _) mg))
            sym =>
            fsteps_nogrp; ftactic => apply vkab_wp_load64 lSgn
            fsteps_nogrp
            · ftactic =>
                have hRawNe : vkabSurfEvalRaw (surfs[h.surfId]'hSidLt) h.hitX h.hitY h.hitZ ≠ 0 :=
                  fun h0 => hc (by rw [h0]; rfl)
                exact hF3.val mG fun hv => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRaw0, _⟩ :=
                    hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt
                  rw [vkab_csg_surf_getD_eq hSidLt] at hRaw0; exact hRawNe hRaw0
            ftactic =>
            have hRaw0 : vkabSurfEvalRaw (surfs[h.surfId]'hSidLt) h.hitX h.hitY h.hitZ = 0 := by
              have hSgn0 : vkabIntSign (vkabSurfEvalRaw (surfs[h.surfId]'hSidLt) h.hitX h.hitY
                  h.hitZ) = 0 := by
                have hRg : vkabInI64 (vkabIntSign
                    (vkabSurfEvalRaw (surfs[h.surfId]'hSidLt) h.hitX h.hitY h.hitZ)) := by
                  unfold vkabIntSign vkabInI64; split <;> (try split) <;> omega
                exact (vkab_bv64_ofInt_eq_iff hRg h0I).mp hc
              unfold vkabIntSign at hSgn0; split at hSgn0
              · omega
              · split at hSgn0 <;> omega
            clear lSgn hc
            dsimp only
            apply vkab_ray_dot3_wp hFma hSv hHx hHy hHz hDx hDy hDz (by fperm hmG)
            intro mD gv dotV hDotRng hmD
            have hDotV := vkab_i128OfInt_val hDotRng.1 hDotRng.2
            obtain ⟨lD0, lD1, hMemBack⟩ := vkab_ray_dot_loads_and_back (fperm% hmD)
            have hDotLoads : loadVal mD i64 (outPtr + 64#64) =
                  some (BitVec.ofNat 64 (vkabI128OfInt dotV).lo) ∧
                loadVal mD i64 (outPtr + 72#64) =
                  some (BitVec.ofInt 64 (vkabI128OfInt dotV).hi) := ⟨lD0, lD1⟩
            clear hmG hmD hMemL
            apply wp_join_group (ts := []) (P := fun () ml' => mD = ml' ∧ dotV ≠ 0)
            · rintro _Jnz ⟨⟩ _ ⟨rfl, hDotNz⟩
              apply wp_join_group (ts := [i64])
                (P := fun (tc', ()) ml' => mD = ml' ∧
                  tc'.toNat = vkabRayTrimHitCount (hits.take (i.toNat + 1)))
              · rintro _Jt ⟨tc', ⟨⟩⟩ _ ⟨rfl, hTrim'⟩
                sym =>
                fsteps_nogrp
                · ftactic => omega
                · ftactic =>
                    refine ⟨by omega, by rw [hi1]; exact hTrim', ?_, by fperm hMemBack,
                      fun j hj hjH => ?_⟩
                    · intro hp hL
                      have hIdx : (i + 1).toNat - 1 = i.toNat := by rw [hi1]; omega
                      simp only [hIdx]; exact ⟨trivial, trivial⟩
                    · by_cases hji : j = i.toNat
                      · subst hji
                        refine ⟨hSidLt, hTnPos, hTnLe, hTdPos, hTdLe, hItLe, hHx, hHy, hHz,
                          hMono, hLineEq.1, hLineEq.2.1, hLineEq.2.2, ?_, ?_, ?_⟩
                        · rw [vkab_csg_surf_getD_eq hSidLt]; exact hSv
                        · rw [vkab_csg_surf_getD_eq hSidLt]; exact hRaw0
                        · rw [vkab_csg_surf_getD_eq hSidLt]; exact hDotNz
                      · exact hPrev j (by omega) hjH
              · intro _Jt _hJt
                have hTle : trimCnt.toNat ≤ i.toNat := by
                  rw [hTrim]; unfold vkabRayTrimHitCount
                  exact Nat.le_trans (List.length_filter_le _ _)
                    (by rw [List.length_take_of_le hiLe]; exact Nat.le_refl _)
                have hTc1 := vkab_bv64_add1_toNat (x := trimCnt) (by omega)
                sym =>
                fsteps_nogrp
                · ftactic =>
                    have h1 : h.inTrim = 1 := by
                      have := congrArg BitVec.toNat hc; rw [hitN] at this; exact this
                    refine ⟨rfl, ?_⟩; rw [hTc1, hTrim, vkab_ray_trim_take_succ _ _ hiLt]
                    dsimp only [h] at h1; simp only [h1, ↓reduceIte]
                · ftactic =>
                    have hN1 : h.inTrim ≠ 1 := fun h1 => hc (by rw [h1]; rfl)
                    refine ⟨rfl, ?_⟩; rw [hTrim, vkab_ray_trim_take_succ _ _ hiLt]
                    dsimp only [h] at hN1; simp only [hN1, ↓reduceIte, Nat.add_zero]
            · intro _Jnz _hJnz
              sym =>
              fsteps_nogrp; ftactic => apply vkab_wp_load64 hDotLoads.1
              fsteps_nogrp
              · ftactic =>
                  sym =>
                  fsteps_nogrp; ftactic => apply vkab_wp_load64 hDotLoads.2
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hLo0
                      have hl0 : (vkabI128OfInt dotV).lo = 0 := by
                        have := congrArg BitVec.toNat hLo0
                        rw [vkab_bv64_ofNat_toNat hDotV.2.1] at this; exact this
                      have hh0 : (vkabI128OfInt dotV).hi = 0 :=
                        (vkab_bv64_ofInt_eq_iff hDotV.2.2 h0I).mp hc
                      have hDot0 : dotV = 0 := by
                        have := hDotV.1; unfold vkabI128Val at this; rw [hl0, hh0] at this; omega
                      exact hF3.val mD fun hv => by
                        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNz⟩ :=
                          hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt
                        rw [vkab_csg_surf_getD_eq hSidLt] at hNz; exact hNz hDot0
                  · ftactic => refine ⟨rfl, fun h0 => hc (by rw [h0]; rfl)⟩
              · ftactic => refine ⟨rfl, fun h0 => hc (by rw [h0]; rfl)⟩
          · intro _Jp _hJp
            sym =>
            fsteps_nogrp
            · ftactic =>
                have h0 : (0 : BitVec 64).toNat = 0 := rfl; have hiPos : 0 < i.toNat := by omega
                obtain ⟨hPn, hPd⟩ := hPrevPD hiPos (by omega); subst hPn hPd
                obtain ⟨_, hPtnP, hPtnL, hPtdP, hPtdL, _⟩ :=
                  hPrev (i.toNat - 1) (by omega) (by omega)
                have hGe := (vkab_ray_mono_cmp ⟨hPtnP, hPtnL⟩ ⟨hPtdP, hPtdL⟩
                  ⟨hTnPos, hTnLe⟩ ⟨hTdPos, hTdLe⟩).2.mp hc
                exact hF3.val ml fun hv =>
                  Int.not_lt.mpr hGe ((hv.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1
                    hiPos)
            · ftactic =>
                rename_i hPos0; have h0 : (0 : BitVec 64).toNat = 0 := rfl
                have hiPos : 0 < i.toNat := by omega
                obtain ⟨hPn, hPd⟩ := hPrevPD hiPos (by omega); subst hPn hPd
                obtain ⟨_, hPtnP, hPtnL, hPtdP, hPtdL, _⟩ :=
                  hPrev (i.toNat - 1) (by omega) (by omega)
                have hNge : ¬ h.tNum * ((hits[i.toNat - 1]'(by omega)).tDen : Int) ≤
                    (hits[i.toNat - 1]'(by omega)).tNum * (h.tDen : Int) := fun hle => by
                  rw [(vkab_ray_mono_cmp ⟨hPtnP, hPtnL⟩ ⟨hPtdP, hPtdL⟩
                    ⟨hTnPos, hTnLe⟩ ⟨hTdPos, hTdLe⟩).2.mpr hle] at hc; cases hc
                exact ⟨rfl, fun _ => Int.not_le.mp hNge⟩
            · ftactic =>
                have h0 : (0 : BitVec 64).toNat = 0 := rfl; exact ⟨rfl, fun hp => by omega⟩
        · ftactic =>
          have hiEq : i.toNat = hits.length := by omega
          rw [hiEq, List.take_length] at hTrim
          exact vkab_ray_finish_wp hNhLe
            ⟨hNsPos, hNsLe, hNhLe, hPx, hPy, hPz, hDx, hDy, hDz, hDirNz,
              fun j hj => hPrev j (by omega) hj⟩
            hTrim hRm hMemL hHold
    · intro _Jd _hJd
      have h0I : vkabInI64 0 := ⟨by decide, by decide⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i hx0 hy0
          have h1 : ray.dx = 0 := (vkab_bv64_ofInt_eq_iff hdxI h0I).mp hx0
          have h2 : ray.dy = 0 := (vkab_bv64_ofInt_eq_iff hdyI h0I).mp hy0
          have h3 : ray.dz = 0 := (vkab_bv64_ofInt_eq_iff hdzI h0I).mp hc
          exact hF3.val m fun hv => by rcases hv.2.2.2.2.2.2.2.2.2.1 with h | h | h <;> omega
      · ftactic =>
          exact ⟨rfl, Or.inr (Or.inr fun h0 => hc ((vkab_bv64_ofInt_eq_iff hdzI h0I).mpr h0))⟩
      · ftactic =>
          exact ⟨rfl, Or.inr (Or.inl fun h0 => hc ((vkab_bv64_ofInt_eq_iff hdyI h0I).mpr h0))⟩
      · ftactic =>
          exact ⟨rfl, Or.inl fun h0 => hc ((vkab_bv64_ofInt_eq_iff hdxI h0I).mpr h0)⟩
  · intro _Jh _hJh
    sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic => rfl

#assert_std3 vkab_ray_classify_point_wp

end LeanQbe.T.Examples.BRep.Proofs
