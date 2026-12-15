/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2Wire
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2Wire`: Soundness of `SLVS2` Wire Validation, Decoding, & `SLVS1` Compat

Zero-Mathlib (`<= std3`, `0` `sorry`) wire-decoding proofs for `Ref/Slvs2.lean` &
`Spec/Slvs2Wire.lean`:
1. `Slvs2Problem.dagValid`, `Slvs2Problem.findFree?_freeIdx`, `Slvs2Problem.findFree?_fixed`,
   `slvs2BoxXIv_free`, `slvs2BoxXIv_fixed`.
2. `slvs2CheckHeader_sound`, `slvs2CheckNodeWord_sound`, `slvs2CheckPayload_sound`,
   `decodeSlvs2Words_valid`, `decodeSlvs2Words_extract`.
3. Backward-compatibility theorem `decodeSlvs1Bytes_to_decodeSlvs2Bytes`: every valid `SLVS1` v1
   tape decodes identically under `SLVS2` with `isV2 = false` and
   `P2.toSlvs2Dag = Slvs2Dag.ofSlvsDag P1.toSlvsDag`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec

public section

theorem slvs2Problem_dagValid {P : Slvs2Problem} (hV : P.Valid) :
    Slvs2DagValid P.toSlvs2Dag := by
  intro i
  have h := (hV.hnodes i).2
  dsimp only [Slvs2Problem.toSlvs2Dag]
  cases hop : (P.nodes i).op <;> simp only [hop] at h ⊢
  · exact h.1
  · exact h.1
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1

theorem slvs2Problem_findFree?_freeIdx {P : Slvs2Problem} (hInj : Function.Injective P.freeIdx)
    (c : Fin P.mEqs) : P.findFree? (P.freeIdx c) = some c := by
  unfold Slvs2Problem.findFree?
  cases h : (List.finRange P.mEqs).find? (fun c' => P.freeIdx c' == P.freeIdx c) with
  | none =>
    have hfalse := List.find?_eq_none.mp h c (List.mem_finRange c)
    simp at hfalse
  | some c' =>
    have hbeq := List.find?_some (p := fun c' => P.freeIdx c' == P.freeIdx c) h
    have heq : P.freeIdx c' = P.freeIdx c := eq_of_beq hbeq
    rw [hInj heq]

theorem slvs2Problem_findFree?_fixed (P : Slvs2Problem) (k : Fin P.nVars)
    (hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k) :
    P.findFree? k = none := by
  unfold Slvs2Problem.findFree?
  exact List.find?_eq_none.mpr fun c _ => by simp [beq_iff_eq, hfix c]

theorem slvs2BoxXIv_free {P : Slvs2Problem} (hInj : Function.Injective P.freeIdx)
    (useBoxRad : Bool) (c : Fin P.mEqs) :
    slvs2BoxXIv P useBoxRad (P.freeIdx c) =
      if useBoxRad then ⟨P.xStar (P.freeIdx c) - P.boxRad c, P.xStar (P.freeIdx c) + P.boxRad c⟩
      else KrawIv.point (P.xStar (P.freeIdx c)) := by
  unfold slvs2BoxXIv
  rw [slvs2Problem_findFree?_freeIdx hInj c]

theorem slvs2BoxXIv_fixed (P : Slvs2Problem) (useBoxRad : Bool) (k : Fin P.nVars)
    (hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k) :
    slvs2BoxXIv P useBoxRad k = ⟨P.xStar k - P.xRad k, P.xStar k + P.xRad k⟩ := by
  unfold slvs2BoxXIv
  rw [slvs2Problem_findFree?_fixed P k hfix]

theorem slvs2CheckNodeWord_sound {ws : List (BitVec 64)} {isV2 : Bool} {nVars nConsts i : Nat}
    (h : slvs2CheckNodeWord ws (if isV2 then 12 else 8) nVars nConsts i = true) :
    (slvs2ExtractNode ws i).ValidWireAt isV2 nVars nConsts i := by
  unfold slvs2CheckNodeWord at h
  unfold slvs2ExtractNode Slvs2Node.ValidWireAt
  dsimp only at h ⊢
  generalize hop : slvs2GetU32 ws 8 (4 * i) = op at h ⊢
  by_cases hbad : (slvs2GetU32 ws 8 (4 * i + 3) != 0 || op > (if isV2 then 12 else 8)) = true
  · rw [hbad] at h; cases h
  · rw [ite_eq_right hbad] at h
    have hopLe : op ≤ (if isV2 then 12 else 8) := by
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad; omega
    have hv1 : isV2 = false → op ≤ 8 := fun hf => by rw [hf] at hopLe; exact hopLe
    match op with
    | 0 =>
      exact ⟨fun _ => by decide, by simp [Slvs2Op.ofNat?] at h ⊢; exact h⟩
    | 1 =>
      exact ⟨fun _ => by decide, by simp [Slvs2Op.ofNat?] at h ⊢; exact h⟩
    | 2 | 3 | 4 | 5 =>
      exact ⟨fun _ => by decide, by simp [Slvs2Op.ofNat?] at h ⊢; exact h⟩
    | 6 | 7 | 8 =>
      exact ⟨fun _ => by decide, by simp [Slvs2Op.ofNat?] at h ⊢; exact h⟩
    | 9 | 10 | 11 | 12 =>
      exact ⟨fun hf => absurd (hv1 hf) (by omega), by simp [Slvs2Op.ofNat?] at h ⊢; exact h⟩
    | _ + 13 => cases isV2 <;> simp at hopLe

theorem slvs2CheckHeader_sound {ws : List (BitVec 64)} (h : slvs2CheckHeader ws = true) :
    let magic := slvs2GetU32 ws 0 0
    let ver := slvs2GetU32 ws 0 1
    let flags := slvs2GetU32 ws 0 2
    let nVars := slvs2GetU32 ws 0 3
    let mEqs := slvs2GetU32 ws 0 4
    let nNodes := slvs2GetU32 ws 0 5
    let nConsts := slvs2GetU32 ws 0 6
    let nGuards := slvs2GetU32 ws 0 7
    let epsBits := ws.getD 4 0#64
    let kmaxBits := ws.getD 5 0#64
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    ((magic = slvs2MagicV1 ∧ ver = slvs2VersionV1) ∨ (magic = slvs2Magic ∧ ver = slvs2Version)) ∧
    flags < 4 ∧
    (1 ≤ nVars ∧ nVars ≤ slvs2MaxVars) ∧
    (1 ≤ mEqs ∧ mEqs ≤ slvs2MaxEqs ∧ mEqs ≤ nVars) ∧
    (1 ≤ nNodes ∧ nNodes ≤ slvs2MaxNodes) ∧
    nConsts ≤ slvs2MaxConsts ∧
    ((boxGdt = true → nGuards ≤ slvs2MaxGuards) ∧ (boxGdt = false → nGuards = 0)) ∧
    (ws.length * 8 = slvs2ExpectedBytes flags nVars mEqs nNodes nConsts nGuards) ∧
    0 ≤ f64BitsToRat epsBits ∧
    ((resOnly = false → 0 < f64BitsToRat kmaxBits) ∧
      0 ≤ f64BitsToRat kmaxBits ∧ f64BitsToRat kmaxBits < 1) := by
  unfold slvs2CheckHeader at h
  by_cases hlt : ws.length < 8
  · rw [ite_eq_left hlt] at h; cases h
  · rw [ite_eq_right hlt] at h
    dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    have hmv : (slvs2GetU32 ws 0 0 = slvs2MagicV1 ∧ slvs2GetU32 ws 0 1 = slvs2VersionV1) ∨
        (slvs2GetU32 ws 0 0 = slvs2Magic ∧ slvs2GetU32 ws 0 1 = slvs2Version) := by
      rcases Bool.or_eq_true_iff.mp h.1.1.1.1.1.1.1.1.1.1.1 with h1 | h2
      · left; exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1,
          of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2⟩
      · right; exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h2).1,
          of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2⟩
    refine ⟨hmv,
      of_decide_eq_true h.1.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.2,
      ⟨fun hbg => by
          have hg := h.1.1.1.1.2; rw [ite_eq_left hbg] at hg; exact of_decide_eq_true hg,
       fun hnb => by
          have hg := h.1.1.1.1.2; rw [ite_eq_right (by rw [hnb]; decide)] at hg
          exact of_decide_eq_true hg⟩,
      (of_decide_eq_true h.1.1.1.2).2.2,
      slvs1_f64BitsToRat_nonneg h.1.1.2,
      ⟨fun hnr => by
          have hk := h.1.2; rw [ite_eq_right (by rw [hnr]; decide)] at hk
          exact slvs1_f64BitsToRat_pos hk,
       (slvs1_f64BitsToRat_lt_one h.2).1,
       (slvs1_f64BitsToRat_lt_one h.2).2⟩⟩

theorem slvs2CheckPayload_sound {ws : List (BitVec 64)}
    {isV2 : Bool} {flags nVars mEqs nNodes nConsts nGuards : Nat}
    (h : slvs2CheckPayload ws (if isV2 then 12 else 8) flags nVars mEqs nNodes nConsts nGuards =
      true) :
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    let wConsts := 8 + 2 * nNodes
    let wEq := wConsts + nConsts
    let mU32Words := slvs2Align8 (4 * mEqs) / 8
    let wFree := wEq + mU32Words
    let wXStar := wFree + mU32Words
    let wBRad := wXStar + nVars
    let wRMat := wBRad + mEqs
    let wXRad := wRMat + (if resOnly then 0 else mEqs * mEqs)
    let wGuard := wXRad + (if boxGdt then nVars else 0)
    (∀ i : Fin nNodes, (slvs2ExtractNode ws i.val).ValidWireAt isV2 nVars nConsts i.val) ∧
    (∀ r : Fin mEqs, slvs2GetU32 ws wEq r.val < nNodes) ∧
    (∀ c : Fin mEqs, slvs2GetU32 ws wFree c.val < nVars) ∧
    (∀ c1 c2 : Fin mEqs, slvs2GetU32 ws wFree c1.val = slvs2GetU32 ws wFree c2.val → c1 = c2) ∧
    (∀ c : Fin mEqs,
      (resOnly = false → 0 < f64BitsToRat (ws.getD (wBRad + c.val) 0#64)) ∧
      0 ≤ f64BitsToRat (ws.getD (wBRad + c.val) 0#64)) ∧
    (∀ k : Fin nVars,
      0 ≤ (if boxGdt then f64BitsToRat (ws.getD (wXRad + k.val) 0#64) else 0)) ∧
    (∀ c : Fin mEqs,
      (if boxGdt then f64BitsToRat (ws.getD (wXRad + slvs2GetU32 ws wFree c.val) 0#64) else 0) =
        0) ∧
    (boxGdt = true → ∀ g : Fin nGuards, slvs2GetU32 ws wGuard g.val < nNodes) := by
  unfold slvs2CheckPayload slvs2CheckPayloadCore slvs2CheckPayloadBaseVecs
    slvs2CheckPayloadGdtVecs at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  have hC := h.1.1; have hB := h.1.2; have hG := h.2
  refine ⟨fun i => slvs2CheckNodeWord_sound (slvs1_allFin_sound _ hC.1.1.1.1 i),
    fun r => of_decide_eq_true (slvs1_allFin_sound _ hC.1.1.2 r),
    fun c => of_decide_eq_true (slvs1_allFin_sound _ hC.1.2 c),
    fun c1 c2 heq => of_decide_eq_true
      (slvs1_allFin_sound _ (slvs1_allFin_sound _ hC.2 c1) c2) heq,
    fun c => by
      have hc := slvs1_allFin_sound _ hB.1.2 c
      by_cases hro : (flags % 2 == 1) = true
      · rw [ite_eq_left hro] at hc
        exact ⟨fun hf => absurd hro (by rw [hf]; decide), slvs1_f64BitsToRat_nonneg hc⟩
      · rw [ite_eq_right hro] at hc
        have hp := slvs1_f64BitsToRat_pos hc
        exact ⟨fun _ => hp, Rat.le_of_lt hp⟩,
    fun k => by
      by_cases hbg : ((flags / 2) % 2 == 1) = true
      · rw [ite_eq_left hbg]; rw [ite_eq_left hbg] at hG
        simp only [Bool.and_eq_true] at hG
        exact slvs1_f64BitsToRat_nonneg (slvs1_allFin_sound _ hG.1.1 k)
      · rw [ite_eq_right hbg]; decide,
    fun c => by
      by_cases hbg : ((flags / 2) % 2 == 1) = true
      · rw [ite_eq_left hbg]; rw [ite_eq_left hbg] at hG
        simp only [Bool.and_eq_true] at hG
        exact slvs1_f64BitsToRat_zero (slvs1_allFin_sound _ hG.1.2 c)
      · rw [ite_eq_right hbg],
    fun hbg g => by
      rw [ite_eq_left hbg] at hG ⊢
      simp only [Bool.and_eq_true] at hG
      exact of_decide_eq_true (slvs1_allFin_sound _ hG.2 g)⟩

/-- Any decoded `Slvs2Problem` from `decodeSlvs2Words` satisfies `P.Valid` and matches every wire
header/payload field verbatim. -/
theorem decodeSlvs2Words_valid_and_extract {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hDec : decodeSlvs2Words ws = some P) :
    P.Valid ∧
    slvs2CheckHeader ws = true ∧
    slvs2CheckPayload ws (if P.isV2 then 12 else 8) P.flags P.nVars P.mEqs P.nNodes P.nConsts
      P.nGuards = true ∧
    P.isV2 = (slvs2GetU32 ws 0 0 == slvs2Magic) ∧
    P.flags = slvs2GetU32 ws 0 2 ∧
    P.nVars = slvs2GetU32 ws 0 3 ∧
    P.mEqs = slvs2GetU32 ws 0 4 ∧
    P.nNodes = slvs2GetU32 ws 0 5 ∧
    P.nConsts = slvs2GetU32 ws 0 6 ∧
    P.nGuards = slvs2GetU32 ws 0 7 ∧
    ws.length * 8 = slvs2ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards ∧
    ws.length < 2 ^ 56 ∧
    P.epsRes = f64BitsToRat (ws.getD 4 0#64) ∧
    P.kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
    (∀ i : Fin P.nNodes, P.nodes i = slvs2ExtractNode ws i.val) ∧
    (∀ k : Fin P.nConsts, P.consts k = f64BitsToRat (ws.getD (8 + 2 * P.nNodes + k.val) 0#64)) ∧
    (let wEq := 8 + 2 * P.nNodes + P.nConsts
     let mU32 := slvs2Align8 (4 * P.mEqs) / 8
     let wFree := wEq + mU32
     let wXStar := wFree + mU32
     let wBRad := wXStar + P.nVars
     let wRMat := wBRad + P.mEqs
     let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
     let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
     (∀ r : Fin P.mEqs, (P.eqRoots r).val = slvs2GetU32 ws wEq r.val) ∧
     (∀ c : Fin P.mEqs, (P.freeIdx c).val = slvs2GetU32 ws wFree c.val) ∧
     (∀ v : Fin P.nVars, P.xStar v = f64BitsToRat (ws.getD (wXStar + v.val) 0#64) ∧
       f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64) = true) ∧
     (∀ c : Fin P.mEqs, P.boxRad c = f64BitsToRat (ws.getD (wBRad + c.val) 0#64) ∧
       slvs2F64IsNonneg (ws.getD (wBRad + c.val) 0#64) = true) ∧
     (P.resOnly = false → ∀ r c : Fin P.mEqs,
       P.rMat r c = f64BitsToRat (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) ∧
       f64BitsIsFinite (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) = true) ∧
     (P.boxGdt = true → ∀ k : Fin P.nVars,
       P.xRad k = f64BitsToRat (ws.getD (wXRad + k.val) 0#64) ∧
       slvs2F64IsNonneg (ws.getD (wXRad + k.val) 0#64) = true) ∧
     (P.boxGdt = true → ∀ g : Fin P.nGuards,
       (P.guardRoots g).val = slvs2GetU32 ws wGuard g.val)) := by
  unfold decodeSlvs2Words at hDec
  by_cases hhdr : slvs2CheckHeader ws = true
  · rw [ite_eq_left hhdr] at hDec; dsimp only at hDec
    have hH := slvs2CheckHeader_sound hhdr
    have hnn : 0 < slvs2GetU32 ws 0 5 := by have := hH.2.2.2.2.1; omega
    have hnv : 0 < slvs2GetU32 ws 0 3 := by have := hH.2.2.1; omega
    rw [dite_eq_left hnn, dite_eq_left hnv] at hDec
    by_cases hpay : slvs2CheckPayload ws
        (if (slvs2GetU32 ws 0 0 == slvs2Magic) then 12 else 8)
        (slvs2GetU32 ws 0 2) (slvs2GetU32 ws 0 3) (slvs2GetU32 ws 0 4)
        (slvs2GetU32 ws 0 5) (slvs2GetU32 ws 0 6) (slvs2GetU32 ws 0 7) = true
    · rw [ite_eq_left hpay] at hDec; cases hDec
      have hP := slvs2CheckPayload_sound hpay
      have hpayCopy := hpay
      unfold slvs2CheckPayload slvs2CheckPayloadBaseVecs slvs2CheckPayloadGdtVecs at hpayCopy
      simp only [Bool.and_eq_true] at hpayCopy
      have hB := hpayCopy.1.2
      have hG := hpayCopy.2
      have hEqVal : ∀ r : Fin (slvs2GetU32 ws 0 4),
          (if h : slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6) r.val <
              slvs2GetU32 ws 0 5
           then (⟨_, h⟩ : Fin (slvs2GetU32 ws 0 5)) else ⟨0, hnn⟩).val =
          slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6) r.val := fun r => by
        rw [dite_eq_left (hP.2.1 r)]
      have hFreeVal : ∀ c : Fin (slvs2GetU32 ws 0 4),
          (if h : slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
              slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c.val < slvs2GetU32 ws 0 3
           then (⟨_, h⟩ : Fin (slvs2GetU32 ws 0 3)) else ⟨0, hnv⟩).val =
          slvs2GetU32 ws (8 + 2 * slvs2GetU32 ws 0 5 + slvs2GetU32 ws 0 6 +
            slvs2Align8 (4 * slvs2GetU32 ws 0 4) / 8) c.val := fun c => by
        rw [dite_eq_left (hP.2.2.1 c)]
      have hwsLt : ws.length < 2 ^ 56 := by
        have hlen := hH.2.2.2.2.2.2.2.1
        have hnv' := hH.2.2.1; have hme' := hH.2.2.2.1
        have hnn' := hH.2.2.2.2.1; have hnc' := hH.2.2.2.2.2.1
        have hng' := hH.2.2.2.2.2.2.1
        have hexp : slvs2ExpectedBytes (slvs2GetU32 ws 0 2) (slvs2GetU32 ws 0 3)
            (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5) (slvs2GetU32 ws 0 6)
            (slvs2GetU32 ws 0 7) < 2 ^ 56 * 8 := by
          unfold slvs2ExpectedBytes slvs2PayloadBytesRaw slvs2Align8
          split
          · have h1 : slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4 ≤ 2048 * 2048 :=
              Nat.mul_le_mul hme'.2.1 hme'.2.1
            have h8m : 8 * slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4 ≤ 8 * (2048 * 2048) := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 h1
            have h2 : slvs2GetU32 ws 0 7 ≤ 2048 := by
              by_cases hbg : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true
              · exact hng'.1 hbg
              · have := hng'.2 (Bool.eq_false_iff.mpr hbg); omega
            dsimp only [slvs2HdrBytes, slvs2MaxVars, slvs2MaxEqs, slvs2MaxNodes, slvs2MaxConsts,
              slvs2MaxGuards] at hnv' hme' hnn' hnc' hng' ⊢
            have h8m' : 8 * slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4 ≤ 33554432 := by omega
            by_cases h1' : (slvs2GetU32 ws 0 2 % 2 == 1) = true <;>
            by_cases h2' : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true <;>
            by_cases h3' : 0 < slvs2GetU32 ws 0 7 <;>
            simp only [h1', h2', h3', ↓reduceIte, Bool.false_eq_true] <;> omega
          · omega
        omega
      refine ⟨{
        hflags := ⟨hH.2.1, rfl, rfl⟩
        hnVars := hH.2.2.1
        hmEqs := hH.2.2.2.1
        hnNodes := hH.2.2.2.2.1
        hnConsts := hH.2.2.2.2.2.1
        hnGuards := hH.2.2.2.2.2.2.1
        hepsRes := hH.2.2.2.2.2.2.2.2.1
        hkappaMax := hH.2.2.2.2.2.2.2.2.2
        hnodes := hP.1
        hfreeInj := fun c1 c2 heq => by
          have hv := congrArg Fin.val heq
          rw [hFreeVal c1, hFreeVal c2] at hv
          exact hP.2.2.2.1 c1 c2 hv
        hboxRad := hP.2.2.2.2.1
        hxRad := ⟨hP.2.2.2.2.2.1,
          fun hnb _ => by
            have hnb' : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = false := hnb
            change (if ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true then _ else 0) = 0
            rw [hnb']; rfl,
          fun c => by
            dsimp only; rw [hFreeVal c]; exact hP.2.2.2.2.2.2.1 c⟩
      }, hhdr, hpay, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hH.2.2.2.2.2.2.2.1, hwsLt, rfl, rfl,
        fun _ => rfl, fun _ => rfl,
        hEqVal, hFreeVal,
        fun v => ⟨rfl, slvs1_allFin_sound _ hB.1.1 v⟩,
        fun c => ⟨rfl, by
          have hc := slvs1_allFin_sound _ hB.1.2 c
          by_cases hro : (slvs2GetU32 ws 0 2 % 2 == 1) = true
          · rw [ite_eq_left hro] at hc; exact hc
          · rw [ite_eq_right hro] at hc
            unfold slvs2F64IsPos at hc; unfold slvs2F64IsNonneg
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
            exact ⟨hc.1.1, Or.inr hc.1.2⟩⟩,
        fun hnr r c => by
          have hro : (slvs2GetU32 ws 0 2 % 2 == 1) = false := hnr
          have hrm := hB.2; rw [ite_eq_right (by rw [hro]; decide)] at hrm
          have idxLt : r.val * slvs2GetU32 ws 0 4 + c.val <
              slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4 := by
            have h1 : (r.val + 1) * slvs2GetU32 ws 0 4 ≤
                slvs2GetU32 ws 0 4 * slvs2GetU32 ws 0 4 :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt r.isLt)
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt _) h1
          exact ⟨by simp only [hro, Bool.false_eq_true, ↓reduceIte],
            slvs1_allFin_sound _ hrm ⟨r.val * slvs2GetU32 ws 0 4 + c.val, idxLt⟩⟩,
        fun hbg k => by
          have hbg' : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true := hbg
          rw [ite_eq_left hbg'] at hG; simp only [Bool.and_eq_true] at hG
          exact ⟨by simp only [hbg', ↓reduceIte], slvs1_allFin_sound _ hG.1.1 k⟩,
        fun hbg g => by
          have hbg' : ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true := hbg
          have hglt := hP.2.2.2.2.2.2.2 hbg' g
          change (if ((slvs2GetU32 ws 0 2 / 2) % 2 == 1) = true then
            if h : _ < _ then (⟨_, h⟩ : Fin _) else ⟨0, hnn⟩ else ⟨0, hnn⟩).val = _
          rw [ite_eq_left hbg', dite_eq_left hglt]⟩
    · rw [ite_eq_right hpay] at hDec; cases hDec
  · rw [ite_eq_right hhdr] at hDec; cases hDec

/-- Backward compatibility: any valid `SLVS1` v1 word stream decodes under `SLVS2` with
`isV2 = false` and exact DAG equivalence `P2.toSlvs2Dag = Slvs2Dag.ofSlvsDag P1.toSlvsDag`. -/
theorem decodeSlvs1Words_to_decodeSlvs2Words {ws : List (BitVec 64)} {P1 : Slvs1Problem}
    (h1 : decodeSlvs1Words ws = some P1) :
    ∃ P2 : Slvs2Problem,
      decodeSlvs2Words ws = some P2 ∧
      P2.isV2 = false ∧
      P2.toSlvs2Dag = Slvs2Dag.ofSlvsDag P1.toSlvsDag := by
  unfold decodeSlvs1Words at h1
  by_cases hhdr1 : slvs1CheckHeader ws = true
  · rw [dite_eq_left hhdr1] at h1; dsimp only at h1
    by_cases hpay1 : slvs1CheckPayload ws (slvs1GetU32 ws 0 2) (slvs1GetU32 ws 0 3)
        (slvs1GetU32 ws 0 4) (slvs1GetU32 ws 0 5) (slvs1GetU32 ws 0 6)
        (slvs1GetU32 ws 0 7) = true
    · rw [dite_eq_left hpay1] at h1; cases h1
      have hhdr2 : slvs2CheckHeader ws = true := by
        unfold slvs1CheckHeader at hhdr1; unfold slvs2CheckHeader
        by_cases h8 : ws.length < 8
        · rw [ite_eq_left h8] at hhdr1; cases hhdr1
        · rw [ite_eq_right h8] at hhdr1 ⊢
          simp only [Bool.and_eq_true] at hhdr1 ⊢
          rcases hhdr1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩,
            ha9⟩, ha10⟩, ha11⟩, ha12⟩, ha13⟩
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨ha1, ha2⟩)),
            ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩, ha9⟩, ha10⟩, ha11⟩, ha12⟩, ha13⟩
      have hmag : slvs2GetU32 ws 0 0 = slvs2MagicV1 := by
        unfold slvs1CheckHeader at hhdr1
        by_cases h8 : ws.length < 8
        · rw [ite_eq_left h8] at hhdr1; cases hhdr1
        · rw [ite_eq_right h8] at hhdr1; simp only [Bool.and_eq_true] at hhdr1
          exact of_decide_eq_true hhdr1.1.1.1.1.1.1.1.1.1.1.1.1
      have hisV2 : (slvs2GetU32 ws 0 0 == slvs2Magic) = false := by rw [hmag]; decide
      have hH := slvs2CheckHeader_sound hhdr2
      have hnn : 0 < slvs2GetU32 ws 0 5 := by have := hH.2.2.2.2.1; omega
      have hnv : 0 < slvs2GetU32 ws 0 3 := by have := hH.2.2.1; omega
      have hpay2 : slvs2CheckPayload ws 8 (slvs2GetU32 ws 0 2) (slvs2GetU32 ws 0 3)
          (slvs2GetU32 ws 0 4) (slvs2GetU32 ws 0 5) (slvs2GetU32 ws 0 6)
          (slvs2GetU32 ws 0 7) = true := hpay1
      cases hDec : decodeSlvs2Words ws with
      | none =>
        exfalso
        unfold decodeSlvs2Words at hDec
        rw [ite_eq_left hhdr2] at hDec
        simp only [hisV2, Bool.false_eq_true, ↓reduceIte] at hDec
        rw [dite_eq_left hnn, dite_eq_left hnv, ite_eq_left hpay2] at hDec
        cases hDec
      | some P2 =>
        refine ⟨P2, rfl, ?_⟩
        unfold decodeSlvs2Words at hDec
        rw [ite_eq_left hhdr2] at hDec
        simp only [hisV2, Bool.false_eq_true, ↓reduceIte] at hDec
        rw [dite_eq_left hnn, dite_eq_left hnv, ite_eq_left hpay2] at hDec
        cases hDec
        refine ⟨rfl, ?_⟩
        dsimp only [Slvs2Problem.toSlvs2Dag, Slvs1Problem.toSlvsDag, Slvs2Dag.ofSlvsDag]
        congr 1; funext i
        have hcw := slvs1_allFin_sound _ (by
          unfold slvs1CheckPayload slvs1CheckPayloadCore at hpay1
          simp only [Bool.and_eq_true] at hpay1; exact hpay1.1.1.1.1.1.1) i
        have hopLe : slvs1GetU32 ws 8 (4 * i.val) ≤ 8 := by
          unfold slvs1CheckNodeWord at hcw; dsimp only at hcw
          by_cases hbad : (slvs1GetU32 ws 8 (4 * i.val + 3) != 0 ||
              slvs1GetU32 ws 8 (4 * i.val) > 8) = true
          · rw [hbad] at hcw; cases hcw
          · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad; omega
        unfold slvs2ExtractNode slvs1ExtractNode
        change ({ op := (Slvs2Op.ofNat? (slvs1GetU32 ws 8 (4 * i.val))).getD .const,
                  a := slvs1GetU32 ws 8 (4 * i.val + 1),
                  b := slvs1GetU32 ws 8 (4 * i.val + 2) } : Slvs2Node) =
          { op := Slvs2Op.ofSlvsOp ((SlvsOp.ofNat? (slvs1GetU32 ws 8 (4 * i.val))).getD .const),
            a := slvs1GetU32 ws 8 (4 * i.val + 1),
            b := slvs1GetU32 ws 8 (4 * i.val + 2) }
        match h : slvs1GetU32 ws 8 (4 * i.val) with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
        | _ + 9 => omega
    · rw [dite_eq_right hpay1] at h1; cases h1
  · rw [dite_eq_right hhdr1] at h1; cases h1

/-- Byte-level `SLVS1` v1 backward-compatibility theorem for `decodeSlvs2Bytes`. -/
theorem decodeSlvs1Bytes_to_decodeSlvs2Bytes {bs : List UInt8} {P1 : Slvs1Problem}
    (h1 : decodeSlvs1Bytes bs = some P1) :
    ∃ P2 : Slvs2Problem,
      decodeSlvs2Bytes bs = some P2 ∧
      P2.isV2 = false ∧
      P2.toSlvs2Dag = Slvs2Dag.ofSlvsDag P1.toSlvsDag := by
  unfold decodeSlvs1Bytes at h1
  unfold decodeSlvs2Bytes
  cases hws : slvs1BytesToWords64 bs with
  | none => rw [hws] at h1; cases h1
  | some ws =>
    rw [hws] at h1
    obtain ⟨P2, h2, hv1, hdag⟩ := decodeSlvs1Words_to_decodeSlvs2Words h1
    have hwsEq : slvs2BytesToWords64 bs = some ws := hws
    rw [hwsEq]
    exact ⟨P2, h2, hv1, hdag⟩

end

#assert_std3 slvs2Problem_dagValid
#assert_std3 slvs2Problem_findFree?_freeIdx
#assert_std3 slvs2Problem_findFree?_fixed
#assert_std3 slvs2BoxXIv_free
#assert_std3 slvs2BoxXIv_fixed
#assert_std3 slvs2CheckNodeWord_sound
#assert_std3 slvs2CheckHeader_sound
#assert_std3 slvs2CheckPayload_sound
#assert_std3 decodeSlvs2Words_valid_and_extract
#assert_std3 decodeSlvs1Words_to_decodeSlvs2Words
#assert_std3 decodeSlvs1Bytes_to_decodeSlvs2Bytes

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
