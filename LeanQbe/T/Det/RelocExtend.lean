/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.DetTactics

/-!
# Region-Extension Monotonicity (`Fn.relocCheck_extendRegions`)

Proves that appending extra regions (`⟨cfg.regions ++ extra⟩`) preserves `Fn.relocCheck`,
`Fn.relocCheckTbl`, `Fn.relocCheckEntry`, and `Module.relocCheck` without re-running `t_kernel_rfl`.
This lets Vibesat (5-region config) reuse all 413 Kissat leaf relocation certificates in 1 line.
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

private theorem listGet?_append_left' {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → listGet? (xs ++ ys) i = listGet? xs i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, hi => listGet?_append_left' xs ys i (Nat.lt_of_succ_lt_succ hi)

private theorem extend_regionSpec {cfg : RelocCfg} {extra : List RegionSpec} {r : RegionId}
    (hr : r < cfg.numRegions) :
    (RelocCfg.mk (cfg.regions ++ extra)).regionSpec r = cfg.regionSpec r := by
  unfold RelocCfg.regionSpec
  rw [listGet?_append_left' cfg.regions extra r hr]

private theorem extend_numRegions_lt {cfg : RelocCfg} {extra : List RegionSpec} {r : RegionId}
    (hr : r < cfg.numRegions) : r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions :=
  Nat.lt_of_lt_of_le hr (by
    dsimp only [RelocCfg.numRegions]; rw [List.length_append]; exact Nat.le_add_right _ _)

private theorem extend_struct? {cfg : RelocCfg} {extra : List RegionSpec} {r : RegionId}
    (hr : r < cfg.numRegions) :
    (RelocCfg.mk (cfg.regions ++ extra)).struct? r = cfg.struct? r := by
  unfold RelocCfg.struct?; rw [extend_regionSpec hr]

private theorem extend_alignLog2 {cfg : RelocCfg} {extra : List RegionSpec} {r : RegionId}
    (hr : r < cfg.numRegions) :
    (RelocCfg.mk (cfg.regions ++ extra)).alignLog2 r = cfg.alignLog2 r := by
  unfold RelocCfg.alignLog2; rw [extend_regionSpec hr]

private theorem extend_isScalarRegion {cfg : RelocCfg} {extra : List RegionSpec} {r : RegionId}
    (hr : r < cfg.numRegions) :
    (RelocCfg.mk (cfg.regions ++ extra)).isScalarRegion r = cfg.isScalarRegion r := by
  unfold RelocCfg.isScalarRegion; rw [extend_struct? hr]

private theorem extend_maxHdrOff {cfg : RelocCfg} {extra : List RegionSpec} {r : RegionId}
    (hr : r < cfg.numRegions) :
    maxHdrOff ⟨cfg.regions ++ extra⟩ r = maxHdrOff cfg r := by
  unfold maxHdrOff; rw [extend_struct? hr]

theorem RKind.le_extendRegions {cfg : RelocCfg} {extra : List RegionSpec} {t : Ty}
    {k₁ k₂ : RKind} (h : k₁.le cfg t k₂ = true) :
    k₁.le ⟨cfg.regions ++ extra⟩ t k₂ = true := by
  unfold RKind.le at h ⊢
  split at h <;> try exact h
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, extend_numRegions_lt h.2⟩

private theorem checkArgSubtypes_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {nv : Nat} {env : Trie VarInfo} :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List RKind},
      checkArgSubtypes cfg nv env args ks = true →
      checkArgSubtypes ⟨cfg.regions ++ extra⟩ nv env args ks = true
  | [], (), [], _ => rfl
  | [], (), _ :: _, h | _ :: _, (_, _), [], h => by cases h
  | t :: _, (a, as), _ :: _, h => by
      dsimp only [checkArgSubtypes] at h ⊢
      peel1 h => vi hai
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨RKind.le_extendRegions h.1, checkArgSubtypes_extendRegions h.2⟩

private theorem checkAddPtrScal_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {ka kb kres : RKind} (h : checkAddPtrScal cfg ka kb = some kres) :
    checkAddPtrScal ⟨cfg.regions ++ extra⟩ ka kb = some kres := by
  unfold checkAddPtrScal at h ⊢
  split at h <;> try cases h
  · peel1 h => _ hc
    rw [ite_eq_left (extend_numRegions_lt hc), extend_maxHdrOff hc]; exact h
  · peel1 h => _ hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [extend_numRegions_lt hc.1, hc.2, h]
  all_goals
    peel1 h => _ hc
    rw [ite_eq_left (extend_numRegions_lt hc)]; exact h

private theorem checkAndPtrMask_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {kp kres : RKind} {m : Nat} (h : checkAndPtrMask cfg kp m = some kres) :
    checkAndPtrMask ⟨cfg.regions ++ extra⟩ kp m = some kres := by
  unfold checkAndPtrMask at h ⊢
  split at h <;> try cases h
  all_goals
    peel1 h => _ hr
    rw [ite_eq_left (extend_numRegions_lt hr), extend_alignLog2 hr]; exact h

private theorem isWrapPair_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {kl ks : RKind} (h : isWrapPair cfg kl ks = true) :
    isWrapPair ⟨cfg.regions ++ extra⟩ kl ks = true := by
  unfold isWrapPair at h ⊢
  split at h <;> try cases h
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    first | exact extend_numRegions_lt h | exact ⟨extend_numRegions_lt h.1, h.2⟩

private theorem wrapPair_not_nonWrap {cfg cfg' : RelocCfg} {o : CmpOp}
    {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (hw : isWrapPair cfg' ka kb = true ∨ isWrapPair cfg' kb ka = true) :
    (match o with
      | .eq | .ne => checkCmpBitsEqNe cfg o la lb ka kb
      | .ult | .ule | .ugt | .uge =>
          match boundedPtrRegion? ka, boundedPtrRegion? kb with
          | some r₁, some r₂ =>
              if r₁ < cfg.numRegions && r₁ == r₂ then
                let (tStrict, fStrict) := ordCmpRefs o r₁ la lb ka kb
                some ⟨.scal .any, tStrict, fStrict, none⟩
              else none
          | _, _ => none
      | _ => none) = some vi → False := by
  have h1 : ∀ {x y : RKind}, isWrapPair cfg' x y = true →
      checkCmpBitsEqNe cfg o la lb x y = none ∧
        checkCmpBitsEqNe cfg o la lb y x = none ∧
        (boundedPtrRegion? x = none ∨ boundedPtrRegion? y = none) := by
    intro x y hxy
    unfold isWrapPair at hxy; split at hxy <;> try cases hxy
    · simp [checkCmpBitsEqNe, boundedPtrRegion?, ptrRegion?]
    · simp [checkCmpBitsEqNe, boundedPtrRegion?, ptrRegion?]
    · simp [checkCmpBitsEqNe, boundedPtrRegion?, ptrRegion?]
    · next _ lo hi _ =>
      cases lo <;> cases hi <;> simp [checkCmpBitsEqNe, boundedPtrRegion?, ptrRegion?]
    · simp [checkCmpBitsEqNe, boundedPtrRegion?, ptrRegion?]
    · simp [checkCmpBitsEqNe, boundedPtrRegion?, ptrRegion?]
  intro h
  have ⟨he1, he2, hbnd⟩ := hw.elim (fun h' => h1 h')
    (fun h' => ⟨(h1 h').2.1, (h1 h').1, (h1 h').2.2.symm⟩)
  rcases hbnd with hbnd | hbnd <;> cases o <;> simp_all

private theorem checkCmpBitsEqNe_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {o : CmpOp} {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (h : checkCmpBitsEqNe cfg o la lb ka kb = some vi) :
    checkCmpBitsEqNe ⟨cfg.regions ++ extra⟩ o la lb ka kb = some vi := by
  unfold checkCmpBitsEqNe at h ⊢
  split at h
  all_goals
    first
    | (split at h
       · next hc =>
         first
         | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [extend_numRegions_lt (extra := extra) hc.1, hc.2,
              decide_true, Bool.and_self, ↓reduceIte]; exact h)
         | (simp only [extend_numRegions_lt (extra := extra) hc, ↓reduceIte]; exact h)
       · cases h)
    | (split at h
       · split at h
         · next hc =>
           first
           | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [extend_numRegions_lt (extra := extra) hc.1, hc.2,
                decide_true, Bool.and_self, ↓reduceIte]; exact h)
           | (simp only [extend_numRegions_lt (extra := extra) hc, ↓reduceIte]; exact h)
         · cases h
       · cases h)

private theorem checkCmpBits_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {n : Nat} {o : CmpOp} {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (h : checkCmpBits cfg n o la lb ka kb = some vi) :
    checkCmpBits ⟨cfg.regions ++ extra⟩ n o la lb ka kb = some vi := by
  unfold checkCmpBits at h ⊢
  split at h
  · exact h
  · peel1 h => _ hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    unfold checkCmpBitsNonScal at h ⊢
    split at h
    · next hw =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hw
      have hw' : (isUnsignedOrEqCmp o &&
          (isWrapPair ⟨cfg.regions ++ extra⟩ ka kb ||
            isWrapPair ⟨cfg.regions ++ extra⟩ kb ka)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨hw.1, hw.2.elim (Or.inl ∘ isWrapPair_extendRegions)
          (Or.inr ∘ isWrapPair_extendRegions)⟩
      simp only [hw', ↓reduceIte]; exact h
    · by_cases hw' : (isUnsignedOrEqCmp o &&
          (isWrapPair ⟨cfg.regions ++ extra⟩ ka kb ||
            isWrapPair ⟨cfg.regions ++ extra⟩ kb ka)) = true
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hw'
        exact False.elim (wrapPair_not_nonWrap hw'.2 h)
      · simp only [hw', Bool.false_eq_true, ↓reduceIte]
        cases o with
        | eq | ne => exact checkCmpBitsEqNe_extendRegions (extra := extra) h
        | ult | ule | ugt | uge =>
          dsimp only at h ⊢; peel1 h => r₁ hb1; peel1 h => r₂ hb2; peel1 h => _ hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [extend_numRegions_lt (extra := extra) hc.1, hc.2,
            decide_true, Bool.and_self, ↓reduceIte]; exact h
        | slt | sle | sgt | sge => cases h

private theorem checkOpCode_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {nv : Nat} {env : Trie VarInfo} {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup (Arg K) sig) {vis : List VarInfo}
    (h : checkOpCode cfg nv env code args = some vis) :
    checkOpCode ⟨cfg.regions ++ extra⟩ nv env code args = some vis := by
  cases code with
  | and t =>
    cases t <;> try exact h
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkOpCode] at h ⊢
    peel1 h => va hai
    cases hbi : argInfo nv env (.bits _) b with
    | none => rw [hbi] at h; rcases va with ⟨ka, _, _, _⟩; cases ka with
      | scal sa => cases sa <;> cases h
      | _ => cases h
    | some vb =>
      simp only [hbi] at h ⊢; rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
      (try dsimp only at h ⊢); split at h <;> try exact h
      all_goals
        peel1 h => _ hc; simp only [hc, ↓reduceIte]; peel1 h => k hk
        rw [checkAndPtrMask_extendRegions (extra := extra) hk]; exact h
  | add t =>
    cases t <;> try exact h
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkOpCode] at h ⊢
    peel1 h => va hai
    cases hbi : argInfo nv env (.bits _) b with
    | none => rw [hbi] at h; rcases va with ⟨ka, _, _, _⟩; cases ka <;> cases h
    | some vb =>
      simp only [hbi] at h ⊢; rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
      (try dsimp only at h ⊢); split at h <;> try exact h
      peel1 h => _ hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases h1 : checkAddPtrScal cfg _ _ with
      | some k => rw [h1] at h; rw [checkAddPtrScal_extendRegions (extra := extra) h1]; exact h
      | none =>
        rw [h1] at h; peel1 h => k h2
        have hnone : ∀ {k1 k2 k' k''},
            checkAddPtrScal ⟨cfg.regions ++ extra⟩ k1 k2 = some k' →
            checkAddPtrScal cfg k2 k1 = some k'' → False := by
          intro k1 k2 _ _ ha1 ha2; cases k1 <;> cases k2 <;> simp [checkAddPtrScal] at ha1 ha2
        cases h1' : checkAddPtrScal ⟨cfg.regions ++ extra⟩ _ _ with
        | none => rw [checkAddPtrScal_extendRegions (extra := extra) h2]; exact h
        | some _ => exact False.elim (hnone h1' h2)
  | sub t =>
    cases t <;> try exact h
    next n =>
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkOpCode] at h ⊢
    peel1 h => va hai
    cases hbi : argInfo nv env (.bits n) b with
    | none => rw [hbi] at h; rcases va with ⟨ka, _, _, _⟩; cases ka with
      | scal sa => cases sa <;> cases h
      | ptr _ bnd => cases bnd <;> cases h
      | _ => cases h
    | some vb =>
      simp only [hbi] at h ⊢; rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
      (try dsimp only at h ⊢)
      have hpd : ∀ (k1 k2 : RKind),
          (if (n == 64) = true then
            match ptrRegion? k1, ptrRegion? k2 with
            | some r₁, some r₂ =>
                if r₁ < cfg.numRegions && r₁ == r₂ then some [VarInfo.ofKind (.scal .any)]
                else none
            | _, _ => none
          else none) = some vis →
          (if (n == 64) = true then
            match ptrRegion? k1, ptrRegion? k2 with
            | some r₁, some r₂ =>
                if r₁ < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r₁ == r₂ then
                  some [VarInfo.ofKind (.scal .any)]
                else none
            | _, _ => none
          else none) = some vis := by
        intro k1 k2 hc
        peel1 hc => _ hn; simp only [hn, ↓reduceIte]
        peel1 hc => r₁ hp1; peel1 hc => r₂ hp2; peel1 hc => _ hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        simp only [extend_numRegions_lt (extra := extra) hr.1, hr.2,
          decide_true, Bool.and_self, ↓reduceIte]; exact hc
      split at h
      · exact h
      all_goals
        first
        | exact hpd _ _ h
        | (peel1 h => _ hc
           simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
           first
           | (simp only [hc.1.1.1, extend_numRegions_lt (extra := extra) hc.1.1.2, hc.1.2, hc.2,
                decide_true, Bool.and_self, ↓reduceIte]; exact h)
           | (simp only [hc.1.1, extend_numRegions_lt (extra := extra) hc.1.2, hc.2,
                decide_true, Bool.and_self, ↓reduceIte]; exact h)
           | (simp only [hc.1, extend_numRegions_lt (extra := extra) hc.2,
                decide_true, Bool.and_self, ↓reduceIte]; exact h))
        | cases h
  | cmp o t _ hm =>
    subst hm; cases t <;> try exact h
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkOpCode] at h ⊢
    peel1 h => va hai; peel1 h => vb hbi; peel1 h => vi hcb
    rw [checkCmpBits_extendRegions (extra := extra) hcb]; exact h
  | not t | shl t | lshr t | mul t => cases t <;> exact h
  | _ => exact h

private theorem checkOp_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {nv : Nat} {env : Trie VarInfo} {rs : List Ty} (op : Op K rs) {vis : List VarInfo}
    (h : checkOp cfg nv env op = some vis) :
    checkOp ⟨cfg.regions ++ extra⟩ nv env op = some vis := by
  unfold checkOp at h ⊢; peel1 h => _ hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact checkOpCode_extendRegions op.code op.args h

private theorem checkLoadAddrHdr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {ak rk : RKind} (h : checkLoadAddrHdr cfg t ak = some rk) :
    checkLoadAddrHdr ⟨cfg.regions ++ extra⟩ t ak = some rk := by
  unfold checkLoadAddrHdr at h ⊢; split at h <;> try cases h
  peel1 h => _ hr
  rw [ite_eq_left (extend_numRegions_lt hr), extend_struct? hr]; exact h

private theorem checkStoreAddrHdr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {vk ak : RKind} (h : checkStoreAddrHdr cfg t vk ak = true) :
    checkStoreAddrHdr ⟨cfg.regions ++ extra⟩ t vk ak = true := by
  unfold checkStoreAddrHdr at h ⊢; split at h <;> try cases h
  peel1 h => _ hr
  rw [ite_eq_left (extend_numRegions_lt hr), extend_struct? hr]
  peel1 h => sd hsd
  split at h <;> rename_i hsp
  · simp only [hsp, ↓reduceIte]; exact h
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    peel1 h => _ ht; simp only [ht, ↓reduceIte]; peel1 h => ck hhom
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨RKind.le_extendRegions h.1, h.2⟩

private theorem checkLoadAddr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {ak : RKind} {res : RKind × Option RKind}
    (h : checkLoadAddr cfg t ak = some res) :
    checkLoadAddr ⟨cfg.regions ++ extra⟩ t ak = some res := by
  unfold checkLoadAddr at h ⊢; split at h <;> try cases h
  · peel1 h => _ hr
    rw [ite_eq_left (extend_numRegions_lt hr), extend_struct? hr]
    cases hsd : cfg.struct? _ with
    | none => rw [hsd] at h; exact h
    | some _ =>
      rw [hsd] at h; dsimp only at h ⊢; peel1 h => rk hlh
      rw [checkLoadAddrHdr_extendRegions (extra := extra) hlh]; exact h
  all_goals
    peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [extend_numRegions_lt hc.1.1, extend_isScalarRegion hc.1.1, hc.1.2, hc.2, h]

private theorem checkStoreAddr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {vk ak : RKind} {refK? : Option RKind}
    (h : checkStoreAddr cfg t vk ak = some refK?) :
    checkStoreAddr ⟨cfg.regions ++ extra⟩ t vk ak = some refK? := by
  unfold checkStoreAddr at h ⊢; split at h <;> try cases h
  · peel1 h => _ hr
    rw [ite_eq_left (extend_numRegions_lt hr), extend_struct? hr]
    cases hsd : cfg.struct? _ with
    | none => rw [hsd] at h; exact h
    | some _ =>
      rw [hsd] at h; dsimp only at h ⊢; peel1 h => _ hs
      rw [ite_eq_left (checkStoreAddrHdr_extendRegions hs)]; exact h
  all_goals
    peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [extend_numRegions_lt hc.1.1.1, extend_isScalarRegion hc.1.1.1,
      hc.1.1.2, hc.1.2, hc.2, h]

mutual
theorem relocCheckFlatAux_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hid hid' : Nat}
    {hdrOnly : Bool} :
    (tf : TFlat rs) →
    relocCheckFlatAux cfg sigs hints retKinds ls nv env hid tf hdrOnly = some hid' →
    relocCheckFlatAux ⟨cfg.regions ++ extra⟩ sigs hints retKinds ls nv env hid tf hdrOnly =
      some hid'
  | .let_ op k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      peel1 h => vis hcop; rw [checkOp_extendRegions (extra := extra) op hcop]; dsimp only at h ⊢
      peel1 h => _ hl; simp only [hl, ↓reduceIte]; exact relocCheckFlatAux_extendRegions k h
  | .load t a k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => ai hai
      cases hdrOnly
      · (try dsimp only at h ⊢); peel1 h => p hld
        rw [checkLoadAddr_extendRegions (extra := extra) hld]
        exact relocCheckFlatAux_extendRegions k h
      · (try dsimp only at h ⊢); peel1 h => rk hld
        rw [checkLoadAddrHdr_extendRegions (extra := extra) hld]
        exact relocCheckFlatAux_extendRegions k h
  | .store (t := t) v a k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => vi hvi; peel1 h => ai hai
      cases hdrOnly
      · (try dsimp only at h ⊢); peel1 h => refK? hst
        rw [checkStoreAddr_extendRegions (extra := extra) hst]
        exact relocCheckFlatAux_extendRegions k h
      · (try dsimp only at h ⊢); peel1 h => _ hst
        rw [ite_eq_left (checkStoreAddrHdr_extendRegions hst)]
        exact relocCheckFlatAux_extendRegions k h
  | .call f _ args k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => sig hsig
      peel1 h => _ hc
      simp only [Bool.and_eq_true] at hc
      simp only [hc.1.1, hc.1.2, checkArgSubtypes_extendRegions (extra := extra) hc.2,
        Bool.and_self, ↓reduceIte]
      exact relocCheckFlatAux_extendRegions k h
  | .jnz c t e, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => ci hci; peel1 h => _ hsc
      simp only [hsc, ↓reduceIte]
      cases hkb : ci.knownBool with
      | some b =>
        simp only [hkb] at h ⊢
        cases b <;> (dsimp only at h ⊢; peel1 h => _ hp; simp only [hp, ↓reduceIte]; first
          | exact relocCheckFlatAux_extendRegions t h
          | exact relocCheckFlatAux_extendRegions e h)
      | none =>
        simp only [hkb] at h ⊢; peel1 h => hid1 ht
        rw [relocCheckFlatAux_extendRegions (extra := extra) t ht]
        exact relocCheckFlatAux_extendRegions e h
  | .jump j args, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => sp hlk
      peel1 h => _ hc
      simp only [Bool.and_eq_true] at hc
      simp [hc.1.1, hc.1.2, checkArgSubtypes_extendRegions (extra := extra) hc.2, h]
  | .ret vs', h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => _ hc
      simp only [Bool.and_eq_true] at hc
      simp [hc.1, checkArgSubtypes_extendRegions (extra := extra) hc.2, h]
  | .exit _ _, h | .hlt, h => h
  | .group bodies k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => frame hps
      peel1 h => hid2 hb
      rw [relocCheckBlocksAux_extendRegions (extra := extra) bodies hb]
      exact relocCheckFlatAux_extendRegions k h

theorem relocCheckBlocksAux_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hintId curHid hid' : Nat}
    {hdrOnly : Bool} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    relocCheckBlocksAux cfg sigs hints retKinds ls nv env hintId curHid bs hdrOnly = some hid' →
    relocCheckBlocksAux ⟨cfg.regions ++ extra⟩ sigs hints retKinds ls nv env
      hintId curHid bs hdrOnly = some hid'
  | [], .nil, h => h
  | ts :: _, .cons b bs, h => by
      unfold relocCheckBlocksAux at h ⊢
      cases hfind : hints.find? hintId <;> simp only [hfind] at h ⊢ <;>
        (peel1 h => _ hlen; simp only [hlen, ↓reduceIte]; peel1 h => nextHid hb
         rw [relocCheckFlatAux_extendRegions (extra := extra) b hb]
         exact relocCheckBlocksAux_extendRegions bs h)
end

/-- Appending extra regions preserves `Func.relocCheck` without re-running `t_kernel_rfl`. -/
theorem Func.relocCheck_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {hints : BlockHints} {as rs : List Ty} {sig : RelocSig}
    {f : Func as rs} (h : f.relocCheck cfg sigs hints sig = true) :
    f.relocCheck ⟨cfg.regions ++ extra⟩ sigs hints sig = true := by
  dsimp only [Func.relocCheck, relocCheckFlat] at h ⊢
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte]
    rcases Option.isSome_iff_exists.mp h with ⟨hid', haux⟩
    rw [relocCheckFlatAux_extendRegions (extra := extra) (reifyFunc f) haux]; rfl
  · cases h

/-- Appending extra regions preserves `Fn.relocCheck` without re-running `t_kernel_rfl`. -/
theorem Fn.relocCheck_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {hints : BlockHints} {sig : RelocSig} {fn : Fn}
    (h : fn.relocCheck cfg sigs hints sig = true) :
    fn.relocCheck ⟨cfg.regions ++ extra⟩ sigs hints sig = true :=
  Func.relocCheck_extendRegions h

/-- Appending extra regions preserves `Fn.relocCheckEntry` without re-running `t_kernel_rfl`. -/
theorem Fn.relocCheckEntry_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {hints : BlockHints} {sig : RelocSig} {fn : Fn}
    (h : fn.relocCheckEntry cfg sigs hints sig = true) :
    fn.relocCheckEntry ⟨cfg.regions ++ extra⟩ sigs hints sig = true := by
  dsimp only [Fn.relocCheckEntry, Func.relocCheckEntry, relocCheckEntryFlat] at h ⊢
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte]
    rcases Option.isSome_iff_exists.mp h with ⟨hid', haux⟩
    rw [relocCheckFlatAux_extendRegions (extra := extra) (reifyFunc fn.body) haux]; rfl
  · cases h

/-- Appending extra regions preserves `Fn.relocCheckTbl`. -/
theorem Fn.relocCheckTbl_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {tbl : SigTable} {hints : BlockHints} {fn : Fn}
    (h : fn.relocCheckTbl cfg tbl hints = true) :
    fn.relocCheckTbl ⟨cfg.regions ++ extra⟩ tbl hints = true := by
  dsimp only [Fn.relocCheckTbl] at h ⊢
  cases hlk : tbl.lookup fn.name with
  | none => rw [hlk] at h; cases h
  | some sig => rw [hlk] at h; exact Fn.relocCheck_extendRegions h

end

end LeanQbe.T
