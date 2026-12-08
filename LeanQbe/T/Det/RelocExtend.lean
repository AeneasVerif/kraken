/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck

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

theorem RKind.le_extendRegions {cfg : RelocCfg} {extra : List RegionSpec} {t : Ty}
    {k₁ k₂ : RKind} (h : k₁.le cfg t k₂ = true) :
    k₁.le ⟨cfg.regions ++ extra⟩ t k₂ = true := by
  cases k₁ with
  | scal s₁ =>
    cases k₂ with
    | optPtr r₂ b₂ =>
      cases s₁ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            dsimp only [RKind.le] at h ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
            exact ⟨h.1, extend_numRegions_lt h.2⟩
          | succ _ => cases h
        | succ _ => cases h
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases h
    | optHdr r₂ o₂ =>
      cases s₁ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            dsimp only [RKind.le] at h ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
            exact ⟨h.1, extend_numRegions_lt h.2⟩
          | succ _ => cases h
        | succ _ => cases h
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases h
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, extend_numRegions_lt h.2⟩
    | scal _ | ptr _ _ | hdr _ _ _ _ | wrapLimit _ => exact h
  | ptr _ b₁ =>
    cases k₂ with
    | optPtr _ b₂ => cases b₁ <;> cases b₂ <;> exact h
    | scal _ | ptr _ _ | hdr _ _ _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => exact h
  | hdr _ _ _ _ =>
    cases k₂ with
    | ptr _ b₂ => cases b₂ <;> exact h
    | optPtr _ b₂ => cases b₂ <;> exact h
    | scal _ | hdr _ _ _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => exact h
  | optHdr _ _ =>
    cases k₂ with
    | optPtr _ b₂ => cases b₂ <;> exact h
    | scal _ | ptr _ _ | hdr _ _ _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => exact h
  | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
    cases k₂ <;> exact h

private theorem checkArgSubtypes_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {nv : Nat} {env : Trie VarInfo} :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List RKind},
      checkArgSubtypes cfg nv env args ks = true →
      checkArgSubtypes ⟨cfg.regions ++ extra⟩ nv env args ks = true
  | [], (), [], _ => rfl
  | [], (), _ :: _, h => by cases h
  | _ :: _, (_, _), [], h => by cases h
  | t :: _, (a, as), k :: ks, h => by
      dsimp only [checkArgSubtypes] at h ⊢
      cases hai : argInfo nv env t a with
      | none => simp [hai] at h
      | some vi =>
        simp only [hai, Bool.and_eq_true] at h ⊢
        exact ⟨RKind.le_extendRegions h.1, checkArgSubtypes_extendRegions h.2⟩

private theorem checkAddPtrScal_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {ka kb kres : RKind} (h : checkAddPtrScal cfg ka kb = some kres) :
    checkAddPtrScal ⟨cfg.regions ++ extra⟩ ka kb = some kres := by
  have hlt : ∀ r, (if r < cfg.numRegions then some (RKind.optPtrOff r) else none) = some kres →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then some (RKind.optPtrOff r)
        else none) = some kres := fun r hr => by
    by_cases h0 : r < cfg.numRegions
    · have h0' := extend_numRegions_lt (extra := extra) h0
      simp only [h0, h0', ↓reduceIte] at hr ⊢; exact hr
    · simp only [h0, ↓reduceIte] at hr; cases hr
  have hptrU : ∀ r, (if r < cfg.numRegions then some (RKind.ptr r .unbnd) else none) = some kres →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then some (RKind.ptr r .unbnd)
        else none) = some kres := fun r hr => by
    by_cases h0 : r < cfg.numRegions
    · have h0' := extend_numRegions_lt (extra := extra) h0
      simp only [h0, h0', ↓reduceIte] at hr ⊢; exact hr
    · simp only [h0, ↓reduceIte] at hr; cases hr
  cases ka with
  | hdr r lo hi step =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b s =>
        dsimp only [checkAddPtrScal] at h ⊢
        by_cases hr : r < cfg.numRegions
        · have hr' := extend_numRegions_lt (extra := extra) hr
          have hmax : maxHdrOff ⟨cfg.regions ++ extra⟩ r = maxHdrOff cfg r := by
            unfold maxHdrOff RelocCfg.struct?; rw [extend_regionSpec hr]
          simp only [hr, hr', ↓reduceIte, hmax] at h ⊢; exact h
        · simp only [hr, ↓reduceIte] at h; cases h
      | regCap r' lo' =>
        cases lo with
        | zero => cases hi with
          | zero => cases step with
            | zero =>
              dsimp only [checkAddPtrScal] at h ⊢
              cases hc : (r < cfg.numRegions && r == r') with
              | true =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                have hr' := extend_numRegions_lt (extra := extra) hc.1
                simp only [hc.1, hr', hc.2, decide_true, Bool.and_self, ↓reduceIte] at h ⊢; exact h
              | false =>
                simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | succ _ => exact hptrU r h
          | succ _ => exact hptrU r h
        | succ _ => exact hptrU r h
      | any | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => exact hptrU r h
    | _ => cases h
  | ptr r bnd =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b s =>
        cases bnd with
        | strictInReg | bnd _ _ =>
          dsimp only [checkAddPtrScal] at h ⊢
          by_cases hr : r < cfg.numRegions
          · have hr' := extend_numRegions_lt (extra := extra) hr
            simp only [hr, hr', ↓reduceIte] at h ⊢; exact h
          · simp only [hr, ↓reduceIte] at h; cases h
        | unbnd => exact hptrU r h
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
        cases bnd <;> exact hptrU r h
    | _ => cases bnd <;> cases h
  | optPtr r _ | optHdr r _ | optPtrOff r =>
    cases kb with | scal _ => exact hlt r h | _ => cases h
  | scal _ | wrapLimit _ => cases kb <;> cases h

private theorem checkAddPtrScal_rhs_scal {cfg : RelocCfg} {ka kb kres : RKind}
    (h : checkAddPtrScal cfg ka kb = some kres) : ∃ sb, kb = .scal sb := by
  cases kb with
  | scal sb => exact ⟨sb, rfl⟩
  | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
    cases ka with
    | hdr _ lo hi st => cases lo <;> cases hi <;> cases st <;> cases h
    | ptr _ bnd => cases bnd <;> cases h
    | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases h

private theorem checkAddPtrScal_lhs_nonScal {cfg : RelocCfg} {ka kb kres : RKind}
    (h : checkAddPtrScal cfg ka kb = some kres) : ∀ sa, ka ≠ .scal sa := by
  rintro sa rfl; cases kb <;> cases h

private theorem checkAddPtrScal_asymm {cfg cfg' : RelocCfg} {k1 k2 k k' : RKind}
    (h1 : checkAddPtrScal cfg k2 k1 = some k) (h2 : checkAddPtrScal cfg' k1 k2 = some k') :
    False := by
  obtain ⟨s1, rfl⟩ := checkAddPtrScal_rhs_scal h1
  exact checkAddPtrScal_lhs_nonScal h2 s1 rfl

private theorem checkAndPtrMask_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {kp kres : RKind} {m : Nat} (h : checkAndPtrMask cfg kp m = some kres) :
    checkAndPtrMask ⟨cfg.regions ++ extra⟩ kp m = some kres := by
  cases kp with
  | hdr r lo hi step =>
    dsimp only [checkAndPtrMask] at h ⊢
    split at h
    · next hr =>
      have hr' := extend_numRegions_lt (extra := extra) hr
      have ha : (RelocCfg.mk (cfg.regions ++ extra)).alignLog2 r = cfg.alignLog2 r := by
        unfold RelocCfg.alignLog2; rw [extend_regionSpec hr]
      simp only [hr', ↓reduceIte, ha]; exact h
    · cases h
  | ptr r bnd =>
    dsimp only [checkAndPtrMask] at h ⊢
    split at h
    · next hr =>
      have hr' := extend_numRegions_lt (extra := extra) hr
      have ha : (RelocCfg.mk (cfg.regions ++ extra)).alignLog2 r = cfg.alignLog2 r := by
        unfold RelocCfg.alignLog2; rw [extend_regionSpec hr]
      simp only [hr', ↓reduceIte, ha]; exact h
    · cases h
  | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases h

private theorem isWrapPair_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {kl ks : RKind} (h : isWrapPair cfg kl ks = true) :
    isWrapPair ⟨cfg.regions ++ extra⟩ kl ks = true := by
  have hreg : ∀ r, (decide (r < cfg.numRegions)) = true →
      (decide (r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions)) = true := fun r hr =>
    decide_eq_true (extend_numRegions_lt (extra := extra) (of_decide_eq_true hr))
  have hregEq : ∀ r r', (r < cfg.numRegions && r == r') = true →
      (r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r == r') = true := fun r r' hc => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    exact ⟨extend_numRegions_lt (extra := extra) hc.1, hc.2⟩
  cases kl with
  | wrapLimit r => cases ks with
    | scal s => cases s with
      | regCap r' _ | baseCap r' _ => exact hregEq r r' h
      | totalCap _ => exact hreg r h
      | range lo hi sc =>
        dsimp only [isWrapPair] at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨extend_numRegions_lt h.1, h.2⟩
      | any | invTotalCap | invBaseCap _ => cases h
    | _ => cases h
  | hdr r lo hi step => cases lo with
    | zero => cases hi with
      | zero => cases step with
        | zero => cases ks with
          | scal s => cases s with
            | invTotalCap => exact hreg r h
            | invBaseCap r' => exact hregEq r r' h
            | _ => cases h
          | _ => cases h
        | succ _ => cases h
      | succ _ => cases h
    | succ _ => cases h
  | _ => cases h

private theorem isWrapPair_non_match {cfg cfg' : RelocCfg} {o : CmpOp}
    {la lb : Option Nat} {kl ks : RKind} {vi : VarInfo}
    (hw : isWrapPair cfg' kl ks = true) :
    (match o with
      | .eq | .ne => checkCmpBitsEqNe cfg o la lb kl ks
      | .ult | .ule | .ugt | .uge =>
          match boundedPtrRegion? kl, boundedPtrRegion? ks with
          | some r₁, some r₂ =>
              if r₁ < cfg.numRegions && r₁ == r₂ then
                let (tStrict, fStrict) := ordCmpRefs o r₁ la lb kl ks
                some ⟨.scal .any, tStrict, fStrict, none⟩
              else none
          | _, _ => none
      | _ => none) = some vi → False := by
  intro h
  cases kl with
  | wrapLimit r => cases ks with
    | scal s => cases s with
      | range lo hi _ => cases lo <;> cases hi <;> (cases o <;> cases h)
      | regCap _ _ | totalCap _ | baseCap _ _ => cases o <;> cases h
      | any | invTotalCap | invBaseCap _ => cases hw
    | _ => cases hw
  | hdr r lo hi step => cases lo with
    | succ _ => cases hw
    | zero => cases hi with
      | succ _ => cases hw
      | zero => cases step with
        | succ _ => cases hw
        | zero => cases ks with
          | scal s => cases s <;> first | cases hw | (cases o <;> cases h)
          | _ => cases hw
  | _ => cases hw

private theorem isWrapPair_non_match_rev {cfg cfg' : RelocCfg} {o : CmpOp}
    {la lb : Option Nat} {kl ks : RKind} {vi : VarInfo}
    (hw : isWrapPair cfg' kl ks = true) :
    (match o with
      | .eq | .ne => checkCmpBitsEqNe cfg o la lb ks kl
      | .ult | .ule | .ugt | .uge =>
          match boundedPtrRegion? ks, boundedPtrRegion? kl with
          | some r₁, some r₂ =>
              if r₁ < cfg.numRegions && r₁ == r₂ then
                let (tStrict, fStrict) := ordCmpRefs o r₁ la lb ks kl
                some ⟨.scal .any, tStrict, fStrict, none⟩
              else none
          | _, _ => none
      | _ => none) = some vi → False := by
  intro h
  cases kl with
  | wrapLimit r => cases ks with
    | scal s => cases s with
      | range lo hi _ => cases lo <;> cases hi <;> (cases o <;> cases h)
      | regCap _ _ | totalCap _ | baseCap _ _ => cases o <;> cases h
      | any | invTotalCap | invBaseCap _ => cases hw
    | _ => cases hw
  | hdr r lo hi step => cases lo with
    | succ _ => cases hw
    | zero => cases hi with
      | succ _ => cases hw
      | zero => cases step with
        | succ _ => cases hw
        | zero => cases ks with
          | scal s => cases s <;> first | cases hw | (cases o <;> cases h)
          | _ => cases hw
  | _ => cases hw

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
      | _ => none) = some vi → False :=
  hw.elim (fun h1 => isWrapPair_non_match h1) (fun h2 => isWrapPair_non_match_rev h2)

private theorem checkCmpBitsEqNe_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {o : CmpOp} {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (h : checkCmpBitsEqNe cfg o la lb ka kb = some vi) :
    checkCmpBitsEqNe ⟨cfg.regions ++ extra⟩ o la lb ka kb = some vi := by
  have h1 : ∀ r r' v, (if r < cfg.numRegions && r == r' then some v else none) = some vi →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r == r' then some v else none) =
        some vi := fun r r' v hc => by
    cases h0 : (r < cfg.numRegions && r == r') with
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      have hr' := extend_numRegions_lt (extra := extra) h0.1
      simp only [h0.1, hr', h0.2, decide_true, Bool.and_self, ↓reduceIte] at hc ⊢; exact hc
    | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
  have h2 : ∀ r v, (if r < cfg.numRegions then some v else none) = some vi →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then some v else none) =
        some vi := fun r v hc => by
    by_cases hr : r < cfg.numRegions
    · have hr' := extend_numRegions_lt (extra := extra) hr
      simp only [hr, hr', ↓reduceIte] at hc ⊢; exact hc
    · simp only [hr, ↓reduceIte] at hc; cases hc
  have hbp1 : ∀ (r : RegionId) (k : RKind),
      (match boundedPtrRegion? k with
      | some r' =>
          if r < cfg.numRegions && r == r' then some (VarInfo.ofKind (.scal .any)) else none
      | none => none) = some vi →
      (match boundedPtrRegion? k with
      | some r' =>
          if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r == r' then
            some (VarInfo.ofKind (.scal .any)) else none
      | none => none) = some vi := fun r k hc => by
    cases hk : boundedPtrRegion? k with
    | none => simp [hk] at hc
    | some r' => simp only [hk] at hc ⊢; exact h1 r r' _ hc
  have hbp1_rev : ∀ (k : RKind) (r' : RegionId),
      (match boundedPtrRegion? k with
      | some r =>
          if r < cfg.numRegions && r == r' then some (VarInfo.ofKind (.scal .any)) else none
      | none => none) = some vi →
      (match boundedPtrRegion? k with
      | some r =>
          if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r == r' then
            some (VarInfo.ofKind (.scal .any)) else none
      | none => none) = some vi := fun k r' hc => by
    cases hk : boundedPtrRegion? k with
    | none => simp [hk] at hc
    | some r => simp only [hk] at hc ⊢; exact h1 r r' _ hc
  have hbp2 : ∀ (k : RKind),
      (match boundedPtrRegion? k with
      | some r => if r < cfg.numRegions then some (VarInfo.ofKind (.scal .any)) else none
      | none => none) = some vi →
      (match boundedPtrRegion? k with
      | some r =>
          if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then
            some (VarInfo.ofKind (.scal .any)) else none
      | none => none) = some vi := fun k hc => by
    cases hk : boundedPtrRegion? k with
    | none => simp [hk] at hc
    | some r => simp only [hk] at hc ⊢; exact h2 r _ hc
  cases ka with
  | optPtr r _ => cases kb with
    | scal sb => cases sb with
      | range lo hi _ => cases lo with
        | zero => cases hi with | zero => exact h2 r _ h | succ _ => cases h
        | succ _ => cases h
      | _ => cases h
    | optPtr r' _ | optHdr r' _ => exact h1 r r' _ h
    | ptr r' bnd =>
      exact hbp1 r (RKind.ptr r' bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | hdr r' lo' hi' st' =>
      exact hbp1 r (RKind.hdr r' lo' hi' st') (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | optPtrOff _ | wrapLimit _ => cases h
  | optHdr r _ => cases kb with
    | scal sb => cases sb with
      | range lo hi _ => cases lo with
        | zero => cases hi with | zero => exact h2 r _ h | succ _ => cases h
        | succ _ => cases h
      | _ => cases h
    | optPtr r' _ | optHdr r' _ => exact h1 r r' _ h
    | ptr r' bnd =>
      exact hbp1 r (RKind.ptr r' bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | hdr r' lo' hi' st' =>
      exact hbp1 r (RKind.hdr r' lo' hi' st') (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | optPtrOff _ | wrapLimit _ => cases h
  | scal sa => cases sa with
    | range lo hi _ => cases lo with
      | zero => cases hi with
        | zero => cases kb with
          | optPtr r _ | optHdr r _ => exact h2 r _ h
          | ptr r bnd =>
            exact hbp2 (RKind.ptr r bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
          | hdr r lo' hi' st' =>
            exact hbp2 (RKind.hdr r lo' hi' st') (by dsimp only [checkCmpBitsEqNe] at h; exact h)
          | scal sb => cases sb with
            | range l h' _ => cases l <;> cases h' <;> cases h
            | _ => cases h
          | optPtrOff _ | wrapLimit _ => cases h
        | succ _ => cases kb with
          | optPtr _ _ | optHdr _ _ | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _ => cases h
          | scal sb => cases sb with
            | range l h' _ => cases l <;> cases h' <;> cases h
            | _ => cases h
      | succ _ => cases kb with
        | optPtr _ _ | optHdr _ _ | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _ => cases h
        | scal sb => cases sb with
          | range l h' _ => cases l <;> cases h' <;> cases h
          | _ => cases h
    | _ => cases kb with
      | optPtr _ _ | optHdr _ _ | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _ => cases h
      | scal sb => cases sb with
        | range l h' _ => cases l <;> cases h' <;> cases h
        | _ => cases h
  | ptr r bnd => cases kb with
    | scal sb => cases sb with
      | range lo hi _ => cases lo with
        | zero => cases hi with
          | zero => exact hbp2 (RKind.ptr r bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
          | succ _ => cases h
        | succ _ => cases h
      | _ => cases h
    | optPtr r' _ =>
      exact hbp1_rev (RKind.ptr r bnd) r' (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | optHdr r' _ =>
      exact hbp1_rev (RKind.ptr r bnd) r' (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | ptr r' _ | hdr r' _ _ _ => exact h1 r r' _ h
    | optPtrOff _ | wrapLimit _ => dsimp only [checkCmpBitsEqNe, ptrRegion?] at h; cases h
  | hdr r lo hi st => cases kb with
    | scal sb => cases sb with
      | range l' h' _ => cases l' with
        | zero => cases h' with
          | zero => exact h2 r _ h
          | succ _ => cases h
        | succ _ => cases h
      | _ => cases h
    | optPtr r' _ | optHdr r' _ | ptr r' _ | hdr r' _ _ _ => exact h1 r r' _ h
    | optPtrOff _ | wrapLimit _ => dsimp only [checkCmpBitsEqNe, ptrRegion?] at h; cases h
  | optPtrOff r => cases kb with
    | scal sb => cases sb with
      | range l' h' _ => cases l' <;> cases h' <;> cases h
      | _ => cases h
    | optPtr _ _ | optHdr _ _ | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _ =>
      dsimp only [checkCmpBitsEqNe, ptrRegion?, boundedPtrRegion?] at h; cases h
  | wrapLimit _ => cases kb with
    | scal sb => cases sb with
      | range l' h' _ => cases l' <;> cases h' <;> cases h
      | _ => cases h
    | optPtr _ _ | optHdr _ _ | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _ =>
      dsimp only [checkCmpBitsEqNe, ptrRegion?, boundedPtrRegion?] at h; cases h

private theorem checkCmpBits_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {n : Nat} {o : CmpOp} {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (h : checkCmpBits cfg n o la lb ka kb = some vi) :
    checkCmpBits ⟨cfg.regions ++ extra⟩ n o la lb ka kb = some vi := by
  unfold checkCmpBits at h ⊢
  split at h
  · exact h
  · split at h
    · cases h
    · next hne =>
      simp only [hne]
      unfold checkCmpBitsNonScal at h ⊢
      split at h
      · next hw =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hw
        have hw' : (isUnsignedOrEqCmp o &&
            (isWrapPair ⟨cfg.regions ++ extra⟩ ka kb ||
              isWrapPair ⟨cfg.regions ++ extra⟩ kb ka)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨hw.1, hw.2.elim (fun x => Or.inl (isWrapPair_extendRegions x))
            (fun x => Or.inr (isWrapPair_extendRegions x))⟩
        simp only [hw', ↓reduceIte]; exact h
      · by_cases hw' : (isUnsignedOrEqCmp o &&
            (isWrapPair ⟨cfg.regions ++ extra⟩ ka kb ||
              isWrapPair ⟨cfg.regions ++ extra⟩ kb ka)) = true
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hw'
          exact False.elim (wrapPair_not_nonWrap hw'.2 h)
        · simp only [hw', Bool.false_eq_true, ↓reduceIte]
          cases o with
          | eq | ne => exact checkCmpBitsEqNe_extendRegions h
          | ult | ule | ugt | uge =>
            dsimp only at h ⊢
            split at h
            · split at h
              · next hc =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                have hr' := extend_numRegions_lt (extra := extra) hc.1
                simp only [hr', hc.2, decide_true, Bool.and_self, ↓reduceIte]; exact h
              · cases h
            · cases h
          | slt | sle | sgt | sge => cases h

private theorem checkOpCode_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {nv : Nat} {env : Trie VarInfo} {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup (Arg K) sig) {vis : List VarInfo}
    (h : checkOpCode cfg nv env code args = some vis) :
    checkOpCode ⟨cfg.regions ++ extra⟩ nv env code args = some vis := by
  cases code with
  | and t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [checkOpCode] at h ⊢
      cases hai : argInfo nv env (.bits n) a with
      | none =>
        rw [hai] at h
        cases hbi : argInfo nv env (.bits n) b with
        | none => rw [hbi] at h; cases h
        | some vb => rcases vb with ⟨kb, _, _, _⟩; rw [hbi] at h; cases h
      | some va =>
        cases hbi : argInfo nv env (.bits n) b with
        | none =>
          rcases va with ⟨ka, _, _, _⟩; rw [hai, hbi] at h
          cases ka with
          | scal sa => cases sa <;> cases h
          | _ => cases h
        | some vb =>
          rw [hai, hbi] at h
          rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
          cases ka with
          | scal sa =>
            cases kb with
            | scal sb => exact h
            | ptr r bnd | hdr r bnd _ _ | optPtr r bnd | optHdr r bnd | optPtrOff r | wrapLimit r =>
              all_goals
                cases sa with
                | range m m' _ =>
                  dsimp only at h ⊢
                  split at h
                  · next hc =>
                    simp only [hc, ↓reduceIte]
                    rw [Option.map_eq_some_iff] at h ⊢
                    rcases h with ⟨k, hk, rfl⟩
                    exact ⟨k, checkAndPtrMask_extendRegions (extra := extra) hk, rfl⟩
                  · cases h
                | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
                  cases h
          | ptr r bnd | hdr r bnd _ _ | optPtr r bnd | optHdr r bnd | optPtrOff r | wrapLimit r =>
            all_goals
              cases kb with
              | scal sb =>
                cases sb with
                | range m m' _ =>
                  dsimp only at h ⊢
                  split at h
                  · next hc =>
                    simp only [hc, ↓reduceIte]
                    rw [Option.map_eq_some_iff] at h ⊢
                    rcases h with ⟨k, hk, rfl⟩
                    exact ⟨k, checkAndPtrMask_extendRegions (extra := extra) hk, rfl⟩
                  · cases h
                | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
                  cases h
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
                cases h
    | bool | float _ | pair _ _ => exact h
  | add t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [checkOpCode] at h ⊢
      cases hai : argInfo nv env (.bits n) a with
      | none =>
        rw [hai] at h
        cases hbi : argInfo nv env (.bits n) b with
        | none => rw [hbi] at h; cases h
        | some vb => rcases vb with ⟨kb, _, _, _⟩; rw [hbi] at h; cases h
      | some va =>
        cases hbi : argInfo nv env (.bits n) b with
        | none =>
          rcases va with ⟨ka, _, _, _⟩; rw [hai, hbi] at h
          cases ka with
          | scal sa => cases sa <;> cases h
          | _ => cases h
        | some vb =>
          rw [hai, hbi] at h
          rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
          have hps : ∀ (k1 k2 : RKind),
              (if (n != 64) = true then none
               else match checkAddPtrScal cfg k1 k2 with
               | some k => some [VarInfo.ofKind k]
               | none => (checkAddPtrScal cfg k2 k1).map fun k => [VarInfo.ofKind k]) =
                some vis →
              (if (n != 64) = true then none
               else match checkAddPtrScal ⟨cfg.regions ++ extra⟩ k1 k2 with
               | some k => some [VarInfo.ofKind k]
               | none => (checkAddPtrScal ⟨cfg.regions ++ extra⟩ k2 k1).map
                   fun k => [VarInfo.ofKind k]) = some vis := by
            intro k1 k2 hc
            split at hc
            · cases hc
            · next hne =>
              simp only [hne]
              cases h1 : checkAddPtrScal cfg k1 k2 with
              | some k =>
                rw [h1] at hc
                rw [checkAddPtrScal_extendRegions (extra := extra) h1]; exact hc
              | none =>
                rw [h1] at hc
                cases h2 : checkAddPtrScal cfg k2 k1 with
                | none => rw [h2] at hc; cases hc
                | some k =>
                  rw [h2] at hc
                  cases h1' : checkAddPtrScal ⟨cfg.regions ++ extra⟩ k1 k2 with
                  | none =>
                    rw [checkAddPtrScal_extendRegions (extra := extra) h2]; exact hc
                  | some k' => exact absurd h1' (checkAddPtrScal_asymm h2)
          cases ka with
          | scal sa =>
            cases kb with
            | scal sb => exact h
            | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              exact hps (.scal sa) _ h
          | ptr r bnd => exact hps (.ptr r bnd) kb h
          | hdr r lo hi st => exact hps (.hdr r lo hi st) kb h
          | optPtr r bnd => exact hps (.optPtr r bnd) kb h
          | optHdr r off => exact hps (.optHdr r off) kb h
          | optPtrOff r => exact hps (.optPtrOff r) kb h
          | wrapLimit r => exact hps (.wrapLimit r) kb h
    | bool | float _ | pair _ _ => exact h
  | sub t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [checkOpCode] at h ⊢
      cases hai : argInfo nv env (.bits n) a with
      | none =>
        rw [hai] at h
        cases hbi : argInfo nv env (.bits n) b with
        | none => rw [hbi] at h; cases h
        | some vb => rcases vb with ⟨kb, _, _, _⟩; rw [hbi] at h; cases h
      | some va =>
        cases hbi : argInfo nv env (.bits n) b with
        | none =>
          rcases va with ⟨ka, _, _, _⟩; rw [hai, hbi] at h
          cases ka with
          | scal sa => cases sa <;> cases h
          | ptr _ bnd => cases bnd <;> cases h
          | _ => cases h
        | some vb =>
          rw [hai, hbi] at h
          rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
          have hpd : ∀ (r₁ r₂ : RegionId),
              (if (n == 64) = true then
                if r₁ < cfg.numRegions && r₁ == r₂ then some [VarInfo.ofKind (.scal .any)]
                else none
              else none) = some vis →
              (if (n == 64) = true then
                if r₁ < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r₁ == r₂ then
                  some [VarInfo.ofKind (.scal .any)]
                else none
              else none) = some vis := fun r₁ r₂ hc => by
            split at hc
            · next hn =>
              simp only [hn, ↓reduceIte]
              split at hc
              · next hc' =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
                have hr' := extend_numRegions_lt (extra := extra) hc'.1
                simp only [hr', hc'.2, decide_true, Bool.and_self, ↓reduceIte]; exact hc
              · cases hc
            · cases hc
          have hnr1 : ∀ r (f : Option (List VarInfo)),
              (if (n == 64 && r < cfg.numRegions) = true then f else none) = some vis →
              (if (n == 64 && r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions) = true then f
                else none) = some vis := fun r f hc => by
            cases hc0 : (n == 64 && r < cfg.numRegions) with
            | true =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
              have hr' := extend_numRegions_lt (extra := extra) hc0.2
              simp only [hc0.1, hr', hc0.2, decide_true, Bool.and_self, ↓reduceIte] at hc ⊢
              exact hc
            | false =>
              simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
          cases ka with
          | scal sa => cases kb with
            | scal _ => exact h
            | hdr r lo hi step =>
              cases sa with
              | range lo' hi' _ => cases lo with
                | zero => cases hi with
                  | zero => cases step with
                    | zero =>
                      change (if (n == 64 && r < cfg.numRegions && lo' == u64MaxNat &&
                          hi' == u64MaxNat) = true then some [VarInfo.ofKind (.wrapLimit r)]
                        else none) = some vis at h
                      change (if (n == 64 &&
                          r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions &&
                          lo' == u64MaxNat && hi' == u64MaxNat) = true then
                        some [VarInfo.ofKind (.wrapLimit r)] else none) = some vis
                      split at h
                      · next hc =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                        have hr' := extend_numRegions_lt (extra := extra) hc.1.1.2
                        simp only [hc.1.1.1, hr', hc.1.2, hc.2, decide_true, Bool.and_self,
                          ↓reduceIte]
                        exact h
                      · cases h
                    | succ _ =>
                      change (if (n == 64) = true then none else none) = some vis at h
                      split at h <;> cases h
                  | succ _ =>
                    change (if (n == 64) = true then none else none) = some vis at h
                    split at h <;> cases h
                | succ _ =>
                  change (if (n == 64) = true then none else none) = some vis at h
                  split at h <;> cases h
              | _ =>
                cases lo <;> cases hi <;> cases step <;> (
                  change (if (n == 64) = true then none else none) = some vis at h
                  split at h <;> cases h)
            | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              change (if (n == 64) = true then none else none) = some vis at h
              split at h <;> cases h
          | hdr r lo hi step => cases kb with
            | scal sb => cases sb with
              | range a b s =>
                exact hnr1 r (if b ≤ lo then
                    some [VarInfo.ofKind (.hdr r (lo - b) (hi - a) (if a == b then step else 1))]
                  else some [VarInfo.ofKind (.ptr r .unbnd)]) h
              | _ => exact hnr1 r (some [VarInfo.ofKind (.ptr r .unbnd)]) h
            | hdr r' lo' hi' step' =>
              change (if (n == 64 && r < cfg.numRegions && r == r') = true then
                  if hi' ≤ lo && hi < u64ModNat then
                    some [VarInfo.ofKind (.scal (.range (lo - hi') (hi - lo') 1))]
                  else some [VarInfo.ofKind (.scal .any)]
                else none) = some vis at h
              change (if (n == 64 && r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions &&
                    r == r') = true then
                  if hi' ≤ lo && hi < u64ModNat then
                    some [VarInfo.ofKind (.scal (.range (lo - hi') (hi - lo') 1))]
                  else some [VarInfo.ofKind (.scal .any)]
                else none) = some vis
              split at h
              · next hc =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                have hr' := extend_numRegions_lt (extra := extra) hc.1.2
                simp only [hc.1.1, hr', hc.2, decide_true, Bool.and_self, ↓reduceIte]
                exact h
              · cases h
            | ptr r' _ => dsimp only [ptrRegion?] at h ⊢; exact hpd r r' h
            | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              change (if (n == 64) = true then none else none) = some vis at h
              split at h <;> cases h
          | ptr r bnd => cases kb with
            | scal sb => cases sb with
              | range _ b _ => cases bnd with
                | bnd lo sl =>
                  exact hnr1 r (if b ≤ lo && sl ≤ relocSlack then
                    some [VarInfo.ofKind (.ptr r (.bnd (lo - b) sl))]
                  else some [VarInfo.ofKind (.ptr r .unbnd)]) h
                | strictInReg | unbnd => exact hnr1 r (some [VarInfo.ofKind (.ptr r .unbnd)]) h
              | _ => cases bnd <;> exact hnr1 r (some [VarInfo.ofKind (.ptr r .unbnd)]) h
            | hdr r' lo' hi' step' =>
              cases bnd with
              | bnd lo sl => cases sl with
                | zero => cases lo' with
                  | zero => cases hi' with
                    | zero => cases step' with
                      | zero =>
                        change (if (n == 64 && r < cfg.numRegions && r == r') = true then
                            some [VarInfo.ofKind (.scal (.regCap r lo))]
                          else none) = some vis at h
                        change (if (n == 64 &&
                            r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions &&
                            r == r') = true then
                            some [VarInfo.ofKind (.scal (.regCap r lo))]
                          else none) = some vis
                        split at h
                        · next hc =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                          have hr' := extend_numRegions_lt (extra := extra) hc.1.2
                          simp only [hc.1.1, hr', hc.2, decide_true, Bool.and_self, ↓reduceIte]
                          exact h
                        · cases h
                      | succ _ => exact hpd r r' h
                    | succ _ => exact hpd r r' h
                  | succ _ => exact hpd r r' h
                | succ _ => cases lo' <;> cases hi' <;> cases step' <;> exact hpd r r' h
              | strictInReg | unbnd => exact hpd r r' h
            | ptr r' _ => cases bnd <;> exact hpd r r' h
            | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              cases bnd <;> (
                change (if (n == 64) = true then none else none) = some vis at h
                split at h <;> cases h)
          | optPtr r _ | optHdr r _ | optPtrOff r =>
            cases kb with
            | scal _ => exact hnr1 r (some [VarInfo.ofKind (.optPtrOff r)]) h
            | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              change (if (n == 64) = true then none else none) = some vis at h
              split at h <;> cases h
            | hdr _ lo hi st => cases lo <;> cases hi <;> cases st <;> (
              change (if (n == 64) = true then none else none) = some vis at h
              split at h <;> cases h)
          | wrapLimit _ => cases kb with
            | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              change (if (n == 64) = true then none else none) = some vis at h
              split at h <;> cases h
            | hdr _ lo hi st => cases lo <;> cases hi <;> cases st <;> (
              change (if (n == 64) = true then none else none) = some vis at h
              split at h <;> cases h)
    | bool | float _ | pair _ _ => exact h
  | cmp o t _ hm =>
    subst hm
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [checkOpCode] at h ⊢
      cases hai : argInfo nv env (.bits n) a with
      | none => rw [hai] at h; dsimp only at h; cases h
      | some va =>
        cases hbi : argInfo nv env (.bits n) b with
        | none => rw [hai, hbi] at h; dsimp only at h; cases h
        | some vb =>
          rw [hai, hbi] at h
          dsimp only at h ⊢
          cases hcb : checkCmpBits cfg n o (argLevel? nv a) (argLevel? nv b) va.kind vb.kind with
          | none => rw [hcb] at h; cases h
          | some vi =>
            rw [hcb] at h
            rw [checkCmpBits_extendRegions (extra := extra) hcb]; exact h
    | bool | float _ | pair _ _ => exact h
  | not t | shl t | lshr t | mul t => cases t <;> exact h
  | copy _ | select _ | zext _ _ | trunc _ _ | ofBool _
  | neg _ | or _ | xor _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
  | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _ | sext _ _
  | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
  | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | prefetch _ => exact h

private theorem checkOp_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {nv : Nat} {env : Trie VarInfo} {rs : List Ty} (op : Op K rs) {vis : List VarInfo}
    (h : checkOp cfg nv env op = some vis) :
    checkOp ⟨cfg.regions ++ extra⟩ nv env op = some vis := by
  unfold checkOp at h ⊢
  split at h
  · cases h
  · next hdet =>
    simp only [hdet]
    exact checkOpCode_extendRegions op.code op.args h

private theorem checkLoadAddrHdr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {ak rk : RKind} (h : checkLoadAddrHdr cfg t ak = some rk) :
    checkLoadAddrHdr ⟨cfg.regions ++ extra⟩ t ak = some rk := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkLoadAddrHdr] at h ⊢
    split at h
    · next hr =>
      have hr' := extend_numRegions_lt (extra := extra) hr
      have hst : (RelocCfg.mk (cfg.regions ++ extra)).struct? r = cfg.struct? r := by
        unfold RelocCfg.struct?; rw [extend_regionSpec hr]
      simp only [hr', ↓reduceIte, hst]; exact h
    · cases h
  | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases h

private theorem checkStoreAddrHdr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {vk ak : RKind} (h : checkStoreAddrHdr cfg t vk ak = true) :
    checkStoreAddrHdr ⟨cfg.regions ++ extra⟩ t vk ak = true := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkStoreAddrHdr] at h ⊢
    split at h
    · next hr =>
      have hr' := extend_numRegions_lt (extra := extra) hr
      have hst : (RelocCfg.mk (cfg.regions ++ extra)).struct? r = cfg.struct? r := by
        unfold RelocCfg.struct?; rw [extend_regionSpec hr]
      simp only [hr', ↓reduceIte, hst]
      cases hsd : cfg.struct? r with
      | none => simp [hsd] at h
      | some sd =>
        simp only [hsd] at h ⊢
        cases hsc : sd.checkScalarSpan lo hi t.bytes with
        | true => simp only [hsc, ↓reduceIte] at h ⊢; exact h
        | false =>
          simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases ht : (t == i64) with
          | false => simp [ht] at h
          | true =>
            simp only [ht, ↓reduceIte] at h ⊢
            cases hhom : sd.checkHomogPtrSpan lo hi step with
            | none => simp [hhom] at h
            | some ck =>
              simp only [hhom, Bool.and_eq_true] at h ⊢
              exact ⟨RKind.le_extendRegions h.1, h.2⟩
    · cases h
  | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases h

private theorem checkLoadAddr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {ak : RKind} {res : RKind × Option RKind}
    (h : checkLoadAddr cfg t ak = some res) :
    checkLoadAddr ⟨cfg.regions ++ extra⟩ t ak = some res := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkLoadAddr] at h ⊢
    split at h
    · next hr =>
      have hr' := extend_numRegions_lt (extra := extra) hr
      have hst : (RelocCfg.mk (cfg.regions ++ extra)).struct? r = cfg.struct? r := by
        unfold RelocCfg.struct?; rw [extend_regionSpec hr]
      simp only [hr', ↓reduceIte, hst]
      cases hsd : cfg.struct? r with
      | none => rw [hsd] at h; exact h
      | some sd =>
        rw [hsd] at h; dsimp only at h ⊢
        cases hlh : checkLoadAddrHdr cfg t (.hdr r lo hi step) with
        | none => rw [hlh] at h; cases h
        | some rk =>
          rw [hlh] at h
          rw [checkLoadAddrHdr_extendRegions (extra := extra) hlh]; exact h
    · cases h
  | ptr r _ | optPtr r _ | optPtrOff r =>
    dsimp only [checkLoadAddr] at h ⊢
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hr' := extend_numRegions_lt (extra := extra) hc.1.1
      have hsc : (RelocCfg.mk (cfg.regions ++ extra)).isScalarRegion r = cfg.isScalarRegion r := by
        unfold RelocCfg.isScalarRegion RelocCfg.struct?; rw [extend_regionSpec hc.1.1]
      simp only [hr', hsc, hc.1.2, hc.2, decide_true, Bool.and_self, ↓reduceIte]; exact h
    · cases h
  | scal _ | optHdr _ _ | wrapLimit _ => cases h

private theorem checkStoreAddr_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {t : Ty} {vk ak : RKind} {refK? : Option RKind}
    (h : checkStoreAddr cfg t vk ak = some refK?) :
    checkStoreAddr ⟨cfg.regions ++ extra⟩ t vk ak = some refK? := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkStoreAddr] at h ⊢
    split at h
    · next hr =>
      have hr' := extend_numRegions_lt (extra := extra) hr
      have hst : (RelocCfg.mk (cfg.regions ++ extra)).struct? r = cfg.struct? r := by
        unfold RelocCfg.struct?; rw [extend_regionSpec hr]
      simp only [hr', ↓reduceIte, hst]
      cases hsd : cfg.struct? r with
      | none => rw [hsd] at h; exact h
      | some sd =>
        rw [hsd] at h; dsimp only at h ⊢
        split at h
        · next hs =>
          rw [checkStoreAddrHdr_extendRegions (extra := extra) hs]; exact h
        · cases h
    · cases h
  | ptr r _ | optPtr r _ | optPtrOff r =>
    dsimp only [checkStoreAddr] at h ⊢
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hr' := extend_numRegions_lt (extra := extra) hc.1.1.1
      have hsc : (RelocCfg.mk (cfg.regions ++ extra)).isScalarRegion r = cfg.isScalarRegion r := by
        unfold RelocCfg.isScalarRegion RelocCfg.struct?; rw [extend_regionSpec hc.1.1.1]
      simp only [hr', hsc, hc.1.1.2, hc.1.2, hc.2, decide_true, Bool.and_self, ↓reduceIte]; exact h
    · cases h
  | scal _ | optHdr _ _ | wrapLimit _ => cases h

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
      cases hcop : checkOp cfg nv env op with
      | none => rw [hcop] at h; cases h
      | some vis =>
        rw [hcop] at h; rw [checkOp_extendRegions (extra := extra) op hcop]; dsimp only at h ⊢
        split at h
        · next hl => simp only [hl, ↓reduceIte]; exact relocCheckFlatAux_extendRegions k h
        · cases h
  | .load t a k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      cases hai : argInfo nv env i64 a with
      | none => simp [hai] at h
      | some ai =>
        simp only [hai] at h ⊢
        cases hdrOnly with
        | true =>
          cases hld : checkLoadAddrHdr cfg t ai.kind with
          | none => rw [hld] at h; cases h
          | some rk =>
            rw [hld] at h; rw [checkLoadAddrHdr_extendRegions (extra := extra) hld]
            exact relocCheckFlatAux_extendRegions k h
        | false =>
          cases hld : checkLoadAddr cfg t ai.kind with
          | none => rw [hld] at h; cases h
          | some p =>
            rw [hld] at h; rw [checkLoadAddr_extendRegions (extra := extra) hld]
            exact relocCheckFlatAux_extendRegions k h
  | .store (t := t) v a k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      cases hvi : argInfo nv env t v with
      | none => simp [hvi] at h
      | some vi =>
        cases hai : argInfo nv env i64 a with
        | none => simp [hvi, hai] at h
        | some ai =>
          simp only [hvi, hai] at h ⊢
          cases hdrOnly with
          | true =>
            cases hst : checkStoreAddrHdr cfg t vi.kind ai.kind with
            | false => rw [hst] at h; cases h
            | true =>
              rw [hst] at h; rw [checkStoreAddrHdr_extendRegions (extra := extra) hst]
              exact relocCheckFlatAux_extendRegions k h
          | false =>
            cases hst : checkStoreAddr cfg t vi.kind ai.kind with
            | none => rw [hst] at h; cases h
            | some refK? =>
              rw [hst] at h; rw [checkStoreAddr_extendRegions (extra := extra) hst]
              exact relocCheckFlatAux_extendRegions k h
  | .call f _ args k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      cases hsig : sigs f with
      | none => simp [hsig] at h
      | some sig =>
        simp only [hsig] at h ⊢
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          have hc' := checkArgSubtypes_extendRegions (extra := extra) hc.2
          simp only [hc.1.1, hc.1.2, hc', Bool.and_self, ↓reduceIte]
          exact relocCheckFlatAux_extendRegions k h
        · cases h
  | .jnz c t e, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      cases hci : argInfo nv env .bool c with
      | none => simp [hci] at h
      | some ci =>
        simp only [hci] at h ⊢
        split at h
        · next hsc =>
          simp only [hsc, ↓reduceIte]
          cases hkb : ci.knownBool with
          | some b =>
            simp only [hkb] at h ⊢
            cases b with
            | true =>
              dsimp only at h ⊢
              split at h
              · next hd => simp only [hd, ↓reduceIte]; exact relocCheckFlatAux_extendRegions t h
              · cases h
            | false =>
              dsimp only at h ⊢
              split at h
              · next hd => simp only [hd, ↓reduceIte]; exact relocCheckFlatAux_extendRegions e h
              · cases h
          | none =>
            simp only [hkb] at h ⊢
            cases ht : relocCheckFlatAux cfg sigs hints retKinds ls nv
                (applyBranchRefs env ci.trueRefs) hid t hdrOnly with
            | none => simp [ht] at h
            | some hid1 =>
              rw [ht] at h
              rw [relocCheckFlatAux_extendRegions (extra := extra) t ht]
              exact relocCheckFlatAux_extendRegions e h
        · cases h
  | .jump j args, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      cases hlk : lookupLabelSpec ls j with
      | none => simp [hlk] at h
      | some sp =>
        simp only [hlk] at h ⊢
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          have hc' := checkArgSubtypes_extendRegions (extra := extra) hc.2
          simp only [hc.1.1, hc.1.2, hc', Bool.and_self, ↓reduceIte]; exact h
        · cases h
  | .ret vs', h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        have hc' := checkArgSubtypes_extendRegions (extra := extra) hc.2
        simp only [hc.1, hc', Bool.and_self, ↓reduceIte]; exact h
      · cases h
  | .exit _ _, h => h
  | .hlt, h => h
  | .group bodies k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢
      cases hps : pushLabelSpecs hints _ hid [] with
      | none => simp [hps] at h
      | some frame =>
        simp only [hps] at h ⊢
        cases hb : relocCheckBlocksAux cfg sigs hints retKinds (frame :: ls) nv env
            hid (hid + _) bodies hdrOnly with
        | none => rw [hb] at h; cases h
        | some hid2 =>
          rw [hb] at h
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
      cases hfind : hints.find? hintId <;> simp only [hfind] at h ⊢
      · split at h
        · next hl =>
          simp only [hl, ↓reduceIte]
          cases hb : relocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
              (insertRKinds env nv (ts.map fun _ => .scal .any)) curHid b hdrOnly with
          | none => simp [hb] at h
          | some nextHid =>
            rw [hb] at h
            rw [relocCheckFlatAux_extendRegions (extra := extra) b hb]
            exact relocCheckBlocksAux_extendRegions bs h
        · cases h
      · next ks =>
        split at h
        · next hl =>
          simp only [hl, ↓reduceIte]
          cases hb : relocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
              (insertRKinds env nv ks) curHid b hdrOnly with
          | none => simp [hb] at h
          | some nextHid =>
            rw [hb] at h
            rw [relocCheckFlatAux_extendRegions (extra := extra) b hb]
            exact relocCheckBlocksAux_extendRegions bs h
        · cases h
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
