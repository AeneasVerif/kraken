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

private theorem RKind.le_extendRegions {cfg : RelocCfg} {extra : List RegionSpec} {t : Ty}
    {k₁ k₂ : RKind} (h : k₁.le cfg t k₂ = true) :
    k₁.le ⟨cfg.regions ++ extra⟩ t k₂ = true := by
  cases k₁ with
  | scal s₁ =>
    cases k₂ with
    | optPtr _ _ | optHdr _ _ =>
      cases s₁ with
      | range lo hi _ =>
        cases lo <;> cases hi <;> first
        | cases h
        | (dsimp only [RKind.le] at h ⊢
           simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
           exact ⟨h.1, extend_numRegions_lt h.2⟩)
      | _ => cases h
    | optPtrOff _ =>
      dsimp only [RKind.le] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, extend_numRegions_lt h.2⟩
    | optCodePtr _ _ _ _ =>
      cases s₁ with
      | range lo hi _ => cases lo <;> cases hi <;> exact h
      | _ => exact h
    | _ => exact h
  | ptr _ b₁ =>
    cases k₂ with
    | optPtr _ b₂ => cases b₁ <;> cases b₂ <;> exact h
    | _ => exact h
  | hdr _ _ _ _ =>
    cases k₂ with
    | ptr _ b₂ => cases b₂ <;> exact h
    | optPtr _ b₂ => cases b₂ <;> exact h
    | _ => exact h
  | optHdr _ _ =>
    cases k₂ with
    | optPtr _ b₂ => cases b₂ <;> exact h
    | _ => exact h
  | optPtr _ _ | optPtrOff _ | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
    cases k₂ <;> exact h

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

private theorem rkindListLe_extendRegions {cfg : RelocCfg} {extra : List RegionSpec} :
    ∀ {ts : List Ty} {ks₁ ks₂ : List RKind},
      rkindListLe cfg ts ks₁ ks₂ = true →
      rkindListLe ⟨cfg.regions ++ extra⟩ ts ks₁ ks₂ = true
  | [], [], [], _ => rfl
  | [], [], _ :: _, h | [], _ :: _, [], h | [], _ :: _, _ :: _, h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by cases h
  | t :: _, k₁ :: _, k₂ :: _, h => by
      dsimp only [rkindListLe] at h ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      refine ⟨?_, rkindListLe_extendRegions h.2⟩
      rcases h.1 with heq | hle
      · exact Or.inl heq
      · exact Or.inr (RKind.le_extendRegions hle)

private theorem checkCallTableTarget_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {nv : Nat} {env : Trie VarInfo}
    {as : List Ty} {bs : List Ty} {args : Tup (Arg K) as} {retKs : List RKind} {f : Sym}
    (h : checkCallTableTarget cfg sigs nv env bs args retKs f = true) :
    checkCallTableTarget ⟨cfg.regions ++ extra⟩ sigs nv env bs args retKs f = true := by
  dsimp only [checkCallTableTarget] at h ⊢
  cases hsig : sigs f with
  | none => rw [hsig] at h; cases h
  | some sig =>
    simp only [hsig, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, checkArgSubtypes_extendRegions h.1.2⟩,
      rkindListLe_extendRegions h.2⟩

private theorem checkAddPtrScal_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {ka kb kres : RKind} (h : checkAddPtrScal cfg ka kb = some kres) :
    checkAddPtrScal ⟨cfg.regions ++ extra⟩ ka kb = some kres := by
  have hlt : ∀ r, (if r < cfg.numRegions then some (RKind.optPtrOff r) else none) = some kres →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then some (RKind.optPtrOff r)
        else none) = some kres := fun r hr => by
    peel1 hr => _ h0; rw [ite_eq_left (extend_numRegions_lt h0)]; exact hr
  have hptrU : ∀ r, (if r < cfg.numRegions then some (RKind.ptr r .unbnd) else none) = some kres →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then some (RKind.ptr r .unbnd)
        else none) = some kres := fun r hr => by
    peel1 hr => _ h0; rw [ite_eq_left (extend_numRegions_lt h0)]; exact hr
  cases ka with
  | hdr r lo hi step =>
    cases kb with
    | scal sb =>
      cases sb with
      | range _ _ _ =>
        dsimp only [checkAddPtrScal] at h ⊢; peel1 h => _ hr
        rw [ite_eq_left (extend_numRegions_lt hr), extend_maxHdrOff hr]; exact h
      | regCap r' _ =>
        cases lo <;> cases hi <;> cases step <;> try exact hptrU r h
        change (if (r < cfg.numRegions && r == r') = true then
            some (.ptr r (.bnd _ 0)) else none) = some kres at h
        change (if (r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r == r') = true then
            some (.ptr r (.bnd _ 0)) else none) = some kres
        peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [extend_numRegions_lt hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte]
        exact h
      | _ => exact hptrU r h
    | _ => cases h
  | ptr r bnd =>
    cases kb with
    | scal sb =>
      cases sb with
      | range _ _ _ =>
        cases bnd with
        | strictInReg | bnd _ _ =>
          dsimp only [checkAddPtrScal] at h ⊢; peel1 h => _ hr
          rw [ite_eq_left (extend_numRegions_lt hr)]; exact h
        | unbnd => exact hptrU r h
      | _ => cases bnd <;> exact hptrU r h
    | _ => cases bnd <;> cases h
  | optPtr r _ | optHdr r _ | optPtrOff r =>
    cases kb with | scal _ => exact hlt r h | _ => cases h
  | scal _ | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases kb <;> cases h

private theorem checkAddPtrScal_rhs_scal {cfg : RelocCfg} {ka kb kres : RKind}
    (h : checkAddPtrScal cfg ka kb = some kres) : ∃ sb, kb = .scal sb := by
  cases kb with
  | scal sb => exact ⟨sb, rfl⟩
  | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
    cases ka with
    | hdr _ lo hi st => cases lo <;> cases hi <;> cases st <;> cases h
    | ptr _ bnd => cases bnd <;> cases h
    | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases h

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
  unfold checkAndPtrMask at h ⊢
  split at h <;> try cases h
  all_goals
    peel1 h => _ hr
    rw [ite_eq_left (extend_numRegions_lt hr), extend_alignLog2 hr]; exact h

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
      | range _ _ _ =>
        dsimp only [isWrapPair] at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨extend_numRegions_lt h.1, h.2⟩
      | _ => cases h
    | _ => cases h
  | hdr r lo hi step =>
    cases lo <;> cases hi <;> cases step <;> try cases h
    cases ks with
    | scal s => cases s with
      | invTotalCap => exact hreg r h
      | invBaseCap r' => exact hregEq r r' h
      | _ => cases h
    | _ => cases h
  | _ => cases h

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
    cases x with
    | wrapLimit _ => cases y with
      | scal s => cases s with
        | regCap _ _ | totalCap _ | baseCap _ _ => exact ⟨rfl, rfl, Or.inl rfl⟩
        | range lo hi _ => cases lo <;> cases hi <;> exact ⟨rfl, rfl, Or.inl rfl⟩
        | _ => cases hxy
      | _ => cases hxy
    | hdr _ lo hi step =>
      cases lo <;> cases hi <;> cases step <;> try cases hxy
      cases y with
      | scal s => cases s with
        | invTotalCap | invBaseCap _ => exact ⟨rfl, rfl, Or.inr rfl⟩
        | _ => cases hxy
      | _ => cases hxy
    | _ => cases hxy
  intro h
  have ⟨he1, he2, hbnd⟩ := hw.elim (fun h' => h1 h')
    (fun h' => ⟨(h1 h').2.1, (h1 h').1, (h1 h').2.2.symm⟩)
  cases o <;> first
  | (dsimp only at h; rw [he1] at h; cases h)
  | (dsimp only at h; rcases hbnd with hb | hb <;> rw [hb] at h <;>
     (try (cases hka : boundedPtrRegion? ka <;> rw [hka] at h)) <;>
     (try (cases hkb : boundedPtrRegion? kb <;> rw [hkb] at h)) <;>
     cases h)
  | cases h

private theorem checkCmpBitsEqNe_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {o : CmpOp} {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (h : checkCmpBitsEqNe cfg o la lb ka kb = some vi) :
    checkCmpBitsEqNe ⟨cfg.regions ++ extra⟩ o la lb ka kb = some vi := by
  have h1 : ∀ r r' v, (if r < cfg.numRegions && r == r' then some v else none) = some vi →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions && r == r' then some v else none) =
        some vi := fun r r' v hc => by
    peel1 hc => _ h0; simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    simp [extend_numRegions_lt h0.1, h0.2, hc]
  have h2 : ∀ r v, (if r < cfg.numRegions then some v else none) = some vi →
      (if r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions then some v else none) =
        some vi := fun r v hc => by
    peel1 hc => _ hr; rw [ite_eq_left (extend_numRegions_lt hr)]; exact hc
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
  | optPtr r _ | optHdr r _ => cases kb with
    | scal sb => cases sb with
      | range lo hi _ => cases lo <;> cases hi <;> first | cases h | exact h2 r _ h
      | _ => cases h
    | optPtr r' _ | optHdr r' _ => exact h1 r r' _ h
    | ptr r' bnd =>
      exact hbp1 r (RKind.ptr r' bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | hdr r' lo' hi' st' =>
      exact hbp1 r (RKind.hdr r' lo' hi' st') (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | optPtrOff _ | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases h
  | scal sa => cases sa with
    | range lo hi _ =>
      cases lo <;> cases hi <;> try (cases kb with
        | scal sb => cases sb with | range l h' _ => cases l <;> cases h' <;> cases h | _ => cases h
        | _ => cases h)
      cases kb with
      | optPtr r _ | optHdr r _ => exact h2 r _ h
      | ptr r bnd => exact hbp2 (RKind.ptr r bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
      | hdr r lo' hi' st' =>
        exact hbp2 (RKind.hdr r lo' hi' st') (by dsimp only [checkCmpBitsEqNe] at h; exact h)
      | scal sb => cases sb with
        | range l h' _ => cases l <;> cases h' <;> cases h
        | _ => cases h
      | optPtrOff _ | wrapLimit _ => cases h
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ => exact h
    | _ => cases kb with
      | scal sb => cases sb with
        | range l h' _ => cases l <;> cases h' <;> cases h
        | _ => cases h
      | _ => cases h
  | ptr r bnd => cases kb with
    | scal sb => cases sb with
      | range lo hi _ =>
        cases lo <;> cases hi <;> first
        | cases h
        | exact hbp2 (RKind.ptr r bnd) (by dsimp only [checkCmpBitsEqNe] at h; exact h)
      | _ => cases h
    | optPtr r' _ =>
      exact hbp1_rev (RKind.ptr r bnd) r' (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | optHdr r' _ =>
      exact hbp1_rev (RKind.ptr r bnd) r' (by dsimp only [checkCmpBitsEqNe] at h; exact h)
    | ptr r' _ | hdr r' _ _ _ => exact h1 r r' _ h
    | optPtrOff _ | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        dsimp only [checkCmpBitsEqNe, ptrRegion?] at h; cases h
  | hdr r lo hi st => cases kb with
    | scal sb => cases sb with
      | range l' h' _ => cases l' <;> cases h' <;> first | cases h | exact h2 r _ h
      | _ => cases h
    | optPtr r' _ | optHdr r' _ | ptr r' _ | hdr r' _ _ _ => exact h1 r r' _ h
    | optPtrOff _ | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        dsimp only [checkCmpBitsEqNe, ptrRegion?] at h; cases h
  | optPtrOff _ | wrapLimit _ => cases kb with
    | scal sb => cases sb with
      | range l' h' _ => cases l' <;> cases h' <;> cases h
      | _ => cases h
    | _ => dsimp only [checkCmpBitsEqNe, ptrRegion?, boundedPtrRegion?] at h; cases h
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases kb with
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ => exact h
    | scal sb => cases sb with
      | range l' h' _ =>
        cases l' with
        | succ _ => cases h
        | zero => cases h' with | succ _ => cases h | zero => exact h
      | _ => cases h
    | _ => cases h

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
    cases hai : argInfo nv env (.bits _) a with
    | none =>
      rw [hai] at h
      cases hbi : argInfo nv env (.bits _) b with
      | none => rw [hbi] at h; cases h
      | some vb => rcases vb with ⟨kb, _, _, _⟩; rw [hbi] at h; cases h
    | some va =>
      cases hbi : argInfo nv env (.bits _) b with
      | none =>
        rcases va with ⟨ka, _, _, _⟩; rw [hai, hbi] at h
        cases ka with | scal sa => cases sa <;> cases h | _ => cases h
      | some vb =>
        rw [hai, hbi] at h
        rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
        cases ka with
        | scal sa =>
          cases kb with
          | scal _ => exact h
          | _ =>
            cases sa with
            | range _ _ _ =>
              dsimp only at h ⊢; peel1 h => _ hc <;>
                (simp only [hc, ↓reduceIte]; peel1 h => k hk
                 rw [checkAndPtrMask_extendRegions (extra := extra) hk]; exact h)
            | _ => cases h
        | _ =>
          cases kb with
          | scal sb =>
            cases sb with
            | range _ _ _ =>
              dsimp only at h ⊢; peel1 h => _ hc <;>
                (simp only [hc, ↓reduceIte]; peel1 h => k hk
                 rw [checkAndPtrMask_extendRegions (extra := extra) hk]; exact h)
            | _ => cases h
          | _ => cases h
  | add t =>
    cases t <;> try exact h
    next n =>
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkOpCode] at h ⊢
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
        cases ka with | scal sa => cases sa <;> cases h | _ => cases h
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
          peel1 hc => _ hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases h1 : checkAddPtrScal cfg k1 k2 with
          | some k =>
            rw [h1] at hc; rw [checkAddPtrScal_extendRegions (extra := extra) h1]; exact hc
          | none =>
            rw [h1] at hc; peel1 hc => k h2
            cases h1' : checkAddPtrScal ⟨cfg.regions ++ extra⟩ k1 k2 with
            | none => rw [checkAddPtrScal_extendRegions (extra := extra) h2]; exact hc
            | some k' => exact absurd h1' (checkAddPtrScal_asymm h2)
        cases ka with
        | scal sa =>
          cases kb with
          | scal _ => exact h
          | _ => exact hps (.scal sa) _ h
        | ptr r bnd => exact hps (.ptr r bnd) kb h
        | hdr r lo hi st => exact hps (.hdr r lo hi st) kb h
        | optPtr r bnd => exact hps (.optPtr r bnd) kb h
        | optHdr r off => exact hps (.optHdr r off) kb h
        | optPtrOff r => exact hps (.optPtrOff r) kb h
        | wrapLimit r => exact hps (.wrapLimit r) kb h
        | codePtr as bs ak rk => exact hps (.codePtr as bs ak rk) kb h
        | optCodePtr as bs ak rk => exact hps (.optCodePtr as bs ak rk) kb h
  | sub t =>
    cases t <;> try exact h
    next n =>
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [checkOpCode] at h ⊢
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
          peel1 hc => _ hn; simp only [hn, ↓reduceIte]; peel1 hc => _ hc'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          simp only [extend_numRegions_lt (extra := extra) hc'.1, hc'.2,
            decide_true, Bool.and_self, ↓reduceIte]; exact hc
        have hnr1 : ∀ r (f : Option (List VarInfo)),
            (if (n == 64 && r < cfg.numRegions) = true then f else none) = some vis →
            (if (n == 64 && r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions) = true then f
              else none) = some vis := fun r f hc => by
          peel1 hc => _ hc0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
          simp only [hc0.1, extend_numRegions_lt (extra := extra) hc0.2,
            decide_true, Bool.and_self, ↓reduceIte]; exact hc
        cases ka with
        | scal sa => cases kb with
          | scal _ => exact h
          | hdr r lo hi step =>
            cases sa with
            | range lo' hi' _ =>
              cases lo <;> cases hi <;> cases step <;>
                first
                | (change (if (n == 64) = true then none else none) = some vis at h
                   split at h <;> cases h)
                | (change (if (n == 64 && r < cfg.numRegions && lo' == u64MaxNat &&
                       hi' == u64MaxNat) = true then some [VarInfo.ofKind (.wrapLimit r)]
                     else none) = some vis at h
                   change (if (n == 64 &&
                       r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions &&
                       lo' == u64MaxNat && hi' == u64MaxNat) = true then
                     some [VarInfo.ofKind (.wrapLimit r)] else none) = some vis
                   peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                   simp only [hc.1.1.1, extend_numRegions_lt (extra := extra) hc.1.1.2,
                     hc.1.2, hc.2, decide_true, Bool.and_self, ↓reduceIte]; exact h)
            | _ =>
              cases lo <;> cases hi <;> cases step <;>
                (change (if (n == 64) = true then none else none) = some vis at h
                 split at h <;> cases h)
          | _ =>
            change (if (n == 64) = true then none else none) = some vis at h
            split at h <;> cases h
        | hdr r lo hi step => cases kb with
          | scal sb => cases sb with
            | range a b _ =>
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
            peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [hc.1.1, extend_numRegions_lt (extra := extra) hc.1.2, hc.2,
              decide_true, Bool.and_self, ↓reduceIte]; exact h
          | ptr r' _ => dsimp only [ptrRegion?] at h ⊢; exact hpd r r' h
          | _ =>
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
            | bnd lo sl =>
              cases sl <;> cases lo' <;> cases hi' <;> cases step' <;> first
              | (change (if (n == 64 && r < cfg.numRegions && r == r') = true then
                     some [VarInfo.ofKind (.scal (.regCap r lo))]
                   else none) = some vis at h
                 change (if (n == 64 &&
                     r < (RelocCfg.mk (cfg.regions ++ extra)).numRegions &&
                     r == r') = true then
                     some [VarInfo.ofKind (.scal (.regCap r lo))]
                   else none) = some vis
                 peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                 simp only [hc.1.1, extend_numRegions_lt (extra := extra) hc.1.2, hc.2,
                   decide_true, Bool.and_self, ↓reduceIte]; exact h)
              | exact hpd r r' h
            | strictInReg | unbnd => exact hpd r r' h
          | ptr r' _ => cases bnd <;> exact hpd r r' h
          | _ =>
            cases bnd <;>
              (change (if (n == 64) = true then none else none) = some vis at h
               split at h <;> cases h)
        | optPtr r _ | optHdr r _ | optPtrOff r =>
          cases kb with
          | scal _ => exact hnr1 r (some [VarInfo.ofKind (.optPtrOff r)]) h
          | hdr _ lo hi st =>
            cases lo <;> cases hi <;> cases st <;>
              (change (if (n == 64) = true then none else none) = some vis at h
               split at h <;> cases h)
          | _ =>
            change (if (n == 64) = true then none else none) = some vis at h
            split at h <;> cases h
        | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases kb with
          | hdr _ lo hi st =>
            cases lo <;> cases hi <;> cases st <;>
              (change (if (n == 64) = true then none else none) = some vis at h
               split at h <;> cases h)
          | _ =>
            change (if (n == 64) = true then none else none) = some vis at h
            split at h <;> cases h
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
    {t : Ty} {vk ak : RKind} {roRegs : List RegionId}
    (h : checkStoreAddrHdr cfg t vk ak roRegs = true) :
    checkStoreAddrHdr ⟨cfg.regions ++ extra⟩ t vk ak roRegs = true := by
  unfold checkStoreAddrHdr at h ⊢; split at h <;> try cases h
  peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [ite_eq_left (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨extend_numRegions_lt hc.1, hc.2⟩),
    extend_struct? hc.1]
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
    {t : Ty} {vk ak : RKind} {refK? : Option RKind} {roRegs : List RegionId}
    (h : checkStoreAddr cfg t vk ak roRegs = some refK?) :
    checkStoreAddr ⟨cfg.regions ++ extra⟩ t vk ak roRegs = some refK? := by
  unfold checkStoreAddr at h ⊢; split at h <;> try cases h
  · peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨extend_numRegions_lt hc.1, hc.2⟩),
      extend_struct? hc.1]
    cases hsd : cfg.struct? _ with
    | none => rw [hsd] at h; exact h
    | some _ =>
      rw [hsd] at h; dsimp only at h ⊢; peel1 h => _ hs
      rw [ite_eq_left (checkStoreAddrHdr_extendRegions hs)]; exact h
  all_goals
    peel1 h => _ hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨extend_numRegions_lt hc.1.1.1.1, hc.1.1.1.2⟩,
        extend_isScalarRegion hc.1.1.1.1 ▸ hc.1.1.2⟩, hc.1.2⟩, hc.2⟩)]
    exact h

mutual
private theorem relocCheckFlatAux_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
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
  | .roAddr _ _, h => by cases h
  | .fnAddr _ _, h => by cases h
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
  | .callTable tbl bs idx args k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => ii hii; peel1 h => _ hsc
      simp only [hsc, ↓reduceIte]; peel1 h => retKs hret; peel1 h => _ hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hall' : tbl.targets.all
          (checkCallTableTarget ⟨cfg.regions ++ extra⟩ sigs nv env bs args retKs) = true :=
        List.all_eq_true.mpr fun f hf => checkCallTableTarget_extendRegions (hc.2 f hf)
      simp only [hc.1, hall', Bool.and_self, ↓reduceIte]
      exact relocCheckFlatAux_extendRegions k h
  | .callInd fn bs args k, h => by
      dsimp only [relocCheckFlatAux] at h ⊢; peel1 h => fi hfi
      cases fi with | mk fk _ _ _ =>
      cases fk <;> try cases h
      dsimp only at h ⊢; peel1 h => _ hc
      simp only [Bool.and_eq_true] at hc
      simp only [hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2,
        checkArgSubtypes_extendRegions (extra := extra) hc.2, Bool.and_self, ↓reduceIte]
      exact relocCheckFlatAux_extendRegions k h
  | .stackalloc _ _ _ _ _, h => by cases h
  | .call f _ args k _, h => by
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

private theorem relocCheckBlocksAux_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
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

public section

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

end

/-- Appending extra regions preserves `Fn.relocCheckTbl`. -/
private theorem Fn.relocCheckTbl_extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {tbl : SigTable} {hints : BlockHints} {fn : Fn}
    (h : fn.relocCheckTbl cfg tbl hints = true) :
    fn.relocCheckTbl ⟨cfg.regions ++ extra⟩ tbl hints = true := by
  dsimp only [Fn.relocCheckTbl] at h ⊢
  cases hlk : tbl.lookup fn.name with
  | none => rw [hlk] at h; cases h
  | some sig => rw [hlk] at h; exact Fn.relocCheck_extendRegions h

end LeanQbe.T
