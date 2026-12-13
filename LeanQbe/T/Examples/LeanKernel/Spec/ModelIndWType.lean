/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndBase

/-!
# W-Type Construction for Mutual Indexed Inductives (`LeanKernel/Spec/ModelIndWType`)

Builds the semantic inductive type family `I_0 .. I_{M-1}` and well-founded `ValidNode` trees for
any well-formed `VInductDecl` (`InductWFB InBound bud env decl okInd`) inside
`H : SemHierarchy InBound` (`0` `sorry`, `<= std3`):
- 2-element total-setoid `semW2` indicator-function lemma (`branchDom_spec`) proving
  `branchDom ∈ Uset` directly from `H.IsSetoid` with zero syntactic inversion,
- `curriedPi_sTotal_all_sEq_of_isSetoid` and `curriedPi_eq_const_of_isSetoid`,
- `nrSet`, `branchSet`, `shapeSet`, and W-type carrier `indW ∈ Uset` via `H.wtype_exists`,
- `ValidNode` inductive predicate, `ValidNode.mem_W`, `ValidNode.acc` (well-foundedness for
  `Acc.rec`), and `ValidNode.subsingleton_of_canLargeElim` (for subsingleton `Prop` large elim!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `semW2`, `decodeList`, & Total-Setoid `curriedPi` Lemmas -/

/-- Two-element set `{∅, {∅}}` used to inject canonical telescope tuples into `curriedPi`. -/
@[expose] def semW2 {InBound : Nat → Prop} (H : SemHierarchy InBound) : H.Val :=
  H.insert H.empty (H.singleton (H.singleton H.empty))

theorem empty_mem_semW2 {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    H.mem H.empty (semW2 H) :=
  H.mem_insert.mpr (Or.inl rfl)

theorem singleton_empty_mem_semW2 {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    H.mem (H.singleton H.empty) (semW2 H) :=
  H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))

theorem empty_ne_singleton_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    H.empty ≠ H.singleton H.empty := by
  intro h
  have hm : H.mem H.empty (H.singleton H.empty) := H.mem_singleton.mpr rfl
  rw [← h] at hm
  exact H.not_mem_empty _ hm

theorem semW2_mem_groth {InBound : Nat → Prop} {H : SemHierarchy InBound} {Uset : H.Val}
    (hG : H.Groth Uset) : H.mem (semW2 H) Uset :=
  hG.2.2.1 _ _ hG.2.1 (hG.singleton_mem (hG.singleton_mem hG.2.1))

/-- Extract `H.car S ∈ Uset` from `S ∈ Uset` for a setoid `S` in a Grothendieck `Uset`. -/
theorem car_mem_groth_of_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {Uset S : H.Val} (hG : H.Groth Uset) (hS : H.IsSetoid S) (hm : H.mem S Uset) :
    H.mem (H.car S) Uset := by
  obtain ⟨A, R, rfl, _⟩ := hS
  rw [H.car_mkSetoid]
  have h1 : H.mem (H.singleton A) Uset := hG.1 _ _ (H.mem_insert.mpr (Or.inl rfl)) hm
  exact hG.1 A _ (H.mem_singleton.mpr rfl) h1

/-- Inverse of `encodeList H` for lists of known length `n`. -/
@[expose] noncomputable def decodeList {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    Nat → H.Val → List H.Val
  | 0, _ => []
  | n + 1, e => H.fst e :: decodeList H n (H.snd e)

theorem decodeList_length {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    ∀ (n : Nat) (e : H.Val), (decodeList H n e).length = n
  | 0, _ => rfl
  | n + 1, e => by simp [decodeList, decodeList_length H n]

theorem decodeList_encodeList {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    ∀ (xs : List H.Val), decodeList H xs.length (encodeList H xs) = xs
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, encodeList, decodeList, H.fst_pair, H.snd_pair,
      decodeList_encodeList H xs]

theorem rawApp_rawLam_of_not_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {A a : H.Val} {f : H.Val → H.Val} (hna : ¬ H.mem a A) :
    H.rawApp (H.rawLam A f) a = H.empty := by
  apply H.ext; intro z
  rw [H.mem_rawApp, H.mem_rawLam]
  refine ⟨fun ⟨x, hx, _, _, hp⟩ => ?_, fun h => False.elim (H.not_mem_empty z h)⟩
  obtain ⟨rfl, _⟩ := H.pair_inj hp
  exact False.elim (hna hx)

theorem foldApps_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) (args : List H.Val) :
    foldApps H H.empty args = H.empty := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp only [foldApps_cons, H.rawApp_empty]; exact ih

theorem curriedPi_sTotal_all_sEq_of_isSetoid {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {W : H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr},
      H.IsSetoid (curriedPi H M v ρ tele fun _ => H.sTotal W) →
      ∀ g1 g2,
        H.mem g1 (H.car (curriedPi H M v ρ tele fun _ => H.sTotal W)) →
        H.mem g2 (H.car (curriedPi H M v ρ tele fun _ => H.sTotal W)) →
        H.sEq (curriedPi H M v ρ tele fun _ => H.sTotal W) g1 g2 := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro _ g1 g2 h1 h2
    simp only [curriedPi, H.sEq_sTotal] at h1 h2 ⊢
    exact ⟨by simpa [SemHierarchy.sTotal, H.car_mkSetoid] using h1,
      by simpa [SemHierarchy.sTotal, H.car_mkSetoid] using h2⟩
  | cons A rest ih =>
    intro hS g1 g2 h1 h2
    have hR := H.isSetoid_sPi_iff.mp hS
    rw [curriedPi, H.sEq_sPi hR]
    refine ⟨h1, h2, fun x hx => ?_⟩
    have h1x := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp h1).1).2 x hx
    have h2x := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp h2).1).2 x hx
    exact ih (hR.2.1 x hx) _ _ h1x h2x

theorem curriedLam_mem_curriedPi_sTotal_of_isSetoid {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {M : ConstInterp H} {v : Nat → Nat} {W : H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {body : List H.Val → H.Val},
      H.IsSetoid (curriedPi H M v ρ tele fun _ => H.sTotal W) →
      (∀ ρ', H.mem (body ρ') W) →
      H.mem (curriedLam H M v ρ tele body)
        (H.car (curriedPi H M v ρ tele fun _ => H.sTotal W)) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro body _ hW
    simp only [curriedLam, curriedPi, SemHierarchy.sTotal, H.car_mkSetoid]
    exact hW ρ
  | cons A rest ih =>
    intro body hS hW
    have hR := H.isSetoid_sPi_iff.mp hS
    rw [curriedLam, curriedPi]
    apply H.sLam_mem_sPi hR
    intro x y hxy
    have hx := hR.1.sEq_mem_left hxy
    have hy := hR.1.sEq_mem_right hxy
    have hm1 := ih (hR.2.1 x hx) hW
    have hm2 : H.mem (curriedLam H M v (y :: ρ) rest body)
        (H.car (curriedPi H M v (x :: ρ) rest fun _ => H.sTotal W)) := by
      have hxyEq := hR.2.2 x y hxy
      dsimp only at hxyEq
      rw [hxyEq]
      exact ih (hR.2.1 y hy) hW
    exact curriedPi_sTotal_all_sEq_of_isSetoid (hR.2.1 x hx) _ _ hm1 hm2

theorem curriedLam_const_empty {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    ∀ (ρ : List H.Val) (tele : List VExpr),
      curriedLam H M v ρ tele (fun _ => H.empty) = H.empty := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [curriedLam]
    have hfn : (fun x => curriedLam H M v (x :: ρ) _ fun _ => H.empty) = fun _ => H.empty :=
      funext fun x => ih (x :: ρ)
    rw [hfn, H.rawLam_const_empty]

theorem empty_mem_curriedPi_sTotal_of_isSetoid {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {M : ConstInterp H} {v : Nat → Nat} {W : H.Val}
    (heW : H.mem H.empty W) {ρ : List H.Val} {tele : List VExpr}
    (hS : H.IsSetoid (curriedPi H M v ρ tele fun _ => H.sTotal W)) :
    H.mem H.empty (H.car (curriedPi H M v ρ tele fun _ => H.sTotal W)) := by
  rw [← curriedLam_const_empty H M v ρ tele]
  exact curriedLam_mem_curriedPi_sTotal_of_isSetoid hS (fun _ => heW)

/-- Canonical telescope tuple predicate: `xs` satisfies `TeleRel` and equals its own `canonTele`. -/
@[expose] noncomputable def IsCanonTuple {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (tele : List VExpr)
    (xs : List H.Val) : Prop :=
  TeleRel H M v ρ ρ tele xs xs ∧ xs = canonTele H M v ρ tele xs

/-- Indicator curried lambda returning `{∅}` iff canonicalized `tele` args equal `target`. -/
@[expose] noncomputable def tupleIndicator {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (tele : List VExpr)
    (target : List H.Val) : H.Val :=
  curriedLam H M v ρ tele fun ρ' =>
    @dite _ (canonTele H M v ρ tele (ρ'.take tele.length).reverse = target)
      (Classical.propDecidable _) (fun _ => H.singleton H.empty) (fun _ => H.empty)

theorem take_reverse_append_len {α : Type _} (xs ρ : List α) :
    ((xs.reverse ++ ρ).take xs.length).reverse = xs := by
  have hlen : xs.reverse.length = xs.length := List.length_reverse
  rw [← hlen, List.take_left, List.reverse_reverse]

/-- Subset of `P = car (curriedPi tele (fun _ => sTotal semW2))` encoding all canonical tuples of
`tele` via their indicator functions. -/
@[expose] noncomputable def branchDom {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (tele : List VExpr) : H.Val :=
  let P := H.car (curriedPi H M v ρ tele fun _ => H.sTotal (semW2 H))
  H.sep (fun g => ∃ xs, IsCanonTuple H M v ρ tele xs ∧ tupleIndicator H M v ρ tele xs = g) P

theorem tupleIndicator_inj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ : List H.Val} {tele : List VExpr}
    {xs ys : List H.Val}
    (hxs : IsCanonTuple H M v ρ tele xs) (_hys : IsCanonTuple H M v ρ tele ys)
    (heq : tupleIndicator H M v ρ tele xs = tupleIndicator H M v ρ tele ys) : xs = ys := by
  have happ1 : foldApps H (tupleIndicator H M v ρ tele xs) xs = H.singleton H.empty := by
    rw [tupleIndicator, foldApps_curriedLam H M v hxs.1,
      show tele.length = xs.length from hxs.1.length_left.symm, take_reverse_append_len,
      dite_eq_left hxs.2.symm]
  have happ2 : foldApps H (tupleIndicator H M v ρ tele ys) xs =
      @dite _ (xs = ys) (Classical.propDecidable _)
        (fun _ => H.singleton H.empty) (fun _ => H.empty) := by
    rw [tupleIndicator, foldApps_curriedLam H M v hxs.1,
      show tele.length = xs.length from hxs.1.length_left.symm, take_reverse_append_len,
      ← hxs.2]
  rw [heq, happ2] at happ1
  by_cases h : xs = ys
  · exact h
  · rw [dite_eq_right h] at happ1
    exact False.elim (empty_ne_singleton_empty H happ1)

theorem branchDom_spec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {ρ : List H.Val} {tele : List VExpr}
    {Uset : H.Val} (hG : H.Groth Uset)
    (hPiS : H.IsSetoid (curriedPi H M v ρ tele fun _ => H.sTotal (semW2 H)))
    (hPmem : H.mem (H.car (curriedPi H M v ρ tele fun _ => H.sTotal (semW2 H))) Uset) :
    H.mem (branchDom H M v ρ tele) Uset ∧
    (∀ g, H.mem g (branchDom H M v ρ tele) ↔
      ∃ xs, IsCanonTuple H M v ρ tele xs ∧ tupleIndicator H M v ρ tele xs = g) := by
  refine ⟨hG.2.2.2.2.2.1 _ _ hPmem, fun g => ?_⟩
  rw [branchDom, H.mem_sep]
  refine ⟨fun h => h.2, fun ⟨xs, hxs, hgx⟩ => ⟨?_, ⟨xs, hxs, hgx⟩⟩⟩
  rw [← hgx]
  exact curriedLam_mem_curriedPi_sTotal_of_isSetoid hPiS fun _ => by
    split
    · exact singleton_empty_mem_semW2 H
    · exact empty_mem_semW2 H

/-- Semantic inversion of `foldApps (curriedLam tele body) args` from `H.IsSetoid`. -/
theorem isSetoid_foldApps_curriedLam_inv {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {args : List H.Val} {body : List H.Val → H.Val},
      args.length = tele.length →
      (∀ (i : Nat) (hi : i < tele.length) xs,
        TeleRel H M v ρ ρ (tele.take i) xs xs →
        H.IsSetoid (evalExpr H M v (xs.reverse ++ ρ) tele[i])) →
      H.IsSetoid (foldApps H (curriedLam H M v ρ tele body) args) →
      TeleRel H M v ρ ρ tele args args ∧
      foldApps H (curriedLam H M v ρ tele body) args = body (args.reverse ++ ρ) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro args body hlen _ _
    cases args with
    | nil => exact ⟨.nil, rfl⟩
    | cons _ _ => cases hlen
  | cons A rest ih =>
    intro args body hlen htele hS
    cases args with
    | nil => cases hlen
    | cons a as =>
      have hAS : H.IsSetoid (evalExpr H M v ρ A) := htele 0 (Nat.zero_lt_succ _) [] .nil
      have ham : H.mem a (H.car (evalExpr H M v ρ A)) := by
        by_cases h : H.mem a (H.car (evalExpr H M v ρ A))
        · exact h
        · rw [curriedLam, foldApps_cons, rawApp_rawLam_of_not_mem h, foldApps_empty] at hS
          exact False.elim (hS.ne_empty rfl)
      rw [curriedLam, foldApps_cons, H.rawApp_rawLam ham] at hS ⊢
      have htele' : ∀ (i : Nat) (hi : i < rest.length) xs,
          TeleRel H M v (a :: ρ) (a :: ρ) (rest.take i) xs xs →
          H.IsSetoid (evalExpr H M v (xs.reverse ++ (a :: ρ)) rest[i]) := fun i hi xs hxs => by
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi) (a :: xs)
          (.cons rfl hAS (hAS.sEq_refl ham) hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
      obtain ⟨htl, heq⟩ := ih (Nat.succ.inj hlen) htele' hS
      refine ⟨.cons rfl hAS (hAS.sEq_refl ham) htl, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using heq

/-- If `curriedPi ρ tele body` is a setoid and `body ρ' = T` whenever `H.IsSetoid (body ρ')`,
then `curriedPi ρ tele body = curriedPi ρ tele (fun _ => T)`! -/
theorem curriedPi_eq_const_of_isSetoid {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {T : H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {body : List H.Val → H.Val},
      H.IsSetoid (curriedPi H M v ρ tele body) →
      (∀ ρ', H.IsSetoid (body ρ') → body ρ' = T) →
      curriedPi H M v ρ tele body = curriedPi H M v ρ tele (fun _ => T) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro body hS hconst
    exact hconst ρ hS
  | cons A rest ih =>
    intro body hS hconst
    have hR := H.isSetoid_sPi_iff.mp hS
    simp only [curriedPi]
    exact H.sPi_congr rfl fun x hx => ih (hR.2.1 x hx) hconst

/-- Also extract `H.IsSetoid (body (xs.reverse ++ ρ))` for any `xs` satisfying `TeleRel`! -/
theorem isSetoid_curriedPi_body {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {body : List H.Val → H.Val} {xs : List H.Val},
      H.IsSetoid (curriedPi H M v ρ tele body) →
      TeleRel H M v ρ ρ tele xs xs →
      H.IsSetoid (body (xs.reverse ++ ρ)) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro body xs hS hxs
    cases hxs; exact hS
  | cons A rest ih =>
    intro body xs hS hxs
    cases hxs with
    | @cons _ _ _ _ x _ ys _ _ hAS hx htl =>
      have hR := H.isSetoid_sPi_iff.mp hS
      have hsub := ih (hR.2.1 x (hAS.sEq_mem_left hx)) htl
      simpa [List.reverse_cons, List.append_assoc] using hsub

/-! ## 2. Total-Setoid Model `M_W2` & Target Universe `inductUset` -/

/-- Constant total-setoid family `X_tot W`: `propTrue` at `level = 0`, `sTotal W` at `level ≥ 1`. -/
@[expose] noncomputable def totalFamilyX {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (decl : VInductDecl) (W : H.Val) :
    Nat → List Nat → List H.Val → List H.Val → H.Val :=
  fun _ us _ _ =>
    let v := fun i => us.getD i 0
    if decl.level.eval v = 0 then H.propTrue else H.sTotal W

theorem envModel_addIndTypes_total {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {W : H.Val}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hW : ∀ us, us.length = decl.uvars → okInd us →
      let v := fun i => us.getD i 0
      ∀ (hpos : 1 ≤ decl.level.eval v) (hb : InBound (decl.level.eval v)),
        H.mem W (H.U (decl.level.eval v) hpos hb)) :
    EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl (totalFamilyX H decl W)) := by
  apply envModel_addIndTypes hcl huses hM hwfb
  intro d hd us hlen hok v hlev ps1 ps2 idxs1 idxs2 _ _
  dsimp only [totalFamilyX]
  refine ⟨?_, rfl⟩
  by_cases hlv : decl.level.eval v = 0
  · have hlv' : decl.level.eval (fun i => us.getD i 0) = 0 := hlv
    have h0 : H.USetoid (decl.level.eval v) hlev = H.USetoid 0 H.inBound_zero := by
      congr 1
    rw [h0, H.mem_USetoid_zero]
    simp only [hlv', ↓reduceIte]
    exact H.mem_propSet.mpr (Or.inr rfl)
  · have hlv' : decl.level.eval (fun i => us.getD i 0) ≠ 0 := hlv
    simp only [hlv', ↓reduceIte]
    have hpos : 1 ≤ decl.level.eval v := Nat.pos_of_ne_zero hlv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlv
    change decl.level.eval v = k + 1 at hk
    have hWU := hW us hlen hok hpos hlev
    have hbk : InBound (k + 1) := hk ▸ hlev
    have hUeq : H.USetoid (decl.level.eval v) hlev = H.USetoid (k + 1) hbk := by congr 1
    rw [hUeq, H.mem_USetoid_succ]
    refine ⟨?_, H.isSetoid_sTotal (H.groth_UTop.1 W _ hWU (H.U_mem_UTop _ hpos hlev))⟩
    have hWU' : H.mem W (H.U (k + 1) (Nat.succ_pos k) hbk) := by
      have hUe : H.U (decl.level.eval v) hpos hlev = H.U (k + 1) (Nat.succ_pos k) hbk := by
        congr 1
      rwa [← hUe]
    have hGk := H.groth_U (k + 1) (Nat.succ_pos k) hbk
    exact hGk.pair_mem hWU' (hGk.prod_mem hWU' hWU')

/-- Target Grothendieck universe `inductUset` for `decl`: `U level` if `level ≥ 1`, else `UTop`. -/
@[expose] noncomputable def inductUset {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (k : Nat) (hk : InBound k) : H.Val :=
  match k, hk with
  | 0, _ => H.UTop
  | m + 1, hk' => H.U (m + 1) (Nat.succ_pos m) hk'

theorem inductUset_groth {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (k : Nat) (hk : InBound k) : H.Groth (inductUset H k hk) := by
  cases k with
  | zero => exact H.groth_UTop
  | succ m => exact H.groth_U (m + 1) (Nat.succ_pos m) hk

theorem inductUset_is_U_or_UTop {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (k : Nat) (hk : InBound k) :
    inductUset H k hk = H.UTop ∨ ∃ j hj hb, inductUset H k hk = H.U j hj hb := by
  cases k with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr ⟨m + 1, Nat.succ_pos m, hk, rfl⟩

theorem mem_inductUset_of_sort {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {u level : Nat} {hu : InBound u} {hlev : InBound level}
    (hle : u ≤ level ∨ level = 0) {S : H.Val}
    (hS : H.mem S (H.car (H.USetoid u hu))) :
    H.mem S (inductUset H level hlev) ∧ H.mem (H.car S) (inductUset H level hlev) := by
  have hSset := H.isSetoid_of_mem_USetoid hS
  have hmem : H.mem S (inductUset H level hlev) := by
    cases level with
    | zero => exact H.mem_UTop_of_mem_USetoid hS
    | succ m =>
      rcases hle with hle' | h0
      · exact (H.mem_USetoid_succ.mp (H.mem_USetoid_of_le hle' (hk2 := hlev) hS)).1
      · cases h0
  exact ⟨hmem, car_mem_groth_of_mem (inductUset_groth H level hlev) hSset hmem⟩

/-! ## 3. Non-Recursive Field Shapes (`nrSet`), Branching Sets, & `ValidNode` -/

/-- Build the set of canonical non-recursive field tuples `encodeList H nrRev` (with `H.empty`
in recursive slots) for constructor fields `fs`, tracking current reversed length `n`. -/
@[expose] noncomputable def nrSetAux {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) :
    Nat → List VExpr → H.Val → H.Val
  | _, [], acc => acc
  | n, F :: rest, acc =>
    let next :=
      if decl.hasIndOcc F then
        H.image (fun e => H.pair H.empty e) acc
      else
        H.sUnion (H.image (fun e =>
          let T := evalExpr H M v (decodeList H n e ++ psRev) F
          H.image (fun x => H.pair (H.canon T x) e) (H.car T)) acc)
    nrSetAux H M decl v psRev (n + 1) rest next

/-- Set of encoded canonical non-recursive field lists for constructor `c` at `psRev`. -/
@[expose] noncomputable def nrSet {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (c : VInductCtor) : H.Val :=
  nrSetAux H M decl v psRev 0 c.fields (H.singleton H.empty)

/-- Union of a finite list of sets in `H.Val`. -/
@[expose] def listUnion {InBound : Nat → Prop} (H : SemHierarchy InBound) : List H.Val → H.Val
  | [] => H.empty
  | s :: rest => H.union s (listUnion H rest)

theorem mem_listUnion {InBound : Nat → Prop} {H : SemHierarchy InBound} {z : H.Val} :
    ∀ {ss : List H.Val}, H.mem z (listUnion H ss) ↔ ∃ s ∈ ss, H.mem z s
  | [] => ⟨fun h => False.elim (H.not_mem_empty z h), fun ⟨_, h, _⟩ =>
      False.elim (List.not_mem_nil h)⟩
  | s :: rest => by
    rw [listUnion, H.mem_union, mem_listUnion]
    constructor
    · rintro (hz | ⟨t, ht, hzt⟩)
      · exact ⟨s, List.mem_cons_self, hz⟩
      · exact ⟨t, List.mem_cons_of_mem s ht, hzt⟩
    · rintro ⟨t, ht, hzt⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact Or.inl hzt
      · exact Or.inr ⟨t, ht', hzt⟩

theorem listUnion_mem_groth {InBound : Nat → Prop} {H : SemHierarchy InBound} {Uset : H.Val}
    (hG : H.Groth Uset) :
    ∀ {ss : List H.Val}, (∀ s ∈ ss, H.mem s Uset) → H.mem (listUnion H ss) Uset
  | [], _ => hG.2.1
  | s :: _, hs =>
    hG.union_mem (hs s List.mem_cons_self)
      (listUnion_mem_groth hG fun t ht => hs t (List.mem_cons_of_mem s ht))

/-- Shape set `S` for the mutual block `decl` at valuation `v` and parameters `psRev`:
elements are `pair (pair (natVal d) (natVal ci)) (encodeList nrRev)`. -/
@[expose] noncomputable def shapeSet {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) : H.Val :=
  listUnion H (decl.types.mapIdx fun d it =>
    listUnion H (it.ctors.mapIdx fun ci c =>
      H.image (fun nr => H.pair (H.pair (H.natVal d) (H.natVal ci)) nr)
        (nrSet H M decl v psRev c)))

/-- Branching position set `B(s)` for shape `s = pair (pair (natVal d) (natVal ci)) nr`:
disjoint union over recursive fields `t < (decl.recFieldsOf c).length` of
`pair (natVal t) g` where `g ∈ branchDom (recArgs_t)`. -/
@[expose] noncomputable def branchSetOfCtor {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (c : VInductCtor) (nrRev : List H.Val) : H.Val :=
  let F := c.fields.length
  listUnion H ((decl.recFieldsOf c).mapIdx fun t entry =>
    let (r, recArgs, _, _) := entry
    let prevRev := nrRev.drop (F - r)
    H.image (fun g => H.pair (H.natVal t) g) (branchDom H M v (prevRev ++ psRev) recArgs))

/-- Branching set `B(shape)` indexed by an arbitrary `shape : H.Val`. -/
@[expose] noncomputable def branchSet {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (shape : H.Val) : H.Val :=
  @dite _ (∃ (d ci : Nat) (hd : d < decl.types.length)
      (hci : ci < decl.types[d].ctors.length),
      H.fst shape = H.pair (H.natVal d) (H.natVal ci))
    (Classical.propDecidable _)
    (fun h =>
      let d := Classical.choose h
      let h1 := Classical.choose_spec h
      let ci := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let hd := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let hci := Classical.choose h3
      let c := decl.types[d].ctors[ci]
      branchSetOfCtor H M decl v psRev c (decodeList H c.fields.length (H.snd shape)))
    (fun _ => H.empty)

theorem branchSet_eq_of_tag {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psRev : List H.Val}
    {d ci : Nat} (hd : d < decl.types.length) (hci : ci < decl.types[d].ctors.length)
    (nrRev : List H.Val) (hlen : nrRev.length = decl.types[d].ctors[ci].fields.length) :
    branchSet H M decl v psRev (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)) =
    branchSetOfCtor H M decl v psRev decl.types[d].ctors[ci] nrRev := by
  have hex : ∃ (d' ci' : Nat) (_ : d' < decl.types.length)
      (_ : ci' < decl.types[d'].ctors.length),
      H.fst (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)) =
        H.pair (H.natVal d') (H.natVal ci') :=
    ⟨d, ci, hd, hci, H.fst_pair _ _⟩
  unfold branchSet
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hex)))
  have hspec' : H.pair (H.natVal d) (H.natVal ci) =
      H.pair (H.natVal (Classical.choose hex))
        (H.natVal (Classical.choose (Classical.choose_spec hex))) :=
    (H.fst_pair _ _).symm.trans hspec
  obtain ⟨hnd, hnci⟩ := H.pair_inj hspec'
  have hdEq : d = Classical.choose hex := H.natVal_inj hnd
  have hciEq : ci = Classical.choose (Classical.choose_spec hex) := H.natVal_inj hnci
  have hcongr : ∀ (d' ci' : Nat) (hd' : d' < decl.types.length)
      (hci' : ci' < decl.types[d'].ctors.length),
      d = d' → ci = ci' →
      branchSetOfCtor H M decl v psRev decl.types[d'].ctors[ci']
        (decodeList H decl.types[d'].ctors[ci'].fields.length (encodeList H nrRev)) =
      branchSetOfCtor H M decl v psRev decl.types[d].ctors[ci]
        (decodeList H decl.types[d].ctors[ci].fields.length (encodeList H nrRev)) := by
    rintro _ _ _ _ rfl rfl; rfl
  dsimp only
  rw [H.snd_pair, hcongr _ _ _ _ hdEq hciEq, ← hlen, decodeList_encodeList]

/-- Predicate asserting that `nrRev` is a valid canonical non-recursive field list for `c` at
`psRev` (length `c.fields.length`, `H.empty` at recursive slots, canonical elements at non-rec
slots). -/
@[expose] noncomputable def ValidNR {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (c : VInductCtor) (nrRev : List H.Val) : Prop :=
  nrRev.length = c.fields.length ∧
  ∀ (i : Nat) (hi : i < c.fields.length),
    let prevRev := nrRev.drop (c.fields.length - i)
    let x := nrRev.getD (c.fields.length - 1 - i) H.empty
    if decl.hasIndOcc c.fields[i] then
      x = H.empty
    else
      let T := evalExpr H M v (prevRev ++ psRev) c.fields[i]
      H.mem x (H.car T) ∧ x = H.canon T x

/-- Inductive predicate characterizing valid, well-indexed W-type nodes `w` belonging to inductive
`I_d` at canonical parameters `psRev` and canonical return indices `idxsCanon`! -/
inductive ValidNode {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) :
    H.Val → Nat → List H.Val → Prop where
  | mk {d ci : Nat} (hd : d < decl.types.length) (hci : ci < decl.types[d].ctors.length)
      {nrRev : List H.Val} {f : H.Val}
      (hnr : ValidNR H M decl v psRev decl.types[d].ctors[ci] nrRev)
      (hfGraph : f = H.rawLam (branchSetOfCtor H M decl v psRev decl.types[d].ctors[ci] nrRev)
        (fun b => H.rawApp f b))
      (hchildren : ∀ (t : Nat) (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length),
        let c := decl.types[d].ctors[ci]
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v (prevRev ++ psRev) entry.2.1 xs →
          let recIdxVals := entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psRev))
          let targetIdxs := (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).indices
          ValidNode H M decl v psRev
            (H.rawApp f (H.pair (H.natVal t)
              (tupleIndicator H M v (prevRev ++ psRev) entry.2.1 xs)))
            entry.2.2.1 (canonTele H M v psRev targetIdxs recIdxVals)) :
      ValidNode H M decl v psRev
        (H.pair (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)) f)
        d (canonTele H M v psRev decl.types[d].indices
          (decl.types[d].ctors[ci].indices.map (evalExpr H M v (nrRev ++ psRev))))

/-- Direct child relation on W-type nodes (used for `Acc.rec` recursor definition). -/
@[expose] def NodeChild {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val)
    (child parent : H.Val) : Prop :=
  ∃ shape f b,
    parent = H.pair shape f ∧
    H.mem b (branchSet H M decl v psRev shape) ∧
    child = H.rawApp f b

/-- Every `ValidNode` is accessible under `NodeChild` (`Acc`), enabling total `Acc.rec` recursion
into `H.Val` at ANY universe! -/
theorem ValidNode.acc {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psRev : List H.Val}
    {w : H.Val} {d : Nat} {idxs : List H.Val}
    (h : ValidNode H M decl v psRev w d idxs) :
    Acc (NodeChild H M decl v psRev) w := by
  induction h with
  | @mk d ci hd hci nrRev f hnr _ hchildren ih =>
    apply Acc.intro
    rintro child ⟨shape, f', b, hpair, hb, rfl⟩
    obtain ⟨rfl, rfl⟩ := H.pair_inj hpair
    rw [branchSet_eq_of_tag hd hci nrRev hnr.1] at hb
    rw [branchSetOfCtor, mem_listUnion] at hb
    obtain ⟨s, hs, hbs⟩ := hb
    rw [List.mem_mapIdx] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨g, hg, hbEq⟩ := H.mem_image.mp hbs
    rw [← hbEq]
    -- `g ∈ branchDom` gives `xs` with `IsCanonTuple` and `tupleIndicator xs = g`!
    rw [branchDom, H.mem_sep] at hg
    obtain ⟨_, xs, hxs, rfl⟩ := hg
    exact ih t ht xs hxs

/-- Subsingleton uniqueness of `ValidNode` when `decl` satisfies the 1-constructor `CanLargeElim`
criterion (`decl.types = [it]`, `it.ctors = [c]`, every non-`Prop` field appears in `c.indices`)
at `level = 0`! -/
theorem ValidNode.subsingleton_of_canLargeElim {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psRev : List H.Val}
    {it : VInductType} {c : VInductCtor}
    (htypes : decl.types = [it]) (hctors : it.ctors = [c])
    (hsub : ∀ (i : Nat) (hi : i < c.fields.length),
      (decl.hasIndOcc c.fields[i] = false →
        (∀ prevRev, evalExpr H M v (prevRev ++ psRev) c.fields[i] ∈
          ([H.propFalse, H.propTrue] : List H.Val)) ∨
        ∃ (k : Nat) (hk : k < c.indices.length),
          c.indices[k] = .bvar (c.fields.length - 1 - i) ∧
          ∀ (nrRev : List H.Val), nrRev.length = c.fields.length →
            (canonTele H M v psRev it.indices
              (c.indices.map (evalExpr H M v (nrRev ++ psRev)))).getD k H.empty =
            H.canon (evalExpr H M v (nrRev.drop (c.fields.length - i) ++ psRev) c.fields[i])
              (nrRev.getD (c.fields.length - 1 - i) H.empty))) :
    ∀ {w1 w2 : H.Val} {d : Nat} {idxs : List H.Val},
      ValidNode H M decl v psRev w1 d idxs →
      ValidNode H M decl v psRev w2 d idxs →
      w1 = w2 := by
  intro w1 w2 d idxs h1
  induction h1 generalizing w2 with
  | @mk d1 ci1 hd1 hci1 nr1 f1 hnr1 hf1g hch1 ih1 =>
    intro h2
    generalize hidx0 : canonTele H M v psRev decl.types[d1].indices
      (decl.types[d1].ctors[ci1].indices.map (evalExpr H M v (nr1 ++ psRev))) = idxs0 at h2
    cases h2 with
    | @mk d2 ci2 hd2 hci2 nr2 f2 hnr2 hf2g hch2 =>
      have hd10 : d1 = 0 := by simp [htypes] at hd1; omega
      have hci10 : ci1 = 0 := by subst hd10; simp [htypes, hctors] at hci1; omega
      have hci20 : ci2 = 0 := by subst hd10; simp [htypes, hctors] at hci2; omega
      subst hd10; subst hci10; subst hci20
      -- Step 1: `nr1 = nr2` by strong induction on field index `i` (from `0` to `c.fields.length -
      -- 1`)!
      have hnr1len : nr1.length = c.fields.length := by simpa [htypes, hctors] using hnr1.1
      have hnr2len : nr2.length = c.fields.length := by simpa [htypes, hctors] using hnr2.1
      have hnrEq : nr1 = nr2 := by
        suffices ∀ (k : Nat), k ≤ c.fields.length →
            nr1.drop (c.fields.length - k) = nr2.drop (c.fields.length - k) by
          have h := this c.fields.length (Nat.le_refl _)
          simpa using h
        intro k
        induction k with
        | zero =>
          intro _
          simp [List.drop_eq_nil_of_le (Nat.le_of_eq hnr1len),
            List.drop_eq_nil_of_le (Nat.le_of_eq hnr2len)]
        | succ m ih =>
          intro hm
          have hlt : m < c.fields.length := hm
          have hprev := ih (Nat.le_of_lt hlt)
          have h1i := hnr1.2 m (by simpa [htypes, hctors] using hlt)
          have h2i := hnr2.2 m (by simpa [htypes, hctors] using hlt)
          simp only [htypes, hctors, List.getElem_cons_zero] at h1i h2i
          have hpos1 : c.fields.length - (m + 1) < nr1.length := by omega
          have hpos2 : c.fields.length - (m + 1) < nr2.length := by omega
          have hsubEq : c.fields.length - (m + 1) + 1 = c.fields.length - m := by omega
          rw [List.drop_eq_getElem_cons hpos1, List.drop_eq_getElem_cons hpos2, hsubEq, hprev]
          congr 1
          have hidx1 : nr1.getD (c.fields.length - 1 - m) H.empty = nr1[c.fields.length - (m +
            1)] := by
            have he : c.fields.length - 1 - m = c.fields.length - (m + 1) := by omega
            simp [List.getD, he, List.getElem?_eq_getElem hpos1]
          have hidx2 : nr2.getD (c.fields.length - 1 - m) H.empty = nr2[c.fields.length - (m +
            1)] := by
            have he : c.fields.length - 1 - m = c.fields.length - (m + 1) := by omega
            simp [List.getD, he, List.getElem?_eq_getElem hpos2]
          by_cases hocc : decl.hasIndOcc c.fields[m] = true
          · simp only [hocc, ↓reduceIte] at h1i h2i
            rw [← hidx1, ← hidx2, h1i, h2i]
          · have hno : decl.hasIndOcc c.fields[m] = false := by
              cases h0 : decl.hasIndOcc c.fields[m] with
              | false => rfl
              | true => exact False.elim (hocc h0)
            simp only [hno, Bool.false_eq_true, ↓reduceIte] at h1i h2i
            rcases hsub m hlt hno with hprop | ⟨idxK, hidxK, _, hcanonK⟩
            · have hp1 := hprop (nr1.drop (c.fields.length - m))
              have hp2 := hprop (nr2.drop (c.fields.length - m))
              rw [hprev] at h1i hp1
              have hmemP : H.mem (evalExpr H M v (nr2.drop (c.fields.length - m) ++ psRev)
                  c.fields[m]) H.propSet := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
                exact H.mem_propSet.mpr hp2
              have hirr := H.prop_proof_irrel hmemP h1i.1 h2i.1
              rw [← hidx1, ← hidx2, hirr.1, hirr.2.1]
            · have hk1 := hcanonK nr1 hnr1len
              have hk2 := hcanonK nr2 hnr2len
              have hidxEq' : canonTele H M v psRev it.indices
                  (c.indices.map (evalExpr H M v (nr1 ++ psRev))) =
                canonTele H M v psRev it.indices
                  (c.indices.map (evalExpr H M v (nr2 ++ psRev))) := by
                simpa [htypes, hctors] using hidx0
              rw [← hidx1, ← hidx2, h1i.2, h2i.2, ← hk1, ← hk2, hidxEq']
      subst hnrEq
      -- Step 2: `f1 = f2` by `hf1g`, `hf2g`, and `ih1` on every branch `b ∈ branchSetOfCtor`!
      congr 1
      rw [hf1g, hf2g]
      apply H.rawLam_congr
      intro b hb
      rw [branchSetOfCtor, mem_listUnion] at hb
      obtain ⟨s, hs, hbs⟩ := hb
      rw [List.mem_mapIdx] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨g, hg, hbEq⟩ := H.mem_image.mp hbs
      rw [← hbEq]
      rw [branchDom, H.mem_sep] at hg
      obtain ⟨_, xs, hxs, rfl⟩ := hg
      exact ih1 t ht xs hxs (hch2 t ht xs hxs)

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
