/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Generic Frame-Widening & Composition Lemmas (`Kissat.Proofs.Lib.ArrContractLemmas`)

Proves `Spec.Le.trans`, `ArrVals.patch` algebra, `ArrLensOk` / `ArrSet` O(k) preservation,
`FrameCfgStable` helpers, unified `ArrContract` / `M6ArrContract` widening and adaptation,
`Env.Has.widen`, the `arr_widen` / `arr_lens_ok` tactics, and the `arr_contract_bundle!` /
`m6_arr_contract_bundle!` command macros (`0` `Src.*`, `0` `FullMem`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T

/-- Transitivity of `Spec.Le` (`S ≤ T` and `T ≤ U` implies `S ≤ U`). -/
public theorem Spec.Le.trans {as bs : List Ty} {S T U : Spec as bs}
    (h1 : S.Le T) (h2 : T.Le U) : S.Le U :=
  fun xs m Q X h => h2 xs m Q X (h1 xs m Q X h)

end LeanQbe.T

namespace LeanQbe.T.Examples.Kissat.Spec.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. `ArrVals.patch` Algebra -/

public theorem ArrVals.patch_nil (old new : ArrVals) :
    ArrVals.patch [] old new = old := rfl

public theorem ArrVals.patch_cons (a : ArrayFieldTag) (as : List ArrayFieldTag)
    (old new : ArrVals) :
    ArrVals.patch (a :: as) old new = (ArrVals.patch as old new).set a (new a) := rfl

@[simp] public theorem ArrVals.patch_get_of_mem {old new : ArrVals} {a : ArrayFieldTag} :
    ∀ {arrs : List ArrayFieldTag}, a ∈ arrs → (ArrVals.patch arrs old new) a = new a
  | [], h => nomatch h
  | b :: bs, h => by
    by_cases hab : a = b
    · subst hab; simp [ArrVals.patch]
    · simp only [ArrVals.patch, ArrVals.get_set_ne _ hab]
      exact ArrVals.patch_get_of_mem (List.mem_of_ne_of_mem hab h)

@[simp] public theorem ArrVals.patch_get_of_not_mem {old new : ArrVals} {a : ArrayFieldTag} :
    ∀ {arrs : List ArrayFieldTag}, a ∉ arrs → (ArrVals.patch arrs old new) a = old a
  | [], _ => rfl
  | b :: bs, h => by
    have hab : a ≠ b := fun heq => h (heq ▸ List.mem_cons_self)
    have hnin : a ∉ bs := fun hmem => h (List.mem_cons_of_mem b hmem)
    simp only [ArrVals.patch, ArrVals.get_set_ne _ hab]
    exact ArrVals.patch_get_of_not_mem hnin

public theorem ArrVals.patch_get (arrs : List ArrayFieldTag) (old new : ArrVals)
    (a : ArrayFieldTag) :
    (ArrVals.patch arrs old new) a = if a ∈ arrs then new a else old a := by
  by_cases ha : a ∈ arrs
  · simp [ha, ArrVals.patch_get_of_mem ha]
  · simp [ha, ArrVals.patch_get_of_not_mem ha]

public theorem ArrVals.patch_self (arrs : List ArrayFieldTag) (vs : ArrVals) :
    ArrVals.patch arrs vs vs = vs := by
  apply ArrVals.ext; intro a; rw [ArrVals.patch_get]; split <;> rfl

public theorem ArrVals.patch_eq_of_not_mem {arrs : List ArrayFieldTag} {old new : ArrVals}
    (h : ∀ a, a ∉ arrs → new a = old a) :
    ArrVals.patch arrs old new = new := by
  apply ArrVals.ext; intro a; rw [ArrVals.patch_get]
  split
  · rfl
  · rename_i ha; exact (h a ha).symm

public theorem ArrVals.patch_congr_new {arrs : List ArrayFieldTag} {old new₁ new₂ : ArrVals}
    (h : ∀ a ∈ arrs, new₁ a = new₂ a) :
    ArrVals.patch arrs old new₁ = ArrVals.patch arrs old new₂ := by
  apply ArrVals.ext; intro a; rw [ArrVals.patch_get, ArrVals.patch_get]
  split
  · rename_i ha; exact h a ha
  · rfl

public theorem ArrVals.patch_idem (arrs : List ArrayFieldTag) (old new : ArrVals) :
    ArrVals.patch arrs old (ArrVals.patch arrs old new) = ArrVals.patch arrs old new := by
  apply ArrVals.ext; intro a
  by_cases ha : a ∈ arrs <;> simp [ha]

public theorem ArrVals.set_get_self (vs : ArrVals) (a : ArrayFieldTag) :
    vs.set a (vs a) = vs := by
  apply ArrVals.ext; intro b
  by_cases h : b = a
  · subst h; exact ArrVals.get_set_self vs b (vs b)
  · exact ArrVals.get_set_ne vs h (vs a)

public theorem ArrVals.get_set_of_not_mem {vs : ArrVals} {a b : ArrayFieldTag}
    {xs : List (Val a.elemTy)} {sub : List ArrayFieldTag}
    (ha : a ∈ sub) (hb : b ∉ sub) :
    (vs.set a xs) b = vs b :=
  ArrVals.get_set_ne vs (show b ≠ a from fun heq => hb (heq ▸ ha)) xs

public theorem ArrVals.patch_singleton (a : ArrayFieldTag) (old new : ArrVals) :
    ArrVals.patch [a] old new = old.set a (new a) := rfl

public theorem ArrVals.patch_eq_of_eq {sub : List ArrayFieldTag} {old new out : ArrVals}
    (hin : ∀ a ∈ sub, out a = new a) (hout : ∀ a, a ∉ sub → out a = old a) :
    out = ArrVals.patch sub old new := by
  apply ArrVals.ext; intro a; rw [ArrVals.patch_get]
  split
  · rename_i ha; exact hin a ha
  · rename_i ha; exact hout a ha

public theorem ArrVals.patch_cons_self {a : ArrayFieldTag} {as : List ArrayFieldTag}
    {old new : ArrVals} (h : new a = old a) (hnin : a ∉ as) :
    ArrVals.patch (a :: as) old new = ArrVals.patch as old new := by
  rw [ArrVals.patch_cons, h, ← ArrVals.patch_get_of_not_mem (old := old) (new := new) hnin,
    ArrVals.set_get_self]

/-! ## 2. Footprint-Preservation Composition Lemmas (`ArrLensOk` & `ArrSet`) -/

public theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ a ∈ ([] : List α), P a :=
  fun _ h => nomatch h

public theorem forall_mem_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ a ∈ xs, P a) : ∀ a ∈ x :: xs, P a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact hx
  · exact hxs a ha'

public theorem ArrLensOk.nil {h : FullHdr} {vs : ArrVals} : ArrLensOk h [] vs :=
  fun _ h => nomatch h

public theorem ArrLensOk.cons {h : FullHdr} {a : ArrayFieldTag} {as : List ArrayFieldTag}
    {vs : ArrVals} (ha : (vs a).length = expectedArrLen h a) (has : ArrLensOk h as vs) :
    ArrLensOk h (a :: as) vs :=
  forall_mem_cons ha has

public theorem ArrLensOk.subset {h : FullHdr} {sub as : List ArrayFieldTag} {vs : ArrVals}
    (hsub : sub ⊆ as) (hl : ArrLensOk h as vs) : ArrLensOk h sub vs :=
  fun a ha => hl a (hsub ha)

public theorem ArrLensOk.congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hl a ha).trans (expectedArrLen_congr_hdr hc a).symm

public theorem ArrLensOk.set_eq {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hl : ArrLensOk h as vs) (hxs : xs.length = (vs a).length) :
    ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; rw [ArrVals.get_set_self, hxs]; exact hl b hb
  · rw [ArrVals.get_set_ne vs hba xs]; exact hl b hb

public theorem ArrLensOk.patch {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hl : ArrLensOk h as vs) (hl' : ArrLensOk h' sub vs') :
    ArrLensOk h' as (ArrVals.patch sub vs vs') := by
  intro a ha
  rw [ArrVals.patch_get]
  split
  · rename_i hs; exact hl' a hs
  · rw [expectedArrLen_congr_hdr hc a]; exact hl a ha

public theorem ArrLensOk.of_patch_eq {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' out : ArrVals}
    (hl : ArrLensOk h as vs) (hl' : ArrLensOk h' sub vs')
    (heq : out = ArrVals.patch sub vs vs') :
    ArrLensOk h' as out :=
  heq ▸ ArrLensOk.patch hc hl hl'

public theorem ArrLensOk.patch_self_hdr {as sub : List ArrayFieldTag} {h : FullHdr}
    {vs vs' : ArrVals} (hl : ArrLensOk h as vs) (hl' : ArrLensOk h sub vs') :
    ArrLensOk h as (ArrVals.patch sub vs vs') :=
  ArrLensOk.patch (FullHdr.CfgEq.refl h) hl hl'

public theorem ArrSet.congr_vals_patch {h : FullHdr} {sub : List ArrayFieldTag}
    {old new : ArrVals} :
    ArrSet h sub (ArrVals.patch sub old new) = ArrSet h sub new :=
  ArrSet.congr_vals fun _ ha => ArrVals.patch_get_of_mem ha

public theorem ArrSet.congr_vals_patch_disjoint {h : FullHdr} {as sub : List ArrayFieldTag}
    {old new : ArrVals} (hdisj : ∀ a ∈ as, a ∉ sub) :
    ArrSet h as (ArrVals.patch sub old new) = ArrSet h as old :=
  ArrSet.congr_vals fun a ha => ArrVals.patch_get_of_not_mem (hdisj a ha)

public theorem ArrSet.congr_vals_patch_filter {h : FullHdr} {big sub : List ArrayFieldTag}
    {old new : ArrVals} :
    ArrSet h (big.filter (· ∉ sub)) (ArrVals.patch sub old new) =
      ArrSet h (big.filter (· ∉ sub)) old :=
  ArrSet.congr_vals_patch_disjoint fun _ ha => by
    simpa [List.mem_filter] using (List.mem_filter.mp ha).2

public theorem ArrSet.patch_merge_eq {h h' : FullHdr} {big sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h') (hsub : sub ⊆ big)
    (hnd : big.Nodup) (hndc : sub.Nodup) :
    (ArrSet h' sub vs' ⋆ ArrSet h (big.filter (· ∉ sub)) vs) =
      ArrSet h' big (ArrVals.patch sub vs vs') := by
  rw [ArrSet.carve (h := h') sub hsub hnd hndc,
    ArrSet.congr_vals_patch, ArrSet.congr_vals_patch_filter,
    ArrSet.congr_hdr (as := big.filter (· ∉ sub)) hc.symm]

public theorem ArrSet.carve_mem_prefix {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    {h : FullHdr} {vs : ArrVals} {P Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ ArrSet h as vs ⋆ Rest) m) :
    (P ⋆ ArrSet h sub vs ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m := by
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) sub hsub hnd_as hnd_sub] at hm
  simpa only [sep_assoc] using hm

public theorem ArrSet.merge_patch_mem_prefix {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    {P' Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (P' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (P' ⋆ ArrSet h' as (ArrVals.patch sub vs vs') ⋆ Rest) m' := by
  rw [← ArrSet.patch_merge_eq hc hsub hnd_as hnd_sub]
  simpa only [sep_assoc] using hm'

public theorem ArrSet.merge_eq_mem_prefix {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hun : ∀ a, a ∉ sub → vs' a = vs a) {P' Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (P' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (P' ⋆ ArrSet h' as vs' ⋆ Rest) m' := by
  have hm2 := ArrSet.merge_patch_mem_prefix hsub hnd_as hnd_sub hc hm'
  rwa [ArrVals.patch_eq_of_not_mem hun] at hm2

public theorem ArrSet.merge_frame_patch_mem {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    {hp : BitVec 64} {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : FrameCfgStable F)
    {P' Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (P' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ F hp h ⋆ Rest)) m') :
    (P' ⋆ ArrSet h' as (ArrVals.patch sub vs vs') ⋆ F hp h' ⋆ Rest) m' := by
  rw [← hF hp h h' hc]
  have h1 := ArrSet.merge_patch_mem_prefix hsub hnd_as hnd_sub hc
    (Rest := F hp h ⋆ Rest) (by simpa only [sep_assoc] using hm')
  simpa only [sep_assoc] using h1

public theorem ArrSet.carve_mem {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ Rest) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m :=
  ArrSet.carve_mem_prefix hsub hnd_as hnd_sub hm

public theorem ArrSet.merge_patch_mem {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' as (ArrVals.patch sub vs vs') ⋆ Rest) m' :=
  ArrSet.merge_patch_mem_prefix hsub hnd_as hnd_sub hc hm'

public theorem ArrSet.merge_eq_mem {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hun : ∀ a, a ∉ sub → vs' a = vs a) {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ Rest) m' :=
  ArrSet.merge_eq_mem_prefix hsub hnd_as hnd_sub hc hun hm'

public theorem ArrSet.carve_sub_congr {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hcfg : h.CfgEq h') (hout : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') ∧
    ArrSet h' as vs' = (ArrSet h' sub vs' ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') := by
  have hc1 := ArrSet.carve (h := h) (vs := vs) sub hsub hnd_as hnd_sub
  have hc2 := ArrSet.carve (h := h') (vs := vs') sub hsub hnd_as hnd_sub
  have htail : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    refine ArrSet.congr_vals fun a ha => ?_
    exact (hout a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  exact ⟨hc1.trans (congrArg (ArrSet h sub vs ⋆ ·) htail), hc2⟩

/-! ## 3. `FrameCfgStable` & `Spec.XFree` Combinators -/

public theorem frameCfgStable_const (P : BitVec 64 → Mem 64 → Prop) :
    FrameCfgStable (fun hp _ => P hp) :=
  fun _ _ _ _ => rfl

public theorem frameCfgStable_emp :
    FrameCfgStable (fun _ _ => emp) :=
  fun _ _ _ _ => rfl

public theorem frameCfgStable_m6 (ext : List (BitVec 64)) :
    FrameCfgStable (fun hp _ => array64 (hp - 2304#64) ext) :=
  fun _ _ _ _ => rfl

public theorem frameCfgStable_sep {F₁ F₂ : BitVec 64 → FullHdr → Mem 64 → Prop}
    (h₁ : FrameCfgStable F₁) (h₂ : FrameCfgStable F₂) :
    FrameCfgStable (fun hp h => F₁ hp h ⋆ F₂ hp h) :=
  fun hp h1 h2 hc => by dsimp only; rw [h₁ hp h1 h2 hc, h₂ hp h1 h2 hc]

public theorem ArrContract.toSpec_xfree {as rs G} (c : ArrContract as rs G) :
    c.toSpec.XFree :=
  fun _ _ _ _ _ h => h

public theorem ArrContract.onFootprint_xfree {as rs G} (c : ArrContract as rs G)
    (big : List ArrayFieldTag) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → ArrVals → Prop) :
    (c.onFootprint big F W).XFree :=
  fun _ _ _ _ _ h => h

public theorem M6ArrContract.toSpec_xfree {as rs G} (c : M6ArrContract as rs G) :
    c.toSpec.XFree :=
  fun _ _ _ _ _ h => h

public theorem M6ArrContract.onFootprint_xfree {as rs G} (c : M6ArrContract as rs G)
    (big : List ArrayFieldTag) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → List (BitVec 64) → ArrVals → Prop) :
    (c.onFootprint big F W).XFree :=
  fun _ _ _ _ _ h => h

/-! ## 4. Generic Frame-Widening Theorems (`ArrContract.widen` & `M6ArrContract.widen`) -/

private theorem sep_swap23 {A B C D E : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C) ⋆ (D ⋆ E)) = (A ⋆ B ⋆ D ⋆ (C ⋆ E)) := by
  simp only [sep_assoc, sep_comm_l C D]

/-- Generic frame-widening theorem: any `ArrContract` with `c.arrs ⊆ big`, `CfgEq`-preserving
`post`, and `CfgEq`-stable caller frame `F` widens to `(c.onFootprint big F W).Le c.toSpec`. -/
public theorem ArrContract.widen {as rs G} (c : ArrContract as rs G)
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → ArrVals → Prop}
    (hsub : c.arrs ⊆ big) (hnd : big.Nodup) (hndc : c.arrs.Nodup)
    (hcfg : ∀ args g h vs res h' vs', c.post args g h vs res h' vs' → h.CfgEq h')
    (hF : FrameCfgStable F) :
    (c.onFootprint big F W).Le c.toSpec := by
  rintro args m Q X ⟨g, h, vs, R, hpre, _hW, hm, hNoop, hQ⟩
  have hmc := ArrSet.carve_mem_prefix hsub hnd hndc (Rest := F (c.hp args) h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  refine ⟨g, h, vs, ArrSet h (big.filter (· ∉ c.arrs)) vs ⋆ F (c.hp args) h ⋆ R,
    hpre, by simpa only [sep_assoc] using hmc,
    hNoop, fun res h' vs' m' hpost hm' =>
      hQ res h' vs' m' hpost
        (ArrSet.merge_frame_patch_mem hsub hnd hndc (hcfg _ _ _ _ _ _ _ hpost) hF hm')⟩

/-- Composed widening directly onto a canonical `Spec` `S` via `c.toSpec.Le S`. -/
public theorem ArrContract.widen_le {as rs G} (c : ArrContract as rs G) {S : Spec as rs}
    (hS : c.toSpec.Le S) {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : c.arrs ⊆ big) (hnd : big.Nodup) (hndc : c.arrs.Nodup)
    (hcfg : ∀ args g h vs res h' vs', c.post args g h vs res h' vs' → h.CfgEq h')
    (hF : FrameCfgStable F) :
    (c.onFootprint big F W).Le S :=
  (c.widen hsub hnd hndc hcfg hF).trans hS

/-- Monotonicity of `ArrContract.onFootprint` in the caller precondition `W`. -/
public theorem ArrContract.onFootprint_weaken_pre {as rs G} (c : ArrContract as rs G)
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W₁ W₂ : FullHdr → ArrVals → Prop} (hW : ∀ h vs, W₂ h vs → W₁ h vs) :
    (c.onFootprint big F W₂).Le (c.onFootprint big F W₁) := by
  rintro args m Q X ⟨g, h, vs, R, hpre, hw, hm, hNoop, hQ⟩
  exact ⟨g, h, vs, R, hpre, hW h vs hw, hm, hNoop, hQ⟩

/-- Nested footprint widening: widen `(c.onFootprint mid F₁ W₁)` to a larger footprint `big`
with additional frame `F₂`. -/
public theorem ArrContract.onFootprint_widen {as rs G} (c : ArrContract as rs G)
    {mid big : List ArrayFieldTag}
    {F₁ F₂ : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W₁ W₂ : FullHdr → ArrVals → Prop}
    (hsub : mid ⊆ big) (hndb : big.Nodup) (hndm : mid.Nodup)
    (hsubc : c.arrs ⊆ mid)
    (hW : ∀ h vs, W₂ h vs → W₁ h vs)
    (hcfg : ∀ args g h vs res h' vs', c.post args g h vs res h' vs' → h.CfgEq h')
    (hF₂ : FrameCfgStable F₂) :
    (c.onFootprint big (fun hp h => F₁ hp h ⋆ F₂ hp h) W₂).Le
      (c.onFootprint mid F₁ W₁) := by
  rintro args m Q X ⟨g, h, vs, R, hpre, hw, hm, hNoop, hQ⟩
  rw [ArrSet.carve mid hsub hndb hndm] at hm
  refine ⟨g, h, vs, ArrSet h (big.filter (· ∉ mid)) vs ⋆ F₂ (c.hp args) h ⋆ R,
    hpre, hW h vs hw, ?_, hNoop, ?_⟩
  · dsimp only at hm
    simpa only [sep_assoc] using (congrFun sep_swap23 m).mp (by simpa only [sep_assoc] using hm)
  · intro res h' vs' m' hpost hm'
    have hc : h.CfgEq h' := hcfg args g h vs res h' vs' hpost
    refine hQ res h' vs' m' hpost ?_
    have hfilt : ArrSet h' (big.filter (· ∉ mid)) (ArrVals.patch c.arrs vs vs') =
        ArrSet h (big.filter (· ∉ mid)) vs := by
      rw [ArrSet.congr_hdr (as := big.filter (· ∉ mid)) hc.symm]
      exact ArrSet.congr_vals_patch_disjoint fun a ha hmem =>
        (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2 : a ∉ mid) (hsubc hmem)
    rw [ArrSet.carve (h := h') mid hsub hndb hndm, hfilt]
    dsimp only
    rw [← hF₂ (c.hp args) h h' hc]
    simpa only [sep_assoc] using (congrFun sep_swap23 m').mpr (by simpa only [sep_assoc] using hm')

/-- `M6ArrContract` frame-widening theorem preserving `M6HdrExt` alongside `ArrSet`. -/
public theorem M6ArrContract.widen {as rs G} (c : M6ArrContract as rs G)
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hsub : c.arrs ⊆ big) (hnd : big.Nodup) (hndc : c.arrs.Nodup)
    (hcfg : ∀ args g h ext vs res h' ext' vs',
      c.post args g h ext vs res h' ext' vs' → h.CfgEq h')
    (hF : FrameCfgStable F) :
    (c.onFootprint big F W).Le c.toSpec := by
  rintro args m Q X ⟨g, h, ext, vs, R, hpre, _hW, hm, hNoop, hQ⟩
  have hmc := ArrSet.carve_mem_prefix hsub hnd hndc
    (P := Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext)
    (by simpa only [sep_assoc] using hm)
  refine ⟨g, h, ext, vs, ArrSet h (big.filter (· ∉ c.arrs)) vs ⋆ F (c.hp args) h ⋆ R,
    hpre, by simpa only [sep_assoc] using hmc, hNoop, fun res h' ext' vs' m' hpost hm' => ?_⟩
  have hmg := ArrSet.merge_frame_patch_mem hsub hnd hndc (hcfg _ _ _ _ _ _ _ _ _ hpost) hF
    (P' := Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext')
    (by simpa only [sep_assoc] using hm')
  exact hQ res h' ext' vs' m' hpost (by simpa only [sep_assoc] using hmg)

/-- Composed `M6ArrContract` widening directly onto a canonical `Spec` `S`. -/
public theorem M6ArrContract.widen_le {as rs G} (c : M6ArrContract as rs G) {S : Spec as rs}
    (hS : c.toSpec.Le S) {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hsub : c.arrs ⊆ big) (hnd : big.Nodup) (hndc : c.arrs.Nodup)
    (hcfg : ∀ args g h ext vs res h' ext' vs',
      c.post args g h ext vs res h' ext' vs' → h.CfgEq h')
    (hF : FrameCfgStable F) :
    (c.onFootprint big F W).Le S :=
  (c.widen hsub hnd hndc hcfg hF).trans hS

/-! ## 4b. `ArrContract.adapt` / `M6ArrContract.adapt` & Direct Widening Combinators -/

/-- Compose a widened `ArrContract` onto a caller spec (`S_dep ≤ c.onFootprint ≤ S_canon`). -/
public theorem ArrContract.adapt {as rs G} {c : ArrContract as rs G}
    {S_dep S_canon : Spec as rs}
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → ArrVals → Prop}
    (hW : (c.onFootprint big F W).Le S_canon)
    (hDep : S_dep.Le (c.onFootprint big F W)) :
    S_dep.Le S_canon :=
  hDep.trans hW

/-- Compose a small-footprint `ArrContract` onto a caller spec (`S_dep ≤ c.toSpec ≤ S_canon`). -/
public theorem ArrContract.adapt_small {as rs G} {c : ArrContract as rs G}
    {S_dep S_canon : Spec as rs}
    (hC : c.toSpec.Le S_canon) (hDep : S_dep.Le c.toSpec) :
    S_dep.Le S_canon :=
  hDep.trans hC

/-- Direct bare-footprint widening without an explicit extra frame `F` or `emp` wrapper. -/
public theorem ArrContract.widen_bare {as rs G} {c : ArrContract as rs G} {S : Spec as rs}
    {big : List ArrayFieldTag}
    (hW : (c.onFootprint big (fun _ _ => emp) (fun _ _ => True)).Le S)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (g : G) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (hpre : c.pre args g h vs)
    (hm : (Eq (h.At (c.hp args)) ⋆ ArrSet h big vs ⋆ R) m)
    (hNoop : ∀ res, c.noop args g h vs res → Q res m)
    (hPost : ∀ res h' vs' m', c.post args g h vs res h' vs' →
      (Eq (h'.At (c.hp args)) ⋆ ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆ R) m' →
      Q res m') :
    S args m Q X :=
  hW args m Q X ⟨g, h, vs, R, hpre, trivial, by simpa only [sep_emp, emp_sep] using hm, hNoop,
    fun res h' vs' m' hp hm' => hPost res h' vs' m' hp (by simpa only [sep_emp, emp_sep] using hm')⟩

/-- Direct framed-footprint widening (for caller specs carrying `F hp h`). -/
public theorem ArrContract.widen_framed {as rs G} {c : ArrContract as rs G} {S : Spec as rs}
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hW : (c.onFootprint big F (fun _ _ => True)).Le S)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (g : G) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (hpre : c.pre args g h vs)
    (hm : (Eq (h.At (c.hp args)) ⋆ ArrSet h big vs ⋆ F (c.hp args) h ⋆ R) m)
    (hNoop : ∀ res, c.noop args g h vs res → Q res m)
    (hPost : ∀ res h' vs' m', c.post args g h vs res h' vs' →
      (Eq (h'.At (c.hp args)) ⋆ ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆
        F (c.hp args) h' ⋆ R) m' →
      Q res m') :
    S args m Q X :=
  hW args m Q X ⟨g, h, vs, R, hpre, trivial, hm, hNoop, hPost⟩

/-- Compose a widened `M6ArrContract` onto a caller spec `S_dep`. -/
public theorem M6ArrContract.adapt {as rs G} {c : M6ArrContract as rs G}
    {S_dep S_canon : Spec as rs}
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hW : (c.onFootprint big F W).Le S_canon)
    (hDep : S_dep.Le (c.onFootprint big F W)) :
    S_dep.Le S_canon :=
  hDep.trans hW

/-- Compose a small-footprint `M6ArrContract` onto a caller spec `S_dep`. -/
public theorem M6ArrContract.adapt_small {as rs G} {c : M6ArrContract as rs G}
    {S_dep S_canon : Spec as rs}
    (hC : c.toSpec.Le S_canon) (hDep : S_dep.Le c.toSpec) :
    S_dep.Le S_canon :=
  hDep.trans hC

/-- Direct bare-footprint widening for `M6ArrContract`. -/
public theorem M6ArrContract.widen_bare {as rs G} {c : M6ArrContract as rs G} {S : Spec as rs}
    {big : List ArrayFieldTag}
    (hW : (c.onFootprint big (fun _ _ => emp) (fun _ _ _ => True)).Le S)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (g : G) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hpre : c.pre args g h ext vs)
    (hm : (Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext ⋆
      ArrSet h big vs ⋆ R) m)
    (hNoop : ∀ res, c.noop args g h ext vs res → Q res m)
    (hPost : ∀ res h' ext' vs' m', c.post args g h ext vs res h' ext' vs' →
      (Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext' ⋆
        ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆ R) m' →
      Q res m') :
    S args m Q X :=
  hW args m Q X ⟨g, h, ext, vs, R, hpre, trivial, by simpa only [sep_emp, emp_sep] using hm, hNoop,
    fun res h' ext' vs' m' hp hm' =>
      hPost res h' ext' vs' m' hp (by simpa only [sep_emp, emp_sep] using hm')⟩

/-- Direct framed-footprint widening for `M6ArrContract`. -/
public theorem M6ArrContract.widen_framed {as rs G} {c : M6ArrContract as rs G} {S : Spec as rs}
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hW : (c.onFootprint big F (fun _ _ _ => True)).Le S)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (g : G) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hpre : c.pre args g h ext vs)
    (hm : (Eq (h.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext ⋆
      ArrSet h big vs ⋆ F (c.hp args) h ⋆ R) m)
    (hNoop : ∀ res, c.noop args g h ext vs res → Q res m)
    (hPost : ∀ res h' ext' vs' m', c.post args g h ext vs res h' ext' vs' →
      (Eq (h'.At (c.hp args)) ⋆ array64 (c.hp args - 2304#64) ext' ⋆
        ArrSet h' big (ArrVals.patch c.arrs vs vs') ⋆ F (c.hp args) h' ⋆ R) m' →
      Q res m') :
    S args m Q X :=
  hW args m Q X ⟨g, h, ext, vs, R, hpre, trivial, hm, hNoop, hPost⟩

/-! ## 5. `arr_widen`, `arr_lens_ok` Tactics & Unified `arr_contract_bundle!` Macros -/

/-- `arr_widen c using hle` discharges `(c.onFootprint big F W).Le S` for both `ArrContract` and
`M6ArrContract` when `c.arrs ⊆ big`, `big.Nodup`, and `c.arrs.Nodup` hold by `decide`, `c.post`
begins with `h.CfgEq h'` (or is `False`), and `F` is `CfgEq`-stable by `rfl` or hypothesis. -/
macro "arr_widen " c:term " using " hle:term : tactic =>
  `(tactic| first
    | exact ArrContract.widen_le $c $hle
        (by first | assumption | exact List.nil_subset _ | decide)
        (by first | assumption | decide)
        (by first | assumption | decide)
        (fun _ _ _ _ _ _ _ hp => by first | exact hp.1 | exact False.elim hp)
        (by first | exact (fun _ _ _ _ => rfl) | assumption)
    | exact M6ArrContract.widen_le $c $hle
        (by first | assumption | exact List.nil_subset _ | decide)
        (by first | assumption | decide)
        (by first | assumption | decide)
        (fun _ _ _ _ _ _ _ _ _ hp => by first | exact hp.1 | exact False.elim hp)
        (by first | exact (fun _ _ _ _ => rfl) | assumption))

/-- O(k) discharger for `ArrLensOk h [t₁, ..., tₖ] vs` without 41-way `cases` on `ArrayFieldTag`. -/
macro "arr_lens_ok" : tactic =>
  `(tactic| repeat first
    | exact ArrLensOk.nil
    | (refine ArrLensOk.cons ?_ ?_; first | assumption | rfl | omega))

/-- Command macro emitting `c_nodup`, `c_xfree`, `c_widen`, `c_env_widen` for an `ArrContract`. -/
syntax "arr_contract_bundle! " ident " for " term (" using " term)? : command
/-- Command macro emitting `c_xfree`, `c_widen`, `c_env_widen` for a `0`-array `ArrContract`. -/
syntax "arr_contract_bundle0! " ident " for " term (" using " term)? : command
/-- Command macro emitting `c_nodup`, `c_xfree`, `c_widen`, `c_env_widen` for `M6ArrContract`. -/
syntax "m6_arr_contract_bundle! " ident " for " term (" using " term)? : command
/-- Command macro emitting `c_xfree`, `c_widen`, `c_env_widen` for a `0`-array `M6ArrContract`. -/
syntax "m6_arr_contract_bundle0! " ident " for " term (" using " term)? : command

public meta def mkArrContractBundle (isM6 isZero : Bool) (c : Lean.Ident)
    (spec : Lean.TSyntax `term) (hle : Option (Lean.TSyntax `term)) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let n := c.getId
  let xfId := Lean.mkIdentFrom c (n.appendAfter "_xfree")
  let wId  := Lean.mkIdentFrom c (n.appendAfter "_widen")
  let ewId := Lean.mkIdentFrom c (n.appendAfter "_env_widen")
  let leTerm : Lean.TSyntax `term := hle.getD (Lean.mkIdentFrom c (n.appendAfter "_le"))
  let wTy : Lean.TSyntax `term ← if isM6 then
      `(FullHdr → List (BitVec 64) → ArrVals → Prop)
    else
      `(FullHdr → ArrVals → Prop)
  let cfgPf : Lean.TSyntax `term ← if isM6 then
      `(fun _ _ _ _ _ _ _ _ _ hp => by first | exact hp.1 | exact False.elim hp)
    else
      `(fun _ _ _ _ _ _ _ hp => by first | exact hp.1 | exact False.elim hp)
  if isZero then
    `(public theorem $xfId : ($c).toSpec.XFree := ($c).toSpec_xfree
      public theorem $wId {big : List ArrayFieldTag}
          {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : $wTy}
          (hnd : big.Nodup) (hF : FrameCfgStable F) :
          (($c).onFootprint big F W).Le $spec :=
        ($c).widen_le $leTerm (List.nil_subset _) hnd List.nodup_nil $cfgPf hF
      public theorem $ewId {Γ : Env} {f : Sym} (h : Γ.Has f $spec)
          {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : $wTy}
          (hnd : big.Nodup) (hF : FrameCfgStable F) :
          Γ.Has f (($c).onFootprint big F W) :=
        h.of_le ($wId hnd hF))
  else
    let ndId := Lean.mkIdentFrom c (n.appendAfter "_nodup")
    `(public theorem $ndId : ($c).arrs.Nodup := by decide
      public theorem $xfId : ($c).toSpec.XFree := ($c).toSpec_xfree
      public theorem $wId {big : List ArrayFieldTag}
          {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : $wTy}
          (hsub : ($c).arrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
          (($c).onFootprint big F W).Le $spec :=
        ($c).widen_le $leTerm hsub hnd $ndId $cfgPf hF
      public theorem $ewId {Γ : Env} {f : Sym} (h : Γ.Has f $spec)
          {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : $wTy}
          (hsub : ($c).arrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
          Γ.Has f (($c).onFootprint big F W) :=
        h.of_le ($wId hsub hnd hF))

macro_rules
  | `(arr_contract_bundle! $c:ident for $spec:term $[using $hle:term]?) =>
    mkArrContractBundle false false c spec hle
  | `(arr_contract_bundle0! $c:ident for $spec:term $[using $hle:term]?) =>
    mkArrContractBundle false true c spec hle
  | `(m6_arr_contract_bundle! $c:ident for $spec:term $[using $hle:term]?) =>
    mkArrContractBundle true false c spec hle
  | `(m6_arr_contract_bundle0! $c:ident for $spec:term $[using $hle:term]?) =>
    mkArrContractBundle true true c spec hle

end LeanQbe.T.Examples.Kissat.Spec.Lib

namespace LeanQbe.T

open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-- Lift `Γ.Has f S` to `Γ.Has f (c.onFootprint big F W)` via `ArrContract.widen_le`. -/
public theorem Env.Has.widen {Γ : Env} {f : Sym} {as rs : List Ty} {G : Type}
    {S : Spec as rs} (h : Γ.Has f S) (c : ArrContract as rs G) (hS : c.toSpec.Le S)
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → ArrVals → Prop}
    (hsub : c.arrs ⊆ big) (hnd : big.Nodup) (hndc : c.arrs.Nodup)
    (hcfg : ∀ args g h vs res h' vs', c.post args g h vs res h' vs' → h.CfgEq h')
    (hF : FrameCfgStable F) :
    Γ.Has f (c.onFootprint big F W) :=
  h.of_le (c.widen_le hS hsub hnd hndc hcfg hF)

/-- Lift `Γ.Has f S` to `Γ.Has f (c.onFootprint big F W)` for `M6ArrContract`. -/
public theorem Env.Has.widen_m6 {Γ : Env} {f : Sym} {as rs : List Ty} {G : Type}
    {S : Spec as rs} (h : Γ.Has f S) (c : M6ArrContract as rs G) (hS : c.toSpec.Le S)
    {big : List ArrayFieldTag} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hsub : c.arrs ⊆ big) (hnd : big.Nodup) (hndc : c.arrs.Nodup)
    (hcfg : ∀ args g h ext vs res h' ext' vs',
      c.post args g h ext vs res h' ext' vs' → h.CfgEq h')
    (hF : FrameCfgStable F) :
    Γ.Has f (c.onFootprint big F W) :=
  h.of_le (c.widen_le hS hsub hnd hndc hcfg hF)

end LeanQbe.T
