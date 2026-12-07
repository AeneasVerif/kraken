/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Generic Frame-Widening & Composition Lemmas (`Kissat.Proofs.Lib.ArrContractLemmas`)

Proves `Spec.Le.trans`, `ArrVals.patch` algebra, `ArrLensOk.patch` / `ArrSet` preservation,
`FrameCfgStable` helpers, `ArrContract.widen` / `M6ArrContract.widen`, `Env.Has.widen`,
and the `arr_widen` / `m6_arr_widen` tactics (`0` `Src.*`, `0` `FullMem`, `<= std3`).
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
    · subst hab; simp [ArrVals.patch, ArrVals.get_set_self]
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

/-! ## 2. Footprint-Preservation Composition Lemmas (`ArrLensOk` & `ArrSet`) -/

public theorem ArrLensOk.patch {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hl : ArrLensOk h as vs) (hl' : ArrLensOk h' sub vs') :
    ArrLensOk h' as (ArrVals.patch sub vs vs') := by
  intro a ha
  rw [ArrVals.patch_get]
  split
  · rename_i hs; exact hl' a hs
  · rw [expectedArrLen_congr_hdr hc a]; exact hl a ha

public theorem ArrLensOk.patch_self_hdr {as sub : List ArrayFieldTag} {h : FullHdr}
    {vs vs' : ArrVals} (hl : ArrLensOk h as vs) (hl' : ArrLensOk h sub vs') :
    ArrLensOk h as (ArrVals.patch sub vs vs') :=
  ArrLensOk.patch (FullHdr.CfgEq.refl h) hl hl'

public theorem ArrSet.congr_vals_patch {h : FullHdr} {sub : List ArrayFieldTag}
    {old new : ArrVals} :
    ArrSet h sub (ArrVals.patch sub old new) = ArrSet h sub new :=
  ArrSet.congr_vals fun _ ha => ArrVals.patch_get_of_mem ha

public theorem ArrSet.congr_vals_patch_filter {h : FullHdr} {big sub : List ArrayFieldTag}
    {old new : ArrVals} :
    ArrSet h (big.filter (· ∉ sub)) (ArrVals.patch sub old new) =
      ArrSet h (big.filter (· ∉ sub)) old :=
  ArrSet.congr_vals fun _ ha =>
    ArrVals.patch_get_of_not_mem (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)

public theorem ArrSet.patch_merge_eq {h h' : FullHdr} {big sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h') (hsub : sub ⊆ big)
    (hnd : big.Nodup) (hndc : sub.Nodup) :
    (ArrSet h' sub vs' ⋆ ArrSet h (big.filter (· ∉ sub)) vs) =
      ArrSet h' big (ArrVals.patch sub vs vs') := by
  rw [ArrSet.carve (h := h') sub hsub hnd hndc,
    ArrSet.congr_vals_patch, ArrSet.congr_vals_patch_filter,
    ArrSet.congr_hdr (as := big.filter (· ∉ sub)) hc.symm]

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
  rw [ArrSet.carve c.arrs hsub hnd hndc] at hm
  refine ⟨g, h, vs, ArrSet h (big.filter (· ∉ c.arrs)) vs ⋆ F (c.hp args) h ⋆ R,
    hpre, ?_, hNoop, ?_⟩
  · simpa only [sep_assoc] using hm
  · intro res h' vs' m' hpost hm'
    have hc : h.CfgEq h' := hcfg args g h vs res h' vs' hpost
    refine hQ res h' vs' m' hpost ?_
    rw [ArrSet.carve (h := h') c.arrs hsub hnd hndc,
      ArrSet.congr_vals_patch, ArrSet.congr_vals_patch_filter,
      ArrSet.congr_hdr (as := big.filter (· ∉ c.arrs)) hc.symm, ← hF (c.hp args) h h' hc]
    simpa only [sep_assoc] using hm'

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
  · dsimp only at hm; exact sep_cast hm (by ac_rfl)
  · intro res h' vs' m' hpost hm'
    have hc : h.CfgEq h' := hcfg args g h vs res h' vs' hpost
    refine hQ res h' vs' m' hpost ?_
    have hfilt : ArrSet h' (big.filter (· ∉ mid)) (ArrVals.patch c.arrs vs vs') =
        ArrSet h (big.filter (· ∉ mid)) vs := by
      rw [ArrSet.congr_hdr (as := big.filter (· ∉ mid)) hc.symm]
      refine ArrSet.congr_vals fun a ha => ?_
      have hnin : a ∉ mid := by simpa [List.mem_filter] using (List.mem_filter.mp ha).2
      exact ArrVals.patch_get_of_not_mem (fun hc_mem => hnin (hsubc hc_mem))
    rw [ArrSet.carve (h := h') mid hsub hndb hndm, hfilt]
    dsimp only
    rw [← hF₂ (c.hp args) h h' hc]
    exact sep_cast hm' (by ac_rfl)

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
  rw [ArrSet.carve c.arrs hsub hnd hndc] at hm
  refine ⟨g, h, ext, vs, ArrSet h (big.filter (· ∉ c.arrs)) vs ⋆ F (c.hp args) h ⋆ R,
    hpre, ?_, hNoop, ?_⟩
  · simpa only [sep_assoc] using hm
  · intro res h' ext' vs' m' hpost hm'
    have hc : h.CfgEq h' := hcfg args g h ext vs res h' ext' vs' hpost
    refine hQ res h' ext' vs' m' hpost ?_
    rw [ArrSet.carve (h := h') c.arrs hsub hnd hndc,
      ArrSet.congr_vals_patch, ArrSet.congr_vals_patch_filter,
      ArrSet.congr_hdr (as := big.filter (· ∉ c.arrs)) hc.symm, ← hF (c.hp args) h h' hc]
    simpa only [sep_assoc] using hm'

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

/-! ## 5. `arr_widen` & `m6_arr_widen` Tactics -/

/-- `arr_widen c using hle` discharges `(c.onFootprint big F W).Le S` when `c.arrs ⊆ big`,
`big.Nodup`, and `c.arrs.Nodup` hold by `decide`, `c.post` begins with `h.CfgEq h'` (or is
`False`), and `F` is `CfgEq`-stable by `rfl` or hypothesis. -/
macro "arr_widen " c:term " using " hle:term : tactic =>
  `(tactic| exact ArrContract.widen_le $c $hle
      (by first | assumption | exact List.nil_subset _ | decide)
      (by first | assumption | decide)
      (by first | assumption | decide)
      (fun _ _ _ _ _ _ _ hp => by first | exact hp.1 | exact False.elim hp)
      (by first | exact (fun _ _ _ _ => rfl) | assumption))

/-- `m6_arr_widen c using hle` discharges `(c.onFootprint big F W).Le S` for `M6ArrContract`. -/
macro "m6_arr_widen " c:term " using " hle:term : tactic =>
  `(tactic| exact M6ArrContract.widen_le $c $hle
      (by first | assumption | exact List.nil_subset _ | decide)
      (by first | assumption | decide)
      (by first | assumption | decide)
      (fun _ _ _ _ _ _ _ _ _ hp => by first | exact hp.1 | exact False.elim hp)
      (by first | exact (fun _ _ _ _ => rfl) | assumption))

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
