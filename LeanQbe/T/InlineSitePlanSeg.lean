/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlineSitePlan
public import LeanQbe.T.InlinePlanSeg

/-!
# Compositional Subsystem-Local Per-Site Plan Inlining (`InlineSitePlanSeg`)

Mirrors `InlinePlanSeg` for per-call-site `SiteInlPlan` traces, reusing `checkSegDepsNames`,
`lookupFnByName_agree_of_checkSegDepsNames`, and `InlSeg`'s membership combinators so each
subsystem segment `S` can materialize and kernel-check its post-inline `TFlatFn`s using only its
local `SiteInlPlan` and exported dependencies, assembling
`(M.inlineSitePlan fullPlan).fns = S₁.fns ++ ... ++ S_k.fns` in `O(#segments)` without unfolding
any `Fn.body`:

* `inlineFnsSitePlan_cons_eq`: per-function step combinator preventing cascading kernel reduction.
* `inlineFnsSitePlan_append`, `inlineFnsSitePlanCands_append`, `inlineFnsSitePlanCands_eq`.
* `inlineFnsSitePlan_congr`: plan + candidate-lookup restriction locality.
* `checkSitePlanAgree`, `SiteInlSeg`, `SiteInlSeg.DepsOkFrom`,
  `SiteInlSeg.inlineFnsSitePlan_of_segs`, `SiteInlSeg.module_inlineSitePlan_fns_of_segs`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. Per-function step and append-splitting lemmas -/

/-- Single-function step combinator for segmented `rfl` replay, allowing each function's proof to
reference already-materialized `TFlatFn.toFn` constants in `cands` without cascading reduction. -/
theorem inlineFnsSitePlan_cons_eq (plan : SiteInlPlan) (cands : List Fn) (fn fn' : Fn)
    (rest rest' : List Fn)
    (hfn : fn' = (fn.inlineSite (selectSitePlanCands plan cands fn.name)
      (sitePlanFor plan fn.name)).renorm)
    (hrest : rest' = inlineFnsSitePlan plan (fn' :: cands) rest) :
    fn' :: rest' = inlineFnsSitePlan plan cands (fn :: rest) := by
  dsimp only [inlineFnsSitePlan]
  rw [← hfn, ← hrest]

theorem inlineFnsSitePlan_map_name (plan : SiteInlPlan) :
    ∀ (cands fns : List Fn), (inlineFnsSitePlan plan cands fns).map Fn.name = fns.map Fn.name
  | _, [] => rfl
  | cands, fn :: rest => by
      dsimp only [inlineFnsSitePlan, Fn.renorm, Fn.inlineSite]
      simp only [List.map_cons]
      exact congrArg (fn.name :: ·) (inlineFnsSitePlan_map_name plan _ rest)

theorem inlineFnsSitePlan_append (plan : SiteInlPlan) :
    ∀ (cands A B : List Fn),
      inlineFnsSitePlan plan cands (A ++ B) =
        inlineFnsSitePlan plan cands A ++
          inlineFnsSitePlan plan (inlineFnsSitePlanCands plan cands A) B
  | _, [], _ => rfl
  | cands, fn :: A, B => by
      simp only [List.cons_append, inlineFnsSitePlan, inlineFnsSitePlanCands]
      rw [inlineFnsSitePlan_append plan _ A B]

theorem inlineFnsSitePlanCands_append (plan : SiteInlPlan) :
    ∀ (cands A B : List Fn),
      inlineFnsSitePlanCands plan cands (A ++ B) =
        inlineFnsSitePlanCands plan (inlineFnsSitePlanCands plan cands A) B
  | _, [], _ => rfl
  | cands, fn :: A, B => by
      simp only [List.cons_append, inlineFnsSitePlanCands]
      exact inlineFnsSitePlanCands_append plan _ A B

theorem inlineFnsSitePlanCands_eq (plan : SiteInlPlan) :
    ∀ (cands A : List Fn),
      inlineFnsSitePlanCands plan cands A = (inlineFnsSitePlan plan cands A).reverse ++ cands
  | _, [] => rfl
  | cands, fn :: A => by
      dsimp only [inlineFnsSitePlanCands, inlineFnsSitePlan]
      rw [inlineFnsSitePlanCands_eq plan _ A, List.reverse_cons, List.append_assoc]
      rfl

/-! ## 2. Candidate-lookup and plan-restriction locality -/

private theorem siteFilterMap_congr_mem {α β : Type _} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.filterMap_cons, h x List.mem_cons_self]
      cases g x with
      | none => exact siteFilterMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)
      | some b =>
          dsimp only
          exact congrArg (b :: ·)
            (siteFilterMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Locality theorem: `inlineFnsSitePlan plan cands B` depends on `plan` only at callers in `B`,
and on `cands` only through `lookupFnByName` of requested callee names in `sitePlanFor plan`. -/
theorem inlineFnsSitePlan_congr {plan₁ plan₂ : SiteInlPlan} :
    ∀ {c₁ c₂ B : List Fn},
      (∀ fn ∈ B, sitePlanFor plan₁ fn.name = sitePlanFor plan₂ fn.name) →
      (∀ fn ∈ B, ∀ nm ∈ siteDecisionTargets (sitePlanFor plan₁ fn.name),
        lookupFnByName c₁ nm = lookupFnByName c₂ nm) →
      inlineFnsSitePlan plan₁ c₁ B = inlineFnsSitePlan plan₂ c₂ B
  | _, _, [], _, _ => rfl
  | c₁, c₂, fn :: rest, hplan, hcands => by
      have hp0 : sitePlanFor plan₁ fn.name = sitePlanFor plan₂ fn.name :=
        hplan fn List.mem_cons_self
      have hcs : selectSitePlanCands plan₁ c₁ fn.name = selectSitePlanCands plan₂ c₂ fn.name := by
        dsimp only [selectSitePlanCands]
        rw [← hp0]
        exact siteFilterMap_congr_mem fun nm hnm => hcands fn List.mem_cons_self nm hnm
      dsimp only [inlineFnsSitePlan]
      rw [hp0, hcs]
      refine congrArg (_ :: ·) (inlineFnsSitePlan_congr
        (fun g hg => hplan g (List.mem_cons_of_mem _ hg))
        (fun g hg nm hnm => ?_))
      dsimp only [lookupFnByName]
      split
      · rfl
      · exact hcands g (List.mem_cons_of_mem _ hg) nm hnm

/-! ## 3. Pure string-level plan checker and `SiteInlSeg` whole-module composition -/

/-- Pure string-only checker verifying `sitePlanFor fullPlan nm = sitePlanFor segPlan nm` for
every caller name in `names` (zero `Fn.body` unfolding). -/
@[expose] def checkSitePlanAgree (fullPlan segPlan : SiteInlPlan) (names : List Sym) : Bool :=
  names.all fun nm => sitePlanFor fullPlan nm == sitePlanFor segPlan nm

theorem sitePlanFor_eq_of_checkSitePlanAgree {fullPlan segPlan : SiteInlPlan} {fns : List Fn}
    (h : checkSitePlanAgree fullPlan segPlan (fns.map Fn.name) = true) :
    ∀ fn ∈ fns, sitePlanFor fullPlan fn.name = sitePlanFor segPlan fn.name := by
  intro fn hfn
  have h1 := List.all_eq_true.mp h fn.name (List.mem_map_of_mem hfn)
  exact beq_iff_eq.mp h1

/-- Materialized per-subsystem per-site plan-inlining certificate (kernel replay mirror of
`InlSeg`). -/
structure SiteInlSeg where
  srcFns : List Fn
  plan : SiteInlPlan
  depsExports : List Fn
  flatFns : List TFlatFn
  fns : List Fn
  fns_flat_eq : fns = flatFns.map TFlatFn.toFn
  inl_eq : fns = inlineFnsSitePlan plan depsExports srcFns

namespace SiteInlSeg

/-- Right-associated concatenation of segment source function lists. -/
@[expose] def allSrcFns : List SiteInlSeg → List Fn
  | [] => []
  | s :: rest => s.srcFns ++ allSrcFns rest

/-- Right-associated concatenation of segment materialized post-inline function lists. -/
@[expose] def allFns : List SiteInlSeg → List Fn
  | [] => []
  | s :: rest => s.fns ++ allFns rest

/-- Right-associated concatenation of segment materialized `TFlatFn` lists. -/
@[expose] def allFlatFns : List SiteInlSeg → List TFlatFn
  | [] => []
  | s :: rest => s.flatFns ++ allFlatFns rest

theorem fns_map_name (s : SiteInlSeg) : s.fns.map Fn.name = s.srcFns.map Fn.name := by
  rw [s.inl_eq, inlineFnsSitePlan_map_name]

theorem allFns_map_name :
    ∀ (segs : List SiteInlSeg), (allFns segs).map Fn.name = (allSrcFns segs).map Fn.name
  | [] => rfl
  | s :: rest => by
      dsimp only [allFns, allSrcFns]
      rw [List.map_append, List.map_append, s.fns_map_name, allFns_map_name rest]

theorem allFns_flat_eq :
    ∀ (segs : List SiteInlSeg), allFns segs = (allFlatFns segs).map TFlatFn.toFn
  | [] => rfl
  | s :: rest => by
      dsimp only [allFns, allFlatFns]
      rw [List.map_append, s.fns_flat_eq, allFns_flat_eq rest]

/-- Inductive dependency-soundness predicate threading accumulated `prevFns` and `prevNames`
across a topological list of `SiteInlSeg`s without unfolding any `Fn.body`. -/
@[expose] def DepsOkFrom (fullPlan : SiteInlPlan) (prevFns : List Fn) (prevNames : List Sym) :
    List SiteInlSeg → Prop
  | [] => True
  | s :: rest =>
      checkSitePlanAgree fullPlan s.plan (s.srcFns.map Fn.name) = true ∧
      (∀ e ∈ s.depsExports, e ∈ prevFns) ∧
      checkSegDepsNames prevNames (s.depsExports.map Fn.name)
        (sitePlanTargetsFor s.plan s.srcFns) = true ∧
      DepsOkFrom fullPlan (prevFns ++ s.fns) (prevNames ++ s.srcFns.map Fn.name) rest

private theorem inlineFnsSitePlan_of_segs_aux (fullPlan : SiteInlPlan) :
    ∀ (segs : List SiteInlSeg) (prevFns : List Fn) (prevNames : List Sym),
      prevFns.map Fn.name = prevNames →
      (prevNames ++ (allSrcFns segs).map Fn.name).Nodup →
      DepsOkFrom fullPlan prevFns prevNames segs →
      inlineFnsSitePlan fullPlan prevFns.reverse (allSrcFns segs) = allFns segs
  | [], _, _, _, _, _ => rfl
  | s :: rest, prevFns, prevNames, hpn, hndAll, ⟨hplan, hsub, hdeps, hrest⟩ => by
      dsimp only [allSrcFns, allFns]
      rw [inlineFnsSitePlan_append]
      have hndPrev : (prevFns.map Fn.name).Nodup := by
        rw [hpn]
        exact (List.nodup_append.mp hndAll).1
      have hplanEq :
          ∀ fn ∈ s.srcFns, sitePlanFor fullPlan fn.name = sitePlanFor s.plan fn.name :=
        sitePlanFor_eq_of_checkSitePlanAgree hplan
      have hcandsEq :
          ∀ fn ∈ s.srcFns, ∀ nm ∈ siteDecisionTargets (sitePlanFor fullPlan fn.name),
            lookupFnByName prevFns.reverse nm = lookupFnByName s.depsExports nm := by
        intro fn hfn nm hnm
        have hnm' : nm ∈ siteDecisionTargets (sitePlanFor s.plan fn.name) :=
          hplanEq fn hfn ▸ hnm
        have ht : nm ∈ sitePlanTargetsFor s.plan s.srcFns :=
          List.mem_flatMap.mpr ⟨fn, hfn, hnm'⟩
        have hchk : checkSegDepsNames (prevFns.map Fn.name) (s.depsExports.map Fn.name)
            (sitePlanTargetsFor s.plan s.srcFns) = true := hpn ▸ hdeps
        exact lookupFnByName_agree_of_checkSegDepsNames hndPrev hsub hchk nm ht
      have hseg : inlineFnsSitePlan fullPlan prevFns.reverse s.srcFns = s.fns :=
        (inlineFnsSitePlan_congr hplanEq hcandsEq).trans s.inl_eq.symm
      have hcandsOut :
          inlineFnsSitePlanCands fullPlan prevFns.reverse s.srcFns =
            (prevFns ++ s.fns).reverse := by
        rw [inlineFnsSitePlanCands_eq, hseg, List.reverse_append]
      have hpn' : (prevFns ++ s.fns).map Fn.name = prevNames ++ s.srcFns.map Fn.name := by
        rw [List.map_append, hpn, s.fns_map_name]
      have hndRest :
          ((prevNames ++ s.srcFns.map Fn.name) ++ (allSrcFns rest).map Fn.name).Nodup := by
        simpa [allSrcFns, List.map_append, List.append_assoc] using hndAll
      rw [hseg, hcandsOut,
        inlineFnsSitePlan_of_segs_aux fullPlan rest (prevFns ++ s.fns)
          (prevNames ++ s.srcFns.map Fn.name) hpn' hndRest hrest]

/-- Whole-module `inlineFnsSitePlan` assembly from per-subsystem `SiteInlSeg` certificates in
`O(#segs)` without unfolding any function bodies. -/
theorem inlineFnsSitePlan_of_segs (fullPlan : SiteInlPlan) (segs : List SiteInlSeg)
    (hnd : listNodup ((allSrcFns segs).map Fn.name) = true)
    (hdeps : DepsOkFrom fullPlan [] [] segs) :
    inlineFnsSitePlan fullPlan [] (allSrcFns segs) = allFns segs :=
  inlineFnsSitePlan_of_segs_aux fullPlan segs [] [] rfl
    (by simpa using listNodup_nodup hnd) hdeps

/-- Whole-module `(M.inlineSitePlan fullPlan).fns = SiteInlSeg.allFns segs` assembly lemma. -/
theorem module_inlineSitePlan_fns_of_segs (M : Module) (fullPlan : SiteInlPlan)
    (segs : List SiteInlSeg)
    (hsrc : M.fns = allSrcFns segs)
    (hnd : listNodup ((allSrcFns segs).map Fn.name) = true)
    (hdeps : DepsOkFrom fullPlan [] [] segs) :
    (M.inlineSitePlan fullPlan).fns = allFns segs := by
  dsimp only [Module.inlineSitePlan]
  rw [hsrc]
  exact inlineFnsSitePlan_of_segs fullPlan segs hnd hdeps

end SiteInlSeg

end LeanQbe.T
