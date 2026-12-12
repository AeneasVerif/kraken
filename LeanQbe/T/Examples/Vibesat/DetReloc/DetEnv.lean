/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.Check
public import LeanQbe.T.Examples.Vibesat.DetReloc.Placement
public import LeanQbe.T.Examples.Vibesat.DetReloc.DetCheckModelMv
public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.DetReloc.DetEnv
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbe.T.Logic.MemLemmas

/-!
# Vibesat Relocation Env & `kissat40Fns` Bridge (`Vibesat.DetReloc.DetEnv`)

Constructs:
- `vibesatLinkedMod topoMod`: closed combined module `{ fns := topoMod.fns ++ vibesatHostFns }`
- `interpFn_kissat40_to_vibesat` / `interpFn_vibesat_to_kissat40`: bidirectional equivalence on
  all `449` shared Kissat leaf functions (`t_kernel_rfl` over reified `TFlat` calls)
- `vibesatFullEnv` & `vibesatFullModuleOk`: closed `ModuleOk` over `(vibesatLinkedMod topoMod)`
- `vibesatDetEnv`: placement-aware `Env` overriding `11` functions (`7` Kissat +
  `kissat_check_model` with `detVibesatCheckModelSpec` + `vibesat_preprocess_m6` +
  `vibesat_solve_bytes_wasm` + `vibesat_solve_bytes` guard).

Zero `Kissat.Proof.*` imports, zero `Amd64`/`Arm64` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common

/-! ## 1. Closed Combined Module & `kissat40Fns` Interpreter Equivalence -/

/-- Closed Vibesat module combining lowered acyclic guest `topoMod` and `vibesatHostFns`. -/
@[expose] public def vibesatLinkedMod (topoMod : Module) : Module :=
  { fns := topoMod.fns ++ vibesatHostFns, externs := [], exits := [] }

public theorem vibesatLinkedMod_namesNodup {topoMod : Module}
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) :
    (vibesatLinkedMod topoMod).namesNodup := by
  simpa [Module.namesNodup, Module.names, vibesatLinkedMod] using hnd

public theorem vibesatLinkedMod_wf {topoMod : Module}
    (hwf_g : ∀ fn ∈ topoMod.fns, fn.Wf) :
    ∀ fn ∈ (vibesatLinkedMod topoMod).fns, fn.Wf := by
  intro fn hfn
  rcases List.mem_append.mp hfn with hg | hh
  · exact hwf_g fn hg
  · exact vibesatHostModule_wf fn hh

public theorem kissat40Fns_sub_vibesat {topoMod : Module} {fn : Fn} (h : fn ∈ kissat40Fns) :
    fn ∈ (vibesatLinkedMod topoMod).fns := by
  refine List.mem_append_right _ ?_
  rw [vibesatHostFns_split]
  exact List.mem_append_left _ h

private theorem mem_of_listGet? {α : Type} :
    ∀ {xs : List α} {j : Nat} {e : α}, listGet? xs j = some e → e ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: xs, n + 1, _, h => List.mem_cons_of_mem _ (mem_of_listGet? h)

mutual
private def tflatCallsIn (allowed : List Sym) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .callInd _ _ _ k =>
      tflatCallsIn allowed k
  | .call f _ _ k _ => allowed.any (· == f) && tflatCallsIn allowed k
  | .callTable tbl _ _ _ k =>
      tbl.targets.all (fun f => allowed.any (· == f)) && tflatCallsIn allowed k
  | .stackalloc _ _ _ b k => tflatCallsIn allowed b && tflatCallsIn allowed k
  | .jnz _ t e => tflatCallsIn allowed t && tflatCallsIn allowed e
  | .jump _ _ | .ret _ | .hlt => true
  | .exit _ _ => false
  | .group bodies k => tblocksCallsIn allowed bodies && tflatCallsIn allowed k

private def tblocksCallsIn (allowed : List Sym) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatCallsIn allowed b && tblocksCallsIn allowed bs
end

private theorem kissat40_reified_callsIn :
    (kissat40Fns.all fun fn =>
      tflatCallsIn (kissat40Fns.map Fn.name) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

private def allFramesCallsIn (allowed : List Sym) {rs : List Ty}
    (ls : List (GroupFrame rs)) : Prop :=
  ∀ fr ∈ ls, ∀ e ∈ fr.entries, tflatCallsIn allowed e.2 = true

private theorem allFrames_pushTBlocks {allowed : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → {bodies : TBlocks rs sig} → {acc : List ((_ : List Ty) × TFlat rs)} →
    tblocksCallsIn allowed bodies = true →
    (∀ e ∈ acc, tflatCallsIn allowed e.2 = true) →
    ∀ e ∈ pushTBlocks bodies acc, tflatCallsIn allowed e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons _ _, _, hb, hacc, e, he => by
    simp only [tblocksCallsIn, Bool.and_eq_true] at hb
    refine allFrames_pushTBlocks hb.2 (fun e' he' => ?_) e he
    rcases List.mem_cons.mp he' with rfl | hrest
    · exact hb.1
    · exact hacc e' hrest

private theorem allFrames_cons_ofTBlocks {allowed : List Sym} {rs : List Ty} {sig : List (List Ty)}
    {bodies : TBlocks rs sig} {vs : List ((t : Ty) × Val t)} {ls : List (GroupFrame rs)}
    (hb : tblocksCallsIn allowed bodies = true) (hls : allFramesCallsIn allowed ls) :
    allFramesCallsIn allowed (GroupFrame.ofTBlocks bodies vs :: ls) := by
  intro fr hfr e he
  rcases List.mem_cons.mp hfr with rfl | hrest
  · exact allFrames_pushTBlocks hb (fun _ h => by cases h) e he
  · exact hls fr hrest e he

private theorem lookupLabel_callsIn {allowed : List Sym} {rs : List Ty} :
    {ls : List (GroupFrame rs)} → allFramesCallsIn allowed ls →
    ∀ {j : Nat} {ts : List Ty} {b : TFlat rs} {vs' : List ((t : Ty) × Val t)}
      {ls' : List (GroupFrame rs)},
    lookupLabel ls j = some ⟨ts, b, vs', ls'⟩ →
    tflatCallsIn allowed b = true ∧ allFramesCallsIn allowed ls'
  | [], _, _, _, _, _, _, hl => by cases hl
  | fr :: _, hls, j, ts, b, vs', ls', hl => by
    dsimp only [lookupLabel] at hl
    split at hl
    · cases hget : listGet? fr.entries j with
      | none => rw [hget] at hl; cases hl
      | some e =>
        rw [hget] at hl
        cases hl
        exact ⟨hls fr List.mem_cons_self e (mem_of_listGet? hget), hls⟩
    · exact lookupLabel_callsIn (fun f hf => hls f (List.mem_cons_of_mem _ hf)) hl

private theorem lookupFn_mem_sub {M₁ M₂ : Module} (hnd₁ : M₁.namesNodup) (hnd₂ : M₂.namesNodup)
    (sub : List Fn) (hsub₁ : ∀ fn ∈ sub, fn ∈ M₁.fns) (hsub₂ : ∀ fn ∈ sub, fn ∈ M₂.fns)
    {f : Sym} {as bs : List Ty} {body : Func as bs}
    (hf_in : f ∈ sub.map Fn.name) (hl₁ : lookupFn M₁ f as bs = some body) :
    ∃ (fn : Fn), fn ∈ sub ∧ ∃ (_hn : fn.name = f) (ha : fn.as = as) (hb : fn.rs = bs),
      (ha ▸ hb ▸ fn.body = body) ∧ lookupFn M₂ f as bs = some body := by
  obtain ⟨fn, hfn, rfl, rfl, rfl, rfl⟩ := lookupFn_some hl₁
  obtain ⟨fn', hfn', hnm⟩ := List.mem_map.mp hf_in
  have hnd₁' := (List.nodup_append.mp hnd₁).1
  have heq : fn = fn' := fn_eq_of_mem_nodup hnd₁' hfn (hsub₁ fn' hfn') hnm.symm
  subst heq
  exact ⟨fn, hfn', rfl, rfl, rfl, rfl, lookupFn_of_mem hnd₂ (hsub₂ fn hfn')⟩

private theorem interpFlat_kissat40_agree {M₁ M₂ : Module}
    (hnd₁ : M₁.namesNodup) (hnd₂ : M₂.namesNodup)
    (hsub₁ : ∀ fn ∈ kissat40Fns, fn ∈ M₁.fns) (hsub₂ : ∀ fn ∈ kissat40Fns, fn ∈ M₂.fns) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (r : Tup Val rs),
      allFramesCallsIn (kissat40Fns.map Fn.name) ls →
      tflatCallsIn (kissat40Fns.map Fn.name) tf = true →
      interpFlat M₁ fuel ls vs tf m = .ok r m' →
      interpFlat M₂ fuel ls vs tf m = .ok r m'
  | 0, _, _, _, _, _, _, _, _, _, h => by dsimp only [interpFlat] at h; cases h
  | fuel + 1, rs, ls, vs, tf, m, m', r, hls, htf, h => by
    cases tf with
    | let_ op k =>
      dsimp only [tflatCallsIn] at htf
      dsimp only [interpFlat] at h ⊢
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some v =>
        rw [hop] at h
        exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls _ k m m' r hls htf h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ =>
      dsimp only [interpFlat] at h; cases h
    | callTable tbl bs idx args k =>
      simp only [tflatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h ⊢
          cases hget : tbl.targets[vidx.toNat]? with
          | none => rw [hget] at h; cases h
          | some g =>
            rw [hget] at h; dsimp only at h ⊢
            have hgf := List.all_eq_true.mp htf.1 g (List.mem_of_getElem? hget)
            simp only [List.any_eq_true, beq_iff_eq] at hgf
            rcases hgf with ⟨g', hg', rfl⟩
            cases hl : lookupFn M₁ g' _ bs with
            | none => rw [hl] at h; cases h
            | some calleeBody =>
              rw [hl] at h
              obtain ⟨callee, hcallee, rfl, rfl, rfl, rfl, hl₂⟩ :=
                lookupFn_mem_sub hnd₁ hnd₂ kissat40Fns hsub₁ hsub₂ hg' hl
              rw [hl₂]; dsimp only at h ⊢
              have hc_tf := List.all_eq_true.mp kissat40_reified_callsIn callee hcallee
              cases hc : interpFlat M₁ fuel [] (pushTup vargs []) (reifyFunc callee.body) m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rets m1 =>
                rw [hc] at h
                have hc₂ := interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel []
                  (pushTup vargs []) (reifyFunc callee.body) m m1 rets
                  (fun _ hf => nomatch hf) hc_tf hc
                rw [hc₂]
                exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls
                  (pushTup rets vs) k m1 m' r hls htf.2 h
    | load t a k =>
      dsimp only [tflatCallsIn] at htf
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v =>
          rw [hl] at h
          exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls _ k m m' r hls htf h
    | store v a k =>
      dsimp only [tflatCallsIn] at htf
      dsimp only [interpFlat] at h ⊢
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h ⊢
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ =>
            rw [hl] at h
            exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls _ k _ m' r hls htf h
    | call _ bs args k =>
      simp only [tflatCallsIn, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at htf
      rcases htf with ⟨⟨g, hg, rfl⟩, hk⟩
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupFn M₁ g _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h
          obtain ⟨callee, hcallee, rfl, rfl, rfl, rfl, hl₂⟩ :=
            lookupFn_mem_sub hnd₁ hnd₂ kissat40Fns hsub₁ hsub₂ hg hl
          rw [hl₂]; dsimp only at h ⊢
          have hc_tf := List.all_eq_true.mp kissat40_reified_callsIn callee hcallee
          cases hc : interpFlat M₁ fuel [] (pushTup vargs []) (reifyFunc callee.body) m with
          | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
          | ok rets m1 =>
            rw [hc] at h
            have hc₂ := interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel []
              (pushTup vargs []) (reifyFunc callee.body) m m1 rets
              (fun _ hf => nomatch hf) hc_tf hc
            rw [hc₂]
            exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls
              (pushTup rets vs) k m1 m' r hls hk h
    | jnz c t e =>
      simp only [tflatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b with
        | true =>
          exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls vs t m m' r hls htf.1 h
        | false =>
          exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls vs e m m' r hls htf.2 h
    | jump j args =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h ⊢
          cases hd : listTyDecEq ts' _ with
          | isFalse => rw [hd] at h; cases h
          | isTrue hts =>
            subst hts
            rw [hd] at h
            obtain ⟨hb, hls'⟩ := lookupLabel_callsIn hls hl
            exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel ls_tgt
              (pushTup vargs vs_tgt) b m m' r hls' hb h
    | ret _ => exact h
    | exit _ _ =>
      dsimp only [tflatCallsIn] at htf
      cases htf
    | hlt => dsimp only [interpFlat] at h; cases h
    | group bodies k =>
      simp only [tflatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      exact interpFlat_kissat40_agree hnd₁ hnd₂ hsub₁ hsub₂ fuel
        (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' r
        (allFrames_cons_ofTBlocks htf.1 hls) htf.2 h

public theorem interpFn_kissat40_to_vibesat {topoMod : Module}
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {fn : Fn} (hfn : fn ∈ kissat40Fns) {fuel : Nat} {args : Tup Val fn.as}
    {m m' : Mem 64} {r : Tup Val fn.rs}
    (hrun : interpFn kissatModule fuel fn args m = .ok r m') :
    interpFn (vibesatLinkedMod topoMod) fuel fn args m = .ok r m' :=
  interpFlat_kissat40_agree full_moduleOk.nodup (vibesatLinkedMod_namesNodup hnd)
    (fun _ h => kissat40Fns_sub_kissat h) (fun _ h => kissat40Fns_sub_vibesat h)
    fuel [] (pushTup args []) (reifyFunc fn.body) m m' r (fun _ hf => nomatch hf)
    (List.all_eq_true.mp kissat40_reified_callsIn fn hfn) hrun

public theorem interpFn_vibesat_to_kissat40 {topoMod : Module}
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {fn : Fn} (hfn : fn ∈ kissat40Fns) {fuel : Nat} {args : Tup Val fn.as}
    {m m' : Mem 64} {r : Tup Val fn.rs}
    (hrun : interpFn (vibesatLinkedMod topoMod) fuel fn args m = .ok r m') :
    interpFn kissatModule fuel fn args m = .ok r m' :=
  interpFlat_kissat40_agree (vibesatLinkedMod_namesNodup hnd) full_moduleOk.nodup
    (fun _ h => kissat40Fns_sub_vibesat h) (fun _ h => kissat40Fns_sub_kissat h)
    fuel [] (pushTup args []) (reifyFunc fn.body) m m' r (fun _ hf => nomatch hf)
    (List.all_eq_true.mp kissat40_reified_callsIn fn hfn) hrun

/-! ## 2. `vibesatFullEnv` & Closed `ModuleOk` -/

/-- Canonical open/closed semantic environment for `vibesatLinkedMod topoMod`. -/
@[expose] public def vibesatFullEnv (topoMod : Module) : Env :=
  let Γ_w := Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv
  fun f as bs xs m Q X =>
    Env.ofModule topoMod Γ_w f as bs xs m Q X ∨ vibesatHostEnv f as bs xs m Q X

public theorem vibesatHostEnv_le_full (topoMod : Module) :
    vibesatHostEnv.le (vibesatFullEnv topoMod) :=
  fun _ _ _ _ _ _ _ h => .inr h

private theorem env_ofModule_topo_le_full (topoMod : Module) :
    (Env.ofModule topoMod (Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv)).le
      (vibesatFullEnv topoMod) :=
  fun _ _ _ _ _ _ _ h => .inl h

public theorem ofModule_name_mem {M : Module} (hext : M.externs = []) {Γ : Env}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofModule M Γ f as bs xs m Q X) :
    f ∈ M.fns.map Fn.name := by
  have hf : (f, as, bs) ∈ M.fns.map Fn.sig := by
    simpa [Module.sigs, hext] using h.1
  obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hf
  have heq : fn.name = f := congrArg Prod.fst hsig
  rw [← heq]
  exact List.mem_map_of_mem hfn

public theorem list_eq_append_split {α : Type _} :
    ∀ {a b pre : List α} {x : α} {post : List α},
      a ++ b = pre ++ x :: post →
      (∃ b', pre ++ x :: b' = a ∧ post = b' ++ b) ∨
      (∃ a', pre = a ++ a' ∧ b = a' ++ x :: post)
  | [], b, pre, x, post, h => .inr ⟨pre, rfl, h⟩
  | _ :: a, b, [], x, post, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .inl ⟨a, rfl, rfl⟩
  | _ :: a, b, _ :: pre, x, post, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases list_eq_append_split htail with ⟨b', hpre, hpost⟩ | ⟨a', hpre, hpost⟩
    · exact .inl ⟨b', by simp [hpre], hpost⟩
    · exact .inr ⟨a', by simp [hpre], hpost⟩

private theorem vibesatHostEnv_elim_disj {topoMod : Module}
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {f : Sym} (hf_g : f ∈ topoMod.fns.map Fn.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : vibesatHostEnv f as bs xs m Q X) :
    f = "vibesat_wasm_xorgauss" ∧
    ∃ (ha : [i64, i64, i32, i32, i32] = as) (hb : [i32, i64, i32] = bs),
      vibesatWasmExternSpec (ha ▸ xs) m (hb ▸ Q) X := by
  have hnd_app := (List.nodup_append.mp (by rwa [List.map_append] at hnd)).2.2
  have hno_host : f ∉ vibesatHostSpecs.map SpecEntry.name := by
    rw [vibesatHostSpecs_names]
    intro hm
    exact hnd_app f hf_g f hm rfl
  change Env.ofTable vibesatHostTable f as bs xs m Q X at h
  have hmem_row : ∀ tbl : List SpecEntry, f ∉ tbl.map SpecEntry.name →
      Env.ofTable (tbl ++ [vibesatWasmExternRow]) f as bs xs m Q X →
      f = "vibesat_wasm_xorgauss" ∧
      ∃ (ha : [i64, i64, i32, i32, i32] = as) (hb : [i32, i64, i32] = bs),
        vibesatWasmExternSpec (ha ▸ xs) m (hb ▸ Q) X := by
    intro tbl hnot htab
    induction tbl with
    | nil =>
      dsimp only [List.nil_append, Env.ofTable, Env.ofTable._f] at htab
      rcases htab with ⟨⟨rfl, rfl, rfl⟩, hcast⟩ | ⟨_, hbot⟩
      · exact ⟨rfl, rfl, rfl, hcast⟩
      · cases hbot
    | cons _ _ ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      dsimp only [List.cons_append, Env.ofTable, Env.ofTable._f] at htab
      rcases htab with ⟨⟨heq, _⟩, _⟩ | ⟨_, htl⟩
      · exact absurd heq.symm hnot.1
      · exact ih hnot.2 htl
  exact hmem_row vibesatHostSpecs hno_host h

/-- Closed `ModuleOk (vibesatFullEnv topoMod) (vibesatLinkedMod topoMod)` for any validated Wasm
guest module `topoMod` whose names are disjoint from `vibesatHostFns`. -/
public theorem vibesatFullModuleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) :
    ModuleOk (vibesatFullEnv topoMod) (vibesatLinkedMod topoMod) := by
  have ⟨hModOk_g, hLe_g⟩ := vibesat_wasm_moduleOk_of_acyclic hv haux topoMod hsub hacyc hext hexits
  have hnd_full := vibesatLinkedMod_namesNodup hnd
  have hnd_app := List.nodup_append.mp (by rwa [List.map_append] at hnd)
  have hwfsig : (lowerFn wm wf).name = "vibesat_wasm_xorgauss" ∧
      (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    simp [lowerFn, hnm, hty, wasmAbiResults, wasmRetSig]
  refine ⟨hnd_full, fun pre fn post hsplit => ?_⟩
  change topoMod.fns ++ vibesatHostFns = pre ++ fn :: post at hsplit
  rcases list_eq_append_split hsplit with ⟨b', hg_eq, _⟩ | ⟨a', rfl, hh_eq⟩
  · have hfn_g : fn ∈ topoMod.fns := hg_eq ▸ by simp
    obtain ⟨hwf_fn, hcalls_g, hwp_g_fn⟩ := hModOk_g.fnsOk pre fn b' hg_eq.symm
    have hcalls_g' : fn.callsOk (pre.map Fn.sig) [] := by
      simpa [hext, hexits] using hcalls_g
    have hcalls_m : fn.callsOk (pre.map Fn.sig ++ ([] : List Extern).map Extern.sig) [] := by
      simpa using hcalls_g'
    refine ⟨hwf_fn, hcalls_m, fun xs m Q X hspec => ?_⟩
    have hwp_g : Func.wp (Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv)
        fn.body xs m Q X := by
      rcases hspec with h_g | h_h
      · exact hwp_g_fn xs m Q X h_g.2
      · obtain ⟨hfn_eq, ha, hb, hext_s⟩ := vibesatHostEnv_elim_disj hnd
          (List.mem_map_of_mem hfn_g) h_h
        have hws := vibesat_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hext_s
        have hsig_m : (fn.name, fn.as, fn.rs) ∈ topoMod.fns.map Fn.sig :=
          List.mem_map_of_mem hfn_g
        have h_g : Env.ofModule topoMod
            (Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv)
            fn.name fn.as fn.rs xs m Q X := by
          cases fn with | mk nm as rs body =>
          dsimp only at hfn_eq ha hb hsig_m ⊢
          subst hfn_eq; subst ha; subst hb
          exact hLe_g xs.2.1.toNat "vibesat_wasm_xorgauss"
            [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X ⟨hsig_m, hws⟩
        exact hwp_g_fn xs m Q X h_g.2
    exact wp_env_agree_of_callsOk
      (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls_g'
      (fun g as bs hs_g xs' m' Q' X' hγ => by
        have hs_topo : (g, as, bs) ∈ topoMod.sigs := by
          dsimp only [Module.sigs]
          rw [← hg_eq, List.map_append]
          exact List.mem_append_left _ (List.mem_append_left _ hs_g)
        exact env_ofModule_topo_le_full topoMod g as bs xs' m' Q' X' ⟨hs_topo, hγ⟩)
      m hwp_g
  · have hfn_h : fn ∈ vibesatHostFns := hh_eq ▸ by simp
    obtain ⟨hwf_fn, hcalls_h, hwp_h_fn⟩ := vibesatHostModule_ok.fnsOk a' fn post hh_eq
    have hpre_sub : ∀ s ∈ a'.map Fn.sig ++
        ([XorGaussWasm.vibesat_wasm_extern] : List Extern).map Extern.sig,
        s ∈ (topoMod.fns ++ a').map Fn.sig := by
      intro s hs
      simp only [List.map_cons, List.map_nil, List.map_append, List.mem_append,
        List.mem_singleton] at hs ⊢
      rcases hs with h_a | rfl
      · exact .inr h_a
      · have hsig_e : (XorGaussWasm.vibesat_wasm_extern : Extern).sig = (lowerFn wm wf).sig := by
          simp only [Extern.sig, Fn.sig, XorGaussWasm.vibesat_wasm_extern,
            hwfsig.1, hwfsig.2.1, hwfsig.2.2]
        rw [hsig_e]
        exact .inl (List.mem_map_of_mem hfEntry)
    have hcalls_m : fn.callsOk
        ((topoMod.fns ++ a').map Fn.sig ++ ([] : List Extern).map Extern.sig) [] := by
      rw [List.map_nil, List.append_nil]
      exact Fn.callsOk_mono hpre_sub hcalls_h
    refine ⟨hwf_fn, hcalls_m, fun xs m Q X hspec => ?_⟩
    have h_host : vibesatHostEnv fn.name fn.as fn.rs xs m Q X := by
      rcases hspec with h_g | h_h
      · exact absurd rfl
          (hnd_app.2.2 fn.name (ofModule_name_mem hext h_g) fn.name (List.mem_map_of_mem hfn_h))
      · exact h_h
    have hcalls_host_full :
        (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
          ((vibesatLinkedMod topoMod).fns.map Fn.sig) [] := by
      refine Fn.callsOk_mono (fun s hs => ?_) hcalls_h
      simp only [List.map_append, vibesatLinkedMod] at hs ⊢
      rcases List.mem_append.mp hs with h_a | h_e
      · refine List.mem_append_right _ ?_
        rw [hh_eq, List.map_append]
        exact List.mem_append_left _ h_a
      · have h_e' : s = XorGaussWasm.vibesat_wasm_extern.sig := by
          simpa [Vibesat.Src.Full.vibesatHostModule] using h_e
        rw [h_e']
        have hsig_e : (XorGaussWasm.vibesat_wasm_extern : Extern).sig = (lowerFn wm wf).sig := by
          simp only [Extern.sig, Fn.sig, XorGaussWasm.vibesat_wasm_extern,
            hwfsig.1, hwfsig.2.1, hwfsig.2.2]
        rw [hsig_e]
        exact List.mem_append_left _ (List.mem_map_of_mem hfEntry)
    exact wp_env_agree_of_callsOk
      (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls_host_full (fun g as bs _ => vibesatHostEnv_le_full topoMod g as bs) m
      (hwp_h_fn xs m Q X h_host)

/-! ## 3. Placement-Aware Specs & `vibesatDetEnv` -/

/-- `vibesatPreprocessSpec` carrying `memBase = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3` when
`vmCtx ≠ 0#64`. -/
@[expose] public def detVibesatPreprocessSpec (ρ₁ : Placement) : Spec [i64, i64] [i64] :=
  fun (hp, vmCtx, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      SwpSchedInRData ρ₁ h ∧
      (vmCtx ≠ 0#64 → memBase = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3) ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
        (fun hm => (SearchPrepMem hp h ext vs ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (memLen' : BitVec 64) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
          (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
        Q (r, ()) m'

public theorem detVibesatPreprocessSpec_le (ρ₁ : Placement) :
    (detVibesatPreprocessSpec ρ₁).Le vibesatPreprocessSpec := by
  rintro ⟨hp, vmCtx, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, mb, ml, mc, R, _, _, _, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  exact ⟨F0, h, ext, vs, mb, ml, mc, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩

/-- Placement-aware `vibesat_solve_bytes_wasm` specification ensuring `valsPtr` (`+2368`) and
`d'.mv` (`+2304`) stay strictly inside `R_DATA` (`[3456, 3456 + ρ₁.size 2)`) for `r = 10#64`. -/
@[expose] public def detVibesatSolveBytesWasmSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_len, fuel, vmCtx, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (wlen : Nat) (memBase memLen memCap : BitVec 64)
      (R : Mem 64 → Prop),
      ValidPlacement vibesatRelocCfg ρ₁ ∧
      InRIn ρ₁ cnf_ptr cnfBytes.length ∧
      work_ptr = ρ₁.base 1 ∧
      wlen = 3456 + ρ₁.size 2 ∧
      ρ₁.base 2 = ρ₁.base 1 + 3456#64 ∧
      (vmCtx = 0#64 ∨ (vmCtx = ρ₁.base 4 ∧ memBase = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3)) ∧
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen ∧
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
        (fun hm => (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) hm) m ∧
      ∀ r memLen' m',
        memLen.toNat ≤ memLen'.toNat →
        vibesatSolveBytesWasmPost cnfBytes cnf_ptr work_ptr fuel wlen r →
        (r = 10#64 →
          ∃ vp mv_w : BitVec 64,
            loadVal m' i64 (work_ptr + 2368#64) = some vp ∧
            loadVal m' i64 (work_ptr + 2304#64) = some mv_w ∧
            3456 ≤ (vp - work_ptr).toNat ∧
            (vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen) →
        WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
          (fun hm => (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) hm) m' →
        Q (r, ()) m'

/-- Guard-only empty spec for top entry `vibesat_solve_bytes` in `vibesatDetEnv` (never called
internally; `Boundary.lean` traces `vibesat_solve_bytes`'s carving preamble directly down to
`vibesat_solve_bytes_wasm`). -/
@[expose] public def detVibesatSolveBytesGuardSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun _ _ _ _ => False

@[expose] public def vibesatDetNames : List Sym :=
  [ "kissat_zero_tables_part1"
  , "kissat_zero_tables_part2"
  , "kissat_parse_dimacs_body"
  , "kissat_extend"
  , "kissat_check_model"
  , "kissat_init_state_impl"
  , "kissat_init_state"
  , "kissat_init_workspace"
  , "vibesat_preprocess_m6"
  , "vibesat_search_m6"
  , "vibesat_solve_bytes_wasm"
  , "vibesat_solve_bytes" ]

@[expose] public def vibesatKissat7Names : List Sym :=
  [ "kissat_zero_tables_part1"
  , "kissat_zero_tables_part2"
  , "kissat_parse_dimacs_body"
  , "kissat_extend"
  , "kissat_init_state_impl"
  , "kissat_init_state"
  , "kissat_init_workspace" ]

@[expose] public def vibesatDetSpecs (ρ₁ : Placement) : List SpecEntry :=
  [ ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64],
      detVibesatCheckModelSpec ρ₁, true⟩
  , ⟨"vibesat_preprocess_m6", [i64, i64], [i64], detVibesatPreprocessSpec ρ₁, true⟩
  , ⟨"vibesat_search_m6", [i64], [i64], detSearchSpec ρ₁, true⟩
  , ⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      detVibesatSolveBytesWasmSpec ρ₁, true⟩
  , ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      detVibesatSolveBytesGuardSpec, true⟩ ]

@[expose] public def vibesatDetEnv (topoMod : Module) (ρ₁ : Placement) : Env :=
  Env.override vibesatKissat7Names (detEnv ρ₁)
    (Env.override
      ["kissat_check_model", "vibesat_preprocess_m6", "vibesat_search_m6",
        "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"]
      (Env.ofTable (vibesatDetSpecs ρ₁)) (vibesatFullEnv topoMod))

public theorem vibesatDetSpecs_nodup (ρ₁ : Placement) :
    ((vibesatDetSpecs ρ₁).map SpecEntry.name).Nodup := by
  change (["kissat_check_model", "vibesat_preprocess_m6", "vibesat_search_m6",
    "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"] : List Sym).Nodup
  decide

private theorem vibesatDetEnv_sat_new (topoMod : Module) (ρ₁ : Placement) :
    (vibesatDetEnv topoMod ρ₁).Sat (vibesatDetSpecs ρ₁) := by
  refine Env.Sat.override_old ?_ ?_
  · refine Env.Sat.override_new (Env.Sat.ofTable_self (vibesatDetSpecs_nodup ρ₁)) ?_
    intro e he
    have hm : e.name ∈ (vibesatDetSpecs ρ₁).map SpecEntry.name := List.mem_map_of_mem he
    change e.name ∈ ["kissat_check_model", "vibesat_preprocess_m6", "vibesat_search_m6",
      "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h <;> rw [h] <;> decide
  · intro e he
    have hm : e.name ∈ (vibesatDetSpecs ρ₁).map SpecEntry.name := List.mem_map_of_mem he
    change e.name ∈ ["kissat_check_model", "vibesat_preprocess_m6", "vibesat_search_m6",
      "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h <;> rw [h] <;> decide

public theorem vibesatDetEnv_has_check_model (topoMod : Module) (ρ₁ : Placement) :
    (vibesatDetEnv topoMod ρ₁).Has "kissat_check_model" (detVibesatCheckModelSpec ρ₁) :=
  (vibesatDetEnv_sat_new topoMod ρ₁).has
    (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64],
      detVibesatCheckModelSpec ρ₁, true⟩)
    (by simp [vibesatDetSpecs]) (by unfold detVibesatCheckModelSpec; xfree)

public theorem vibesatDetEnv_has_preprocess (topoMod : Module) (ρ₁ : Placement) :
    (vibesatDetEnv topoMod ρ₁).Has "vibesat_preprocess_m6" (detVibesatPreprocessSpec ρ₁) :=
  (vibesatDetEnv_sat_new topoMod ρ₁).has
    (e := ⟨"vibesat_preprocess_m6", [i64, i64], [i64], detVibesatPreprocessSpec ρ₁, true⟩)
    (by simp [vibesatDetSpecs]) (by unfold detVibesatPreprocessSpec; xfree)

public theorem vibesatDetEnv_has_search (topoMod : Module) (ρ₁ : Placement) :
    (vibesatDetEnv topoMod ρ₁).Has "vibesat_search_m6" (detSearchSpec ρ₁) :=
  (vibesatDetEnv_sat_new topoMod ρ₁).has
    (e := ⟨"vibesat_search_m6", [i64], [i64], detSearchSpec ρ₁, true⟩)
    (by simp [vibesatDetSpecs]) (by unfold detSearchSpec; xfree)

public theorem vibesatDetEnv_has_solve_bytes_wasm (topoMod : Module) (ρ₁ : Placement) :
    (vibesatDetEnv topoMod ρ₁).Has "vibesat_solve_bytes_wasm" (detVibesatSolveBytesWasmSpec ρ₁) :=
  (vibesatDetEnv_sat_new topoMod ρ₁).has
    (e := ⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      detVibesatSolveBytesWasmSpec ρ₁, true⟩)
    (by simp [vibesatDetSpecs]) (by unfold detVibesatSolveBytesWasmSpec; xfree)

public theorem vibesatDetEnv_has_kissat7 {topoMod : Module} {ρ₁ : Placement}
    {f : Sym} {as bs : List Ty} {S : Spec as bs} (hf : f ∈ vibesatKissat7Names)
    (h : (detEnv ρ₁).Has f S) : (vibesatDetEnv topoMod ρ₁).Has f S :=
  h.override_new hf

public theorem vibesatDetEnv_old {topoMod : Module} {ρ₁ : Placement} {f : Sym}
    (hf : f ∉ vibesatDetNames) {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
    {Q : Post bs} {X : XPost} :
    vibesatDetEnv topoMod ρ₁ f as bs xs m Q X ↔ vibesatFullEnv topoMod f as bs xs m Q X := by
  have h1 : f ∉ vibesatKissat7Names := fun hm => hf (by
    simp only [vibesatKissat7Names, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have h2 : f ∉ ["kissat_check_model", "vibesat_preprocess_m6", "vibesat_search_m6",
      "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"] :=
    fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [vibesatDetEnv, Env.override_neg h1, Env.override_neg h2]

end LeanQbe.T.Examples.Vibesat.DetReloc
