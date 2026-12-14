/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.Det.InlineDet
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.MainLemmas

/-!
# `orRun` Certificate Lifting Helpers for `FastInterp.VibesatFiDet`

Architecture-neutral (`0` `Amd64`/`Arm64` imports, `<= std3` axioms, `M4`-clean) certificate
lifting helpers bridging `vibesatHostInlMod` + arbitrary acyclic `LinkedCertScc` Wasm guests to
`vibesatHostEnv.orRun (vibesatLinkedMod topoMod)` for `VibesatFiDet.vibesatFi_eq_native`:
- `vibesatHostFns_opsDet` & `vibesatLinkedMod_opsDet` (`opsDet` checking for host + guest).
- `vibesatHostModule_ok_orRun` (`ModuleOk` over `vibesatHostEnv.orRun (vibesatLinkedMod topoMod)`).
- `vibesat_linked_solve_bytes_fnSpec_orRun`: composes any `LinkedCertScc` Wasm guest with
  `hostCert` (`vibesatHostInlMod`) into `T.FnSpec h "vibesat_solve_bytes"` over
  `vibesatHostEnv.orRun (vibesatLinkedMod topoMod)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc

/-! ## 1. `opsDet` & `ModuleOk (vibesatHostEnv.orRun (vibesatLinkedMod topoMod))` -/

private theorem contains_of_mem_sigEntry {allowed : List SigEntry} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ allowed) : (allowed.map Prod.fst).contains f = true :=
  List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(f, as, bs), h, rfl⟩)

mutual
private theorem toTFlat_callsOnlyIn {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (fun _ => Nat) (fun _ => Unit)}
    {D : Ctx (fun _ => Nat) (fun _ => Unit)}
    {e₁ : Expr (fun _ => Nat) (fun _ => Nat) rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hc : e₂.callsOk allowed exits) (nv nl : Nat) :
    tflatCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTFlat e₁ nv nl) = true := by
  cases hwf with
  | let_ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc _ nl
  | roAddr _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk nv ()) hc _ nl
  | fnAddr _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk nv ()) hc _ nl
  | load _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk nv ()) hc _ nl
  | store _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn hk hc nv nl
  | call f _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨contains_of_mem_sigEntry hc.1,
      toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc.2 _ nl⟩
  | callTable _ _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun f hf => contains_of_mem_sigEntry (hc.1 f hf),
      toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc.2 _ nl⟩
  | callInd _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc _ nl
  | stackalloc _ _ hb hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_callsOnlyIn (hb nv () 0 ()) hc.1 _ _,
      toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc.2 _ nl⟩
  | jnz _ ht he =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_callsOnlyIn ht hc.1 nv nl, toTFlat_callsOnlyIn he hc.2 nv nl⟩
  | jump _ _ | ret _ | exit _ _ | hlt => rfl
  | group hb hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTBlocks_callsOnlyIn (hb (Tup.levels _ nl) (Tup.units _)) hc.1 nv _,
      toTFlat_callsOnlyIn (hk (Tup.levels _ nl) (Tup.units _)) hc.2 nv _⟩

private theorem toTBlocks_callsOnlyIn {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (fun _ => Nat) (fun _ => Unit)}
    {D : Ctx (fun _ => Nat) (fun _ => Unit)}
    {sig : List (List Ty)}
    {bs₁ : Blocks (fun _ => Nat) (fun _ => Nat) rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwf : WfB G D bs₁ bs₂) (hc : bs₂.callsOk allowed exits) (nv nl : Nat) :
    tblocksCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTBlocks bs₁ nv nl) =
      true := by
  cases hwf with
  | nil => rfl
  | cons hb hbs =>
    dsimp only [toTBlocks, Blocks.callsOk, tblocksCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_callsOnlyIn (hb (Tup.levels _ nv) (Tup.units _)) hc.1 _ nl,
      toTBlocks_callsOnlyIn hbs hc.2 nv nl⟩
end

/-- Every function in `vibesatHostFns` is operationally deterministic (`Fn.opsDet = true`). -/
public theorem vibesatHostFns_opsDet : Full.vibesatHostFns.all Fn.opsDet = true := by
  rw [vibesatHostFns_split, List.all_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro fn hfn
    exact List.all_eq_true.mp kissatModule_opsDet fn (kissat40Fns_sub_kissat hfn)
  · have htail :
        (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all Fn.exprOpsDet) =
          true := by
      t_kernel_rfl
    rw [List.all_eq_true]
    intro fn hfn
    exact Fn.opsDet_of_exprOpsDet
      (vibesatHostModule_wf fn (by
        dsimp only [Full.vibesatHostModule]; rw [vibesatHostFns_split]
        exact List.mem_append_right _ hfn))
      (List.all_eq_true.mp htail fn hfn)

/-- `vibesatLinkedMod topoMod` inherits `.opsDet = true` from `topoMod.opsDet = true`. -/
public theorem vibesatLinkedMod_opsDet {topoMod : Module} (hops_g : topoMod.opsDet = true) :
    (vibesatLinkedMod topoMod).opsDet = true := by
  dsimp only [vibesatLinkedMod]
  rw [Module.opsDet, List.all_append, Bool.and_eq_true]
  exact ⟨hops_g, vibesatHostFns_opsDet⟩

/-- Open host module `vibesatHostModule` satisfies `ModuleOk` under
`vibesatHostEnv.orRun (vibesatLinkedMod topoMod)`. -/
public theorem vibesatHostModule_ok_orRun {wm : WModule} {topoMod : Module}
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true) :
    ModuleOk (vibesatHostEnv.orRun (vibesatLinkedMod topoMod)) Full.vibesatHostModule := by
  let M_full := vibesatLinkedMod topoMod
  have hops_full : M_full.opsDet = true := vibesatLinkedMod_opsDet hops_g
  have hnd_full : M_full.namesNodup := vibesatLinkedMod_namesNodup hnd
  have hwf_full : ∀ fn ∈ M_full.fns, fn.Wf :=
    vibesatLinkedMod_wf fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)
  refine ⟨vibesatHostModule_ok.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf_fn, hcalls_fn, hwp_fn⟩ := vibesatHostModule_ok.fnsOk pre fn post hsplit
  refine ⟨hwf_fn, hcalls_fn, fun xs m Q X h => ?_⟩
  rcases h with hHost | hRun
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hm => Or.inl hm) (hwp_fn xs m Q X hHost)
  · have hmem_host : fn ∈ Full.vibesatHostModule.fns := hsplit ▸ by simp
    have hmem_full : fn ∈ M_full.fns := List.mem_append_right _ hmem_host
    have hwp_run := runEnv_wp_of_mem hnd_full hops_full
      (fun _ _ _ _ _ _ _ hr => hr) hmem_full (hwf_full fn hmem_full) xs m Q X hRun
    exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hr => Or.inr hr) hwp_run

/-! ## 2. Prefix Restriction & `orRun` Certificate Lifting -/

private theorem lookupFn_append_left_of_mem {M₁ : Module} {fs₂ : List Fn}
    (hnd : ((M₁.fns ++ fs₂).map Fn.name).Nodup) (hnd₁ : M₁.namesNodup)
    {g : Sym} (hg : g ∈ M₁.fns.map Fn.name)
    {as bs : List Ty} {body : Func as bs} :
    lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } g as bs = some body →
    lookupFn M₁ g as bs = some body := by
  intro hl
  obtain ⟨gn, hgn, rfl, rfl, rfl, rfl⟩ := lookupFn_some hl
  rcases List.mem_append.mp hgn with h1 | h2
  · exact lookupFn_of_mem hnd₁ h1
  · rw [List.map_append, List.nodup_append] at hnd
    exact absurd rfl (hnd.2.2 gn.name hg gn.name (List.mem_map_of_mem h2))

private theorem mem_of_listGet?_orRun {α : Type} :
    ∀ {xs : List α} {j : Nat} {e : α}, listGet? xs j = some e → e ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: xs, n + 1, _, h => List.mem_cons_of_mem _ (mem_of_listGet?_orRun h)

private theorem lookupLabel_callsOnlyIn {allowed : List Sym} {rs : List Ty} :
    {ls : List (GroupFrame rs)} →
    (∀ fr ∈ ls, ∀ e ∈ fr.entries, tflatCallsPred (fun f => allowed.contains f) e.2 = true) →
    ∀ {j : Nat} {ts : List Ty} {b : TFlat rs} {vs' : List ((t : Ty) × Val t)}
      {ls' : List (GroupFrame rs)},
    lookupLabel ls j = some ⟨ts, b, vs', ls'⟩ →
    tflatCallsPred (fun f => allowed.contains f) b = true ∧
      (∀ fr ∈ ls', ∀ e ∈ fr.entries, tflatCallsPred (fun f => allowed.contains f) e.2 = true)
  | [], _, _, _, _, _, _, hl => by cases hl
  | fr :: _, hls, j, ts, b, vs', ls', hl => by
    dsimp only [lookupLabel] at hl
    split at hl
    · cases hget : listGet? fr.entries j with
      | none => rw [hget] at hl; cases hl
      | some e =>
        rw [hget] at hl; cases hl
        exact ⟨hls fr List.mem_cons_self e (mem_of_listGet?_orRun hget), hls⟩
    · exact lookupLabel_callsOnlyIn (fun f hf => hls f (List.mem_cons_of_mem _ hf)) hl

private theorem tblocks_pushTBlocks_callsOnlyIn {allowed : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → {bodies : TBlocks rs sig} →
    {acc : List ((_ : List Ty) × TFlat rs)} →
    tblocksCallsPred (fun f => allowed.contains f) bodies = true →
    (∀ e ∈ acc, tflatCallsPred (fun f => allowed.contains f) e.2 = true) →
    ∀ e ∈ pushTBlocks bodies acc, tflatCallsPred (fun f => allowed.contains f) e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons _ _, _, hb, hacc, e, he => by
    simp only [tblocksCallsPred, Bool.and_eq_true] at hb
    refine tblocks_pushTBlocks_callsOnlyIn hb.2 (fun e' he' => ?_) e he
    rcases List.mem_cons.mp he' with rfl | hrest
    · exact hb.1
    · exact hacc e' hrest

private theorem interpFlat_append_left_rev {M₁ : Module} {fs₂ : List Fn}
    (hnd : ((M₁.fns ++ fs₂).map Fn.name).Nodup) (hnd₁ : M₁.namesNodup)
    (hcalls_mod : ∀ gn ∈ M₁.fns,
      tflatCallsPred (fun f => (M₁.fns.map Fn.name).contains f) (reifyFunc gn.body) = true) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (r : Tup Val rs),
      (∀ fr ∈ ls, ∀ e ∈ fr.entries,
        tflatCallsPred (fun f => (M₁.fns.map Fn.name).contains f) e.2 = true) →
      tflatCallsPred (fun f => (M₁.fns.map Fn.name).contains f) tf = true →
      interpFlat { fns := M₁.fns ++ fs₂, externs := [], exits := [] } fuel ls vs tf m = .ok r m' →
      interpFlat M₁ fuel ls vs tf m = .ok r m'
  | 0, _, _, _, _, _, _, _, _, _, h => by dsimp only [interpFlat] at h; cases h
  | fuel + 1, rs, ls, vs, tf, m, m', r, hls, htf, h => by
    cases tf with
    | let_ op k =>
      dsimp only [tflatCallsPred] at htf; dsimp only [interpFlat] at h ⊢
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some v =>
        rw [hop] at h
        exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m m' r hls htf h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ =>
      dsimp only [interpFlat] at h; cases h
    | callTable tbl bs idx args k =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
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
          | some f =>
            rw [hget] at h; dsimp only at h ⊢
            have hf_keep := List.all_eq_true.mp htf.1 f (List.mem_of_getElem? hget)
            cases hl : lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } f _ bs with
            | none => rw [hl] at h; cases h
            | some calleeBody =>
              rw [hl] at h; dsimp only at h ⊢
              have hl1 := lookupFn_append_left_of_mem hnd hnd₁ (List.contains_iff_mem.mp hf_keep) hl
              rw [hl1]; dsimp only
              obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, hgn_body⟩ := lookupFn_some hl1
              have hcal_ok : tflatCallsPred (fun g => (M₁.fns.map Fn.name).contains g)
                  (reifyFunc calleeBody) = true := by
                cases gn; dsimp only at hgn_nm hgn_as hgn_rs hgn_body
                subst hgn_as hgn_rs hgn_body
                simpa using hcalls_mod _ hgn
              cases hc : interpFlat { fns := M₁.fns ++ fs₂, externs := [], exits := [] }
                  fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel => rw [hc] at h; cases h
              | ub => rw [hc] at h; cases h
              | exit _ _ _ => rw [hc] at h; cases h
              | ok rets m1 =>
                rw [hc] at h
                rw [interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel [] (pushTup vargs [])
                  (reifyFunc calleeBody) m m1 rets (fun _ hm => nomatch hm) hcal_ok hc]
                exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m1 m' r
                  hls htf.2 h
    | load t a k =>
      dsimp only [tflatCallsPred] at htf; dsimp only [interpFlat] at h ⊢
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h ⊢
        cases hval : loadVal m t av with
        | none => rw [hval] at h; cases h
        | some v =>
          rw [hval] at h
          exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m m' r hls htf h
    | store v a k =>
      dsimp only [tflatCallsPred] at htf; dsimp only [interpFlat] at h ⊢
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h ⊢
          cases hst : m.loadInt av _ with
          | none => rw [hst] at h; cases h
          | some _ =>
            rw [hst] at h
            exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k _ m' r hls htf h
    | call f bs args k =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h; dsimp only at h ⊢
          have hl1 := lookupFn_append_left_of_mem hnd hnd₁ (List.contains_iff_mem.mp htf.1) hl
          rw [hl1]; dsimp only
          obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, hgn_body⟩ := lookupFn_some hl1
          have hcal_ok : tflatCallsPred (fun g => (M₁.fns.map Fn.name).contains g)
              (reifyFunc calleeBody) = true := by
            cases gn; dsimp only at hgn_nm hgn_as hgn_rs hgn_body
            subst hgn_as hgn_rs hgn_body
            simpa using hcalls_mod _ hgn
          cases hc : interpFlat { fns := M₁.fns ++ fs₂, externs := [], exits := [] }
              fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => rw [hc] at h; cases h
          | ub => rw [hc] at h; cases h
          | exit _ _ _ => rw [hc] at h; cases h
          | ok rets m1 =>
            rw [hc] at h
            rw [interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel [] (pushTup vargs [])
              (reifyFunc calleeBody) m m1 rets (fun _ hm => nomatch hm) hcal_ok hc]
            exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m1 m' r
              hls htf.2 h
    | jnz c t e =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b with
        | true =>
          exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls vs t m m' r hls htf.1 h
        | false =>
          exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls vs e m m' r hls htf.2 h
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
          | isTrue heq =>
            subst heq; rw [hd] at h
            obtain ⟨hb, hls'⟩ := lookupLabel_callsOnlyIn hls hl
            exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls_tgt
              (pushTup vargs vs_tgt) b m m' r hls' hb h
    | ret _ => exact h
    | exit _ args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | hlt => dsimp only [interpFlat] at h; cases h
    | group bodies k =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel
        (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' r
        (fun fr hfr e he => by
          rcases List.mem_cons.mp hfr with hfl | hrest
          · subst hfl
            exact tblocks_pushTBlocks_callsOnlyIn (acc := []) htf.1 (fun _ hm => nomatch hm) e he
          · exact hls fr hrest e he)
        htf.2 h

private theorem topoMod_fns_callsOnlyIn {topoMod : Module}
    (hacyc : (topoModClean topoMod).checkAcyclic = true)
    (hwf : ∀ fn ∈ topoMod.fns, fn.Wf) :
    ∀ gn ∈ (topoModClean topoMod).fns,
      tflatCallsPred (fun f => ((topoModClean topoMod).fns.map Fn.name).contains f)
        (reifyFunc gn.body) = true := by
  intro gn hgn
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hgn
  have hcalls := Module.checkFnsCallsOk_ok [] [] [] topoMod.fns pre gn post
    (by simpa [topoModClean] using (Bool.and_eq_true_iff.mp hacyc).2) hsplit
  simp only [List.nil_append, List.append_nil] at hcalls
  have hcalls_all : gn.callsOk ((topoModClean topoMod).fns.map Fn.sig) [] := by
    refine Fn.callsOk_mono (fun s hs => ?_) hcalls
    rw [show (topoModClean topoMod).fns = pre ++ gn :: post from hsplit, List.map_append]
    exact List.mem_append_left _ hs
  have hmap : ((topoModClean topoMod).fns.map Fn.sig).map Prod.fst =
      (topoModClean topoMod).fns.map Fn.name := by
    simp [List.map_map, Function.comp_def, Fn.sig]
  rw [← hmap]
  dsimp only [Fn.callsOk] at hcalls_all
  dsimp only [reifyFunc]
  have hwf_gn := hwf gn (by dsimp only [topoModClean] at hgn; exact hgn)
    (fun _ => Nat) (fun _ => Unit) (fun _ => Nat) (fun _ => Unit)
    (Tup.levels gn.as 0) (Tup.units gn.as)
  exact toTFlat_callsOnlyIn hwf_gn hcalls_all gn.as.length 0

private theorem env_ofTable_elim_nodup_orRun :
    ∀ {tbl : List SpecEntry} {e : SpecEntry} {as bs xs m Q X},
      (tbl.map SpecEntry.name).Nodup → e ∈ tbl →
      Env.ofTable tbl e.name as bs xs m Q X →
      ∃ (ha : e.as = as) (hr : e.rs = bs),
        e.eff (ha ▸ xs) m (hr ▸ Q) X
  | [], _, _, _, _, _, _, _, _, he, _ => nomatch he
  | row :: rest, e, as, bs, xs, m, Q, X, hnd, he, htab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [Env.ofTable, Env.ofTable._f] at htab
    rcases List.mem_cons.mp he with rfl | hrest
    · rcases htab with ⟨⟨_, rfl, rfl⟩, hcast⟩ | ⟨_, htail⟩
      · exact ⟨rfl, rfl, hcast⟩
      · exfalso
        have hmem_name : ∀ {t : List SpecEntry} {nm as' bs' xs' m' Q' X'},
            Env.ofTable t nm as' bs' xs' m' Q' X' → nm ∈ t.map SpecEntry.name := by
          intro t
          induction t with
          | nil => intro _ _ _ _ _ _ _ h; cases h
          | cons r rs ih =>
            intro nm as' bs' xs' m' Q' X' h
            dsimp only [Env.ofTable, Env.ofTable._f] at h
            rcases h with ⟨⟨rfl, _, _⟩, _⟩ | ⟨_, hr⟩
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
        exact hnd.1 (hmem_name htail)
    · rcases htab with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, htail⟩
      · exact absurd (hnm ▸ List.mem_map_of_mem hrest) hnd.1
      · exact env_ofTable_elim_nodup_orRun hnd.2 hrest htail

private theorem vibesat_guest_wasmExtern_fnSpec_orRun {T : Target} [PostPairOk T]
    {lt : LegalTarget} {maxBG guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {hcl : Rega.LabelClean T.toIsa} {L : TargetLayout T}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hops_g : topoMod.opsDet = true)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g) (hu : T.LabelsUnique h) :
    T.FnSpec h "vibesat_wasm_xorgauss"
      (fun xs m Q X =>
        vibesatWasmExternSpec xs m Q X ∨
        runEnv (vibesatLinkedMod topoMod) "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
      guestBound 0 := by
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd_g : (topoMod.fns.map Fn.name).Nodup := by
    have := (List.nodup_append.mp hp.2.2.2.2.1).1
    simpa [guestCert.fns_eq] using this
  have hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hnd_hf : (Full.vibesatHostFns.map Fn.name).Nodup :=
      (List.nodup_append.mp vibesatHostModule_namesNodup).1
    refine ⟨hnd_g, hnd_hf, fun nm hmg nm' hmh heq => ?_⟩
    subst heq
    have hmh' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
      rw [vibesatHostInlMod_names_eq]; exact hmh
    exact hdisj nm hmg hmh'
  have hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
  have hnd_clean : (topoModClean topoMod).namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hAcycClean).1
  have hwf_clean : ∀ f ∈ (topoModClean topoMod).fns, f.Wf :=
    fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hmemAll : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hfEntry
  have hfind : ∀ {cs : List (Chunk T lt [] 0)} {f : Fn},
      f ∈ sccChunksFns cs → ∃ c ∈ cs, f ∈ c.fns := by
    intro cs f hf
    induction cs with
    | nil => nomatch hf
    | cons c cs ih =>
      dsimp only [sccChunksFns] at hf
      rcases List.mem_append.mp hf with hhd | htl
      · exact ⟨c, List.mem_cons_self, hhd⟩
      · obtain ⟨c', hc', hf'⟩ := ih htl
        exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
  obtain ⟨cEntry, hcEntry, hfInC⟩ := hfind hmemAll
  have hwfSig : (lowerFn wm wf).name = "vibesat_wasm_xorgauss" ∧
      (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    simp [lowerFn, hnm, hty, wasmAbiResults, wasmRetSig]
  have hbdEq : guestCert.bound "vibesat_wasm_xorgauss" =
      cEntry.bound "vibesat_wasm_xorgauss" := by
    dsimp only [LinkedCertScc.bound]
    exact sccBound_eq_chunk guestCert.chunks (guestCert.fns_eq ▸ hnd_g) cEntry hcEntry
      (hwfSig.1 ▸ List.mem_map_of_mem hfInC)
  have hsuppAll : ∀ f ∈ sccChunksFns guestCert.chunks,
      f.earlyOpt.body.supportsSource lt = true := fun f hf => by
    have hmemChunk : ∀ {cs : List (Chunk T lt [] 0)},
        (∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc) →
        f ∈ sccChunksFns cs →
        ∃ cc : CompiledChunk T lt [] 0, Chunk.acyc cc ∈ cs ∧ f ∈ cc.fs := by
      intro cs hc hmem'
      induction cs with
      | nil => nomatch hmem'
      | cons c cs ih =>
        obtain ⟨cc, rfl⟩ := hc c List.mem_cons_self
        dsimp only [sccChunksFns, Chunk.fns] at hmem'
        rcases List.mem_append.mp hmem' with hhd | htl
        · exact ⟨cc, List.mem_cons_self, hhd⟩
        · obtain ⟨cc', hmem'', hf'⟩ :=
            ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) htl
          exact ⟨cc', List.mem_cons_of_mem _ hmem'', hf'⟩
    obtain ⟨cc, _, hfc⟩ := hmemChunk hacyc hf
    exact cc.compiled.supportsSource f hfc
  have hlink := linkChunks_fnSpec h [] [] botEnv guestCert.chunks k_g hc_g hu
    hp.1 guestCert.callsCheck (by simpa [guestCert.fns_eq] using hnd_g)
    (fun f hf => hwf_clean f (guestCert.fns_eq ▸ hf)) hsuppAll
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    cEntry hcEntry (lowerFn wm wf) hfInC
  have hleg := legalSig_vibesatWasmExt lt h32 h64
  have hlo : T.FnSpec h "vibesat_wasm_xorgauss"
      (fun args m Q X =>
        semChunks [] botEnv guestCert.chunks "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] args m Q
          fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      (cEntry.bound "vibesat_wasm_xorgauss") 0 := by
    have ha' : lt.legalSig (lowerFn wm wf).as = (lowerFn wm wf).as := by
      rw [hwfSig.2.1]; exact hleg.1
    have hb' : lt.legalSig (lowerFn wm wf).rs = (lowerFn wm wf).rs := by
      rw [hwfSig.2.2]; exact hleg.2
    have hlo0 := LinkRec.fnSpec_of_legalEnv_onlyFn ha' hb' hlink.2
    rcases hwfSig with ⟨h1, h2, h3⟩
    clear hlink
    generalize (lowerFn wm wf).name = nm' at *
    generalize (lowerFn wm wf).as = as' at *
    generalize (lowerFn wm wf).rs = rs' at *
    subst h1 h2 h3
    exact hlo0
  have hlo_bnd := Target.FnSpec.mono_stack T hlo (hbdEq ▸ hble) hmax
  refine Target.FnSpec.of_spec T hlo_bnd ?_
  intro xs m Q X hdisj_spec
  rcases hdisj_spec with hExt | hRun
  · have hSemLe := vibesat_wasmSandboxEnv_le_semChunks hv haux guestCert.chunks [] botEnv hacyc
      guestCert.callsCheck (fun f hf => hsub' f (guestCert.fns_eq ▸ hf))
      (fun _ _ _ _ _ _ _ _ ⟨hm, _⟩ => nomatch hm)
    have hws := vibesat_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hExt
    have hsigMem : ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        (sccChunksFns guestCert.chunks).map Fn.sig ++ [] := by
      have hsigEq : (lowerFn wm wf).sig =
          ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) := by
        simp only [Fn.sig, hwfSig.1, hwfSig.2.1, hwfSig.2.2]
      exact hsigEq ▸ List.mem_append_left _ (List.mem_map_of_mem hmemAll)
    exact hSemLe xs.2.1.toNat "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q _ ⟨hsigMem, hws⟩
  · rcases hRun with ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
    obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, _⟩ := lookupFn_some hlook
    have hFull := vibesatFullModuleOk (topoMod := topoModClean topoMod)
      hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty hfEntry hnd
    have hRun0 : runEnv (vibesatLinkedMod (topoModClean topoMod)) "vibesat_wasm_xorgauss"
        [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
      cases gn with | mk gn_nm gn_as gn_rs gn_body =>
      dsimp only at hgn_nm hgn_as hgn_rs
      subst hgn_nm hgn_as hgn_rs
      exact runEnv_noExit (hFull.fns_noExit rfl) hgn hFull.nodup
        xs m Q X (fun _ _ _ _ => False) ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
    rcases hRun0 with ⟨fnBody', fuel', res', hlook', hrun', hne', hok'⟩
    obtain ⟨gn', hgn', hgn'_nm, hgn'_as, hgn'_rs, hgn'_body⟩ := lookupFn_some hlook'
    have hgn'_clean : gn' ∈ (topoModClean topoMod).fns := by
      rcases List.mem_append.mp hgn' with hg | hh
      · exact hg
      · exfalso
        have hmem_h : gn'.name ∈ vibesatHostInlMod.fns.map Fn.name := by
          rw [vibesatHostInlMod_names_eq]; exact List.mem_map_of_mem hh
        have hmem_g : gn'.name ∈ topoMod.fns.map Fn.name := by
          rw [hgn'_nm]
          exact hwfSig.1 ▸ List.mem_map_of_mem hfEntry
        exact hdisj gn'.name hmem_g hmem_h
    have hcalls_clean := topoMod_fns_callsOnlyIn hAcycClean hwf_clean
    have hlook_clean : lookupFn (topoModClean topoMod) "vibesat_wasm_xorgauss"
        [i64, i64, i32, i32, i32] [i32, i64, i32] = some fnBody' := by
      dsimp only [vibesatLinkedMod, topoModClean] at hlook'
      exact lookupFn_append_left_of_mem (M₁ := topoModClean topoMod) hnd hnd_clean
        (hgn'_nm ▸ List.mem_map_of_mem hgn'_clean) hlook'
    have hrun' : interpFn (topoModClean topoMod) fuel'
        { name := "vibesat_wasm_xorgauss", as := [i64, i64, i32, i32, i32],
          rs := [i32, i64, i32], body := fnBody' } xs m = res' := by
      cases res' with
      | outOfFuel => exact False.elim (hne' rfl)
      | ub => exact False.elim hok'
      | exit _ _ _ => exact False.elim hok'
      | ok r0 m0 =>
        have htf_fn : tflatCallsPred (fun f => ((topoModClean topoMod).fns.map Fn.name).contains f)
            (reifyFunc fnBody') = true := by
          have := hcalls_clean gn' hgn'_clean
          cases gn' with | mk gn'_nm' gn'_as' gn'_rs' gn'_body' =>
          dsimp only at hgn'_nm hgn'_as hgn'_rs hgn'_body this
          subst hgn'_as hgn'_rs hgn'_body
          exact this
        exact interpFlat_append_left_rev (M₁ := topoModClean topoMod) hnd hnd_clean hcalls_clean
          fuel' [] (pushTup xs []) (reifyFunc fnBody') m m0 r0 (fun _ hm => nomatch hm)
          htf_fn hrun'
    have hLeClean := runEnv_le_semChunks_acyc hnd_clean hwf_clean hops_g guestCert.chunks
      guestCert.fns_eq hacyc guestCert.callsCheck
    exact hLeClean "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q
      (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      ⟨fnBody', fuel', res', hlook_clean, hrun', hne', by
        cases res' with
        | outOfFuel => exact False.elim (hne' rfl)
        | ub => exact False.elim hok'
        | exit _ _ _ => exact False.elim hok'
        | ok _ _ => exact hok'⟩

/-- Composes any acyclic `LinkedCertScc` Wasm guest certificate with `hostCert`
(`vibesatHostInlMod`) over `h : T.mach.Host`, yielding `T.FnSpec` for `"vibesat_solve_bytes"`
under `(vibesatHostEnv.orRun (vibesatLinkedMod topoMod))`. -/
public theorem vibesat_linked_solve_bytes_fnSpec_orRun {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hops_g : topoMod.opsDet = true)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h) :
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        ((vibesatHostEnv.orRun (vibesatLinkedMod topoMod))
          "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd_g : (topoMod.fns.map Fn.name).Nodup := by
    have := (List.nodup_append.mp hp.2.2.2.2.1).1
    simpa [guestCert.fns_eq] using this
  have hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hnd_hf : (Full.vibesatHostFns.map Fn.name).Nodup :=
      (List.nodup_append.mp vibesatHostModule_namesNodup).1
    refine ⟨hnd_g, hnd_hf, fun nm hmg nm' hmh heq => ?_⟩
    subst heq
    have hmh' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
      rw [vibesatHostInlMod_names_eq]; exact hmh
    exact hdisj nm hmg hmh'
  have hFull := vibesatFullModuleOk (topoMod := topoModClean topoMod)
    hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty hfEntry hnd
  have hguest := vibesat_guest_wasmExtern_fnSpec_orRun hdec haux hsub hwf hnm hmem hty hfEntry
    hdisj hops_g guestCert hacyc hble hmax h32 h64 h k_g hc_g hu
  have hlegWasm := legalSig_vibesatWasmExt lt h32 h64
  have hlegSolve := legalSig_solve_bytes lt h64
  have hModOkOr := vibesatHostModule_ok_orRun hsub' hnd hops_g
  have hInl := LinkedCert.fnSpec_inlinePlan
    (mod := Full.vibesatHostModule) (plan := vibesatPlan) hostCert h
    (vibesatHostEnv.orRun (vibesatLinkedMod topoMod)) k_h hc_h hu hModOkOr ?_ ?_
    (fun _ hm => nomatch hm) vibesat_solve_bytes_mem_entry
  · rcases hInl with ⟨hdef, hfn⟩
    have hSigMem : ("vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
        Full.vibesatHostModule.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem vibesat_solve_bytes_mem_entry)
    refine ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit hlegSolve.1 hlegSolve.2 hSigMem
      (fun args m Q X X' hE => ?_) hfn⟩
    rcases hE with hHost | hRun
    · exact .inl (vibesatHostEnv_noExit _ vibesat_solve_bytes_mem_entry args m Q X X' hHost)
    · exact .inr (runEnv_noExit (hFull.fns_noExit rfl)
        (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod)) hFull.nodup args m Q X X' hRun)
  · intro p hp_ext
    rcases List.mem_singleton.mp hp_ext with rfl
    dsimp only [vibesatWasmExtSig, XorGaussWasm.vibesat_wasm_extern, Extern.sig]
    refine Target.FnSpec.of_spec T hguest ?_
    rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hmemS, hΓ⟩
    have hsig₀ : as₀ = [i64, i64, i32, i32, i32] ∧ bs₀ = [i32, i64, i32] := by
      simp only [Module.sigs, List.mem_append, List.mem_map] at hmemS
      rcases hmemS with ⟨fn, hfn, hfeq⟩ | ⟨ext, hext, heeq⟩
      · exfalso
        have hnm_fn : fn.name = "vibesat_wasm_xorgauss" := congrArg Prod.fst hfeq
        have hmem_inl : "vibesat_wasm_xorgauss" ∈ vibesatHostInlMod.fns.map Fn.name := by
          rw [vibesatHostInlMod_names_eq, ← hnm_fn]; exact List.mem_map_of_mem hfn
        exact vibesatWasmExt_not_mem_hostInlMod hmem_inl
      · have h_ext : ext = XorGaussWasm.vibesat_wasm_extern := by
          change ext ∈ [XorGaussWasm.vibesat_wasm_extern] at hext
          exact List.mem_singleton.mp hext
        subst h_ext
        dsimp only [Extern.sig, XorGaussWasm.vibesat_wasm_extern] at heeq
        have heq' := Prod.mk.inj heeq
        have heq'' := Prod.mk.inj heq'.2
        exact ⟨heq''.1.symm, heq''.2.symm⟩
    rcases hsig₀ with ⟨rfl, rfl⟩
    have hargEq : args = xs₀ := eq_of_heq
      (HEq.trans (HEq.symm (heq_of_eq hxs₀))
        (HEq.trans
          (cast_heq (congrArg (Tup Val) has₀) (encodeTup lt [i64, i64, i32, i32, i32] xs₀))
          (encodeTup_heq_of_legalSig_eq lt hlegWasm.1 xs₀)))
    subst hargEq
    rcases hΓ with hHost | hRun
    · have hrow : vibesatWasmExternRow ∈ vibesatHostTable := by simp [vibesatHostTable]
      obtain ⟨_, _, hExt⟩ := env_ofTable_elim_nodup_orRun vibesatHostTable_nodup hrow hHost
      rcases hExt with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
      refine .inl ⟨memBase, memLen, memCap, R, hinv, fun ys m' hp => ?_⟩
      have hretEq : cast (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys) = ys :=
        eq_of_heq (HEq.trans (cast_heq (congrArg (Tup Val) hbs₀)
            (encodeTup lt [i32, i64, i32] ys))
          (encodeTup_heq_of_legalSig_eq lt hlegWasm.2 ys))
      exact hretEq ▸ hQ₀ (encodeTup lt [i32, i64, i32] ys) m' ⟨ys, rfl, hpost ys m' hp⟩
    · refine .inr ?_
      rcases hRun with ⟨fnBody, fuel, res, hl, hr, hne, hok⟩
      obtain ⟨gn, hgn_m, hnm_gn, has_gn, hrs_gn, _⟩ := lookupFn_some hl
      have hRun0 : runEnv (vibesatLinkedMod (topoModClean topoMod)) "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] args m P₀ (fun _ _ _ _ => False) := by
        cases gn with | mk gn_nm gn_as gn_rs gn_body =>
        dsimp only at hnm_gn has_gn hrs_gn
        subst hnm_gn has_gn hrs_gn
        exact runEnv_noExit (hFull.fns_noExit rfl) hgn_m hFull.nodup args m P₀ E₀
          (fun _ _ _ _ => False) ⟨fnBody, fuel, res, hl, hr, hne, hok⟩
      rcases hRun0 with ⟨fnBody', fuel', res', hl', hr', hne', hok'⟩
      refine ⟨fnBody', fuel', res', hl', hr', hne', ?_⟩
      cases res' with
      | outOfFuel => exact False.elim (hne' rfl)
      | ub => exact False.elim hok'
      | exit _ _ _ => exact False.elim hok'
      | ok ys m' =>
        have hretEq : cast (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys) = ys :=
          eq_of_heq (HEq.trans (cast_heq (congrArg (Tup Val) hbs₀)
              (encodeTup lt [i32, i64, i32] ys))
            (encodeTup_heq_of_legalSig_eq lt hlegWasm.2 ys))
        exact hretEq ▸ hQ₀ (encodeTup lt [i32, i64, i32] ys) m' ⟨ys, rfl, hok'⟩
  · constructor
    · intro p hp_ext q hq _; rcases List.mem_singleton.mp hp_ext with rfl
      rcases List.mem_singleton.mp hq with rfl; rfl
    · intro p hp_ext hmem; rcases List.mem_singleton.mp hp_ext with rfl
      have hnd_h := vibesatHostModule_namesNodup
      have hex : "vibesat_wasm_xorgauss" ∈ Full.vibesatHostModule.externs.map Extern.name :=
        List.mem_singleton.mpr rfl
      exact (List.nodup_append.mp hnd_h).2.2 _ hmem _ hex rfl

end LeanQbe.T.Examples.FastInterp
