/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality
public import LeanQbe.T.Examples.Vibesat.Spec.Search
public import LeanQbe.T.Examples.Kissat.Src.InlPolicy
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
import LeanQbe.T.Examples.Vibesat.Proofs.Search

/-!
# Canonical Assembly for `Vibesat.Src.Full.vibesatHostModule` (`Vibesat.Proofs.Full`)

Assembles the `449` FrameCalc Kissat leaf functions (`Kissat.Proofs.Full.full_moduleOk` +
`leafTableImpl` + `leafSat_searchDeps`), `XorGaussWasm.cert` (`18` functions),
`Vibesat.Proofs.Search.cert` (`5` functions), and `vibesatWasmExternSpec` into:
- `vibesatHostModule_ok : ModuleOk vibesatHostEnv vibesatHostModule`
- `vibesatDualPkg : Kissat.Spec.KissatDualPkg` & `vibesatUnsatPkg : Kissat.Spec.KissatUnsatPkg`
- Dual SAT+UNSAT `vibesat_solve_bytes_unsat` & `vibesat_unsat_nv` (`<= std3`, `XPost := False`,
  `0` legacy `Kissat` Proof imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Full

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open Kraken.Bedrock2.Test

/-! ## 1. Canonical Host Specification Table & Environment -/

/-- Canonical `474`-entry specification table matching `Vibesat.Src.Full.vibesatHostFns` 1-to-1. -/
@[expose] public def vibesatHostSpecs : List SpecEntry :=
  Kissat.Proofs.Full.fullLeafSpecs ++ Spec.XorGaussWasm.specs ++ Spec.Cardinality.specs ++
    Spec.Search.specs

/-- Canonical `SpecEntry` row for the single Wasm extern `vibesat_wasm_xorgauss`. -/
@[expose] public def vibesatWasmExternRow : SpecEntry :=
  ⟨ XorGaussWasm.vibesat_wasm_extern.name
  , XorGaussWasm.vibesat_wasm_extern.as
  , XorGaussWasm.vibesat_wasm_extern.rs
  , vibesatWasmExternSpec
  , true ⟩

/-- Full `475`-entry specification table (`474` host functions + `vibesat_wasm_xorgauss`). -/
@[expose] public def vibesatHostTable : List SpecEntry :=
  vibesatHostSpecs ++ [vibesatWasmExternRow]

/-- Canonical open-host `Env` backed by `vibesatHostTable`. -/
@[expose] public def vibesatHostEnv : Env :=
  Env.ofTable vibesatHostTable

/-! ## 2. Leaf Alignment with `Kissat.Proofs.Full` -/

public theorem vibesatHostFns_eq :
    Vibesat.Src.Full.vibesatHostFns =
      Kissat.Proofs.Full.fullLeafFns ++ XorGaussWasm.fns ++ Cardinality.fns ++
        Vibesat.Src.Search.fns := by
  simp only [Vibesat.Src.Full.vibesatHostFns, Kissat.Proofs.Full.fullLeafFns,
    Kissat.Proofs.FullLeaf.prePropLeafFns, Kissat.Proofs.FullLeaf.postPropLeafFns,
    List.append_assoc]

public theorem vibesatHostSpecs_sigs :
    vibesatHostSpecs.map SpecEntry.sig =
      Vibesat.Src.Full.vibesatHostFns.map Fn.sig := by
  rw [vibesatHostFns_eq]
  simp only [vibesatHostSpecs, List.map_append,
    Kissat.Proofs.Full.fullLeafSpecs_sigs, Proofs.XorGaussWasm.specs_sigs,
    Proofs.Cardinality.specs_sigs, Search.specs_sigs]

public theorem vibesatHostSpecs_names :
    vibesatHostSpecs.map SpecEntry.name =
      Vibesat.Src.Full.vibesatHostFns.map Fn.name :=
  names_eq_of_sigs_eq vibesatHostSpecs_sigs

public theorem vibesatHostTable_names :
    vibesatHostTable.map SpecEntry.name =
      Vibesat.Src.Full.vibesatHostModule.names := by
  simp only [vibesatHostTable, Vibesat.Src.Full.vibesatHostModule, Module.names,
    List.map_append, vibesatHostSpecs_names, List.map_cons, List.map_nil,
    vibesatWasmExternRow]

/-! ## 3. Open-Host `ModuleOk vibesatHostEnv vibesatHostModule` -/

private theorem vibesatHostModule_checkNamesNodup :
    Vibesat.Src.Full.vibesatHostModule.checkNamesNodup = true := by
  t_kernel_rfl

public theorem vibesatHostModule_namesNodup :
    Vibesat.Src.Full.vibesatHostModule.namesNodup :=
  Module.namesNodup_of_checkNamesNodup vibesatHostModule_checkNamesNodup

public theorem vibesatHostTable_nodup :
    (vibesatHostTable.map SpecEntry.name).Nodup := by
  rw [vibesatHostTable_names]
  exact vibesatHostModule_namesNodup

private theorem vibesatHostEnv_sat_xorGaussDeps :
    vibesatHostEnv.Sat Proofs.XorGaussWasm.deps := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hLeaf : vibesatHostEnv.Sat Kissat.Proofs.Full.fullLeafSpecs := hSatAll.left.left.left.left
  have hPre : vibesatHostEnv.Sat Kissat.Proofs.FullLeaf.prePropLeafSpecs := hLeaf.left.left
  have hWasm : vibesatHostEnv.Sat [Proofs.XorGaussWasm.vibesatWasmExternRow] := hSatAll.right
  have hArena : vibesatHostEnv.Sat Spec.Arena.specs := hPre.left.left.left.left.left.left.left.right
  have hWatch : vibesatHostEnv.Sat Spec.Watch.specs := hPre.left.left.left.left.left.left.right
  have hClause : vibesatHostEnv.Sat Spec.Clause.specs := hPre.left.left.left.right
  have hSearchDeps := Kissat.Proofs.Full.leafSat_searchDeps hLeaf
  have hProp : vibesatHostEnv.Sat
      [⟨"kissat_search_propagate", [i64], [i64],
        Kissat.Proofs.Search.searchPropagateSpec, true⟩] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact hSearchDeps _ (by simp [Kissat.Proofs.Search.deps])
  exact (((hWasm.append hArena).append hClause).append hProp).append hWatch

private theorem vibesatHostEnv_sat_cardDeps :
    vibesatHostEnv.Sat Proofs.Cardinality.deps := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hLeaf : vibesatHostEnv.Sat Kissat.Proofs.Full.fullLeafSpecs := hSatAll.left.left.left.left
  have hPre : vibesatHostEnv.Sat Kissat.Proofs.FullLeaf.prePropLeafSpecs := hLeaf.left.left
  exact hPre.left.left.left.left.left.left.left.right

private theorem vibesatHostEnv_sat_searchDeps :
    vibesatHostEnv.Sat Vibesat.Proofs.Search.deps := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hLeaf : vibesatHostEnv.Sat Kissat.Proofs.Full.fullLeafSpecs := hSatAll.left.left.left.left
  have hPre : vibesatHostEnv.Sat Kissat.Proofs.FullLeaf.prePropLeafSpecs := hLeaf.left.left
  have hInt : vibesatHostEnv.Sat Spec.Internal.fullSpecs := hPre.right
  have hXg : vibesatHostEnv.Sat Spec.XorGaussWasm.specs := hSatAll.left.left.left.right
  have hCard : vibesatHostEnv.Sat Spec.Cardinality.specs := hSatAll.left.left.right
  have hKissatSearch := Kissat.Proofs.Full.leafSat_searchDeps hLeaf
  have hTail : vibesatHostEnv.Sat
      [ ⟨"kissat_fixed_bytes", [i64], [i64], Spec.Internal.kissatFixedBytesSpec, true⟩
      , ⟨"vibesat_xorgauss_wasm", [i64, i64], [i64],
          Spec.XorGaussWasm.vibesatXorgaussWasmSpec, true⟩
      , ⟨"vibesat_card_refute", [i64], [i64],
          Spec.Cardinality.vibesatCardRefuteSpec, true⟩ ] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hInt _ (by simp [Spec.Internal.fullSpecs])
    · exact hXg _ (by simp [Spec.XorGaussWasm.specs])
    · exact hCard _ (by simp [Spec.Cardinality.specs])
  exact hKissatSearch.append hTail

private theorem vibesatTailTableImpl :
    TableImpl vibesatHostEnv (XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns)
      (Spec.XorGaussWasm.specs ++ Spec.Cardinality.specs ++ Spec.Search.specs) := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hXg := Proofs.XorGaussWasm.cert vibesatHostEnv vibesatHostEnv_sat_xorGaussDeps
    hSatAll.left.left.left.right
  have hCard := Proofs.Cardinality.cert vibesatHostEnv vibesatHostEnv_sat_cardDeps
    hSatAll.left.left.right
  have hSrch := Vibesat.Proofs.Search.cert vibesatHostEnv vibesatHostEnv_sat_searchDeps
    hSatAll.left.right
  have hXgCard := TableImpl.append_sigs hXg Proofs.XorGaussWasm.specs_sigs hCard
  have hXgCardSigs :
      (Spec.XorGaussWasm.specs ++ Spec.Cardinality.specs).map SpecEntry.sig =
      (XorGaussWasm.fns ++ Cardinality.fns).map Fn.sig := by
    simp only [List.map_append, Proofs.XorGaussWasm.specs_sigs, Proofs.Cardinality.specs_sigs]
  exact TableImpl.append_sigs hXgCard hXgCardSigs hSrch

private theorem list_eq_append_split {α : Type _} :
    ∀ {a b pre : List α} {x : α} {post : List α},
      a ++ b = pre ++ x :: post →
      (∃ b', pre ++ x :: b' = a ∧ post = b' ++ b) ∨
      (∃ a', pre = a ++ a' ∧ b = a' ++ x :: post)
  | [], b, pre, x, post, h => .inr ⟨pre, rfl, h⟩
  | _ :: a, b, [], x, post, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .inl ⟨a, rfl, rfl⟩
  | hd :: a, b, p :: pre, x, post, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases list_eq_append_split htail with ⟨b', hpre, hpost⟩ | ⟨a', hpre, hpost⟩
    · exact .inl ⟨b', by simp [hpre], hpost⟩
    · exact .inr ⟨a', by simp [hpre], hpost⟩

mutual
private theorem expr_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    (hsub : ∀ s ∈ allowed₁, s ∈ allowed₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed₁ exits → e.callsOk allowed₂ exits
  | .let_ _ k, h | .callInd _ _ k, h => expr_callsOk_mono hsub (k (Tup.units _)) h
  | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h => expr_callsOk_mono hsub (k ()) h
  | .store _ _ k, h => expr_callsOk_mono hsub k h
  | .call _ _ k _, ⟨hc, hk⟩ => ⟨hsub _ hc, expr_callsOk_mono hsub (k (Tup.units _)) hk⟩
  | .callTable _ _ _ k, ⟨hc, hk⟩ =>
    ⟨fun f hf => hsub _ (hc f hf), expr_callsOk_mono hsub (k (Tup.units _)) hk⟩
  | .stackalloc _ _ b k, ⟨hb, hk⟩ =>
    ⟨expr_callsOk_mono hsub (b () ()) hb, expr_callsOk_mono hsub (k (Tup.units _)) hk⟩
  | .jnz _ t e, ⟨ht, he⟩ => ⟨expr_callsOk_mono hsub t ht, expr_callsOk_mono hsub e he⟩
  | .jump _ _, h | .ret _, h | .hlt, h | .exit _ _, h => h
  | .group (sig := sig) bs k, ⟨hbs, hk⟩ =>
    ⟨blocks_callsOk_mono hsub (bs (Tup.units sig)) hbs,
     expr_callsOk_mono hsub (k (Tup.units sig)) hk⟩

private theorem blocks_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    (hsub : ∀ s ∈ allowed₁, s ∈ allowed₂) {rs : List Ty} :
    {sig : List (List Ty)} →
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed₁ exits → bs.callsOk allowed₂ exits
  | _, .nil, h => h
  | _, .cons b bs, h =>
    ⟨expr_callsOk_mono hsub (b (Tup.units _)) h.1, blocks_callsOk_mono hsub bs h.2⟩
end

private theorem tail_checkCallsOk :
    Module.checkFnsCallsOk [] [XorGaussWasm.vibesat_wasm_extern.sig]
      (Kissat.Proofs.Full.fullLeafFns.map Fn.sig)
      (XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns) = true := by
  t_kernel_rfl

private theorem sig_of_mem_sigs_eq :
    ∀ {fs : List Fn} {es : List SpecEntry},
      es.map SpecEntry.sig = fs.map Fn.sig →
      ∀ {f as bs}, (f, as, bs) ∈ fs.map Fn.sig →
      ∃ e ∈ es, e.name = f ∧ e.as = as ∧ e.rs = bs
  | [], [], _, _, _, _, h => nomatch h
  | _ :: _, e :: es, hsig, f, as, bs, hmem => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig] at hsig
    rw [List.map_cons] at hmem
    rcases List.mem_cons.mp hmem with h1 | h2
    · have hp : (f, as, bs) = (e.name, e.as, e.rs) := h1.trans hsig.1.symm
      cases hp
      exact ⟨e, .head _, rfl, rfl, rfl⟩
    · obtain ⟨e', he', hn, ha, hr⟩ := sig_of_mem_sigs_eq hsig.2 h2
      exact ⟨e', .tail _ he', hn, ha, hr⟩
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h

private theorem mem_of_env_ofTable :
    ∀ {tbl : List SpecEntry}, (tbl.map SpecEntry.name).Nodup →
      ∀ {e : SpecEntry}, e ∈ tbl → ∀ {xs m Q X},
        Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | e' :: es, hnd, e, he, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact mem_of_env_ofTable hnd.2 hmem ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

private theorem env_ofTable_transfer {tbl₁ tbl₂ : List SpecEntry}
    (hnd₁ : (tbl₁.map SpecEntry.name).Nodup) (hnd₂ : (tbl₂.map SpecEntry.name).Nodup)
    {e : SpecEntry} (h1 : e ∈ tbl₁) (h2 : e ∈ tbl₂)
    {f : Sym} {as bs : List Ty} (hf : e.name = f) (ha : e.as = as) (hb : e.rs = bs)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl₁ f as bs xs m Q X) : Env.ofTable tbl₂ f as bs xs m Q X := by
  subst hf; subst ha; subst hb
  exact Env.ofTable_of_mem h2 hnd₂ (mem_of_env_ofTable hnd₁ h1 h)

private theorem env_full_agree_vibesat_leaf :
    ∀ {f as bs}, (f, as, bs) ∈ Kissat.Proofs.Full.fullLeafFns.map Fn.sig →
      ∀ xs m P E,
        fullEnv f as bs xs m P E →
        vibesatHostEnv f as bs xs m P E := by
  intro f as bs hmem xs m P E hfull
  obtain ⟨e, he_leaf, hnm, has, hrs⟩ :=
    sig_of_mem_sigs_eq Kissat.Proofs.Full.fullLeafSpecs_sigs hmem
  have he_full : e ∈ fullSpecs := by
    rw [fullSpecs]; exact List.mem_append_left _ he_leaf
  have he_host : e ∈ vibesatHostTable :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ he_leaf)))
  exact env_ofTable_transfer fullSpecs_nodup vibesatHostTable_nodup he_full he_host hnm has hrs
    hfull

public theorem vibesatHostModule_ok :
    ModuleOk vibesatHostEnv Vibesat.Src.Full.vibesatHostModule := by
  have hndTail :
      ((XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns).map Fn.name).Nodup := by
    have hndAll := (List.nodup_append.mp vibesatHostModule_namesNodup).1
    change (Vibesat.Src.Full.vibesatHostFns.map Fn.name).Nodup at hndAll
    rw [vibesatHostFns_eq,
      show Kissat.Proofs.Full.fullLeafFns ++ XorGaussWasm.fns ++ Cardinality.fns ++
        Vibesat.Src.Search.fns =
        Kissat.Proofs.Full.fullLeafFns ++
          (XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns) by
        simp [List.append_assoc],
      List.map_append, List.nodup_append] at hndAll
    exact hndAll.2.1
  have hwpTail := Env.ofTable_sound hndTail vibesatTailTableImpl
  refine ⟨vibesatHostModule_namesNodup, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ Vibesat.Src.Full.vibesatHostModule.fns := hsplit ▸ by simp
  have hsplit_assoc :
      Kissat.Proofs.Full.fullLeafFns ++
        (XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns) =
      pre ++ fn :: post := by
    change Vibesat.Src.Full.vibesatHostFns = pre ++ fn :: post at hsplit
    rw [vibesatHostFns_eq] at hsplit
    simpa [List.append_assoc] using hsplit
  refine ⟨Vibesat.Src.Full.vibesatHostModule_wf fn hmem, ?_, ?_⟩
  · rcases list_eq_append_split hsplit_assoc with ⟨b', hleaf, _⟩ | ⟨a', rfl, htail⟩
    · have hkSplit : Kissat.Src.Full.kissatModule.fns =
          pre ++ fn :: (b' ++ Kissat.Src.Search.fns) := by
        rw [kissatFns_split, ← hleaf, List.append_assoc]; rfl
      have hleafCalls := (full_moduleOk.fnsOk pre fn
        (b' ++ Kissat.Src.Search.fns) hkSplit).2.1
      simp only [Kissat.Src.Full.kissatModule, List.map_nil, List.append_nil] at hleafCalls
      exact expr_callsOk_mono (fun _ hx => List.mem_append_left _ hx) _ hleafCalls
    · have htailCalls := Module.checkFnsCallsOk_ok [] [XorGaussWasm.vibesat_wasm_extern.sig]
        Kissat.Proofs.Full.fullLeafFns
          (XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns)
        a' fn post tail_checkCallsOk htail
      simpa only [Vibesat.Src.Full.vibesatHostModule, List.map_cons, List.map_nil,
        List.map_append] using htailCalls
  · rcases list_eq_append_split hsplit_assoc with ⟨b', hleaf, _⟩ | ⟨a', rfl, htail⟩
    · have hkSplit : Kissat.Src.Full.kissatModule.fns =
          pre ++ fn :: (b' ++ Kissat.Src.Search.fns) := by
        rw [kissatFns_split, ← hleaf, List.append_assoc]; rfl
      have ⟨hwfFn, hcallsFn, hwpFn⟩ := full_moduleOk.fnsOk pre fn
        (b' ++ Kissat.Src.Search.fns) hkSplit
      intro xs m Q X hs_host
      have hfn_leaf : fn ∈ Kissat.Proofs.Full.fullLeafFns := hleaf ▸ by simp
      have hsig_leaf : fn.sig ∈ Kissat.Proofs.Full.fullLeafFns.map Fn.sig :=
        List.mem_map_of_mem hfn_leaf
      obtain ⟨e, he_leaf, hnm, has, hrs⟩ :=
        sig_of_mem_sigs_eq Kissat.Proofs.Full.fullLeafSpecs_sigs hsig_leaf
      have he_host : e ∈ vibesatHostTable :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ he_leaf)))
      have he_full : e ∈ fullSpecs := by
        rw [fullSpecs]; exact List.mem_append_left _ he_leaf
      have hs_full := env_ofTable_transfer vibesatHostTable_nodup fullSpecs_nodup
        he_host he_full hnm has hrs hs_host
      have hpre_sub : ∀ s ∈ pre.map Fn.sig ++ ([] : List Extern).map Extern.sig,
          s ∈ Kissat.Proofs.Full.fullLeafFns.map Fn.sig := by
        intro s hs
        simp only [List.map_nil, List.append_nil, List.mem_map] at hs ⊢
        rcases hs with ⟨g, hg, rfl⟩
        exact ⟨g, hleaf ▸ List.mem_append_left _ hg, rfl⟩
      have hcalls_leaf : (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
          (Kissat.Proofs.Full.fullLeafFns.map Fn.sig) [] :=
        expr_callsOk_mono hpre_sub _ hcallsFn
      exact wp_env_agree_of_callsOk
        (hwfFn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hcalls_leaf (fun _ _ _ hmem => env_full_agree_vibesat_leaf hmem) m
        (hwpFn xs m Q X hs_full)
    · have hfn_tail : fn ∈ XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns :=
        htail ▸ by simp
      have hsig_tail :
          (Spec.XorGaussWasm.specs ++ Spec.Cardinality.specs ++
            Spec.Search.specs).map SpecEntry.sig =
          (XorGaussWasm.fns ++ Cardinality.fns ++ Vibesat.Src.Search.fns).map Fn.sig := by
        simp only [List.map_append, Proofs.XorGaussWasm.specs_sigs,
          Proofs.Cardinality.specs_sigs, Search.specs_sigs]
      have hnd_tailSpecs :
          ((Spec.XorGaussWasm.specs ++ Spec.Cardinality.specs ++
            Spec.Search.specs).map SpecEntry.name).Nodup :=
        (names_eq_of_sigs_eq hsig_tail) ▸ hndTail
      obtain ⟨e, he_tail, hnm, has, hrs⟩ :=
        sig_of_mem_sigs_eq hsig_tail (List.mem_map_of_mem hfn_tail)
      have he_host : e ∈ vibesatHostTable := by
        refine List.mem_append_left _ ?_
        rcases List.mem_append.mp he_tail with hXC | hS
        · rcases List.mem_append.mp hXC with hX | hC
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hX))
          · exact List.mem_append_left _ (List.mem_append_right _ hC)
        · exact List.mem_append_right _ hS
      intro xs m Q X hs_host
      exact hwpTail fn hfn_tail xs m Q X
        (env_ofTable_transfer vibesatHostTable_nodup hnd_tailSpecs he_host he_tail hnm has hrs
          hs_host)

/-! ## 4. Canonical `KissatDualPkg`, `KissatUnsatPkg`, & Dual SAT+UNSAT / NV Theorems -/

public theorem vibesatHostSpecs_noExit :
    ∀ e ∈ vibesatHostSpecs, e.noExit = true := by
  intro e he
  dsimp only [vibesatHostSpecs] at he
  rcases List.mem_append.mp he with h1 | h2
  · rcases List.mem_append.mp h1 with h1' | hC
    · rcases List.mem_append.mp h1' with hL | hX
      · exact List.all_eq_true.mp Kissat.Proofs.Full.fullLeafSpecs_noExit e hL
      · exact List.all_eq_true.mp Proofs.XorGaussWasm.specs_noExit e hX
    · exact List.all_eq_true.mp Proofs.Cardinality.specs_noExit e hC
  · exact List.all_eq_true.mp Search.specs_noExit e h2

public theorem vibesatHostEnv_noExit :
    ∀ f ∈ Vibesat.Src.Full.vibesatHostModule.fns, ∀ args m Q X X',
      vibesatHostEnv f.name f.as f.rs args m Q X →
      vibesatHostEnv f.name f.as f.rs args m Q X' := by
  have hno_tbl : ∀ e ∈ vibesatHostTable, e.noExit = true := fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact vibesatHostSpecs_noExit e h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; rfl
  intro f _ args m Q X X' h
  exact Env.ofTable_noExit hno_tbl f.name f.as f.rs args m Q X X' h

public theorem vibesat_solve_bytes_mem_entry :
    Vibesat.Src.Search.vibesat_solve_bytes ∈
      Vibesat.Src.Full.vibesatHostModule.fns := by
  change Vibesat.Src.Search.vibesat_solve_bytes ∈ Vibesat.Src.Full.vibesatHostFns
  rw [vibesatHostFns_eq]
  exact List.mem_append_right _
    (by simp [Vibesat.Src.Search.fns, Vibesat.Src.Search.search_fns])

public theorem vibesat_solve_bytes_dual_env_sat :
    ∀ a m Q X,
      Solver.solveBytesDualSpec a m Q X →
      vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X := by
  intro a m Q X h
  have hmem :
      (⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Solver.solveBytesDualSpec, true⟩ : SpecEntry) ∈ vibesatHostTable := by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp [Vibesat.Spec.Search.specs]
  exact Env.ofTable_of_mem hmem vibesatHostTable_nodup h

public theorem vibesat_solve_bytes_env_sat :
    ∀ a m Q X,
      Solver.solveBytesSpec a m Q X →
      vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  fun a m Q X h => vibesat_solve_bytes_dual_env_sat a m Q X (solveBytesSpec_le_dual a m Q X h)

public theorem vibesat_solve_bytes_intro :
    ∀ {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
      {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost},
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 →
      work_ptr.toNat + wlen < 2 ^ 64 →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m →
      CommonUnsatSolveReq cnfBytes cnf_ptr work_ptr fuel wlen R Q →
      vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ())
        m Q X := by
  intro cnf_ptr work_ptr fuel cnfBytes wlen R m Q X hcfit hwfit hm hreq
  refine vibesat_solve_bytes_env_sat _ m Q X ?_
  unfold Solver.solveBytesSpec
  refine Spec.Lib.FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hr, h20, hun⟩ hm'
  exact hreq r m' hr h20
    (fun mv nc i0 hc0 hw0 hfl hbd hi0 hph hut =>
      hun ⟨mv, nc, i0, hc0, hw0, hfl, hbd, hi0, hph, hut⟩)
    hm'

public theorem vibesat_solve_bytes_dual_intro :
    ∀ {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
      {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost},
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 →
      work_ptr.toNat + wlen < 2 ^ 64 →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m →
      CommonDualSolveReq cnfBytes cnf_ptr work_ptr fuel wlen R Q →
      vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ())
        m Q X := by
  intro cnf_ptr work_ptr fuel cnfBytes wlen R m Q X hcfit hwfit hm hreq
  refine vibesat_solve_bytes_dual_env_sat _ m Q X ?_
  unfold Solver.solveBytesDualSpec
  refine Spec.Lib.FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨⟨hr, h20, hun⟩, h10⟩ hm'
  exact hreq r m' hr h20 h10
    (fun mv nc i0 hc0 hw0 hfl hbd hi0 hph hut =>
      hun ⟨mv, nc, i0, hc0, hw0, hfl, hbd, hi0, hph, hut⟩)
    hm'

/-- Canonical dual SAT+UNSAT `KissatDualPkg` for `Vibesat.Src.Full.vibesatHostModule`. -/
@[expose] public def vibesatDualPkg : KissatDualPkg where
  mod := Vibesat.Src.Full.vibesatHostModule
  inlPolicy := Kissat.Src.InlPolicy.kissatInlPolicy
  entryFn := "vibesat_solve_bytes"
  entryFn_fn := Vibesat.Src.Search.vibesat_solve_bytes
  entryFn_sig := ⟨rfl, rfl, rfl⟩
  entry_mem := vibesat_solve_bytes_mem_entry
  env := vibesatHostEnv
  moduleOk := vibesatHostModule_ok
  noExit := vibesatHostEnv_noExit
  solve_intro := vibesat_solve_bytes_intro
  solve_dual_intro := vibesat_solve_bytes_dual_intro

/-- Canonical `KissatUnsatPkg` projected from `vibesatDualPkg`. -/
@[expose] public def vibesatUnsatPkg : KissatUnsatPkg :=
  vibesatDualPkg.toKissatUnsatPkg

/-- Top-level `Func.wp` dual SAT+UNSAT soundness for `vibesat_solve_bytes` inside
`vibesatHostModule` (`<= std3`, `XPost := False`). -/
public theorem vibesat_solve_bytes_unsat
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp vibesatHostEnv Vibesat.Src.Search.vibesat_solve_bytes.body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem vibesat_solve_bytes_mem_entry
  have hfn := (vibesatHostModule_ok.fnsOk pre _ post hsplit).2.2
  refine hfn _ m _ (fun _ _ _ _ => False) (vibesat_solve_bytes_dual_env_sat _ m _ _ ?_)
  unfold Solver.solveBytesDualSpec
  refine Spec.Lib.FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨⟨hdom, h20, _⟩, h10⟩ hm'
  exact ⟨hdom, h20, h10, hm'⟩

/-- Concrete `8,192 B` `Mem 64` Tier-3b UNSAT non-vacuity (`r = 20#64`, `XPost := False`)
for `vibesat_solve_bytes` inside `vibesatHostModule` (`<= std3`). -/
public theorem vibesat_unsat_nv :
    Func.wp vibesatHostEnv Vibesat.Src.Search.vibesat_solve_bytes.body
      (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
        nvM6UnsatWorkPtr, BitVec.ofNat 64 nvM6WorkLen, 16#64, ())
      nvM6UnsatInitMem
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          r = 20#64 ∧ nvM6UnsatCnf.Unsat ∧
          (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem vibesat_solve_bytes_mem_entry
  have hfn := (vibesatHostModule_ok.fnsOk pre _ post hsplit).2.2
  exact fullM6_unsat_nv vibesatHostEnv Vibesat.Src.Search.vibesat_solve_bytes.body
    (fun a m Q X hs => hfn a m Q X (vibesat_solve_bytes_env_sat a m Q X hs))

end LeanQbe.T.Examples.Vibesat.Proofs.Full
