/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
public import LeanQbe.T.Examples.Vibesat.Proof.Search0
public import LeanQbe.T.Examples.Kissat.Src.InlPolicy
public import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Solver
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Minimize.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Restart.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Extend.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Vivify.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Transitive.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Substitute.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reorder.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Probe.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Walk.Spec
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Full
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp8
import LeanQbe.T.Examples.Vibesat.Proof.Search

/-!
# Canonical Assembly for `Vibesat.Src.Full.vibesatHostModule` (`Vibesat.Proof.Full`)

Assembles the `40` frozen Kissat leaf subsystems
(`Float64..Walk` via `Kissat.Proof.Full.full_moduleOk`
and `wp_env_agree_of_callsOk`), `XorGaussWp8.xorGaussCert` (`18` functions),
`Vibesat.Proof.Search.vibesatSearchCert` (`5` functions), and `vibesatWasmExternSpec` into:
- `vibesatHostModule_ok : ModuleOk vibesatHostEnv vibesatHostModule`
- `vibesatUnsatPkg : KissatUnsatPkg`
- `vibesat_solve_bytes_unsat` & `vibesat_unsat_nv` (`<= std3`, `M4`-clean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.Full

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Lib
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp8
open LeanQbe.T.Examples.Vibesat.Proof.Search
open Kraken.Bedrock2.Test

/-! ## 1. Canonical Host Specification Table & Environment -/

/-- Specification table for the `40` frozen Kissat leaf subsystems (`Float64..Walk`). -/
@[expose] public def vibesatLeafSpecs : List SpecEntry :=
  Float64.Spec.specs ++ Dimacs.Spec.specs ++ Limits.Spec.specs ++ Arena.Spec.specs
  ++ Watch.Spec.specs ++ Heap.Spec.specs ++ Backtrack.Spec.specs ++ Clause.Spec.specs
  ++ Tiers.Spec.specs ++ Bump.Spec.specs ++ Internal.Spec.specs ++ PropSearch.Spec.specs
  ++ Parse.Spec.specs ++ Collect.Spec.specs ++ Compact.Spec.specs ++ Reduce.Spec.specs
  ++ Deduce.Spec.specs ++ Minimize.Spec.specs ++ Learn.Spec.specs ++ Analyze.Spec.specs
  ++ Decide.Spec.specs ++ Restart.Spec.specs ++ Extend.Spec.specs ++ Lucky.Spec.specs
  ++ Vivify.Spec.specs ++ Backbone.Spec.specs ++ Transitive.Spec.specs ++ Substitute.Spec.specs
  ++ Dense.Spec.specs ++ Congruence.Spec.specs ++ Kitten.Spec.specs ++ Sweep.Spec.specs
  ++ Forward.Spec.specs ++ Gates.specs ++ Definition.Spec.specs ++ Eliminate.Spec.specs
  ++ Factor.Spec.specs ++ Reorder.Spec.specs ++ Probe.Spec.specs ++ Walk.Spec.specs

/-- Concatenated `Fn` list of the `40` frozen Kissat leaf subsystems (`Float64..Walk`). -/
@[expose] public def vibesatLeafFns : List Fn :=
  Kissat.Src.Float64.fns ++ Kissat.Src.Dimacs.fns ++ Kissat.Src.Limits.fns
  ++ Kissat.Src.Arena.fns ++ Kissat.Src.Watch.fns ++ Kissat.Src.Heap.fns
  ++ Kissat.Src.Backtrack.fns ++ Kissat.Src.Clause.fns ++ Kissat.Src.Tiers.fns
  ++ Kissat.Src.Bump.fns ++ Kissat.Src.Internal.fns ++ Kissat.Src.PropSearch.fns
  ++ Kissat.Src.Parse.fns ++ Kissat.Src.Collect.fns ++ Kissat.Src.Compact.fns
  ++ Kissat.Src.Reduce.fns ++ Kissat.Src.Deduce.fns ++ Kissat.Src.Minimize.fns
  ++ Kissat.Src.Learn.fns ++ Kissat.Src.Analyze.fns ++ Kissat.Src.Decide.fns
  ++ Kissat.Src.Restart.fns ++ Kissat.Src.Extend.fns ++ Kissat.Src.Lucky.fns
  ++ Kissat.Src.Vivify.fns ++ Kissat.Src.Backbone.fns ++ Kissat.Src.Transitive.fns
  ++ Kissat.Src.Substitute.fns ++ Kissat.Src.Dense.fns ++ Kissat.Src.Congruence.fns
  ++ Kissat.Src.Kitten.fns ++ Kissat.Src.Sweep.fns ++ Kissat.Src.Forward.fns
  ++ Kissat.Src.Gates.fns ++ Kissat.Src.Definition.fns ++ Kissat.Src.Eliminate.fns
  ++ Kissat.Src.Factor.fns ++ Kissat.Src.Reorder.fns ++ Kissat.Src.Probe.fns
  ++ Kissat.Src.Walk.fns

/-- Canonical specification row for the single lowered Wasm extern `vibesat_wasm_xorgauss`. -/
@[expose] public def vibesatWasmExternRow : SpecEntry :=
  ⟨ XorGaussWasm.vibesat_wasm_extern.name
  , XorGaussWasm.vibesat_wasm_extern.as
  , XorGaussWasm.vibesat_wasm_extern.rs
  , vibesatWasmExternSpec
  , true ⟩

/-- Canonical `436`-entry specification table matching `Vibesat.Src.Full.vibesatHostFns`. -/
@[expose] public def vibesatHostSpecs : List SpecEntry :=
  vibesatLeafSpecs ++ xorGaussSpecs ++ vibesatSearchSpecs

/-- Full `437`-entry specification table (`436` host functions + `vibesat_wasm_xorgauss`). -/
@[expose] public def vibesatHostTable : List SpecEntry :=
  vibesatHostSpecs ++ [vibesatWasmExternRow]

/-- Canonical open-host `Env` backed by `vibesatHostTable`. -/
@[expose] public def vibesatHostEnv : Env :=
  Env.ofTable vibesatHostTable

/-! ## 2. Leaf Alignment with `Kissat.Proof.Full` -/

private theorem fullSpecs_split :
    Kissat.Proof.Full.fullSpecs = vibesatLeafSpecs ++ Kissat.Proof.Search.Spec.specs := rfl

private theorem kissatFns_split :
    Kissat.Src.Full.kissatModule.fns = vibesatLeafFns ++ Kissat.Src.Search.fns := rfl

private theorem kissatSearchSpecs_sigs :
    Kissat.Proof.Search.Spec.specs.map SpecEntry.sig = Kissat.Src.Search.fns.map Fn.sig := rfl

private theorem kissatLeafSpecs_sigs :
    vibesatLeafSpecs.map SpecEntry.sig = vibesatLeafFns.map Fn.sig := by
  have h := Kissat.Proof.Full.fullSpecs_sigs
  rw [fullSpecs_split, kissatFns_split, List.map_append, List.map_append] at h
  have hlen :
      (Kissat.Proof.Search.Spec.specs.map SpecEntry.sig).length =
        (Kissat.Src.Search.fns.map Fn.sig).length := by
    rw [kissatSearchSpecs_sigs]
  exact (List.append_inj h (by
    have h1 := congrArg List.length h
    simp only [List.length_append] at h1
    omega)).1

private theorem kissatLeafSpecs_names :
    vibesatLeafSpecs.map SpecEntry.name = vibesatLeafFns.map Fn.name :=
  names_eq_of_sigs_eq kissatLeafSpecs_sigs

public theorem vibesatHostFns_eq :
    Vibesat.Src.Full.vibesatHostFns =
      vibesatLeafFns ++ XorGaussWasm.fns ++ Vibesat.Src.Search.fns := by
  simp only [Vibesat.Src.Full.vibesatHostFns, vibesatLeafFns, List.append_assoc]

public theorem vibesatHostSpecs_sigs :
    vibesatHostSpecs.map SpecEntry.sig =
      Vibesat.Src.Full.vibesatHostFns.map Fn.sig := by
  rw [vibesatHostFns_eq]
  simp only [vibesatHostSpecs, List.map_append,
    kissatLeafSpecs_sigs, xorGaussSpecs_sigs, vibesatSearchSpecs_sigs]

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
  kissat_kernel_rfl

public theorem vibesatHostModule_namesNodup :
    Vibesat.Src.Full.vibesatHostModule.namesNodup :=
  Module.namesNodup_of_checkNamesNodup vibesatHostModule_checkNamesNodup

public theorem vibesatHostTable_nodup :
    (vibesatHostTable.map SpecEntry.name).Nodup := by
  rw [vibesatHostTable_names]
  exact vibesatHostModule_namesNodup

private theorem vibesatHostEnv_sat_xorGaussDeps :
    vibesatHostEnv.Sat xorGaussDeps := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hL := hSatAll.left.left.left
  have hWasm : vibesatHostEnv.Sat [vibesatWasmExternRow] := hSatAll.right
  let h39 := hL; let hWalk := h39.right; let h38 := h39.left; let hProbe := h38.right
  let h37 := h38.left; let hReorder := h37.right; let h36 := h37.left; let hFactor := h36.right
  let h35 := h36.left; let hElim := h35.right; let h34 := h35.left; let hDef := h34.right
  let h33 := h34.left; let hGates := h33.right; let h32 := h33.left; let hFwd := h32.right
  let h31 := h32.left; let hSweep := h31.right; let h30 := h31.left; let hKitten := h30.right
  let h29 := h30.left; let hCong := h29.right; let h28 := h29.left; let hDense := h28.right
  let h27 := h28.left; let hSubst := h27.right; let h26 := h27.left; let hTrans := h26.right
  let h25 := h26.left; let hBone := h25.right; let h24 := h25.left; let hViv := h24.right
  let h23 := h24.left; let hLucky := h23.right; let h22 := h23.left; let hExt := h22.right
  let h21 := h22.left; let hRest := h21.right; let h20 := h21.left; let hDec := h20.right
  let h19 := h20.left; let hAna := h19.right; let h18 := h19.left; let hLearn := h18.right
  let h17 := h18.left; let hMin := h17.right; let h16 := h17.left; let hDed := h16.right
  let h15 := h16.left; let hRed := h15.right; let h14 := h15.left; let hComp := h14.right
  let h13 := h14.left; let hColl := h13.right; let h12 := h13.left; let hParse := h12.right
  let h11 := h12.left; let hProp := h11.right; let h10 := h11.left; let hInt := h10.right
  let h9 := h10.left; let hBump := h9.right; let h8 := h9.left; let hTiers := h8.right
  let h7 := h8.left; let hClause := h7.right; let h6 := h7.left; let hBt := h6.right
  let h5 := h6.left; let hHeap := h5.right; let h4 := h5.left; let hWatch := h4.right
  let h3 := h4.left; let hArena := h3.right
  change vibesatHostEnv.Sat
    ([vibesatWasmExternRow] ++ Arena.Spec.specs ++ Clause.Spec.specs ++
      PropSearch.Spec.specs ++ Watch.Spec.specs)
  exact (((hWasm.append hArena).append hClause).append hProp).append hWatch

private theorem vibesatHostEnv_sat_searchDeps :
    vibesatHostEnv.Sat vibesatSearchDeps := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hL := hSatAll.left.left.left
  have hXg := hSatAll.left.left.right
  let h39 := hL; let hWalk := h39.right; let h38 := h39.left; let hProbe := h38.right
  let h37 := h38.left; let hReorder := h37.right; let h36 := h37.left; let hFactor := h36.right
  let h35 := h36.left; let hElim := h35.right; let h34 := h35.left; let hDef := h34.right
  let h33 := h34.left; let hGates := h33.right; let h32 := h33.left; let hFwd := h32.right
  let h31 := h32.left; let hSweep := h31.right; let h30 := h31.left; let hKitten := h30.right
  let h29 := h30.left; let hCong := h29.right; let h28 := h29.left; let hDense := h28.right
  let h27 := h28.left; let hSubst := h27.right; let h26 := h27.left; let hTrans := h26.right
  let h25 := h26.left; let hBone := h25.right; let h24 := h25.left; let hViv := h24.right
  let h23 := h24.left; let hLucky := h23.right; let h22 := h23.left; let hExt := h22.right
  let h21 := h22.left; let hRest := h21.right; let h20 := h21.left; let hDec := h20.right
  let h19 := h20.left; let hAna := h19.right; let h18 := h19.left; let hLearn := h18.right
  let h17 := h18.left; let hMin := h17.right; let h16 := h17.left; let hDed := h16.right
  let h15 := h16.left; let hRed := h15.right; let h14 := h15.left; let hComp := h14.right
  let h13 := h14.left; let hColl := h13.right; let h12 := h13.left; let hParse := h12.right
  let h11 := h12.left; let hProp := h11.right; let h10 := h11.left; let hInt := h10.right
  let h9 := h10.left; let _ := h9.right; let h8 := h9.left; let hTiers := h8.right
  let h7 := h8.left; let _ := h7.right; let h6 := h7.left; let hBt := h6.right
  let h5 := h6.left; let _ := h5.right; let h4 := h5.left; let _ := h4.right
  let h3 := h4.left; let _ := h3.right; let h2 := h3.left; let hLimits := h2.right
  let h1 := h2.left; let hDimacs := h1.right
  have hKissatSearch : vibesatHostEnv.Sat kissatSearchDeps :=
    (((((((((((((((((hInt.append hLimits).append hExt).append hColl).append hTiers).append
      hDec).append hRest).append hReorder).append hWalk).append hComp).append hBt).append
      hRed).append hAna).append hParse).append hDimacs).append hProbe).append
      hLucky).append hElim).append hProp
  have hXgWasm : vibesatHostEnv.Sat
      [⟨"vibesat_xorgauss_wasm", [i64, i64], [i64], vibesatXorgaussWasmSpec, true⟩] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact hXg _ (List.mem_of_getElem? (i := 17) rfl)
  exact hKissatSearch.append hXgWasm

private theorem vibesatTailTableImpl :
    TableImpl vibesatHostEnv (XorGaussWasm.fns ++ Vibesat.Src.Search.fns)
      (xorGaussSpecs ++ vibesatSearchSpecs) := by
  have hSatAll : vibesatHostEnv.Sat vibesatHostTable :=
    Env.Sat.ofTable_self vibesatHostTable_nodup
  have hXg := xorGaussCert vibesatHostEnv vibesatHostEnv_sat_xorGaussDeps hSatAll.left.left.right
  have hSrch := vibesatSearchCert vibesatHostEnv vibesatHostEnv_sat_searchDeps hSatAll.left.right
  exact TableImpl.append_sigs hXg xorGaussSpecs_sigs hSrch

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
  | .let_ _ k, h => expr_callsOk_mono hsub (k (Tup.units _)) h
  | .load _ _ k, h => expr_callsOk_mono hsub (k ()) h
  | .store _ _ k, h => expr_callsOk_mono hsub k h
  | .call _ _ k, ⟨hc, hk⟩ => ⟨hsub _ hc, expr_callsOk_mono hsub (k (Tup.units _)) hk⟩
  | .jnz _ t e, ⟨ht, he⟩ => ⟨expr_callsOk_mono hsub t ht, expr_callsOk_mono hsub e he⟩
  | .jump _ _, h | .ret _, h | .hlt, h => h
  | .exit _ _, h => h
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
      (vibesatLeafFns.map Fn.sig) (XorGaussWasm.fns ++ Vibesat.Src.Search.fns) = true := by
  kissat_kernel_rfl

private theorem sig_of_mem_sigs_eq :
    ∀ {fs : List Fn} {es : List SpecEntry},
      es.map SpecEntry.sig = fs.map Fn.sig →
      ∀ {f as bs}, (f, as, bs) ∈ fs.map Fn.sig →
      ∃ e ∈ es, e.name = f ∧ e.as = as ∧ e.rs = bs
  | [], [], _, _, _, _, h => nomatch h
  | hd :: _, e :: es, hsig, f, as, bs, hmem => by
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

private theorem fullSpecs_nodup : (Kissat.Proof.Full.fullSpecs.map SpecEntry.name).Nodup := by
  rw [Kissat.Proof.Full.fullSpecs_names]
  exact (List.nodup_append.mp Kissat.Proof.Full.full_moduleOk.nodup).1

private theorem env_full_agree_vibesat_leaf :
    ∀ {f as bs}, (f, as, bs) ∈ vibesatLeafFns.map Fn.sig →
      ∀ xs m P E,
        Kissat.Proof.Full.fullEnv f as bs xs m P E →
        vibesatHostEnv f as bs xs m P E := by
  intro f as bs hmem xs m P E hfull
  obtain ⟨e, he_leaf, hnm, has, hrs⟩ := sig_of_mem_sigs_eq kissatLeafSpecs_sigs hmem
  have he_full : e ∈ Kissat.Proof.Full.fullSpecs := by
    rw [fullSpecs_split]; exact List.mem_append_left _ he_leaf
  have he_host : e ∈ vibesatHostTable :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he_leaf))
  exact env_ofTable_transfer fullSpecs_nodup vibesatHostTable_nodup he_full he_host hnm has hrs
    hfull

public theorem vibesatHostModule_ok :
    ModuleOk vibesatHostEnv Vibesat.Src.Full.vibesatHostModule := by
  have hndTail :
      ((XorGaussWasm.fns ++ Vibesat.Src.Search.fns).map Fn.name).Nodup := by
    have hndAll := (List.nodup_append.mp vibesatHostModule_namesNodup).1
    change (Vibesat.Src.Full.vibesatHostFns.map Fn.name).Nodup at hndAll
    rw [vibesatHostFns_eq, List.append_assoc, List.map_append, List.nodup_append] at hndAll
    exact hndAll.2.1
  have hwpTail := Env.ofTable_sound hndTail vibesatTailTableImpl
  refine ⟨vibesatHostModule_namesNodup, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ Vibesat.Src.Full.vibesatHostModule.fns := hsplit ▸ by simp
  refine ⟨Vibesat.Src.Full.vibesatHostModule_wf fn hmem, ?_, ?_⟩
  · change Vibesat.Src.Full.vibesatHostFns = pre ++ fn :: post at hsplit
    rw [vibesatHostFns_eq, List.append_assoc] at hsplit
    rcases list_eq_append_split hsplit with ⟨b', hleaf, _⟩ | ⟨a', rfl, htail⟩
    · have hkSplit : Kissat.Src.Full.kissatModule.fns =
          pre ++ fn :: (b' ++ Kissat.Src.Search.fns) := by
        rw [kissatFns_split, ← hleaf, List.append_assoc]; rfl
      have hleafCalls := (Kissat.Proof.Full.full_moduleOk.fnsOk pre fn
        (b' ++ Kissat.Src.Search.fns) hkSplit).2.1
      simp only [Kissat.Src.Full.kissatModule, List.map_nil, List.append_nil] at hleafCalls
      exact expr_callsOk_mono (fun _ hx => List.mem_append_left _ hx) _ hleafCalls
    · have htailCalls := Module.checkFnsCallsOk_ok [] [XorGaussWasm.vibesat_wasm_extern.sig]
        vibesatLeafFns (XorGaussWasm.fns ++ Vibesat.Src.Search.fns) a' fn post
        tail_checkCallsOk htail
      simpa only [Vibesat.Src.Full.vibesatHostModule, List.map_cons, List.map_nil,
        List.map_append] using htailCalls
  · change Vibesat.Src.Full.vibesatHostFns = pre ++ fn :: post at hsplit
    rw [vibesatHostFns_eq, List.append_assoc] at hsplit
    rcases list_eq_append_split hsplit with ⟨b', hleaf, _⟩ | ⟨a', rfl, htail⟩
    · have hkSplit : Kissat.Src.Full.kissatModule.fns =
          pre ++ fn :: (b' ++ Kissat.Src.Search.fns) := by
        rw [kissatFns_split, ← hleaf, List.append_assoc]; rfl
      have ⟨hwfFn, hcallsFn, hwpFn⟩ := Kissat.Proof.Full.full_moduleOk.fnsOk pre fn
        (b' ++ Kissat.Src.Search.fns) hkSplit
      intro xs m Q X hs_host
      have hfn_leaf : fn ∈ vibesatLeafFns := hleaf ▸ by simp
      have hsig_leaf : fn.sig ∈ vibesatLeafFns.map Fn.sig := List.mem_map_of_mem hfn_leaf
      obtain ⟨e, he_leaf, hnm, has, hrs⟩ := sig_of_mem_sigs_eq kissatLeafSpecs_sigs hsig_leaf
      have he_host : e ∈ vibesatHostTable :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he_leaf))
      have he_full : e ∈ Kissat.Proof.Full.fullSpecs := by
        rw [fullSpecs_split]; exact List.mem_append_left _ he_leaf
      have hs_full := env_ofTable_transfer vibesatHostTable_nodup fullSpecs_nodup
        he_host he_full hnm has hrs hs_host
      have hpre_sub : ∀ s ∈ pre.map Fn.sig ++ ([] : List Extern).map Extern.sig,
          s ∈ vibesatLeafFns.map Fn.sig := by
        intro s hs
        simp only [List.map_nil, List.append_nil, List.mem_map] at hs ⊢
        rcases hs with ⟨g, hg, rfl⟩
        exact ⟨g, hleaf ▸ List.mem_append_left _ hg, rfl⟩
      have hcalls_leaf : (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
          (vibesatLeafFns.map Fn.sig) [] :=
        expr_callsOk_mono hpre_sub _ hcallsFn
      exact wp_env_agree_of_callsOk
        (hwfFn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hcalls_leaf (fun _ _ _ hmem => env_full_agree_vibesat_leaf hmem) m
        (hwpFn xs m Q X hs_full)
    · have hfn_tail : fn ∈ XorGaussWasm.fns ++ Vibesat.Src.Search.fns := htail ▸ by simp
      have hsig_tail : (xorGaussSpecs ++ vibesatSearchSpecs).map SpecEntry.sig =
          (XorGaussWasm.fns ++ Vibesat.Src.Search.fns).map Fn.sig := by
        simp only [List.map_append, xorGaussSpecs_sigs, vibesatSearchSpecs_sigs]
      have hnd_tailSpecs : ((xorGaussSpecs ++ vibesatSearchSpecs).map SpecEntry.name).Nodup :=
        (names_eq_of_sigs_eq hsig_tail) ▸ hndTail
      obtain ⟨e, he_tail, hnm, has, hrs⟩ :=
        sig_of_mem_sigs_eq hsig_tail (List.mem_map_of_mem hfn_tail)
      have he_host : e ∈ vibesatHostTable := by
        refine List.mem_append_left _ ?_
        rcases List.mem_append.mp he_tail with hX | hS
        · exact List.mem_append_left _ (List.mem_append_right _ hX)
        · exact List.mem_append_right _ hS
      intro xs m Q X hs_host
      exact hwpTail fn hfn_tail xs m Q X
        (env_ofTable_transfer vibesatHostTable_nodup hnd_tailSpecs he_host he_tail hnm has hrs
          hs_host)

/-! ## 4. Canonical `KissatUnsatPkg` & Top-Level UNSAT / NV Theorems -/

private theorem vibesatLeafSpecs_noExit :
    vibesatLeafSpecs.all SpecEntry.noExit = true := by
  kissat_kernel_rfl

public theorem vibesatHostSpecs_noExit :
    ∀ e ∈ vibesatHostSpecs, e.noExit = true := by
  intro e he
  dsimp only [vibesatHostSpecs] at he
  rcases List.mem_append.mp he with h1 | h2
  · rcases List.mem_append.mp h1 with hL | hX
    · exact List.all_eq_true.mp vibesatLeafSpecs_noExit e hL
    · exact List.all_eq_true.mp xorGaussSpecs_noExit e hX
  · exact List.all_eq_true.mp vibesatSearchSpecs_noExit e h2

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
  exact List.mem_append_right _ (by simp [Vibesat.Src.Search.fns, Vibesat.Src.Search.search_fns])

public theorem vibesat_solve_bytes_env_sat :
    ∀ a m Q X,
      Solver.solveBytesSpec a m Q X →
      vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X := by
  intro a m Q X h
  have hmem :
      (⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Solver.solveBytesSpec, true⟩ : SpecEntry) ∈ vibesatHostTable := by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp [vibesatSearchSpecs]
  exact Env.ofTable_of_mem hmem vibesatHostTable_nodup h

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
  refine FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hr, h20, hun⟩ hm'
  exact hreq r m' hr h20
    (fun mv nc i0 hc0 hw0 hfl hbd hi0 hph hut =>
      hun ⟨mv, nc, i0, hc0, hw0, hfl, hbd, hi0, hph, hut⟩)
    hm'

/-- Canonical `KissatUnsatPkg` for `Vibesat.Src.Full.vibesatHostModule`. -/
@[expose] public def vibesatUnsatPkg : KissatUnsatPkg where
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

/-- Top-level `Func.wp` UNSAT soundness for `vibesat_solve_bytes` inside
`vibesatHostModule` (`<= std3`). -/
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
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem vibesat_solve_bytes_mem_entry
  have hfn := (vibesatHostModule_ok.fnsOk pre _ post hsplit).2.2
  refine hfn _ m _ (fun _ _ _ _ => False) (vibesat_solve_bytes_env_sat _ m _ _ ?_)
  refine FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hdom, h20, _⟩ hm'
  exact ⟨hdom, h20, hm'⟩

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

end LeanQbe.T.Examples.Vibesat.Proof.Full
