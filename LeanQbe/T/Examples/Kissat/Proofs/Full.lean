/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Src.InlPolicy
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Search
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Internal
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Proofs.FullLeaf
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch
import LeanQbe.T.Examples.Kissat.Proofs.Search
import LeanQbe.T.Examples.Kissat.Proofs.Full.AdaptersPropSearch
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Closed `454`-Function FrameCalc V2 Certificate & Dual SAT+UNSAT Package (`Proofs.Full`)

Assembles all `454 / 454` functions of `Src.Full.kissatModule` (`441` in `FullLeaf` + `8` in
`PropSearch` + `5` in `Search`) into `full_moduleOk : ModuleOk fullEnv kissatModule` with
`0` `Kissat.Proof.*` imports, `0` `public section`, and `<= std3` axioms:
1. Re-exports `fullLeafFns` (`449` non-`Search` fns), `fullLeafSpecs`, `kissatFns_split`,
   `leafTableImpl`, and `leafSat_searchDeps` for `Vibesat.Proofs.Full`.
2. Closes `full_moduleOk` with dual SAT+UNSAT rows (`Spec.Search.dualSpecs`), exporting both
   `kissatDualPkg : Spec.KissatDualPkg` and `kissatUnsatPkg : Spec.KissatUnsatPkg`.
3. Exports CEC / HybLink capability projections (`fullEnv_has_kissat_init_workspace`,
   `fullEnv_has_kitten_{max_vars,init,add_clause,solve}`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 1. `449`-Function Leaf Table & `Search.deps` Exports (for `Vibesat` & `Search`) -/

/-- All `40` non-`Search` C0 subsystems (`449` functions = `prePropLeafFns ++ PropSearch ++
postPropLeafFns`). -/
@[expose] public def fullLeafFns : List Fn :=
  FullLeaf.prePropLeafFns ++ Src.PropSearch.fns ++ FullLeaf.postPropLeafFns

/-- Exact split of `Src.Full.kissatModule.fns` into `449` leaf functions and `5` `Search` fns. -/
public theorem kissatFns_split :
    Src.Full.kissatModule.fns = fullLeafFns ++ Src.Search.fns :=
  FullLeaf.kissatFns_split_parts

/-- Combined `449`-row specification table matching `fullLeafFns` 1-to-1. -/
@[expose] public def fullLeafSpecs : List SpecEntry :=
  FullLeaf.prePropLeafSpecs ++ Spec.PropSearch.specs ++ FullLeaf.postPropLeafSpecs

private theorem preProp_len :
    FullLeaf.prePropLeafFns.length = FullLeaf.prePropLeafSpecs.length := by
  decide

private theorem tableImpl_insert_mid {Γ : Env} :
    ∀ {f1 f2 f3 : List Fn} {s1 s2 s3 : List SpecEntry},
      f1.length = s1.length → s2.map SpecEntry.sig = f2.map Fn.sig →
      TableImpl Γ (f1 ++ f3) (s1 ++ s3) → TableImpl Γ f2 s2 →
      TableImpl Γ (f1 ++ f2 ++ f3) (s1 ++ s2 ++ s3)
  | [], _, f3, [], s2, s3, _, hs2, h3, h2 => by
    simpa only [List.nil_append] using TableImpl.append_sigs h2 hs2 h3
  | _ :: _, _, _, _ :: _, _, _, hlen, hs2, ⟨hd, tl⟩, h2 => by
    simpa only [List.cons_append] using ⟨hd, tableImpl_insert_mid (Nat.succ.inj hlen) hs2 tl h2⟩

public theorem fullLeafSpecs_sigs :
    fullLeafSpecs.map SpecEntry.sig = fullLeafFns.map Fn.sig := by
  have hbase : FullLeaf.fullLeafSpecs.map SpecEntry.sig =
      FullLeaf.fullLeafFns.map Fn.sig := FullLeaf.fullLeafSpecs_sigs
  simp only [FullLeaf.fullLeafSpecs, FullLeaf.fullLeafFns, List.map_append] at hbase
  obtain ⟨h1, h3⟩ := List.append_inj hbase (by
    simp only [List.length_map]; exact preProp_len.symm)
  have h2 : Spec.PropSearch.specs.map SpecEntry.sig = Src.PropSearch.fns.map Fn.sig :=
    Proofs.PropSearch.specs_sigs
  simp only [fullLeafSpecs, fullLeafFns, List.map_append, h1, h2, h3]

public theorem fullLeafSpecs_noExit :
    fullLeafSpecs.all SpecEntry.noExit = true := by
  have hbase : FullLeaf.fullLeafSpecs.all SpecEntry.noExit = true :=
    FullLeaf.fullLeafSpecs_noExit
  simp only [FullLeaf.fullLeafSpecs, List.all_append, Bool.and_eq_true] at hbase
  simp only [fullLeafSpecs, List.all_append, hbase.1, Proofs.PropSearch.specs_noExit, hbase.2,
    Bool.true_and]

public theorem fullLeafSpecs_nodup :
    (fullLeafSpecs.map SpecEntry.name).Nodup := by
  let M_names : LeanQbe.T.Module :=
    { fns := fullLeafFns.map fun f =>
        { name := f.name, as := [], rs := [], body := fun _ _ _ => .hlt }
      externs := [], exits := [] }
  have hnd : (M_names.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclicTrie (by t_kernel_rfl)
  have hmap : M_names.fns.map Fn.name = fullLeafFns.map Fn.name := by
    simp only [M_names, List.map_map]; rfl
  rw [names_eq_of_sigs_eq fullLeafSpecs_sigs, ← hmap]
  exact hnd

private theorem propSearchDeps_sat {Γ : Env} (hPre : Γ.Sat FullLeaf.prePropLeafSpecs) :
    Γ.Sat Proofs.PropSearch.deps := by
  dsimp only [FullLeaf.prePropLeafSpecs] at hPre
  rcases Env.Sat.append_iff.mp hPre with ⟨r1, _⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, _⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sTiers⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, _⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sBt⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, _⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sWatch⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, _⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sLimits⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨sFloat, _⟩
  intro e he
  simp only [Proofs.PropSearch.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sWatch _ (by simp [Spec.Watch.specs])
  · exact sFloat _ (by simp [Spec.Float64.specs])
  · exact sLimits _ (by simp [Spec.Limits.specs])
  · exact sLimits _ (by simp [Spec.Limits.specs])
  · exact sTiers _ (by simp [Spec.Tiers.specs])
  · exact sBt _ (by simp [Spec.Backtrack.specs])
  · exact sBt _ (by simp [Spec.Backtrack.specs])

private theorem propSearchBridgeDeps_sat {Γ : Env} (hProp : Γ.Sat Spec.PropSearch.specs) :
    Γ.Sat FullLeaf.propSearchBridgeDeps := by
  refine Env.Sat.append hProp ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) parse_searchPropagate_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) compact_flushTrail_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) reduce_searchPropagate_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) lucky_luckyPropagate_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) viv_propIgnore_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) viv_searchProp_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) backbone_bbSearchProp_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) backbone_bbFlushTrail_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) transitive_searchPropagate_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) dense_searchPropagate_le
  · exact Env.Sat.has_of_le hProp (by simp [Spec.PropSearch.specs]) walk_propBeyond_le

/-- Closed `TableImpl` over all `449` non-`Search` functions (`40` subsystems). -/
public theorem leafTableImpl (Γ : Env) (hLeaf : Γ.Sat fullLeafSpecs) :
    TableImpl Γ fullLeafFns fullLeafSpecs := by
  have hPre : Γ.Sat FullLeaf.prePropLeafSpecs := hLeaf.left.left
  have hProp : Γ.Sat Spec.PropSearch.specs := hLeaf.left.right
  have hPost : Γ.Sat FullLeaf.postPropLeafSpecs := hLeaf.right
  have hBase := FullLeaf.leafTableImpl Γ (hPre.append hPost) (propSearchBridgeDeps_sat hProp)
  have hPs := Proofs.PropSearch.cert Γ (propSearchDeps_sat hPre) hProp
  exact tableImpl_insert_mid preProp_len Proofs.PropSearch.specs_sigs hBase hPs

/-- Discharges all `Proofs.Search.deps` edges directly from `Γ.Sat fullLeafSpecs`. -/
public theorem leafSat_searchDeps {Γ : Env} (hLeaf : Γ.Sat fullLeafSpecs) :
    Γ.Sat Proofs.Search.deps := by
  have hBase : Γ.Sat FullLeaf.fullLeafSpecs := hLeaf.left.left.append hLeaf.right
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    Env.Sat.has (e := ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩)
      hLeaf.left.right (by simp [Spec.PropSearch.specs]) Spec.PropSearch.flushTrailSpec_xfree
  have hSearchProp : Γ.Has "kissat_search_propagate" Proofs.Search.searchPropagateSpec :=
    Env.Sat.has_of_le (b := true) hLeaf.left.right (by simp [Spec.PropSearch.specs])
      search_searchPropagate_le
  exact FullLeaf.leafSat_searchDeps hBase hFlush hSearchProp

/-! ## 2. Closed `454`-Function `ModuleOk` & Dual SAT+UNSAT Package -/

/-- Complete `454`-row specification table matching `Src.Full.kissatModule.fns` 1-to-1,
with dual SAT+UNSAT contracts (`Spec.Search.dualSpecs`) at the top level. -/
@[expose] public def fullSpecs : List SpecEntry :=
  fullLeafSpecs ++ Spec.Search.dualSpecs

/-- Canonical `454`-function host environment for `Src.Full.kissatModule`. -/
@[expose] public def fullEnv : Env :=
  Env.ofTable fullSpecs

public theorem fullSpecs_sigs :
    fullSpecs.map SpecEntry.sig = kissatModule.fns.map Fn.sig := by
  rw [kissatFns_split]
  simp only [fullSpecs, List.map_append, fullLeafSpecs_sigs, Proofs.Search.dualSpecs_sigs]

public theorem fullSpecs_names :
    fullSpecs.map SpecEntry.name = kissatModule.fns.map Fn.name :=
  names_eq_of_sigs_eq fullSpecs_sigs

public theorem kissatModule_checkAcyclicTrie : kissatModule.checkAcyclicTrie = true := by
  t_kernel_rfl

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (by simp), allFns_of_forall (fun _ hf => h _ (by simp [hf]))⟩

public theorem kissatModule_allWf : AllFns Fn.Wf kissatModule.fns :=
  allFns_of_forall kissatModule_wf

public theorem fullSpecs_nodup : (fullSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie kissatModule_checkAcyclicTrie fullSpecs_names

public theorem fullSpecs_noExit : ∀ e ∈ fullSpecs, e.noExit = true := by
  intro e he
  rcases List.mem_append.mp he with hL | hS
  · exact List.all_eq_true.mp fullLeafSpecs_noExit e hL
  · exact List.all_eq_true.mp Proofs.Search.dualSpecs_noExit e hS

public theorem fullEnv_noExit :
    ∀ f ∈ kissatModule.fns, ∀ args m Q X X',
      fullEnv f.name f.as f.rs args m Q X → fullEnv f.name f.as f.rs args m Q X' :=
  fun f _ args m Q X X' h =>
    Env.ofTable_noExit fullSpecs_noExit f.name f.as f.rs args m Q X X' h

/-- Combined `TableImpl` across all `41` `Src.*` modules (`454` functions). -/
public theorem fullTableImpl (Γ : Env) (hSat : Γ.Sat fullSpecs) :
    TableImpl Γ kissatModule.fns fullSpecs := by
  have hL : Γ.Sat fullLeafSpecs := hSat.left
  have hS : Γ.Sat Spec.Search.dualSpecs := hSat.right
  rw [kissatFns_split]
  exact TableImpl.append_sigs (leafTableImpl Γ hL) fullLeafSpecs_sigs
    (Proofs.Search.dualCert Γ (leafSat_searchDeps hL) hS)

/-- Closed `ModuleOk fullEnv Src.Full.kissatModule` (`454 / 454` functions, `0` `Proof.*`). -/
public theorem full_moduleOk : ModuleOk fullEnv kissatModule :=
  ModuleOk.ofCanonicalTrie kissatModule_checkAcyclicTrie kissatModule_allWf fullSpecs_names
    fullTableImpl

public theorem kissatModule_checkAcyclic : kissatModule.checkAcyclic = true :=
  moduleCheckAcyclic_of_moduleOk full_moduleOk

/-! ## 3. Entry Capability, `KissatDualPkg`, & `KissatUnsatPkg` -/

/-- Canonical `Fn` entry for `"kissat_solve_bytes"` in `Src.Search.fns`. -/
@[expose] public def fullSolveBytesFn : Fn :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], Src.Search.kissat_solve_bytes_body⟩

public theorem fullSolveBytesFn_mem : fullSolveBytesFn ∈ kissatModule.fns := by
  have hSearch : fullSolveBytesFn ∈ Src.Search.fns :=
    List.mem_of_getElem? (rfl : Src.Search.fns[4]? = some fullSolveBytesFn)
  rw [kissatModule_fns]
  unfold kissatFns
  exact List.mem_append_right _ hSearch

private theorem fullEnv_sat : fullEnv.Sat fullSpecs :=
  Env.Sat.ofTable fullSpecs_nodup (fun _ h => h)

/-- `fullEnv` satisfies `Solver.solveBytesDualSpec` at `"kissat_solve_bytes"`. -/
public theorem fullEnv_solve_bytes_dual_of {a : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : Solver.solveBytesDualSpec a m Q X) :
    fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  Spec.Search.has_kissat_solve_bytes_dual fullEnv_sat.right a m Q X h

/-- `fullEnv` satisfies `Solver.solveBytesSpec` at `"kissat_solve_bytes"`. -/
public theorem fullEnv_solve_bytes_of {a : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : Solver.solveBytesSpec a m Q X) :
    fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  fullEnv_solve_bytes_dual_of (Spec.solveBytesSpec_le_dual a m Q X h)

/-- Canonical dual SAT+UNSAT solver package for all `454` functions of `kissatModule`. -/
@[expose] public def kissatDualPkg : KissatDualPkg where
  mod := kissatModule
  inlPolicy := Src.InlPolicy.kissatInlPolicy
  entryFn := "kissat_solve_bytes"
  entryFn_fn := fullSolveBytesFn
  entryFn_sig := ⟨rfl, rfl, rfl⟩
  entry_mem := fullSolveBytesFn_mem
  env := fullEnv
  moduleOk := full_moduleOk
  noExit := fullEnv_noExit
  solve_intro := fun hcfit hwfit hm hreq => by
    refine fullEnv_solve_bytes_of ?_
    unfold Solver.solveBytesSpec
    refine Lib.FnContract.intro (_, _) _ ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
    rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hdom, h20, htr⟩ hm'
    exact hreq r m' hdom h20
      (fun mv nc i0 h1 h2 h3 h4 h5 h6 h7 => htr ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩) hm'
  solve_dual_intro := fun hcfit hwfit hm hreq => by
    refine fullEnv_solve_bytes_dual_of ?_
    unfold Solver.solveBytesDualSpec
    refine Lib.FnContract.intro (_, _) _ ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
    rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨⟨hdom, h20, htr⟩, h10⟩ hm'
    exact hreq r m' hdom h20 h10
      (fun mv nc i0 h1 h2 h3 h4 h5 h6 h7 => htr ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩) hm'

/-- Canonical UNSAT solver package projected from `kissatDualPkg`. -/
@[expose] public def kissatUnsatPkg : KissatUnsatPkg :=
  kissatDualPkg.toKissatUnsatPkg

/-- Dual SAT+UNSAT arch-free WP soundness for `kissat_solve_bytes` (`454` functions). -/
public theorem full_solve_bytes_dual_sound
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp fullEnv Src.Search.kissat_solve_bytes_body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) :=
  fid_solve_bytes_dual_sound_of_fn full_moduleOk fullSolveBytesFn_mem
    (fun _ _ _ _ h => fullEnv_solve_bytes_dual_of h) hcfit hwfit hm

/-- Backwards-compatible UNSAT arch-free WP soundness for `kissat_solve_bytes`. -/
public theorem full_solve_bytes_sound
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp fullEnv Src.Search.kissat_solve_bytes_body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) :=
  fid_solve_bytes_sound_of_fn full_moduleOk fullSolveBytesFn_mem
    (fun _ _ _ _ h => fullEnv_solve_bytes_of h) hcfit hwfit hm

/-! ## 4. CEC / HybLink Capability Projections -/

private theorem fullEnv_sat_internal : fullEnv.Sat Spec.Internal.fullSpecs :=
  fullEnv_sat.left.left.left.right

private theorem fullEnv_sat_kitten : fullEnv.Sat Spec.Kitten.allSpecs := by
  have hPost : fullEnv.Sat FullLeaf.postPropLeafSpecs := fullEnv_sat.left.right
  dsimp only [FullLeaf.postPropLeafSpecs] at hPost
  rcases Env.Sat.append_iff.mp hPost with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, _⟩
  exact (Env.Sat.append_iff.mp r2).2

private theorem internal_initWorkspace_le :
    Spec.Internal.kissatInitWorkspaceSpec.Le Spec.Internal.kissatInitWorkspaceFullSpec := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, hOk⟩
  refine ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, ?_⟩
  intro h0 ext0 a j rest m' hp hav3456 hext0 hsOk hm'
  have hh := hsOk.header_eq
  have hcur : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
  have haren : h0.arena_len = 0#64 := by rw [← hh]; rfl
  have hwlen : h0.wlen = 1#64 := by rw [← hh]; rfl
  have htrl : h0.trail_end = 0#64 := by rw [← hh]; rfl
  have hprop : h0.propagated = 0#64 := by rw [← hh]; rfl
  have hclvl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hfuel : h0.fuel = fuel := by rw [← hh]; rfl
  have hoom : h0.oom = 0#64 := by rw [← hh]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hprb : h0.probing = 0#64 := by rw [← hh]; rfl
  have htmp : h0.tmp_len = 0#64 := by rw [← hh]; rfl
  have hmclr : h0.min_clr_len = 0#64 := by rw [← hh]; rfl
  have hwOk : Spec.Internal.InitWorkspaceHdrOk h0 hp (avail.toNat - 2304)
      cnf_ptr cnfBytes j rest fuel :=
    { mv_lt := hsOk.mv_lt, max_vars_eq := hsOk.max_vars_eq, max_vars_lt := hsOk.max_vars_lt
      nc_lt := hsOk.nc_lt, arena_cap_lt := hsOk.arena_cap_lt, wcap_lt := hsOk.wcap_lt
      delayed_cap_lt := hsOk.delayed_cap_lt, red_cap_lt := hsOk.red_cap_lt
      extend_cap_lt := hsOk.extend_cap_lt, scratch_cap_lt := hsOk.scratch_cap_lt
      avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit, hsize := hsOk.hsize
      ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
      delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
      extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq
      cur_vars_le := by rw [hcur, hsOk.max_vars_eq]; omega
      arena_len_le := by rw [haren]; simp
      wlen_le := by rw [hwlen]; simpa using hsOk.wcap_pos
      trail_end_le := by rw [htrl]; simp, propagated_le := by rw [hprop]; simp
      tmp_len_le := by rw [htmp]; simp, min_clr_len_le := by rw [hmclr]; simp
      parse_ok := hsOk.parse_ok, j_le := hsOk.j_le, drop_eq := hsOk.drop_eq
      d_cur_eq := hsOk.d_cur_eq, cur_vars_eq := hcur, arena_len_eq := haren
      wlen_eq := hwlen, trail_end_eq := htrl, propagated_eq := hprop, cur_level_eq := hclvl
      fuel_eq := hfuel, oom_eq := hoom, incons_eq := hinc, probing_eq := hprb }
  have hg : Proofs.Internal.InitGeom h0 hp (avail.toNat - 2304) :=
    { mx_lt := hsOk.max_vars_lt, ac_lt := hsOk.arena_cap_lt, wc_lt := hsOk.wcap_lt
      dc_lt := hsOk.delayed_cap_lt, rc_lt := hsOk.red_cap_lt, ec_lt := hsOk.extend_cap_lt
      sc_lt := hsOk.scratch_cap_lt, avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit
      hsize := hsOk.hsize, ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
      delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
      extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq }
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
      region (hp + 1152#64) (avail.toNat - 3456) ⋆ R) m' := by
    rw [show avail.toNat - 3456 = avail.toNat - 2304 - 1152 by omega]
    exact sep_mono_mid (fun _ hx => Proofs.Internal.initStateArrsMem_to_region hg a hx) hm'
  exact hOk h0 ext0 j rest m' hav3456 hext0 hwOk hm_out

private theorem kitten_init_sep (H G S R1 R2 R3 R : Mem 64 → Prop) :
    (H ⋆ (R1 ⋆ G ⋆ R2 ⋆ S ⋆ R3) ⋆ R) = (H ⋆ G ⋆ S ⋆ (R1 ⋆ R2 ⋆ R3 ⋆ R)) := by
  ac_rfl

private theorem kitten_solve_sep (H G S R1 R2 R3 R : Mem 64 → Prop) :
    (H ⋆ (R1 ⋆ G ⋆ R2 ⋆ S ⋆ R3) ⋆ R) = (H ⋆ S ⋆ (R1 ⋆ G ⋆ R2 ⋆ R3 ⋆ R)) := by
  ac_rfl

private theorem kitten_init_le :
    Spec.Kitten.kittenInitSpec.Le Spec.Kitten.kittenInitFullSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, avail, maxV, gu, scr, R, hhdr, hnv_le, hgu, hscr, hhwm, hm, hQ⟩
  let R' : Mem 64 → Prop :=
    region (hp + 1152#64) (h.glue_used.toNat - (hp.toNat + 1152)) ⋆
    region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
    region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
      ((hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) ⋆ R
  have hm' : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) h.scratch_buf scr ⋆ R') m := by
    unfold Spec.Kitten.kittenWorkMem at hm
    rwa [kitten_init_sep] at hm
  refine ⟨h, gu, scr, R', hgu, hscr, hhdr.scratch_cap_lt, hhdr.scr_ge, hhdr.maxV_eq ▸ hnv_le,
    hhwm, hm', fun gu' scr' m' hpost hm1 => ?_⟩
  have hlive : ∀ P : (Nat → Bool) → Prop,
      Spec.Kitten.KittenLive P h hp avail maxV nv.toNat gu' scr' := fun P =>
    { hdrOk := hhdr, nv_le := hnv_le, gu_len := hpost.gu_len, scr_len := hpost.scr_len
      inv := hpost.inv P, trailSynced := hpost.sync, lvl_zero := hpost.lvl_eq
      nv_eq := by rw [hpost.nv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
      nassump_zero := hpost.nassump_eq, hwmClean := hpost.hwmClean }
  exact hQ gu' scr' m' hlive (by unfold Spec.Kitten.kittenWorkMem; rwa [kitten_init_sep])

private theorem kitten_addClause_le :
    Spec.Kitten.kittenAddClauseSpec.Le Spec.Kitten.kittenAddClauseFullSpec := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, avail, maxV, nv, P, gu, scr, xs, R, hlive, hsz_le, hsz_lt, hxs_lt, hent, hm, hQ⟩
  refine ⟨h, P, gu, scr, xs, R, hlive.hdrOk.scr_ge, hlive.hdrOk.scratch_cap_lt, hlive.gu_len,
    hlive.scr_len, hlive.inv, hlive.trailSynced, hlive.lvl_zero, hsz_le, hsz_lt, ?_, hent,
    hlive.hwmClean, hm, fun ok gu' scr' m' hpost hm1 => ?_⟩
  · rw [hlive.nv_eq]; intro i hi
    have hlt := hxs_lt i hi
    have hnv_b : nv < 2 ^ 32 := by
      have := hlive.nv_le; have := hlive.hdrOk.maxV_eq
      have := (Proofs.Kitten.kittenMaxVars_bounds hlive.hdrOk.scr_ge).2.1; omega
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_b]
  · have hlive' : Spec.Kitten.KittenLive P h hp avail maxV nv gu' scr' :=
      ⟨hlive.hdrOk, hlive.nv_le, hpost.gu_len, hpost.scr_len, hpost.inv, hpost.sync,
        hpost.lvl_zero, hpost.nv_eq.trans hlive.nv_eq,
        hpost.nassump_eq.trans hlive.nassump_zero, hpost.hwmClean⟩
    exact hQ ok gu' scr' m' hlive' hpost.false_eq hm1

private theorem kitten_solve_le :
    Spec.Kitten.kittenSolveSpec.Le Spec.Kitten.kittenSolveFullSpec := by
  rintro ⟨hp, _tick_lim, ⟨⟩⟩ m Q X ⟨h, avail, maxV, nv, P, gu, scr, R, hlive, hm, hQ⟩
  let Rwork : Mem 64 → Prop :=
    region (hp + 1152#64) (h.glue_used.toNat - (hp.toNat + 1152)) ⋆
    array (t := i32) h.glue_used gu ⋆
    region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
    region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
      ((hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) ⋆ R
  have hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Rwork) m := by
    unfold Spec.Kitten.kittenWorkMem at hm
    rwa [kitten_solve_sep] at hm
  refine ⟨P, h, scr, Rwork, ⟨hlive.hdrOk.scr_ge, hlive.hdrOk.scratch_cap_lt, hlive.scr_len,
    hlive.inv⟩, hm1, fun r fuel' scr' m' hpost hm' => ?_⟩
  have hm_out : (Eq ({ h with fuel := fuel' }.At hp) ⋆
      Spec.Kitten.kittenWorkMem { h with fuel := fuel' } hp avail gu scr' ⋆ R) m' := by
    unfold Spec.Kitten.kittenWorkMem
    rwa [kitten_solve_sep]
  refine hQ r fuel' scr' m' (Proofs.Kitten.kittenHdrOk_with_fuel hlive.hdrOk fuel')
    hpost.scr_len hpost.fuel_le hpost.res_dom ?_ ?_ hm_out
  · intro h20 β hP
    apply hpost.unsat_ok h20 β hP
    have hna0 : (Spec.Kitten.kittenStateOfScratch
        (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 :=
      hpost.nassump_eq.trans hlive.nassump_zero
    have heq_nil : Spec.Kitten.kittenAssumpLits (Spec.Kitten.kittenStateOfScratch
        (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr') = [] := by
      unfold Spec.Kitten.kittenAssumpLits; rw [hna0]; rfl
    rw [heq_nil]; simp [Ref.unitsCnf]
  · intro hinc
    exact hpost.incons_det ⟨hlive.lvl_zero, hinc⟩

public theorem fullEnv_has_kissat_init_workspace :
    fullEnv.Has "kissat_init_workspace" Spec.Internal.kissatInitWorkspaceSpec :=
  Env.Sat.has_of_le (b := true) fullEnv_sat_internal (by simp [Spec.Internal.fullSpecs])
    internal_initWorkspace_le

public theorem fullEnv_has_kitten_max_vars :
    fullEnv.Has "kitten_max_vars" Spec.Kitten.kittenMaxVarsSpec :=
  fullEnv_sat_kitten
    ⟨"kitten_max_vars", [i64], [i64], Spec.Kitten.kittenMaxVarsSpec, true⟩
    (by simp [Spec.Kitten.allSpecs])

public theorem fullEnv_has_kitten_init :
    fullEnv.Has "kitten_init" Spec.Kitten.kittenInitSpec :=
  Env.Sat.has_of_le (b := true) fullEnv_sat_kitten (by simp [Spec.Kitten.allSpecs])
    kitten_init_le

public theorem fullEnv_has_kitten_add_clause :
    fullEnv.Has "kitten_add_clause" Spec.Kitten.kittenAddClauseSpec :=
  Env.Sat.has_of_le (b := true) fullEnv_sat_kitten (by simp [Spec.Kitten.allSpecs])
    kitten_addClause_le

public theorem fullEnv_has_kitten_solve :
    fullEnv.Has "kitten_solve" Spec.Kitten.kittenSolveSpec :=
  Env.Sat.has_of_le (b := true) fullEnv_sat_kitten (by simp [Spec.Kitten.allSpecs])
    kitten_solve_le

end LeanQbe.T.Examples.Kissat.Proofs.Full
