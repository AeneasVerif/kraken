/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.Search
public import LeanQbe.T.Examples.Vibesat.Spec.Search
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Search
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_simplify
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_search
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_preprocess_m6
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes_wasm
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes

/-!
# Canonical Upward-Only Certificate Hub for `Vibesat.Src.Search` (`Vibesat.Proofs.Search`)

Assembles `SegCert deps Vibesat.Src.Search.fns Vibesat.Spec.Search.specs` by reusing
`Kissat.Proofs.Search.{kissat_simplify_wp, kissat_search_wp}` directly via `renameCallExpr`
(eliminating `vibesat_simplify_m6.lean`, `vibesat_search_m6.lean`, and `Proofs/Lib/Rename.lean`)
alongside `vibesat_preprocess_m6_wp`, `vibesat_solve_bytes_wasm_wp`, and `vibesat_solve_bytes_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

/-- Combined upstream dependency table for `Vibesat.Src.Search`: Kissat's `24` `Search.deps` plus
`kissat_fixed_bytes`, `vibesat_xorgauss_wasm`, and `vibesat_card_refute`. -/
@[expose] public def deps : List SpecEntry :=
  Kissat.Proofs.Search.deps ++
    [ ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
    , ⟨"vibesat_xorgauss_wasm", [i64, i64], [i64], vibesatXorgaussWasmSpec, true⟩
    , ⟨"vibesat_card_refute", [i64], [i64], vibesatCardRefuteSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Search.specs.map SpecEntry.sig = Vibesat.Src.Search.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.Search.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit : Spec.Search.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Search.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Search.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · unfold vibesatPreprocessSpec; xfree
  · exact Kissat.Spec.Search.simplifySpec_xfree
  · exact Kissat.Spec.Search.searchSpec_xfree
  · unfold vibesatSolveBytesWasmSpec; xfree
  · unfold Solver.solveBytesDualSpec Kissat.Spec.Lib.FnContract.toSpec; xfree

private theorem own_has {Γ : Env} (hOwn : Γ.Sat Spec.Search.specs) (i : Nat)
    {e : SpecEntry} (he : Spec.Search.specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

private def renameEnv (Γ : Env) (oldSym newSym : Sym) : Env :=
  fun f as rs xs m Q X => Γ (if symEq f oldSym then newSym else f) as rs xs m Q X

mutual
private theorem wp_renameCall {Γ : Env} {oldSym newSym : Sym} {rs : List Ty}
    (e : Expr Val Cont rs) {Q : Post rs} {X : XPost} {m : Mem 64} :
    wp (renameEnv Γ oldSym newSym) Q X e m ↔ wp Γ Q X (renameCallExpr oldSym newSym e) m := by
  cases e with
  | ret _ | hlt | roAddr _ _ | fnAddr _ _ | callInd _ _ _ | jump _ _ | exit _ _ => exact Iff.rfl
  | let_ _ k =>
      exact ⟨fun h => Op.wp_mono (fun r hr => (wp_renameCall (k r)).1 hr) h,
        fun h => Op.wp_mono (fun r hr => (wp_renameCall (k r)).2 hr) h⟩
  | load _ _ k =>
      exact ⟨fun ⟨v, hv, hk⟩ => ⟨v, hv, (wp_renameCall (k v)).1 hk⟩,
        fun ⟨v, hv, hk⟩ => ⟨v, hv, (wp_renameCall (k v)).2 hk⟩⟩
  | store _ _ k =>
      exact ⟨fun ⟨hs, hk⟩ => ⟨hs, (wp_renameCall k).1 hk⟩,
        fun ⟨hs, hk⟩ => ⟨hs, (wp_renameCall k).2 hk⟩⟩
  | jnz _ t e =>
      exact ⟨fun ⟨ht, he⟩ => ⟨fun hc => (wp_renameCall t).1 (ht hc),
          fun hc => (wp_renameCall e).1 (he hc)⟩,
        fun ⟨ht, he⟩ => ⟨fun hc => (wp_renameCall t).2 (ht hc),
          fun hc => (wp_renameCall e).2 (he hc)⟩⟩
  | call _ _ k _ =>
      exact ⟨fun ⟨P, E, hc, hP, hE⟩ =>
          ⟨P, E, hc, fun r m' hp => (wp_renameCall (k r)).1 (hP r m' hp), hE⟩,
        fun ⟨P, E, hc, hP, hE⟩ =>
          ⟨P, E, hc, fun r m' hp => (wp_renameCall (k r)).2 (hP r m' hp), hE⟩⟩
  | callTable tbl _ _ k =>
      constructor
      · rintro ⟨f, hf, P, E, hc, hP, hE⟩
        refine ⟨if symEq f oldSym then newSym else f, ?_, P, E, hc,
          fun r m' hp => (wp_renameCall (k r)).1 (hP r m' hp), hE⟩
        simp only [List.getElem?_map, hf, Option.map_some]
      · rintro ⟨f', hf', P, E, hc, hP, hE⟩
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hf'
        rcases hf' with ⟨f, hf, rfl⟩
        exact ⟨f, hf, P, E, hc, fun r m' hp => (wp_renameCall (k r)).2 (hP r m' hp), hE⟩
  | stackalloc _ _ body k =>
      exact ⟨fun ⟨hok, hall⟩ => ⟨hok, fun p bs hal hlen m_all hm done hdone =>
          (wp_renameCall (body p done)).1 (hall p bs hal hlen m_all hm done
            fun res m_out ⟨m', hm', hwp⟩ =>
              hdone res m_out ⟨m', hm', (wp_renameCall (k res)).1 hwp⟩)⟩,
        fun ⟨hok, hall⟩ => ⟨hok, fun p bs hal hlen m_all hm done hdone =>
          (wp_renameCall (body p done)).2 (hall p bs hal hlen m_all hm done
            fun res m_out ⟨m', hm', hwp⟩ =>
              hdone res m_out ⟨m', hm', (wp_renameCall (k res)).2 hwp⟩)⟩⟩
  | group bodies k =>
      exact ⟨fun h Js hCl =>
          (wp_renameCall (k Js)).1 (h Js ((closed_renameBlocks (bodies Js)).2 hCl)),
        fun h Js hCl =>
          (wp_renameCall (k Js)).2 (h Js ((closed_renameBlocks (bodies Js)).1 hCl))⟩
termination_by structural e

private theorem closed_renameBlocks {Γ : Env} {oldSym newSym : Sym} {rs : List Ty}
    {bss : List (List Ty)} (bs : Blocks Val Cont rs bss)
    {Q : Post rs} {X : XPost} {Js : Tup Cont bss} :
    Closed (renameEnv Γ oldSym newSym) Q X bs Js ↔
      Closed Γ Q X (renameCallBlocks oldSym newSym bs) Js := by
  cases bs with
  | nil => exact Iff.rfl
  | cons b bs =>
      rcases Js with ⟨_, _⟩
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun xs m hm => h1 xs m ((wp_renameCall (b xs)).2 hm),
          (closed_renameBlocks bs).1 h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun xs m hm => h1 xs m ((wp_renameCall (b xs)).1 hm),
          (closed_renameBlocks bs).2 h2⟩⟩
termination_by structural bs
end

private theorem has_rename_ne {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : symEq f "kissat_simplify" = false) (h : Γ.Has f S) :
    (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has f S := by
  intro xs m Q X hs
  dsimp only [renameEnv]
  rw [hne]
  exact h xs m Q X hs

private theorem has_rename_simp {Γ : Env} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has "vibesat_simplify_m6" S) :
    (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has "kissat_simplify" S :=
  fun xs m Q X hs => h xs m Q X hs

/-- Top-level segmented dual SAT+UNSAT soundness certificate for `Vibesat.Src.Search` (`5` fns). -/
public theorem cert : SegCert deps Vibesat.Src.Search.fns Spec.Search.specs := by
  intro Γ hDeps hOwn
  have hK := hDeps.left
  have hKR := hK.right
  have hTail := hDeps.right
  have hLucky := Kissat.Spec.Lucky.has_kissat_lucky hK.left.left.left.left
  have hCompact := Kissat.Spec.Compact.has_kissat_compact hK.left.left.left.right
  have hExtend := Kissat.Spec.Extend.has_kissat_extend hK.left.left.right
  have hCheck := Kissat.Spec.Dimacs.has_kissat_check_model hK.left.right
  have hParseHdr := Kissat.Spec.Dimacs.has_kissat_parse_header hK.left.right
  have hAnalyze := SpecTable.has_at hKR 0 rfl Kissat.Spec.Analyze.analyzeSpec_xfree
  have hReduce := SpecTable.has_at hKR 1 rfl Kissat.Spec.Reduce.reduceSpec_xfree
  have hFlush := SpecTable.has_at hKR 2 rfl Kissat.Spec.PropSearch.flushTrailSpec_xfree
  have hHasElim := SpecTable.has_at hKR 3 rfl Kissat.Spec.Eliminate.hasElimCandidatesSpec_xfree
  have hProp := SpecTable.has_at hKR 4 rfl (by unfold searchPropagateSpec; xfree)
  have hSparse := SpecTable.has_at hKR 5 rfl (by unfold sparseCollectSpec; xfree)
  have hScale := SpecTable.has_at hKR 6 rfl (by unfold scaleDeltaProbeSpec; xfree)
  have hProbe := SpecTable.has_at hKR 7 rfl (by unfold probeSpec; xfree)
  have hBack := SpecTable.has_at hKR 8 rfl (by unfold backtrackSpec; xfree)
  have hElim := SpecTable.has_at hKR 9 rfl (by unfold eliminateSpec; xfree)
  have hClassify := SpecTable.has_at hKR 10 rfl (by unfold m6ScalarUpdateSpec; xfree)
  have hSetWm := SpecTable.has_at hKR 11 rfl (by unfold m6ScalarUpdateSpec; xfree)
  have hSwitch := SpecTable.has_at hKR 12 rfl (by unfold searchM6ScalarSpecWith; xfree)
  have hRestarting := SpecTable.has_at hKR 13 rfl (by unfold restartingSpec; xfree)
  have hRestart := SpecTable.has_at hKR 14 rfl (by unfold restartSpec; xfree)
  have hReorder := SpecTable.has_at hKR 15 rfl (by unfold reorderSpec; xfree)
  have hRephase := SpecTable.has_at hKR 16 rfl (by unfold rephaseSpec; xfree)
  have hDec := SpecTable.has_at hKR 17 rfl (by unfold decideSpec; xfree)
  have hInit := SpecTable.has_at hKR 18 rfl (by unfold initWorkspaceSpec; xfree)
  have hParseBody := SpecTable.has_at hKR 19 rfl (by unfold parseDimacsBodySpec; xfree)
  have hFixed := SpecTable.has_at hTail 0 rfl kissatFixedBytesSpec_xfree
  have hXg := SpecTable.has_at hTail 1 rfl
    (Spec.XorGaussWasm.specs_xfree _ (List.mem_of_getElem? (i := 17) rfl))
  have hCard := SpecTable.has_at hTail 2 rfl (by unfold vibesatCardRefuteSpec; xfree)
  have hPrep := own_has hOwn 0 rfl
  have hSimp := own_has hOwn 1 rfl
  have hSearch := own_has hOwn 2 rfl
  have hWasm := own_has hOwn 3 rfl
  simp only [Vibesat.Src.Search.fns, Vibesat.Src.Search.search_fns, Spec.Search.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      vibesat_preprocess_m6_wp Γ hLucky hProp hSparse hCompact hXg hCard hScale hProbe⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_simplify_wp Γ hBack hProbe hHasElim hElim⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X hs => (wp_renameCall _).1 ?_⟩
    exact kissat_search_wp (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6")
      (has_rename_ne rfl hFlush) (has_rename_ne rfl hLucky) (has_rename_ne rfl hClassify)
      (has_rename_ne rfl hSetWm) (has_rename_ne rfl hProp) (has_rename_ne rfl hAnalyze)
      (has_rename_ne rfl hReduce) (has_rename_ne rfl hSwitch) (has_rename_ne rfl hRestarting)
      (has_rename_ne rfl hRestart) (has_rename_ne rfl hReorder) (has_rename_ne rfl hRephase)
      (has_rename_ne rfl hHasElim) (has_rename_simp hSimp) (has_rename_ne rfl hDec)
      xs m Q X hs
  · exact ⟨⟨rfl, rfl, rfl⟩,
      vibesat_solve_bytes_wasm_wp Γ hInit hParseBody hPrep hSearch hExtend hCheck⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, vibesat_solve_bytes_wp Γ hParseHdr hFixed hWasm⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Search
