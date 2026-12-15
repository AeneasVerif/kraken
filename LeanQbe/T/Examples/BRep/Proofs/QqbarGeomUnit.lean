/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QqbarGeom
public import LeanQbe.T.Examples.BRep.Spec.QqbarGeom
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomMath
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomWp
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomOpsWp
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomPredWp
import LeanQbe.T.Examples.BRep.Proofs.QqbarGeomSectorWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `349`-Fn `ModuleOk` & `QbeUnit` for Universal `Arb`-Filtered `Qqbar` Geometry
  (`BRep/Proofs/QqbarGeomUnit.lean`)

Composes all `23` `Γ`-parametric FrameCalc V2.10 WP proofs across
`QqbarGeom{Wp,OpsWp,PredWp,SectorWp}.lean` on top of the verified `326`-function FLINT
`flintQqbarRootsMod`, yielding:
* `brepQqbarGeomSegCert`: `23`-row `SegCert` against `flintArfOomSpecs ++ flintArbFullSpecs ++
  flintAcbFullSpecs ++ flintFmpzPolyFullSpecs ++ flintQqbarFullSpecs`.
* `brepQqbarGeomMod_ok : ModuleOk brepQqbarGeomModEnv brepQqbarGeomMod`: closed, self-contained
  **`349`-function** (`326` `flintQqbarRootsMod` + `23` `brepQqbarGeom_fns`; `0` externs, `0` exits,
  strictly acyclic via `Module.checkAcyclicTrie`, `<= std3`, `0` `sorry`, `100%` `#assert_std3`).
* `brepQqbarGeomUnit : QbeUnit`: arch-free verified verification unit for universal arbitrary-degree
  real algebraic coordinates, exact `orient2d`/`orient3d`, and zero-`atan2` curvature-jet knife-edge
  sector ordering.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Src.QqbarGeom
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Private `ModuleOk` Lifting & `qqbar_cmp_re` Lookup Helpers -/

private theorem qg_ofTable_le_of_sat {Γ : Env} :
    ∀ {tbl : List SpecEntry}, Γ.Sat tbl →
      ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, he⟩ | ⟨_, hrest⟩
    · exact hSat e (List.mem_cons_self ..) xs m Q X he
    · exact qg_ofTable_le_of_sat (fun e' he' => hSat e' (List.mem_cons_of_mem _ he'))
        f as bs xs m Q X hrest

private theorem qg_tableImpl_of_moduleOk_aux {Γ : Env} {tblAll : List SpecEntry} {M : Module}
    (hOk : ModuleOk (Env.ofTable tblAll) M)
    (hndTbl : (tblAll.map SpecEntry.name).Nodup)
    (hLe : ∀ g as bs xs m Q X, Env.ofTable tblAll g as bs xs m Q X → Γ g as bs xs m Q X) :
    ∀ (pre fs : List Fn) (es : List SpecEntry),
      M.fns = pre ++ fs →
      (∀ e ∈ es, e ∈ tblAll) →
      es.map SpecEntry.sig = fs.map Fn.sig →
      TableImpl Γ fs es
  | _, [], [], _, _, _ => trivial
  | _, _ :: _, [], _, _, hsigs => by simp at hsigs
  | _, [], _ :: _, _, _, hsigs => by simp at hsigs
  | pre, fn :: fs, e :: es, hsplit, hsub, hsigs => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hsigs
    rcases hsigs with ⟨⟨hnm, has, hrs⟩, hsigs'⟩
    have hMem : e ∈ tblAll := hsub e (List.mem_cons_self ..)
    have hFnOk := hOk.fnsOk pre fn fs hsplit
    refine ⟨⟨⟨hnm, has, hrs⟩, fun xs m Q X hs => ?_⟩,
      qg_tableImpl_of_moduleOk_aux hOk hndTbl hLe (pre ++ [fn]) fs es
        (by simpa [List.append_assoc] using hsplit)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hsigs'⟩
    cases e with
    | mk enm eas ers espec eno =>
      dsimp only at hnm has hrs hs ⊢
      subst hnm; subst has; subst hrs
      have hOf : Env.ofTable tblAll fn.name fn.as fn.rs xs m Q X :=
        Env.ofTable_of_mem hMem hndTbl hs
      exact wp_env_mono hLe (fn.body Val Cont xs) m (hFnOk.2.2 xs m Q X hOf)

private theorem qg_segCert_of_moduleOk {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hOk : ModuleOk (Env.ofTable tbl) M) :
    SegCert [] M.fns tbl := by
  intro Γ _ hOwn
  have hndFns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  have hndTbl : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsigs]; exact hndFns
  exact qg_tableImpl_of_moduleOk_aux hOk hndTbl (qg_ofTable_le_of_sat hOwn)
    [] M.fns tbl rfl (fun _ h => h) hsigs

private theorem qg_has_qqbar_cmp_re {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_cmp_re" qqbarCmpReFullSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"qqbar_cmp_re", [i64, i64, i64], [i64], qqbarCmpReFullSpec, false⟩)
    h (by simp [flintQqbarFullSpecs]) rfl

private theorem qg_has_own {Γ : Env} (hOwn : Γ.Sat brepQqbarGeomSpecs)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hmem : (⟨nm, as, rs, S, false⟩ : SpecEntry) ∈ brepQqbarGeomSpecs) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hOwn hmem rfl

/-! ## 2. `23`-Fn Segment Certificate (`brepQqbarGeomSegCert`) -/

/-- All `23` `brepQqbarGeom_fns` are structurally well-formed. -/
public theorem brepQqbarGeom_allFns_wf : AllFns Fn.Wf brepQqbarGeom_fns := by
  simp only [AllFns, brepQqbarGeom_fns]
  exact ⟨brep_arb_sgn_filter_wf, brep_arb_det2_wf, brep_arb_dot3_wf, brep_arb_det3_wf,
    brep_arb_vec3_sub_wf, brep_qqbar_vec3_init_wf, brep_qqbar_cmp_re_cert_wf, brep_qqbar_sgn_wf,
    brep_qqbar_eq_re_wf, brep_qqbar_vec2_eq_wf, brep_qqbar_vec3_eq_wf, brep_qqbar_dot2d_wf,
    brep_qqbar_dot3d_wf, brep_qqbar_det2_wf, brep_qqbar_cross3d_wf, brep_qqbar_vec3_sub_wf,
    brep_qqbar_cross2d_sgn_wf, brep_qqbar_orient2d_wf, brep_qqbar_det3_sgn_wf,
    brep_qqbar_orient3d_wf, brep_qqbar_halfplane_wf, brep_qqbar_radial_cmp_wf,
    brep_qqbar_sector_jet_cmp_wf, trivial⟩

/-- Exact 1-to-1 signature alignment between `brepQqbarGeomSpecs` and `brepQqbarGeom_fns`. -/
public theorem brepQqbarGeomSpecs_sigs :
    brepQqbarGeomSpecs.map SpecEntry.sig = brepQqbarGeom_fns.map Fn.sig := rfl

/-- `Γ`-parametric `23`-function segment certificate for `BRep/Src/QqbarGeom.lean`. -/
public theorem brepQqbarGeomSegCert :
    SegCert
      (flintArfOomSpecs ++ flintArbFullSpecs ++ flintAcbFullSpecs ++
       flintFmpzPolyFullSpecs ++ flintQqbarFullSpecs)
      brepQqbarGeom_fns brepQqbarGeomSpecs := by
  intro Γ hDeps hOwn
  have hArf : Γ.Sat flintArfOomSpecs := fun e he => hDeps e (by simp [he])
  have hArb : Γ.Sat flintArbFullSpecs := fun e he => hDeps e (by simp [he])
  have hAcb : Γ.Sat flintAcbFullSpecs := fun e he => hDeps e (by simp [he])
  have hZp : Γ.Sat flintFmpzPolyFullSpecs := fun e he => hDeps e (by simp [he])
  have hQq : Γ.Sat flintQqbarFullSpecs := fun e he => hDeps e (by simp [he])
  have hArbAlloc := has_arb_ctx_alloc hArf
  have hArbPos := has_arb_is_positive hArb
  have hArbNeg := has_arb_is_negative hArb
  have hArbZero := has_arb_is_zero hArb
  have hArbAdd := has_arb_add hArb
  have hArbSub := has_arb_sub hArb
  have hArbMul := has_arb_mul hArb
  have hArbOv := has_arb_overlaps hArb
  have hArbLt := has_arb_lt hArb
  have hArbGt := has_arb_gt hArb
  have hAcbSet := has_acb_set_disj hAcb
  have hArenaAlloc := has_fmpz_poly_arena_alloc hZp
  have hQbInit := has_qqbar_init hQq
  have hQbZero := has_qqbar_zero hQq
  have hQbIsZero := has_qqbar_is_zero hQq
  have hQbEq := has_qqbar_equal hQq
  have hQbCmpRe := qg_has_qqbar_cmp_re hQq
  have hQbPartEq := has_qqbar_part_equal_exact hQq
  have hQbAdd := has_qqbar_add hQq
  have hQbSub := has_qqbar_sub hQq
  have hQbMul := has_qqbar_mul hQq
  have hQbCommit := has_qqbar_poly_commit hQq
  have hSgnFilt : Γ.Has "brep_arb_sgn_filter" brepArbSgnFilterSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hArbDet2 : Γ.Has "brep_arb_det2" brepArbDet2Spec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hArbDot3 : Γ.Has "brep_arb_dot3" brepArbDot3Spec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hArbDet3 : Γ.Has "brep_arb_det3" brepArbDet3Spec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hArbSub3 : Γ.Has "brep_arb_vec3_sub" brepArbVec3SubSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hVec3Init : Γ.Has "brep_qqbar_vec3_init" brepQqbarVec3InitSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hCmpCert : Γ.Has "brep_qqbar_cmp_re_cert" brepQqbarCmpReCertSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hSgn : Γ.Has "brep_qqbar_sgn" brepQqbarSgnSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hEqRe : Γ.Has "brep_qqbar_eq_re" brepQqbarEqReSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hDot3d : Γ.Has "brep_qqbar_dot3d" brepQqbarDot3dSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hDet2 : Γ.Has "brep_qqbar_det2" brepQqbarDet2Spec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hCross3d : Γ.Has "brep_qqbar_cross3d" brepQqbarCross3dSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hVec3Sub : Γ.Has "brep_qqbar_vec3_sub" brepQqbarVec3SubSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hCross2d : Γ.Has "brep_qqbar_cross2d_sgn" brepQqbarCross2dSgnSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hDet3Sgn : Γ.Has "brep_qqbar_det3_sgn" brepQqbarDet3SgnSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hHalf : Γ.Has "brep_qqbar_halfplane" brepQqbarHalfplaneSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  have hRad : Γ.Has "brep_qqbar_radial_cmp" brepQqbarRadialCmpSpec :=
    qg_has_own hOwn (by simp [brepQqbarGeomSpecs])
  simp only [TableImpl, brepQqbarGeom_fns, brepQqbarGeomSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_arb_sgn_filter_wp Γ hArbPos hArbNeg hArbZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_arb_det2_wp Γ hArbAlloc hArbMul hArbSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_arb_dot3_wp Γ hArbAlloc hArbMul hArbAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_arb_det3_wp Γ hArbAlloc hArbDet2 hArbDot3⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_arb_vec3_sub_wp Γ hArbSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_vec3_init_wp Γ hQbInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_cmp_re_cert_wp Γ hArbLt hArbGt hQbEq hQbCmpRe hQbPartEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_sgn_wp Γ hSgnFilt hQbIsZero hArenaAlloc hQbInit hQbZero
      hCmpCert⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_eq_re_wp Γ hArbOv hQbEq hQbCmpRe hQbPartEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_vec2_eq_wp Γ hArbOv hEqRe⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_vec3_eq_wp Γ hArbOv hEqRe⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_dot2d_wp Γ hArenaAlloc hQbInit hQbMul hQbAdd hAcbSet hQbCommit⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_dot3d_wp Γ hArenaAlloc hQbInit hQbMul hQbAdd hAcbSet hQbCommit⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_det2_wp Γ hArenaAlloc hQbInit hQbMul hQbSub hAcbSet hQbCommit⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_cross3d_wp Γ hDet2⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_vec3_sub_wp Γ hQbSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_cross2d_sgn_wp Γ hArbAlloc hArbDet2 hSgnFilt hArenaAlloc
      hQbInit hQbMul hCmpCert⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_orient2d_wp Γ hArbAlloc hArbSub hArbDet2 hSgnFilt hArenaAlloc
      hQbInit hQbSub hCross2d⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_det3_sgn_wp Γ hArbAlloc hArbDet2 hArbDot3 hSgnFilt hArenaAlloc
      hVec3Init hQbInit hCross3d hDot3d hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_orient3d_wp Γ hArbAlloc hArbSub3 hArbDet3 hSgnFilt hArenaAlloc
      hVec3Init hVec3Sub hDet3Sgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_halfplane_wp Γ hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_radial_cmp_wp Γ hHalf hCross2d⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qqbar_sector_jet_cmp_wp Γ hRad hCmpCert⟩,
    trivial⟩

/-! ## 3. Closed `349`-Fn `ModuleOk` & `QbeUnit` (`326` FLINT + `23` `QqbarGeom`) -/

/-- Closed self-contained `349`-function QBE `Module` (`326` `flintQqbarRootsMod` + `23`
`brepQqbarGeom_fns`; `0` externs, `0` exits, strictly acyclic). -/
@[expose] public def brepQqbarGeomMod : Module :=
  { fns := flintQqbarRootsMod.fns ++ brepQqbarGeom_fns, externs := [], exits := [] }

/-- Closed `349`-row specification table for `brepQqbarGeomMod`. -/
@[expose] public def brepQqbarGeomModSpecs : List SpecEntry :=
  flintQqbarRootsModSpecs ++ brepQqbarGeomSpecs

/-- Closed `349`-function specification environment for `brepQqbarGeomMod`. -/
@[expose] public def brepQqbarGeomModEnv : Env :=
  Env.ofTable brepQqbarGeomModSpecs

public theorem brepQqbarGeomMod_len : brepQqbarGeomMod.fns.length = 349 := by
  decide +kernel

public theorem brepQqbarGeomMod_checkAcyclicTrie :
    brepQqbarGeomMod.checkAcyclicTrie = true := by
  decide +kernel

public theorem brepQqbarGeomMod_allFns_wf : AllFns Fn.Wf brepQqbarGeomMod.fns :=
  AllFns.append flintQqbarRootsMod_allFns_wf brepQqbarGeom_allFns_wf

public theorem brepQqbarGeomMod_sigs :
    brepQqbarGeomModSpecs.map SpecEntry.sig = brepQqbarGeomMod.fns.map Fn.sig := by
  simp only [brepQqbarGeomModSpecs, brepQqbarGeomMod, List.map_append,
    flintQqbarRootsMod_sigs, brepQqbarGeomSpecs_sigs]

private theorem sat_qgDeps_of_qqbarRoots {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
    Γ.Sat (flintArfOomSpecs ++ flintArbFullSpecs ++ flintAcbFullSpecs ++
      flintFmpzPolyFullSpecs ++ flintQqbarFullSpecs) := by
  have hPreQr := h.left
  have hPreQp := hPreQr.left
  have hPreQb := hPreQp.left; have hQb := hPreQp.right
  have hPreZp := hPreQb.left; have hZp := hPreQb.right
  have hPreAcb := hPreZp.left; have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left; have hArb := hPreAcb.right
  have hArf := hPreArb.right
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  exact (((hArf.append hArb).append hAcb).append hZpFull).append hQbFull

/-- Unconditional closed **`349`-function** `ModuleOk` for Universal `Arb`-Filtered `Qqbar`
Geometry + Knife-Edge Curvature-Jet Sector Ordering (`326` `flintQqbarRootsMod` + `23`
`brepQqbarGeom_fns`; `0` externs, `0` exits, strictly acyclic, `<= std3`, `0` `sorry`). -/
public theorem brepQqbarGeomMod_ok :
    ModuleOk brepQqbarGeomModEnv brepQqbarGeomMod := by
  refine ModuleOk.ofCanonicalTrie brepQqbarGeomMod_checkAcyclicTrie
    brepQqbarGeomMod_allFns_wf (names_eq_of_sigs_eq brepQqbarGeomMod_sigs)
    (fun Γ hSat => ?_)
  have hQr : Γ.Sat flintQqbarRootsModSpecs := hSat.left
  have hQg : Γ.Sat brepQqbarGeomSpecs := hSat.right
  have hBase := qg_segCert_of_moduleOk flintQqbarRootsMod_sigs flintQqbarRootsMod_ok
    Γ (Env.Sat.nil Γ) hQr
  have hGeom := brepQqbarGeomSegCert Γ (sat_qgDeps_of_qqbarRoots hQr) hQg
  exact TableImpl.append_sigs hBase flintQqbarRootsMod_sigs hGeom

/-- Unconditional verified arch-free `QbeUnit` for Universal `Arb`-Filtered `Qqbar` Geometry
(`349` functions). -/
@[expose] public def brepQqbarGeomUnit : QbeUnit :=
  ⟨brepQqbarGeomMod, brepQqbarGeomModEnv, brepQqbarGeomMod_ok⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/

#assert_std3 brepQqbarGeom_allFns_wf
#assert_std3 brepQqbarGeomSpecs_sigs
#assert_std3 brepQqbarGeomSegCert
#assert_std3 brepQqbarGeomMod
#assert_std3 brepQqbarGeomModSpecs
#assert_std3 brepQqbarGeomModEnv
#assert_std3 brepQqbarGeomMod_len
#assert_std3 brepQqbarGeomMod_checkAcyclicTrie
#assert_std3 brepQqbarGeomMod_allFns_wf
#assert_std3 brepQqbarGeomMod_sigs
#assert_std3 brepQqbarGeomMod_ok
#assert_std3 brepQqbarGeomUnit

end LeanQbe.T.Examples.BRep.Proofs
