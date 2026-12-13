/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.FullModule
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Examples.BRep.Spec.PoolTransfer
public import LeanQbe.T.Examples.BRep.Spec.NumField
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Spec.PointInFace
public import LeanQbe.T.Examples.BRep.Spec.QuadricSurf
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.UvArrange
public import LeanQbe.T.Examples.BRep.Spec.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.TopoName
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Examples.Flint.Proofs.CalciumUnit
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.Tier0Module
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferMpolyWp
import LeanQbe.T.Examples.BRep.Proofs.NumFieldWp
import LeanQbe.T.Examples.BRep.Proofs.CertCheckWp
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2MapsWp
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2Unit
import LeanQbe.T.Examples.BRep.Proofs.PointInFaceWp
import LeanQbe.T.Examples.BRep.Proofs.QuadricSurfWp
import LeanQbe.T.Examples.BRep.Proofs.BivPolyAlgWp
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeWp
import LeanQbe.T.Examples.BRep.Proofs.ShellExportWp
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
import LeanQbe.T.Examples.Flint.Proofs.CaModule
import LeanQbe.T.Examples.Flint.Proofs.GroebnerModule
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Full B-Rep (`404` & `580` Fns)
  (`BRep/Proofs/FullUnit.lean`)

Composes ALL `11` verified B-Rep Extended C0 modules (`78` distinct functions: `Tier0` `18` +
`PoolTransfer` `10` + `NumField` `8` + `CertCheck` `3` + `CertCheckV2` `5` + `PointInFace` `3` +
`QuadricSurf` `4` + `BivPoly` `12` + `UvArrange` `8` + `ShellExport` `3` + `TopoName` `4`) into:

1. `brep78SegCert`: reusable `Γ`-parametric segment certificate for all `78` B-Rep functions over
   `brep78DepSpecs` (`fmpqMatBigNumOomSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
   flintArbFullSpecs ++ flintAcbFullSpecs ++ flintQqbarFullSpecs`).
2. `brepSubsetAMod_ok` & `brepSubsetAUnit : QbeUnit` (**`404` functions** = `326`
   `flintQqbarRootsMod` + `78` B-Rep; `0` externs, `0` exits, strictly acyclic via
   `Module.checkAcyclicTrie`, `<= std3`, `0 sorry`).
3. `brepFullMod_ok` & `brepFullUnit : QbeUnit` (**`580` functions** = `491` `flintCalciumModule` +
   `11` `flintGroebner_fns` + `78` B-Rep; `0` externs, `0` exits, strictly acyclic via
   `Module.checkAcyclicTrie`, `<= std3`, `0 sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.CalciumModule
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Src.PoolTransfer
open LeanQbe.T.Examples.BRep.Src.NumField
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.PointInFace
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Src.UvArrange
open LeanQbe.T.Examples.BRep.Src.ShellExport
open LeanQbe.T.Examples.BRep.Src.TopoName
open LeanQbe.T.Examples.BRep.Src.FullModule
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Exposed Specification Tables & Environments -/

/-- Unified FLINT dependency specification table required by all `11` B-Rep modules (`78` fns). -/
@[expose] public def brep78DepSpecs : List SpecEntry :=
  fmpqMatBigNumOomSpecs ++
  flintFmpzPolyFullSpecs ++
  flintFmpqPolyFullSpecs ++
  flintArbFullSpecs ++
  flintAcbFullSpecs ++
  flintQqbarFullSpecs

/-- Complete `78`-row specification table for all `11` B-Rep modules in `brep78_fns` order. -/
@[expose] public def brep78Specs : List SpecEntry :=
  brepTier0Specs ++
  brepPoolTransferSpecs ++
  brepNumFieldSpecs ++
  brepCertCheckSpecs ++
  brepCertCheckV2Specs ++
  brepPointInFaceSpecs ++
  brepQuadricSurfSpecs ++
  brepBivPolySpecs ++
  brepUvArrangeSpecs ++
  brepShellExportSpecs ++
  brepTopoNameSpecs

/-- Complete `404`-row specification table for `brepSubsetAMod` (`326` `flintQqbarRootsMod` +
`78` B-Rep). -/
@[expose] public def brepSubsetASpecs : List SpecEntry :=
  flintQqbarRootsModSpecs ++ brep78Specs

/-- Closed `404`-function specification environment for `brepSubsetAMod`. -/
@[expose] public def brepSubsetAEnv : Env :=
  Env.ofTable brepSubsetASpecs

/-- Complete `580`-row specification table for `brepFullMod` (`491` `flintCalciumModule` +
`11` `flintGroebner_fns` + `78` B-Rep). -/
@[expose] public def brepFullSpecs : List SpecEntry :=
  flintCalciumModSpecs ++ flintGroebnerFullSpecs ++ brep78Specs

/-- Closed `580`-function specification environment for `brepFullMod`. -/
@[expose] public def brepFullEnv : Env :=
  Env.ofTable brepFullSpecs

/-! ## 2. Private Generic `ModuleOk` → `SegCert` Lifting & `Sat` Coercions -/

private theorem ofTable_le_of_sat {Γ : Env} :
    ∀ {tbl : List SpecEntry}, Γ.Sat tbl →
      ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, he⟩ | ⟨_, hrest⟩
    · exact hSat e (List.mem_cons_self ..) xs m Q X he
    · exact ofTable_le_of_sat (fun e' he' => hSat e' (List.mem_cons_of_mem _ he'))
        f as bs xs m Q X hrest

private theorem tableImpl_of_moduleOk_aux {Γ : Env} {tblAll : List SpecEntry} {M : Module}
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
      tableImpl_of_moduleOk_aux hOk hndTbl hLe (pre ++ [fn]) fs es
        (by simpa [List.append_assoc] using hsplit)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hsigs'⟩
    cases e with
    | mk enm eas ers espec eno =>
      dsimp only at hnm has hrs hs ⊢
      subst hnm; subst has; subst hrs
      have hOf : Env.ofTable tblAll fn.name fn.as fn.rs xs m Q X :=
        Env.ofTable_of_mem hMem hndTbl hs
      exact wp_env_mono hLe (fn.body Val Cont xs) m (hFnOk.2.2 xs m Q X hOf)

private theorem segCert_of_moduleOk {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hOk : ModuleOk (Env.ofTable tbl) M) :
    SegCert [] M.fns tbl := by
  intro Γ _ hOwn
  have hndFns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  have hndTbl : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsigs]; exact hndFns
  exact tableImpl_of_moduleOk_aux hOk hndTbl (ofTable_le_of_sat hOwn)
    [] M.fns tbl rfl (fun _ h => h) hsigs

private theorem sat_cons_same_fu {Γ : Env} {e : SpecEntry} {xs ys : List SpecEntry}
    (htl : Γ.Sat xs → Γ.Sat ys) (h : Γ.Sat (e :: xs)) : Γ.Sat (e :: ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact h a (List.mem_cons_self ..)
  · exact htl (fun b hb => h b (List.mem_cons_of_mem _ hb)) a ha'

private theorem sat_cons_or_left_fu {Γ : Env} {nm : Sym} {as rs : List Ty} {S1 S2 : Spec as rs}
    {xs ys : List SpecEntry}
    (htl : Γ.Sat xs → Γ.Sat ys)
    (h : Γ.Sat (⟨nm, as, rs, S1.or S2, false⟩ :: xs)) :
    Γ.Sat (⟨nm, as, rs, S1, false⟩ :: ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact (Env.Sat.has_of_noExit_false h (List.mem_cons_self ..) rfl).of_le Spec.le_or_left
  · exact htl (fun b hb => h b (List.mem_cons_of_mem _ hb)) a ha'

private theorem sat_qrBigNum_of_caBigNum_fu {Γ : Env} (h : Γ.Sat calciumBigNumSpecs) :
    Γ.Sat qqbarRootsBigNumSpecs := by
  have h12 := h.left
  have hBr := h.right
  have hBr' : Γ.Sat fmpqMatBrCoreOomSpecs := by
    revert hBr
    dsimp only [calciumBrCoreSpecs, fmpqMatBrCoreOomSpecs]
    repeat (first | exact id | refine sat_cons_same_fu ?_ | refine sat_cons_or_left_fu ?_)
  exact h12.append hBr'

private theorem sat_fmpzPolyQqbar_of_ca_fu {Γ : Env} (h : Γ.Sat calciumFmpzPolySpecs) :
    Γ.Sat flintFmpzPolyQqbarSpecs := by
  revert h
  dsimp only [calciumFmpzPolySpecs, flintFmpzPolyQqbarSpecs, List.take, List.drop,
    List.cons_append, List.nil_append]
  repeat (first | exact id | refine sat_cons_same_fu ?_ | refine sat_cons_or_left_fu ?_)

private theorem sat_fmpqPolyFull_of_ca_fu {Γ : Env} (h : Γ.Sat calciumFmpqPolySpecs) :
    Γ.Sat flintFmpqPolyFullSpecs := by
  revert h
  dsimp only [calciumFmpqPolySpecs, flintFmpqPolyFullSpecs]
  repeat (first | exact id | refine sat_cons_same_fu ?_ | refine sat_cons_or_left_fu ?_)

private theorem sat_qqbarModule_of_ca_fu {Γ : Env} (h : Γ.Sat calciumQqbarSpecs) :
    Γ.Sat flintQqbarModuleSpecs := by
  revert h
  dsimp only [calciumQqbarSpecs, flintQqbarModuleSpecs, List.take, List.drop,
    List.cons_append, List.nil_append]
  repeat (first | exact id | refine sat_cons_same_fu ?_ | refine sat_cons_or_left_fu ?_)

private theorem sat_brep78Deps_of_qqbarRoots {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
    Γ.Sat brep78DepSpecs := by
  have hPreQr := h.left
  have hPreQp := hPreQr.left
  have hQp := hPreQr.right
  have hPreQb := hPreQp.left
  have hQb := hPreQp.right
  have hPreZp := hPreQb.left
  have hZp := hPreQb.right
  have hPreAcb := hPreZp.left
  have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left
  have hArb := hPreAcb.right
  have hPreArf := hPreArb.left
  have hQrBn := hPreArf.left
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  exact ((((hBnMat.append hZpFull).append hQp).append hArb).append hAcb).append hQbFull

private theorem sat_fullDeps_of_calcium {Γ : Env} (h : Γ.Sat flintCalciumModSpecs) :
    Γ.Sat (bigNumOomSpecs ++ flintFmpzMpolyFullSpecs) ∧ Γ.Sat brep78DepSpecs := by
  have hPreCa := h.left
  have hPreQr := hPreCa.left
  have hPreQb := hPreQr.left
  have hQbCa := hPreQr.right
  have hPreMp := hPreQb.left
  have hMpCa := hPreQb.right
  have hPreMat := hPreMp.left
  have hPreQp := hPreMat.left
  have hQpCa := hPreMat.right
  have hPreZp := hPreQp.left
  have hZpCa := hPreQp.right
  have hPreAcb := hPreZp.left
  have hAcbCa := hPreZp.right
  have hPreArb := hPreAcb.left
  have hArbCa := hPreAcb.right
  have hPreArf := hPreArb.left
  have hBnCa := hPreArf.left
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs :=
    sat_fmpqMat_of_qrBigNum (sat_qrBigNum_of_caBigNum_fu hBnCa)
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hMpFull : Γ.Sat flintFmpzMpolyFullSpecs := sat_fmpzMpolyFullSpecs_of_ca hMpCa
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs :=
    sat_fmpzPolyFullSpecs_of_qqbar (sat_fmpzPolyQqbar_of_ca_fu hZpCa)
  have hQpFull : Γ.Sat flintFmpqPolyFullSpecs := sat_fmpqPolyFull_of_ca_fu hQpCa
  have hArbFull : Γ.Sat flintArbFullSpecs := sat_flintArbFullSpecs_of_caAcb hArbCa
  have hAcbFull : Γ.Sat flintAcbFullSpecs := sat_flintAcbFullSpecs_of_ca hAcbCa
  have hQbFull : Γ.Sat flintQqbarFullSpecs :=
    sat_qqbarFullSpecs_of_module (sat_qqbarModule_of_ca_fu hQbCa)
  exact ⟨hBnOom.append hMpFull,
    ((((hBnMat.append hZpFull).append hQpFull).append hArbFull).append hAcbFull).append hQbFull⟩

/-! ## 3. Reusable `78`-Function B-Rep Segment Certificate (`brep78SegCert`) -/

private theorem brepPoolTransfer_allFns_wf_fu : AllFns Fn.Wf brepPoolTransfer_fns := by
  simp only [AllFns, brepPoolTransfer_fns]
  exact ⟨brep_bi_transfer_wf, brep_br_transfer_wf, brep_arf_transfer_wf, brep_arb_transfer_wf,
    brep_acb_transfer_wf, brep_zpoly_transfer_wf, brep_qpoly_transfer_wf, brep_mpoly_transfer_wf,
    brep_qqbar_transfer_wf, brep_scr_reset_wf, trivial⟩

private theorem brepCertCheck_allFns_wf_fu : AllFns Fn.Wf brepCertCheck_fns := by
  simp only [AllFns, brepCertCheck_fns]
  exact ⟨brep_check_sheet_topo_wf, brep_check_disjoint_item_wf,
    brep_check_disjoint_items_all_wf, trivial⟩

private theorem brepPointInFace_allFns_wf_fu : AllFns Fn.Wf brepPointInFace_fns := by
  simp only [AllFns, brepPointInFace_fns]
  exact ⟨brep_point_in_poly_uv_i128_wf, brep_ray_poly_is_simple_wf,
    brep_ray_plane_exact_wf, trivial⟩

private theorem brepTier0Specs_sigs_fu :
    brepTier0Specs.map SpecEntry.sig = brepTier0_fns.map Fn.sig :=
  brepTier0Specs_sigs

private theorem brepPoolTransferSpecs_sigs_fu :
    brepPoolTransferSpecs.map SpecEntry.sig = brepPoolTransfer_fns.map Fn.sig := rfl

private theorem brepCertCheckSpecs_sigs_fu :
    brepCertCheckSpecs.map SpecEntry.sig = brepCertCheck_fns.map Fn.sig := rfl

private theorem brepCertCheckV2Specs_sigs_fu :
    brepCertCheckV2Specs.map SpecEntry.sig = brepCertCheckV2_fns.map Fn.sig :=
  brepCertCheckV2Specs_sigs

private theorem brepPointInFaceSpecs_sigs_fu :
    brepPointInFaceSpecs.map SpecEntry.sig = brepPointInFace_fns.map Fn.sig := rfl

private theorem brepUvArrangeSpecs_sigs_fu :
    brepUvArrangeSpecs.map SpecEntry.sig = brepUvArrange_fns.map Fn.sig :=
  brepUvArrangeSpecs_sigs

private theorem brepTopoNameSpecs_sigs_fu :
    brepTopoNameSpecs.map SpecEntry.sig = brepTopoName_fns.map Fn.sig :=
  brepTopoNameSpecs_sigs

public theorem brep78_len : brep78_fns.length = 78 := rfl

public theorem brep78_allFns_wf : AllFns Fn.Wf brep78_fns :=
  AllFns.append
    (AllFns.append
      (AllFns.append
        (AllFns.append
          (AllFns.append
            (AllFns.append
              (AllFns.append
                (AllFns.append
                  (AllFns.append
                    (AllFns.append brepTier0_allFns_wf brepPoolTransfer_allFns_wf_fu)
                    brepNumField_allFns_wf)
                  brepCertCheck_allFns_wf_fu)
                brepCertCheckV2_allFns_wf)
              brepPointInFace_allFns_wf_fu)
            brepQuadricSurf_allFns_wf)
          brepBivPoly_allFns_wf)
        brepUvArrange_allFns_wf)
      brepShellExport_allFns_wf)
    brepTopoName_allFns_wf

public theorem brep78Specs_sigs :
    brep78Specs.map SpecEntry.sig = brep78_fns.map Fn.sig := by
  simp only [brep78Specs, brep78_fns, List.map_append,
    brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu, brepNumFieldSpecs_sigs,
    brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu, brepPointInFaceSpecs_sigs_fu,
    brepQuadricSurfSpecs_sigs, brepBivPolySpecs_sigs, brepUvArrangeSpecs_sigs_fu,
    brepShellExportSpecs_sigs, brepTopoNameSpecs_sigs_fu]

/-- Reusable `Γ`-parametric segment certificate for ALL `78` functions across all `11` verified
B-Rep Extended C0 modules (`<= std3`, `0 sorry`). -/
public theorem brep78SegCert :
    SegCert brep78DepSpecs brep78_fns brep78Specs := by
  intro Γ hDeps hOwn
  -- Unpack FLINT dependency slices from `brep78DepSpecs`
  have hPreQb := hDeps.left
  have hQq := hDeps.right
  have hPreAcb := hPreQb.left
  have hAcb := hPreQb.right
  have hPreArb := hPreAcb.left
  have hArb := hPreAcb.right
  have hPreQp := hPreArb.left
  have hQp := hPreArb.right
  have hBnMat := hPreQp.left
  have hZpFull := hPreQp.right
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBn : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBnOom
  have hZp : Γ.Sat fmpzPolySpecs := sat_fmpzPolySpecs_of_full hZpFull
  have hAllocDep : Γ.Sat [⟨"fmpz_poly_arena_alloc", [i64, i64], [i64],
      fmpzPolyArenaAllocSpec, false⟩] := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact hZpFull _ (by simp [flintFmpzPolyFullSpecs])
  -- Unpack own B-Rep module slices from `brep78Specs`
  have hO10 := hOwn.left
  have hTopo := hOwn.right
  have hO9 := hO10.left
  have hExp := hO10.right
  have hO8 := hO9.left
  have hUv := hO9.right
  have hO7 := hO8.left
  have hBiv := hO8.right
  have hO6 := hO7.left
  have hQuad := hO7.right
  have hO5 := hO6.left
  have hPif := hO6.right
  have hO4 := hO5.left
  have hCertV2 := hO5.right
  have hO3 := hO4.left
  have hCert := hO4.right
  have hO2 := hO3.left
  have hNf := hO3.right
  have hTier0 := hO2.left
  have hPt := hO2.right
  -- Per-module `TableImpl` proofs
  have t0 := brepTier0SegCert Γ (Env.Sat.nil Γ) hTier0
  have t1 := brepPoolTransferSegCert Γ hAllocDep hPt
  have t2 := brepNumFieldSegCert Γ
    (((((hBn.append hZpFull).append hQp).append hArb).append hAcb).append hQq) hNf
  have t3 := brepCertCheckSegCert Γ hTier0 hCert
  have t4 := brepCertCheckV2SegCert Γ (Env.Sat.nil Γ) hCertV2
  have t5 := brepPointInFaceSegCert Γ ((hBnMat.append hZp).append hTier0) hPif
  have t6 := brepQuadricSurfSegCert Γ (hBnMat.append hTier0) hQuad
  have t7 := brepBivPolySegCert Γ
    ((((hBnOom.append hZpFull).append hArb).append hAcb).append hQq) hBiv
  have t8 := brepUvArrangeSegCert Γ (Env.Sat.nil Γ) hUv
  have t9 := brepShellExportSegCert Γ hTier0 hExp
  have t10 := brepTopoNameSegCert Γ (Env.Sat.nil Γ) hTopo
  -- Prefix signature alignments
  have hS1 : (brepTier0Specs ++ brepPoolTransferSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu]
  have hS2 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs]
  have hS3 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu]
  have hS4 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs ++ brepCertCheckV2Specs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns ++ brepCertCheckV2_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu]
  have hS5 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs ++ brepCertCheckV2Specs ++ brepPointInFaceSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns ++ brepCertCheckV2_fns ++ brepPointInFace_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu,
      brepPointInFaceSpecs_sigs_fu]
  have hS6 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs ++ brepCertCheckV2Specs ++ brepPointInFaceSpecs ++
        brepQuadricSurfSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns ++ brepCertCheckV2_fns ++ brepPointInFace_fns ++
        brepQuadricSurf_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu,
      brepPointInFaceSpecs_sigs_fu, brepQuadricSurfSpecs_sigs]
  have hS7 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs ++ brepCertCheckV2Specs ++ brepPointInFaceSpecs ++
        brepQuadricSurfSpecs ++ brepBivPolySpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns ++ brepCertCheckV2_fns ++ brepPointInFace_fns ++
        brepQuadricSurf_fns ++ brepBivPoly_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu,
      brepPointInFaceSpecs_sigs_fu, brepQuadricSurfSpecs_sigs, brepBivPolySpecs_sigs]
  have hS8 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs ++ brepCertCheckV2Specs ++ brepPointInFaceSpecs ++
        brepQuadricSurfSpecs ++ brepBivPolySpecs ++ brepUvArrangeSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns ++ brepCertCheckV2_fns ++ brepPointInFace_fns ++
        brepQuadricSurf_fns ++ brepBivPoly_fns ++ brepUvArrange_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu,
      brepPointInFaceSpecs_sigs_fu, brepQuadricSurfSpecs_sigs, brepBivPolySpecs_sigs,
      brepUvArrangeSpecs_sigs_fu]
  have hS9 : (brepTier0Specs ++ brepPoolTransferSpecs ++ brepNumFieldSpecs ++
        brepCertCheckSpecs ++ brepCertCheckV2Specs ++ brepPointInFaceSpecs ++
        brepQuadricSurfSpecs ++ brepBivPolySpecs ++ brepUvArrangeSpecs ++
        brepShellExportSpecs).map SpecEntry.sig =
      (brepTier0_fns ++ brepPoolTransfer_fns ++ brepNumField_fns ++
        brepCertCheck_fns ++ brepCertCheckV2_fns ++ brepPointInFace_fns ++
        brepQuadricSurf_fns ++ brepBivPoly_fns ++ brepUvArrange_fns ++
        brepShellExport_fns).map Fn.sig := by
    simp only [List.map_append, brepTier0Specs_sigs_fu, brepPoolTransferSpecs_sigs_fu,
      brepNumFieldSpecs_sigs, brepCertCheckSpecs_sigs_fu, brepCertCheckV2Specs_sigs_fu,
      brepPointInFaceSpecs_sigs_fu, brepQuadricSurfSpecs_sigs, brepBivPolySpecs_sigs,
      brepUvArrangeSpecs_sigs_fu, brepShellExportSpecs_sigs]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs
      (TableImpl.append_sigs
        (TableImpl.append_sigs
          (TableImpl.append_sigs
            (TableImpl.append_sigs
              (TableImpl.append_sigs
                (TableImpl.append_sigs
                  (TableImpl.append_sigs
                    (TableImpl.append_sigs t0 brepTier0Specs_sigs_fu t1)
                    hS1 t2)
                  hS2 t3)
                hS3 t4)
              hS4 t5)
            hS5 t6)
          hS6 t7)
        hS7 t8)
      hS8 t9)
    hS9 t10

/-! ## 4. Subset A: Closed `404`-Function `brepSubsetAMod_ok` & `brepSubsetAUnit` -/

public theorem brepSubsetAMod_len : brepSubsetAMod.fns.length = 404 := by
  decide +kernel

public theorem brepSubsetAMod_checkAcyclicTrie : brepSubsetAMod.checkAcyclicTrie = true := by
  decide +kernel

public theorem brepSubsetAMod_allFns_wf : AllFns Fn.Wf brepSubsetAMod.fns :=
  AllFns.append flintQqbarRootsMod_allFns_wf brep78_allFns_wf

public theorem brepSubsetAMod_sigs :
    brepSubsetASpecs.map SpecEntry.sig = brepSubsetAMod.fns.map Fn.sig := by
  simp only [brepSubsetASpecs, brepSubsetAMod, brepSubsetA_fns, List.map_append,
    flintQqbarRootsMod_sigs, brep78Specs_sigs]

/-- Unconditional closed **`404`-function** `ModuleOk` for Subset A (`326` `flintQqbarRootsMod` +
`78` B-Rep across all `11` modules; `0` externs, `0` exits, strictly acyclic, `<= std3`,
`0 sorry`). -/
public theorem brepSubsetAMod_ok : ModuleOk brepSubsetAEnv brepSubsetAMod := by
  refine ModuleOk.ofCanonicalTrie brepSubsetAMod_checkAcyclicTrie brepSubsetAMod_allFns_wf
    (names_eq_of_sigs_eq brepSubsetAMod_sigs) (fun Γ hSat => ?_)
  have hQr : Γ.Sat flintQqbarRootsModSpecs := hSat.left
  have hBr : Γ.Sat brep78Specs := hSat.right
  have hBase := segCert_of_moduleOk flintQqbarRootsMod_sigs flintQqbarRootsMod_ok
    Γ (Env.Sat.nil Γ) hQr
  have h78 := brep78SegCert Γ (sat_brep78Deps_of_qqbarRoots hQr) hBr
  exact TableImpl.append_sigs hBase flintQqbarRootsMod_sigs h78

/-- Unconditional verified arch-free `QbeUnit` for Subset A (`404` functions). -/
@[expose] public def brepSubsetAUnit : QbeUnit :=
  ⟨brepSubsetAMod, brepSubsetAEnv, brepSubsetAMod_ok⟩

/-! ## 5. Full Subset B: Closed `580`-Function `brepFullMod_ok` & `brepFullUnit` -/

public theorem brepFullMod_len : brepFullMod.fns.length = 580 := by
  decide +kernel

public theorem brepFullMod_checkAcyclicTrie : brepFullMod.checkAcyclicTrie = true := by
  decide +kernel

public theorem brepFullMod_allFns_wf : AllFns Fn.Wf brepFullMod.fns :=
  AllFns.append (AllFns.append flintCalciumModule_allFns_wf flintGroebner_allFns_wf)
    brep78_allFns_wf

public theorem brepFullMod_sigs :
    brepFullSpecs.map SpecEntry.sig = brepFullMod.fns.map Fn.sig := by
  simp only [brepFullSpecs, brepFullMod, brepFull_fns, List.map_append,
    flintCalciumMod_sigs, flintGroebnerFullSpecs_sigs, brep78Specs_sigs]

/-- Unconditional closed **`580`-function** `ModuleOk` for Full Subset B (`491`
`flintCalciumModule` + `11` `flintGroebner_fns` + `78` B-Rep across all `11` modules; `0` externs,
`0` exits, strictly acyclic, `<= std3`, `0 sorry`). -/
public theorem brepFullMod_ok : ModuleOk brepFullEnv brepFullMod := by
  refine ModuleOk.ofCanonicalTrie brepFullMod_checkAcyclicTrie brepFullMod_allFns_wf
    (names_eq_of_sigs_eq brepFullMod_sigs) (fun Γ hSat => ?_)
  have hPreBr := hSat.left
  have hBr := hSat.right
  have hCa : Γ.Sat flintCalciumModSpecs := hPreBr.left
  have hGb : Γ.Sat flintGroebnerFullSpecs := hPreBr.right
  obtain ⟨hGbDeps, hBrDeps⟩ := sat_fullDeps_of_calcium hCa
  have hBase := segCert_of_moduleOk flintCalciumMod_sigs flintCalciumMod_ok
    Γ (Env.Sat.nil Γ) hCa
  have hGbImpl := flintGroebnerSegCert Γ hGbDeps hGb
  have h78Impl := brep78SegCert Γ hBrDeps hBr
  have hCaGbSigs : (flintCalciumModSpecs ++ flintGroebnerFullSpecs).map SpecEntry.sig =
      (flintCalciumModule.fns ++ flintGroebner_fns).map Fn.sig := by
    simp only [List.map_append, flintCalciumMod_sigs, flintGroebnerFullSpecs_sigs]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs hBase flintCalciumMod_sigs hGbImpl)
    hCaGbSigs
    h78Impl

/-- Unconditional verified arch-free `QbeUnit` for Full Subset B (`580` functions). -/
@[expose] public def brepFullUnit : QbeUnit :=
  ⟨brepFullMod, brepFullEnv, brepFullMod_ok⟩

/-! ## 6. Standard-3 Axiom Guard Checks -/

#assert_std3 brep78DepSpecs
#assert_std3 brep78Specs
#assert_std3 brepSubsetASpecs
#assert_std3 brepSubsetAEnv
#assert_std3 brepFullSpecs
#assert_std3 brepFullEnv
#assert_std3 brep78_len
#assert_std3 brep78_allFns_wf
#assert_std3 brep78Specs_sigs
#assert_std3 brep78SegCert
#assert_std3 brepSubsetAMod_len
#assert_std3 brepSubsetAMod_checkAcyclicTrie
#assert_std3 brepSubsetAMod_allFns_wf
#assert_std3 brepSubsetAMod_sigs
#assert_std3 brepSubsetAMod_ok
#assert_std3 brepSubsetAUnit
#assert_std3 brepFullMod_len
#assert_std3 brepFullMod_checkAcyclicTrie
#assert_std3 brepFullMod_allFns_wf
#assert_std3 brepFullMod_sigs
#assert_std3 brepFullMod_ok
#assert_std3 brepFullUnit

end LeanQbe.T.Examples.BRep.Proofs
