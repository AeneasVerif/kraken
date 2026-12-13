/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.CertStage1
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Spec.PointInFace
public import LeanQbe.T.Examples.BRep.Spec.QuadricSurf
public import LeanQbe.T.Examples.BRep.Spec.TopoName
import LeanQbe.T.Examples.BRep.Proofs.Tier0Module
import LeanQbe.T.Examples.BRep.Proofs.CertCheckWp
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2MapsWp
import LeanQbe.T.Examples.BRep.Proofs.PointInFaceWp
import LeanQbe.T.Examples.BRep.Proofs.QuadricSurfWp
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for the 32-Function Pure-GPR B-Rep Kernel
  (`BRep/Proofs/CertStage1Unit.lean`)

Composes `Tier0` (`18`) + `CertCheck` (`3`) + `CertCheckV2` (`5`) + `brep_point_in_poly_uv_i128`
(`1`) + `brep_f64_ulp_within_2` (`1`) + `TopoName` (`4`) into a single unconditionally closed
**32-function** `ModuleOk brepCertStage1Env brepCertStage1Mod` and `brepCertStage1Unit : QbeUnit`
(`0` externs, `0` exits, `<= std3`, `0 sorry`) ready for dual-arch `Amd64` + `Arm64`
`Realization byteSem`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.PointInFace
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.TopoName
open LeanQbe.T.Examples.BRep.Src.CertStage1
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepCertStage1Specs : List SpecEntry :=
  brepTier0Specs ++
  brepCertCheckSpecs ++
  brepCertCheckV2Specs ++
  [ { name := "brep_point_in_poly_uv_i128", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPointInPolyUvI128Spec }
  , { name := "brep_f64_ulp_within_2", as := [i64, i64], rs := [i64],
      spec := brepF64UlpWithin2Spec }
  ] ++
  brepTopoNameSpecs

@[expose] public def brepCertStage1Env : Env :=
  Env.ofTable brepCertStage1Specs

private theorem allFns_append {P : Fn → Prop} :
    ∀ {xs ys : List Fn}, AllFns P xs → AllFns P ys → AllFns P (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, allFns_append hxs hy⟩

private theorem tableImpl_append {Γ : Env} :
    ∀ {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry},
      fs1.length = ss1.length →
      TableImpl Γ fs1 ss1 → TableImpl Γ fs2 ss2 → TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2)
  | [], _, [], _, _, _, h2 => h2
  | _ :: _, _, _ :: _, _, hlen, ⟨h1, h1s⟩, h2 =>
      ⟨h1, tableImpl_append (Nat.succ.inj hlen) h1s h2⟩
  | [], _, _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _ => by simp at hlen

private theorem sat_of_sub {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat s2) (hSub : ∀ e, e ∈ s1 → e ∈ s2) : Γ.Sat s1 :=
  fun e he => h e (hSub e he)

public theorem brepCertStage1Mod_checkAcyclic : brepCertStage1Mod.checkAcyclic = true := by
  decide +kernel

public theorem brepCertStage1_allFns_wf : AllFns Fn.Wf brepCertStage1Mod.fns := by
  change AllFns Fn.Wf (brepTier0_fns ++ brepCertCheck_fns ++ brepCertCheckV2_fns ++
    [brep_point_in_poly_uv_i128, brep_f64_ulp_within_2] ++ brepTopoName_fns)
  have hCertWf : AllFns Fn.Wf brepCertCheck_fns := by
    simp only [AllFns, brepCertCheck_fns]
    exact ⟨brep_check_sheet_topo_wf, brep_check_disjoint_item_wf,
      brep_check_disjoint_items_all_wf, trivial⟩
  have hCertV2Wf : AllFns Fn.Wf brepCertCheckV2_fns := by
    simp only [AllFns, brepCertCheckV2_fns]
    exact ⟨brep_check_regop_bit_wf, brep_check_bvh_cover_tree_wf,
      brep_check_disjoint_sheet_map_wf, brep_check_ray_samples_all_wf,
      brep_check_uv_face_cover_wf, trivial⟩
  have hTwoWf : AllFns Fn.Wf [brep_point_in_poly_uv_i128, brep_f64_ulp_within_2] :=
    ⟨brep_point_in_poly_uv_i128_wf, brep_f64_ulp_within_2_wf, trivial⟩
  exact allFns_append
    (allFns_append
      (allFns_append
        (allFns_append brepTier0_allFns_wf hCertWf)
        hCertV2Wf)
      hTwoWf)
    brepTopoName_allFns_wf

public theorem brepCertStage1Specs_sigs :
    brepCertStage1Specs.map SpecEntry.sig = brepCertStage1Mod.fns.map Fn.sig := by
  rfl

public theorem brepCertStage1SegCert :
    SegCert [] brepCertStage1_fns brepCertStage1Specs := by
  intro Γ _ hAll
  have hSatTier0 : Γ.Sat brepTier0Specs := sat_of_sub hAll fun e he => by
    simp only [brepCertStage1Specs, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl he)))
  have hSatCert : Γ.Sat brepCertCheckSpecs := sat_of_sub hAll fun e he => by
    simp only [brepCertStage1Specs, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr he)))
  have hSatCertV2 : Γ.Sat brepCertCheckV2Specs := sat_of_sub hAll fun e he => by
    simp only [brepCertStage1Specs, List.mem_append]; exact Or.inl (Or.inl (Or.inr he))
  have hSatTopo : Γ.Sat brepTopoNameSpecs := sat_of_sub hAll fun e he => by
    simp only [brepCertStage1Specs, List.mem_append]; exact Or.inr he
  have hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec :=
    hSatTier0.has (e := ⟨"brep_orient2d_i128", [i64, i64, i64, i64, i64, i64], [i64],
      brepOrient2dI128Spec, false⟩) (by simp [brepTier0Specs]) (by xfree)
  have hToKey : Γ.Has "brep_f64_bits_to_key" brepF64BitsToKeySpec :=
    hSatTier0.has (e := ⟨"brep_f64_bits_to_key", [i64], [i64], brepF64BitsToKeySpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hTwo : TableImpl Γ [brep_point_in_poly_uv_i128, brep_f64_ulp_within_2]
      [ { name := "brep_point_in_poly_uv_i128", as := [i64, i64, i64, i64, i64], rs := [i64],
          spec := brepPointInPolyUvI128Spec }
      , { name := "brep_f64_ulp_within_2", as := [i64, i64], rs := [i64],
          spec := brepF64UlpWithin2Spec }
      ] :=
    ⟨⟨⟨rfl, rfl, rfl⟩, brep_point_in_poly_uv_i128_wp Γ hOrient⟩,
     ⟨⟨rfl, rfl, rfl⟩, brep_f64_ulp_within_2_wp Γ hToKey⟩,
     trivial⟩
  exact tableImpl_append (by rfl)
    (tableImpl_append (by rfl)
      (tableImpl_append (by rfl)
        (tableImpl_append (by rfl)
          (brepTier0SegCert Γ (Env.Sat.nil Γ) hSatTier0)
          (brepCertCheckSegCert Γ hSatTier0 hSatCert))
        (brepCertCheckV2SegCert Γ (Env.Sat.nil Γ) hSatCertV2))
      hTwo)
    (brepTopoNameSegCert Γ (Env.Sat.nil Γ) hSatTopo)

/-- Unconditional closed **32-function** `ModuleOk` for `brepCertStage1Mod`
(`<= std3`, `0 sorry`). -/
public theorem brepCertStage1Mod_ok :
    ModuleOk brepCertStage1Env brepCertStage1Mod :=
  ModuleOk.ofCanonicalSigs brepCertStage1Mod_checkAcyclic brepCertStage1_allFns_wf
    brepCertStage1Specs_sigs fun Γ hSat => brepCertStage1SegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed 32-function pure-GPR `QbeUnit` ready for dual-arch `Amd64` + `Arm64`
`Realization byteSem`! -/
@[expose] public def brepCertStage1Unit : QbeUnit :=
  ⟨brepCertStage1Mod, brepCertStage1Env, brepCertStage1Mod_ok⟩

#assert_std3 brepCertStage1Mod_checkAcyclic
#assert_std3 brepCertStage1_allFns_wf
#assert_std3 brepCertStage1Specs_sigs
#assert_std3 brepCertStage1SegCert
#assert_std3 brepCertStage1Mod_ok
#assert_std3 brepCertStage1Unit

end LeanQbe.T.Examples.BRep.Proofs
