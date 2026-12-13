/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ExactRat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.BRep.Spec.PoolTransfer
public import LeanQbe.T.Examples.BRep.Spec.QuadricSurf
public import LeanQbe.T.Examples.BRep.Spec.PointInFace
import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferBiWp
import LeanQbe.T.Examples.BRep.Proofs.PoolTransferScalarWp
import LeanQbe.T.Examples.BRep.Proofs.QuadricSurfWp
import LeanQbe.T.Examples.BRep.Proofs.PointInFaceWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for the `47`-Function `ExactRat` B-Rep Kernel
  (`BRep/Proofs/ExactRatUnit.lean`)

Composes `fmpqMatBigNumOomSegCert` (`40` arbitrary-precision `BigInt`/`BigRat`/`QDelta` functions
under unbudgeted OOM-tolerant contracts) together with the `7` exact rational B-Rep geometry &
pool-transfer functions (`brep_bi_transfer`, `brep_br_transfer`, `brep_scr_reset`,
`brep_stereo_arc90_eval_rat`, `brep_plane_eval_rat`, `brep_torus_inv_rho_rat`,
`brep_ray_plane_exact`) into one closed **`47`-function** `ModuleOk brepExactRatEnv brepExactRatMod`
and `brepExactRatUnit : QbeUnit` (`0` externs, `0` exits, acyclic, `<= std3`, `0 sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Src.PoolTransfer
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.PointInFace
open LeanQbe.T.Examples.BRep.Src.ExactRat
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepExactRatLocalSpecs : List SpecEntry :=
  [ { name := "brep_bi_transfer", as := [i64, i64, i64], rs := [i64], spec := brepBiTransferSpec }
  , { name := "brep_br_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBrTransferSpec }
  , { name := "brep_scr_reset", as := [i64, i64], rs := [], spec := brepScrResetSpec }
  , { name := "brep_stereo_arc90_eval_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStereoArc90EvalRatSpec }
  , { name := "brep_plane_eval_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPlaneEvalRatSpec }
  , { name := "brep_torus_inv_rho_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepTorusInvRhoRatSpec }
  , { name := "brep_ray_plane_exact", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRayPlaneExactSpec }
  ]

@[expose] public def brepExactRatSpecs : List SpecEntry :=
  fmpqMatBigNumOomSpecs ++ brepExactRatLocalSpecs

@[expose] public def brepExactRatEnv : Env :=
  Env.ofTable brepExactRatSpecs

public theorem brepExactRatMod_checkAcyclicTrie : brepExactRatMod.checkAcyclicTrie = true := by
  decide

public theorem brepExactRatLocal_allFns_wf : AllFns Fn.Wf brepExactRatLocal_fns := by
  simp only [AllFns, brepExactRatLocal_fns]
  exact ⟨brep_bi_transfer_wf, brep_br_transfer_wf, brep_scr_reset_wf,
    brep_stereo_arc90_eval_rat_wf, brep_plane_eval_rat_wf, brep_torus_inv_rho_rat_wf,
    brep_ray_plane_exact_wf, trivial⟩

public theorem brepExactRat_allFns_wf : AllFns Fn.Wf brepExactRatMod.fns :=
  AllFns.append bigNumMod_allFns_wf brepExactRatLocal_allFns_wf

public theorem brepExactRatLocalSpecs_sigs :
    brepExactRatLocalSpecs.map SpecEntry.sig = brepExactRatLocal_fns.map Fn.sig := rfl

public theorem brepExactRatSpecs_sigs :
    brepExactRatSpecs.map SpecEntry.sig = brepExactRatMod.fns.map Fn.sig := by
  simp only [brepExactRatSpecs, brepExactRatMod, List.map_append,
    fmpqMatBigNumOomSpecs_sigs, brepExactRatLocalSpecs_sigs]

public theorem brepExactRatLocalSegCert :
    SegCert fmpqMatBigNumOomSpecs brepExactRatLocal_fns brepExactRatLocalSpecs := by
  intro Γ hBnMat hOwn
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBnOom
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs hBnOrig
  have hIsNeg := has_bi_is_neg hBi
  have hFromI64 := has_bi_from_i64_oom hBnOom
  have hBrAdd := has_br_add_oom_alias hBnMat
  have hBrSub := has_br_sub_oom_alias hBnMat
  have hBrMul := has_br_mul_oom_alias hBnMat
  have hBrDiv := has_br_div_oom_alias hBnMat
  have hBiTr : Γ.Has "brep_bi_transfer" brepBiTransferSpec :=
    hOwn.has (e := ⟨"brep_bi_transfer", [i64, i64, i64], [i64], brepBiTransferSpec, false⟩)
      (by simp [brepExactRatLocalSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_bi_transfer_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_br_transfer_wp Γ hBiTr⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_scr_reset_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_stereo_arc90_eval_rat_wp Γ hBrAdd hBrSub hBrMul hBrDiv⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_plane_eval_rat_wp Γ hBrAdd hBrMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_torus_inv_rho_rat_wp Γ hBrAdd hBrSub hBrMul hBrDiv⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_ray_plane_exact_wp Γ hFromI64 hIsNeg hBrAdd hBrSub hBrMul hBrDiv⟩,
         trivial⟩

public theorem brepExactRatSegCert :
    SegCert [] brepExactRatMod.fns brepExactRatSpecs := by
  intro Γ _ hAll
  have hBn : Γ.Sat fmpqMatBigNumOomSpecs := fun e he => hAll e (List.mem_append_left _ he)
  have hLoc : Γ.Sat brepExactRatLocalSpecs := fun e he => hAll e (List.mem_append_right _ he)
  exact TableImpl.append_sigs
    (fmpqMatBigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
    fmpqMatBigNumOomSpecs_sigs
    (brepExactRatLocalSegCert Γ hBn hLoc)

/-- Unconditional closed **47-function** `ModuleOk` for `BigInt`/`BigRat`/`QDelta` + exact
rational B-Rep geometry & pool transfer (`0` externs, `0` exits, `<= std3`, `0 sorry`). -/
public theorem brepExactRatMod_ok :
    ModuleOk brepExactRatEnv brepExactRatMod :=
  ModuleOk.ofCanonicalTrie brepExactRatMod_checkAcyclicTrie brepExactRat_allFns_wf
    (names_eq_of_sigs_eq brepExactRatSpecs_sigs)
    fun Γ hSat => brepExactRatSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed **47-function** exact arbitrary-precision rational B-Rep `QbeUnit` ready for
Strategy-A dual-arch `Realization byteSem` (`NativeBRepExactRat`). -/
@[expose] public def brepExactRatUnit : QbeUnit :=
  ⟨brepExactRatMod, brepExactRatEnv, brepExactRatMod_ok⟩

#assert_std3 brepExactRatMod_checkAcyclicTrie
#assert_std3 brepExactRatLocal_allFns_wf
#assert_std3 brepExactRat_allFns_wf
#assert_std3 brepExactRatLocalSpecs_sigs
#assert_std3 brepExactRatSpecs_sigs
#assert_std3 brepExactRatLocalSegCert
#assert_std3 brepExactRatSegCert
#assert_std3 brepExactRatMod_ok
#assert_std3 brepExactRatUnit

end LeanQbe.T.Examples.BRep.Proofs
