/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.Cec.Witness.Proofs.InitLayout
import LeanQbe.T.Examples.Cec.Witness.Proofs.LoadAig
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Full
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Init
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Emit
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Frame
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Build

/-!
# AIGER 1.9 `k`-Step BMC Module Composition (`Cec/Bmc/Proofs/Full.lean`)

Proves:
- `aig_bmc_wp`: FrameCalc V2 WP soundness for `aig_bmc` against `aigBmcSpec` (given
  `bmc_build` and the extern `cec_check_bytes`).
- `aigBmcSpecs` & `aigBmcEnv`: canonical `25`-row table (`24` own fns + extern
  `cec_check_bytes`).
- `aigBmc_moduleOk : ModuleOk aigBmcEnv aigBmcModule`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs.Full

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full (wcBaseAigSpecs wc_tbl_has_at wcBaseAig_tableImpl)
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Proofs

/-! ## 1. `aig_bmc_wp` -/

/-- FrameCalc V2 WP soundness for `aig_bmc`. -/
public theorem aig_bmc_wp (Γ : Env)
    (hBuild : Γ.Has "bmc_build" bmcBuildSpec)
    (hCheck : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, aigBmcSpec xs m Q X → Func.wp Γ aig_bmc_body xs m Q X := by
  rintro ⟨descPtr, hintsPtr, hintsLen, ⟨⟩⟩ m Q X
    ⟨d, aigBs, hintsBs, workBs, R, hDescNz, hA, hH, hW, hm, hQ⟩
  simp only [bmcDescMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmB : (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr workBs ⋆
          (bytesMem hintsPtr hintsBs ⋆ R)) m := by
        rw [bmcDescMem_eq_At]; fperm hm
      apply wp_call_of_spec; apply hBuild
      dsimp only [vals, Arg.val]
      refine ⟨d, aigBs, workBs, bytesMem hintsPtr hintsBs ⋆ R, hDescNz, hA, hW, hmB, ?_⟩
      intro ok pp pl m1 hF hT
      cases ok
      · obtain ⟨workBs', hW', hm1⟩ := hF rfl
        rw [bmcDescMem_eq_At] at hm1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 workBs' m1 hW' (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
              (fun h => absurd h (by decide)) (by fperm hm1)
      · obtain ⟨g, p, pre, post, hP, hProb, hPl, hPp, hLen, hFit, hm1⟩ := hT rfl
        have hwf := parseAiger19_wf hP
        have hRound := parseCecProb_encodeCecProbOf (bmcProb_wf hwf hProb)
        have hplEq : pl = BitVec.ofNat 64 (encodeCecProbOf p).length := by
          apply BitVec.eq_of_toNat_eq; rw [hPl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hEnd : pp + pl = d.work_ptr + BitVec.ofNat 64 (pre ++ encodeCecProbOf p).length := by
          rw [hPp, hplEq, List.length_append, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hJoin : (bytesMem d.work_ptr pre ⋆ bytesMem pp (encodeCecProbOf p) ⋆
            bytesMem (pp + pl) post) = bytesMem d.work_ptr (pre ++ encodeCecProbOf p ++ post) := by
          rw [bytesMem_join hPp, bytesMem_join hEnd]
        rw [bmcDescMem_eq_At] at hm1
        sym =>
          fsteps
          · ftactic =>
              refine hQ 0#64 (pre ++ encodeCecProbOf p ++ post) m1
                (by rw [List.length_append, List.length_append]; exact hLen)
                (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
                (fun h => absurd h (by decide)) ?_
              rw [← hJoin] at *; fperm hm1
          · ftactic =>
              have hppN : pp.toNat = d.work_ptr.toNat + pre.length := by rw [hPp]; wnf_omega
              have hPostGt : 8 < post.length := by wnf_omega
              obtain ⟨cw, padBs, tailBs, hCw, hRestLen, hmSplit, hRejoin⟩ :=
                wc_cec_check_tail_split hPl hPp hLen hFit hPostGt (by fperm hm1 :
                  (bytesMem d.work_ptr pre ⋆ bytesMem pp (encodeCecProbOf p) ⋆
                    bytesMem (pp + pl) post ⋆
                    (Eq ((toBmcDesc d).toBytes.At descPtr) ⋆ bytesMem d.aig_ptr aigBs ⋆
                      bytesMem hintsPtr hintsBs ⋆ R)) m1)
              rw [hCw]
              apply wp_call_of_spec; apply hCheck
              dsimp only [vals, Arg.val]
              refine ⟨encodeCecProbOf p, hintsBs, tailBs,
                bytesMem d.work_ptr pre ⋆ bytesMem (pp + pl) padBs ⋆
                  Eq ((toBmcDesc d).toBytes.At descPtr) ⋆ bytesMem d.aig_ptr aigBs ⋆ R,
                hPl.symm, hH, hRestLen, by fperm hmSplit, ?_⟩
              intro resC rest' m2 hRest' hResC hAcc hSat hm2
              rw [wp_ret]
              obtain ⟨hTotL, hm2'⟩ := hRejoin rest' m2 hRest' (by fperm hm2)
              refine hQ resC _ m2 hTotL hResC (fun hEq => ?_) (fun hEq => ?_) (by fperm hm2')
              · obtain ⟨p', hP', hMeq⟩ := hAcc hEq
                rw [hRound, Option.some.injEq] at hP'; subst hP'
                exact ⟨g, p, hP, hProb, hMeq⟩
              · obtain ⟨p', hP', hMne⟩ := hSat hEq
                rw [hRound, Option.some.injEq] at hP'; subst hP'
                exact ⟨g, p, hP, hProb, hMne⟩

/-! ## 2. Canonical `25`-Row Specification Table & `ModuleOk` -/

/-- Own `24`-row specification table matching `aigBmcModule.fns` 1-to-1. -/
@[expose] public def aigBmcOwnSpecs : List SpecEntry :=
  wcBaseAigSpecs ++
    [ ⟨"bmc_init", [i64], [i64], bmcInitSpec, true⟩
    , ⟨"bmc_setup", [i64, i64], [i64], bmcSetupSpec, true⟩
    , ⟨"bmc_lmap0", [i64, i64], [], bmcLmap0Spec, true⟩
    , ⟨"bmc_remap", [i64, i64, i32, i32, i32], [i32], bmcRemapSpec, true⟩
    , ⟨"bmc_emit_ands", [i64, i64, i32, i32, i64], [], bmcEmitAndsSpec, true⟩
    , ⟨"bmc_emit_guard", [i64, i64, i64, i32, i32, i32], [i32], bmcEmitGuardSpec, true⟩
    , ⟨"bmc_advance", [i64, i64, i32, i32, i64], [], bmcAdvanceSpec, true⟩
    , ⟨"bmc_frame", [i64, i64, i32, i32, i64, i64], [i32], bmcFrameSpec, true⟩
    , ⟨"bmc_build", [i64], [.bool, i64, i64], bmcBuildSpec, true⟩
    , ⟨"aig_bmc", [i64, i64, i64], [i64], aigBmcSpec, true⟩ ]

/-- Full `25`-row canonical table for `aigBmcModule` (`24` own + extern `cec_check_bytes`). -/
@[expose] public def aigBmcSpecs : List SpecEntry :=
  aigBmcOwnSpecs ++
    [ ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

/-- Canonical `Env` for `aigBmcModule`. -/
@[expose] public def aigBmcEnv : Env := Env.ofTable aigBmcSpecs

public theorem aigBmcSpecs_nodup : (aigBmcSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem aigBmc_ownImpl :
    TableImpl aigBmcEnv aigBmcModule.fns aigBmcOwnSpecs := by
  have hSat : aigBmcEnv.Sat aigBmcSpecs := Env.Sat.ofTable_self aigBmcSpecs_nodup
  have hFns : aigBmcModule.fns =
      (bmc_reused_hdr_fns ++ bmc_reused_fd19_fns ++ wc_aig_fns) ++
      (bmc_core_fns ++ [aig_bmc]) := by
    simp only [aigBmcModule, aigBmcFns, aigBmcBuildFns, List.append_assoc]
  rw [hFns]
  refine TableImpl.append (wcBaseAig_tableImpl (tail := aigBmcSpecs.drop 14) hSat) rfl ?_
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, bmc_init_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_setup_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_lmap0_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_remap_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_emit_ands_wp aigBmcEnv (wc_tbl_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_emit_guard_wp aigBmcEnv (wc_tbl_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_advance_wp aigBmcEnv (wc_tbl_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_frame_wp aigBmcEnv
        (wc_tbl_has_at hSat 18) (wc_tbl_has_at hSat 19) (wc_tbl_has_at hSat 20)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_build_wp aigBmcEnv
        (wc_tbl_has_at hSat 14) (wc_tbl_has_at hSat 7) (wc_tbl_has_at hSat 8)
        (wc_tbl_has_at hSat 13) (wc_tbl_has_at hSat 15) (wc_tbl_has_at hSat 16)
        (wc_tbl_has_at hSat 21)⟩
    , ⟨⟨rfl, rfl, rfl⟩, aig_bmc_wp aigBmcEnv (wc_tbl_has_at hSat 22) (wc_tbl_has_at hSat 24)⟩
    , trivial ⟩

/-- All `24` C0 functions of `aigBmcModule` implement `aigBmcSpecs`. -/
public theorem aigBmc_tableImpl : TableImpl aigBmcEnv aigBmcModule.fns aigBmcSpecs := by
  simpa only [aigBmcSpecs, List.append_nil] using
    TableImpl.append (f₂ := []) (r₂ := [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cecCheckBytesSpec, true⟩]) aigBmc_ownImpl
      (show aigBmcModule.fns.length = aigBmcOwnSpecs.length from rfl) trivial

private theorem aigBmcModule_fns_nodup : (aigBmcModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic aigBmcModule_checkAcyclic

/-- Closed-to-extern `ModuleOk` certificate for `aigBmcModule` (sole extern
`cec_check_bytes`). -/
public theorem aigBmc_moduleOk : ModuleOk aigBmcEnv aigBmcModule :=
  Module.moduleOk_of_checkAcyclic aigBmcModule_checkAcyclic aigBmcFns_wf
    (Env.ofTable_sound aigBmcModule_fns_nodup aigBmc_tableImpl)

/-- Top-level `Fn` of `aig_bmc` (last slot of `aigBmcModule.fns`). -/
@[expose] public def aigBmcFn : Fn :=
  ⟨"aig_bmc", [i64, i64, i64], [i64], aig_bmc_body⟩

public theorem aigBmcModule_fns_split :
    aigBmcModule.fns = aigBmcBuildFns ++ [aigBmcFn] := rfl

public theorem aigBmcFn_mem : aigBmcFn ∈ aigBmcModule.fns := by
  rw [aigBmcModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self

end LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
