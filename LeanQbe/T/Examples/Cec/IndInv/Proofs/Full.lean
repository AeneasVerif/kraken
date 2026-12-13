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
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Core
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Logic.C0Grind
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
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Common
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Scan
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Emit
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Build

/-!
# Inductive-Invariant Checker Module Composition (`Cec/IndInv/Proofs/Full.lean`)

Proves:
- `aiger_indinv_check_bytes_wp`: FrameCalc V2 WP soundness for `aiger_indinv_check_bytes` against
  `aigerIndInvCheckBytesSpec` (given `ii_build` and the sole extern `cec_check_bytes`).
- `aigIndInvSpecs` & `aigIndInvEnv`: canonical `28`-row table (`27` own fns + extern
  `cec_check_bytes`).
- `aigIndInv_moduleOk : ModuleOk aigIndInvEnv aigIndInvModule`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs.Full

open LeanQbe.T
open scoped LeanQbe.T.C0Grind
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
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.Module
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Proofs

/-! ## 1. `aiger_indinv_check_bytes_wp` -/

/-- FrameCalc V2 WP soundness for `aiger_indinv_check_bytes`. -/
public theorem aiger_indinv_check_bytes_wp (Γ : Env)
    (hBuild : Γ.Has "ii_build" iiBuildSpec)
    (hCheck : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, aigerIndInvCheckBytesSpec xs m Q X →
      Func.wp Γ aiger_indinv_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨aigBs, invBs, workBs, R, hA, hI, hW, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hBuild
      dsimp only [vals, Arg.val]
      refine ⟨aigBs, invBs, workBs, R, hA, hI, hW, hm, ?_⟩
      intro ok pp pl m1 hF hT
      cases ok
      · obtain ⟨workBs', hW', hm1⟩ := hF rfl
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 workBs' m1 hW' (Or.inr rfl) (fun h => absurd h (by decide)) hm1
      · obtain ⟨g, ci, p, pre, post, hP, hCi, hProb, hPl, hPp, hLen, hFit, hm1⟩ := hT rfl
        have hwf := parseAiger19_wf hP
        have hCiWf := parseIndInv_wf hCi
        have hRound := parseCecProb_encodeCecProbOf (IndInv.indInvProb_wf hwf hCiWf hProb)
        have hppN : pp.toNat = workPtr.toNat + pre.length := by rw [hPp]; wnf_omega
        have hplEq : pl = BitVec.ofNat 64 (encodeCecProbOf p).length := by c0_grind
        have hEnd : pp + pl = workPtr + BitVec.ofNat 64 (pre ++ encodeCecProbOf p).length := by
          rw [hPp, hplEq, List.length_append, ptr_add_ofNat_assoc]
        have hJoin : (bytesMem workPtr pre ⋆ bytesMem pp (encodeCecProbOf p) ⋆
            bytesMem (pp + pl) post) =
            bytesMem workPtr (pre ++ encodeCecProbOf p ++ post) := by
          rw [bytesMem_join hPp, bytesMem_join hEnd]
        sym =>
          fsteps
          · ftactic =>
              refine hQ 0#64 (pre ++ encodeCecProbOf p ++ post) m1 (by simp; omega)
                (Or.inr rfl) (fun h => absurd h (by decide)) ?_
              rw [← hJoin] at *
              framecalc using hm1
          · ftactic =>
              have hPostGt : 8 < post.length := by c0_grind
              obtain ⟨cw, padBs, tailBs, hCw, hRestLen, hmSplit, hRejoin⟩ :=
                wc_cec_check_tail_split hPl hPp hLen hFit hPostGt (by framecalc using hm1 :
                  (bytesMem workPtr pre ⋆ bytesMem pp (encodeCecProbOf p) ⋆
                    bytesMem (pp + pl) post ⋆
                    (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R)) m1)
              rw [hCw]
              apply wp_call_of_spec; apply hCheck
              dsimp only [vals, Arg.val]
              refine ⟨encodeCecProbOf p, [], tailBs,
                bytesMem workPtr pre ⋆ bytesMem (pp + pl) padBs ⋆
                  bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R,
                hPl.symm, rfl, hRestLen,
                by rw [bytesMem_nil, Std.ExtHashMap.sep_emp]; fperm hmSplit, ?_⟩
              intro resC rest' m2 hRest' _ hAcc _ hm2
              rw [bytesMem_nil, Std.ExtHashMap.sep_emp] at hm2
              obtain ⟨hTotL, hm2j⟩ := hRejoin rest' m2 hRest' (by fperm hm2)
              have hm2' : (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆
                  bytesMem workPtr (pre ++ encodeCecProbOf p ++ (padBs ++ rest')) ⋆ R) m2 := by
                fperm hm2j
              sym =>
                fsteps
                · ftactic =>
                    refine hQ 20#64 _ m2 hTotL (Or.inl rfl) (fun _ => ?_) hm2'
                    obtain ⟨p', hP', hMeq⟩ := hAcc ‹resC = 20#64›
                    rw [hRound, Option.some.injEq] at hP'; subst hP'
                    exact ⟨g, ci, p, hP, hCi, hProb, hMeq⟩
                · ftactic =>
                    exact hQ 0#64 _ m2 hTotL (Or.inr rfl)
                      (fun h => absurd h (by decide)) hm2'

/-! ## 2. Canonical `28`-Row Specification Table & `ModuleOk` -/

/-- Own `27`-row specification table matching `aigIndInvModule.fns` 1-to-1. -/
@[expose] public def aigIndInvOwnSpecs : List SpecEntry :=
  wcBaseAigSpecs ++
    [ ⟨"ii_rd32", [i64, i64], [i32], iiRd32Spec, true⟩
    , ⟨"ii_init", [i64, i64, i64, i64, i64, i64], [i64], iiInitSpec, true⟩
    , ⟨"ii_scan_clause", [i64, i64, i32], [.bool], iiScanClauseSpec, true⟩
    , ⟨"ii_scan_inv", [i64, i32], [.bool, i64], iiScanInvSpec, true⟩
    , ⟨"ii_setup", [i64], [i64], iiSetupSpec, true⟩
    , ⟨"ii_copy_ands", [i64, i64], [], iiCopyAndsSpec, true⟩
    , ⟨"ii_emit_cur_clause", [i64, i64, i64, i32, i32], [i32], iiEmitCurClauseSpec, true⟩
    , ⟨"ii_emit_cur_inv", [i64, i64, i32], [i32, i32], iiEmitCurInvSpec, true⟩
    , ⟨"ii_emit_cons_bad", [i64, i64, i32, i32], [i32, i32], iiEmitConsBadSpec, true⟩
    , ⟨"ii_emit_nxt_clause", [i64, i64, i64, i32, i32, i32], [i32], iiEmitNxtClauseSpec, true⟩
    , ⟨"ii_emit_nxt_inv", [i64, i64, i32, i32], [], iiEmitNxtInvSpec, true⟩
    , ⟨"ii_build", [i64, i64, i64, i64, i64, i64], [.bool, i64, i64], iiBuildSpec, true⟩
    , ⟨"aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        aigerIndInvCheckBytesSpec, true⟩ ]

/-- Full `28`-row canonical table for `aigIndInvModule` (`27` own + extern `cec_check_bytes`). -/
@[expose] public def aigIndInvSpecs : List SpecEntry :=
  aigIndInvOwnSpecs ++
    [ ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

/-- Canonical `Env` for `aigIndInvModule`. -/
@[expose] public def aigIndInvEnv : Env := Env.ofTable aigIndInvSpecs

public theorem aigIndInvSpecs_nodup : (aigIndInvSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem aigIndInv_ownImpl :
    TableImpl aigIndInvEnv aigIndInvModule.fns aigIndInvOwnSpecs := by
  have hSat : aigIndInvEnv.Sat aigIndInvSpecs := Env.Sat.ofTable_self aigIndInvSpecs_nodup
  have hFns : aigIndInvModule.fns =
      (ii_reused_hdr_fns ++ ii_reused_fd19_fns ++ wc_aig_fns) ++
      (ii_core_fns ++ [aiger_indinv_check_bytes]) := by
    simp only [aigIndInvModule, aigIndInvFns, aigIndInvBuildFns, List.append_assoc]
  rw [hFns]
  refine TableImpl.append (wcBaseAig_tableImpl (tail := aigIndInvSpecs.drop 14) hSat) rfl ?_
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, ii_rd32_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_init_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_scan_clause_wp aigIndInvEnv (wc_tbl_has_at hSat 14)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_scan_inv_wp aigIndInvEnv
        (wc_tbl_has_at hSat 14) (wc_tbl_has_at hSat 16)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_setup_wp aigIndInvEnv (wc_tbl_has_at hSat 14) (wc_tbl_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_copy_ands_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_cur_clause_wp aigIndInvEnv (wc_tbl_has_at hSat 14)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_cur_inv_wp aigIndInvEnv
        (wc_tbl_has_at hSat 14) (wc_tbl_has_at hSat 20)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_cons_bad_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_nxt_clause_wp aigIndInvEnv (wc_tbl_has_at hSat 14)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_nxt_inv_wp aigIndInvEnv
        (wc_tbl_has_at hSat 14) (wc_tbl_has_at hSat 23)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_build_wp aigIndInvEnv
        (wc_tbl_has_at hSat 15) (wc_tbl_has_at hSat 7) (wc_tbl_has_at hSat 8)
        (wc_tbl_has_at hSat 13) (wc_tbl_has_at hSat 18) (wc_tbl_has_at hSat 19)
        (wc_tbl_has_at hSat 21) (wc_tbl_has_at hSat 22) (wc_tbl_has_at hSat 24)⟩
    , ⟨⟨rfl, rfl, rfl⟩, aiger_indinv_check_bytes_wp aigIndInvEnv
        (wc_tbl_has_at hSat 25) (wc_tbl_has_at hSat 27)⟩
    , trivial ⟩

/-- All `27` C0 functions of `aigIndInvModule` implement `aigIndInvSpecs`. -/
public theorem aigIndInv_tableImpl : TableImpl aigIndInvEnv aigIndInvModule.fns aigIndInvSpecs := by
  simpa only [aigIndInvSpecs, List.append_nil] using
    TableImpl.append (f₂ := []) (r₂ := [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cecCheckBytesSpec, true⟩]) aigIndInv_ownImpl
      (show aigIndInvModule.fns.length = aigIndInvOwnSpecs.length from rfl) trivial

private theorem aigIndInvModule_fns_nodup : (aigIndInvModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic aigIndInvModule_checkAcyclic

/-- Closed-to-extern `ModuleOk` certificate for `aigIndInvModule` (sole extern
`cec_check_bytes`). -/
public theorem aigIndInv_moduleOk : ModuleOk aigIndInvEnv aigIndInvModule :=
  Module.moduleOk_of_checkAcyclic aigIndInvModule_checkAcyclic aigIndInvFns_wf
    (Env.ofTable_sound aigIndInvModule_fns_nodup aigIndInv_tableImpl)

/-- Top-level `Fn` of `aiger_indinv_check_bytes` (last slot of `aigIndInvModule.fns`). -/
@[expose] public def aigIndInvFn : Fn :=
  ⟨"aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    aiger_indinv_check_bytes_body⟩

public theorem aigIndInvModule_fns_split :
    aigIndInvModule.fns = aigIndInvBuildFns ++ [aigIndInvFn] := rfl

public theorem aigIndInvFn_mem : aigIndInvFn ∈ aigIndInvModule.fns := by
  rw [aigIndInvModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self

end LeanQbe.T.Examples.Cec.IndInv.Proofs.Full
