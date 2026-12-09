/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterC
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterD
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.InitCtx
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiter

/-!
# Front-Door Module Composition & End-to-End `TraceEquiv` Bridge (`FrontDoor/Proofs/Full.lean`)

Composes all verified C0 front-door stages into `cecFrontDoorReducer_moduleOk`,
`cecFrontDoorPair_moduleOk`, `cec_build_aiger_step_miter_implies_traceEquiv`, and
`cec_check_aiger_pair_implies_traceEquiv` via `FrontDoor.SharedSpine` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header (fd_hdr_fns)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine

/-! ## 1. Canonical Specification Tables & Environments -/

@[expose] public def fdReducerSpecs : List SpecEntry :=
  fdHeaderSpecs ++
    [ ⟨"fd_parse_aig_hdr", [i64, i32], [.bool], fdParseAigHdrSpec, true⟩ ] ++
    fdRemapSpecs ++
    [ ⟨"fd_parse_latches", [i64, i32], [.bool], fdParseLatchesSpec, true⟩
    , ⟨"fd_parse_outs", [i64, i32], [.bool], fdParseOutsSpec, true⟩
    , ⟨"fd_emit_ands", [i64, i32], [.bool], fdEmitAndsSpec, true⟩ ] ++
    fdMiterStageSpecs ++
    [ ⟨"fd_init_ctx", [i64], [i64], fdInitCtxSpec, true⟩
    , ⟨"cec_build_aiger_step_miter", [i64], [i64], cecBuildAigerStepMiterSpec, true⟩ ]

@[expose] public def fdPairOwnSpecs : List SpecEntry :=
  fdPairOwnSpecsOf fdReducerSpecs "cec_check_aiger_pair" cecCheckAigerPairSpec

@[expose] public def fdPairSpecs : List SpecEntry :=
  fdPairSpecsOf fdReducerSpecs "cec_check_aiger_pair" cecCheckAigerPairSpec

@[expose] public def fdReducerEnv : Env := Env.ofTable fdReducerSpecs
@[expose] public def fdPairEnv : Env := Env.ofTable fdPairSpecs
@[expose] public def fdReducerPre : List Fn := cecFrontDoorReducerModule.fns.take 18

@[expose] public def cecBuildAigerStepMiterFn : Fn :=
  ⟨"cec_build_aiger_step_miter", [i64], [i64], cec_build_aiger_step_miter_body⟩

@[expose] public def fdReducerSolvedEnv : Env :=
  Env.restrict fdReducerEnv (fdReducerPre.map Fn.sig)

@[expose] public def cecCheckAigerPairFn : Fn :=
  ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cec_check_aiger_pair_body⟩

@[expose] public def fdPairSolvedEnv : Env :=
  Env.restrict fdPairEnv
    (cecFrontDoorReducerModule.fns.map Fn.sig ++ cecFrontDoorPairExterns.map Extern.sig)

/-! ## 2. Structural Table & Module Soundness Proofs -/

public theorem fdReducerSpecs_nodup : (fdReducerSpecs.map SpecEntry.name).Nodup := by decide
public theorem fdPairSpecs_nodup : (fdPairSpecs.map SpecEntry.name).Nodup := by decide

public theorem fdReducerEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fdReducerSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fdReducerEnv e.name e.as e.rs xs m Q X :=
  fdEnv_row_at fdReducerSpecs_nodup i e hi hno

public theorem fdPairEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fdPairSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fdPairEnv e.name e.as e.rs xs m Q X :=
  fdEnv_row_at fdPairSpecs_nodup i e hi hno

private theorem fdReducerCert :
    ∀ Γ : Env, Γ.Sat fdReducerSpecs → TableImpl Γ cecFrontDoorReducerModule.fns fdReducerSpecs := by
  intro Γ hSat
  refine tableImpl_append_len (f₁ := fd_hdr_fns) (r₁ := fdHeaderSpecs) rfl
    (fdHeaderCert Γ (fd_has_at hSat 0)) ?_
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_parse_aig_hdr_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_remap_gold_lit_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_remap_impl_lit_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_parse_latches_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_parse_outs_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_ands_wp Γ (fd_has_at hSat 1) (fd_has_at hSat 5)
        (fd_has_at hSat 7) (fd_has_at hSat 8)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_scan_rmap_wp Γ (fd_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_setup_layout_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_fill_tables_wp Γ (fd_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_po_pairs_wp Γ (fd_has_at hSat 1) (fd_has_at hSat 7)
        (fd_has_at hSat 8)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_latch_pairs_wp Γ (fd_has_at hSat 0) (fd_has_at hSat 1)
        (fd_has_at hSat 7) (fd_has_at hSat 8)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_init_ctx_wp Γ (fd_has_at hSat 6) (fd_has_at hSat 12)
        (fd_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, cec_build_aiger_step_miter_wp Γ (fd_has_at hSat 17) (fd_has_at hSat 14)
        (fd_has_at hSat 9) (fd_has_at hSat 10) (fd_has_at hSat 11)
        (fd_has_at hSat 15) (fd_has_at hSat 16)⟩
    , trivial ⟩

public theorem cecFrontDoorReducer_tableImpl :
    TableImpl fdReducerEnv cecFrontDoorReducerModule.fns fdReducerSpecs :=
  fdReducerCert fdReducerEnv (Env.Sat.ofTable_self fdReducerSpecs_nodup)

public theorem cecFrontDoorReducer_moduleOk :
    ModuleOk fdReducerEnv cecFrontDoorReducerModule :=
  fdModuleOk_of_tableImpl cecFrontDoorReducerModule_checkAcyclic
    cecFrontDoorReducerFns_wf cecFrontDoorReducer_tableImpl

public theorem cecFrontDoorPair_tableImpl :
    TableImpl fdPairEnv cecFrontDoorPairModule.fns fdPairSpecs :=
  fdPair_tableImpl_of_cert rfl fdPairSpecs_nodup rfl rfl fdReducerCert fun hSatAll =>
    ⟨⟨⟨rfl, rfl, rfl⟩,
      cec_check_aiger_pair_wp fdPairEnv (fd_has_at hSatAll 18) (fd_has_at hSatAll 20)⟩,
     trivial⟩

public theorem cecFrontDoorPair_moduleOk :
    ModuleOk fdPairEnv cecFrontDoorPairModule :=
  fdModuleOk_of_tableImpl cecFrontDoorPairModule_checkAcyclic
    cecFrontDoorPairFns_wf cecFrontDoorPair_tableImpl

public theorem cecFrontDoorReducerModule_fns_split :
    cecFrontDoorReducerModule.fns = fdReducerPre ++ [cecBuildAigerStepMiterFn] := rfl

public theorem cecFrontDoorPairModule_fns_split :
    cecFrontDoorPairModule.fns = cecFrontDoorReducerModule.fns ++ [cecCheckAigerPairFn] := rfl

/-! ## 3. End-to-End Reducer & Pair-Checker Composition to `TraceEquiv` -/

public theorem fd_stepMiter_buf_implies_traceEquiv
    {aig0Bs aig1Bs rmapBs cec2Buf : List UInt8}
    {g0 g1 : AigerSeq} {rm : RMap} {p p' : CecProb}
    (hP0 : parseAigerSeq aig0Bs = some g0) (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hProb : buildStepMiterProb g0 g1 rm = some p) (hBuf : cec2Buf = encodeCecProbOf p)
    (hParse : parseCecProb cec2Buf = some p') (hMiter : MiterEquiv p'.toMiter)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L (parseRMap_wf hRm)).Rel :=
  stepMiter_buf_implies_traceEquiv_of_wf (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
    hRm hProb hBuf hParse hMiter hIn hOut

public theorem cec_build_aiger_step_miter_implies_traceEquiv
    (descPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdBuildMem descPtr d aig0Bs aig1Bs rmapBs workBs ⋆ R) m) :
    Func.wp fdReducerSolvedEnv cec_build_aiger_step_miter_body (descPtr, ()) m
      (fdBuildStepMiterPost descPtr d aig0Bs aig1Bs rmapBs R
        (FdBuildTraceOk aig0Bs aig1Bs rmapBs)) fdNoXPost := by
  refine fd_restrict_wp_of_row cecFrontDoorReducer_moduleOk fdReducerSpecs_nodup
    cecFrontDoorReducerModule_fns_split 18 rfl
    (fd_build_spec_strengthen descPtr d aig0Bs aig1Bs rmapBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hWCapLen hm ?_)
  rintro res workBs' ⟨g0, g1, rm, p, hResLe, _, _, hP0, hP1, hRm, hProb, hTake⟩
  have hrm := parseRMap_wf hRm
  have hProbWf := buildStepMiterProb_wf (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1) hrm hProb
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨g0, g1, rm, p, hrm, hResLe, hP0, hP1, hRm, hProb,
    by rw [hTake]; exact parseCecProb_encodeCecProbOf hProbWf, hI, hO, fun _ hParse' hMiter =>
      ⟨hI.symm, hO.symm,
        fd_stepMiter_buf_implies_traceEquiv hP0 hP1 hRm hProb hTake hParse' hMiter
          hI.symm hO.symm⟩⟩

public theorem cec_check_aiger_pair_implies_traceEquiv
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m) :
    Func.wp fdPairSolvedEnv cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs R
        (FdAcceptTrace aig0Bs aig1Bs rmapBs) (FdMiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      fdNoXPost :=
  fd_restrict_wp_of_row cecFrontDoorPair_moduleOk fdPairSpecs_nodup
    cecFrontDoorPairModule_fns_split 19 rfl
    (fd_pair_spec_strengthen descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm fd_acceptTrace_of_miterEquiv)

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
