/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.StepMiter
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterC
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterD
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.CheckReset
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.InitCtx
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.ReuseParse
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.ReuseAnds
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.StepMiter

/-!
# AIGER 1.9 Front-Door Module Composition & End-to-End `TraceEquiv` Bridge

Composes all verified C0 front-door stages in `FrontDoor19` into `cecFd19Reducer_moduleOk`,
`cecFd19Pair_moduleOk`, `cec_build_aiger19_step_miter_implies_traceEquiv`, and
`cec_check_aiger19_pair_implies_traceEquiv` via `FrontDoor.SharedSpine` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header (fd_hdr_fns)
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

/-! ## 1. Canonical Specification Tables & Environments -/

@[expose] public def fd19ReducerSpecs : List SpecEntry :=
  fdHeaderSpecs ++
    [ ⟨"fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32], fd19HdrTailSpec, true⟩
    , ⟨"fd19_hdr_field", [i64, i64, i32], [.bool, i64, i32], fd19HdrFieldSpec, true⟩
    , ⟨"fd19_parse_hdr", [i64, i32], [.bool], fd19ParseHdrSpec, true⟩
    , ⟨"fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64], fd19SkipLitsSpec, true⟩
    , ⟨"fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64], fd19SumSizesSpec, true⟩
    , ⟨"fd19_skip_props", [i64, i32], [.bool], fd19SkipPropsSpec, true⟩ ] ++
    fdRemapSpecs ++
    [ ⟨"fd_parse_latches", [i64, i32], [.bool], fd19ParseLatchesSpec, true⟩
    , ⟨"fd_parse_outs", [i64, i32], [.bool], fd19ParseOutsSpec, true⟩
    , ⟨"fd_emit_ands", [i64, i32], [.bool], fd19EmitAndsSpec, true⟩ ] ++
    fdMiterStageSpecs ++
    [ ⟨"fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32], fd19LatchRstSpec, true⟩
    , ⟨"fd19_scan_gold_resets", [i64], [.bool], fd19ScanGoldResetsSpec, true⟩
    , ⟨"fd19_check_resets", [i64], [.bool], fd19CheckResetsSpec, true⟩
    , ⟨"fd19_init_ctx", [i64], [i64], fd19InitCtxSpec, true⟩
    , ⟨"cec_build_aiger19_step_miter", [i64], [i64], cecBuildAiger19StepMiterSpec, true⟩ ]

@[expose] public def fd19PairOwnSpecs : List SpecEntry :=
  fdPairOwnSpecsOf fd19ReducerSpecs "cec_check_aiger19_pair" cecCheckAiger19PairSpec

@[expose] public def fd19PairSpecs : List SpecEntry :=
  fdPairSpecsOf fd19ReducerSpecs "cec_check_aiger19_pair" cecCheckAiger19PairSpec

@[expose] public def fd19ReducerEnv : Env := Env.ofTable fd19ReducerSpecs
@[expose] public def fd19PairEnv : Env := Env.ofTable fd19PairSpecs
@[expose] public def fd19ReducerPre : List Fn := cecFd19ReducerModule.fns.take 26

@[expose] public def cecBuildAiger19StepMiterFn : Fn :=
  ⟨"cec_build_aiger19_step_miter", [i64], [i64], cec_build_aiger19_step_miter_body⟩

@[expose] public def fd19ReducerSolvedEnv : Env :=
  Env.restrict fd19ReducerEnv (fd19ReducerPre.map Fn.sig)

@[expose] public def cecCheckAiger19PairFn : Fn :=
  ⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cec_check_aiger19_pair_body⟩

@[expose] public def fd19PairSolvedEnv : Env :=
  Env.restrict fd19PairEnv
    (cecFd19ReducerModule.fns.map Fn.sig ++ cecFd19PairExterns.map Extern.sig)

/-! ## 2. Structural Table & Module Soundness Proofs -/

public theorem fd19ReducerSpecs_nodup : (fd19ReducerSpecs.map SpecEntry.name).Nodup := by decide
public theorem fd19PairSpecs_nodup : (fd19PairSpecs.map SpecEntry.name).Nodup := by decide

public theorem fd19ReducerEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fd19ReducerSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fd19ReducerEnv e.name e.as e.rs xs m Q X :=
  fdEnv_row_at fd19ReducerSpecs_nodup i e hi hno

public theorem fd19PairEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fd19PairSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fd19PairEnv e.name e.as e.rs xs m Q X :=
  fdEnv_row_at fd19PairSpecs_nodup i e hi hno

private theorem fd19ReducerCert :
    ∀ Γ : Env, Γ.Sat fd19ReducerSpecs → TableImpl Γ cecFd19ReducerModule.fns fd19ReducerSpecs := by
  intro Γ hSat
  refine tableImpl_append_len (f₁ := fd_hdr_fns) (r₁ := fdHeaderSpecs) rfl
    (fdHeaderCert Γ (fd_has_at hSat 0)) ?_
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_tail_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_field_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)
        (fd_has_at hSat 6)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_parse_hdr_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)
        (fd_has_at hSat 6)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_lits_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_sum_sizes_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_props_wp Γ (fd_has_at hSat 7) (fd_has_at hSat 9)
        (fd_has_at hSat 10)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_remap_gold_lit_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_remap_impl_lit_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_parse_latches_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_parse_outs_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_emit_ands_wp Γ (fd_has_at hSat 1) (fd_has_at hSat 5)
        (fd_has_at hSat 12) (fd_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_scan_rmap_wp Γ (fd_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_setup_layout_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_fill_tables_wp Γ (fd_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_po_pairs_wp Γ (fd_has_at hSat 1) (fd_has_at hSat 12)
        (fd_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_latch_pairs_wp Γ (fd_has_at hSat 0) (fd_has_at hSat 1)
        (fd_has_at hSat 12) (fd_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_latch_rst_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_scan_gold_resets_wp Γ (fd_has_at hSat 22)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_check_resets_wp Γ (fd_has_at hSat 0) (fd_has_at hSat 22)
        (fd_has_at hSat 23)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_init_ctx_wp Γ (fd_has_at hSat 8) (fd_has_at hSat 17)
        (fd_has_at hSat 18) (fd_has_at hSat 24)⟩
    , ⟨⟨rfl, rfl, rfl⟩, cec_build_aiger19_step_miter_wp Γ (fd_has_at hSat 25)
        (fd_has_at hSat 19) (fd_has_at hSat 14) (fd_has_at hSat 15)
        (fd_has_at hSat 11) (fd_has_at hSat 16) (fd_has_at hSat 20)
        (fd_has_at hSat 21)⟩
    , trivial ⟩

public theorem cecFd19Reducer_tableImpl :
    TableImpl fd19ReducerEnv cecFd19ReducerModule.fns fd19ReducerSpecs :=
  fd19ReducerCert fd19ReducerEnv (Env.Sat.ofTable_self fd19ReducerSpecs_nodup)

public theorem cecFd19Reducer_moduleOk :
    ModuleOk fd19ReducerEnv cecFd19ReducerModule :=
  fdModuleOk_of_tableImpl cecFd19ReducerModule_checkAcyclic
    cecFd19ReducerFns_wf cecFd19Reducer_tableImpl

public theorem cecFd19Pair_tableImpl :
    TableImpl fd19PairEnv cecFd19PairModule.fns fd19PairSpecs :=
  fdPair_tableImpl_of_cert rfl fd19PairSpecs_nodup rfl rfl fd19ReducerCert fun hSatAll =>
    ⟨⟨⟨rfl, rfl, rfl⟩,
      cec_check_aiger19_pair_wp fd19PairEnv (fd_has_at hSatAll 26) (fd_has_at hSatAll 28)⟩,
     trivial⟩

public theorem cecFd19Pair_moduleOk :
    ModuleOk fd19PairEnv cecFd19PairModule :=
  fdModuleOk_of_tableImpl cecFd19PairModule_checkAcyclic
    cecFd19PairFns_wf cecFd19Pair_tableImpl

public theorem cecFd19ReducerModule_fns_split :
    cecFd19ReducerModule.fns = fd19ReducerPre ++ [cecBuildAiger19StepMiterFn] := rfl

public theorem cecFd19PairModule_fns_split :
    cecFd19PairModule.fns = cecFd19ReducerModule.fns ++ [cecCheckAiger19PairFn] := rfl

/-! ## 3. End-to-End Reducer & Pair-Checker Composition to `TraceEquiv` -/

public theorem fd19_stepMiter_buf_implies_traceEquiv
    {aig0Bs aig1Bs rmapBs cec2Buf : List UInt8}
    {h0 h1 : Aiger19} {rm : RMap} {p p' : CecProb}
    (hP0 : parseAiger19 aig0Bs = some h0) (hP1 : parseAiger19 aig1Bs = some h1)
    (hRm : parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm)
    (hProb : buildStepMiterProb h0.base h1.base rm = some p) (hBuf : cec2Buf = encodeCecProbOf p)
    (hParse : parseCecProb cec2Buf = some p') (hMiter : MiterEquiv p'.toMiter)
    (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O) :
    TraceEquiv (h0.base.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr h0.base.L h1.base.L (parseRMap_wf hRm)).Rel :=
  stepMiter_buf_implies_traceEquiv_of_wf (parseAiger19_wf hP0).base_wf
    (parseAiger19_wf hP1).base_wf hRm hProb hBuf hParse hMiter hIn hOut

public theorem cec_build_aiger19_step_miter_implies_traceEquiv
    (descPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdBuildMem descPtr d aig0Bs aig1Bs rmapBs workBs ⋆ R) m) :
    Func.wp fd19ReducerSolvedEnv cec_build_aiger19_step_miter_body (descPtr, ()) m
      (fdBuildStepMiterPost descPtr d aig0Bs aig1Bs rmapBs R
        (Fd19BuildTraceOk aig0Bs aig1Bs rmapBs)) fdNoXPost := by
  refine fd_restrict_wp_of_row cecFd19Reducer_moduleOk fd19ReducerSpecs_nodup
    cecFd19ReducerModule_fns_split 26 rfl
    (fd_build_spec_strengthen descPtr d aig0Bs aig1Bs rmapBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hWCapLen hm ?_)
  rintro res workBs' ⟨h0, h1, rm, p, hResLe, _, _, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hTake⟩
  have hrm := parseRMap_wf hRm
  have hProbWf :=
    buildStepMiterProb_wf (parseAiger19_wf hP0).base_wf (parseAiger19_wf hP1).base_wf hrm hProb
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨h0, h1, rm, p, hrm, hResLe, hP0, hP1, hC0, hC1, hRm, hRst, hProb,
    by rw [hTake]; exact parseCecProb_encodeCecProbOf hProbWf, hI, hO, fun _ hParse' hMiter =>
      ⟨hI.symm, hO.symm,
        fd19_stepMiter_buf_implies_traceEquiv hP0 hP1 hRm hProb hTake hParse' hMiter
          hI.symm hO.symm⟩⟩

public theorem cec_check_aiger19_pair_implies_traceEquiv
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m) :
    Func.wp fd19PairSolvedEnv cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs R
        (Fd19AcceptTrace aig0Bs aig1Bs rmapBs)
        (Fd19MiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      fdNoXPost :=
  fd_restrict_wp_of_row cecFd19Pair_moduleOk fd19PairSpecs_nodup
    cecFd19PairModule_fns_split 27 rfl
    (fd_pair_spec_strengthen descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm fd19_acceptTrace_of_miterEquiv)

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
