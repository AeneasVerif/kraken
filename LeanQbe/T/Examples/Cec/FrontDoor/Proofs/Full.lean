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

Composes all verified C0 front-door stages into:
1. `cecFrontDoorReducer_moduleOk : ModuleOk fdReducerEnv cecFrontDoorReducerModule` (`19` fns,
   `externs := []`, `exits := []`, zero Kissat/Kitten dependencies).
2. `cecFrontDoorPair_moduleOk : ModuleOk fdPairEnv cecFrontDoorPairModule` (`20` own fns +
   extern `cec_check_bytes`).
3. `cec_build_aiger_step_miter_implies_traceEquiv` &
   `cec_check_aiger_pair_implies_traceEquiv`: end-to-end semantic composition from verified C0
   front-door execution + `CEC2` check (`MiterEquiv`) to full sequential `TraceEquiv`
   (`set_option framecalc.check true`, `<= std3`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs

/-! ## 1. Canonical Specification Tables & Environments -/

/-- Canonical `19`-row specification table matching `cecFrontDoorReducerModule.fns` 1-to-1. -/
@[expose] public def fdReducerSpecs : List SpecEntry :=
  [ ⟨"fd_rd32", [i64], [i32], fdRd32Spec, true⟩
  , ⟨"fd_wr32", [i64, i32], [], fdWr32Spec, true⟩
  , ⟨"fd_rd32_at", [i64, i64, i64], [.bool, i32], fdRd32AtSpec, true⟩
  , ⟨"fd_pch", [i64, i64, i64, i8], [.bool, i64], fdPchSpec, true⟩
  , ⟨"fd_pnum", [i64, i64, i64], [.bool, i64, i32], fdPnumSpec, true⟩
  , ⟨"fd_pvarint", [i64, i64, i64], [.bool, i64, i32], fdPvarintSpec, true⟩
  , ⟨"fd_parse_aig_hdr", [i64, i32], [.bool], fdParseAigHdrSpec, true⟩
  , ⟨"fd_remap_gold_lit", [i64, i32], [i32], fdRemapGoldLitSpec, true⟩
  , ⟨"fd_remap_impl_lit", [i64, i32], [i32], fdRemapImplLitSpec, true⟩
  , ⟨"fd_parse_latches", [i64, i32], [.bool], fdParseLatchesSpec, true⟩
  , ⟨"fd_parse_outs", [i64, i32], [.bool], fdParseOutsSpec, true⟩
  , ⟨"fd_emit_ands", [i64, i32], [.bool], fdEmitAndsSpec, true⟩
  , ⟨"fd_scan_rmap", [i64], [.bool], fdScanRmapSpec, true⟩
  , ⟨"fd_setup_layout", [i64], [.bool], fdSetupLayoutSpec, true⟩
  , ⟨"fd_fill_tables", [i64], [], fdFillTablesSpec, true⟩
  , ⟨"fd_emit_po_pairs", [i64], [], fdEmitPoPairsSpec, true⟩
  , ⟨"fd_emit_latch_pairs", [i64], [], fdEmitLatchPairsSpec, true⟩
  , ⟨"fd_init_ctx", [i64], [i64], fdInitCtxSpec, true⟩
  , ⟨"cec_build_aiger_step_miter", [i64], [i64], cecBuildAigerStepMiterSpec, true⟩ ]

/-- Own `20`-row specification table matching `cecFrontDoorPairModule.fns` 1-to-1. -/
@[expose] public def fdPairOwnSpecs : List SpecEntry :=
  fdReducerSpecs ++
    [ ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cecCheckAigerPairSpec, true⟩ ]

/-- Full `21`-row canonical table for `cecFrontDoorPairModule` (`20` own + `cec_check_bytes`). -/
@[expose] public def fdPairSpecs : List SpecEntry :=
  fdPairOwnSpecs ++
    [ ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

/-- Canonical `Env` for `cecFrontDoorReducerModule`. -/
@[expose] public def fdReducerEnv : Env := Env.ofTable fdReducerSpecs

/-- Canonical `Env` for `cecFrontDoorPairModule`. -/
@[expose] public def fdPairEnv : Env := Env.ofTable fdPairSpecs

/-- Internal `18`-fn callee prefix before `cec_build_aiger_step_miter`. -/
@[expose] public def fdReducerPre : List Fn :=
  cecFrontDoorReducerModule.fns.take 18

/-- Top-level reducer `Fn` matching slot `18` of `cecFrontDoorReducerModule.fns`. -/
@[expose] public def cecBuildAigerStepMiterFn : Fn :=
  ⟨"cec_build_aiger_step_miter", [i64], [i64], cec_build_aiger_step_miter_body⟩

/-- Restricted `Env` visible to `cec_build_aiger_step_miter`. -/
@[expose] public def fdReducerSolvedEnv : Env :=
  Env.restrict fdReducerEnv (fdReducerPre.map Fn.sig)

/-- Top-level pair-checker `Fn` matching slot `19` of `cecFrontDoorPairModule.fns`. -/
@[expose] public def cecCheckAigerPairFn : Fn :=
  ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cec_check_aiger_pair_body⟩

/-- Restricted `Env` visible to `cec_check_aiger_pair` (`19` internal + `cec_check_bytes`). -/
@[expose] public def fdPairSolvedEnv : Env :=
  Env.restrict fdPairEnv
    (cecFrontDoorReducerModule.fns.map Fn.sig ++ cecFrontDoorPairExterns.map Extern.sig)

/-! ## 2. Structural Table & Module Soundness Proofs -/

public theorem fdReducerSpecs_nodup : (fdReducerSpecs.map SpecEntry.name).Nodup := by
  show ([ "fd_rd32", "fd_wr32", "fd_rd32_at", "fd_pch", "fd_pnum", "fd_pvarint"
    , "fd_parse_aig_hdr", "fd_remap_gold_lit", "fd_remap_impl_lit", "fd_parse_latches"
    , "fd_parse_outs", "fd_emit_ands", "fd_scan_rmap", "fd_setup_layout", "fd_fill_tables"
    , "fd_emit_po_pairs", "fd_emit_latch_pairs", "fd_init_ctx"
    , "cec_build_aiger_step_miter" ] : List String).Nodup
  decide

public theorem fdPairSpecs_nodup : (fdPairSpecs.map SpecEntry.name).Nodup := by
  show ([ "fd_rd32", "fd_wr32", "fd_rd32_at", "fd_pch", "fd_pnum", "fd_pvarint"
    , "fd_parse_aig_hdr", "fd_remap_gold_lit", "fd_remap_impl_lit", "fd_parse_latches"
    , "fd_parse_outs", "fd_emit_ands", "fd_scan_rmap", "fd_setup_layout", "fd_fill_tables"
    , "fd_emit_po_pairs", "fd_emit_latch_pairs", "fd_init_ctx"
    , "cec_build_aiger_step_miter", "cec_check_aiger_pair"
    , "cec_check_bytes" ] : List String).Nodup
  decide

public theorem fdReducerEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fdReducerSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fdReducerEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) fdReducerSpecs_nodup (hno xs m Q X h)

public theorem fdPairEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fdPairSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fdPairEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) fdPairSpecs_nodup (hno xs m Q X h)

private theorem fd_has_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (i : Nat) {n : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : tbl[i]? = some ⟨n, as, rs, S, true⟩ := by rfl)
    (hX : Spec.XFree S := by xfree) :
    Γ.Has n S :=
  hSat.has (List.mem_of_getElem? hi) hX

private theorem fdReducerCert :
    ∀ Γ : Env, Γ.Sat fdReducerSpecs → TableImpl Γ cecFrontDoorReducerModule.fns fdReducerSpecs := by
  intro Γ hSat
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_rd32_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_wr32_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_rd32_at_wp Γ (fd_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pch_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pnum_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pvarint_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_parse_aig_hdr_wp Γ (fd_has_at hSat 3) (fd_has_at hSat 4)⟩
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

private theorem cecFrontDoorReducerModule_fns_nodup :
    (cecFrontDoorReducerModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic cecFrontDoorReducerModule_checkAcyclic

private theorem cecFrontDoorPairModule_fns_nodup :
    (cecFrontDoorPairModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic cecFrontDoorPairModule_checkAcyclic

private theorem tableImpl_append_trailing {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ =>
    ⟨h, tableImpl_append_trailing (Nat.succ.inj hl) t⟩

private theorem tableImpl_append_len {Γ : Env} :
    ∀ {f₁ f₂ : List Fn} {r₁ r₂ : List SpecEntry},
      f₁.length = r₁.length →
      TableImpl Γ f₁ r₁ → TableImpl Γ f₂ r₂ → TableImpl Γ (f₁ ++ f₂) (r₁ ++ r₂)
  | [], _, [], _, _, _, h₂ => h₂
  | _ :: _, _, _ :: _, _, hl, ⟨h, t⟩, h₂ =>
    ⟨h, tableImpl_append_len (Nat.succ.inj hl) t h₂⟩
  | [], _, _ :: _, _, hl, _, _ => nomatch hl
  | _ :: _, _, [], _, hl, _, _ => nomatch hl

/-- All `19` C0 functions of `cecFrontDoorReducerModule` implement `fdReducerSpecs`. -/
public theorem cecFrontDoorReducer_tableImpl :
    TableImpl fdReducerEnv cecFrontDoorReducerModule.fns fdReducerSpecs :=
  fdReducerCert fdReducerEnv (Env.Sat.ofTable_self fdReducerSpecs_nodup)

/-- Closed `ModuleOk` certificate for `cecFrontDoorReducerModule` (`externs := []`). -/
public theorem cecFrontDoorReducer_moduleOk :
    ModuleOk fdReducerEnv cecFrontDoorReducerModule :=
  Module.moduleOk_of_checkAcyclic cecFrontDoorReducerModule_checkAcyclic
    cecFrontDoorReducerFns_wf
    (Env.ofTable_sound cecFrontDoorReducerModule_fns_nodup cecFrontDoorReducer_tableImpl)

/-- All `20` C0 functions of `cecFrontDoorPairModule` implement `fdPairSpecs`. -/
public theorem cecFrontDoorPair_tableImpl :
    TableImpl fdPairEnv cecFrontDoorPairModule.fns fdPairSpecs := by
  have hSatAll : fdPairEnv.Sat fdPairSpecs := Env.Sat.ofTable_self fdPairSpecs_nodup
  have hSatOwn : fdPairEnv.Sat fdPairOwnSpecs := Env.Sat.left hSatAll
  have hSatRed : fdPairEnv.Sat fdReducerSpecs := Env.Sat.left hSatOwn
  have hRed := fdReducerCert fdPairEnv hSatRed
  have hPair : TableImpl fdPairEnv fd_pair_fns
      [⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cecCheckAigerPairSpec, true⟩] :=
    ⟨⟨⟨rfl, rfl, rfl⟩,
      cec_check_aiger_pair_wp fdPairEnv (fd_has_at hSatAll 18) (fd_has_at hSatAll 20)⟩,
     trivial⟩
  have hOwn : TableImpl fdPairEnv cecFrontDoorPairModule.fns fdPairOwnSpecs :=
    tableImpl_append_len
      (show cecFrontDoorReducerModule.fns.length = fdReducerSpecs.length from rfl)
      hRed hPair
  exact tableImpl_append_trailing
    (show cecFrontDoorPairModule.fns.length = fdPairOwnSpecs.length from rfl) hOwn

/-- Closed-to-extern `ModuleOk` certificate for `cecFrontDoorPairModule`. -/
public theorem cecFrontDoorPair_moduleOk :
    ModuleOk fdPairEnv cecFrontDoorPairModule :=
  Module.moduleOk_of_checkAcyclic cecFrontDoorPairModule_checkAcyclic
    cecFrontDoorPairFns_wf
    (Env.ofTable_sound cecFrontDoorPairModule_fns_nodup cecFrontDoorPair_tableImpl)

public theorem cecFrontDoorReducerModule_fns_split :
    cecFrontDoorReducerModule.fns = fdReducerPre ++ [cecBuildAigerStepMiterFn] :=
  rfl

public theorem cecFrontDoorPairModule_fns_split :
    cecFrontDoorPairModule.fns = cecFrontDoorReducerModule.fns ++ [cecCheckAigerPairFn] :=
  rfl

/-! ## 3. End-to-End Reducer & Pair-Checker Composition to `TraceEquiv` -/

/-- Pure bridge from reducer output (`workBs'.take res.toNat = encodeCecProbOf p`) +
`MiterEquiv` on `parseCecProb` to full unbounded `TraceEquiv`. -/
public theorem fd_stepMiter_buf_implies_traceEquiv
    {aig0Bs aig1Bs rmapBs cec2Buf : List UInt8}
    {g0 g1 : AigerSeq} {rm : RMap} {p p' : CecProb}
    (hP0 : parseAigerSeq aig0Bs = some g0)
    (hP1 : parseAigerSeq aig1Bs = some g1)
    (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hBuf : cec2Buf = encodeCecProbOf p)
    (hParse : parseCecProb cec2Buf = some p')
    (hMiter : MiterEquiv p'.toMiter)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L (parseRMap_wf hRm)).Rel := by
  have hwf0 := parseAigerSeq_wf hP0
  have hwf1 := parseAigerSeq_wf hP1
  have hrm := parseRMap_wf hRm
  have hProbWf := buildStepMiterProb_wf hwf0 hwf1 hrm hProb
  have hRound := parseCecProb_encodeCecProbOf hProbWf
  rw [hBuf, hRound, Option.some.injEq] at hParse
  subst hParse
  exact aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hProb hIn hOut hMiter

/-- End-to-end WP soundness for `cec_build_aiger_step_miter` composed with
`parseCecProb_encodeCecProbOf` and `aigPair_stepMiter_implies_traceEquiv`:
whenever `cec_build_aiger_step_miter` returns `res ≠ 0`, `workBs'.take res.toNat` parses as `p`
and `MiterEquiv p.toMiter` yields full `TraceEquiv` between the two AIGER sequential circuits. -/
public theorem cec_build_aiger_step_miter_implies_traceEquiv
    (descPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp fdReducerSolvedEnv cec_build_aiger_step_miter_body (descPtr, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res ≠ 0#64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              res.toNat ≤ workBs'.length ∧
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              parseCecProb (workBs'.take res.toNat) = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              (∀ (p' : CecProb),
                parseCecProb (workBs'.take res.toNat) = some p' →
                MiterEquiv p'.toMiter →
                ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                  TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                    hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)))
      (fun _ _ _ _ => False) := by
  refine cecFrontDoorReducer_moduleOk.wp_restrict (fn := cecBuildAigerStepMiterFn)
    cecFrontDoorReducerModule_fns_split ?_
  refine fdReducerEnv_row_at 18
    ⟨"cec_build_aiger_step_miter", [i64], [i64], cecBuildAigerStepMiterSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h) (descPtr, ()) m _ (fun _ _ _ _ => False) ?_
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hOk hm'
  refine ⟨workBs', hLen, hm', ?_⟩
  intro hNe0
  obtain ⟨g0, g1, rm, p, hResLe, _, _, hP0, hP1, hRm, hProb, hTake⟩ := hOk hNe0
  have hwf0 := parseAigerSeq_wf hP0
  have hwf1 := parseAigerSeq_wf hP1
  have hrm := parseRMap_wf hRm
  have hProbWf := buildStepMiterProb_wf hwf0 hwf1 hrm hProb
  have hParse : parseCecProb (workBs'.take res.toNat) = some p := by
    rw [hTake]; exact parseCecProb_encodeCecProbOf hProbWf
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  refine ⟨g0, g1, rm, p, hrm, hResLe, hP0, hP1, hRm, hProb, hParse, hI, hO, ?_⟩
  intro p' hParse' hMiter
  exact ⟨hI.symm, hO.symm,
    fd_stepMiter_buf_implies_traceEquiv hP0 hP1 hRm hProb hTake hParse' hMiter hI.symm hO.symm⟩

/-- End-to-end WP soundness for `cec_check_aiger_pair`:
under `fdPairSolvedEnv`, `cec_check_aiger_pair` returns `20 | 10 | 0`, and `res = 20` (`fdAccept64`)
implies full unbounded sequential `TraceEquiv` between the two AIGER sequential circuits. -/
public theorem cec_check_aiger_pair_implies_traceEquiv
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp fdPairSolvedEnv cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
  refine cecFrontDoorPair_moduleOk.wp_restrict (fn := cecCheckAigerPairFn)
    cecFrontDoorPairModule_fns_split ?_
  refine fdPairEnv_row_at 19
    ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cecCheckAigerPairSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h)
    (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hRes hAcc hSat hm'
  refine ⟨workBs', hLen, hRes, hm', ?_, hSat⟩
  intro hEqAcc
  obtain ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hMiter⟩ := hAcc hEqAcc
  have hwf0 := parseAigerSeq_wf hP0
  have hwf1 := parseAigerSeq_wf hP1
  have hrm := parseRMap_wf hRm
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨g0, g1, rm, p, hrm, hP0, hP1, hRm, hProb, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hProb hI.symm hO.symm hMiter⟩

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
