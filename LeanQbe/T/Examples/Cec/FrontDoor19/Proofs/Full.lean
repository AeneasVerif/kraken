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

Composes all verified C0 front-door stages in `FrontDoor19` into:
1. `cecFd19Reducer_moduleOk : ModuleOk fd19ReducerEnv cecFd19ReducerModule` (`27` fns,
   `externs := []`, `exits := []`, zero Kissat/Kitten dependencies).
2. `cecFd19Pair_moduleOk : ModuleOk fd19PairEnv cecFd19PairModule` (`28` own fns +
   extern `cec_check_bytes`).
3. `cec_build_aiger19_step_miter_implies_traceEquiv` &
   `cec_check_aiger19_pair_implies_traceEquiv`: end-to-end semantic composition from verified C0
   AIGER 1.9 front-door execution + `CEC2` check (`MiterEquiv`) to full sequential `TraceEquiv`
   together with zero-constraint and `ResetCompat` witnesses (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

/-! ## 1. Canonical Specification Tables & Environments -/

/-- Canonical `27`-row specification table matching `cecFd19ReducerModule.fns` 1-to-1. -/
@[expose] public def fd19ReducerSpecs : List SpecEntry :=
  [ ⟨"fd_rd32", [i64], [i32], fdRd32Spec, true⟩
  , ⟨"fd_wr32", [i64, i32], [], fdWr32Spec, true⟩
  , ⟨"fd_rd32_at", [i64, i64, i64], [.bool, i32], fdRd32AtSpec, true⟩
  , ⟨"fd_pch", [i64, i64, i64, i8], [.bool, i64], fdPchSpec, true⟩
  , ⟨"fd_pnum", [i64, i64, i64], [.bool, i64, i32], fdPnumSpec, true⟩
  , ⟨"fd_pvarint", [i64, i64, i64], [.bool, i64, i32], fdPvarintSpec, true⟩
  , ⟨"fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32], fd19HdrTailSpec, true⟩
  , ⟨"fd19_hdr_field", [i64, i64, i32], [.bool, i64, i32], fd19HdrFieldSpec, true⟩
  , ⟨"fd19_parse_hdr", [i64, i32], [.bool], fd19ParseHdrSpec, true⟩
  , ⟨"fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64], fd19SkipLitsSpec, true⟩
  , ⟨"fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64], fd19SumSizesSpec, true⟩
  , ⟨"fd19_skip_props", [i64, i32], [.bool], fd19SkipPropsSpec, true⟩
  , ⟨"fd_remap_gold_lit", [i64, i32], [i32], fdRemapGoldLitSpec, true⟩
  , ⟨"fd_remap_impl_lit", [i64, i32], [i32], fdRemapImplLitSpec, true⟩
  , ⟨"fd_parse_latches", [i64, i32], [.bool], fd19ParseLatchesSpec, true⟩
  , ⟨"fd_parse_outs", [i64, i32], [.bool], fd19ParseOutsSpec, true⟩
  , ⟨"fd_emit_ands", [i64, i32], [.bool], fd19EmitAndsSpec, true⟩
  , ⟨"fd_scan_rmap", [i64], [.bool], fdScanRmapSpec, true⟩
  , ⟨"fd_setup_layout", [i64], [.bool], fdSetupLayoutSpec, true⟩
  , ⟨"fd_fill_tables", [i64], [], fdFillTablesSpec, true⟩
  , ⟨"fd_emit_po_pairs", [i64], [], fdEmitPoPairsSpec, true⟩
  , ⟨"fd_emit_latch_pairs", [i64], [], fdEmitLatchPairsSpec, true⟩
  , ⟨"fd19_latch_rst", [i64, i64, i64, i32, i32, i32], [.bool, i64, i32], fd19LatchRstSpec, true⟩
  , ⟨"fd19_scan_gold_resets", [i64], [.bool], fd19ScanGoldResetsSpec, true⟩
  , ⟨"fd19_check_resets", [i64], [.bool], fd19CheckResetsSpec, true⟩
  , ⟨"fd19_init_ctx", [i64], [i64], fd19InitCtxSpec, true⟩
  , ⟨"cec_build_aiger19_step_miter", [i64], [i64], cecBuildAiger19StepMiterSpec, true⟩ ]

/-- Own `28`-row specification table matching `cecFd19PairModule.fns` 1-to-1. -/
@[expose] public def fd19PairOwnSpecs : List SpecEntry :=
  fd19ReducerSpecs ++
    [ ⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cecCheckAiger19PairSpec, true⟩ ]

/-- Full `29`-row canonical table for `cecFd19PairModule` (`28` own + `cec_check_bytes`). -/
@[expose] public def fd19PairSpecs : List SpecEntry :=
  fd19PairOwnSpecs ++
    [ ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

/-- Canonical `Env` for `cecFd19ReducerModule`. -/
@[expose] public def fd19ReducerEnv : Env := Env.ofTable fd19ReducerSpecs

/-- Canonical `Env` for `cecFd19PairModule`. -/
@[expose] public def fd19PairEnv : Env := Env.ofTable fd19PairSpecs

/-- Internal `26`-fn callee prefix before `cec_build_aiger19_step_miter`. -/
@[expose] public def fd19ReducerPre : List Fn :=
  cecFd19ReducerModule.fns.take 26

/-- Top-level reducer `Fn` matching slot `26` of `cecFd19ReducerModule.fns`. -/
@[expose] public def cecBuildAiger19StepMiterFn : Fn :=
  ⟨"cec_build_aiger19_step_miter", [i64], [i64], cec_build_aiger19_step_miter_body⟩

/-- Restricted `Env` visible to `cec_build_aiger19_step_miter`. -/
@[expose] public def fd19ReducerSolvedEnv : Env :=
  Env.restrict fd19ReducerEnv (fd19ReducerPre.map Fn.sig)

/-- Top-level pair-checker `Fn` matching slot `27` of `cecFd19PairModule.fns`. -/
@[expose] public def cecCheckAiger19PairFn : Fn :=
  ⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cec_check_aiger19_pair_body⟩

/-- Restricted `Env` visible to `cec_check_aiger19_pair` (`27` internal + `cec_check_bytes`). -/
@[expose] public def fd19PairSolvedEnv : Env :=
  Env.restrict fd19PairEnv
    (cecFd19ReducerModule.fns.map Fn.sig ++ cecFd19PairExterns.map Extern.sig)

/-! ## 2. Structural Table & Module Soundness Proofs -/

public theorem fd19ReducerSpecs_nodup : (fd19ReducerSpecs.map SpecEntry.name).Nodup := by
  show ([ "fd_rd32", "fd_wr32", "fd_rd32_at", "fd_pch", "fd_pnum", "fd_pvarint"
    , "fd19_hdr_tail", "fd19_hdr_field", "fd19_parse_hdr"
    , "fd19_skip_lits", "fd19_sum_sizes", "fd19_skip_props"
    , "fd_remap_gold_lit", "fd_remap_impl_lit", "fd_parse_latches"
    , "fd_parse_outs", "fd_emit_ands", "fd_scan_rmap", "fd_setup_layout", "fd_fill_tables"
    , "fd_emit_po_pairs", "fd_emit_latch_pairs"
    , "fd19_latch_rst", "fd19_scan_gold_resets", "fd19_check_resets", "fd19_init_ctx"
    , "cec_build_aiger19_step_miter" ] : List String).Nodup
  decide

public theorem fd19PairSpecs_nodup : (fd19PairSpecs.map SpecEntry.name).Nodup := by
  show ([ "fd_rd32", "fd_wr32", "fd_rd32_at", "fd_pch", "fd_pnum", "fd_pvarint"
    , "fd19_hdr_tail", "fd19_hdr_field", "fd19_parse_hdr"
    , "fd19_skip_lits", "fd19_sum_sizes", "fd19_skip_props"
    , "fd_remap_gold_lit", "fd_remap_impl_lit", "fd_parse_latches"
    , "fd_parse_outs", "fd_emit_ands", "fd_scan_rmap", "fd_setup_layout", "fd_fill_tables"
    , "fd_emit_po_pairs", "fd_emit_latch_pairs"
    , "fd19_latch_rst", "fd19_scan_gold_resets", "fd19_check_resets", "fd19_init_ctx"
    , "cec_build_aiger19_step_miter", "cec_check_aiger19_pair"
    , "cec_check_bytes" ] : List String).Nodup
  decide

public theorem fd19ReducerEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fd19ReducerSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fd19ReducerEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) fd19ReducerSpecs_nodup (hno xs m Q X h)

public theorem fd19PairEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fd19PairSpecs[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fd19PairEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) fd19PairSpecs_nodup (hno xs m Q X h)

private theorem fd19_has_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (i : Nat) {n : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : tbl[i]? = some ⟨n, as, rs, S, true⟩ := by rfl)
    (hX : Spec.XFree S := by xfree) :
    Γ.Has n S :=
  hSat.has (List.mem_of_getElem? hi) hX

private theorem fd19ReducerCert :
    ∀ Γ : Env, Γ.Sat fd19ReducerSpecs → TableImpl Γ cecFd19ReducerModule.fns fd19ReducerSpecs := by
  intro Γ hSat
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_rd32_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_wr32_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_rd32_at_wp Γ (fd19_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pch_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pnum_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pvarint_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_tail_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_field_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)
        (fd19_has_at hSat 6)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_parse_hdr_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)
        (fd19_has_at hSat 6)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_lits_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_sum_sizes_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_props_wp Γ (fd19_has_at hSat 7) (fd19_has_at hSat 9)
        (fd19_has_at hSat 10)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_remap_gold_lit_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_remap_impl_lit_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_parse_latches_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_parse_outs_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_emit_ands_wp Γ (fd19_has_at hSat 1) (fd19_has_at hSat 5)
        (fd19_has_at hSat 12) (fd19_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_scan_rmap_wp Γ (fd19_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_setup_layout_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_fill_tables_wp Γ (fd19_has_at hSat 0)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_po_pairs_wp Γ (fd19_has_at hSat 1) (fd19_has_at hSat 12)
        (fd19_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_emit_latch_pairs_wp Γ (fd19_has_at hSat 0) (fd19_has_at hSat 1)
        (fd19_has_at hSat 12) (fd19_has_at hSat 13)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_latch_rst_wp Γ (fd19_has_at hSat 3) (fd19_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_scan_gold_resets_wp Γ (fd19_has_at hSat 22)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_check_resets_wp Γ (fd19_has_at hSat 0) (fd19_has_at hSat 22)
        (fd19_has_at hSat 23)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_init_ctx_wp Γ (fd19_has_at hSat 8) (fd19_has_at hSat 17)
        (fd19_has_at hSat 18) (fd19_has_at hSat 24)⟩
    , ⟨⟨rfl, rfl, rfl⟩, cec_build_aiger19_step_miter_wp Γ (fd19_has_at hSat 25)
        (fd19_has_at hSat 19) (fd19_has_at hSat 14) (fd19_has_at hSat 15)
        (fd19_has_at hSat 11) (fd19_has_at hSat 16) (fd19_has_at hSat 20)
        (fd19_has_at hSat 21)⟩
    , trivial ⟩

private theorem cecFd19ReducerModule_fns_nodup :
    (cecFd19ReducerModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic cecFd19ReducerModule_checkAcyclic

private theorem cecFd19PairModule_fns_nodup :
    (cecFd19PairModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic cecFd19PairModule_checkAcyclic

private theorem tableImpl19_append_trailing {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ =>
    ⟨h, tableImpl19_append_trailing (Nat.succ.inj hl) t⟩

private theorem tableImpl19_append_len {Γ : Env} :
    ∀ {f₁ f₂ : List Fn} {r₁ r₂ : List SpecEntry},
      f₁.length = r₁.length →
      TableImpl Γ f₁ r₁ → TableImpl Γ f₂ r₂ → TableImpl Γ (f₁ ++ f₂) (r₁ ++ r₂)
  | [], _, [], _, _, _, h₂ => h₂
  | _ :: _, _, _ :: _, _, hl, ⟨h, t⟩, h₂ =>
    ⟨h, tableImpl19_append_len (Nat.succ.inj hl) t h₂⟩
  | [], _, _ :: _, _, hl, _, _ => nomatch hl
  | _ :: _, _, [], _, hl, _, _ => nomatch hl

/-- All `27` C0 functions of `cecFd19ReducerModule` implement `fd19ReducerSpecs`. -/
public theorem cecFd19Reducer_tableImpl :
    TableImpl fd19ReducerEnv cecFd19ReducerModule.fns fd19ReducerSpecs :=
  fd19ReducerCert fd19ReducerEnv (Env.Sat.ofTable_self fd19ReducerSpecs_nodup)

/-- Closed `ModuleOk` certificate for `cecFd19ReducerModule` (`externs := []`). -/
public theorem cecFd19Reducer_moduleOk :
    ModuleOk fd19ReducerEnv cecFd19ReducerModule :=
  Module.moduleOk_of_checkAcyclic cecFd19ReducerModule_checkAcyclic
    cecFd19ReducerFns_wf
    (Env.ofTable_sound cecFd19ReducerModule_fns_nodup cecFd19Reducer_tableImpl)

/-- All `28` C0 functions of `cecFd19PairModule` implement `fd19PairSpecs`. -/
public theorem cecFd19Pair_tableImpl :
    TableImpl fd19PairEnv cecFd19PairModule.fns fd19PairSpecs := by
  have hSatAll : fd19PairEnv.Sat fd19PairSpecs := Env.Sat.ofTable_self fd19PairSpecs_nodup
  have hSatOwn : fd19PairEnv.Sat fd19PairOwnSpecs := Env.Sat.left hSatAll
  have hSatRed : fd19PairEnv.Sat fd19ReducerSpecs := Env.Sat.left hSatOwn
  have hRed := fd19ReducerCert fd19PairEnv hSatRed
  have hPair : TableImpl fd19PairEnv fd19_pair_fns
      [⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cecCheckAiger19PairSpec, true⟩] :=
    ⟨⟨⟨rfl, rfl, rfl⟩,
      cec_check_aiger19_pair_wp fd19PairEnv (fd19_has_at hSatAll 26)
        (fd19_has_at hSatAll 28)⟩,
     trivial⟩
  have hOwn : TableImpl fd19PairEnv cecFd19PairModule.fns fd19PairOwnSpecs :=
    tableImpl19_append_len
      (show cecFd19ReducerModule.fns.length = fd19ReducerSpecs.length from rfl)
      hRed hPair
  exact tableImpl19_append_trailing
    (show cecFd19PairModule.fns.length = fd19PairOwnSpecs.length from rfl) hOwn

/-- Closed-to-extern `ModuleOk` certificate for `cecFd19PairModule`. -/
public theorem cecFd19Pair_moduleOk :
    ModuleOk fd19PairEnv cecFd19PairModule :=
  Module.moduleOk_of_checkAcyclic cecFd19PairModule_checkAcyclic
    cecFd19PairFns_wf
    (Env.ofTable_sound cecFd19PairModule_fns_nodup cecFd19Pair_tableImpl)

public theorem cecFd19ReducerModule_fns_split :
    cecFd19ReducerModule.fns = fd19ReducerPre ++ [cecBuildAiger19StepMiterFn] :=
  rfl

public theorem cecFd19PairModule_fns_split :
    cecFd19PairModule.fns = cecFd19ReducerModule.fns ++ [cecCheckAiger19PairFn] :=
  rfl

/-! ## 3. End-to-End Reducer & Pair-Checker Composition to `TraceEquiv` -/

/-- Pure bridge from AIGER 1.9 reducer output (`workBs'.take res.toNat = encodeCecProbOf p`) +
`MiterEquiv` on `parseCecProb` to full unbounded `TraceEquiv` on base circuits. -/
public theorem fd19_stepMiter_buf_implies_traceEquiv
    {aig0Bs aig1Bs rmapBs cec2Buf : List UInt8}
    {h0 h1 : Aiger19} {rm : RMap} {p p' : CecProb}
    (hP0 : parseAiger19 aig0Bs = some h0)
    (hP1 : parseAiger19 aig1Bs = some h1)
    (hRm : parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm)
    (hProb : buildStepMiterProb h0.base h1.base rm = some p)
    (hBuf : cec2Buf = encodeCecProbOf p)
    (hParse : parseCecProb cec2Buf = some p')
    (hMiter : MiterEquiv p'.toMiter)
    (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O) :
    TraceEquiv (h0.base.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr h0.base.L h1.base.L (parseRMap_wf hRm)).Rel := by
  have hwf0 := (parseAiger19_wf hP0).base_wf
  have hwf1 := (parseAiger19_wf hP1).base_wf
  have hrm := parseRMap_wf hRm
  have hProbWf := buildStepMiterProb_wf hwf0 hwf1 hrm hProb
  have hRound := parseCecProb_encodeCecProbOf hProbWf
  rw [hBuf, hRound, Option.some.injEq] at hParse
  subst hParse
  exact aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hProb hIn hOut hMiter

/-- End-to-end WP soundness for `cec_build_aiger19_step_miter` composed with
`parseCecProb_encodeCecProbOf` and `aigPair_stepMiter_implies_traceEquiv`:
whenever `cec_build_aiger19_step_miter` returns `res ≠ 0`, `workBs'.take res.toNat` parses as `p`,
both circuits have `cons.size = 0`, `ResetCompat` holds, and `MiterEquiv p.toMiter` yields full
`TraceEquiv` between `h0.base` and `h1.base`. -/
public theorem cec_build_aiger19_step_miter_implies_traceEquiv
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
    Func.wp fd19ReducerSolvedEnv cec_build_aiger19_step_miter_body (descPtr, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res ≠ 0#64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
              (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
              res.toNat ≤ workBs'.length ∧
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              parseCecProb (workBs'.take res.toNat) = some p ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              (∀ (p' : CecProb),
                parseCecProb (workBs'.take res.toNat) = some p' →
                MiterEquiv p'.toMiter →
                ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
                  TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                    (h1.base.toSeqCircuit rm.piConsts)
                    hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)))
      (fun _ _ _ _ => False) := by
  refine cecFd19Reducer_moduleOk.wp_restrict (fn := cecBuildAiger19StepMiterFn)
    cecFd19ReducerModule_fns_split ?_
  refine fd19ReducerEnv_row_at 26
    ⟨"cec_build_aiger19_step_miter", [i64], [i64], cecBuildAiger19StepMiterSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h) (descPtr, ()) m _ (fun _ _ _ _ => False) ?_
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hOk hm'
  refine ⟨workBs', hLen, hm', ?_⟩
  intro hNe0
  obtain ⟨h0, h1, rm, p, hResLe, _, _, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hTake⟩ := hOk hNe0
  have hwf0 := (parseAiger19_wf hP0).base_wf
  have hwf1 := (parseAiger19_wf hP1).base_wf
  have hrm := parseRMap_wf hRm
  have hProbWf := buildStepMiterProb_wf hwf0 hwf1 hrm hProb
  have hParse : parseCecProb (workBs'.take res.toNat) = some p := by
    rw [hTake]; exact parseCecProb_encodeCecProbOf hProbWf
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  refine ⟨h0, h1, rm, p, hrm, hResLe, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hParse, hI, hO, ?_⟩
  intro p' hParse' hMiter
  exact ⟨hI.symm, hO.symm,
    fd19_stepMiter_buf_implies_traceEquiv hP0 hP1 hRm hProb hTake hParse' hMiter hI.symm hO.symm⟩

/-- End-to-end WP soundness for `cec_check_aiger19_pair`:
under `fd19PairSolvedEnv`, `cec_check_aiger19_pair` returns `20 | 10 | 0`, and `res = 20`
(`fdAccept64`) implies `h0.cons.size = 0`, `h1.cons.size = 0`, `ResetCompat`, and full
unbounded sequential `TraceEquiv` between `h0.base` and `h1.base`. -/
public theorem cec_check_aiger19_pair_implies_traceEquiv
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
    Func.wp fd19PairSolvedEnv cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
              (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
                TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                  (h1.base.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
  refine cecFd19Pair_moduleOk.wp_restrict (fn := cecCheckAiger19PairFn)
    cecFd19PairModule_fns_split ?_
  refine fd19PairEnv_row_at 27
    ⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cecCheckAiger19PairSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h)
    (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hRes hAcc hSat hm'
  refine ⟨workBs', hLen, hRes, hm', ?_, hSat⟩
  intro hEqAcc
  obtain ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hMiter⟩ := hAcc hEqAcc
  have hwf0 := (parseAiger19_wf hP0).base_wf
  have hwf1 := (parseAiger19_wf hP1).base_wf
  have hrm := parseRMap_wf hRm
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨h0, h1, rm, p, hrm, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hProb hI.symm hO.symm hMiter⟩

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
