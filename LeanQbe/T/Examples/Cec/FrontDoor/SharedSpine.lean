/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.StepMiter
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.NvBridgeKit
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Shared Front-Door Proof, Link, Non-Vacuity & Target Spine (`Cec/FrontDoor/SharedSpine.lean`)

Factors the common module-table composition, `TraceEquiv` / `evalComb` postcondition lifting,
`Env.linkUnion` linking, `3072`-byte depth-12 `SlabMem` non-vacuity runner (`FdNvCase`), and
`ArchClaimTarget` statement combinators shared across `Cec.FrontDoor` (`v07`) and
`Cec.FrontDoor19` (`v19`) (`<= std3`, `0` ISA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.NvBridgeKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header (fd_hdr_fns)
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

/-! ## 1. Shared Footprints, Semantic Postconditions & `XPost` -/

/-- Empty exit postcondition for no-exit front-door calls. -/
public abbrev fdNoXPost : XPost := fun _ _ _ _ => False

/-- Separation footprint of `(desc, aig0, aig1, rmap, work)` for `cec_build_aiger*_step_miter`. -/
public abbrev fdBuildMem (descPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workBs : List UInt8) : Mem 64 → Prop :=
  cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workBs

/-- Separation footprint of `(desc, aig0, aig1, rmap, hints, work)` for `cec_check_aiger*_pair`. -/
public abbrev fdPairMem (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) : Mem 64 → Prop :=
  cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
    bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs

/-- `FrontDoor` (`AigerSeq`) accept conclusion yielding relational sequential `TraceEquiv`. -/
public abbrev FdAcceptTrace (aig0Bs aig1Bs rmapBs : List UInt8) : Prop :=
  ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
    parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
    parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
    g0.I = g1.I ∧ g0.O = g1.O ∧
    ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
      TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
        hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel

/-- `FrontDoor19` (`Aiger19`) accept conclusion yielding `C = 0`, `ResetCompat`, & `TraceEquiv`. -/
public abbrev Fd19AcceptTrace (aig0Bs aig1Bs rmapBs : List UInt8) : Prop :=
  ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb) (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
    parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
    h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
    parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
    ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
    h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
    ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
      TraceEquiv (h0.base.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
        hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel

/-- `FrontDoor` combinational (`L = 0`, empty `RMAP`) accept conclusion (`evalComb` equality). -/
public abbrev FdCombAccept (aig0Bs aig1Bs : List UInt8) : Prop :=
  ∃ g0 g1 : AigerSeq,
    parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
    g0.I = g1.I ∧ g0.O = g1.O ∧
    (g0.L = 0 ∧ g1.L = 0 → ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)

/-- `FrontDoor19` combinational (`L = 0`, empty `RMAP`) accept conclusion (`evalComb` equality). -/
public abbrev Fd19CombAccept (aig0Bs aig1Bs : List UInt8) : Prop :=
  ∃ h0 h1 : Aiger19,
    parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
    h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
    h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
    (h0.base.L = 0 ∧ h1.base.L = 0 →
      ∀ iv : Nat → Bool, h0.base.evalComb iv = h1.base.evalComb iv)

/-- `FrontDoor` reducer non-zero return conclusion composing `parseCecProb` to `TraceEquiv`. -/
public abbrev FdBuildTraceOk (aig0Bs aig1Bs rmapBs : List UInt8)
    (res : BitVec 64) (workBs' : List UInt8) : Prop :=
  ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
    res.toNat ≤ workBs'.length ∧
    parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
    parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
    parseCecProb (workBs'.take res.toNat) = some p ∧ g0.I = g1.I ∧ g0.O = g1.O ∧
    (∀ (p' : CecProb), parseCecProb (workBs'.take res.toNat) = some p' →
      MiterEquiv p'.toMiter →
      ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
        TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
          hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)

/-- `FrontDoor19` reducer non-zero return conclusion composing `parseCecProb` to `TraceEquiv`. -/
public abbrev Fd19BuildTraceOk (aig0Bs aig1Bs rmapBs : List UInt8)
    (res : BitVec 64) (workBs' : List UInt8) : Prop :=
  ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb) (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
    res.toNat ≤ workBs'.length ∧
    parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
    h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
    parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
    ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
    parseCecProb (workBs'.take res.toNat) = some p ∧ h0.base.I = h1.base.I ∧
    h0.base.O = h1.base.O ∧
    (∀ (p' : CecProb), parseCecProb (workBs'.take res.toNat) = some p' →
      MiterEquiv p'.toMiter →
      ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
        TraceEquiv (h0.base.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
          hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)

/-- Shared `Func.wp` postcondition for `cec_build_aiger*_step_miter`. -/
public abbrev fdBuildStepMiterPost (descPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs : List UInt8) (R : Mem 64 → Prop)
    (OkP : BitVec 64 → List UInt8 → Prop) : Post [i64] :=
  fun (res, ()) m' =>
    ∃ workBs' : List UInt8,
      workBs'.length = d.work_cap.toNat ∧
      (fdBuildMem descPtr d aig0Bs aig1Bs rmapBs workBs' ⋆ R) m' ∧
      (res ≠ 0#64 → OkP res workBs')

/-- Shared three-outcome `Func.wp` postcondition for `cec_check_aiger*_pair`. -/
public abbrev fdCheckPairPost (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs : List UInt8) (R : Mem 64 → Prop)
    (AccP SatP : Prop) : Post [i64] :=
  fun (res, ()) m' =>
    ∃ workBs' : List UInt8,
      workBs'.length = d.work_cap.toNat ∧
      (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
      (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆ R) m' ∧
      (res = fdAccept64 → AccP) ∧ (res = fdSat64 → SatP)

/-- Shared combinational (`rmapBs = []`) `Func.wp` postcondition for `cec_check_aiger*_pair`. -/
public abbrev fdCombPairPost (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs : List UInt8) (R : Mem 64 → Prop) (CombP : Prop) : Post [i64] :=
  fun (res, ()) m' =>
    ∃ workBs' : List UInt8,
      workBs'.length = d.work_cap.toNat ∧
      (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
      (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs' ⋆ R) m' ∧
      (res = fdAccept64 → CombP)

/-! ## 2. Canonical Table, `ModuleOk`, Link & `TraceEquiv` Spine -/

/-- Shared 6-row byte/varint/decimal header-parser spec table prefix (`fd_rd32`..`fd_pvarint`). -/
@[expose] public def fdHeaderSpecs : List SpecEntry :=
  [ ⟨"fd_rd32", [i64], [i32], fdRd32Spec, true⟩
  , ⟨"fd_wr32", [i64, i32], [], fdWr32Spec, true⟩
  , ⟨"fd_rd32_at", [i64, i64, i64], [.bool, i32], fdRd32AtSpec, true⟩
  , ⟨"fd_pch", [i64, i64, i64, i8], [.bool, i64], fdPchSpec, true⟩
  , ⟨"fd_pnum", [i64, i64, i64], [.bool, i64, i32], fdPnumSpec, true⟩
  , ⟨"fd_pvarint", [i64, i64, i64], [.bool, i64, i32], fdPvarintSpec, true⟩ ]

/-- Shared 2-row literal-remapping spec entries (`fd_remap_gold_lit`, `fd_remap_impl_lit`). -/
@[expose] public def fdRemapSpecs : List SpecEntry :=
  [ ⟨"fd_remap_gold_lit", [i64, i32], [i32], fdRemapGoldLitSpec, true⟩
  , ⟨"fd_remap_impl_lit", [i64, i32], [i32], fdRemapImplLitSpec, true⟩ ]

/-- Shared 5-row miter-layout/emission spec entries (`fd_scan_rmap`..`fd_emit_latch_pairs`). -/
@[expose] public def fdMiterStageSpecs : List SpecEntry :=
  [ ⟨"fd_scan_rmap", [i64], [.bool], fdScanRmapSpec, true⟩
  , ⟨"fd_setup_layout", [i64], [.bool], fdSetupLayoutSpec, true⟩
  , ⟨"fd_fill_tables", [i64], [], fdFillTablesSpec, true⟩
  , ⟨"fd_emit_po_pairs", [i64], [], fdEmitPoPairsSpec, true⟩
  , ⟨"fd_emit_latch_pairs", [i64], [], fdEmitLatchPairsSpec, true⟩ ]

/-- Canonical extern `SpecEntry` row for `cec_check_bytes`. -/
@[expose] public def cecCheckBytesRow : SpecEntry :=
  ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩

/-- Append the own pair-checker entry onto a reducer `SpecEntry` table. -/
@[expose] public def fdPairOwnSpecsOf (redSpecs : List SpecEntry) (pairName : Sym)
    (pairSpec : Spec [i64, i64, i64] [i64]) : List SpecEntry :=
  redSpecs ++ [⟨pairName, [i64, i64, i64], [i64], pairSpec, true⟩]

/-- Append `pairName` + extern `cec_check_bytes` onto a reducer `SpecEntry` table. -/
@[expose] public def fdPairSpecsOf (redSpecs : List SpecEntry) (pairName : Sym)
    (pairSpec : Spec [i64, i64, i64] [i64]) : List SpecEntry :=
  fdPairOwnSpecsOf redSpecs pairName pairSpec ++ [cecCheckBytesRow]

/-- Generic `Env.ofTable` row lookup from an indexed `SpecEntry` and `Nodup` witness. -/
public theorem fdEnv_row_at {tbl : List SpecEntry}
    (hnd : (tbl.map SpecEntry.name).Nodup) (i : Nat) (e : SpecEntry) (hi : tbl[i]? = some e)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X) :
    ∀ xs m Q X, e.spec xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X :=
  fun xs m Q X h => Env.ofTable_of_mem (List.mem_of_getElem? hi) hnd (hno xs m Q X h)

/-- Extract `Γ.Has n S` at table slot `i` from `Γ.Sat tbl`. -/
public theorem fd_has_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (i : Nat) {n : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : tbl[i]? = some ⟨n, as, rs, S, true⟩ := by rfl)
    (hX : Spec.XFree S := by xfree) : Γ.Has n S :=
  hSat.has (List.mem_of_getElem? hi) hX

/-- Shared `TableImpl` certificate for the 6 common `fd_hdr_fns` against `fdHeaderSpecs`. -/
public theorem fdHeaderCert (Γ : Env) (hRd32 : Γ.Has "fd_rd32" fdRd32Spec) :
    TableImpl Γ fd_hdr_fns fdHeaderSpecs :=
  ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_rd32_wp Γ⟩
  , ⟨⟨rfl, rfl, rfl⟩, fd_wr32_wp Γ⟩
  , ⟨⟨rfl, rfl, rfl⟩, fd_rd32_at_wp Γ hRd32⟩
  , ⟨⟨rfl, rfl, rfl⟩, fd_pch_wp Γ⟩
  , ⟨⟨rfl, rfl, rfl⟩, fd_pnum_wp Γ⟩
  , ⟨⟨rfl, rfl, rfl⟩, fd_pvarint_wp Γ⟩
  , trivial ⟩

/-- Extend `TableImpl Γ fs r₁` with trailing extern spec rows `r₂`. -/
public theorem tableImpl_append_trailing {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ => ⟨h, tableImpl_append_trailing (Nat.succ.inj hl) t⟩

/-- Concatenate two length-matched `TableImpl` witnesses. -/
public theorem tableImpl_append_len {Γ : Env} :
    ∀ {f₁ f₂ : List Fn} {r₁ r₂ : List SpecEntry},
      f₁.length = r₁.length →
      TableImpl Γ f₁ r₁ → TableImpl Γ f₂ r₂ → TableImpl Γ (f₁ ++ f₂) (r₁ ++ r₂)
  | [], _, [], _, _, _, h₂ => h₂
  | _ :: _, _, _ :: _, _, hl, ⟨h, t⟩, h₂ => ⟨h, tableImpl_append_len (Nat.succ.inj hl) t h₂⟩
  | [], _, _ :: _, _, hl, _, _ => nomatch hl
  | _ :: _, _, [], _, hl, _, _ => nomatch hl

/-- Assemble `ModuleOk (Env.ofTable tbl) M` from `checkAcyclic`, `Fn.Wf`, and `TableImpl`. -/
public theorem fdModuleOk_of_tableImpl {M : Module} {tbl : List SpecEntry}
    (hAcyc : M.checkAcyclic = true) (hWf : ∀ f ∈ M.fns, Fn.Wf f)
    (hImpl : TableImpl (Env.ofTable tbl) M.fns tbl) : ModuleOk (Env.ofTable tbl) M :=
  Module.moduleOk_of_checkAcyclic hAcyc hWf
    (Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic hAcyc) hImpl)

/-- Assemble pair-module `TableImpl` from a reducer certificate and pair-tail `TableImpl`. -/
public theorem fdPair_tableImpl_of_cert
    {redFns pairTail allFns : List Fn} {redSpecs : List SpecEntry}
    {pairName : Sym} {pairSpec : Spec [i64, i64, i64] [i64]}
    (hFnsEq : allFns = redFns ++ pairTail)
    (hNodup : ((fdPairSpecsOf redSpecs pairName pairSpec).map SpecEntry.name).Nodup)
    (hRedLen : redFns.length = redSpecs.length)
    (hOwnLen : allFns.length = (fdPairOwnSpecsOf redSpecs pairName pairSpec).length)
    (hRedCert : ∀ Γ : Env, Γ.Sat redSpecs → TableImpl Γ redFns redSpecs)
    (hPairTail : (Env.ofTable (fdPairSpecsOf redSpecs pairName pairSpec)).Sat
        (fdPairSpecsOf redSpecs pairName pairSpec) →
      TableImpl (Env.ofTable (fdPairSpecsOf redSpecs pairName pairSpec)) pairTail
        [⟨pairName, [i64, i64, i64], [i64], pairSpec, true⟩]) :
    TableImpl (Env.ofTable (fdPairSpecsOf redSpecs pairName pairSpec))
      allFns (fdPairSpecsOf redSpecs pairName pairSpec) := by
  have hSatAll := Env.Sat.ofTable_self hNodup
  have hOwn : TableImpl (Env.ofTable (fdPairSpecsOf redSpecs pairName pairSpec))
      allFns (fdPairOwnSpecsOf redSpecs pairName pairSpec) := by
    rw [hFnsEq]
    exact tableImpl_append_len hRedLen
      (hRedCert _ (Env.Sat.left (Env.Sat.left hSatAll))) (hPairTail hSatAll)
  exact tableImpl_append_trailing hOwnLen hOwn

/-- Pure bridge from `encodeCecProbOf p` + `parseCecProb` + `MiterEquiv` to `TraceEquiv`. -/
public theorem stepMiter_buf_implies_traceEquiv_of_wf
    {rmapBs cec2Buf : List UInt8} {g0 g1 : AigerSeq} {rm : RMap} {p p' : CecProb}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hRm : parseRMap rmapBs g0.I g0.L g1.L = some rm)
    (hProb : buildStepMiterProb g0 g1 rm = some p) (hBuf : cec2Buf = encodeCecProbOf p)
    (hParse : parseCecProb cec2Buf = some p') (hMiter : MiterEquiv p'.toMiter)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L (parseRMap_wf hRm)).Rel := by
  have hrm := parseRMap_wf hRm
  rw [hBuf, parseCecProb_encodeCecProbOf (buildStepMiterProb_wf hwf0 hwf1 hrm hProb),
    Option.some.injEq] at hParse
  subst hParse
  exact aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hProb hIn hOut hMiter

/-- Lift `FdMiterRel ... MiterEquiv` to full sequential `FdAcceptTrace`. -/
public theorem fd_acceptTrace_of_miterEquiv {aig0Bs aig1Bs rmapBs : List UInt8}
    (h : FdMiterRel aig0Bs aig1Bs rmapBs MiterEquiv) : FdAcceptTrace aig0Bs aig1Bs rmapBs := by
  obtain ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hMiter⟩ := h
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨g0, g1, rm, p, parseRMap_wf hRm, hP0, hP1, hRm, hProb, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
      (parseRMap_wf hRm) hProb hI.symm hO.symm hMiter⟩

/-- Lift `Fd19MiterRel ... MiterEquiv` to full sequential `Fd19AcceptTrace`. -/
public theorem fd19_acceptTrace_of_miterEquiv {aig0Bs aig1Bs rmapBs : List UInt8}
    (h : Fd19MiterRel aig0Bs aig1Bs rmapBs MiterEquiv) : Fd19AcceptTrace aig0Bs aig1Bs rmapBs := by
  obtain ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hMiter⟩ := h
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨h0, h1, rm, p, parseRMap_wf hRm, hP0, hP1, hC0, hC1, hRm, hRst, hProb,
    hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAiger19_wf hP0).base_wf
      (parseAiger19_wf hP1).base_wf (parseRMap_wf hRm) hProb hI.symm hO.symm hMiter⟩

/-- Specialize `FdAcceptTrace` at `rmapBs = []` to combinational `FdCombAccept`. -/
public theorem fd_combAccept_of_acceptTrace {aig0Bs aig1Bs : List UInt8}
    (h : FdAcceptTrace aig0Bs aig1Bs []) : FdCombAccept aig0Bs aig1Bs := by
  obtain ⟨g0, g1, rm, _, hrm, hP0, hP1, hRm, _, hI, hO, _, _, hTe⟩ := h
  exact ⟨g0, g1, hP0, hP1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

/-- Specialize `Fd19AcceptTrace` at `rmapBs = []` to combinational `Fd19CombAccept`. -/
public theorem fd19_combAccept_of_acceptTrace {aig0Bs aig1Bs : List UInt8}
    (h : Fd19AcceptTrace aig0Bs aig1Bs []) : Fd19CombAccept aig0Bs aig1Bs := by
  obtain ⟨h0, h1, rm, _, hrm, hP0, hP1, hC0, hC1, hRm, _, _, hI, hO, _, _, hTe⟩ := h
  exact ⟨h0, h1, hP0, hP1, hC0, hC1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

/-- Generic restricted-`Env` `Func.wp` lookup for the trailing function of `M`. -/
public theorem fd_restrict_wp_of_row {tbl : List SpecEntry} {M : Module} {pre : List Fn}
    {fnName : Sym} {as rs : List Ty} {fnBody : Func as rs} {S : Spec as rs}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hModOk : ModuleOk (Env.ofTable tbl) M) (hNodup : (tbl.map SpecEntry.name).Nodup)
    (hSplit : M.fns = pre ++ [⟨fnName, as, rs, fnBody⟩]) (idx : Nat)
    (hRow : tbl[idx]? = some ⟨fnName, as, rs, S, true⟩)
    (hSpec : S xs m Q fdNoXPost)
    (hno : ∀ xs m Q X, S xs m Q X →
      (⟨fnName, as, rs, S, true⟩ : SpecEntry).eff xs m Q X := by intro _ _ _ _ h; exact h) :
    Func.wp (Env.restrict (Env.ofTable tbl) (pre.map Fn.sig ++ M.externs.map Extern.sig))
      fnBody xs m Q fdNoXPost :=
  hModOk.wp_restrict (fn := ⟨fnName, as, rs, fnBody⟩) hSplit
    (fdEnv_row_at hNodup idx ⟨fnName, as, rs, S, true⟩ hRow hno xs m Q fdNoXPost hSpec)

/-- Membership of the trailing `Fn` in `baseMod.link pairMod`. -/
public theorem fd_linked_pairFn_mem {baseMod pairMod : Module} {redFns : List Fn} {pairFn : Fn}
    (hSplit : pairMod.fns = redFns ++ [pairFn]) : pairFn ∈ (baseMod.link pairMod).fns :=
  List.mem_append_right _ (by rw [hSplit]; exact List.mem_append_right _ List.mem_cons_self)

/-- Closed linked `Env.ofModule` `Func.wp` lookup for the trailing function of `pairMod`. -/
public theorem fd_linked_wp_of_row {baseMod pairMod : Module} {baseEnv : Env}
    {pairSpecs : List SpecEntry} {redFns : List Fn}
    {fnName : Sym} {as rs : List Ty} {fnBody : Func as rs} {S : Spec as rs}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hLinkedOk : ModuleOk (Env.linkUnion baseMod baseEnv pairMod (Env.ofTable pairSpecs))
      (baseMod.link pairMod))
    (hNodup : (pairSpecs.map SpecEntry.name).Nodup)
    (hSplit : pairMod.fns = redFns ++ [⟨fnName, as, rs, fnBody⟩]) (idx : Nat)
    (hRow : pairSpecs[idx]? = some ⟨fnName, as, rs, S, true⟩)
    (hSpec : S xs m Q fdNoXPost)
    (hno : ∀ xs m Q X, S xs m Q X →
      (⟨fnName, as, rs, S, true⟩ : SpecEntry).eff xs m Q X := by intro _ _ _ _ h; exact h) :
    Func.wp (Env.ofModule (baseMod.link pairMod)
        (Env.linkUnion baseMod baseEnv pairMod (Env.ofTable pairSpecs)))
      fnBody xs m Q fdNoXPost := by
  let fn : Fn := ⟨fnName, as, rs, fnBody⟩
  have hmem : fn ∈ (baseMod.link pairMod).fns := fd_linked_pairFn_mem hSplit
  have hPairSig : fn.sig ∈ pairMod.fns.map Fn.sig :=
    List.mem_map_of_mem (by rw [hSplit]; exact List.mem_append_right _ List.mem_cons_self)
  exact hLinkedOk.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
     Env.linkUnion_inr hPairSig
       (fdEnv_row_at hNodup idx ⟨fnName, as, rs, S, true⟩ hRow hno xs m Q fdNoXPost hSpec)⟩

/-- Instantiate `cecBuildStepMiterSpecOf` with postcondition lifting `hLift`. -/
public theorem fd_build_spec_strengthen
    {okSpec : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop}
    {OkP : BitVec 64 → List UInt8 → Prop}
    (descPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdBuildMem descPtr d aig0Bs aig1Bs rmapBs workBs ⋆ R) m)
    (hLift : ∀ res workBs', okSpec d aig0Bs aig1Bs rmapBs res workBs' → OkP res workBs') :
    cecBuildStepMiterSpecOf okSpec (descPtr, ()) m
      (fdBuildStepMiterPost descPtr d aig0Bs aig1Bs rmapBs R OkP) fdNoXPost :=
  ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R, hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm,
    fun res wb _ hL hOk hm' => ⟨wb, hL, hm', fun hNe0 => hLift res wb (hOk hNe0)⟩⟩

/-- Instantiate `cecCheckPairSpecOf` lifting `MiterEquiv` to `AccP`. -/
public theorem fd_pair_spec_strengthen
    {miterRel : List UInt8 → List UInt8 → List UInt8 → (CecMiter → Prop) → Prop} {AccP : Prop}
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m)
    (hLiftAcc : miterRel aig0Bs aig1Bs rmapBs MiterEquiv → AccP) :
    cecCheckPairSpecOf miterRel (descPtr, hintsPtr, hintsLen, ()) m
      (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs R
        AccP (miterRel aig0Bs aig1Bs rmapBs MiterNonEquiv)) fdNoXPost :=
  ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm,
    fun _ workBs' _ hLen hRes hAcc hSat hm' =>
      ⟨workBs', hLen, hRes, hm', fun hEq => hLiftAcc (hAcc hEq), hSat⟩⟩

/-- Derive combinational (`d.rmap_len = 0#64`, `rmapBs = []`) WP soundness from linked soundness. -/
public theorem fd_comb_pair_wp
    {Γ : Env} {pairBody : Func [i64, i64, i64] [i64]} {AccP SatP CombP : Prop}
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hRmZero : d.rmap_len = 0#64)
    (hLinked : ([] : List UInt8).length = d.rmap_len.toNat →
      Func.wp Γ pairBody (descPtr, hintsPtr, hintsLen, ()) m
        (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs R AccP SatP) fdNoXPost)
    (hComb : AccP → CombP) :
    Func.wp Γ pairBody (descPtr, hintsPtr, hintsLen, ()) m
      (fdCombPairPost descPtr hintsPtr d aig0Bs aig1Bs hintsBs R CombP) fdNoXPost := by
  refine wp_mono (fun (res, ()) m' h => ?_) (fun _ _ _ _ h => h)
    (pairBody Val Cont (descPtr, hintsPtr, hintsLen, ())) m (hLinked (by simp [hRmZero]))
  obtain ⟨workBs', hwLen, hRes, hm', hAcc, _⟩ := h
  exact ⟨workBs', hwLen, hRes, hm', fun hEq => hComb (hAcc hEq)⟩

/-! ## 3. Shared `3072`-Byte Depth-12 `SlabMem` & `NV-1` Runner (`FdNvCase`) -/

/-- Shared 2-PI / 3-gate equivalence (`x0 & x1` vs `(x0 & x1) & (x0 & x1)`) used by `NV-0` certs. -/
public theorem eval_2pi_3g_6_10 (ρ : Nat → Bool) :
    ({ A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] } : Aig).evalLit ρ 6 =
    ({ A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] } : Aig).evalLit ρ 10 := by
  dsimp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes, Aig.initVals]
  rw [show (Array.ofFn (n := 2 + 1) fun (i : Fin (2 + 1)) =>
      if i.val == 0 then false else ρ i.val) = #[false, ρ 1, ρ 2] by
    ext i _ _
    · rfl
    · rcases i with _ | _ | _ | i <;> first | rfl | omega]
  cases ρ 1 <;> cases ρ 2 <;> decide

@[expose] public def fdNvDescPtr : BitVec 64 := 0x1000#64
@[expose] public def fdNvAig0Ptr : BitVec 64 := 0x1040#64
@[expose] public def fdNvWorkPtr : BitVec 64 := 0x1400#64
@[expose] public def fdNvWorkCap : BitVec 64 := 0x800#64
@[expose] public def fdNvWorkBs : List UInt8 := List.replicate 2048 (0 : UInt8)

/-- Parameterized concrete test layout inside a contiguous `3072`-byte (`depth = 12`) slab. -/
public structure FdNvCase where
  aig0Bs : List UInt8
  aig1Bs : List UInt8
  rmapBs : List UInt8
  hintsBs : List UInt8
  hPre : 64 + aig0Bs.length + aig1Bs.length + rmapBs.length + hintsBs.length ≤ 1024

@[expose] public def FdNvCase.aig1Ptr (c : FdNvCase) : BitVec 64 :=
  fdNvAig0Ptr + BitVec.ofNat 64 c.aig0Bs.length

@[expose] public def FdNvCase.rmapPtr (c : FdNvCase) : BitVec 64 :=
  c.aig1Ptr + BitVec.ofNat 64 c.aig1Bs.length

@[expose] public def FdNvCase.hintsPtr (c : FdNvCase) : BitVec 64 :=
  c.rmapPtr + BitVec.ofNat 64 c.rmapBs.length

@[expose] public def FdNvCase.desc (c : FdNvCase) : CecPairDescState where
  aig0_ptr := fdNvAig0Ptr
  aig0_len := BitVec.ofNat 64 c.aig0Bs.length
  aig1_ptr := c.aig1Ptr
  aig1_len := BitVec.ofNat 64 c.aig1Bs.length
  rmap_ptr := c.rmapPtr
  rmap_len := BitVec.ofNat 64 c.rmapBs.length
  work_ptr := fdNvWorkPtr
  work_cap := fdNvWorkCap

@[expose] public def FdNvCase.descBs (c : FdNvCase) : List UInt8 :=
  let d := c.desc
  Int.toBytes 8 d.aig0_ptr.toInt ++ Int.toBytes 8 d.aig0_len.toInt ++
    (Int.toBytes 8 d.aig1_ptr.toInt ++ Int.toBytes 8 d.aig1_len.toInt) ++
    (Int.toBytes 8 d.rmap_ptr.toInt ++ Int.toBytes 8 d.rmap_len.toInt ++
      (Int.toBytes 8 d.work_ptr.toInt ++ Int.toBytes 8 d.work_cap.toInt))

@[expose] public def FdNvCase.preBs (c : FdNvCase) : List UInt8 :=
  c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs ++ c.hintsBs

@[expose] public def FdNvCase.padPtr (c : FdNvCase) : BitVec 64 :=
  c.hintsPtr + BitVec.ofNat 64 c.hintsBs.length

@[expose] public def FdNvCase.padBs (c : FdNvCase) : List UInt8 :=
  List.replicate (1024 - c.preBs.length) (0 : UInt8)

@[expose] public def FdNvCase.slabBytes (c : FdNvCase) : List UInt8 :=
  c.preBs ++ c.padBs ++ fdNvWorkBs

@[expose] public def FdNvCase.mem (c : FdNvCase) : Mem 64 := c.slabBytes.At fdNvDescPtr

@[expose] public def FdNvCase.slab (c : FdNvCase) : SlabMem where
  base := fdNvDescPtr
  depth := 12
  len := 3072
  tree := BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs

private theorem FdNvCase.descBs_len_eq (c : FdNvCase) : c.descBs.length = 64 := by
  simp only [FdNvCase.descBs, List.length_append, Int.toBytes_length]

private theorem FdNvCase.preBs_len_eq (c : FdNvCase) :
    c.preBs.length =
      64 + c.aig0Bs.length + c.aig1Bs.length + c.rmapBs.length + c.hintsBs.length := by
  simp only [FdNvCase.preBs, FdNvCase.descBs_len_eq, List.length_append]

private theorem FdNvCase.preBs_len_le (c : FdNvCase) : c.preBs.length ≤ 1024 :=
  c.preBs_len_eq ▸ c.hPre

public theorem FdNvCase.slabBytes_len (c : FdNvCase) : c.slabBytes.length = 3072 := by
  have := c.preBs_len_le
  simp only [FdNvCase.slabBytes, FdNvCase.padBs, fdNvWorkBs, List.length_append,
    List.length_replicate]
  omega

public theorem FdNvCase.slab_rel (c : FdNvCase) : c.slab.Rel c.mem := by
  refine ⟨by dsimp [FdNvCase.slab]; decide, by dsimp [FdNvCase.slab]; decide,
    by dsimp only [FdNvCase.slab]; exact BTree.setBytesAux_wf (BTree.zero_wf 12) _ _, fun p => ?_⟩
  have hPreLe := c.preBs_len_le
  dsimp only [FdNvCase.mem]
  rw [get?_At c.slabBytes fdNvDescPtr p (by rw [c.slabBytes_len]; decide)]
  dsimp only [FdNvCase.slab]
  suffices h : ∀ idx : Nat,
      c.slabBytes[idx]? =
        if idx < 3072 then
          some (BTree.get 12 (BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 3072
  · simp only [hlt, ↓reduceIte]
    rw [FdNvCase.slabBytes, List.append_assoc]
    by_cases hw : idx < c.preBs.length
    · rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 12) (off := 0) (k := idx)
        (bs := c.preBs) (by omega) hw
      rw [Nat.zero_add] at hB
      rw [hB]
    · have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
      have hWorkLen : fdNvWorkBs.length = 2048 := List.length_replicate
      rw [List.getElem?_append_right (by omega)]
      have hZero : (c.padBs ++ fdNvWorkBs)[idx - c.preBs.length]? = some (0 : UInt8) := by
        rcases Nat.lt_or_ge (idx - c.preBs.length) c.padBs.length with hltP | hgeP
        · rw [List.getElem?_append_left hltP, FdNvCase.padBs, List.getElem?_replicate]
          simp only [show idx - c.preBs.length < 1024 - c.preBs.length by omega, ↓reduceIte]
        · rw [List.getElem?_append_right hgeP, fdNvWorkBs, List.getElem?_replicate]
          simp only [show idx - c.preBs.length - c.padBs.length < 2048 by omega, ↓reduceIte]
      rw [hZero, BTree.get_setBytesAux_out (BTree.zero_wf 12) (by omega) (by omega)
        (Or.inr (by omega)), BTree.get_zero]
  · simp only [hlt, ↓reduceIte]
    have := c.slabBytes_len
    exact List.getElem?_eq_none (by omega)

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

public theorem FdNvCase.mem_sep (c : FdNvCase) :
    (fdPairMem fdNvDescPtr c.hintsPtr c.desc c.aig0Bs c.aig1Bs c.rmapBs c.hintsBs fdNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem := by
  have hPreLe := c.preBs_len_le
  have hPreEq := c.preBs_len_eq
  have hdLen : c.descBs.length = 64 := c.descBs_len_eq
  have hPadLen : c.padBs.length = 1024 - c.preBs.length := List.length_replicate
  have hwLen : fdNvWorkBs.length = 2048 := List.length_replicate
  have hself : Eq (c.slabBytes.At fdNvDescPtr) c.mem := rfl
  rw [FdNvCase.slabBytes,
    Mem.At_append_sep (c.preBs ++ c.padBs) fdNvWorkBs fdNvDescPtr
      (by simp only [List.length_append, hPadLen, hwLen]; omega),
    show fdNvDescPtr + BitVec.ofNat 64 (c.preBs ++ c.padBs).length = c.desc.work_ptr by
      rw [List.length_append, hPadLen, show c.preBs.length + (1024 - c.preBs.length) = 1024 by
        omega]; rfl,
    Mem.At_append_sep c.preBs c.padBs fdNvDescPtr (by rw [hPadLen]; omega),
    show fdNvDescPtr + BitVec.ofNat 64 c.preBs.length = c.padPtr by
      rw [hPreEq]; simp only [FdNvCase.padPtr, FdNvCase.hintsPtr, FdNvCase.rmapPtr,
        FdNvCase.aig1Ptr, ← bv64_add_ofNat_assoc]; rfl,
    FdNvCase.preBs,
    Mem.At_append_sep _ c.hintsBs fdNvDescPtr (by simp only [List.length_append, hdLen]; omega),
    show fdNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs ++ c.aig1Bs ++ c.rmapBs).length =
        c.hintsPtr by
      simp only [FdNvCase.hintsPtr, FdNvCase.rmapPtr, FdNvCase.aig1Ptr, List.length_append,
        hdLen, ← bv64_add_ofNat_assoc]; rfl,
    Mem.At_append_sep _ c.rmapBs fdNvDescPtr (by simp only [List.length_append, hdLen]; omega),
    show fdNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs ++ c.aig1Bs).length =
        c.desc.rmap_ptr by
      simp only [FdNvCase.desc, FdNvCase.rmapPtr, FdNvCase.aig1Ptr, List.length_append,
        hdLen, ← bv64_add_ofNat_assoc]; rfl,
    Mem.At_append_sep _ c.aig1Bs fdNvDescPtr (by simp only [List.length_append, hdLen]; omega),
    show fdNvDescPtr + BitVec.ofNat 64 (c.descBs ++ c.aig0Bs).length = c.desc.aig1_ptr by
      simp only [FdNvCase.desc, FdNvCase.aig1Ptr, List.length_append, hdLen,
        ← bv64_add_ofNat_assoc]; rfl,
    Mem.At_append_sep c.descBs c.aig0Bs fdNvDescPtr (by rw [hdLen]; omega),
    show fdNvDescPtr + BitVec.ofNat 64 c.descBs.length = c.desc.aig0_ptr by rw [hdLen]; rfl,
    ← bytesMem_eq_At _ c.aig0Bs (by omega), ← bytesMem_eq_At _ c.aig1Bs (by omega),
    ← bytesMem_eq_At _ c.rmapBs (by omega), ← bytesMem_eq_At _ c.hintsBs (by omega),
    ← bytesMem_eq_At _ c.padBs (by omega), ← bytesMem_eq_At _ fdNvWorkBs (by omega)] at hself
  rw [fdPairMem, cecPairDescMem_eq_At]
  dsimp only [Spec.CecPairDesc.At]
  change (Eq (c.descBs.At fdNvDescPtr) ⋆ bytesMem c.desc.aig0_ptr c.aig0Bs ⋆
      bytesMem c.desc.aig1_ptr c.aig1Bs ⋆ bytesMem c.desc.rmap_ptr c.rmapBs ⋆
      bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr fdNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem
  simp only [sep_assoc] at hself ⊢
  rw [sep_comm (bytesMem c.padPtr c.padBs) (bytesMem c.desc.work_ptr fdNvWorkBs)] at hself
  exact hself

public theorem FdNvCase.hints_len (c : FdNvCase) :
    c.hintsBs.length = (BitVec.ofNat 64 c.hintsBs.length).toNat := by
  have := c.preBs_len_le; have := c.preBs_len_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem FdNvCase.a0_len (c : FdNvCase) : c.aig0Bs.length = c.desc.aig0_len.toNat := by
  have := c.preBs_len_le; have := c.preBs_len_eq
  dsimp only [FdNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem FdNvCase.a1_len (c : FdNvCase) : c.aig1Bs.length = c.desc.aig1_len.toNat := by
  have := c.preBs_len_le; have := c.preBs_len_eq
  dsimp only [FdNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem FdNvCase.rm_len (c : FdNvCase) : c.rmapBs.length = c.desc.rmap_len.toNat := by
  have := c.preBs_len_le; have := c.preBs_len_eq
  dsimp only [FdNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem fdNvWorkBs_len : fdNvWorkBs.length = fdNvWorkCap.toNat := by
  rw [fdNvWorkBs, List.length_replicate]; rfl

/-- Filtered C0 function slice (`bv_hash_pair` + `cecCoreModule.fns` + `pairFns`) for `NV-1`. -/
@[expose] public def nvFdFnsOf (pairFns : List Fn) : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns.filter (fun fn => fn.name == "bv_hash_pair") ++
    cecCoreModule.fns ++ pairFns

/-- Reified flat-interpreter table for `nvFdFnsOf pairFns`. -/
@[expose] public def nvFdTblOf (pairFns : List Fn) : List TFlatFn := reifyFns (nvFdFnsOf pairFns)

/-- Inclusion of `nvFdTblOf pairFns` into any linked module `((kissatFns ++ bbCoreFns) ++
cecCoreModule.fns) ++ pairFns`. -/
public theorem nvFdTbl_in_linked_of {linkedEnv : Env} {linkedMod : Module}
    {kissatFns pairFns : List Fn} (hModOk : ModuleOk linkedEnv linkedMod)
    (hFns : linkedMod.fns =
      ((kissatFns ++ LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns) ++ cecCoreModule.fns) ++
        pairFns := by rfl) :
    ∀ e ∈ nvFdTblOf pairFns, e.toFn ∈ linkedMod.fns := by
  refine reifyFns_in hModOk fun fn hfn => ?_
  rw [hFns]
  rcases List.mem_append.mp hfn with h1 | hFd
  · rcases List.mem_append.mp h1 with hBb | hCore
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mp hBb).1))
    · exact List.mem_append_left _ (List.mem_append_right _ hCore)
  · exact List.mem_append_right _ hFd

/-- Generic `NV-1` `Func.wp` pin theorem from a concrete `runCall` reduction on `c.slab`. -/
public theorem fd_nv_pin_of_run {linkedEnv : Env} {linkedMod : Module}
    {tbl : List TFlatFn} {pairName : Sym} {pairBody : Func [i64, i64, i64] [i64]}
    {c : FdNvCase} {fuel : Nat} {retVal : BitVec 64}
    (hModOk : ModuleOk linkedEnv linkedMod) (hTblIn : ∀ e ∈ tbl, e.toFn ∈ linkedMod.fns)
    (hFnMem : (⟨pairName, [i64, i64, i64], [i64], pairBody⟩ : Fn) ∈ linkedMod.fns)
    (hRun : (runCall (as := [i64, i64, i64]) (bs := [i64]) tbl fuel pairName
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
      c.slab).map Prod.fst = some (retVal, ())) :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule linkedMod linkedEnv) pairBody
        (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem Q fdNoXPost →
      ∃ m' : Mem 64, Q (retVal, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst hRun
  have hNodup : (linkedMod.fns.map Fn.name).Nodup := (List.nodup_append.mp hModOk.nodup).1
  obtain ⟨m', _, hQ⟩ := wp_pin_of_runCall hModOk hNodup hTblIn hFnMem c.slab_rel hrun hwp
  exact ⟨m', hQ⟩

/-! ## 4. Shared `ArchClaimTarget` Soundness & `NV-1` Statement Abbreviations -/

/-- Entry memory separation precondition on `τ.abi.T.mach.mem s` for `cec_check_aiger*_pair`. -/
public abbrev TargetPairEntryMem (τ : ArchClaimTarget) {linkedMod : Module} {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl linkedMod [] [] 0 maxB)
    (fnName : Sym) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) : Prop :=
  (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
    τ.abi.entryFrame s ra (cert.bound fnName) ⋆ R) (τ.abi.T.mach.mem s)

/-- Three-way `Eventually` machine soundness statement over `ArchClaimTarget`. -/
public abbrev TargetPairSoundStmt (τ : ArchClaimTarget) {linkedMod : Module} {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl linkedMod [] [] 0 maxB)
    (fnName : Sym) (hh : τ.abi.T.mach.Host) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs : List UInt8) (R : Mem 64 → Prop) (AccP SatP : Prop) : Prop :=
  Eventually (τ.abi.T.mach.step hh)
    (fun st =>
      τ.abi.T.mach.pc st = ra ∧
      τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
      τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
      (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 ∨
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 ∨
        τ.abi.retGpr (τ.abi.T.mach.data st) = fdReject64) ∧
      (∃ workBs', workBs'.length = d.work_cap.toNat ∧
        (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
          τ.abi.exitFrame s (cert.bound fnName) ⋆ R)
          (τ.abi.T.mach.mem (τ.abi.T.mach.data st))) ∧
      (τ.abi.retGpr (τ.abi.T.mach.data st) = fdAccept64 → AccP) ∧
      (τ.abi.retGpr (τ.abi.T.mach.data st) = fdSat64 → SatP))
    (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh fnName))

/-- Single-outcome (`retGpr = retVal → OutP`) `Eventually` statement over `ArchClaimTarget`. -/
public abbrev TargetPairOutcomeStmt (τ : ArchClaimTarget) {linkedMod : Module}
    {maxB : Nat} (_cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl linkedMod [] [] 0 maxB)
    (fnName : Sym) (hh : τ.abi.T.mach.Host) (s : τ.abi.T.mach.MData) (ra : τ.abi.T.mach.Addr)
    (retVal : BitVec 64) (OutP : Prop) : Prop :=
  Eventually (τ.abi.T.mach.step hh)
    (fun st =>
      τ.abi.T.mach.pc st = ra ∧
      τ.abi.calleeSavedOk s (τ.abi.T.mach.data st) ∧
      τ.abi.spRestored s (τ.abi.T.mach.data st) ∧
      (τ.abi.retGpr (τ.abi.T.mach.data st) = retVal → OutP))
    (τ.abi.T.mach.mkState s (τ.abi.T.mach.labelAddr hh fnName))

/-- Concrete `NV-1` `cert.host` execution statement over `ArchClaimTarget` and `FdNvCase`. -/
public abbrev TargetPairNvRunStmt (τ : ArchClaimTarget) {linkedMod : Module} {maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl linkedMod [] [] 0 maxB)
    (fnName : Sym) (c : FdNvCase) (retVal : BitVec 64) (OutP : Prop) : Prop :=
  Eventually (τ.abi.T.mach.step cert.host)
    (fun st => τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
      τ.abi.retGpr (τ.abi.T.mach.data st) = retVal ∧ OutP)
    (τ.abi.T.mach.mkState
      (τ.abi.init.initState (as := [i64, i64, i64]) (cert.bound fnName) c.slabBytes
        (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()))
      (τ.abi.T.mach.labelAddr cert.host fnName))

/-! ## 5. Shared `BenchAbi` + `LinkedCert` Soundness & Non-Vacuity Combinators -/

/-- Lift a trailing pair-checker row of `pairSpecs` into `Env.linkUnion` with `AccP` / `SatP`. -/
public theorem fd_linkedEnv_pair_spec_intro
    {baseMod pairMod : Module} {baseEnv : Env} {pairSpecs : List SpecEntry}
    {redFns : List Fn} {pairName : Sym} {pairBody : Func [i64, i64, i64] [i64]}
    {miterRel : List UInt8 → List UInt8 → List UInt8 → (CecMiter → Prop) → Prop} {AccP : Prop}
    (hSplit : pairMod.fns = redFns ++ [⟨pairName, [i64, i64, i64], [i64], pairBody⟩])
    (hNodup : (pairSpecs.map SpecEntry.name).Nodup) (idx : Nat)
    (hRow : pairSpecs[idx]? =
      some ⟨pairName, [i64, i64, i64], [i64], cecCheckPairSpecOf miterRel, true⟩)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m)
    (hLiftAcc : miterRel aig0Bs aig1Bs rmapBs MiterEquiv → AccP) :
    (Env.linkUnion baseMod baseEnv pairMod (Env.ofTable pairSpecs))
      pairName [i64, i64, i64] [i64] (descPtr, hintsPtr, hintsLen, ()) m
      (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs R
        AccP (miterRel aig0Bs aig1Bs rmapBs MiterNonEquiv)) fdNoXPost := by
  have hPairSig :
      (⟨pairName, [i64, i64, i64], [i64], pairBody⟩ : Fn).sig ∈ pairMod.fns.map Fn.sig :=
    List.mem_map_of_mem (by rw [hSplit]; exact List.mem_append_right _ List.mem_cons_self)
  exact Env.linkUnion_inr hPairSig
    (fdEnv_row_at hNodup idx
      ⟨pairName, [i64, i64, i64], [i64], cecCheckPairSpecOf miterRel, true⟩ hRow
      (fun _ _ _ _ h => h) (descPtr, hintsPtr, hintsLen, ()) m _ fdNoXPost
      (fd_pair_spec_strengthen descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs
        R m hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm hLiftAcc))

/-- Generic `Defined ∧ FnSpec` lift for a 3-`i64` front-door entry over `BenchAbi`. -/
public theorem fd_fnSpec_of_linked_cert
    {linkedEnv : Env} {linkedMod : Module} {pairName : Sym}
    {pairBody : Func [i64, i64, i64] [i64]}
    (hModOk : ModuleOk linkedEnv linkedMod)
    (hFnMem : (⟨pairName, [i64, i64, i64], [i64], pairBody⟩ : Fn) ∈ linkedMod.fns)
    (hNoExit : ∀ f as bs xs m Q X X', linkedEnv f as bs xs m Q X → linkedEnv f as bs xs m Q X')
    (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl linkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh pairName ∧
      A.T.FnSpec hh pairName
        (linkedEnv pairName [i64, i64, i64] [i64]) (cert.bound pairName) 0 :=
  cert.fnSpec_noExit_id hh linkedEnv k₀ hc hu
    (moduleOk_checkAcyclic hModOk) (moduleOk_wf hModOk) (moduleOk_wp hModOk) hFnMem
    (legalSig_three_i64 A.legalSig_i64) A.legalSig_i64
    (fun args m Q X X' h => hNoExit _ _ _ args m Q X X' h)

/-- Generic 3-way `Eventually` machine soundness for `cec_check_aiger*_pair` over `BenchAbi`. -/
public theorem fd_sound_of_linked_cert
    {linkedEnv : Env} {linkedMod : Module} {pairName : Sym} {AccP SatP : Prop}
    (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl linkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hFn : A.T.FnSpec hh pairName
      (linkedEnv pairName [i64, i64, i64] [i64]) (cert.bound pairName) 0)
    (hSpecIntro : ∀ m,
      (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ emp) m →
      linkedEnv pairName [i64, i64, i64] [i64] (descPtr, hintsPtr, hintsLen, ()) m
        (fdCheckPairPost descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs emp AccP SatP)
        fdNoXPost)
    (harg0 : A.argAt 0 s = descPtr) (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen) (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound pairName) ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 ∨
          A.retGpr (A.T.mach.data st) = fdSat64 ∨
          A.retGpr (A.T.mach.data st) = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            A.exitFrame s (cert.bound pairName) ⋆ R)) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → AccP) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → SatP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName)) := by
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hmEmp :
      (fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ emp) m := by
    rw [sep_emp]; exact hm
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hFn (hSpecIntro m hmEmp) s ra R
      (A.argsIn_3 harg0 harg1 harg2) hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨workBs', hwLen, hres, hm', hacc, hsat⟩, hmSt⟩
  rw [sep_emp] at hm'
  exact ⟨hpc, hcs, hsp', hres,
    ⟨workBs', hwLen, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmSt⟩, hacc, hsat⟩

/-- Project `fd_sound_of_linked_cert` onto its `fdAccept64` branch. -/
public theorem fd_accept_of_sound
    {A : BenchAbi} {pairName : Sym} {hh : A.T.mach.Host} {s : A.T.mach.MData}
    {ra : A.T.mach.Addr} {Foot : List UInt8 → Mem 64 → Prop} {cap : Nat} {AccP SatP : Prop}
    (h : Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 ∨
          A.retGpr (A.T.mach.data st) = fdSat64 ∨
          A.retGpr (A.T.mach.data st) = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = cap ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Foot workBs')) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → AccP) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → SatP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName))) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → AccP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName)) :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcs, hsp', _, _, hacc, _⟩ => ⟨hpc, hcs, hsp', hacc⟩) h

/-- Project `fd_sound_of_linked_cert` onto its `fdSat64` branch. -/
public theorem fd_cex_of_sound
    {A : BenchAbi} {pairName : Sym} {hh : A.T.mach.Host} {s : A.T.mach.MData}
    {ra : A.T.mach.Addr} {Foot : List UInt8 → Mem 64 → Prop} {cap : Nat} {AccP SatP : Prop}
    (h : Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 ∨
          A.retGpr (A.T.mach.data st) = fdSat64 ∨
          A.retGpr (A.T.mach.data st) = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = cap ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Foot workBs')) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → AccP) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → SatP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName))) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → SatP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName)) :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hcs, hsp', _, _, _, hsat⟩ => ⟨hpc, hcs, hsp', hsat⟩) h

/-- Lift an accept-branch `Eventually` witness with `AccP → CombP` onto combinational `CombP`. -/
public theorem fd_comb_of_accept
    {A : BenchAbi} {pairName : Sym} {hh : A.T.mach.Host} {s : A.T.mach.MData}
    {ra : A.T.mach.Addr} {AccP CombP : Prop} (hComb : AccP → CombP)
    (h : Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → AccP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName))) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → CombP))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh pairName)) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hsp', hacc⟩ => ⟨hpc, hcs, hsp', fun hEq => hComb (hacc hEq)⟩) h

/-- Closed `A.init` `cert.host` execution non-vacuity lift for any `FdNvCase` + static `OutP`. -/
public theorem fd_nv_run_of_linked_cert
    {linkedEnv : Env} {linkedMod : Module} {tbl : List TFlatFn}
    {pairName : Sym} {pairBody : Func [i64, i64, i64] [i64]} {OutP : Prop}
    (hModOk : ModuleOk linkedEnv linkedMod) (hTblIn : ∀ e ∈ tbl, e.toFn ∈ linkedMod.fns)
    (hFnMem : (⟨pairName, [i64, i64, i64], [i64], pairBody⟩ : Fn) ∈ linkedMod.fns)
    (hNoExit : ∀ f as bs xs m Q X X', linkedEnv f as bs xs m Q X → linkedEnv f as bs xs m Q X')
    (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl linkedMod [] [] 0 maxB)
    (hb : cert.bound pairName ≤ A.maxStack)
    (c : FdNvCase) (retVal : BitVec 64)
    (hRun : (runCall (as := [i64, i64, i64]) (bs := [i64]) tbl 200000 pairName
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.slab).map Prod.fst =
      some (retVal, ()))
    (hOut : OutP) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = retVal ∧ OutP)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound pairName) c.slabBytes
          (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host pairName)) :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hret⟩ => ⟨hpc, hret, hOut⟩)
    (nvLinkedCert_run_ret64 A hModOk hTblIn cert hFnMem rfl rfl rfl
      (legalSig_three_i64 A.legalSig_i64)
      (fun xs m Q X X' h => hNoExit _ _ _ xs m Q X X' h)
      (A.assignArgs_i64 3 (by decide)) hb c.slabBytes
      (by rw [c.slabBytes_len]; exact Nat.le_trans (by decide) A.maxMem_ge)
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
      c.mem c.slab rfl c.slab_rel 200000 retVal hRun)

end LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
