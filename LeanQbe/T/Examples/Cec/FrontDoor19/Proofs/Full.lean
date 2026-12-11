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
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterC
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterD
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiter
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.CheckReset

/-!
# AIGER 1.9 Front-Door Module Composition & End-to-End `TraceEquiv` Bridge

Instantiates the shared parametric `FrontDoor.Proofs` stage and driver theorems onto `Aiger19`
and composes `cecFd19Reducer_moduleOk`, `cecFd19Pair_moduleOk`,
`cec_build_aiger19_step_miter_implies_traceEquiv`, and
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
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header (fd_hdr_fns)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

/-! ## 1. AIGER 1.9 Stage & Driver Instantiations from Parametric `FrontDoor.Proofs` -/

private theorem parseJusticeSizesAux_pos_le {bs : List UInt8} :
    ∀ cnt pos acc arr pos', pos ≤ bs.length →
      parseJusticeSizesAux bs cnt pos acc = some (arr, pos') → pos' ≤ bs.length := by
  intro cnt; induction cnt with
  | zero =>
    intro pos acc arr pos' hLe hEq; rw [parseJusticeSizesAux.eq_1] at hEq; simp at hEq; omega
  | succ cnt ih =>
    intro pos acc arr pos' hLe hEq; rw [parseJusticeSizesAux.eq_2] at hEq
    cases hD : parseDec bs pos with
    | none => simp [hD] at hEq
    | some p1 =>
      rcases p1 with ⟨sz, pos1⟩; simp only [hD] at hEq
      cases hC : parseCh bs pos1 10 with
      | none => simp [hC] at hEq
      | some pos2 =>
        simp only [hC] at hEq
        exact ih pos2 (acc.push sz.toNat) arr pos' (parseCh_pos_le_len hC) hEq

private theorem parseJusticeLitsAux_pos_le {bs : List UInt8} {M : Nat} {sizes : Array Nat} :
    ∀ k idx pos acc arr pos', sizes.size - idx ≤ k → pos ≤ bs.length →
      parseJusticeLitsAux bs M sizes idx pos acc = some (arr, pos') → pos' ≤ bs.length := by
  intro k; induction k with
  | zero =>
    intro idx pos acc arr pos' hk hLe hEq; rw [parseJusticeLitsAux.eq_1] at hEq
    have hNLt : ¬ (idx < sizes.size) := by omega
    simp only [hNLt, ↓reduceDIte] at hEq; simp at hEq; omega
  | succ k ih =>
    intro idx pos acc arr pos' hk hLe hEq; rw [parseJusticeLitsAux.eq_1] at hEq
    by_cases hLt : idx < sizes.size
    · simp only [hLt, ↓reduceDIte] at hEq
      cases hL : parseLitSecAux bs M sizes[idx] pos #[] with
      | none => simp [hL] at hEq
      | some p1 =>
        rcases p1 with ⟨lits, pos1⟩; simp only [hL] at hEq
        have hP1Le := parseAigOutsAux_pos_le_len hLe hL
        exact ih (idx + 1) pos1 (acc.push lits) arr pos' (by omega) hP1Le hEq
    · simp only [hLt, ↓reduceDIte] at hEq; simp at hEq; omega

private theorem fd19InitOk_with_bufs {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal piVal' r1Latch r1Latch' lnxt0 lnxt0' out0 out0' lnxt1 lnxt1' out1 out1' :
      List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm)
    (hCec : cec2Bs'.length = s.cec2_len.toNat)
    (hPi : piVal'.length = hdr0.I) (hR1 : r1Latch'.length = hdr1.L)
    (hL0 : lnxt0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : lnxt1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal' r1Latch' lnxt0' out0' lnxt1' out1'
      hdr0 hdr1 rm :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    (fdInitBase_with_bufs (fd19InitOk_to_base h) hCec hPi hR1 hL0 hO0 hL1 hO1).2.2⟩

private abbrev Fd19ExtraWit : Type :=
  Array UInt32 × Array LatchReset × Nat × Array UInt32 × Array LatchReset × Nat

private abbrev Fd19SkipWit : Type :=
  Array UInt32 × Array Nat × Array (Array UInt32) × Array UInt32 × Nat × Nat × Nat

private def Fd19SkipRel (bs : List UInt8) (hdr : AigerHdr19) (pO pM : Nat)
    (w : Fd19SkipWit) : Prop :=
  let (bad, jSz, justice, fair, p4, p6, p7) := w
  parseLitSecAux bs hdr.M hdr.B pO #[] = some (bad, p4) ∧
  parseJusticeSizesAux bs hdr.J p4 #[] = some (jSz, p6) ∧
  parseJusticeLitsAux bs hdr.M jSz 0 p6 #[] = some (justice, p7) ∧
  parseLitSecAux bs hdr.M hdr.F p7 #[] = some (fair, pM)

private theorem fd19_parse_latches_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19ParseLatchesSpec xs m Q X → Func.wp Γ fd_parse_latches_body xs m Q X :=
  fd_parse_latches_wp_of AigerHdr19.toAigerHdr Fd19InitOk fd19InitOk_to_base Γ hPch hPnum

private theorem fd19_parse_outs_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19ParseOutsSpec xs m Q X → Func.wp Γ fd_parse_outs_body xs m Q X :=
  fd_parse_outs_wp_of AigerHdr19.toAigerHdr Fd19InitOk fd19InitOk_to_base Γ hPch hPnum

private theorem fd19_emit_ands_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fd19EmitAndsSpec xs m Q X → Func.wp Γ fd_emit_ands_body xs m Q X :=
  fd_emit_ands_wp_of AigerHdr19.toAigerHdr Fd19InitOk fd19InitOk_to_base Γ hWr32 hPvar hRG hRI

private theorem cec_build_aiger19_step_miter_wp (Γ : Env)
    (hInit : Γ.Has "fd19_init_ctx" fd19InitCtxSpec)
    (hFill : Γ.Has "fd_fill_tables" fdFillTablesSpec)
    (hLatches : Γ.Has "fd_parse_latches" fd19ParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fd19ParseOutsSpec)
    (hSkip : Γ.Has "fd19_skip_props" fd19SkipPropsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fd19EmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec) :
    ∀ xs m Q X, cecBuildAiger19StepMiterSpec xs m Q X →
      Func.wp Γ cec_build_aiger19_step_miter_body xs m Q X :=
  cec_build_step_miter_wp_of (Extra := Fd19ExtraWit) (Mid := Fd19SkipWit) AigerHdr19.toAigerHdr
    "fd19_init_ctx" Fd19InitOk _
    (fun a0 a1 _ h0 h1 rm p0 p1 (ln0, lr0, p20, ln1, lr1, p21) =>
      parseAigerHdr19 a0 = some (h0, p0) ∧ parseAigerHdr19 a1 = some (h1, p1) ∧
      h0.C = 0 ∧ h1.C = 0 ∧
      parseLatchesAux a0 h0.I h0.M h0.L 0 p0 #[] #[] = some (ln0, lr0, p20) ∧
      parseLatchesAux a1 h1.I h1.M h1.L 0 p1 #[] #[] = some (ln1, lr1, p21) ∧
      Fd19ResetCompatArrays lr0 lr1 rm h1.L)
    (fun _ _ cx side k =>
      Expr.call "fd19_skip_props" (as := [i64, i32]) (bs := [.bool])
        (Arg.var cx, Arg.imm side, ()) fun pS =>
        Expr.jnz (Arg.var pS.fst) k (Expr.ret (Arg.imm 0, ())))
    Fd19SkipRel _
    (fun h => fd19InitOk_to_base h) (fun h => h) (fun h => h)
    (fun h c p r l0 o0 l1 o1 => fd19InitOk_with_bufs h c p r l0 o0 l1 o1)
    (fun hk cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm
        ln0 lr0 p20 ln1 lr1 p21 m1 hCxNz hInitOk hH0 hH1 hLat0 hLat1 hRst
        hWp hWc hA0p hA1p hRmp hm1 =>
      hk cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm
        (ln0, lr0, p20, ln1, lr1, p21) m1 hCxNz hInitOk
        (parseAigerHdr19_props hH0).2.2.2.2.2.2.2.1
        (parseAigerHdr19_props hH1).2.2.2.2.2.2.2.1
        ⟨hH0, hH1, hInitOk.2.2.1, hInitOk.2.2.2.1, hLat0, hLat1, hRst⟩
        hWp hWc hA0p hA1p hRmp hm1)
    (fun (_, _, _, _, _, _) ⟨hH0, hH1, hC0, hC1, hLat0I, hLat1I, hRst⟩
        _ _ _ _ _ ⟨_, _, _, _, _, _, _⟩ _ _ _
        hLat0 hOut0 ⟨hB0, hJS0, hJL0, hF0⟩ hAnd0 => by
      simp only [hLat0, Option.some.injEq, Prod.mk.injEq] at hLat0I
      obtain ⟨h0, hP0, hC0Sz, hBase0⟩ :=
        parseAiger19_of_stages hH0 hC0 hLat0 hOut0 hB0 hJS0 hJL0 hF0 hAnd0
      refine ⟨hBase0 ▸ (parseAiger19_wf hP0).base_wf, ?_⟩
      intro _ _ _ _ _ ⟨_, _, _, _, _, _, _⟩ _ _ _
        hLat1 hOut1 ⟨hB1, hJS1, hJL1, hF1⟩ hAnd1
      simp only [hLat1, Option.some.injEq, Prod.mk.injEq] at hLat1I
      obtain ⟨h1, hP1, hC1Sz, hBase1⟩ :=
        parseAiger19_of_stages hH1 hC1 hLat1 hOut1 hB1 hJS1 hJL1 hF1 hAnd1
      refine ⟨hBase1 ▸ (parseAiger19_wf hP1).base_wf,
        fun p res workBs' hLe hWNz hW8 hRm hProb hTake =>
          ⟨h0, h1, _, p, hLe, hWNz, hW8, hP0, hP1, hC0Sz, hC1Sz,
            by rwa [hBase0, hBase1], ?_, by rwa [hBase0, hBase1], hTake⟩⟩
      rw [← fd19ResetCompatArrays_iff_resetCompat, hBase0, hBase1]
      dsimp only
      rwa [hLat0I.2.1, hLat1I.2.1])
    Γ hInit hFill hLatches hOuts
    (fun side cxPtr sO a0 a1 rmBs cec2 ln0 out0 ln1 out1 raw0 raw1 rm Rframe Q _ _ mO
        hSide hPosOLe hInitO hmO hFail hCont => by
      apply wp_call_of_spec; apply hSkip
      dsimp only [vals, Arg.val]
      refine ⟨sO, a0, a1, rmBs, cec2, fdPiValList rm raw0.I,
        fdRemap1LatchList raw0.I raw0.L rm, ln0, out0, ln1, out1, raw0, raw1, rm,
        Rframe, hInitO, hmO, ?_⟩
      intro okS sM mM hST hSF hmM
      rw [wp_jnz]; constructor
      · intro hOkS
        dsimp only [Arg.val] at hOkS
        rcases hSide with rfl | rfl
        · have hb0 : (0#32 == 0#32) = true := rfl
          have hST' := hST hOkS; simp only [hb0, ↓reduceIte] at hST' hPosOLe
          obtain ⟨bad, jSz, jst, fair, p4, p6, p7, p8, hB, hJS, hJL, hF, hsM⟩ := hST'
          have hp4 := parseAigOutsAux_pos_le_len hPosOLe hB
          have hp6 := parseJusticeSizesAux_pos_le raw0.J p4 #[] jSz p6 hp4 hJS
          have hp7 := parseJusticeLitsAux_pos_le jSz.size 0 p6 #[] jst p7 (Nat.le_refl _) hp6 hJL
          have hp8 := parseAigOutsAux_pos_le_len hp7 hF
          exact hCont sM p8 (bad, jSz, jst, fair, p4, p6, p7) mM
            (by simp only [hb0, ↓reduceIte]; exact ⟨hsM, hp8, hB, hJS, hJL, hF⟩) hmM
        · have hb1 : (1#32 == 0#32) = false := rfl
          have hST' := hST hOkS; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hST' hPosOLe
          obtain ⟨bad, jSz, jst, fair, p4, p6, p7, p8, hB, hJS, hJL, hF, hsM⟩ := hST'
          have hp4 := parseAigOutsAux_pos_le_len hPosOLe hB
          have hp6 := parseJusticeSizesAux_pos_le raw1.J p4 #[] jSz p6 hp4 hJS
          have hp7 := parseJusticeLitsAux_pos_le jSz.size 0 p6 #[] jst p7 (Nat.le_refl _) hp6 hJL
          have hp8 := parseAigOutsAux_pos_le_len hp7 hF
          exact hCont sM p8 (bad, jSz, jst, fair, p4, p6, p7) mM
            (by simp only [hb1, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hsM, hp8, hB, hJS, hJL, hF⟩) hmM
      · intro hNoS
        dsimp only [Arg.val] at hNoS
        have hFS : okS = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoS; cases hNoS
        rw [hSF hFS] at hmM; rw [wp_ret]; exact hFail mM hmM)
    hAnds hPo hLatch

private theorem cec_check_aiger19_pair_wp (Γ : Env)
    (hBuild : Γ.Has "cec_build_aiger19_step_miter" cecBuildAiger19StepMiterSpec)
    (hCheckBytes : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, cecCheckAiger19PairSpec xs m Q X →
      Func.wp Γ cec_check_aiger19_pair_body xs m Q X :=
  cec_check_pair_wp_of "cec_build_aiger19_step_miter" _ Fd19MiterRel
    (fun ⟨h0, h1, rm, p, hLe, _, _, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hTake⟩ =>
      ⟨h0.base, h1.base, rm, p, hLe, (parseAiger19_wf hP0).base_wf,
        (parseAiger19_wf hP1).base_wf, hRm, hProb, hTake,
        fun _ hP => ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hP⟩⟩)
    Γ hBuild hCheckBytes

/-! ## 2. Canonical Specification Tables & Environments -/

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

/-! ## 3. Structural Table & Module Soundness Proofs -/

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

/-! ## 4. End-to-End Reducer & Pair-Checker Composition to `TraceEquiv` -/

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
