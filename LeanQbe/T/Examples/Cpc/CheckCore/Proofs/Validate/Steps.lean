/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.OneStep
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# `cpc_validate_steps` Loop WP Proof (`Cpc.Proofs.Validate.Steps`)

Proves `cpc_validate_steps_wp` (`<= std3`, `set_option framecalc.check true`,
`0` `maxHeartbeats` bumps):
1. Loops `cpc_validate_one_step` over `0 ..< st->n_steps` preserving `RawStepLoopInv`.
2. Collapses `CpcWork.At` back to `region workPtr workLen.toNat` on any failure exit
   (`pos == 0ULL` or `st->cur_depth != 0u`).
3. Clears `fact[0 ..< n_steps]` back to `CPC_NONE_ID` on success (`1ULL`), establishing
   `validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true` and restoring
   `CpcWorkReady` for Pass-2 `cpc_replay`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC
private theorem ld_ch_8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_sorts_x) m) (ha : a.val = base + 8#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 8 hm ha ch.toBytes_length (by decide) ch.slice_n_sorts_x hk
private theorem ld_ch_12 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_syms_x) m) (ha : a.val = base + 12#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 12 hm ha ch.toBytes_length (by decide) ch.slice_n_syms_x hk
private theorem ld_ch_16 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_nodes_x) m) (ha : a.val = base + 16#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 16 hm ha ch.toBytes_length (by decide) ch.slice_n_nodes_x hk
private theorem ld_ch_20 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_pool_x) m) (ha : a.val = base + 20#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 20 hm ha ch.toBytes_length (by decide) ch.slice_n_pool_x hk
private theorem ld_ch_24 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_lit_x) m) (ha : a.val = base + 24#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 24 hm ha ch.toBytes_length (by decide) ch.slice_n_lit_x hk

private theorem unpack_workReady_mem
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
    wl.totalBytes ≤ workLen.toNat ∧
    ∃ ws0 : CpcWork,
      ws0.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32 ∧
      ws0.fact.length = cpcFactCap wl ∧
      ws0.fact.take c.header.nSteps.toNat = List.replicate c.header.nSteps.toNat 0xFFFFFFFF#32 ∧
      ws0.scope.length = 2 * c.header.maxDepth.toNat ∧
      ws0.mark.length = cpcMarkCap wl ∧
      ws0.mark.take (p.header.nNodes.toNat + c.header.nNodesX.toNat) =
        List.replicate (p.header.nNodes.toNat + c.header.nNodesX.toNat) 0#32 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws0 ⋆ R) m := by
  dsimp only
  have hm1 : (CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hm1 with ⟨mW, mRest, hun, hdisj, hW, hRest⟩
  unfold CpcWorkReady at hW
  rcases hW with ⟨hfit, hle, ws0, hst, hfL, hfT, hscL, hmL, hmT, hAt⟩
  exact ⟨hfit, hle, ws0, hst, hfL, hfT, hscL, hmL, hmT,
    (by fperm (sep_iff.mpr ⟨mW, mRest, hun, hdisj, hAt, hRest⟩))⟩

public theorem cpc_validate_steps_wp (Γ : Env)
    (hOneStep : Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec) :
    ∀ xs m Q X, cpcValidateStepsSpec xs m Q X →
      Func.wp Γ cpc_validate_steps_body xs m Q X := by
  rintro ⟨workPtr, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, R, hdag, hv, hsp, hdc, hvt, hmReady, hQ⟩
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotSBnd htotSyBnd htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert := by
    refine ⟨hpf, hin0Fit, ?_⟩; simp only [↓reduceIte, ← hpHdr, ← hcHdr]
    exact ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  have hnStepsMax : c.header.nSteps.toNat < noneId.toNat := by
    rw [hcHdr]; exact hcf.2.2.2.1
  have hnSteps32 : c.header.nSteps.toNat < 2 ^ 32 :=
    Nat.lt_trans hnStepsMax (by decide)
  have hcStepsProps : c.steps.size = c.header.nSteps.toNat ∧
      (encodeSteps c.steps.toList).length = c.header.stepWords.toNat := by
    unfold Cert.WellFramed Cert.wellFramedB at hcWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
    exact ⟨by omega, by omega⟩
  have hwalk0 : RawStepsWalk cert c.header.layout.stepOff 0
      c.header.nSteps.toNat c.header.stepWords.toNat := by
    have hw := hcf.2.2.2.2.2.2.2.2; rwa [← hcHdr] at hw
  rcases unpack_workReady_mem hmReady with
    ⟨hworkFit, hwlLe, ws0, hst0, hfact0Len, _, hscope0Len, hmark0Len, hmark0Take, hm0⟩
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp
  -- Failure helper collapsing any `RawStepLoopInv` `CpcWork.At` back to `region`
  have collapseErr : ∀ {stepIdxN posN : Nat} {ws : CpcWork} {mL : Mem 64},
      RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c allNodes stepIdxN posN ws →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          ws ⋆ R) mL →
      Q (0#64, ()) mL := fun {_ _ ws mL} hinv hmL => by
    rcases hinv with ⟨_, _, _, hfL, hscL, hmL', _, _, _, _, _, _⟩
    have hmFront : (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mL := by fperm hmL
    have hmReg := cpcWork_collapse_region htotN32 hworkFit hwlLe hfL hscL hmL' hmFront
    exact hQ 0#64 mL (Or.inl rfl) (fun _ => (by fperm hmReg))
      (fun h => absurd h (by decide))
  -- Initial `RawStepLoopInv` at `(stepIdx = 0, pos = 0, ws0)`
  have hinv0 : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes 0 0 ws0 := by
    have hcd0 : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
    refine ⟨Nat.zero_le _, by rw [hcd0]; exact Nat.zero_le _, by rw [hcd0]; exact hst0,
      hfact0Len, hscope0Len, hmark0Len, hmark0Take,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hsc => by rw [hcd0] at hsc; simp [decodeRawScopes] at hsc,
      by simp [hcStepsProps.2], hwalk0, ?_⟩
    rw [hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
    simp [decodeRawScopes]
  -- Pre-loop loads of `st->cert_ptr` and `certHdrAt cert` fields to form `step_base`
  have hmWs0 := hm0
  focus_slice .state at hmWs0
  dsimp only [Ws.Store.get] at hmWs0
  have hmSt0 : (bytes workPtr ws0.state.toBytes ⋆
      (Ws.Rest
        (cpcWorkSchema workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat -
            (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)).toSetLens.toStateLens
        ws0 [.state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m :=
    (by fperm hmWs0)
  let ch := certHdrAt cert
  have hmCh : (bytes certPtr ch.toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆
       (bytes in0Ptr in0 ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws0 ⋆
        R))) m :=
    bytes_focus_certHdr hcf.1 (by omega) (by fperm hm0)
  have hst0Cert : ws0.state.cert_ptr = certPtr := by rw [hst0]; rfl
  unfold Func.wp cpc_validate_steps_body
  try c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cert_ptr ?_
  try c0_hstraight; rw [hst0Cert]
  iterate 4 (
    (try c0_hstraight)
    first | refine ld_ch_8 ch hmCh ?_ | refine ld_ch_12 ch hmCh ?_ |
      refine ld_ch_16 ch hmCh ?_ | refine ld_ch_20 ch hmCh ?_ | refine ld_ch_24 ch hmCh ?_)
  try c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cert_ptr ?_
  try c0_hstraight; rw [hst0Cert]
  first | refine ld_ch_8 ch hmCh ?_ | refine ld_ch_12 ch hmCh ?_ |
    refine ld_ch_16 ch hmCh ?_ | refine ld_ch_20 ch hmCh ?_ | refine ld_ch_24 ch hmCh ?_
  c0_hstraight
  dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
    show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl]
  rw [cert_stepBase_off_bv hcf hcHdr certPtr]
  clear hmWs0 hmSt0 hmCh
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  -- Main step loop `while (step_idx < st->n_steps)`
  refine wp_loop_inv (ts := [i64, i32])
    (fun (pos, stepIdx, ()) mL =>
      ∃ ws : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes stepIdx.toNat pos.toNat ws ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R) mL)
    (fun (_, stepIdx, ()) _ => c.header.nSteps.toNat - stepIdx.toNat)
    (fun J hJ => ?_) (fun J (pos, stepIdx, ()) mL hinvEx ih => ?_)
  · c0_hfast_nogrp_nobound
    exact hJ (0#64, 0#32, ()) m ⟨ws0, hinv0, hm0⟩
  · rcases hinvEx with ⟨ws, hinv, hmL⟩
    have hinvCopy := hinv
    rcases hinv with ⟨hstepLe, _, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
      _, _, _, _, hloopImp⟩
    have hmWsL := hmL
    focus_slice .state at hmWsL
    dsimp only [Ws.Store.get] at hmWsL
    have hmStL : (bytes workPtr ws.state.toBytes ⋆
        (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
           ws [.state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mL :=
      (by fperm hmWsL)
    have hstNSteps : ws.state.n_steps = c.header.nSteps.toBitVec := by rw [hstEq]; rfl
    try c0_hstraight
    refine wp_load_state_u32 112 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_n_steps ?_
    c0_hstraight; rw [hstNSteps]
    refine wp_jnz_split' (fun hltB => ?_) (fun hnotLtB => ?_)
    · -- Loop body: `step_idx < n_steps`
      have hstepLt : stepIdx.toNat < c.header.nSteps.toNat := by
        dsimp only [Arg.val] at hltB
        simpa [BitVec.ult] using hltB
      clear hltB; try c0_hstraight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOneStep
      refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, R, hdagTrue, hv, hsp, hdc, hvt, hworkFit, hwlLe,
        rfl, hstepLt, hinvCopy, hmL, fun nextPos m' hzero hnz => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun hzB => ?_) (fun hnzB => ?_)
      · have hz : nextPos = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hzB; exact hzB)
        rw [hzero hz]; c0_hfast_nogrp_nobound
        exact collapseErr hinvCopy hmL
      · have hnz' : nextPos ≠ 0#64 := of_decide_eq_false (by dsimp [Arg.val] at hnzB; exact hnzB)
        rcases hnz hnz' with ⟨ws', hinv', _, hm'⟩
        c0_hfast_nogrp_nobound
        have hsucc : (stepIdx + 1#32).toNat = stepIdx.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ih (nextPos, stepIdx + 1#32, ()) m' (by dsimp only; rw [hsucc]; omega)
          ⟨ws', by rwa [hsucc], hm'⟩
    · -- Loop exit: `step_idx == n_steps`
      have hstepGe : c.header.nSteps.toNat ≤ stepIdx.toNat := by
        dsimp only [Arg.val] at hnotLtB
        simpa [BitVec.ult] using hnotLtB
      have hstepEq : stepIdx.toNat = c.header.nSteps.toNat := by omega
      clear hnotLtB; try c0_hstraight
      refine wp_load_state_u32 120 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_cur_depth ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by
          c0_hfast_nogrp_nobound; exact collapseErr hinvCopy hmL)
        (fun hcd0B => ?_)
      have hcd0 : ws.state.cur_depth = 0#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcd0B; exact hcd0B)
      have hloopDone : validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true := by
        apply hloopImp
        have hdropNil : c.steps.toList.drop stepIdx.toNat = [] :=
          List.drop_eq_nil_of_le (by simp [hcStepsProps.1, hstepEq])
        rw [hdropNil, hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl]
        rfl
      try c0_hstraight
      refine wp_load_state_u64 48 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_fact_off ?_; try c0_hstraight
      refine wp_load_state_u32 112 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_n_steps ?_; try c0_hstraight
      have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
      rw [hstFactOff, hstNSteps]
      have hmFactL := hmL
      focus_slice .fact at hmFactL
      dsimp only [Ws.Store.get] at hmFactL
      have hmFactFront : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
             ws [.fact] ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))) mL :=
        (by fperm hmFactL)
      have hfactBaseFit :
          (workPtr + BitVec.ofNat 64 wl.factOff).toNat + 4 * ws.fact.length < 2 ^ 64 := by
        rcases hwp with ⟨hfOff, _, _, _, _, _, _, _, _, _, _, _, _⟩
        have hfOff' : wl.factOff = 128 := hfOff
        rw [hfactLen, hfOff', show BitVec.ofNat 64 128 = 128#64 from rfl,
          bv64_add_toNat (by rw [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega),
          show (128#64 : BitVec 64).toNat = 128 from rfl]
        omega
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClear
      refine ⟨ws.fact, _, hfactBaseFit, Nat.zero_le _,
        by rw [hfactLen, UInt32.toNat_toBitVec]; exact hwp.2.2.2.2.1,
        by rw [UInt32.toNat_toBitVec]; exact hnStepsMax, hmFactFront, fun mCl hmCl => ?_⟩
      rw [UInt32.toNat_toBitVec] at hmCl
      let L := (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens
      let wsFin : CpcWork := Ws.Store.set
        (S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)) ws .fact
        (clearFactsRange ws.fact 0 c.header.nSteps.toNat)
      have hmWsFin : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) wsFin ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mCl :=
        SetLens.unfocus1_set_mem (L := L) (i := .fact)
          (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens]; decide)
          (clearFactsRange ws.fact 0 c.header.nSteps.toNat) hmCl
      c0_hfast_nogrp_nobound
      apply hQ 1#64 mCl (Or.inr rfl) (fun h => absurd h (by decide))
      intro _
      rcases clearFactsRange_take_zero ws.fact (k := c.header.nSteps.toNat)
        (by rw [hfactLen]; exact hwp.2.2.2.2.1) with ⟨hfLen, hfTake⟩
      refine ⟨hloopDone, ?_⟩
      have hready : ∀ m',
          CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
            wsFin m' →
          CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c m' :=
        fun _ hAt => ⟨hworkFit, hwlLe, wsFin,
          by show ws.state = _; rw [← hcd0]; exact hstEq,
          by show (clearFactsRange _ _ _).length = _; rwa [hfLen],
          hfTake, hscopeLen, hmarkLen, hmarkTake, hAt⟩
      sep_frame hmWsFin using [hready]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
