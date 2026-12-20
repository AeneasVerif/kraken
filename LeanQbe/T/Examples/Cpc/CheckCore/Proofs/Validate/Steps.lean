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
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `cpc_validate_steps` Loop WP Proof (`Cpc.Proofs.Validate.Steps`)

Proves `cpc_validate_steps_wp` (`<= std3`, `set_option framecalc.check true`):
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
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)
private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem sep_mid_front {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by rwa [sep_comm A B, sep_assoc] at h
private theorem sep_front_mid {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rwa [← sep_assoc, sep_comm B A] at h
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl

private theorem focus_work_state {workPtr : BitVec 64} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ CpcWork.At workPtr wl rem ws ⋆ R) m) :
    ∃ Rst : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ Rst) m :=
  ⟨_, Ws.focus1_mem (L := (cpcWorkSchema workPtr wl rem).toSetLens.toStateLens)
    (i := .state) (by dsimp only [cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens]; decide)
    (sep_mid_front hm)⟩

private theorem focus_cert_hdr {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {W R : Mem 64 → Prop} {m : Mem 64} (h64 : 64 ≤ cert.length)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ W ⋆ R) m) :
    ∃ Rch : Mem 64 → Prop, (bytes certPtr (certHdrAt cert).toBytes ⋆ Rch) m := by
  have hm1 : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ (W ⋆ R))) m := by
    rw [sep_assoc, sep_comm (bytes in0Ptr in0), sep_assoc] at hm; exact hm
  exact ⟨_, bytes_focus_certHdr h64 (len_le64 hfit) hm1⟩

private theorem ld_ch {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hb : off + 4 ≤ 64) (hs : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = base + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hs hk

private theorem cert_steps_props {c : Cert} (hcWf : c.WellFramed) :
    c.steps.size = c.header.nSteps.toNat ∧
    (encodeSteps c.steps.toList).length = c.header.stepWords.toNat := by
  dsimp only [Cert.WellFramed, Cert.wellFramedB] at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
  exact ⟨hcWf.1.1.1.1.2, hcWf.1.1.1.2⟩

private theorem factBase_fit {workPtr workLen : BitVec 64} {nNodes : Nat} {ch : CertHeader}
    {factLen : Nat} (htotN32 : nNodes + ch.nNodesX.toNat < 2 ^ 32)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout nNodes ch).totalBytes ≤ workLen.toNat)
    (hfactLen : factLen = cpcFactCap (computeWorkLayout nNodes ch)) :
    (workPtr + BitVec.ofNat 64 (computeWorkLayout nNodes ch).factOff).toNat + 4 * factLen <
      2 ^ 64 := by
  have hp := workLayout_props nNodes ch htotN32
  have hfLeSc := hp.2.1; have h4f := hp.2.2.2.1; have hmEq := hp.2.2.2.2.2.1
  have hmLeScr := hp.2.2.2.2.2.2.1; have hscrLeTot := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hscLeTot : (computeWorkLayout nNodes ch).scopeOff ≤
      (computeWorkLayout nNodes ch).totalBytes :=
    Nat.le_trans (hmEq ▸ Nat.le_add_right _ _) (Nat.le_trans hmLeScr hscrLeTot)
  have hfLeLen : (computeWorkLayout nNodes ch).factOff ≤ workLen.toNat :=
    Nat.le_trans hfLeSc (Nat.le_trans hscLeTot hwlLe)
  have hfOffLt : (computeWorkLayout nNodes ch).factOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hfLeLen (Nat.le_add_left _ _)) hworkFit
  have haddFit : workPtr.toNat + (computeWorkLayout nNodes ch).factOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hfLeLen workPtr.toNat) hworkFit
  rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt hfOffLt]; exact haddFit),
    bv64_ofNat_toNat_of_lt hfOffLt, hfactLen, h4f, Nat.add_assoc, Nat.add_sub_cancel' hfLeSc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hscLeTot hwlLe) workPtr.toNat)
    hworkFit

private theorem mk_init_stepInv
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64} {cert : List UInt8}
    {p : Prob} {c : Cert} (allNodes : Array ValidNodeInfo) {ws0 : CpcWork}
    (hst0 : ws0.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32)
    (hfact0Len : ws0.fact.length = cpcFactCap (computeWorkLayout p.header.nNodes.toNat c.header))
    (hscope0Len : ws0.scope.length = 2 * c.header.maxDepth.toNat)
    (hmark0Len : ws0.mark.length = cpcMarkCap (computeWorkLayout p.header.nNodes.toNat c.header))
    (hmark0Take : ws0.mark.take (p.header.nNodes.toNat + c.header.nNodesX.toNat) =
      List.replicate (p.header.nNodes.toNat + c.header.nNodesX.toNat) 0#32)
    (hswEq : (encodeSteps c.steps.toList).length = c.header.stepWords.toNat)
    (hwalk0 : RawStepsWalk cert c.header.layout.stepOff 0
      c.header.nSteps.toNat c.header.stepWords.toNat) :
    RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert p c allNodes 0 0 ws0 := by
  have hcd0 : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
  refine ⟨Nat.zero_le _, by rw [hcd0]; exact Nat.zero_le _, by rw [hcd0]; exact hst0,
    hfact0Len, hscope0Len, hmark0Len, hmark0Take,
    fun _ hj => absurd hj (Nat.not_lt_zero _),
    fun _ hsc => by rw [hcd0] at hsc; exact False.elim (List.not_mem_nil hsc),
    by rw [List.drop_zero, hswEq, Nat.zero_add], hwalk0, ?_⟩
  rw [hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
  exact id

private theorem collapse_step_err
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdxN posN : Nat} {ws : CpcWork} {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]}
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hinv : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdxN posN ws)
    (hmL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ R) mL)
    (hQ : ∀ r m', r = 0#64 ∨ r = 1#64 →
      (r = 0#64 → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m') →
      (r = 1#64 → validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
      Q (r, ()) m') :
    Q (0#64, ()) mL :=
  have hmReg := cpcWork_collapse_region htotN32 hworkFit hwlLe
    hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2.1 (sep_mid_front hmL)
  hQ 0#64 mL (Or.inl rfl) (fun _ => sep_front_mid hmReg) (fun h => absurd h (by decide))

private theorem wp_clear_work_facts {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {mL : Mem 64} (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec)
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdxN posN : Nat} {ws : CpcWork} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hnStepsMax : c.header.nSteps.toNat < noneId.toNat)
    (hcd0 : ws.state.cur_depth = 0#32)
    (hinv : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdxN posN ws)
    (hmL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ R) mL)
    (hcont : ∀ mCl,
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) mCl →
      wp Γ Q X (k ()) mCl) :
    wp Γ Q X (.call (as := [i64, i32, i32]) "cpc_clear_facts"
      (.var (workPtr + BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).factOff),
       .imm 0#32, .var c.header.nSteps.toBitVec, ()) k) mL := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let L := (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens
  have hmem : .fact ∈ L.tags := by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens]; decide
  have hmFact : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      (Ws.Rest L.toStateLens ws [.fact] ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))) mL :=
    Ws.focus1_mem (L := L.toStateLens) (i := .fact) hmem (sep_mid_front hmL)
  have hcap := (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.1
  have hfactLen := hinv.2.2.2.1
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClear
  refine ⟨ws.fact, _, factBase_fit htotN32 hworkFit hwlLe hfactLen, Nat.zero_le _,
    by rw [hfactLen, UInt32.toNat_toBitVec]; exact hcap,
    by rw [UInt32.toNat_toBitVec]; exact hnStepsMax, hmFact, fun mCl hmCl => ?_⟩
  rw [UInt32.toNat_toBitVec] at hmCl
  let wsFin : CpcWork := Ws.Store.set
    (S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)) ws .fact
    (clearFactsRange ws.fact 0 c.header.nSteps.toNat)
  have hmWsFin : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) wsFin ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mCl :=
    SetLens.unfocus1_set_mem (L := L) (i := .fact) hmem
      (clearFactsRange ws.fact 0 c.header.nSteps.toNat) hmCl
  have hcf := clearFactsRange_take_zero ws.fact (k := c.header.nSteps.toNat) (hfactLen ▸ hcap)
  exact hcont mCl (sep_front_mid (sep_mono (fun _ hAt => ⟨hworkFit, hwlLe, wsFin,
    by show ws.state = _; rw [← hcd0]; exact hinv.2.2.1,
    by show (clearFactsRange _ _ _).length = _; rwa [hcf.1],
    hcf.2, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hAt⟩) hmWsFin))

private c0_subexpr_slice! stepsSlice from cpc_validate_steps_body at []
  cut [kStepsLoop at [to_loop]]

public theorem cpc_validate_steps_wp (Γ : Env)
    (hOneStep : Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec) :
    ∀ xs m Q X, cpcValidateStepsSpec xs m Q X →
      Func.wp Γ cpc_validate_steps_body xs m Q X := by
  rintro ⟨workPtr, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, R, hpre⟩
  have hdag := hpre.1; have hv := hpre.2.1; have hsp := hpre.2.2.1
  have hdc := hpre.2.2.2.1; have hvt := hpre.2.2.2.2.1
  have hmReady := hpre.2.2.2.2.2.1; have hQ := hpre.2.2.2.2.2.2
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  have hcWf := (toBytes_of_decodeCert hdc).2
  have hpf := hdag.1; have hin0Fit := hdag.2.1
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hcf := hcertB.1; have hcertFit := hcertB.2.1
  have htotNBnd : p.header.nNodes.toNat + c.header.nNodesX.toNat < noneId.toNat := by
    rw [hpHdr, hcHdr]; exact hcertB.2.2.2.2
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa only [noneId] using Nat.lt_trans htotNBnd (by decide)
  have hnStepsMax : c.header.nSteps.toNat < noneId.toNat := by rw [hcHdr]; exact hcf.2.2.2.1
  have hnSteps32 : c.header.nSteps.toNat < 2 ^ 32 := Nat.lt_trans hnStepsMax (by decide)
  have hcStepsProps := cert_steps_props hcWf
  have hwalk0 : RawStepsWalk cert c.header.layout.stepOff 0
      c.header.nSteps.toNat c.header.stepWords.toNat := by
    have hw := hcf.2.2.2.2.2.2.2.2; rwa [← hcHdr] at hw
  obtain ⟨mW, mRest, hun, hdisj, hW, hRest⟩ := sep_iff.mp (sep_mid_front hmReady)
  have hworkFit := hW.1; have hwlLe := hW.2.1
  obtain ⟨ws0, hws0⟩ := hW.2.2
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hm0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws0 ⋆ R) m :=
    sep_front_mid (sep_iff.mpr ⟨mW, mRest, hun, hdisj, hws0.2.2.2.2.2.2, hRest⟩)
  have hinv0 := mk_init_stepInv allNodes hws0.1 hws0.2.1 hws0.2.2.2.1 hws0.2.2.2.2.1
    hws0.2.2.2.2.2.1 hcStepsProps.2 hwalk0
  obtain ⟨Rst0, hmSt0⟩ := focus_work_state hm0
  let ch := certHdrAt cert
  obtain ⟨Rch, hmCh⟩ := focus_cert_hdr hcf.1 hcertFit hm0
  have hslCert := (show ws0.state.cert_ptr = certPtr by rw [hws0.1]; rfl) ▸ ws0.state.slice_cert_ptr
  fsplit_wp stepsSlice_eq
  refine wp_let_tail fun kStepsLoop hkStepsLoop => ?_
  unfold stepsSlice
  fsteps_straight
  refine wp_load_state_u64 16 hmSt0 rfl (by decide) hslCert ?_; fsteps_straight
  refine ld_ch ch 8 hmCh (by decide) ch.slice_n_sorts_x rfl ?_; fsteps_straight
  refine ld_ch ch 12 hmCh (by decide) ch.slice_n_syms_x rfl ?_; fsteps_straight
  refine ld_ch ch 16 hmCh (by decide) ch.slice_n_nodes_x rfl ?_; fsteps_straight
  refine ld_ch ch 20 hmCh (by decide) ch.slice_n_pool_x rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt0 rfl (by decide) hslCert ?_; fsteps_straight
  refine ld_ch ch 24 hmCh (by decide) ch.slice_n_lit_x rfl ?_; fsteps_straight
  refine wp_congr_expr (congrArg kStepsLoop (cert_stepBase_off_bv hcf hcHdr certPtr)) ?_
  rw [← hkStepsLoop]
  clear Rst0 hmSt0 Rch hmCh hslCert
  refine wp_loop_vars2
    (fun _ stepIdx => c.header.nSteps.toNat - stepIdx.toNat)
    (fun pos stepIdx mL =>
      ∃ ws : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes stepIdx.toNat pos.toNat ws ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R) mL)
    (fun _ pos stepIdx mL ih ⟨ws, hinv, hmL⟩ => ?_) (fun _ hJ => ?_)
  · obtain ⟨RstL, hmStL⟩ := focus_work_state hmL
    have hslNSteps := (show ws.state.n_steps = c.header.nSteps.toBitVec by rw [hinv.2.2.1]; rfl) ▸
      ws.state.slice_n_steps
    fsteps_straight
    refine wp_load_state_u32 112 hmStL rfl (by decide) hslNSteps ?_
    fsteps_straight
    fguard_split hstepLt hstepGe
    · have hstepLt : stepIdx.toNat < c.header.nSteps.toNat := by
        simpa only [UInt32.toNat_toBitVec] using hstepLt
      fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOneStep
      refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, R, hdag, hv, hsp, hdc, hvt, hworkFit, hwlLe,
        rfl, hstepLt, hinv, hmL, fun nextPos m' hzero hnz => ?_⟩
      fguard_split hz hnz'
      · rw [hzero hz]; fsteps_straight
        exact collapse_step_err htotN32 hworkFit hwlLe hinv hmL hQ
      · obtain ⟨ws', hws'⟩ := hnz hnz'
        fsteps_straight
        have hsucc := cpc_bv32_succ_toNat (Nat.lt_of_le_of_lt hstepLt hnSteps32)
        exact ih nextPos (stepIdx + 1#32) m' (by rw [hsucc]; exact sub_succ_lt hstepLt)
          ⟨ws', hsucc.symm ▸ hws'.1, hws'.2.2⟩
    · have hstepEq : stepIdx.toNat = c.header.nSteps.toNat :=
        Nat.le_antisymm hinv.1 (UInt32.toNat_toBitVec (x := c.header.nSteps) ▸ hstepGe)
      fsteps_straight
      refine wp_load_state_u32 120 hmStL rfl (by decide) ws.state.slice_cur_depth ?_
      fguard_ok (collapse_step_err htotN32 hworkFit hwlLe hinv hmL hQ) => hcd0
      have hloopDone : validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true := by
        apply hinv.2.2.2.2.2.2.2.2.2.2.2
        have hdropNil : c.steps.toList.drop stepIdx.toNat = [] :=
          List.drop_eq_nil_of_le
            (by rw [Array.length_toList, hcStepsProps.1, hstepEq]; exact Nat.le_refl _)
        rw [hdropNil, hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl]; rfl
      have hfactEq : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hinv.2.2.1]; rfl
      fsteps_straight
      refine wp_load_state_u64 48 hmStL rfl (by decide) (hfactEq ▸ ws.state.slice_fact_off) ?_
      fsteps_straight
      refine wp_load_state_u32 112 hmStL rfl (by decide) hslNSteps ?_; fsteps_straight
      refine wp_clear_work_facts hClear htotN32 hworkFit hwlLe hnStepsMax hcd0 hinv hmL
        fun mCl hmReady' => ?_
      fsteps_straight
      exact hQ 1#64 mCl (Or.inr rfl) (fun h => absurd h (by decide)) fun _ => ⟨hloopDone, hmReady'⟩
  · fsteps_straight; exact hJ 0#64 0#32 m ⟨ws0, hinv0, hm0⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
