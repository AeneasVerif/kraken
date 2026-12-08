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
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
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
# `cpc_validate_one_step` WP Proof (`Cpc.Proofs.Validate.OneStep`)

Proves `cpc_validate_one_step_wp` (`<= std3`, `set_option framecalc.check true`,
`0` `maxHeartbeats` bumps) across all 5 opcode branches (`ASSUME`, `LEMMA`, `PUSH`, `POP`,
and generic rule steps), preserving `RawStepLoopInv`.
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

/-! ## 1. `O(1)` Call, Comparison, & Branch-Closing Helpers for `cpc_validate_one_step` -/

private theorem wp_call_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} (baseWord : Nat) {R : Mem 64 → Prop}
    (hm : (bytes base bs ⋆ R) m)
    (hsub : aBase.val = base + BitVec.ofNat 64 (4 * baseWord))
    (hfit : base.toNat + bs.length < 2 ^ 64)
    (hbnd : 4 * (baseWord + aIdx.val.toNat) + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (baseWord + aIdx.val.toNat)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  apply wp_call_of_spec
  dsimp only [vals]
  exact hRd32 _ m _ X ⟨base, bs, baseWord, R, hsub, hfit, hbnd, hm, hk⟩

private theorem wp_load_array_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]
  exact loadVal_array (t := i32) (by decide) hi hm

private theorem wp_store_array_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]
  exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem arg_ne_false {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((a != b : Bool), ()).fst).val = false) : a = b :=
  bne_eq_false_iff_eq.mp h

private theorem arg_ule_false {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((BitVec.ule b a : Bool), ()).fst).val = false) :
    a.toNat < b.toNat := by
  dsimp only [Arg.val] at h
  simpa [BitVec.ule] using h

private theorem arg_eq_zero64_false {b : Bool}
    (h : (Arg.var (t := .bool) (((if b then 1#64 else 0#64) == 0#64 : Bool), ()).fst).val =
      false) : b = true := by
  dsimp only [Arg.val] at h
  cases b
  · simp at h
  · rfl

private theorem unpack_one_step_sizes {p : Prob} {rom : List UInt8} {c : Cert}
    {in0 cert : List UInt8} {in0Ptr certPtr : BitVec 64}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c) :
    p.header = (probHdrAt in0).toWire ∧
    c.header = (certHdrAt cert).toWire ∧
    RawProbFramed in0 ∧ in0Ptr.toNat + in0.length < 2 ^ 64 ∧
    RawCertFramed cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    p.header.nSorts.toNat + c.header.nSortsX.toNat < noneId.toNat ∧
    p.header.nSyms.toNat + c.header.nSymsX.toNat < noneId.toNat ∧
    p.header.nNodes.toNat + c.header.nNodesX.toNat < noneId.toNat ∧
    p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 ∧
    c.header.layout.stepOff % 4 = 0 ∧
    c.steps.size = c.header.nSteps.toNat ∧
    p.nodes.size = p.header.nNodes.toNat ∧
    c.nodesX.size = c.header.nNodesX.toNat ∧
    p.asserts.size = p.header.nAsserts.toNat ∧
    p.lemmas.size = p.header.nLemmas.toNat := by
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotSBnd htotSyBnd htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  unfold Prob.WellFramed Prob.wellFramedB at hpWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
  unfold Cert.WellFramed Cert.wellFramedB at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
  have hstepMod4 : c.header.layout.stepOff % 4 = 0 := by
    have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hcHdr] at hcb
    exact hcb.2.2.2.2.2.2.2.2.1
  exact ⟨hpHdr, hcHdr, hpf, hin0Fit, hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd, htotN32,
    hstepMod4, by omega, by omega, by omega, by omega, by omega⟩

private theorem assert_slot_props {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {s : StepRec} {stepOff : Nat} {pos : BitVec 64} {shConcl : BitVec 32}
    (hsp : splitIn0 in0 = some (p, rom))
    (hpAssSz : p.asserts.size = p.header.nAsserts.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hargsOne : s.args.size = 1)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] =
        UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j)))
    (hnp0 : s.header.nPrem.toNat = 0)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hslotLt : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) <
      p.header.nAsserts.toNat)
    (heqBv : BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.assertOff / 4 +
      (BitVec.setWidth 64 (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)))).toNat)) = shConcl) :
    let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
    ∃ (hslotLtA : slotN < p.asserts.size),
      s.args[0]!.toNat = slotN ∧ (p.asserts[slotN]'hslotLtA == s.header.concl) = true := by
  intro slotN
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLtA : slotN < p.asserts.size := by omega
  refine ⟨hslotLtA, ?_, ?_⟩
  · have h0Lt : 0 < s.args.size := by omega
    rw [getElem!_pos s.args 0 h0Lt, hargAt 0 h0Lt, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp only [slotN]; congr 1; omega
  · rw [bv32_setWidth64_toNat, hslotBv] at heqBv
    rw [prob_assert_eq_u32AtBytes hsp hslotLtA, hconclW, ← heqBv]
    exact beq_self_eq_true _

private theorem lemma_slot_props {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {s : StepRec} {stepOff : Nat} {pos : BitVec 64} {shConcl : BitVec 32}
    (hsp : splitIn0 in0 = some (p, rom))
    (hpLemSz : p.lemmas.size = p.header.nLemmas.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hargsOne : s.args.size = 1)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] =
        UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j)))
    (hnp0 : s.header.nPrem.toNat = 0)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hslotLt : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) <
      p.header.nLemmas.toNat)
    (heqBv : BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.lemmaOff / 4 +
      (BitVec.setWidth 64 (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)))).toNat)) = shConcl) :
    let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
    ∃ (hslotLtL : slotN < p.lemmas.size),
      s.args[0]!.toNat = slotN ∧ (p.lemmas[slotN]'hslotLtL == s.header.concl) = true := by
  intro slotN
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLtL : slotN < p.lemmas.size := by omega
  refine ⟨hslotLtL, ?_, ?_⟩
  · have h0Lt : 0 < s.args.size := by omega
    rw [getElem!_pos s.args 0 h0Lt, hargAt 0 h0Lt, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp only [slotN]; congr 1; omega
  · rw [bv32_setWidth64_toNat, hslotBv] at heqBv
    rw [prob_lemma_eq_u32AtBytes hsp hslotLtL, hconclW, ← heqBv]
    exact beq_self_eq_true _

private theorem finish_one_step_factOnly
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {stepIdx : BitVec 32} {pos nextPos : BitVec 64}
    {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m m' : Mem 64}
    (hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl)
    (hQ : ∀ (np : BitVec 64) (m1 : Mem 64), (np = 0#64 → m1 = m) →
      (np ≠ 0#64 → ∃ ws' : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes (stepIdx.toNat + 1) np.toNat ws' ∧
        RawOneStepTransition p c allNodes stepIdx.toNat ws ws' ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ R) m1) →
      Q (np, ()) m1)
    (hinvOrig : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx.toNat pos.toNat ws)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1))
    (hnextPosNat : nextPos.toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
    (hnextPosEnc : pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length = c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff
      (pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepEval : validateCertStepsLoop p c allNodes stepIdx.toNat
      (decodeRawFacts ws.fact stepIdx.toNat)
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
      (s :: c.steps.toList.drop (stepIdx.toNat + 1)) =
      validateCertStepsLoop p c allNodes (stepIdx.toNat + 1)
        ((decodeRawFacts ws.fact stepIdx.toNat).push (some s.header.concl))
        (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
        (c.steps.toList.drop (stepIdx.toNat + 1)))
    (hTrans : RawOneStepTransition p c allNodes stepIdx.toNat ws
      (Ws.Store.set (S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff))
        ws .fact (ws.fact.set stepIdx.toNat shConcl)))
    (hmFact' : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
        (ws.fact.set stepIdx.toNat shConcl) ⋆
      (bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.state, .fact, .scope] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m') :
    Q (nextPos, ()) m' := by
  have hnextNe0 : nextPos ≠ 0#64 := fun hz => by
    have h1 : nextPos.toNat = 0 := by rw [hz]; rfl
    omega
  apply hQ nextPos m' (fun hz => absurd hz hnextNe0); intro _
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) ws .fact (ws.fact.set stepIdx.toNat shConcl)
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))))) m' := by
    dsimp only [ws', Ws.Store.set, CpcWork.state, CpcWork.fact, CpcWork.scope]
    framecalc using hmFact'
  have hmWs' := cpcWork_unfocus3_mem
    (Ws.AgreeOutside.mono (sub₁ := [.fact]) (by decide)
      (SetLens.agreeOutside_set1 S.toSetLens ws .fact _)) hmFocus'
  have hinv' := rawStepLoopInv_of_factOnly (nextPos := nextPos.toNat) hinvOrig hstepLt
    hstepLtFact hconclLt hconclNeNone hconclW hdrop
    (by rw [hnextPosNat, show pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat =
      pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) by omega]; exact hnextPosEnc)
    (by rw [hnextPosNat]; exact hwalkNext) hstepEval
  dsimp only at hinv'; rw [hwl] at hinv'
  exact ⟨ws', hinv', hTrans, sep_cast hmWs' (by ac_rfl)⟩

private theorem finish_one_step_push
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {stepIdx : BitVec 32} {pos nextPos : BitVec 64}
    {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m m4 : Mem 64}
    (hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl)
    (hQ : ∀ (np : BitVec 64) (m1 : Mem 64), (np = 0#64 → m1 = m) →
      (np ≠ 0#64 → ∃ ws' : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes (stepIdx.toNat + 1) np.toNat ws' ∧
        RawOneStepTransition p c allNodes stepIdx.toNat ws ws' ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ R) m1) →
      Q (np, ()) m1)
    (hinvOrig : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx.toNat pos.toNat ws)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1))
    (hpos4 : nextPos.toNat = pos.toNat + 4)
    (hnextPosEnc : pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length = c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff
      (pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .push)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hnp0 : s.header.nPrem.toNat = 0) (hna0 : s.header.nArg.toNat = 0)
    (hpremsEmpty : s.prems.size = 0) (hargsEmpty : s.args.size = 0)
    (hmFact4 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
        (ws.fact.set stepIdx.toNat shConcl) ⋆
      (bytes workPtr (ws.state.set_cur_depth (ws.state.cur_depth + 1#32)).toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff)
         ((ws.scope.set (2 * ws.state.cur_depth.toNat) shConcl).set
           (2 * ws.state.cur_depth.toNat + 1) stepIdx) ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.state, .fact, .scope] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m4) :
    Q (nextPos, ()) m4 := by
  have hpos4Ne0 : nextPos ≠ 0#64 := fun hz => by
    have h1 : nextPos.toNat = 0 := by rw [hz]; rfl
    omega
  apply hQ nextPos m4 (fun hz => absurd hz hpos4Ne0); intro _
  let d := ws.state.cur_depth
  let st' := ws.state.set_cur_depth (d + 1#32)
  let fact' := ws.fact.set stepIdx.toNat shConcl
  let scope' := (ws.scope.set (2 * d.toNat) shConcl).set (2 * d.toNat + 1) stepIdx
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S)
    (Ws.Store.set (S := S) ws .state st') .fact fact') .scope scope'
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))))) m4 := by
    dsimp only [ws', Ws.Store.set, CpcWork.state, CpcWork.fact, CpcWork.scope, st', d]
    framecalc using hmFact4
  have hmWs' := cpcWork_unfocus3_mem
    (SetLens.agreeOutside_set3 S.toSetLens ws .state .fact .scope st' fact' scope') hmFocus'
  have hinv' := rawStepLoopInv_of_push (nextPos := nextPos.toNat) hinvOrig hstepLt
    hstepLtFact hdLtMax hconclLt hconclNeNone hconclW hdrop
    (by rw [hpos4, show pos.toNat + 4 =
      pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) by omega]; exact hnextPosEnc)
    (by rw [hpos4, show pos.toNat + 4 =
      pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat by omega]; exact hwalkNext)
    hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hpremsEmpty hargsEmpty
  dsimp only at hinv'; rw [hwl] at hinv'
  have hsAt : c.steps[stepIdx.toNat]? = some s := by
    have hltL : stepIdx.toNat < c.steps.size := by
      have h1 := congrArg List.length hdrop
      simp only [List.length_drop, Array.length_toList, List.length_cons] at h1; omega
    have h0 : (c.steps.toList.drop stepIdx.toNat).head? = some s := by rw [hdrop]; rfl
    rw [List.head?_drop, Array.getElem?_toList] at h0; exact h0
  have hTrans := rawOneStepTransition_push (p := p) (wl := wl) (workPtr := workPtr)
    (workLen := workLen) hsAt hstepLtFact hinvOrig.2.2.2.2.1 hdLtMax hconclNeNone hconclW
    hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hpremsEmpty hargsEmpty
  exact ⟨ws', hinv', hTrans, sep_cast hmWs' (by ac_rfl)⟩

private theorem finish_one_step_pop
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {stepIdx : BitVec 32} {pos nextPos : BitVec 64}
    {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32} {prem0N : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m m3 : Mem 64}
    (hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl)
    (hQ : ∀ (np : BitVec 64) (m1 : Mem 64), (np = 0#64 → m1 = m) →
      (np ≠ 0#64 → ∃ ws' : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes (stepIdx.toNat + 1) np.toNat ws' ∧
        RawOneStepTransition p c allNodes stepIdx.toNat ws ws' ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ R) m1) →
      Q (np, ()) m1)
    (hinvOrig : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx.toNat pos.toNat ws)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hcdPos : 1 ≤ ws.state.cur_depth.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1))
    (hpos5Nat : nextPos.toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
    (hnextPosEnc : pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length = c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff
      (pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .pop)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hpremsOne : s.prems.size = 1) (hargsEmpty : s.args.size = 0)
    (hprem0Arg : s.prems[0]!.toNat = prem0N)
    (hprem0LtS : prem0N < stepIdx.toNat)
    (hprem0NeNone : ws.fact.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (htop2Lt : 2 * (ws.state.cur_depth - 1#32).toNat + 1 < ws.scope.length)
    (hprem0LtF : prem0N < ws.fact.length)
    (himpOk : isImpliesNodeB p c (UInt32.ofBitVec shConcl)
      (UInt32.ofBitVec (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(by omega)))
      (UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF)) = true)
    (hmSt3 : (bytes workPtr (ws.state.set_cur_depth (ws.state.cur_depth - 1#32)).toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
         ((clearFactsRange ws.fact
           (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat + 1]'htop2Lt).toNat
           stepIdx.toNat).set stepIdx.toNat shConcl) ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.state, .fact, .scope] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m3) :
    Q (nextPos, ()) m3 := by
  have hpos5Ne0 : nextPos ≠ 0#64 := fun hz => by
    have h1 : nextPos.toNat = 0 := by rw [hz]; rfl
    omega
  apply hQ nextPos m3 (fun hz => absurd hz hpos5Ne0); intro _
  let topD := ws.state.cur_depth - 1#32
  let pushIdx := ws.scope[2 * topD.toNat + 1]'htop2Lt
  let fact' := (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).set stepIdx.toNat shConcl
  let st' := ws.state.set_cur_depth topD
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S) ws .state st') .fact fact'
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))))) m3 := by
    dsimp only [ws', Ws.Store.set, CpcWork.state, CpcWork.fact, CpcWork.scope, st', topD]
    framecalc using hmSt3
  have hmWs' := cpcWork_unfocus3_mem
    (Ws.AgreeOutside.mono (sub₁ := [.state, .fact]) (by decide)
      (SetLens.agreeOutside_set2 S.toSetLens ws .state .fact st' fact')) hmFocus'
  have hinv' := rawStepLoopInv_of_pop (nextPos := nextPos.toNat) hinvOrig hstepLt
    hstepLtFact hcdPos hconclLt hconclNeNone hconclW hdrop
    (by rw [hpos5Nat, show pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat =
      pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) by omega]; exact hnextPosEnc)
    (by rw [hpos5Nat]; exact hwalkNext) hstepOp hflagsZero hsFrame hconclLtAll hconclBool
    hpremsOkB hpremsOne hargsEmpty hprem0Arg hprem0LtS hprem0NeNone htop2Lt hprem0LtF himpOk
  dsimp only at hinv'; rw [hwl] at hinv'
  have hsAt : c.steps[stepIdx.toNat]? = some s := by
    have h0 : (c.steps.toList.drop stepIdx.toNat).head? = some s := by rw [hdrop]; rfl
    rw [List.head?_drop, Array.getElem?_toList] at h0; exact h0
  have hTrans := rawOneStepTransition_pop (wl := wl) (workPtr := workPtr) (workLen := workLen)
    hsAt hstepLtFact hcdPos hinvOrig.2.2.2.2.2.2.2.2.1 hconclNeNone hconclW
    hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hpremsOne hargsEmpty
    hprem0Arg hprem0LtS hprem0NeNone htop2Lt hprem0LtF himpOk
  exact ⟨ws', hinv', hTrans, sep_cast hmWs' (by ac_rfl)⟩

private theorem nonctrl_step_props {s : StepRec} {sh : CpcStepHdr} {stepOp : StepOp}
    {pos : BitVec 64} {sw : UInt32}
    (hstepOp : StepOp.ofUInt16? s.header.opc = some stepOp)
    (hopcNat : s.header.opc.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat)
    (hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat)
    (hnArgEq : sh.n_arg.toNat = s.header.nArg.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hnextLe : pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ sw.toNat)
    (hnot1 : (Arg.var (t := .bool) (((sh.opc_flags &&& 0xFFFF#32) == 1#32 : Bool), ()).fst).val =
      false)
    (hnot2 : (Arg.var (t := .bool) (((sh.opc_flags &&& 0xFFFF#32) == 2#32 : Bool), ()).fst).val =
      false)
    (hnot3 : (Arg.var (t := .bool) (((sh.opc_flags &&& 0xFFFF#32) == 3#32 : Bool), ()).fst).val =
      false)
    (hnot4 : (Arg.var (t := .bool) (((sh.opc_flags &&& 0xFFFF#32) == 4#32 : Bool), ()).fst).val =
      false) :
    (stepOp ≠ .assume ∧ stepOp ≠ .lemma ∧ stepOp ≠ .push ∧ stepOp ≠ .pop) ∧
    (pos + (4 : Val i64) + BitVec.setWidth 64 sh.n_prem +
      BitVec.setWidth 64 sh.n_arg).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat := by
  dsimp only [Arg.val] at hnot1 hnot2 hnot3 hnot4
  have hcodeN : stepOp.toUInt16.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat := by
    rw [stepOp_toUInt16_of_ofUInt16? hstepOp, hopcNat]
  have hswLt : sw.toNat < 2 ^ 32 := sw.toBitVec.isLt
  have hp1 : (pos + (4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat := by
    rw [bv64_add_toNat (by rw [hpos4, bv32_setWidth64_toNat, hnPremEq]; omega),
      hpos4, bv32_setWidth64_toNat, hnPremEq]
  refine ⟨⟨
    fun h => of_decide_eq_false hnot1 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm)),
    fun h => of_decide_eq_false hnot2 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm)),
    fun h => of_decide_eq_false hnot3 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm)),
    fun h => of_decide_eq_false hnot4 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm))⟩, ?_⟩
  rw [bv64_add_toNat (by rw [hp1, bv32_setWidth64_toNat, hnArgEq]; omega),
    hp1, bv32_setWidth64_toNat, hnArgEq]

local macro "step_prob_hdr6" ph:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_sorts $ph) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_syms $ph) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_nodes $ph) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_pool $ph) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_lit $ph) ?_
    | refine wp_load_hdr64_u32 28 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_asserts $ph) ?_)

private theorem wp_one_step_slot_table_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {workPtr stepBase pos in0Ptr certPtr : Val i64} {stepIdx shConcl nSlots : Val i32}
    {hdrOff : Nat} {tableOffBv : BitVec 64} {stepOff tableOff : Nat}
    {in0 cert : List UInt8} {ph : CpcProbHdr} {wsState : CpcState} {wsFact : List (BitVec 32)}
    {factBase : BitVec 64} {Rcert Rph Rst Rin0 Rfact : Mem 64 → Prop}
    (herr0 : Q (0#64, ()) m)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 stepOff)
    (hstepMod4 : stepOff % 4 = 0) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hcertBnd : 4 * (stepOff / 4 + (pos.toNat + 4)) + 4 ≤ cert.length)
    (hmCertOnly : (bytes certPtr cert ⋆ Rcert) m)
    (hmPh : (bytes in0Ptr ph.toBytes ⋆ Rph) m)
    (hhdrOff : hdrOff + 4 ≤ 64)
    (hslice : (ph.toBytes.drop hdrOff).take 4 = Int.toBytes 4 nSlots.toInt)
    (hmSt : (bytes workPtr wsState.toBytes ⋆ Rst) m)
    (hstIn0 : wsState.in0_ptr = in0Ptr)
    (htableOff : tableOffBv = BitVec.ofNat 64 tableOff)
    (htableMod4 : tableOff % 4 = 0) (hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (htableBnd : tableOff + 4 * nSlots.toNat ≤ in0.length)
    (hmIn0Only : (bytes in0Ptr in0 ⋆ Rin0) m)
    (hstepLtFact : stepIdx.toNat < wsFact.length)
    (hmFactFront : (array (t := i32) factBase wsFact ⋆ Rfact) m)
    (hMatch : ∀ (slotN : Nat),
      slotN = u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) →
      slotN < nSlots.toNat →
      BitVec.ofNat 32
        (u32AtBytes in0 (tableOff / 4 + (BitVec.setWidth 64 (BitVec.ofNat 32 slotN)).toNat)) =
        shConcl →
      ∀ m', (array (t := i32) factBase (wsFact.set stepIdx.toNat shConcl) ⋆ Rfact) m' →
        Q (pos + (5 : Val i64), ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
          (Arg.var stepBase, Arg.var (pos + (4 : Val i64), ()).fst, ()) fun p =>
        .let_ ⟨OpCode.add i64, (Arg.var in0Ptr, Arg.imm (BitVec.ofNat 64 hdrOff), ())⟩ fun p_1 =>
        .load i32 (Arg.var p_1.fst) fun ld =>
        .let_ ⟨OpCode.cmp .uge i32 .bool (by decide), (Arg.var p.fst, Arg.var ld, ())⟩ fun p_2 =>
        .jnz (Arg.var p_2.fst) (.ret (Arg.imm 0, ()))
          (.load i64 (Arg.var workPtr) fun ld =>
          .let_ ⟨OpCode.add i64, (Arg.var ld, Arg.var (tableOffBv, ()).fst, ())⟩ fun p_3 =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
          .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
              (Arg.var p_3.fst, Arg.var p.fst, ()) fun p =>
            .let_ ⟨OpCode.cmp .ne i32 .bool (by decide),
                (Arg.var p.fst, Arg.var shConcl, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
              (.let_ ⟨OpCode.zext 32 64, (Arg.var stepIdx, ())⟩ fun p =>
              .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p.fst, ())⟩ fun p =>
              .store (t := i32) (Arg.var shConcl) (Arg.var p.fst)
                (.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 5, ())⟩ fun p =>
                .ret (Arg.var p.fst, ()))))) m := by
  refine wp_call_rd_u32 hRd32 (stepOff / 4) hmCertOnly
    (by dsimp only [Arg.val]; rw [hstepBase]; congr 1; congr 1; omega)
    hcertFit (by dsimp only [Arg.val]; rw [hpos4]; omega) ?_; try c0_hstraight
  refine wp_load_hdr64_u32 hdrOff hmPh (congrArg (_ + ·) rfl) ph.toBytes_length hhdrOff hslice ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hslotB => ?_)
  let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLt : slotN < nSlots.toNat := by rw [← hslotBv]; exact arg_ule_false hslotB
  clear hslotB; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0, htableOff]
  refine wp_call_rd_u32 hRd32 (tableOff / 4) hmIn0Only
    (by dsimp only [Arg.val]; congr 1; congr 1; omega) hin0Fit
    (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, hslotBv]; omega) ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun heqB => ?_)
  have heq : BitVec.ofNat 32
      (u32AtBytes in0 (tableOff / 4 + (BitVec.setWidth 64 (BitVec.ofNat 32 slotN)).toNat)) =
      shConcl := by dsimp only [Arg.val] at heqB; exact arg_ne_false heqB
  clear heqB; try c0_hstraight
  refine wp_store_array_u32 factBase stepIdx.toNat hstepLtFact hmFactFront
    (u32_idx_addr factBase stepIdx) fun m' hmFact' => ?_
  c0_hfast_nogrp_nobound
  exact hMatch slotN rfl hslotLt heq m' hmFact'

private theorem wp_one_step_push_stores {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr factBase scopeBase pos : Val i64} {stepIdx shConcl : Val i32}
    {wsState : CpcState} {wsFact wsScope : List (BitVec 32)} {Rrest : Mem 64 → Prop}
    (hd2Lt : 2 * wsState.cur_depth.toNat + 1 < wsScope.length)
    (hstepLtFact : stepIdx.toNat < wsFact.length)
    (hmSt : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m)
    (hmSc0 : (array (t := i32) scopeBase wsScope ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) factBase wsFact ⋆ Rrest)) m)
    (hDone : ∀ m4,
      (array (t := i32) factBase (wsFact.set stepIdx.toNat shConcl) ⋆
        (bytes workPtr (wsState.set_cur_depth (wsState.cur_depth + (1 : Val i32))).toBytes ⋆
         array (t := i32) scopeBase ((wsScope.set (2 * wsState.cur_depth.toNat) shConcl).set
           (2 * wsState.cur_depth.toNat + 1) stepIdx) ⋆ Rrest)) m4 →
      Q (pos + (4 : Val i64), ()) m4) :
    wp Γ Q X
      (.load i32 (Arg.var (workPtr + (120 : Val i64), ()).fst) fun ld =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
        .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
        .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
        .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p.fst, ())⟩ fun p =>
        .store (t := i32) (Arg.var shConcl) (Arg.var p.fst)
          (.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
          .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
          .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
          .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
          .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p.fst, ())⟩ fun p =>
          .store (t := i32) (Arg.var stepIdx) (Arg.var p.fst)
            (.let_ ⟨OpCode.add i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
            .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 120, ())⟩ fun p_1 =>
            .store (t := i32) (Arg.var p.fst) (Arg.var p_1.fst)
              (.let_ ⟨OpCode.zext 32 64, (Arg.var stepIdx, ())⟩ fun p =>
              .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p.fst, ())⟩ fun p =>
              .store (t := i32) (Arg.var shConcl) (Arg.var p.fst)
                (.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 4, ())⟩ fun p =>
                .ret (Arg.var p.fst, ())))))) m := by
  refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
    wsState.slice_cur_depth ?_; try c0_hstraight
  let d := wsState.cur_depth
  refine wp_store_array_u32 scopeBase (2 * d.toNat) (by dsimp only [d]; omega) hmSc0
    (scope_even_addr scopeBase d) fun m1 hmSc1 => ?_; try c0_hstraight
  refine wp_store_array_u32 scopeBase (2 * d.toNat + 1)
    (by rw [List.length_set]; exact hd2Lt) hmSc1 (scope_odd_addr scopeBase d) fun m2 hmSc2 => ?_
  try c0_hstraight
  have hmSt2 : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆
       array (t := i32) scopeBase ((wsScope.set (2 * d.toNat) shConcl).set
         (2 * d.toNat + 1) stepIdx) ⋆ Rrest)) m2 := sep_cast hmSc2 (by ac_rfl)
  refine wp_store_state_u32 120 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    (wsState.set_cur_depth_toBytes _) fun m3 hmSt3 => ?_; try c0_hstraight
  have hmFact3 : (array (t := i32) factBase wsFact ⋆
      (bytes workPtr (wsState.set_cur_depth (d + (1 : Val i32))).toBytes ⋆
       array (t := i32) scopeBase ((wsScope.set (2 * d.toNat) shConcl).set
         (2 * d.toNat + 1) stepIdx) ⋆ Rrest)) m3 := sep_cast hmSt3 (by ac_rfl)
  refine wp_store_array_u32 factBase stepIdx.toNat hstepLtFact hmFact3
    (u32_idx_addr factBase stepIdx) fun m4 hmFact4 => ?_
  c0_hfast_nogrp_nobound
  exact hDone m4 hmFact4

private theorem wp_one_step_pop_exec {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hImplies : Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec)
    {workPtr stepBase pos in0Ptr certPtr factBase scopeBase : Val i64}
    {stepIdx shConcl : Val i32} {stepOff : Nat}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {wsState : CpcState} {wsFact wsScope : List (BitVec 32)}
    {Rcert Rbufs Rrest : Mem 64 → Prop}
    (herr0 : Q (0#64, ()) m)
    (hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert)
    (hsp : splitIn0 in0 = some (p, rom)) (hdc : decodeCert cert = some c)
    (hpNodesSz : p.nodes.size = p.header.nNodes.toNat)
    (hcNodesSz : c.nodesX.size = c.header.nNodesX.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 stepOff)
    (hstepMod4 : stepOff % 4 = 0) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hcertBnd : 4 * (stepOff / 4 + (pos.toNat + 4)) + 4 ≤ cert.length)
    (hstIn0 : wsState.in0_ptr = in0Ptr) (hstCert : wsState.cert_ptr = certPtr)
    (hcdPos : 1 ≤ wsState.cur_depth.toNat)
    (hscopeLen : wsScope.length = 2 * c.header.maxDepth.toNat)
    (hcdLeMax : wsState.cur_depth.toNat ≤ c.header.maxDepth.toNat)
    (hscopeBnd : ∀ sc ∈ decodeRawScopes wsScope wsState.cur_depth.toNat, sc.1 < stepIdx.toNat)
    (hstepLtFact : stepIdx.toNat < wsFact.length)
    (hfactBaseFit : factBase.toNat + 4 * wsFact.length < 2 ^ 64)
    (hstepMax : stepIdx.toNat < noneId.toNat)
    (hprem0Raw :
      let prem0N := u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + 0)
      prem0N < stepIdx.toNat ∧ wsFact.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hmCertOnly : (bytes certPtr cert ⋆ Rcert) m)
    (hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m)
    (hmSt : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m)
    (hDone : ∀ (htop2Lt : 2 * (wsState.cur_depth - 1#32).toNat + 1 < wsScope.length),
      u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) < stepIdx.toNat →
      wsFact.getD (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat))
        0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ∀ (hprem0LtF : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) < wsFact.length),
      isImpliesNodeB p c (UInt32.ofBitVec shConcl)
        (UInt32.ofBitVec (wsScope[2 * (wsState.cur_depth - 1#32).toNat]'(by omega)))
        (UInt32.ofBitVec (wsFact[u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)]'
          hprem0LtF)) = true →
      ∀ m3,
        (bytes workPtr (wsState.set_cur_depth (wsState.cur_depth - 1#32)).toBytes ⋆
          (array (t := i32) factBase
            ((clearFactsRange wsFact
              (wsScope[2 * (wsState.cur_depth - 1#32).toNat + 1]'htop2Lt).toNat
              stepIdx.toNat).set stepIdx.toNat shConcl) ⋆
           array (t := i32) scopeBase wsScope ⋆ Rrest)) m3 →
        Q (pos + (5 : Val i64), ()) m3) :
    wp Γ Q X
      (.load i32 (Arg.var (workPtr + (120 : Val i64), ()).fst) fun ld =>
        .let_ ⟨OpCode.sub i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_1 =>
        .let_ ⟨OpCode.shl i64, (Arg.var p_1.fst, Arg.imm 1, ())⟩ fun p_2 =>
        .let_ ⟨OpCode.mul i64, (Arg.var p_2.fst, Arg.imm 4, ())⟩ fun p_3 =>
        .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p_3.fst, ())⟩ fun p_4 =>
        .load i32 (Arg.var p_4.fst) fun ld =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_5 =>
        .let_ ⟨OpCode.shl i64, (Arg.var p_5.fst, Arg.imm 1, ())⟩ fun p_6 =>
        .let_ ⟨OpCode.add i64, (Arg.var p_6.fst, Arg.imm 1, ())⟩ fun p_7 =>
        .let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, ())⟩ fun p_8 =>
        .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p_8.fst, ())⟩ fun p_9 =>
        .load i32 (Arg.var p_9.fst) fun ld_1 =>
        .let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 4, ())⟩ fun p_10 =>
        .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
            (Arg.var stepBase, Arg.var p_10.fst, ()) fun p_11 =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var p_11.fst, ())⟩ fun p_12 =>
          .let_ ⟨OpCode.mul i64, (Arg.var p_12.fst, Arg.imm 4, ())⟩ fun p_13 =>
          .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p_13.fst, ())⟩ fun p_14 =>
          .load i32 (Arg.var p_14.fst) fun ld_2 =>
          .load i64 (Arg.var workPtr) fun ld_3 =>
          .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 16, ())⟩ fun p_15 =>
          .load i64 (Arg.var p_15.fst) fun ld_4 =>
          .call (as := [i64, i64, i32, i32, i32]) (bs := [i64]) "cpc_is_implies_node"
              (Arg.var ld_3, Arg.var ld_4, Arg.var shConcl, Arg.var ld, Arg.var ld_2, ())
              fun p_16 =>
            .let_ ⟨OpCode.cmp .eq i64 .bool (by decide),
                (Arg.var p_16.fst, Arg.imm 0, ())⟩ fun p_17 =>
            .jnz (Arg.var p_17.fst) (.ret (Arg.imm 0, ()))
              (.call (as := [i64, i32, i32]) (bs := []) "cpc_clear_facts"
                  (Arg.var factBase, Arg.var ld_1, Arg.var stepIdx, ()) fun _ =>
                .let_ ⟨OpCode.zext 32 64, (Arg.var stepIdx, ())⟩ fun p_18 =>
                .let_ ⟨OpCode.mul i64, (Arg.var p_18.fst, Arg.imm 4, ())⟩ fun p_19 =>
                .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p_19.fst, ())⟩ fun p_20 =>
                .store (t := i32) (Arg.var shConcl) (Arg.var p_20.fst)
                  (.let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 120, ())⟩ fun p_21 =>
                  .store (t := i32) (Arg.var p.fst) (Arg.var p_21.fst)
                    (.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 5, ())⟩ fun p_22 =>
                    .ret (Arg.var p_22.fst, ()))))) m := by
  have hmSc0 : (array (t := i32) scopeBase wsScope ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) factBase wsFact ⋆ Rrest)) m :=
    sep_cast hmSt (by ac_rfl)
  have hmFactFront : (array (t := i32) factBase wsFact ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m :=
    sep_cast hmSt (by ac_rfl)
  refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
    wsState.slice_cur_depth ?_; try c0_hstraight
  let topD : BitVec 32 := wsState.cur_depth - 1#32
  have htopDNat : topD.toNat = wsState.cur_depth.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcdPos)
  have htop2Lt : 2 * topD.toNat + 1 < wsScope.length := by rw [hscopeLen]; omega
  refine wp_load_array_u32 scopeBase (2 * topD.toNat) (by omega) hmSc0
    (scope_even_addr scopeBase topD) ?_; try c0_hstraight
  refine wp_load_array_u32 scopeBase (2 * topD.toNat + 1) htop2Lt hmSc0
    (scope_odd_addr scopeBase topD) ?_; try c0_hstraight
  let asmTid := wsScope[2 * topD.toNat]'(by omega)
  let pushIdx := wsScope[2 * topD.toNat + 1]'htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat := by
    have hcdSucc : wsState.cur_depth.toNat = topD.toNat + 1 := by omega
    exact hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid)
      (by rw [hcdSucc, decodeRawScopes_pop htop2Lt]; exact List.mem_cons_self ..)
  refine wp_call_rd_u32 hRd32 (stepOff / 4) hmCertOnly
    (by dsimp only [Arg.val]; rw [hstepBase]; congr 1; congr 1; omega)
    hcertFit (by dsimp only [Arg.val]; rw [hpos4]; omega) ?_; try c0_hstraight
  let prem0N := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
  have hprem0Eq : prem0N = u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + 0) := by
    dsimp only [prem0N]; congr 1; omega
  rcases hprem0Raw with ⟨hprem0LtS, hprem0NeNone⟩
  rw [← hprem0Eq] at hprem0LtS hprem0NeNone
  have hprem0LtF : prem0N < wsFact.length := Nat.lt_of_lt_of_le hprem0LtS (Nat.le_of_lt hstepLtFact)
  have hprem0Bv : (BitVec.ofNat 32 prem0N).toNat = prem0N := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  refine wp_load_array_u32 factBase prem0N hprem0LtF hmFactFront
    (by dsimp only [Arg.val]; rw [u32_idx_addr, hprem0Bv]) ?_; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) wsState.slice_cert_ptr ?_
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hstIn0, hstCert]; apply hImplies
  refine ⟨p, c, in0, cert, _, hdagTrue, ⟨rom, hsp⟩, hdc,
    by rw [hpNodesSz, hcNodesSz]; exact hconclLt, hmBufs, ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun himpB => ?_)
  have himpOk := arg_eq_zero64_false himpB
  clear himpB; try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClear
  refine ⟨wsFact, _, hfactBaseFit, Nat.le_of_lt hpushLtStep, Nat.le_of_lt hstepLtFact, hstepMax,
    hmFactFront, fun m1 hmCl => ?_⟩; try c0_hstraight
  have hcfLen : (clearFactsRange wsFact pushIdx.toNat stepIdx.toNat).length = wsFact.length := by
    simp [clearFactsRange]
  refine wp_store_array_u32 factBase stepIdx.toNat (by rw [hcfLen]; exact hstepLtFact) hmCl
    (u32_idx_addr factBase stepIdx) fun m2 hmFact2 => ?_
  try c0_hstraight
  have hmSt2 : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase ((clearFactsRange wsFact pushIdx.toNat stepIdx.toNat).set
         stepIdx.toNat shConcl) ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m2 := by
    dsimp only [Arg.val, pushIdx] at hmFact2 ⊢; exact sep_cast hmFact2 (by ac_rfl)
  refine wp_store_state_u32 120 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    (wsState.set_cur_depth_toBytes _) fun m3 hmSt3 => ?_
  c0_hfast_nogrp_nobound
  exact hDone htop2Lt hprem0LtS hprem0NeNone hprem0LtF himpOk m3 hmSt3

/-! ## 2. `cpc_validate_one_step` WP Soundness -/

public theorem cpc_validate_one_step_wp (Γ : Env)
    (hValidOpc : Γ.Has "cpc_valid_step_opc" cpcValidStepOpcSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPrems : Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hImplies : Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec) :
    ∀ xs m Q X, cpcValidateOneStepSpec xs m Q X →
      Func.wp Γ cpc_validate_one_step_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, R,
     hdag, hv, hsp, hdc, hvt, hworkFit, hwlLe, hstepBase, hstepLt, hinv, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (fun _ => rfl) (fun h => absurd rfl h)
  rcases unpack_one_step_sizes hdag hsp hdc with
    ⟨hpHdr, hcHdr, hpf, hin0Fit, hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd, htotN32,
     hstepMod4, hcStepsSz, hpNodesSz, hcNodesSz, hpAssSz, hpLemSz⟩
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp hwlLe hm hQ
  have hinvOrig := hinv
  rcases hinv with ⟨_, _, hstEq, hfactLen, hscopeLen, _, _, _, hscopeBnd, hposEnc, hwalk, _⟩
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl at hwp hwlLe hm hQ hfactLen
  rcases hwp with ⟨hfOff, hfLeSc, _, hfCapEq, hfCapGe, hmkOff, hmkLeScr, _, _, _, _,
    hscrLeTot, htotLt40⟩
  rcases validateTables_spack_bool_iff hv hsp hdc hvt with ⟨hallNodesSz, hboolIff⟩
  have hstepLtA : stepIdx.toNat < c.steps.size := by omega
  let s := c.steps[stepIdx.toNat]'hstepLtA
  let restSteps := c.steps.toList.drop (stepIdx.toNat + 1)
  have hdrop : c.steps.toList.drop stepIdx.toNat = s :: restSteps := by
    have hltL : stepIdx.toNat < c.steps.toList.length := by simpa using hstepLtA
    simpa [s, restSteps, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hdc hdrop hposEncCons with
    ⟨hsFrame, _, hsPremSz, hsArgSz, hstep4, hstepBnd, hnextLe,
     hhdrMatch, hpremAt, hargAt, hnextPosEnc⟩
  have hremEq : c.header.nSteps.toNat - stepIdx.toNat =
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) + 1 := by omega
  rw [hremEq] at hwalk; rcases hwalk with ⟨_, _, _, hwalkNext⟩; rw [hhdrMatch] at hwalkNext
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨hopcU16, hopcNat, hflagsIff, hconclW, hnPremW, hnArgW⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hnArgEq : sh.n_arg.toNat = s.header.nArg.toNat := by rw [hnArgW]; rfl
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmIn0Only : (bytes in0Ptr in0 ⋆
      (bytes certPtr cert ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh :=
    bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr hpf.1 (by omega) hmIn0Only
  have hmWsFocus := hm
  focus_slice [.state, .fact, .scope] at hmWsFocus
  dsimp only [Ws.Store.get] at hmWsFocus
  let factBase := workPtr + BitVec.ofNat 64 wl.factOff
  let scopeBase := workPtr + BitVec.ofNat 64 wl.scopeOff
  let restMem := Ws.Rest
    (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
    ws [.state, .fact, .scope]
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) factBase ws.fact ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m := by
    dsimp only [factBase, scopeBase, restMem]; framecalc using hmWsFocus
  unfold Func.wp cpc_validate_one_step_body
  try c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  try c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfl0 => ?_)
  have hflagsZero : s.header.flags = stepFlagNone := hflagsIff.mp (arg_ne_false hfl0)
  clear hfl0; try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValidOpc
  dsimp only [cpcValidStepOpcSpec]; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hvOpcB => ?_)
  have hvOpc : rawValidStepOpc (sh.opc_flags &&& 0xFFFF#32).toNat = true := by
    rw [BitVec.toNat_and]; exact arg_eq_zero64_false hvOpcB
  clear hvOpcB
  rcases (by
    have his : (StepOp.ofUInt16? s.header.opc).isSome = true := by
      rw [← rawValidStepOpc_eq_isSome, hopcNat]; exact hvOpc
    cases hs : StepOp.ofUInt16? s.header.opc with
    | none => rw [hs] at his; simp at his
    | some op => exact ⟨op, rfl⟩ : ∃ op, StepOp.ofUInt16? s.header.opc = some op) with
    ⟨stepOp, hstepOp⟩
  try c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh
    (by dsimp [Arg.val]; rw [hshAddr, ptr_add_ofNat_assoc])
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  try c0_hstraight
  refine wp_load_bytes_off 8 rfl (by decide) hmSh
    (by dsimp [Arg.val]; rw [hshAddr, ptr_add_ofNat_assoc])
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  try c0_hstraight
  refine wp_load_bytes_off 12 rfl (by decide) hmSh
    (by dsimp [Arg.val]; rw [hshAddr, ptr_add_ofNat_assoc])
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  try c0_hstraight
  refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hconclB => ?_)
  have hstTotN : ws.state.total_nodes.toNat =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  have hconclLt : sh.concl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat :=
    hstTotN ▸ arg_ule_false hconclB
  clear hconclB
  have hconclNeNone : sh.concl ≠ 0xFFFFFFFF#32 := fun heq =>
    absurd (Nat.lt_of_lt_of_le (heq ▸ hconclLt) (Nat.le_of_lt htotNBnd)) (by decide)
  try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  try c0_hstraight
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert := by
    refine ⟨hpf, hin0Fit, ?_⟩; simp only [↓reduceIte, ← hpHdr, ← hcHdr]
    exact ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  have hconclRawBnd : sh.concl.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr]; exact hconclLt
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hstIn0, hstCert]; apply hNodeSp
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  refine ⟨true, in0, cert, _, hdagTrue, hconclRawBnd,
    rawCertTablesValid_node_sortId_lt hv hconclRawBnd, hmBufs, ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspBoolB => ?_)
  have hconclLtAll : s.header.concl.toNat < allNodes.size := by
    rw [hconclW, hallNodesSz]; exact hconclLt
  have hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool := by
    have hsEq : s.header.concl.toNat = sh.concl.toNat := by rw [hconclW]; rfl
    exact (hboolIff s.header.concl.toNat hconclLtAll).mp (hsEq ▸ arg_ne_false hspBoolB)
  clear hspBoolB; try c0_hstraight
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  try c0_hstraight
  refine wp_load_state_u64 56 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scope_off ?_
  try c0_hstraight
  have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  have hstScopeOff : ws.state.scope_off = BitVec.ofNat 64 wl.scopeOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  rw [hstFactOff, hstScopeOff]
  have hfactBaseFit : factBase.toNat + 4 * ws.fact.length < 2 ^ 64 := by
    dsimp only [factBase]
    rw [hfactLen, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hstepLtFact : stepIdx.toNat < ws.fact.length := by rw [hfactLen]; omega
  have hstepIdxLeFact : stepIdx.toNat ≤ ws.fact.length := Nat.le_of_lt hstepLtFact
  have hnPremMax : sh.n_prem.toNat < noneId.toNat := by
    simpa [noneId] using show sh.n_prem.toNat < 4294967295 by omega
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPrems
  have hmPrems : (bytes certPtr cert ⋆ array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ R)) m := sep_cast hmSt (by ac_rfl)
  refine ⟨certPtr, cert, stepOff / 4, ws.fact, _,
    by rw [hstepBase]; dsimp only [stepOff]; congr 1; congr 1; omega,
    hcertFit, hfactBaseFit, hnPremMax, hstepIdxLeFact,
    by rw [hnPremEq]; dsimp only [stepOff];
       change 4 * (c.header.layout.stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) ≤ _; omega,
    hmPrems, fun rPrem hrPrem01 hrPremOk => ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrPrem1 => ?_)
  have hpremsRaw := hrPremOk (by
    rcases hrPrem01 with rfl | rfl
    · dsimp [Arg.val] at hrPrem1; simp at hrPrem1
    · rfl)
  clear hrPrem01 hrPremOk hrPrem1 hmPrems
  have hpremsOkB := premsOkB_of_raw hsPremSz hnPremW hpremAt hpremsRaw
  -- 5. Load `st->in0_ptr` and 6 `probHdrAt in0` words (`assert_off` & `lemma_off`)
  try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0]
  iterate 6 ((try c0_hstraight); step_prob_hdr6 ph hmPh)
  c0_hstraight
  rcases prob_assert_lemma_off_bv hpf hpHdr with
    ⟨hassertOffBv, hlemmaOffBv, hassMod4, hlemMod4, hassBnd, hlemBnd⟩
  have hmFactFront : (array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m := sep_cast hmSt (by ac_rfl)
  have hmSc0 : (array (t := i32) scopeBase ws.scope ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) factBase ws.fact ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m := sep_cast hmSt (by ac_rfl)
  have hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4 :=
    bv64_add_toNat (b := 4#64) (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)
  have hpos5Raw : (pos + (5 : Val i64)).toNat = pos.toNat + 5 :=
    bv64_add_toNat (b := 5#64) (by rw [show (5#64 : BitVec 64).toNat = 5 from rfl]; omega)
  -- 6. Branch 1: `ASSUME` (`0x0001u`)
  refine wp_jnz_split' (fun hop1 => ?_) (fun hnot1 => ?_)
  · have hopcEq1 : (sh.opc_flags &&& 0xFFFF#32) = 1#32 :=
      of_decide_eq_true (by dsimp [Arg.val] at hop1; exact hop1)
    have hstepOpEq : stepOp = .assume := by
      have h1 : s.header.opc = 1 := by rw [hopcU16, hopcEq1]; rfl
      rw [h1] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq
    refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcd0B => ?_)
    try c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnp0B => ?_)
    try c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hna1B => ?_)
    have hcd0 : ws.state.cur_depth.toNat = 0 := by rw [arg_ne_false hcd0B]; rfl
    have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, arg_ne_false hnp0B]; rfl
    have hna1 : s.header.nArg.toNat = 1 := by rw [hnArgW, arg_ne_false hna1B]; rfl
    clear hcd0B hnp0B hna1B; try c0_hstraight
    refine wp_one_step_slot_table_branch hRd32 herr0 hstepBase hstepMod4 hcertFit hpos4
      (by omega) hmCertOnly hmPh (by decide) ph.slice_n_asserts hmSt hstIn0
      (by simpa [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
          show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl] using hassertOffBv)
      hassMod4 hin0Fit (by rw [show ph.n_asserts.toNat = p.header.nAsserts.toNat by rw [hpHdr]; rfl]
                           exact hassBnd) hmIn0Only hstepLtFact hmFactFront ?_
    intro slotN hslotEq hslotLtPh heq m' hmFact'
    have hslotLt : slotN < p.header.nAsserts.toNat := by
      have hnaP : ph.n_asserts.toNat = p.header.nAsserts.toNat := by rw [hpHdr]; rfl
      omega
    rcases assert_slot_props (s := s) (stepOff := stepOff) hsp hpAssSz hpos4 (by omega) hargAt
      hnp0 hconclW (hslotEq ▸ hslotLt) (hslotEq ▸ heq) with ⟨hslotLtA, hslotArg, hassMatch⟩
    exact finish_one_step_factOnly hwl hQ hinvOrig hstepLt hstepLtFact hconclLt hconclNeNone
      hconclW hdrop (by rw [hpos5Raw]; omega) hnextPosEnc hwalkNext
      (validateCertStepsLoop_assume hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB
        (by rw [hcd0]; rfl) (by omega) (by omega) hslotArg hslotLtA hassMatch)
      (rawOneStepTransition_assume (Array.getElem?_eq_getElem hstepLtA) hstepLtFact hconclNeNone
        hconclW hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hcd0
        (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtA (beq_iff_eq.mp hassMatch))
        hmFact'
  -- 7. Branch 2: `LEMMA` (`0x0002u`)
  try c0_hstraight
  refine wp_jnz_split' (fun hop2 => ?_) (fun hnot2 => ?_)
  · have hopcEq2 : (sh.opc_flags &&& 0xFFFF#32) = 2#32 :=
      of_decide_eq_true (by dsimp [Arg.val] at hop2; exact hop2)
    have hstepOpEq : stepOp = .lemma := by
      have h2 : s.header.opc = 2 := by rw [hopcU16, hopcEq2]; rfl
      rw [h2] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnp0B => ?_)
    try c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hna1B => ?_)
    have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, arg_ne_false hnp0B]; rfl
    have hna1 : s.header.nArg.toNat = 1 := by rw [hnArgW, arg_ne_false hna1B]; rfl
    clear hnp0B hna1B; try c0_hstraight
    refine wp_one_step_slot_table_branch hRd32 herr0 hstepBase hstepMod4 hcertFit hpos4
      (by omega) hmCertOnly hmPh (by decide) ph.slice_n_lemmas hmSt hstIn0
      (by simpa [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
          show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl] using hlemmaOffBv)
      hlemMod4 hin0Fit (by rw [show ph.n_lemmas.toNat = p.header.nLemmas.toNat by rw [hpHdr]; rfl]
                           exact hlemBnd) hmIn0Only hstepLtFact hmFactFront ?_
    intro slotN hslotEq hslotLtPh heq m' hmFact'
    have hslotLt : slotN < p.header.nLemmas.toNat := by
      have hnlP : ph.n_lemmas.toNat = p.header.nLemmas.toNat := by rw [hpHdr]; rfl
      omega
    rcases lemma_slot_props (s := s) (stepOff := stepOff) hsp hpLemSz hpos4 (by omega) hargAt
      hnp0 hconclW (hslotEq ▸ hslotLt) (hslotEq ▸ heq) with ⟨hslotLtL, hslotArg, hlemMatch⟩
    exact finish_one_step_factOnly hwl hQ hinvOrig hstepLt hstepLtFact hconclLt hconclNeNone
      hconclW hdrop (by rw [hpos5Raw]; omega) hnextPosEnc hwalkNext
      (validateCertStepsLoop_lemma hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB
        (by omega) (by omega) hslotArg hslotLtL hlemMatch)
      (rawOneStepTransition_lemma (Array.getElem?_eq_getElem hstepLtA) hstepLtFact hconclNeNone
        hconclW hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB
        (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtL (beq_iff_eq.mp hlemMatch))
        hmFact'
  -- 8. Branch 3: `PUSH` (`0x0003u`)
  try c0_hstraight
  refine wp_jnz_split' (fun hop3 => ?_) (fun hnot3 => ?_)
  · have hopcEq3 : (sh.opc_flags &&& 0xFFFF#32) = 3#32 :=
      of_decide_eq_true (by dsimp [Arg.val] at hop3; exact hop3)
    have hstepOpEq : stepOp = .push := by
      have h3 : s.header.opc = 3 := by rw [hopcU16, hopcEq3]; rfl
      rw [h3] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnp0B => ?_)
    try c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hna0B => ?_)
    try c0_hstraight
    refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_; try c0_hstraight
    refine wp_load_state_u32 116 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_max_depth ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hdLtB => ?_)
    have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, arg_ne_false hnp0B]; rfl
    have hna0 : s.header.nArg.toNat = 0 := by rw [hnArgW, arg_ne_false hna0B]; rfl
    have hstMaxD : ws.state.max_depth.toNat = c.header.maxDepth.toNat := by rw [hstEq]; rfl
    have hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat := by
      rw [← hstMaxD]; exact arg_ule_false hdLtB
    clear hnp0B hna0B hdLtB; try c0_hstraight
    refine wp_one_step_push_stores (wsState := ws.state) (wsScope := ws.scope)
      (Rrest := restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)
      (by rw [hscopeLen]; omega) hstepLtFact (sep_cast hmSt (by ac_rfl))
      (sep_cast hmSc0 (by ac_rfl)) ?_
    intro m4 hmFact4
    exact finish_one_step_push hwl hQ hinvOrig hstepLt hstepLtFact hdLtMax hconclLt hconclNeNone
      hconclW hdrop hpos4 hnextPosEnc hwalkNext hstepOp hflagsZero hsFrame hconclLtAll hconclBool
      hpremsOkB hnp0 hna0 (by omega) (by omega)
      (sep_cast hmFact4 (by dsimp only [restMem]; ac_rfl))
  -- 9. Branch 4: `POP` (`0x0004u`)
  try c0_hstraight
  refine wp_jnz_split' (fun hop4 => ?_) (fun hnot4 => ?_)
  · have hopcEq4 : (sh.opc_flags &&& 0xFFFF#32) = 4#32 :=
      of_decide_eq_true (by dsimp [Arg.val] at hop4; exact hop4)
    have hstepOpEq : stepOp = .pop := by
      have h4 : s.header.opc = 4 := by rw [hopcU16, hopcEq4]; rfl
      rw [h4] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq
    refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcdNe0B => ?_)
    try c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnp1B => ?_)
    try c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hna0B => ?_)
    have hcdPos : 1 ≤ ws.state.cur_depth.toNat := by
      have hne0 : ws.state.cur_depth ≠ 0#32 :=
        of_decide_eq_false (by dsimp [Arg.val] at hcdNe0B; exact hcdNe0B)
      have hneN : ws.state.cur_depth.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
      omega
    have hnp1 : s.header.nPrem.toNat = 1 := by rw [hnPremW, arg_ne_false hnp1B]; rfl
    have hna0 : s.header.nArg.toNat = 0 := by rw [hnArgW, arg_ne_false hna0B]; rfl
    clear hcdNe0B hnp1B hna0B; try c0_hstraight
    have hstepMax : stepIdx.toNat < noneId.toNat :=
      Nat.lt_trans hstepLt (by rw [hcHdr]; exact hcf.2.2.2.1)
    refine wp_one_step_pop_exec (Rrest := restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)
      hRd32 hImplies hClear herr0 hdagTrue hsp hdc hpNodesSz hcNodesSz
      hconclLt hstepBase hstepMod4 hcertFit hpos4 (by omega) hstIn0 hstCert
      hcdPos hscopeLen (by omega) hscopeBnd hstepLtFact hfactBaseFit hstepMax
      (hpremsRaw 0 (by omega)) hmCertOnly hmBufs (sep_cast hmSt (by ac_rfl)) ?_
    intro htop2Lt hprem0LtS hprem0NeNone hprem0LtF himpOk m3 hmSt3
    have hprem0Arg : s.prems[0]!.toNat =
        u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) := by
      have h0Lt : 0 < s.prems.size := by omega
      rw [getElem!_pos s.prems 0 h0Lt, hpremAt 0 h0Lt, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      congr 1; omega
    exact finish_one_step_pop hwl hQ hinvOrig hstepLt hstepLtFact hcdPos hconclLt hconclNeNone
      hconclW hdrop (by rw [hpos5Raw]; omega) hnextPosEnc hwalkNext hstepOp hflagsZero hsFrame
      hconclLtAll hconclBool hpremsOkB (by omega) (by omega) hprem0Arg hprem0LtS hprem0NeNone
      htop2Lt hprem0LtF himpOk (sep_cast hmSt3 (by dsimp only [restMem]; ac_rfl))
  -- 10. Branch 5: Generic Rule Step (`opc ∉ {1, 2, 3, 4}`)
  · rcases nonctrl_step_props hstepOp hopcNat hnPremEq hnArgEq hpos4 hnextLe
      hnot1 hnot2 hnot3 hnot4 with ⟨hnotCtrl, hnextPosNat⟩
    try c0_hstraight
    refine wp_store_array_u32 factBase stepIdx.toNat hstepLtFact hmFactFront
      (u32_idx_addr factBase stepIdx) fun m' hmFact' => ?_
    c0_hfast_nogrp_nobound
    exact finish_one_step_factOnly hwl hQ hinvOrig hstepLt hstepLtFact hconclLt hconclNeNone
      hconclW hdrop hnextPosNat hnextPosEnc hwalkNext
      (validateCertStepsLoop_nonctrl hstepOp hnotCtrl hflagsZero hsFrame
        hconclLtAll hconclBool hpremsOkB)
      (rawOneStepTransition_nonctrl (Array.getElem?_eq_getElem hstepLtA) hstepLtFact hconclNeNone
        hconclW hstepOp hnotCtrl hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB) hmFact'

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
