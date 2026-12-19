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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens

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

private theorem ite_eq_one_of_ne_zero64 {b : Bool}
    (h : (if b then (1#64 : BitVec 64) else 0#64) ≠ 0#64) : b = true := by
  cases b with
  | false => exact absurd rfl h
  | true => rfl

private theorem eq_mul4_div4 {n : Nat} (h : n % 4 = 0) : n = 4 * (n / 4) :=
  (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm

private theorem step_words_le_cert {stepOff w sw len : Nat}
    (hm4 : stepOff % 4 = 0) (hbnd : stepOff + 4 * sw ≤ len) (hw : w ≤ sw) :
    4 * (stepOff / 4 + w) ≤ len := by
  rw [Nat.mul_add, ← eq_mul4_div4 hm4]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hw) _) hbnd

private theorem step_word5_le_cert {stepOff pos sw len : Nat}
    (hm4 : stepOff % 4 = 0) (hbnd : stepOff + 4 * sw ≤ len) (h5 : pos + 5 ≤ sw) :
    4 * (stepOff / 4 + (pos + 4)) + 4 ≤ len := by
  rw [← Nat.mul_succ]; exact step_words_le_cert hm4 hbnd h5

private theorem ne_zero_of_toNat_eq_add4 {x : BitVec 64} {p a b : Nat}
    (h : x.toNat = p + 4 + a + b) : x ≠ 0#64 := fun hz => by
  have h0 : p + 4 + a + b = 0 := h.symm.trans (congrArg BitVec.toNat hz)
  exact Nat.not_lt_zero _ (h0 ▸
    Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_right p (by decide : 0 < 4)) a) b)

private theorem mul2_succ_lt {d m : Nat} (h : d < m) : 2 * d + 1 < 2 * m :=
  show 2 * d + 2 ≤ 2 * m from Nat.mul_succ 2 d ▸ Nat.mul_le_mul_left 2 h

private theorem ptr_add_fit_os {p : BitVec 64} {off len lim : Nat}
    (hfit : p.toNat + lim < 2 ^ 64) (hle : off + len ≤ lim) :
    (p + BitVec.ofNat 64 off).toNat + len < 2 ^ 64 := by
  have hoffLe := Nat.le_trans (Nat.le_add_right _ _) hle
  have hoffLt := Nat.lt_of_le_of_lt (Nat.le_trans hoffLe (Nat.le_add_left _ _)) hfit
  have hpoLt := Nat.lt_of_le_of_lt (Nat.add_le_add_left hoffLe _) hfit
  rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt hoffLt]; exact hpoLt),
    bv64_ofNat_toNat_of_lt hoffLt, Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hfit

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
  rcases hpWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpNodesSz⟩, _⟩, _⟩, hpAssSz⟩, hpLemSz⟩, _⟩, _⟩, _⟩
  unfold Cert.WellFramed Cert.wellFramedB at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
  rcases hcWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcNodesSz⟩, _⟩, _⟩, hcStepsSz⟩, _⟩, _⟩, _⟩, _⟩
  have hstepMod4 : c.header.layout.stepOff % 4 = 0 := by
    have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hcHdr] at hcb
    exact hcb.2.2.2.2.2.2.2.2.1
  exact ⟨hpHdr, hcHdr, hpf, hin0Fit, hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd, htotN32,
    hstepMod4, hcStepsSz, hpNodesSz, hcNodesSz, hpAssSz, hpLemSz⟩

private theorem table_slot_props {in0 cert : List UInt8} {arr : Array TermId}
    {nSlots tableOff : Nat} {s : StepRec} {stepOff : Nat} {pos : BitVec 64} {shConcl : BitVec 32}
    (hsz : arr.size = nSlots)
    (helem : ∀ {i} (hi : i < arr.size),
      arr[i]'hi = UInt32.ofNat (u32AtBytes in0 (tableOff / 4 + i)))
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4) (hargsOne : s.args.size = 1)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] =
        UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j)))
    (hnp0 : s.header.nPrem.toNat = 0) (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hslotLt : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) < nSlots)
    (heqBv : BitVec.ofNat 32 (u32AtBytes in0 (tableOff / 4 +
      (BitVec.setWidth 64 (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)))).toNat)) = shConcl) :
    let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
    ∃ (hslotLtA : slotN < arr.size),
      s.args[0]!.toNat = slotN ∧ (arr[slotN]'hslotLtA == s.header.concl) = true := by
  intro slotN
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLtA : slotN < arr.size := hsz.symm ▸ hslotLt
  refine ⟨hslotLtA, ?_, ?_⟩
  · have h0Lt : 0 < s.args.size := hargsOne.symm ▸ Nat.zero_lt_one
    rw [getElem!_pos s.args 0 h0Lt, hargAt 0 h0Lt, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp only [slotN]; congr 1; rw [hnp0, Nat.add_zero, Nat.add_zero, hpos4, Nat.add_assoc]
  · rw [bv32_setWidth64_toNat, hslotBv] at heqBv
    rw [helem hslotLtA, hconclW, ← heqBv]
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
  have hnextNe0 : nextPos ≠ 0#64 := ne_zero_of_toNat_eq_add4 hnextPosNat
  apply hQ nextPos m' (fun hz => absurd hz hnextNe0); intro _
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) ws .fact (ws.fact.set stepIdx.toNat shConcl)
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))))) m' := by
    dsimp only [ws', Ws.Store.set, CpcWork.state, CpcWork.fact, CpcWork.scope]
    fperm hmFact'
  have hmWs' := cpcWork_unfocus3_mem
    (Ws.AgreeOutside.mono (sub₁ := [.fact]) (by decide)
      (SetLens.agreeOutside_set1 S.toSetLens ws .fact _)) hmFocus'
  have hinv' := rawStepLoopInv_of_factOnly (nextPos := nextPos.toNat) hinvOrig hstepLt
    hstepLtFact hconclLt hconclNeNone hconclW hdrop
    (by rw [hnextPosNat, Nat.add_assoc pos.toNat, Nat.add_assoc pos.toNat]; exact hnextPosEnc)
    (by rw [hnextPosNat]; exact hwalkNext) hstepEval
  dsimp only at hinv'; rw [hwl] at hinv'
  exact ⟨ws', hinv', hTrans, (by fperm hmWs')⟩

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
  have hpos4Ne0 : nextPos ≠ 0#64 := ne_zero_of_toNat_eq_add4 (a := 0) (b := 0) hpos4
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
    fperm hmFact4
  have hmWs' := cpcWork_unfocus3_mem
    (SetLens.agreeOutside_set3 S.toSetLens ws .state .fact .scope st' fact' scope') hmFocus'
  have hinv' := rawStepLoopInv_of_push (nextPos := nextPos.toNat) hinvOrig hstepLt
    hstepLtFact hdLtMax hconclLt hconclNeNone hconclW hdrop
    (by rw [hpos4, ← Nat.add_zero (4 : Nat), ← hnp0, ← Nat.add_zero (4 + _), ← hna0]
        exact hnextPosEnc)
    (by rw [hpos4, ← Nat.add_zero (_ + 4), ← hnp0, ← Nat.add_zero (_ + _), ← hna0]
        exact hwalkNext)
    hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hpremsEmpty hargsEmpty
  dsimp only at hinv'; rw [hwl] at hinv'
  have hsAt : c.steps[stepIdx.toNat]? = some s := by
    have h0 : (c.steps.toList.drop stepIdx.toNat).head? = some s := by rw [hdrop]; rfl
    rw [List.head?_drop, Array.getElem?_toList] at h0; exact h0
  have hTrans := rawOneStepTransition_push (p := p) (wl := wl) (workPtr := workPtr)
    (workLen := workLen) hsAt hstepLtFact hinvOrig.2.2.2.2.1 hdLtMax hconclNeNone hconclW
    hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hpremsEmpty hargsEmpty
  exact ⟨ws', hinv', hTrans, (by fperm hmWs')⟩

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
      (UInt32.ofBitVec
        (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(Nat.lt_of_succ_lt htop2Lt)))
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
  have hpos5Ne0 : nextPos ≠ 0#64 := ne_zero_of_toNat_eq_add4 hpos5Nat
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
    fperm hmSt3
  have hmWs' := cpcWork_unfocus3_mem
    (Ws.AgreeOutside.mono (sub₁ := [.state, .fact]) (by decide)
      (SetLens.agreeOutside_set2 S.toSetLens ws .state .fact st' fact')) hmFocus'
  have hinv' := rawStepLoopInv_of_pop (nextPos := nextPos.toNat) hinvOrig hstepLt
    hstepLtFact hcdPos hconclLt hconclNeNone hconclW hdrop
    (by rw [hpos5Nat, Nat.add_assoc pos.toNat, Nat.add_assoc pos.toNat]; exact hnextPosEnc)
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
  exact ⟨ws', hinv', hTrans, (by fperm hmWs')⟩

private theorem nonctrl_step_props {s : StepRec} {sh : CpcStepHdr} {stepOp : StepOp}
    {pos : BitVec 64} {sw : UInt32}
    (hstepOp : StepOp.ofUInt16? s.header.opc = some stepOp)
    (hopcNat : s.header.opc.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat)
    (hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat)
    (hnArgEq : sh.n_arg.toNat = s.header.nArg.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hnextLe : pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ sw.toNat)
    (hnot1 : (sh.opc_flags &&& 0xFFFF#32) ≠ 1#32)
    (hnot2 : (sh.opc_flags &&& 0xFFFF#32) ≠ 2#32)
    (hnot3 : (sh.opc_flags &&& 0xFFFF#32) ≠ 3#32)
    (hnot4 : (sh.opc_flags &&& 0xFFFF#32) ≠ 4#32) :
    (stepOp ≠ .assume ∧ stepOp ≠ .lemma ∧ stepOp ≠ .push ∧ stepOp ≠ .pop) ∧
    (pos + (4 : Val i64) + BitVec.setWidth 64 sh.n_prem +
      BitVec.setWidth 64 sh.n_arg).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat := by
  have hcodeN : stepOp.toUInt16.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat := by
    rw [stepOp_toUInt16_of_ofUInt16? hstepOp, hopcNat]
  have hnextLt64 : pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hnextLe (Nat.lt_trans sw.toBitVec.isLt (by decide))
  have hp1 : (pos + (4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat := by
    rw [bv64_add_toNat (by
        rw [hpos4, bv32_setWidth64_toNat, hnPremEq]
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hnextLt64),
      hpos4, bv32_setWidth64_toNat, hnPremEq]
  refine ⟨⟨
    fun h => hnot1 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm)),
    fun h => hnot2 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm)),
    fun h => hnot3 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm)),
    fun h => hnot4 (BitVec.eq_of_toNat_eq (by subst h; exact hcodeN.symm))⟩, ?_⟩
  rw [bv64_add_toNat (by rw [hp1, bv32_setWidth64_toNat, hnArgEq]; exact hnextLt64),
    hp1, bv32_setWidth64_toNat, hnArgEq]

private theorem ld_ph_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off) (hb : off + 4 ≤ 64)
    (hs : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ph.toBytes_length hb hs hk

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
    (by dsimp only [Arg.val]; rw [hstepBase]; congr 2; exact eq_mul4_div4 hstepMod4)
    hcertFit (by dsimp only [Arg.val]; rw [hpos4]; exact hcertBnd) ?_; fsteps_straight
  refine wp_load_hdr64_u32 hdrOff hmPh (congrArg (_ + ·) rfl) ph.toBytes_length hhdrOff hslice ?_
  fguard_ok herr0 => hslotB
  let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLt : slotN < nSlots.toNat := by rw [← hslotBv]; exact hslotB
  clear hslotB; fsteps_straight
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight; rw [hstIn0, htableOff]
  refine wp_call_rd_u32 hRd32 (tableOff / 4) hmIn0Only
    (by dsimp only [Arg.val]; congr 2; exact eq_mul4_div4 htableMod4) hin0Fit
    (by
      dsimp only [Arg.val]
      rw [bv32_setWidth64_toNat, hslotBv, Nat.mul_add, ← eq_mul4_div4 htableMod4, Nat.add_assoc,
        ← Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hslotLt) _) htableBnd) ?_
  fguard_ok herr0 => heq; dsimp only [Arg.val] at heq; fsteps_straight
  refine wp_store_array_u32 factBase stepIdx.toNat hstepLtFact hmFactFront
    (u32_idx_addr factBase stepIdx) fun m' hmFact' => ?_
  fsteps_straight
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
    wsState.slice_cur_depth ?_; fsteps_straight
  let d := wsState.cur_depth
  refine wp_store_array_u32 scopeBase (2 * d.toNat) (Nat.lt_of_succ_lt hd2Lt) hmSc0
    (scope_even_addr scopeBase d) fun m1 hmSc1 => ?_; fsteps_straight
  refine wp_store_array_u32 scopeBase (2 * d.toNat + 1)
    (by rw [List.length_set]; exact hd2Lt) hmSc1 (scope_odd_addr scopeBase d) fun m2 hmSc2 => ?_
  fsteps_straight
  have hmSt2 : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆
       array (t := i32) scopeBase ((wsScope.set (2 * d.toNat) shConcl).set
         (2 * d.toNat + 1) stepIdx) ⋆ Rrest)) m2 := by fperm hmSc2
  refine wp_store_state_u32 120 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    (wsState.set_cur_depth_toBytes _) fun m3 hmSt3 => ?_; fsteps_straight
  have hmFact3 : (array (t := i32) factBase wsFact ⋆
      (bytes workPtr (wsState.set_cur_depth (d + (1 : Val i32))).toBytes ⋆
       array (t := i32) scopeBase ((wsScope.set (2 * d.toNat) shConcl).set
         (2 * d.toNat + 1) stepIdx) ⋆ Rrest)) m3 := by fperm hmSt3
  refine wp_store_array_u32 factBase stepIdx.toNat hstepLtFact hmFact3
    (u32_idx_addr factBase stepIdx) fun m4 hmFact4 => ?_
  fsteps_straight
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
        (UInt32.ofBitVec
          (wsScope[2 * (wsState.cur_depth - 1#32).toNat]'(Nat.lt_of_succ_lt htop2Lt)))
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
    (by fperm hmSt)
  have hmFactFront : (array (t := i32) factBase wsFact ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m :=
    (by fperm hmSt)
  refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
    wsState.slice_cur_depth ?_; fsteps_straight
  let topD : BitVec 32 := wsState.cur_depth - 1#32
  have htopDNat : topD.toNat = wsState.cur_depth.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcdPos)
  have htop2Lt : 2 * topD.toNat + 1 < wsScope.length :=
    hscopeLen ▸ htopDNat.symm ▸
      mul2_succ_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hcdPos Nat.zero_lt_one) hcdLeMax)
  refine wp_load_array_u32 scopeBase (2 * topD.toNat) (Nat.lt_of_succ_lt htop2Lt) hmSc0
    (scope_even_addr scopeBase topD) ?_; fsteps_straight
  refine wp_load_array_u32 scopeBase (2 * topD.toNat + 1) htop2Lt hmSc0
    (scope_odd_addr scopeBase topD) ?_; fsteps_straight
  let asmTid := wsScope[2 * topD.toNat]'(Nat.lt_of_succ_lt htop2Lt)
  let pushIdx := wsScope[2 * topD.toNat + 1]'htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat := by
    have hcdSucc : wsState.cur_depth.toNat = topD.toNat + 1 := by
      rw [htopDNat, Nat.sub_add_cancel hcdPos]
    exact hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid)
      (by rw [hcdSucc, decodeRawScopes_pop htop2Lt]; exact List.mem_cons_self ..)
  refine wp_call_rd_u32 hRd32 (stepOff / 4) hmCertOnly
    (by dsimp only [Arg.val]; rw [hstepBase]; congr 2; exact eq_mul4_div4 hstepMod4)
    hcertFit (by dsimp only [Arg.val]; rw [hpos4]; exact hcertBnd) ?_; fsteps_straight
  let prem0N := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
  have hprem0Eq : prem0N = u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + 0) := by
    dsimp only [prem0N]; congr 1; rw [Nat.add_zero, hpos4, ← Nat.add_assoc]
  rcases hprem0Raw with ⟨hprem0LtS, hprem0NeNone⟩
  rw [← hprem0Eq] at hprem0LtS hprem0NeNone
  have hprem0LtF : prem0N < wsFact.length := Nat.lt_of_lt_of_le hprem0LtS (Nat.le_of_lt hstepLtFact)
  have hprem0Bv : (BitVec.ofNat 32 prem0N).toNat = prem0N := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  refine wp_load_array_u32 factBase prem0N hprem0LtF hmFactFront
    (by dsimp only [Arg.val]; rw [u32_idx_addr, hprem0Bv]) ?_; fsteps_straight
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) wsState.slice_cert_ptr ?_
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hstIn0, hstCert]; apply hImplies
  refine ⟨p, c, in0, cert, _, hdagTrue, ⟨rom, hsp⟩, hdc,
    by rw [hpNodesSz, hcNodesSz]; exact hconclLt, hmBufs, ?_⟩
  fguard_ok herr0 => himpB
  have himpOk := ite_eq_one_of_ne_zero64 himpB
  clear himpB; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClear
  refine ⟨wsFact, _, hfactBaseFit, Nat.le_of_lt hpushLtStep, Nat.le_of_lt hstepLtFact, hstepMax,
    hmFactFront, fun m1 hmCl => ?_⟩; fsteps_straight
  have hcfLen : (clearFactsRange wsFact pushIdx.toNat stepIdx.toNat).length = wsFact.length := by
    simp [clearFactsRange]
  refine wp_store_array_u32 factBase stepIdx.toNat (by rw [hcfLen]; exact hstepLtFact) hmCl
    (u32_idx_addr factBase stepIdx) fun m2 hmFact2 => ?_
  fsteps_straight
  have hmSt2 : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase ((clearFactsRange wsFact pushIdx.toNat stepIdx.toNat).set
         stepIdx.toNat shConcl) ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m2 := by
    dsimp only [Arg.val] at hmFact2; fperm hmFact2
  refine wp_store_state_u32 120 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    (wsState.set_cur_depth_toBytes _) fun m3 hmSt3 => ?_
  fsteps_straight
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
  rcases hinv with ⟨_, hcdLeMax, hstEq, hfactLen, hscopeLen, _, _, _, hscopeBnd, hposEnc, hwalk, _⟩
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl at hwp hwlLe hm hQ hfactLen
  rcases hwp with ⟨hfOff, hfLeSc, _, hfCapEq, hfCapGe, hmkOff, hmkLeScr, _, _, _, _,
    hscrLeTot, htotLt40⟩
  rcases validateTables_spack_bool_iff hv hsp hdc hvt with ⟨hallNodesSz, hboolIff⟩
  have hstepLtA : stepIdx.toNat < c.steps.size := hcStepsSz.symm ▸ hstepLt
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
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) + 1 := by
    rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hstepLt)]
  rw [hremEq] at hwalk; rcases hwalk with ⟨_, _, _, hwalkNext⟩; rw [hhdrMatch] at hwalkNext
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨hopcU16, hopcNat, hflagsIff, hconclW, hnPremW, hnArgW⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hnArgEq : sh.n_arg.toNat = s.header.nArg.toNat := by rw [hnArgW]; rfl
  have hnextLt32 : pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hnextLe c.header.stepWords.toBitVec.isLt
  have hpos4LeSw : pos.toNat + 4 ≤ c.header.stepWords.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hnextLe)
  have hposLt32 : pos.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hpos4LeSw)
      c.header.stepWords.toBitVec.isLt
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hposLt32 (by decide)) (by decide)),
      ptr_add_ofNat_assoc]
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R)) m :=
    (by fperm hm)
  have hmIn0Only : (bytes in0Ptr in0 ⋆
      (bytes certPtr cert ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R)) m :=
    (by fperm hm)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat)
    (by rw [Nat.add_assoc, show (16 : Nat) = 4 * 4 from rfl, ← Nat.mul_add]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hpos4LeSw) _) hstepBnd)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)) hmCertOnly
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr hpf.1
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hin0Fit)) hmIn0Only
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
    dsimp only [factBase, scopeBase, restMem]; fperm hmWsFocus
  dsimp only [Func.wp, cpc_validate_one_step_body]
  fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fguard_ok herr0 => hfl0
  have hflagsZero : s.header.flags = stepFlagNone := hflagsIff.mp hfl0
  clear hfl0; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValidOpc
  dsimp only [cpcValidStepOpcSpec]
  fguard_ok herr0 => hvOpcB
  have hvOpc : rawValidStepOpc (sh.opc_flags &&& 0xFFFF#32).toNat = true := by
    rw [BitVec.toNat_and]; exact ite_eq_one_of_ne_zero64 hvOpcB
  clear hvOpcB
  obtain ⟨stepOp, hstepOp⟩ := Option.isSome_iff_exists.mp
    (rawValidStepOpc_eq_isSome _ ▸ hopcNat ▸ hvOpc)
  fsteps_straight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh
    (by dsimp [Arg.val]; rw [hshAddr, ptr_add_ofNat_assoc])
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  fsteps_straight
  refine wp_load_bytes_off 8 rfl (by decide) hmSh
    (by dsimp [Arg.val]; rw [hshAddr, ptr_add_ofNat_assoc])
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_load_bytes_off 12 rfl (by decide) hmSh
    (by dsimp [Arg.val]; rw [hshAddr, ptr_add_ofNat_assoc])
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  fsteps_straight
  refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  fguard_ok herr0 => hconclB
  have hstTotN : ws.state.total_nodes.toNat =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  have hconclLt : sh.concl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat :=
    hstTotN ▸ hconclB
  clear hconclB
  have hconclNeNone : sh.concl ≠ 0xFFFFFFFF#32 := fun heq =>
    absurd (Nat.lt_of_lt_of_le (heq ▸ hconclLt) (Nat.le_of_lt htotNBnd)) (by decide)
  fsteps_straight
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight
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
    unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  refine ⟨true, in0, cert, _, hdagTrue, hconclRawBnd,
    rawCertTablesValid_node_sortId_lt hv hconclRawBnd, hmBufs, ?_⟩
  fguard_ok herr0 => hspBoolB
  have hconclLtAll : s.header.concl.toNat < allNodes.size := by
    rw [hconclW, hallNodesSz]; exact hconclLt
  have hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool := by
    have hsEq : s.header.concl.toNat = sh.concl.toNat := by rw [hconclW]; rfl
    exact (hboolIff s.header.concl.toNat hconclLtAll).mp (hsEq ▸ hspBoolB)
  clear hspBoolB; fsteps_straight
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  fsteps_straight
  refine wp_load_state_u64 56 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scope_off ?_
  fsteps_straight
  have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  have hstScopeOff : ws.state.scope_off = BitVec.ofNat 64 wl.scopeOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  rw [hstFactOff, hstScopeOff]
  have hscLeW : wl.scopeOff ≤ workLen.toNat :=
    Nat.le_trans (hmkOff ▸ Nat.le_add_right _ _)
      (Nat.le_trans hmkLeScr (Nat.le_trans hscrLeTot hwlLe))
  have hfactBaseFit : factBase.toNat + 4 * ws.fact.length < 2 ^ 64 :=
    ptr_add_fit_os hworkFit (by rw [hfactLen, hfCapEq, Nat.add_sub_of_le hfLeSc]; exact hscLeW)
  have hstepLtFact : stepIdx.toNat < ws.fact.length :=
    hfactLen ▸ Nat.lt_of_lt_of_le hstepLt hfCapGe
  have hstepIdxLeFact : stepIdx.toNat ≤ ws.fact.length := Nat.le_of_lt hstepLtFact
  have hnPremMax : sh.n_prem.toNat < noneId.toNat := by
    have h4p : 4 + sh.n_prem.toNat < 2 ^ 32 := by
      rw [hnPremEq]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 4 _) _)
        (Nat.le_add_right _ _)) hnextLt32
    have h1p : sh.n_prem.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt
      (Nat.add_comm 1 _ ▸ Nat.add_le_add_right (by decide : 1 ≤ 4) _) h4p
    exact Nat.lt_sub_of_add_lt h1p
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPrems
  have hmPrems : (bytes certPtr cert ⋆ array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ R)) m := by fperm hmSt
  refine ⟨certPtr, cert, stepOff / 4, ws.fact, _,
    by rw [hstepBase]; congr 2; exact eq_mul4_div4 hstepMod4,
    hcertFit, hfactBaseFit, hnPremMax, hstepIdxLeFact,
    by rw [hnPremEq]
       change 4 * (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) ≤ cert.length
       rw [Nat.add_assoc (stepOff / 4), Nat.add_assoc (stepOff / 4)]
       exact step_words_le_cert hstepMod4 hstepBnd (Nat.le_trans (Nat.le_add_right _ _) hnextLe),
    hmPrems, fun rPrem hrPrem01 hrPremOk => ?_⟩
  fguard_ok herr0 => hrPremNe
  have hpremsRaw := hrPremOk (hrPrem01.resolve_left hrPremNe)
  clear hrPrem01 hrPremOk hrPremNe hmPrems
  have hpremsOkB := premsOkB_of_raw hsPremSz hnPremW hpremAt hpremsRaw
  -- 5. Load `st->in0_ptr` and 6 `probHdrAt in0` words (`assert_off` & `lemma_off`)
  fsteps_straight
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight; rw [hstIn0]
  iterate 6 (
    fsteps_straight
    (first
      | refine ld_ph_off 8 hmPh (congrArg (_ + ·) rfl) (by decide) ph.slice_n_sorts ?_
      | refine ld_ph_off 12 hmPh (congrArg (_ + ·) rfl) (by decide) ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh (congrArg (_ + ·) rfl) (by decide) ph.slice_n_nodes ?_
      | refine ld_ph_off 20 hmPh (congrArg (_ + ·) rfl) (by decide) ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh (congrArg (_ + ·) rfl) (by decide) ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh (congrArg (_ + ·) rfl) (by decide) ph.slice_n_asserts ?_))
  fsteps_straight
  rcases prob_assert_lemma_off_bv hpf hpHdr with
    ⟨hassertOffBv, hlemmaOffBv, hassMod4, hlemMod4, hassBnd, hlemBnd⟩
  have hmFactFront : (array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m := by fperm hmSt
  have hmSc0 : (array (t := i32) scopeBase ws.scope ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) factBase ws.fact ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) m := by fperm hmSt
  have hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4 :=
    bv64_add_toNat (b := 4#64) (Nat.lt_trans (Nat.add_lt_add_right hposLt32 4) (by decide))
  have hpos5Raw : (pos + (5 : Val i64)).toNat = pos.toNat + 5 :=
    bv64_add_toNat (b := 5#64) (Nat.lt_trans (Nat.add_lt_add_right hposLt32 5) (by decide))
  -- 6. Branch 1: `ASSUME` (`0x0001u`)
  fguard_split hopcEq1 hnot1
  · have hstepOpEq : stepOp = .assume := by
      have h1 : s.header.opc = 1 := by rw [hopcU16, hopcEq1]; rfl
      rw [h1] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq
    refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_
    fguard_ok herr0 => hcd0B
    fguard_ok herr0 => hnp0B
    fguard_ok herr0 => hna1B
    have hcd0 : ws.state.cur_depth.toNat = 0 := by rw [hcd0B]; rfl
    have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, hnp0B]; rfl
    have hna1 : s.header.nArg.toNat = 1 := by rw [hnArgW, hna1B]; rfl
    clear hcd0B hnp0B hna1B; fsteps_straight
    have h5Le : pos.toNat + 5 ≤ c.header.stepWords.toNat := by
      rw [hnp0, hna1, Nat.add_zero] at hnextLe; exact hnextLe
    refine wp_one_step_slot_table_branch hRd32 herr0 hstepBase hstepMod4 hcertFit hpos4
      (step_word5_le_cert hstepMod4 hstepBnd h5Le) hmCertOnly hmPh (by decide) ph.slice_n_asserts
      hmSt hstIn0 hassertOffBv hassMod4 hin0Fit
      (by rw [show ph.n_asserts.toNat = p.header.nAsserts.toNat by rw [hpHdr]; rfl]; exact hassBnd)
      hmIn0Only hstepLtFact hmFactFront ?_
    intro slotN hslotEq hslotLtPh heq m' hmFact'
    have hslotLt : slotN < p.header.nAsserts.toNat := by
      rw [show p.header.nAsserts.toNat = ph.n_asserts.toNat by rw [hpHdr]; rfl]; exact hslotLtPh
    rcases table_slot_props (s := s) (stepOff := stepOff) hpAssSz
      (fun hi => prob_assert_eq_u32AtBytes hsp hi) hpos4 (hsArgSz.trans hna1) hargAt hnp0 hconclW
      (hslotEq ▸ hslotLt) (hslotEq ▸ heq) with ⟨hslotLtA, hslotArg, hassMatch⟩
    exact finish_one_step_factOnly hwl hQ hinvOrig hstepLt hstepLtFact hconclLt hconclNeNone
      hconclW hdrop (by rw [hpos5Raw, hnp0, hna1, Nat.add_zero]) hnextPosEnc hwalkNext
      (validateCertStepsLoop_assume hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB
        (by rw [hcd0]; rfl) (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtA hassMatch)
      (rawOneStepTransition_assume (Array.getElem?_eq_getElem hstepLtA) hstepLtFact hconclNeNone
        hconclW hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hcd0
        (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtA (beq_iff_eq.mp hassMatch))
        hmFact'
  -- 7. Branch 2: `LEMMA` (`0x0002u`)
  fguard_split hopcEq2 hnot2
  · have hstepOpEq : stepOp = .lemma := by
      have h2 : s.header.opc = 2 := by rw [hopcU16, hopcEq2]; rfl
      rw [h2] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq
    fguard_ok herr0 => hnp0B
    fguard_ok herr0 => hna1B
    have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, hnp0B]; rfl
    have hna1 : s.header.nArg.toNat = 1 := by rw [hnArgW, hna1B]; rfl
    clear hnp0B hna1B; fsteps_straight
    have h5Le : pos.toNat + 5 ≤ c.header.stepWords.toNat := by
      rw [hnp0, hna1, Nat.add_zero] at hnextLe; exact hnextLe
    refine wp_one_step_slot_table_branch hRd32 herr0 hstepBase hstepMod4 hcertFit hpos4
      (step_word5_le_cert hstepMod4 hstepBnd h5Le) hmCertOnly hmPh (by decide) ph.slice_n_lemmas
      hmSt hstIn0 hlemmaOffBv hlemMod4 hin0Fit
      (by rw [show ph.n_lemmas.toNat = p.header.nLemmas.toNat by rw [hpHdr]; rfl]; exact hlemBnd)
      hmIn0Only hstepLtFact hmFactFront ?_
    intro slotN hslotEq hslotLtPh heq m' hmFact'
    have hslotLt : slotN < p.header.nLemmas.toNat := by
      rw [show p.header.nLemmas.toNat = ph.n_lemmas.toNat by rw [hpHdr]; rfl]; exact hslotLtPh
    rcases table_slot_props (s := s) (stepOff := stepOff) hpLemSz
      (fun hi => prob_lemma_eq_u32AtBytes hsp hi) hpos4 (hsArgSz.trans hna1) hargAt hnp0 hconclW
      (hslotEq ▸ hslotLt) (hslotEq ▸ heq) with ⟨hslotLtL, hslotArg, hlemMatch⟩
    exact finish_one_step_factOnly hwl hQ hinvOrig hstepLt hstepLtFact hconclLt hconclNeNone
      hconclW hdrop (by rw [hpos5Raw, hnp0, hna1, Nat.add_zero]) hnextPosEnc hwalkNext
      (validateCertStepsLoop_lemma hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB
        (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtL hlemMatch)
      (rawOneStepTransition_lemma (Array.getElem?_eq_getElem hstepLtA) hstepLtFact hconclNeNone
        hconclW hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB
        (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtL (beq_iff_eq.mp hlemMatch))
        hmFact'
  -- 8. Branch 3: `PUSH` (`0x0003u`)
  fguard_split hopcEq3 hnot3
  · have hstepOpEq : stepOp = .push := by
      have h3 : s.header.opc = 3 := by rw [hopcU16, hopcEq3]; rfl
      rw [h3] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq
    fguard_ok herr0 => hnp0B
    fguard_ok herr0 => hna0B
    fsteps_straight
    refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_; fsteps_straight
    refine wp_load_state_u32 116 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_max_depth ?_
    fguard_ok herr0 => hdLtB
    have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, hnp0B]; rfl
    have hna0 : s.header.nArg.toNat = 0 := by rw [hnArgW, hna0B]; rfl
    have hstMaxD : ws.state.max_depth.toNat = c.header.maxDepth.toNat := by rw [hstEq]; rfl
    have hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat := hstMaxD ▸ hdLtB
    clear hnp0B hna0B hdLtB; fsteps_straight
    refine wp_one_step_push_stores (wsState := ws.state) (wsScope := ws.scope)
      (Rrest := restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)
      (hscopeLen ▸ mul2_succ_lt hdLtMax) hstepLtFact (by fperm hmSt) (by fperm hmSc0) ?_
    intro m4 hmFact4
    exact finish_one_step_push hwl hQ hinvOrig hstepLt hstepLtFact hdLtMax hconclLt hconclNeNone
      hconclW hdrop hpos4 hnextPosEnc hwalkNext hstepOp hflagsZero hsFrame hconclLtAll hconclBool
      hpremsOkB hnp0 hna0 (hsPremSz.trans hnp0) (hsArgSz.trans hna0) (by fperm hmFact4)
  -- 9. Branch 4: `POP` (`0x0004u`)
  fguard_split hopcEq4 hnot4
  · have hstepOpEq : stepOp = .pop := by
      have h4 : s.header.opc = 4 := by rw [hopcU16, hopcEq4]; rfl
      rw [h4] at hstepOp; exact Option.some.inj hstepOp.symm
    subst hstepOpEq
    refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_
    fguard_ok herr0 => hcdNe0
    fguard_ok herr0 => hnp1B
    fguard_ok herr0 => hna0B
    have hcdPos : 1 ≤ ws.state.cur_depth.toNat :=
      Nat.pos_of_ne_zero fun h => hcdNe0 (BitVec.eq_of_toNat_eq h)
    have hnp1 : s.header.nPrem.toNat = 1 := by rw [hnPremW, hnp1B]; rfl
    have hna0 : s.header.nArg.toNat = 0 := by rw [hnArgW, hna0B]; rfl
    clear hcdNe0 hnp1B hna0B; fsteps_straight
    have hstepMax : stepIdx.toNat < noneId.toNat :=
      Nat.lt_trans hstepLt (by rw [hcHdr]; exact hcf.2.2.2.1)
    have h5Le : pos.toNat + 5 ≤ c.header.stepWords.toNat := by
      rw [hnp1, hna0, Nat.add_zero] at hnextLe; exact hnextLe
    refine wp_one_step_pop_exec (Rrest := restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)
      hRd32 hImplies hClear herr0 hdagTrue hsp hdc hpNodesSz hcNodesSz
      hconclLt hstepBase hstepMod4 hcertFit hpos4 (step_word5_le_cert hstepMod4 hstepBnd h5Le)
      hstIn0 hstCert hcdPos hscopeLen hcdLeMax hscopeBnd hstepLtFact hfactBaseFit hstepMax
      (hpremsRaw 0 (hnPremEq.symm ▸ hnp1.symm ▸ Nat.zero_lt_one)) hmCertOnly hmBufs
      (by fperm hmSt) ?_
    intro htop2Lt hprem0LtS hprem0NeNone hprem0LtF himpOk m3 hmSt3
    have hprem0Arg : s.prems[0]!.toNat =
        u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) := by
      have h0Lt : 0 < s.prems.size := (hsPremSz.trans hnp1).symm ▸ Nat.zero_lt_one
      rw [getElem!_pos s.prems 0 h0Lt, hpremAt 0 h0Lt, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      congr 1; rw [Nat.add_zero, hpos4, Nat.add_assoc]
    exact finish_one_step_pop hwl hQ hinvOrig hstepLt hstepLtFact hcdPos hconclLt hconclNeNone
      hconclW hdrop (by rw [hpos5Raw, hnp1, hna0, Nat.add_zero]) hnextPosEnc hwalkNext
      hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB (hsPremSz.trans hnp1)
      (hsArgSz.trans hna0) hprem0Arg hprem0LtS hprem0NeNone htop2Lt hprem0LtF himpOk
      (by fperm hmSt3)
  -- 10. Branch 5: Generic Rule Step (`opc ∉ {1, 2, 3, 4}`)
  · rcases nonctrl_step_props hstepOp hopcNat hnPremEq hnArgEq hpos4 hnextLe
      hnot1 hnot2 hnot3 hnot4 with ⟨hnotCtrl, hnextPosNat⟩
    fsteps_straight
    refine wp_store_array_u32 factBase stepIdx.toNat hstepLtFact hmFactFront
      (u32_idx_addr factBase stepIdx) fun m' hmFact' => ?_
    fsteps_straight
    exact finish_one_step_factOnly hwl hQ hinvOrig hstepLt hstepLtFact hconclLt hconclNeNone
      hconclW hdrop hnextPosNat hnextPosEnc hwalkNext
      (validateCertStepsLoop_nonctrl hstepOp hnotCtrl hflagsZero hsFrame
        hconclLtAll hconclBool hpremsOkB)
      (rawOneStepTransition_nonctrl (Array.getElem?_eq_getElem hstepLtA) hstepLtFact hconclNeNone
        hconclW hstepOp hnotCtrl hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB) hmFact'

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
