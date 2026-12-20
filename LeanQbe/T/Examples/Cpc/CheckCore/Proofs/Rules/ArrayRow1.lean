/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# FrameCalc WP Proofs: Theory of Arrays ROW1 & Clause Justification
  (`Cpc.CheckCore.Proofs.Rules.ArrayRow1`)

Proves `<= std3` (`set_option framecalc.check true`) FrameCalc WP soundness for the first 6
functions of `Cpc.CheckCore.Src.RulesArray`:
1. `cpc_arr_or_has_lit_wp` (`cpcArrOrHasLitSpec`)
2. `cpc_arr_justify_eq_wp` (`cpcArrJustifyEqSpec`)
3. `cpc_arr_eq_or_just_wp` (`cpcArrEqOrJustSpec`)
4. `cpc_arr_find_pos_eq_wp` (`cpcArrFindPosEqSpec`)
5. `cpc_arr_verify_row1_dir_wp` (`cpcArrVerifyRow1DirSpec`)
6. `cpc_arr_check_row1_wp` (`cpcArrCheckRow1Spec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, Framing, Record-Load, Loop, & Call WP Helpers -/

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)

private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one

private theorem bv64_sub1_lt {b : Val i64} (h : 0 < b.toNat) :
    (b - (1 : Val i64)).toNat < b.toNat :=
  cpc_bv64_sub1_toNat h ▸ Nat.sub_lt h Nat.zero_lt_one

private theorem sep_assoc4_r {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by
  rwa [sep_assoc] at h

private theorem sep_mid4_front {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ (C ⋆ D))) m := by
  rw [sep_comm A B, sep_assoc, sep_assoc] at h; exact h

private theorem arr_op_ar_of_eq {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (opC : UInt16) (arC : ArityCode)
    (hEq : raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536)) :
    nr.ar = arC ∧ nr.op = opC :=
  ((cpc_raw_op_ar_decode hop har).1 opC arC).mp hEq

private theorem if_bool_eq_one64 {b : Bool} (h : (if b then 1#64 else 0#64) = 1#64) :
    b = true := by
  cases b
  · cases h
  · rfl

private theorem inl2_children_lt {wfMode : WfMode} {d : DagView} {nr : NodeRec} {nid : Nat}
    (h : (nr.op = NodeOp.dtTester.toUInt16 ∧ wfMode = .fullDtQuant ∧
          nr.a0.toNat < d.nSyms ∧ nr.a1.toNat < nid) ∨
         (nr.op ≠ NodeOp.dtTester.toUInt16 ∧ nr.a0.toNat < nid ∧ nr.a1.toNat < nid))
    (hne : nr.op ≠ NodeOp.dtTester.toUInt16) :
    nr.a0.toNat < nid ∧ nr.a1.toNat < nid :=
  h.elim (fun ⟨hdt, _⟩ => absurd hdt hne) fun ⟨_, h0, h1⟩ => ⟨h0, h1⟩

private theorem pool_children_lt {wfMode : WfMode} {d : DagView} {nr : NodeRec} {nid : Nat}
    (h : (nr.op = NodeOp.dtUpdater.toUInt16 ∧ wfMode = .fullDtQuant ∧ nr.a1.toNat = 3 ∧
          ∀ (h0 : nr.a0.toNat < (d.poolForNode nid).size)
            (h1 : nr.a0.toNat + 1 < (d.poolForNode nid).size)
            (h2 : nr.a0.toNat + 2 < (d.poolForNode nid).size),
            ((d.poolForNode nid)[nr.a0.toNat]'h0).toNat < d.nSyms ∧
            ((d.poolForNode nid)[nr.a0.toNat + 1]'h1).toNat < nid ∧
            ((d.poolForNode nid)[nr.a0.toNat + 2]'h2).toNat < nid) ∨
         (nr.op ≠ NodeOp.dtUpdater.toUInt16 ∧ 2 ≤ nr.a1.toNat ∧
          ∀ j (_hj : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode nid).size),
            ((d.poolForNode nid)[nr.a0.toNat + j]'h).toNat < nid))
    (hne : nr.op ≠ NodeOp.dtUpdater.toUInt16) :
    ∀ j (_hj : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode nid).size),
      ((d.poolForNode nid)[nr.a0.toNat + j]'h).toNat < nid :=
  h.elim (fun ⟨hdt, _⟩ => absurd hdt hne) fun ⟨_, _, hc⟩ => hc

private theorem pool_idx_lt {a0 k n sz : Nat} (hk : k < n) (hp : a0 + n ≤ sz) :
    a0 + k < sz :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a0) hp

private theorem store_a1_eq3 {a1 : UInt32} (h : a1.toBitVec = 3#32) : a1.toNat = 3 :=
  UInt32.toNat_toBitVec a1 ▸ congrArg BitVec.toNat h

private theorem totn_lt {t tot : BitVec 32} {p : Prob} {c : Cert}
    (h : t.toNat < tot.toNat) (htot : tot.toNat = (⟨p, c⟩ : DagView).nNodes) :
    t.toNat < p.nodes.size + c.nodesX.size := by
  rw [htot] at h; exact h

private theorem dag_nNodes_eq_hdr {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) :
    p.nodes.size + c.nodesX.size = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
  have hinv := rawDagCtx_inv hctx
  rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]

section WpHelpers

variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
  {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
  {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}

private theorem wp_loop_same1 {t1 : Ty}
    {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (μ : Val t1 → Nat) (Inv : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1),
      (∀ y, μ y < μ x → Inv y → J (y, ()) m) → Inv x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, Inv x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_loop_vars1 μ (fun x ml => ml = m ∧ Inv x)
    (fun J x _ ih ⟨hm, hi⟩ => hm ▸ hbody J x (fun y hlt hi' => ih y m hlt ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x hi => hJ x m ⟨rfl, hi⟩)

private theorem wp_loop_same2 {t1 t2 : Ty}
    {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Nat) (Inv : Val t1 → Val t2 → Prop)
    (hbody : ∀ (J : Cont [t1, t2]) (x1 : Val t1) (x2 : Val t2),
      (∀ y1 y2, μ y1 y2 < μ x1 x2 → Inv y1 y2 → J (y1, y2, ()) m) → Inv x1 x2 →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, ())) m)
    (hentry : ∀ (J : Cont [t1, t2]),
      (∀ x1 x2, Inv x1 x2 → J (x1, x2, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_loop_vars2 μ (fun x1 x2 ml => ml = m ∧ Inv x1 x2)
    (fun J x1 x2 _ ih ⟨hm, hi⟩ =>
      hm ▸ hbody J x1 x2 (fun y1 y2 hlt hi' => ih y1 y2 m hlt ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 x2 hi => hJ x1 x2 m ⟨rfl, hi⟩)

private theorem wp_ld_nr_sort_id {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 12#64)
    (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk

private theorem wp_nr_ld_a1 {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_ld_nr_a1 hm rfl hk)

private theorem wp_nr_ld_opar {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_ld_nr_opar hm rfl hk)

private theorem wp_nr_ld_sort_id {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_ld_nr_sort_id hm rfl hk)

private theorem wp_st_ld_cert {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.cert_ptr) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_load_state_u64 16 hm rfl (by decide) st.slice_cert_ptr hk)

private theorem wp_st_ld_totn {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.total_nodes) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p =>
      .load i32 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_load_state_u32 108 hm rfl (by decide) st.slice_total_nodes hk)

private theorem wp_st_ld_in0_cert {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.in0_ptr st.cert_ptr) m) :
    wp Γ Q X (.load i64 (.var workPtr) fun p0 =>
      .let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun a =>
      .load i64 (.var a.1) fun p1 => k p0 p1) m :=
  wp_load_state_0 hm rfl (wp_st_ld_cert hm hk)

private theorem wp_call_lit_eq
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec) {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aTid aT1 aT2 aDis : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haTid : aTid.val.toNat = nid)
    (hk : wp Γ Q X (k (if subLitJustifiesEqB ⟨p, c⟩ nid
        (UInt32.ofBitVec aT1.val) (UInt32.ofBitVec aT2.val) (aDis.val != 0#32)
      then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
      "cpc_lit_justifies_eq" (aIn0, aCert, aTid, aT1, aT2, aDis, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hLitEq
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, haTid ▸ hnid, hm, ?_⟩
  rw [haTid]; exact hk

private theorem wp_call_arr_justify_eq
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec)
    {aWork aStep : Arg Val i64} {aT1 aT2 aDis : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (haW : aWork.val = workPtr) (haS : aStep.val = stepPtr)
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → DagArrJustifiesEq ⟨p, c⟩ premTerms s.header.concl
        (UInt32.ofBitVec aT1.val) (UInt32.ofBitVec aT2.val) (aDis.val != 0#32)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32]) (bs := [i64]) "cpc_arr_justify_eq"
      (aWork, aStep, aT1, aT2, aDis, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haS]; apply hJust
  exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hk⟩

private theorem wp_call_arr_eq_or_just
    (hEqOrJ : Γ.Has "cpc_arr_eq_or_just" cpcArrEqOrJustSpec)
    {aWork aStep : Arg Val i64} {aT1 aT2 : Arg Val i32} {u1 u2 : TermId}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (haW : aWork.val = workPtr) (haS : aStep.val = stepPtr)
    (ht1 : aT1.val = u1.toBitVec) (ht2 : aT2.val = u2.toBitVec)
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → DagArrEqOrJust ⟨p, c⟩ premTerms s.header.concl u1 u2) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_arr_eq_or_just"
      (aWork, aStep, aT1, aT2, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haS, ht1, ht2]; apply hEqOrJ
  exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hk⟩

private theorem wp_call_arr_eq_or_just_jnz
    (hEqOrJ : Γ.Has "cpc_arr_eq_or_just" cpcArrEqOrJustSpec)
    {aWork aStep : Arg Val i64} {aT1 aT2 : Arg Val i32} {u1 u2 : TermId}
    {cont : Expr Val Cont rs} {J : Cont []}
    (haW : aWork.val = workPtr) (haS : aStep.val = stepPtr)
    (ht1 : aT1.val = u1.toBitVec) (ht2 : aT2.val = u2.toBitVec)
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hJ : J () m)
    (hk : DagArrEqOrJust ⟨p, c⟩ premTerms s.header.concl u1 u2 → wp Γ Q X cont m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_arr_eq_or_just"
      (aWork, aStep, aT1, aT2, ()) fun r =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, .imm 1, ())⟩ fun b =>
      .jnz (.var b.1) cont (.jump J ())) m := by
  refine wp_call_arr_eq_or_just hEqOrJ haW haS ht1 ht2 hstepPtr hact hm fun _ _ hrOk => ?_
  fsteps_straight; fguard_split h1 _
  · exact hk (hrOk h1)
  · fsteps_straight; exact hJ

private theorem wp_rd_pool_a0_0
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {addr : BitVec 64}
    {R Rnode : Mem 64 → Prop} {nid : Nat} {raw : CpcNodeRec} {nr : NodeRec}
    {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hmNode : (bytes addr raw.toBytes ⋆ Rnode) m) (ha0 : raw.a0 = nr.a0.toBitVec)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hidx : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nr.a0.toNat]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.load i32 (.var addr) fun a0 =>
      .let_ ⟨.zext 32 64, (.var a0, ())⟩ fun z =>
      .call (as := [i64, i64]) "cpc_rd_u32" (aBase, .var z.1, ()) k) m :=
  wp_ld_nr_a0 hmNode rfl <| FC.Head.head_wp_zext rfl (by decide) <|
    wp_call_rd_pool_at hRd32 hctx hm hbase
      (by dsimp only [Arg.val]; rw [ha0, bv32_setWidth64_toNat, UInt32.toNat_toBitVec]) hidx hk

private theorem wp_rd_pool_a0_c
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {addr : BitVec 64}
    {R Rnode : Mem 64 → Prop} {nid : Nat} (off : Nat) {raw : CpcNodeRec} {nr : NodeRec}
    {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hmNode : (bytes addr raw.toBytes ⋆ Rnode) m) (ha0 : raw.a0 = nr.a0.toBitVec)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hoff : off < 2 ^ 32)
    (hidx : nr.a0.toNat + off < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nr.a0.toNat + off]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.load i32 (.var addr) fun a0 =>
      .let_ ⟨.zext 32 64, (.var a0, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var z.1, .imm (off : Int), ())⟩ fun idx =>
      .call (as := [i64, i64]) "cpc_rd_u32" (aBase, .var idx.1, ()) k) m :=
  wp_ld_nr_a0 hmNode rfl <| FC.Head.head_wp_zext rfl (by decide) <| FC.Head.head_wp_add rfl rfl <|
    wp_call_rd_pool_at hRd32 hctx hm hbase (by
      dsimp only [Arg.val]; rw [ha0]
      change (BitVec.setWidth 64 nr.a0.toBitVec + BitVec.ofNat 64 off).toNat = _
      rw [cpc_bv64_sw_add_c_toNat _ hoff, UInt32.toNat_toBitVec]) hidx hk

end WpHelpers

/-! ## 2. `cpc_arr_or_has_lit`, `cpc_arr_justify_eq`, `cpc_arr_eq_or_just`, `cpc_arr_find_pos_eq` -/

public theorem cpc_arr_or_has_lit_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec) :
    ∀ xs m Q X, cpcArrOrHasLitSpec xs m Q X →
      Func.wp Γ cpc_arr_or_has_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, cur0, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hcur0Lt, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  let Plit (ct : Nat) : Prop :=
    subLitJustifiesEqB d ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (isDiseq != 0#32) = true
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  dsimp only [Func.wp, cpc_arr_or_has_lit_body]
  refine wp_loop_same2 (fun _ budget => budget.toNat)
    (fun cur _ => cur.toNat < p.nodes.size + c.nodesX.size ∧
      (DagOrHasDisjunct d Plit cur.toNat → DagOrHasDisjunct d Plit cur0.toNat))
    (fun _ cur budget ih ⟨hcurLt, hcont⟩ => ?_)
    (fun _ hJ => by fsteps_straight; exact hJ cur0 1024#64 ⟨hcur0Lt, id⟩)
  fsteps_straight
  fguard_split hbudPos _; rotate_left; { fsteps_straight; exact herr0 }
  fsteps_straight
  refine wp_call_lit_eq hLitEq hctx hm rfl rfl hcurLt rfl ?_
  fsteps_straight
  fguard_split hlit1 _
  · fsteps_straight
    exact hQ 1#64 (Or.inr rfl) fun _ =>
      hcont (DagOrHasDisjunct.here (by rw [hdNodes]; exact hcurLt) (if_bool_eq_one64 hlit1))
  · refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hcurLt rfl fun nr _ hnr hmNode => ?_
    have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
    rcases cpc_raw_op_ar_decode hopLo hopHi with ⟨_, hopIff, harIff⟩
    refine wp_nr_ld_opar hmNode ?_; fsteps_straight
    refine wp_nr_ld_opar hmNode ?_; fsteps_straight
    fguard_ok herr0 => hopOrEq
    have hopOr : nr.op = NodeOp.or.toUInt16 := (hopIff NodeOp.or.toUInt16).mp hopOrEq
    fguard_split har2Eq _
    · have har2 : nr.ar = .inline2 := (harIff .inline2).mp har2Eq
      have ⟨ha0Lt, ha1Lt⟩ := inl2_children_lt (hInl2B har2) (by rw [hopOr]; decide)
      refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
      refine wp_call_lit_eq hLitEq hctx hm rfl rfl (Nat.lt_trans ha0Lt hcurLt)
        (UInt32.toNat_toBitVec _) ?_
      fsteps_straight
      fguard_split hl0Eq _
      · fsteps_straight
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          hcont (.inline2Left (by rw [hdNodes]; exact hcurLt) hnr hopOr har2
            (by rw [hdNodes]; exact Nat.lt_trans ha0Lt hcurLt) (if_bool_eq_one64 hl0Eq))
      · refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
        exact ih nr.a1.toBitVec (budget - (1 : Val i64)) (bv64_sub1_lt hbudPos)
          ⟨UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hcurLt, fun h =>
            hcont (.inline2Right (by rw [hdNodes]; exact hcurLt) hnr hopOr har2
              (UInt32.toNat_toBitVec nr.a1 ▸ h))⟩
    · fsteps_straight
      fguard_split har3Eq _; rotate_left; { fsteps_straight; exact herr0 }
      have har3 : nr.ar = .pooled := (harIff .pooled).mp har3Eq
      rcases hPoolB har3 with ⟨hpoolSz, hpoolCh⟩
      have hchildLt := pool_children_lt hpoolCh (by rw [hopOr]; decide)
      refine wp_call_pool_base_ctx hPoolBase cur.toNat hctx hm rfl rfl rfl ?_
      fsteps_straight
      refine wp_loop_same1 (fun k => nr.a1.toNat - k.toNat)
        (fun k => k.toNat ≤ nr.a1.toNat)
        (fun _ k ihK _ => ?_)
        (fun _ hJk => by fsteps_straight; exact hJk 0#32 (Nat.zero_le _))
      refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
      fguard_split hkLt' _; rotate_left; { fsteps_straight; exact herr0 }
      have hkLt : k.toNat < nr.a1.toNat := UInt32.toNat_toBitVec nr.a1 ▸ hkLt'
      dsimp only [d] at hpoolSz ⊢
      have hidxLt : nr.a0.toNat + k.toNat <
          ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := pool_idx_lt hkLt hpoolSz
      refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]; fsteps_straight
      refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := nr.a0.toNat + k.toNat)
        (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add_toNat, UInt32.toNat_toBitVec]) hidxLt ?_
      let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
      have hlkLt : lk.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hchildLt k.toNat hkLt hidxLt) hcurLt
      refine wp_call_lit_eq hLitEq hctx hm rfl rfl hlkLt (UInt32.toNat_toBitVec _) ?_
      fsteps_straight
      fguard_split hlkEq _
      · fsteps_straight
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          hcont (.pooled (lk := lk) (by rw [hdNodes]; exact hcurLt) hnr hopOr har3 hkLt
            (Array.getElem?_eq_getElem hidxLt) (by rw [hdNodes]; exact hlkLt)
            (if_bool_eq_one64 hlkEq))
      · fsteps_straight
        have hkSucc := cpc_bv32_succ_val_toNat
          (Nat.lt_of_le_of_lt hkLt (UInt32.toNat_toBitVec nr.a1 ▸ nr.a1.toBitVec.isLt))
        exact ihK (k + (1 : Val i32)) (hkSucc ▸ sub_succ_lt hkLt) (hkSucc ▸ hkLt)

public theorem cpc_arr_justify_eq_wp (Γ : Env)
    (hJustify : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec)
    (hOrLit : Γ.Has "cpc_arr_or_has_lit" cpcArrOrHasLitSpec) :
    ∀ xs m Q X, cpcArrJustifyEqSpec xs m Q X →
      Func.wp Γ cpc_arr_justify_eq_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_arr_justify_eq_body]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJustify
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hact, hm, fun _ _ hr0Ok => ?_⟩
  fsteps_straight
  fguard_split hr0Eq _
  · fsteps_straight; exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inl (hr0Ok hr0Eq))
  · rcases rawStepRuleActiveCtx_unpack hact with
      ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, _, _, _, _,
       _, hshEnd, _, hhdrMatch, _, _, _, _⟩
    have hctx := hact.1
    have hconclSz : s.header.concl.toNat < p.nodes.size + c.nodesX.size :=
      dag_nNodes_eq_hdr hctx ▸ hact.2.2.2.2.2.2.2.2.2.2.2.2.1
    let stepOff := c.header.layout.stepOff
    let sh := stepHdrAt cert (stepOff + 4 * pos)
    have hshConcl : sh.concl = s.header.concl.toBitVec := by
      rw [(stepHdr_fields_of_toWire hhdrMatch).2.2.2.1]
    have hmIC := sep_assoc4_r hm
    have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd
      (len_le64 hcertFit) (sep_mid4_front hm)
    rw [← hstepPtr] at hmSh0
    obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm
    refine wp_st_ld_in0_cert hmSt ?_; fsteps_straight
    refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (_ + ·) rfl)
      (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
    rw [hstIn0, hstCert, hshConcl]
    refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hconclSz (UInt32.toNat_toBitVec _)
      fun cnr _ hcnr hmNode => ?_
    have hnbC := nodeRec_bounds_of_rawDagCtx hctx (by unfold DagView.nNodes; exact hconclSz) hcnr
    rcases hnbC with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, _⟩
    refine wp_nr_ld_opar hmNode ?_; fsteps_straight
    fguard_ok herr0 => himpEq
    rcases arr_op_ar_of_eq hopLo hopHi NodeOp.implies.toUInt16 .inline2 himpEq with
      ⟨harImp, hopImp⟩
    have ⟨ha0Lt, ha1Lt⟩ := inl2_children_lt (hInl2B harImp) (by rw [hopImp]; decide)
    refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
    refine wp_call_lit_eq hLitEq hctx hmIC rfl rfl (Nat.lt_trans ha0Lt hconclSz)
      (UInt32.toNat_toBitVec _) ?_
    fsteps_straight
    fguard_split hhyp1 _
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) fun _ =>
        Or.inr ⟨cnr, hcnr, harImp, hopImp, Or.inl (if_bool_eq_one64 hhyp1)⟩
    · refine wp_join_same (ts := [i32])
        (fun xs => (xs.1 != 0#32) = !(isDiseq != 0#32))
        (fun _ ⟨wantC, ⟨⟩⟩ hwantB => ?_)
        (fun _ hJWant => by
          fsteps_straight
          fguard_split hd0 hdNe0
          · fsteps_straight; exact hJWant (1#32, ()) (by rw [hd0]; rfl)
          · fsteps_straight; exact hJWant (0#32, ()) (by rw [bne_iff_ne.mpr hdNe0]; rfl))
      refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOrLit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hconclSz, hmIC, fun r hr01 hrOk => ?_⟩
      fsteps_straight
      refine hQ r hr01 fun h1 => Or.inr ⟨cnr, hcnr, harImp, hopImp, Or.inr ?_⟩
      have hOr := hrOk h1; rw [hwantB, UInt32.toNat_toBitVec] at hOr; exact hOr

public theorem cpc_arr_eq_or_just_wp (Γ : Env)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec) :
    ∀ xs m Q X, cpcArrEqOrJustSpec xs m Q X →
      Func.wp Γ cpc_arr_eq_or_just_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  dsimp only [Func.wp, cpc_arr_eq_or_just_body]
  fsteps_straight
  fguard_split heq _
  · fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inl (congrArg UInt32.ofBitVec heq))
  · exact wp_call_arr_justify_eq hJust rfl rfl hstepPtr hact hm fun r hr01 hrOk => by
      fsteps_straight; exact hQ r hr01 fun h1 => Or.inr (hrOk h1)

public theorem cpc_arr_find_pos_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcArrFindPosEqSpec xs m Q X →
      Func.wp Γ cpc_arr_find_pos_eq_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hconclLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  dsimp only [Func.wp, cpc_arr_find_pos_eq_body]
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconclLt rfl
    fun cnr _ hcnr hmNode0 => ?_
  have hnbC := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hconclLt) hcnr
  rcases hnbC with ⟨_, _, _, _, _, ha1EqC, _, hopLoC, hopHiC, _, _, _, hInl2BC, _⟩
  refine wp_join_same (ts := [i32])
    (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size)
    (fun _ ⟨cur0, ⟨⟩⟩ hcur0Lt => ?_)
    (fun _ hJCur0 => by
      refine wp_nr_ld_opar hmNode0 ?_; fsteps_straight
      fguard_split himpEq _; rotate_left; { fsteps_straight; exact hJCur0 (concl, ()) hconclLt }
      rcases arr_op_ar_of_eq hopLoC hopHiC NodeOp.implies.toUInt16 .inline2 himpEq with
        ⟨harImp, hopImp⟩
      have ⟨_, ha1Lt⟩ := inl2_children_lt (hInl2BC harImp) (by rw [hopImp]; decide)
      refine wp_nr_ld_a1 hmNode0 ?_; rw [ha1EqC]; fsteps_straight
      exact hJCur0 (cnr.a1.toBitVec, ())
        (UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hconclLt))
  fsteps_straight
  refine wp_loop_same2 (fun _ budget => budget.toNat)
    (fun cur _ => cur.toNat < p.nodes.size + c.nodesX.size)
    (fun _ cur budget ih hcurLt => ?_)
    (fun _ hJ => by fsteps_straight; exact hJ cur0 1024#64 hcur0Lt)
  fsteps_straight
  fguard_split hbudPos _; rotate_left; { fsteps_straight; exact hQ _ }
  fsteps_straight
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hcurLt rfl fun nr _ hnr hmNode => ?_
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
  rcases cpc_raw_op_ar_decode hopLo hopHi with ⟨_, hopIff, harIff⟩
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight
  fguard_ok (hQ _)
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight
  fguard_ok (hQ _) => hopOrEq
  have hopOr : nr.op = NodeOp.or.toUInt16 := (hopIff NodeOp.or.toUInt16).mp hopOrEq
  fguard_split har2Eq _
  · have har2 : nr.ar = .inline2 := (harIff .inline2).mp har2Eq
    have ⟨ha0Lt, ha1Lt⟩ := inl2_children_lt (hInl2B har2) (by rw [hopOr]; decide)
    refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := nr.a0.toNat)
      (Nat.lt_trans ha0Lt hcurLt) (UInt32.toNat_toBitVec _) fun _ _ _ hmNodeL => ?_
    refine wp_nr_ld_opar hmNodeL ?_; fsteps_straight
    fguard_ok (hQ _)
    refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
    exact ih nr.a1.toBitVec (budget - (1 : Val i64)) (bv64_sub1_lt hbudPos)
      (UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hcurLt)
  · fsteps_straight
    fguard_split har3Eq _; rotate_left; { fsteps_straight; exact hQ _ }
    have har3 : nr.ar = .pooled := (harIff .pooled).mp har3Eq
    rcases hPoolB har3 with ⟨hpoolSz, hpoolCh⟩
    have hchildLt := pool_children_lt hpoolCh (by rw [hopOr]; decide)
    refine wp_call_pool_base_ctx hPoolBase cur.toNat hctx hm rfl rfl rfl ?_
    fsteps_straight
    refine wp_loop_same1 (fun k => nr.a1.toNat - k.toNat)
      (fun k => k.toNat ≤ nr.a1.toNat)
      (fun _ k ihK _ => ?_)
      (fun _ hJk => by fsteps_straight; exact hJk 0#32 (Nat.zero_le _))
    refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
    fguard_split hkLt' _; rotate_left; { fsteps_straight; exact hQ _ }
    have hkLt : k.toNat < nr.a1.toNat := UInt32.toNat_toBitVec nr.a1 ▸ hkLt'
    dsimp only [d] at hpoolSz ⊢
    have hidxLt : nr.a0.toNat + k.toNat <
        ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := pool_idx_lt hkLt hpoolSz
    refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]; fsteps_straight
    refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := nr.a0.toNat + k.toNat)
      (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add_toNat, UInt32.toNat_toBitVec]) hidxLt ?_
    let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
    have hlkLt : lk.toNat < p.nodes.size + c.nodesX.size :=
      Nat.lt_trans (hchildLt k.toNat hkLt hidxLt) hcurLt
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlkLt (UInt32.toNat_toBitVec _)
      fun _ _ _ hmNodeK => ?_
    refine wp_nr_ld_opar hmNodeK ?_; fsteps_straight
    fguard_ok (hQ _)
    fsteps_straight
    have hkSucc := cpc_bv32_succ_val_toNat
      (Nat.lt_of_le_of_lt hkLt (UInt32.toNat_toBitVec nr.a1 ▸ nr.a1.toBitVec.isLt))
    exact ihK (k + (1 : Val i32)) (hkSucc ▸ sub_succ_lt hkLt) (hkSucc ▸ hkLt)

/-! ## 3. `cpc_arr_verify_row1_dir` & `cpc_arr_check_row1` (`0x00B2`) -/

public theorem cpc_arr_verify_row1_dir_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec)
    (hEqOrJ : Γ.Has "cpc_arr_eq_or_just" cpcArrEqOrJustSpec) :
    ∀ xs m Q X, cpcArrVerifyRow1DirSpec xs m Q X →
      Func.wp Γ cpc_arr_verify_row1_dir_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, _, _, _, _, _, _, hstIn0, hstCert, _, _, _, hstTotN, _, _, _, _, _, _, _, _, _⟩
  have hctx := hact.1
  obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm
  have hmIC := sep_assoc4_r hm
  dsimp only [Func.wp, cpc_arr_verify_row1_dir_body]
  refine wp_st_ld_totn hmSt ?_; fsteps_straight
  fguard_ok herr0 => ht1GeN
  have ht1Lt : t1.toNat < p.nodes.size + c.nodesX.size := totn_lt ht1GeN hstTotN
  refine wp_st_ld_totn hmSt ?_; fsteps_straight
  fguard_ok herr0 => ht2GeN
  have ht2Lt : t2.toNat < p.nodes.size + c.nodesX.size := totn_lt ht2GeN hstTotN
  refine wp_call_arr_justify_eq hJust rfl rfl hstepPtr hact hm fun _ hrJ01 hrJOk => ?_
  fsteps_straight
  fguard_ok herr0 => hrJNe
  have hNeJ : DagArrJustifiesEq d premTerms s.header.concl
      (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) true := hrJOk (hrJ01.resolve_left hrJNe)
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl ht1Lt rfl
    fun nr1 _ hnr1 hmNode1 => ?_
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl ht2Lt rfl
    fun nr2 _ hnr2 hmNode2 => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact ht1Lt) hnr1 with
    ⟨_, _, _, _, ha0Eq1, ha1Eq1, hsidEq1, hopLo1, hopHi1, _, _, _, hInl2B1, hPoolB1, _⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact ht2Lt) hnr2 with
    ⟨_, _, _, _, ha0Eq2, ha1Eq2, hsidEq2, hopLo2, hopHi2, _, _, _, hInl2B2, hPoolB2, _⟩
  refine wp_nr_ld_opar hmNode1 ?_; refine wp_nr_ld_opar hmNode2 ?_
  refine wp_nr_ld_sort_id hmNode1 ?_; refine wp_nr_ld_sort_id hmNode2 ?_
  rw [hsidEq1, hsidEq2]
  refine wp_join0_same_unit (fun _ => ?_) (fun _ hJAfterSel => ?_)
  · refine wp_join0_same_unit (fun _ => ?_) (fun _ hJAfterCst => ?_)
    · refine wp_join0_same_unit (fun _ => by fsteps_straight; exact herr0) (fun _ hJEnd => ?_)
      -- Case 3: `store` congruence
      fsteps_straight
      fguard_split hst1 _; rotate_left; { fsteps_straight; exact hJEnd }
      fguard_split hst2 _; rotate_left; { fsteps_straight; exact hJEnd }
      fguard_split hsid _; rotate_left; { fsteps_straight; exact hJEnd }
      rcases arr_op_ar_of_eq hopLo1 hopHi1 NodeOp.arrayStore.toUInt16 .pooled hst1 with
        ⟨harSt1, hopSt1⟩
      rcases arr_op_ar_of_eq hopLo2 hopHi2 NodeOp.arrayStore.toUInt16 .pooled hst2 with
        ⟨harSt2, hopSt2⟩
      have hsidEq : nr1.sortId = nr2.sortId := UInt32.toBitVec_inj.mp hsid
      refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hJEnd) (fun _ hJSt3 => ?_)
      refine wp_nr_ld_a1 hmNode1 ?_; rw [ha1Eq1]; fsteps_straight
      fguard_split ha13_1 _; rotate_left; { fsteps_straight; exact hJSt3 }
      refine wp_nr_ld_a1 hmNode2 ?_; rw [ha1Eq2]; fsteps_straight
      fguard_split ha13_2 _; rotate_left; { fsteps_straight; exact hJSt3 }
      have ha3_1 := store_a1_eq3 ha13_1
      have ha3_2 := store_a1_eq3 ha13_2
      have hpSz1 : nr1.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode t1.toNat).size :=
        ha3_1 ▸ (hPoolB1 harSt1).1
      have hpSz2 : nr2.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode t2.toNat).size :=
        ha3_2 ▸ (hPoolB2 harSt2).1
      have h10 := Nat.add_zero nr1.a0.toNat ▸ pool_idx_lt (by decide : 0 < 3) hpSz1
      have h11 := pool_idx_lt (by decide : 1 < 3) hpSz1
      have h12 := pool_idx_lt (by decide : 2 < 3) hpSz1
      have h20 := Nat.add_zero nr2.a0.toNat ▸ pool_idx_lt (by decide : 0 < 3) hpSz2
      have h21 := pool_idx_lt (by decide : 1 < 3) hpSz2
      have h22 := pool_idx_lt (by decide : 2 < 3) hpSz2
      refine wp_call_pool_base_ctx hPoolBase t1.toNat hctx hmIC rfl rfl rfl ?_
      refine wp_call_pool_base_ctx hPoolBase t2.toNat hctx hmIC rfl rfl rfl ?_
      refine wp_rd_pool_a0_0 hRd32 hctx hmIC hmNode1 ha0Eq1 rfl h10 ?_
      refine wp_rd_pool_a0_c hRd32 1 hctx hmIC hmNode1 ha0Eq1 rfl (by decide) h11 ?_
      refine wp_rd_pool_a0_c hRd32 2 hctx hmIC hmNode1 ha0Eq1 rfl (by decide) h12 ?_
      refine wp_rd_pool_a0_0 hRd32 hctx hmIC hmNode2 ha0Eq2 rfl h20 ?_
      refine wp_rd_pool_a0_c hRd32 1 hctx hmIC hmNode2 ha0Eq2 rfl (by decide) h21 ?_
      refine wp_rd_pool_a0_c hRd32 2 hctx hmIC hmNode2 ha0Eq2 rfl (by decide) h22 ?_
      let b1 := ((⟨p, c⟩ : DagView).poolForNode t1.toNat)[nr1.a0.toNat]'h10
      let i1 := ((⟨p, c⟩ : DagView).poolForNode t1.toNat)[nr1.a0.toNat + 1]'h11
      let v1 := ((⟨p, c⟩ : DagView).poolForNode t1.toNat)[nr1.a0.toNat + 2]'h12
      let b2 := ((⟨p, c⟩ : DagView).poolForNode t2.toNat)[nr2.a0.toNat]'h20
      let i2 := ((⟨p, c⟩ : DagView).poolForNode t2.toNat)[nr2.a0.toNat + 1]'h21
      let v2 := ((⟨p, c⟩ : DagView).poolForNode t2.toNat)[nr2.a0.toNat + 2]'h22
      refine wp_call_arr_eq_or_just_jnz hEqOrJ rfl rfl rfl rfl hstepPtr hact hm hJSt3 fun hbJ => ?_
      refine wp_call_arr_eq_or_just_jnz hEqOrJ rfl rfl rfl rfl hstepPtr hact hm hJSt3 fun hiJ => ?_
      refine wp_call_arr_eq_or_just_jnz hEqOrJ rfl rfl rfl rfl hstepPtr hact hm hJSt3 fun hvJ => ?_
      fsteps_straight
      exact hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
        by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inr (Or.inr (Or.inr
          ⟨b1, i1, v1, b2, i2, v2, nr1, nr2,
           ⟨nr1, by rw [hdNodes]; exact ht1Lt, hnr1, harSt1, hopSt1, ha3_1,
            Array.getElem?_eq_getElem h10, Array.getElem?_eq_getElem h11,
            Array.getElem?_eq_getElem h12⟩,
           ⟨nr2, by rw [hdNodes]; exact ht2Lt, hnr2, harSt2, hopSt2, ha3_2,
            Array.getElem?_eq_getElem h20, Array.getElem?_eq_getElem h21,
            Array.getElem?_eq_getElem h22⟩,
           hnr1, hnr2, hsidEq, hbJ, hiJ, hvJ⟩)))⟩
    · -- Case 2: `constArray` congruence
      fsteps_straight
      fguard_split hcst1 _; rotate_left; { fsteps_straight; exact hJAfterCst }
      fguard_split hcst2 _; rotate_left; { fsteps_straight; exact hJAfterCst }
      fguard_split hsid _; rotate_left; { fsteps_straight; exact hJAfterCst }
      rcases arr_op_ar_of_eq hopLo1 hopHi1 NodeOp.arrayConst.toUInt16 .inline1 hcst1 with
        ⟨harC1, hopC1⟩
      rcases arr_op_ar_of_eq hopLo2 hopHi2 NodeOp.arrayConst.toUInt16 .inline1 hcst2 with
        ⟨harC2, hopC2⟩
      have hsidEq : nr1.sortId = nr2.sortId := UInt32.toBitVec_inj.mp hsid
      refine wp_ld_nr_a0 hmNode1 rfl ?_; rw [ha0Eq1]
      refine wp_ld_nr_a0 hmNode2 rfl ?_; rw [ha0Eq2]
      refine wp_call_arr_eq_or_just hEqOrJ rfl rfl rfl rfl hstepPtr hact hm fun rv hrv01 hrvOk => ?_
      fsteps_straight
      exact hQ rv hrv01 fun h1 => ⟨by rw [hdNodes]; exact ht1Lt,
        by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨nr1.a0, nr2.a0, nr1, nr2,
           ⟨nr1, by rw [hdNodes]; exact ht1Lt, hnr1, harC1, hopC1, rfl⟩,
           ⟨nr2, by rw [hdNodes]; exact ht2Lt, hnr2, harC2, hopC2, rfl⟩,
           hnr1, hnr2, hsidEq, hrvOk h1⟩)))⟩
  · -- Case 1: `select(arr1, idx1)` — ROW1 / constArray collapse / select congruence
    fsteps_straight
    fguard_split hsel1Eq _; rotate_left; { fsteps_straight; exact hJAfterSel }
    rcases arr_op_ar_of_eq hopLo1 hopHi1 NodeOp.arraySelect.toUInt16 .inline2 hsel1Eq with
      ⟨harSel1, hopSel1⟩
    have ⟨harr1Lt, _⟩ := inl2_children_lt (hInl2B1 harSel1) (by rw [hopSel1]; decide)
    have hsel1 : DagIsSelectNode d (UInt32.ofBitVec t1) nr1.a0 nr1.a1 :=
      ⟨nr1, by rw [hdNodes]; exact ht1Lt, hnr1, harSel1, hopSel1, rfl, rfl⟩
    have harr1Sz : nr1.a0.toNat < p.nodes.size + c.nodesX.size := Nat.lt_trans harr1Lt ht1Lt
    refine wp_ld_nr_a0 hmNode1 rfl ?_; rw [ha0Eq1]
    refine wp_nr_ld_a1 hmNode1 ?_; rw [ha1Eq1]
    refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := nr1.a0.toNat) harr1Sz
      (UInt32.toNat_toBitVec _) fun arRec _ harRec hmNodeA => ?_
    rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact harr1Sz) harRec with
      ⟨_, _, _, _, ha0EqA, ha1EqA, hsidEqA, hopLoA, hopHiA, _, _, _, _, hPoolBA, _⟩
    refine wp_join0_same_unit (fun _ => ?_) (fun _ hJAfterRow1 => ?_)
    · refine wp_join0_same_unit (fun _ => ?_) (fun _ hJAfterCstR => ?_)
      · refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hJAfterSel)
          (fun _ hJSel2 => ?_)
        fsteps_straight
        fguard_split hsel2Eq _; rotate_left; { fsteps_straight; exact hJSel2 }
        fguard_split _ _; rotate_left; { fsteps_straight; exact hJSel2 }
        rcases arr_op_ar_of_eq hopLo2 hopHi2 NodeOp.arraySelect.toUInt16 .inline2 hsel2Eq with
          ⟨harSel2, hopSel2⟩
        have ⟨harr2Lt, _⟩ := inl2_children_lt (hInl2B2 harSel2) (by rw [hopSel2]; decide)
        have harr2Sz : nr2.a0.toNat < p.nodes.size + c.nodesX.size := Nat.lt_trans harr2Lt ht2Lt
        have hsel2 : DagIsSelectNode d (UInt32.ofBitVec t2) nr2.a0 nr2.a1 :=
          ⟨nr2, by rw [hdNodes]; exact ht2Lt, hnr2, harSel2, hopSel2, rfl, rfl⟩
        refine wp_ld_nr_a0 hmNode2 rfl ?_; rw [ha0Eq2]
        refine wp_nr_ld_a1 hmNode2 ?_; rw [ha1Eq2]
        refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := nr2.a0.toNat) harr2Sz
          (UInt32.toNat_toBitVec _) fun ar2Rec _ har2Rec hmNodeA2 => ?_
        have hsidEqA2 :=
          (nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact harr2Sz) har2Rec).2.2.2.2.2.2.1
        refine wp_nr_ld_sort_id hmNodeA ?_
        refine wp_nr_ld_sort_id hmNodeA2 ?_
        rw [hsidEqA, hsidEqA2]; fsteps_straight
        fguard_split hasid _; rotate_left; { fsteps_straight; exact hJSel2 }
        have hasidEq : arRec.sortId = ar2Rec.sortId := UInt32.toBitVec_inj.mp hasid
        refine wp_call_arr_eq_or_just_jnz hEqOrJ rfl rfl rfl rfl hstepPtr hact hm hJSel2
          fun haJ => ?_
        refine wp_call_arr_eq_or_just_jnz hEqOrJ rfl rfl rfl rfl hstepPtr hact hm hJSel2
          fun hiJ => ?_
        fsteps_straight
        exact hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
          by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inr (Or.inl
            ⟨nr1.a0, nr1.a1, nr2.a0, nr2.a1, arRec, ar2Rec,
             hsel1, hsel2, harRec, har2Rec, hasidEq, haJ, hiJ⟩))⟩
      · refine wp_nr_ld_opar hmNodeA ?_; fsteps_straight
        fguard_split hcstA _; rotate_left; { fsteps_straight; exact hJAfterCstR }
        rcases arr_op_ar_of_eq hopLoA hopHiA NodeOp.arrayConst.toUInt16 .inline1 hcstA with
          ⟨harCA, hopCA⟩
        refine wp_ld_nr_a0 hmNodeA rfl ?_; rw [ha0EqA]; fsteps_straight
        fguard_split hcval _; rotate_left; { fsteps_straight; exact hJAfterCstR }
        have hcvalEq : arRec.a0 = UInt32.ofBitVec t2 := UInt32.toBitVec_inj.mp hcval
        fsteps_straight
        exact hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
          by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inl
            ⟨nr1.a0, nr1.a1, hsel1,
             ⟨arRec, by rw [hdNodes]; exact harr1Sz, harRec, harCA, hopCA, hcvalEq⟩⟩)⟩
    · refine wp_nr_ld_opar hmNodeA ?_; fsteps_straight
      fguard_split hstA _; rotate_left; { fsteps_straight; exact hJAfterRow1 }
      refine wp_nr_ld_a1 hmNodeA ?_; rw [ha1EqA]; fsteps_straight
      fguard_split ha3AEq _; rotate_left; { fsteps_straight; exact hJAfterRow1 }
      rcases arr_op_ar_of_eq hopLoA hopHiA NodeOp.arrayStore.toUInt16 .pooled hstA with
        ⟨harStA, hopStA⟩
      have ha3A := store_a1_eq3 ha3AEq
      have hpSzA : arRec.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat).size :=
        ha3A ▸ (hPoolBA harStA).1
      have hA0 := Nat.add_zero arRec.a0.toNat ▸ pool_idx_lt (by decide : 0 < 3) hpSzA
      have hA1 := pool_idx_lt (by decide : 1 < 3) hpSzA
      have hA2 := pool_idx_lt (by decide : 2 < 3) hpSzA
      refine wp_call_pool_base_ctx hPoolBase nr1.a0.toNat hctx hmIC rfl rfl
        (UInt32.toNat_toBitVec _) ?_
      refine wp_rd_pool_a0_c hRd32 1 hctx hmIC hmNodeA ha0EqA rfl (by decide) hA1 ?_
      refine wp_rd_pool_a0_c hRd32 2 hctx hmIC hmNodeA ha0EqA rfl (by decide) hA2 ?_
      let baseA := ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat)[arRec.a0.toNat]'hA0
      let stIdx := ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat)[arRec.a0.toNat + 1]'hA1
      let stVal := ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat)[arRec.a0.toNat + 2]'hA2
      fsteps_straight
      fguard_split hval _; rotate_left; { fsteps_straight; exact hJAfterRow1 }
      have hvalEq : stVal = UInt32.ofBitVec t2 := UInt32.toBitVec_inj.mp hval
      refine wp_call_arr_eq_or_just_jnz hEqOrJ rfl rfl rfl rfl hstepPtr hact hm hJAfterRow1
        fun hIdxJ => ?_
      fsteps_straight
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
        by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inl
          ⟨nr1.a0, nr1.a1, baseA, stIdx, hsel1,
           ⟨arRec, by rw [hdNodes]; exact harr1Sz, harRec, harStA, hopStA, ha3A,
            Array.getElem?_eq_getElem hA0, Array.getElem?_eq_getElem hA1, ?_⟩,
           hIdxJ⟩⟩
      rw [← hvalEq]; exact Array.getElem?_eq_getElem hA2

public theorem cpc_arr_check_row1_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hFindEq : Γ.Has "cpc_arr_find_pos_eq" cpcArrFindPosEqSpec)
    (hVerDir : Γ.Has "cpc_arr_verify_row1_dir" cpcArrVerifyRow1DirSpec) :
    ∀ xs m Q X, cpcArrCheckRow1Spec xs m Q X →
      Func.wp Γ cpc_arr_check_row1_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hconclEq, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, _, _, _, _, _, _, hstIn0, hstCert, _, _, _, hstTotN, _, _, _, _, _, _, _, _, _⟩
  have hctx := hact.1
  obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm
  have hmIC := sep_assoc4_r hm
  have hconclSz : concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hconclEq, UInt32.toNat_toBitVec, dag_nNodes_eq_hdr hctx]
    exact hact.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [Func.wp, cpc_arr_check_row1_body]
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindEq
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
    hctx, hconclSz, hmIC, fun eqTid => ?_⟩
  refine wp_st_ld_totn hmSt ?_; fsteps_straight
  fguard_ok herr0 => heqGeN
  have heqLt : eqTid.toNat < p.nodes.size + c.nodesX.size := totn_lt heqGeN hstTotN
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl heqLt rfl
    fun _ _ _ hmNode => ?_
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight
  fguard_ok herr0
  refine wp_ld_nr_a0 hmNode rfl ?_
  refine wp_nr_ld_a1 hmNode ?_
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerDir
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hact, hm, fun _ _ hr1Ok => ?_⟩
  fsteps_straight
  fguard_split hr1Eq _
  · fsteps_straight; exact hQ 1#64 (Or.inr rfl) (fun _ => ⟨_, _, hr1Ok hr1Eq⟩)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerDir
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
      hstepPtr, hact, hm, fun r2 hr201 hr2Ok => ?_⟩
    fsteps_straight; exact hQ r2 hr201 fun h2 => ⟨_, _, hr2Ok h2⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
