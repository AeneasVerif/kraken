/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.ArrayRow1
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.ArrayMeta
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# FrameCalc WP Proofs: Theory of Arrays ROW2, Extensionality, & `cpc_check_array`
  (`Cpc.CheckCore.Proofs.Rules.ArrayRow2Ext`)

Proves `<= std3` (`set_option framecalc.check true`) FrameCalc WP soundness for the remaining 8
functions of `Cpc.CheckCore.Src.RulesArray` and assembles `cpcRulesArray_tableImpl`:
1. `cpc_arr_match_row2_dir_wp` (`cpcArrMatchRow2DirSpec`)
2. `cpc_arr_try_row2_lit_wp` (`cpcArrTryRow2LitSpec`)
3. `cpc_arr_find_row2_cand_wp` (`cpcArrFindRow2CandSpec`)
4. `cpc_arr_verify_row2_wp` (`cpcArrVerifyRow2Spec`)
5. `cpc_arr_try_ext_lit_wp` (`cpcArrTryExtLitSpec`)
6. `cpc_arr_find_ext_cand_wp` (`cpcArrFindExtCandSpec`)
7. `cpc_arr_verify_ext_wp` (`cpcArrVerifyExtSpec`)
8. `cpc_check_array_wp` (`cpcCheckArraySpec`)
9. `cpcRulesArray_tableImpl` (`TableImpl Γ cpc_rules_array_fns rulesArraySpecs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 0. Pure Arithmetic, Framing, Record-Load, Loop, & Call WP Helpers -/

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)
private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem bv64_sub1_lt {b : Val i64} (h : 0 < b.toNat) :
    (b - (1 : Val i64)).toNat < b.toNat :=
  cpc_bv64_sub1_toNat h ▸ Nat.sub_lt h Nat.zero_lt_one
private theorem pool_idx_lt {a0 k n sz : Nat} (hk : k < n) (hp : a0 + n ≤ sz) : a0 + k < sz :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a0) hp
private theorem store_a1_eq3 {a1 : UInt32} (h : a1.toBitVec = 3#32) : a1.toNat = 3 :=
  UInt32.toNat_toBitVec a1 ▸ congrArg BitVec.toNat h
private theorem sep_assoc4_r {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by rwa [sep_assoc] at h
private theorem sep_mid4_front {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ (C ⋆ D))) m := by
  rw [sep_comm A B, sep_assoc, sep_assoc] at h; exact h
private theorem totn_lt {t tot : BitVec 32} {p : Prob} {c : Cert}
    (h : t.toNat < tot.toNat) (htot : tot.toNat = (⟨p, c⟩ : DagView).nNodes) :
    t.toNat < p.nodes.size + c.nodesX.size := by rw [htot] at h; exact h
private theorem arr_op_ar_of_eq {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (opC : UInt16) (arC : ArityCode)
    (hEq : raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536)) :
    nr.ar = arC ∧ nr.op = opC :=
  ((cpc_raw_op_ar_decode hop har).1 opC arC).mp hEq
private theorem inl2_children_lt {wfMode : WfMode} {d : DagView} {nr : NodeRec} {nid : Nat}
    (h : (nr.op = NodeOp.dtTester.toUInt16 ∧ wfMode = .fullDtQuant ∧
          nr.a0.toNat < d.nSyms ∧ nr.a1.toNat < nid) ∨
         (nr.op ≠ NodeOp.dtTester.toUInt16 ∧ nr.a0.toNat < nid ∧ nr.a1.toNat < nid))
    (hne : nr.op ≠ NodeOp.dtTester.toUInt16) : nr.a0.toNat < nid ∧ nr.a1.toNat < nid :=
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
private theorem step_word_eq {stepOff pos : Nat} (h4 : stepOff % 4 = 0) :
    stepOff + 4 * pos = 4 * (stepOff / 4 + pos) := by
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]
private theorem bv64_add4_sw_toNat (p : BitVec 32) :
    ((4 : Val i64) + BitVec.setWidth 64 p).toNat = 4 + p.toNat := by
  change (4#64 + BitVec.setWidth 64 p).toNat = 4 + p.toNat
  rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left p.isLt 4) (by decide))]
private theorem prem_word_bnd {base np na j len : Nat}
    (hnext : 4 * (base + 4 + np + na) ≤ len) (hj : j < np) :
    4 * (base + (4 + j)) + 4 ≤ len := by
  rw [← Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.le_trans (Nat.add_le_add_left hj (base + 4)) (Nat.le_add_right _ na))) hnext
private theorem addr_fact_eq (base : BitVec 64) {pidN : Nat} (hpid32 : pidN < 2 ^ 32) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 pidN) * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * pidN) := by
  have hpid4 : 4 * (BitVec.setWidth 64 (BitVec.ofNat 32 pidN)).toNat < 2 ^ 64 := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpid32]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpid32 (by decide)) (by decide)
  rw [cpc_bv64_mul4_eq_ofNat hpid4, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hpid32]; rfl
private theorem pos_shl2_lt64 {certPtr pos : BitVec 64} {stepOff len : Nat}
    (hfit : certPtr.toNat + len < 2 ^ 64) (hshEnd : stepOff + 4 * pos.toNat + 16 ≤ len) :
    4 * pos.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ stepOff) (Nat.le_trans (Nat.le_add_right _ 16) hshEnd))
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ certPtr.toNat) hfit)
private theorem opc_eq_of_bv {w : BitVec 32} {opc : UInt16} {n : Nat}
    (hw : opc.toNat = w.toNat) (hn : n < 2 ^ 32) (heq : w = BitVec.ofNat 32 n) :
    opc.toNat = n := by rw [hw, heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
private theorem opc_ne_of_bv {w : BitVec 32} {opc : UInt16} {n : Nat}
    (hw : opc.toNat = w.toNat) (hn : n < 2 ^ 32) (hne : w ≠ BitVec.ofNat 32 n) :
    opc.toNat ≠ n := fun h =>
  hne (BitVec.eq_of_toNat_eq (by rw [← hw, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]))
private theorem nat_eq_b3 {n : Nat} (hlo : 0x00B0 ≤ n) (hhi : n ≤ 0x00B3)
    (h0 : n ≠ 0x00B0) (h1 : n ≠ 0x00B1) (h2 : n ≠ 0x00B2) : n = 0x00B3 :=
  Nat.le_antisymm hhi (Nat.lt_of_le_of_ne
    (Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hlo (Ne.symm h0)) (Ne.symm h1)) (Ne.symm h2))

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

private theorem wp_nr_check_opar {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {Q : Post [i64]} {want : Arg Val i32} {vFail : Arg Val i64} {cont : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hFail : Q (vFail.val, ()) m)
    (hk : nr.op_ar = want.val → wp Γ Q X cont m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p =>
      .load i32 (.var p.1) fun v =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var v, want, ())⟩ fun b =>
      .jnz (.var b.1) (.ret (vFail, ())) cont) m :=
  wp_nr_ld_opar hm <| FC.Head.head_wp_cmp_ne rfl rfl <|
    FC.Head.head_wp_jnz rfl (fun _ => FC.Head.head_wp_ret rfl hFail)
      fun h => hk (bne_eq_false_iff_eq.mp h)

private theorem wp_st_ld_cert {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.cert_ptr) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_load_state_u64 16 hm rfl (by decide) st.slice_cert_ptr hk)

private theorem wp_st_ld_fact_off {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.fact_off) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 48, ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_load_state_u64 48 hm rfl (by decide) st.slice_fact_off hk)

private theorem wp_st_ld_totn {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.total_nodes) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p =>
      .load i32 (.var p.1) k) m :=
  FC.Head.head_wp_add rfl rfl (wp_load_state_u32 108 hm rfl (by decide) st.slice_total_nodes hk)

private theorem wp_st_ld_in0_cert {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.in0_ptr st.cert_ptr) m) :
    wp Γ Q X (.load i64 (.var workPtr) fun p0 =>
      .let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun a =>
      .load i64 (.var a.1) fun p1 => k p0 p1) m :=
  wp_load_state_0 hm rfl (wp_st_ld_cert hm hk)

private theorem wp_call_arr_justify_eq'
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec)
    {aWork aStep : Arg Val i64} {aT1 aT2 aDis : Arg Val i32} {u1 u2 : TermId}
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
      (r = 1#64 → DagArrJustifiesEq ⟨p, c⟩ premTerms s.header.concl u1 u2 (aDis.val != 0#32)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32]) (bs := [i64]) "cpc_arr_justify_eq"
      (aWork, aStep, aT1, aT2, aDis, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haS, ht1, ht2]; apply hJust
  exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hk⟩

private theorem wp_call_try_lit_ret {nm : String}
    (hTry : Γ.Has nm cpcArrTryRow2LitSpec) {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert bad : Arg Val i64} {aTid : Arg Val i32}
    {Q : Post [i64]} {cont : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haTid : aTid.val.toNat = nid)
    (hQ : ∀ r : BitVec 64, Q (r, ()) m) (hk : wp Γ Q X cont m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) nm (aIn0, aCert, aTid, ()) fun r =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var r.1, bad, ())⟩ fun b =>
      .jnz (.var b.1) (.ret (.var r.1, ())) cont) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hTry
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, haTid ▸ hnid, hm, fun r => ?_⟩
  exact FC.Head.head_wp_cmp_ne rfl rfl <|
    FC.Head.head_wp_jnz rfl (fun _ => FC.Head.head_wp_ret rfl (hQ r)) (fun _ => hk)

end WpHelpers

/-! ## 1. ROW2 Match, Candidate Scanners, & Verifier (`0x00B0`, `0x00B1`) -/

public theorem cpc_arr_match_row2_dir_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcArrMatchRow2DirSpec xs m Q X →
      Func.wp Γ cpc_arr_match_row2_dir_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, wTid, rTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hwLt, hrLt, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  dsimp only [Func.wp, cpc_arr_match_row2_dir_body]
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hwLt rfl fun wnr _ hwnr hmNodeW => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hwLt) hwnr with
    ⟨_, _, _, _, ha0EqW, ha1EqW, _, hopLoW, hopHiW, _, _, _, hInl2BW, _⟩
  refine wp_nr_check_opar hmNodeW herr0 fun hwSel => ?_
  rcases arr_op_ar_of_eq hopLoW hopHiW NodeOp.arraySelect.toUInt16 .inline2 hwSel with ⟨harW, hopW⟩
  have ⟨hstLt, _⟩ := inl2_children_lt (hInl2BW harW) (by rw [hopW]; decide)
  have hstSz : wnr.a0.toNat < p.nodes.size + c.nodesX.size := Nat.lt_trans hstLt hwLt
  refine wp_ld_nr_a0 hmNodeW rfl ?_; rw [ha0EqW]
  refine wp_nr_ld_a1 hmNodeW ?_; rw [ha1EqW]
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := wnr.a0.toNat) hstSz
    (UInt32.toNat_toBitVec _) fun snr _ hsnr hmNodeS => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hstSz) hsnr with
    ⟨_, _, _, _, ha0EqS, ha1EqS, _, hopLoS, hopHiS, _, _, _, _, hPoolBS, _⟩
  refine wp_nr_ld_opar hmNodeS ?_; fsteps_straight; fguard_ok herr0 => hstEq
  refine wp_nr_ld_a1 hmNodeS ?_; rw [ha1EqS]; fsteps_straight
  fguard_ok herr0 => ha3Eq
  rcases arr_op_ar_of_eq hopLoS hopHiS NodeOp.arrayStore.toUInt16 .pooled hstEq with ⟨harS, hopS⟩
  have ha3S := store_a1_eq3 ha3Eq
  have hpSzS : snr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat).size :=
    ha3S ▸ (hPoolBS harS).1
  have hs0 := Nat.add_zero snr.a0.toNat ▸ pool_idx_lt (by decide : 0 < 3) hpSzS
  have hs1 := pool_idx_lt (by decide : 1 < 3) hpSzS
  have hs2 := pool_idx_lt (by decide : 2 < 3) hpSzS
  refine wp_call_pool_base_ctx hPoolBase wnr.a0.toNat hctx hm rfl rfl (UInt32.toNat_toBitVec _) ?_
  refine wp_ld_nr_a0 hmNodeS rfl ?_; rw [ha0EqS]; fsteps_straight
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := snr.a0.toNat)
    (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]) hs0 ?_
  let baseA := ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat]'hs0
  let iTid := ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat + 1]'hs1
  let valTid := ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat + 2]'hs2
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hrLt rfl fun rnr _ hrnr hmNodeR => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hrLt) hrnr with
    ⟨_, _, _, _, ha0EqR, ha1EqR, _, hopLoR, hopHiR, _⟩
  refine wp_nr_check_opar hmNodeR herr0 fun hrSel => ?_
  rcases arr_op_ar_of_eq hopLoR hopHiR NodeOp.arraySelect.toUInt16 .inline2 hrSel with ⟨harR, hopR⟩
  refine wp_ld_nr_a0 hmNodeR rfl ?_; rw [ha0EqR]; fsteps_straight
  fguard_split hra0Eq _; rotate_left; { fsteps_straight; exact herr0 }
  refine wp_nr_ld_a1 hmNodeR ?_; rw [ha1EqR]; fsteps_straight
  fguard_split hra1Eq _; rotate_left; { fsteps_straight; exact herr0 }
  fsteps_straight
  exact hQ 1#64 (Or.inr rfl) fun _ => ⟨wnr, snr, baseA, iTid, valTid,
    by rw [hdNodes]; exact hwLt, by rw [hdNodes]; exact hrLt,
    hwnr, harW, hopW, by rw [hdNodes]; exact hstSz, hsnr, harS, hopS, ha3S,
    Array.getElem?_eq_getElem hs0, Array.getElem?_eq_getElem hs1, Array.getElem?_eq_getElem hs2,
    ⟨rnr, by rw [hdNodes]; exact hrLt, hrnr, harR, hopR,
     UInt32.toBitVec_inj.mp hra0Eq, UInt32.toBitVec_inj.mp hra1Eq⟩⟩

public theorem cpc_arr_try_row2_lit_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hMatch : Γ.Has "cpc_arr_match_row2_dir" cpcArrMatchRow2DirSpec) :
    ∀ xs m Q X, cpcArrTryRow2LitSpec xs m Q X →
      Func.wp Γ cpc_arr_try_row2_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, litTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hlitLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  dsimp only [Func.wp, cpc_arr_try_row2_lit_body]
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hlitLt rfl fun inner _ hinnerOk => ?_
  refine wp_join_same (ts := [i32]) (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size)
    (fun _ ⟨atom, ⟨⟩⟩ hatomLt => ?_) (fun _ hJAtom => by
      fsteps_straight; fguard_split hne _
      · fsteps_straight; rcases hinnerOk hne with ⟨_, _, _, rfl, haLt⟩; exact hJAtom (_, ()) haLt
      · fsteps_straight; exact hJAtom (litTid, ()) hlitLt)
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hatomLt rfl fun nr _ hnr hmNode => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hatomLt) hnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, _⟩
  refine wp_join0_same
    (nr.ar = .inline2 ∧ (nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16))
    (fun _ ⟨har2, hopED⟩ => ?_) (fun _ hJOk => by
      refine wp_nr_ld_opar hmNode ?_; fsteps_straight; fguard_split _ heq
      · refine wp_nr_check_opar hmNode (hQ _) fun hdist => ?_
        fsteps_straight
        rcases arr_op_ar_of_eq hopLo hopHi NodeOp.distinct.toUInt16 .inline2 hdist with ⟨har, hop⟩
        exact hJOk ⟨har, Or.inr hop⟩
      · fsteps_straight
        rcases arr_op_ar_of_eq hopLo hopHi NodeOp.eq.toUInt16 .inline2 heq with ⟨har, hop⟩
        exact hJOk ⟨har, Or.inl hop⟩)
  have ⟨hxLt, hyLt⟩ := inl2_children_lt (hInl2B har2)
    (hopED.elim (fun h => by rw [h]; decide) fun h => by rw [h]; decide)
  have hxSz : nr.a0.toBitVec.toNat < p.nodes.size + c.nodesX.size :=
    UInt32.toNat_toBitVec _ ▸ Nat.lt_trans hxLt hatomLt
  have hySz : nr.a1.toBitVec.toNat < p.nodes.size + c.nodesX.size :=
    UInt32.toNat_toBitVec _ ▸ Nat.lt_trans hyLt hatomLt
  refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
  refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hxSz, hySz, hm,
    fun _ _ _ => ?_⟩
  fsteps_straight; fguard_ok (hQ _)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hySz, hxSz, hm,
    fun _ _ _ => ?_⟩
  fsteps_straight; fguard_ok (hQ _); fsteps_straight; exact hQ _

public theorem cpc_arr_find_row2_cand_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hTryRow2 : Γ.Has "cpc_arr_try_row2_lit" cpcArrTryRow2LitSpec) :
    ∀ xs m Q X, cpcArrFindRow2CandSpec xs m Q X →
      Func.wp Γ cpc_arr_find_row2_cand_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hconclEq, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, hstFactOff, _, hstTotN, hstepLeFact,
     hstep4, hshEnd, hnextEnd, hhdrMatch, hpremSz, _, hpremAt, _⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, _, _, _, _, hconclLt, hresPrems⟩
  have hinv := rawDagCtx_inv hctx
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  have hshNPrem : sh.n_prem = s.header.nPrem.toBitVec := by
    rw [(stepHdr_fields_of_toWire hhdrMatch).2.2.2.2.1]
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, step_word_eq hstep4]
  have hmIC := sep_assoc4_r hm; have hmCert := sep_mid4_front hm
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd (len_le64 hcertFit) hmCert
  rw [← hstepPtr] at hmSh0
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩; rcases cpcWork_focus_fact hm with ⟨_, hmFact⟩
  have hconclSz : concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hconclEq, UInt32.toNat_toBitVec, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hconclLt
  dsimp only [Func.wp, cpc_arr_find_row2_cand_body]
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  refine wp_call_try_lit_ret hTryRow2 hctx hmIC rfl rfl hconclSz rfl hQ ?_
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hconclSz rfl fun cnr _ hcnr hmNodeC => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hconclSz) hcnr with
    ⟨_, _, _, _, ha0EqC, ha1EqC, _, hopLoC, hopHiC, _, _, _, hInl2BC, _⟩
  refine wp_join_same (ts := [i32]) (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size)
    (fun _ ⟨cur0, ⟨⟩⟩ hcur0Lt => ?_) (fun _ hJCur0 => by
      refine wp_nr_ld_opar hmNodeC ?_; fsteps_straight
      fguard_split himpEq _; rotate_left; { fsteps_straight; exact hJCur0 (concl, ()) hconclSz }
      rcases arr_op_ar_of_eq hopLoC hopHiC NodeOp.implies.toUInt16 .inline2 himpEq with
        ⟨harImp, hopImp⟩
      have ⟨ha0Lt, ha1Lt⟩ := inl2_children_lt (hInl2BC harImp) (by rw [hopImp]; decide)
      refine wp_ld_nr_a0 hmNodeC rfl ?_; rw [ha0EqC]
      refine wp_call_try_lit_ret hTryRow2 hctx hmIC rfl rfl (Nat.lt_trans ha0Lt hconclSz)
        (UInt32.toNat_toBitVec _) hQ ?_
      refine wp_nr_ld_a1 hmNodeC ?_; rw [ha1EqC]; fsteps_straight
      exact hJCur0 (cnr.a1.toBitVec, ()) (UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hconclSz))
  fsteps_straight
  refine wp_loop_same2 (fun _ budget => budget.toNat)
    (fun cur _ => cur.toNat < p.nodes.size + c.nodesX.size)
    (fun _ cur budget ih hcurLt => ?_)
    (fun _ hJ => by fsteps_straight; exact hJ cur0 1024#64 hcur0Lt)
  fsteps_straight; fguard_split hbudPos _
  · fsteps_straight
    refine wp_call_try_lit_ret hTryRow2 hctx hmIC rfl rfl hcurLt rfl hQ ?_
    refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hcurLt rfl fun nr _ hnr hmNode => ?_
    rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr with
      ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
    rcases cpc_raw_op_ar_decode hopLo hopHi with ⟨_, hopIff, harIff⟩
    refine wp_nr_ld_opar hmNode ?_; fsteps_straight
    refine wp_nr_ld_opar hmNode ?_; fsteps_straight
    refine wp_join_same (ts := [i32, i64])
      (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size ∧ xs.2.1.toNat < budget.toNat)
      (fun _ ⟨cur', bud', ⟨⟩⟩ ⟨hc', hb'⟩ => by fsteps_straight; exact ih cur' bud' hb' hc')
      (fun _ hJStep => ?_)
    fguard_split _ hopOrEq
    · fsteps_straight; exact hJStep (cur, 0#64, ()) ⟨hcurLt, hbudPos⟩
    · have hopOr : nr.op = NodeOp.or.toUInt16 := (hopIff NodeOp.or.toUInt16).mp hopOrEq
      refine wp_join_same (ts := [i32, i64])
        (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size ∧ xs.2.1.toNat < budget.toNat)
        (fun _ ⟨cur', bud', ⟨⟩⟩ h => by fsteps_straight; exact hJStep (cur', bud', ()) h)
        (fun _ hJStep2 => ?_)
      fguard_split har2Eq _
      · have har2 : nr.ar = .inline2 := (harIff .inline2).mp har2Eq
        have ⟨ha0Lt, ha1Lt⟩ := inl2_children_lt (hInl2B har2) (by rw [hopOr]; decide)
        refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
        refine wp_call_try_lit_ret hTryRow2 hctx hmIC rfl rfl (Nat.lt_trans ha0Lt hcurLt)
          (UInt32.toNat_toBitVec _) hQ ?_
        refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
        exact hJStep2 (nr.a1.toBitVec, budget - (1 : Val i64), ())
          ⟨UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hcurLt, bv64_sub1_lt hbudPos⟩
      · refine wp_join_same (ts := [i64]) (fun xs => xs.1.toNat < budget.toNat)
          (fun _ ⟨bud', ⟨⟩⟩ hb' => by fsteps_straight; exact hJStep2 (cur, bud', ()) ⟨hcurLt, hb'⟩)
          (fun _ hJStep3 => ?_)
        fsteps_straight
        fguard_split har3Eq _; rotate_left; { fsteps_straight; exact hJStep3 (0#64, ()) hbudPos }
        have har3 : nr.ar = .pooled := (harIff .pooled).mp har3Eq
        rcases hPoolB har3 with ⟨hpoolSz, hpoolCh⟩
        have hchildLt := pool_children_lt hpoolCh (by rw [hopOr]; decide)
        refine wp_call_pool_base_ctx hPoolBase cur.toNat hctx hmIC rfl rfl rfl ?_
        fsteps_straight
        refine wp_loop_same1 (fun k => nr.a1.toNat - k.toNat) (fun k => k.toNat ≤ nr.a1.toNat)
          (fun _ k ihK _ => ?_) (fun _ hJk => by fsteps_straight; exact hJk 0#32 (Nat.zero_le _))
        refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
        fguard_split hkLt' _; rotate_left; { fsteps_straight; exact hJStep3 (0#64, ()) hbudPos }
        have hkLt : k.toNat < nr.a1.toNat := UInt32.toNat_toBitVec nr.a1 ▸ hkLt'
        have hidxLt := pool_idx_lt hkLt hpoolSz
        refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]; fsteps_straight
        refine wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr.a0.toNat + k.toNat)
          (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add_toNat, UInt32.toNat_toBitVec]) hidxLt ?_
        let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
        have hlkLt := Nat.lt_trans (hchildLt k.toNat hkLt hidxLt) hcurLt
        refine wp_call_try_lit_ret hTryRow2 hctx hmIC rfl rfl hlkLt (UInt32.toNat_toBitVec _) hQ ?_
        fsteps_straight
        have hkSucc := cpc_bv32_succ_val_toNat
          (Nat.lt_of_le_of_lt hkLt (UInt32.toNat_toBitVec nr.a1 ▸ nr.a1.toBitVec.isLt))
        exact ihK (k + (1 : Val i32)) (hkSucc ▸ sub_succ_lt hkLt) (hkSucc ▸ hkLt)
  · fsteps_straight
    refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (_ + ·) rfl)
      (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
    refine wp_st_ld_fact_off hmSt ?_; fsteps_straight; rw [hshNPrem, hstFactOff]
    refine wp_loop_same1 (fun pIdx => s.header.nPrem.toNat - pIdx.toNat)
      (fun pIdx => pIdx.toNat ≤ s.header.nPrem.toNat)
      (fun _ pIdx ihP _ => ?_) (fun _ hJp => by fsteps_straight; exact hJp 0#32 (Nat.zero_le _))
    fsteps_straight; fguard_split hpLt' _; rotate_left; { fsteps_straight; exact hQ _ }
    have hpLt : pIdx.toNat < s.header.nPrem.toNat := UInt32.toNat_toBitVec s.header.nPrem ▸ hpLt'
    have h4p := bv64_add4_sw_toNat pIdx
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _,
      hstepPtrW, hcertFit, h4p ▸ prem_word_bnd hnextEnd hpLt, hmCert, ?_⟩
    rw [h4p, ← Nat.add_assoc]
    let pidN := u32AtBytes cert (stepOff / 4 + pos + 4 + pIdx.toNat)
    have hpid32 : pidN < 2 ^ 32 := u32AtBytes_lt _ _
    have hpLtSz : pIdx.toNat < s.prems.size := hpremSz.symm ▸ hpLt
    have hpremMem : UInt32.ofNat pidN ∈ s.prems.toList := by
      rw [← hpremAt pIdx.toNat hpLtSz]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    have hpidLtStep : pidN < stepIdx := by
      rcases rawResolvePrems?_mem_inv hstepLeFact hresPrems hpremMem with ⟨_, hlt, _, _⟩
      rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpid32] at hlt
    have hpidLtFact : pidN < ws.fact.length := Nat.lt_of_lt_of_le hpidLtStep hstepLeFact
    fsteps_straight
    refine FC.C0Stepper.wp_load_of Γ _ X i32 _ _ m (ws.fact[pidN]'hpidLtFact)
      (by dsimp only [Arg.val]; rw [addr_fact_eq _ hpid32]
          exact loadVal_array (t := i32) (by decide) hpidLtFact hmFact) ?_
    refine wp_join0_same_unit (fun _ => by
        fsteps_straight
        have hpSucc := cpc_bv32_succ_val_toNat
          (Nat.lt_of_le_of_lt hpLt (UInt32.toNat_toBitVec _ ▸ s.header.nPrem.toBitVec.isLt))
        exact ihP (pIdx + (1 : Val i32)) (hpSucc ▸ sub_succ_lt hpLt) (hpSucc ▸ hpLt))
      (fun _ hJNext => ?_)
    refine wp_st_ld_totn hmSt ?_; fsteps_straight
    fguard_split hftLt' _; rotate_left; { fsteps_straight; exact hJNext }
    refine wp_call_try_lit_ret hTryRow2 hctx hmIC rfl rfl (totn_lt hftLt' hstTotN) rfl hQ ?_
    fsteps_straight; exact hJNext

public theorem cpc_arr_verify_row2_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hMatch : Γ.Has "cpc_arr_match_row2_dir" cpcArrMatchRow2DirSpec)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec) :
    ∀ xs m Q X, cpcArrVerifyRow2Spec xs m Q X →
      Func.wp Γ cpc_arr_verify_row2_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, selW, selR, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, _, _, _, _, _, _, hstIn0, hstCert, _, _, _, hstTotN, _, _, _, _, _, _, _, _, _⟩
  have hctx := hact.1; obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm; have hmIC := sep_assoc4_r hm
  dsimp only [Func.wp, cpc_arr_verify_row2_body]
  refine wp_st_ld_totn hmSt ?_; fsteps_straight; fguard_ok herr0 => hwLt'
  have hwLt := totn_lt hwLt' hstTotN
  refine wp_st_ld_totn hmSt ?_; fsteps_straight; fguard_ok herr0 => hrLt'
  have hrLt := totn_lt hrLt' hstTotN
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
    hctx, hwLt, hrLt, hmIC, fun _ hrm01 hrmOk => ?_⟩
  fsteps_straight; fguard_ok herr0 => hrmNe
  rcases hrmOk (hrm01.resolve_left hrmNe) with ⟨wnr, snr, baseTid, iTid, valTid, _, _, hwnr, harW,
    hopW, hstLt, hsnr, harS, hopS, ha3S, hp0, hp1, hp2, hselR⟩
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hwLt rfl fun wnr' _ hwnr' hmNodeW => ?_
  change (⟨p, c⟩ : DagView).nodeRec? selW.toNat = some wnr at hwnr
  rw [hwnr, Option.some.injEq] at hwnr'; subst hwnr'
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hwLt) hwnr with
    ⟨_, _, _, _, ha0EqW, ha1EqW, _⟩
  refine wp_ld_nr_a0 hmNodeW rfl ?_; rw [ha0EqW]
  refine wp_nr_ld_a1 hmNodeW ?_; rw [ha1EqW]
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := wnr.a0.toNat)
    (by rw [← hdNodes]; exact hstLt) (UInt32.toNat_toBitVec _) fun snr' _ hsnr' hmNodeS => ?_
  rw [hsnr, Option.some.injEq] at hsnr'; subst hsnr'
  rcases nodeRec_bounds_of_rawDagCtx hctx hstLt hsnr with
    ⟨_, _, _, _, ha0EqS, _, _, _, _, _, _, _, _, hPoolBS, _⟩
  have hs1 := pool_idx_lt (by decide : 1 < 3) (ha3S ▸ (hPoolBS harS).1)
  have hiEq : ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat + 1]'hs1 = iTid := by
    rw [Array.getElem?_eq_getElem hs1, Option.some.injEq] at hp1; exact hp1
  refine wp_call_pool_base_ctx hPoolBase wnr.a0.toNat hctx hmIC rfl rfl (UInt32.toNat_toBitVec _) ?_
  refine wp_ld_nr_a0 hmNodeS rfl ?_; rw [ha0EqS]; fsteps_straight
  refine wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := snr.a0.toNat + 1)
    (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add1_toNat, UInt32.toNat_toBitVec]) hs1 ?_
  rw [hiEq]
  refine wp_call_arr_justify_eq' hJust rfl rfl rfl rfl hstepPtr hact hm fun _ hrIJ01 hrIJOk => ?_
  fsteps_straight; fguard_ok herr0 => hrIJNe
  have hijJ : DagArrJustifiesEq d premTerms s.header.concl iTid wnr.a1 true :=
    hrIJOk (hrIJ01.resolve_left hrIJNe)
  refine wp_call_arr_justify_eq' hJust rfl rfl rfl rfl hstepPtr hact hm fun rSel hrSel01 hrSelOk =>
    ?_
  fsteps_straight
  exact hQ rSel hrSel01 fun h1 => ⟨wnr.a0, baseTid, iTid, wnr.a1, valTid,
    ⟨wnr, by rw [hdNodes]; exact hwLt, hwnr, harW, hopW, rfl, rfl⟩,
    ⟨snr, hstLt, hsnr, harS, hopS, ha3S, hp0, hp1, hp2⟩, hselR, hijJ, hrSelOk h1⟩

/-! ## 2. Array Extensionality Scanners, Verifier (`0x00B3`), & `cpc_check_array` -/

public theorem cpc_arr_try_ext_lit_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcArrTryExtLitSpec xs m Q X →
      Func.wp Γ cpc_arr_try_ext_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, litTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hlitLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  dsimp only [Func.wp, cpc_arr_try_ext_lit_body]
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hlitLt rfl fun inner _ hinnerOk => ?_
  refine wp_join_same (ts := [i32]) (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size)
    (fun _ ⟨atom, ⟨⟩⟩ hatomLt => ?_) (fun _ hJAtom => by
      fsteps_straight; fguard_split hne _
      · fsteps_straight; rcases hinnerOk hne with ⟨_, _, _, rfl, haLt⟩; exact hJAtom (_, ()) haLt
      · fsteps_straight; exact hJAtom (litTid, ()) hlitLt)
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hatomLt rfl fun nr _ hnr hmNode => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hatomLt) hnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, _⟩
  refine wp_join_same (ts := [i32]) (fun xs => xs.1 = 13#32 ∨ xs.1 = 14#32)
    (fun _ ⟨wantOp, ⟨⟩⟩ hwantOp => ?_) (fun _ hJWant => by
      fsteps_straight; fguard_split _ _
      · fsteps_straight; exact hJWant (13#32, ()) (Or.inl rfl)
      · fsteps_straight; exact hJWant (14#32, ()) (Or.inr rfl))
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight; fguard_ok (hQ _) => hopArEq
  have ⟨har2, hopED⟩ : nr.ar = .inline2 ∧
      (nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) := by
    rcases hwantOp with rfl | rfl
    · rcases arr_op_ar_of_eq hopLo hopHi NodeOp.eq.toUInt16 .inline2 hopArEq with ⟨h1, h2⟩
      exact ⟨h1, Or.inl h2⟩
    · rcases arr_op_ar_of_eq hopLo hopHi NodeOp.distinct.toUInt16 .inline2 hopArEq with ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩
  have ⟨hxLt, hyLt⟩ := inl2_children_lt (hInl2B har2)
    (hopED.elim (fun h => by rw [h]; decide) fun h => by rw [h]; decide)
  have hxSz := Nat.lt_trans hxLt hatomLt; have hySz := Nat.lt_trans hyLt hatomLt
  refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
  refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := nr.a0.toNat) hxSz
    (UInt32.toNat_toBitVec _) fun xnr _ hxnr hmNodeX => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := nr.a1.toNat) hySz
    (UInt32.toNat_toBitVec _) fun _ _ _ hmNodeY => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hxSz) hxnr with
    ⟨_, _, _, _, _, ha1EqX, _, hopLoX, hopHiX, _, _, _, hInl2BX, _⟩
  refine wp_nr_check_opar hmNodeX (hQ _) fun hxSelEq => ?_
  refine wp_nr_check_opar hmNodeY (hQ _) fun _ => ?_
  rcases arr_op_ar_of_eq hopLoX hopHiX NodeOp.arraySelect.toUInt16 .inline2 hxSelEq with
    ⟨harX, hopX⟩
  have ⟨_, hkxLt⟩ := inl2_children_lt (hInl2BX harX) (by rw [hopX]; decide)
  refine wp_ld_nr_a0 hmNodeX rfl ?_; refine wp_nr_ld_a1 hmNodeX ?_; rw [ha1EqX]
  refine wp_ld_nr_a0 hmNodeY rfl ?_; refine wp_nr_ld_a1 hmNodeY ?_; fsteps_straight
  fguard_ok (hQ _)
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := xnr.a1.toNat)
    (Nat.lt_trans hkxLt hxSz) (UInt32.toNat_toBitVec _) fun _ _ _ hmNodeK => ?_
  refine wp_nr_ld_opar hmNodeK ?_; fsteps_straight; fguard_ok (hQ _)
  refine wp_ld_nr_a0 hmNodeK rfl ?_; refine wp_nr_ld_a1 hmNodeK ?_
  refine wp_join0_same_unit
    (fun _ => by
      fsteps_straight; fguard_split _ _; rotate_left; { fsteps_straight; exact hQ _ }
      fguard_ok (hQ _); fsteps_straight; exact hQ _)
    (fun _ hJ1 => by
      fsteps_straight; fguard_split _ _; rotate_left; { fsteps_straight; exact hJ1 }
      fguard_ok (hQ _); fsteps_straight; exact hJ1)

public theorem cpc_arr_find_ext_cand_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hTryExt : Γ.Has "cpc_arr_try_ext_lit" cpcArrTryExtLitSpec) :
    ∀ xs m Q X, cpcArrFindExtCandSpec xs m Q X →
      Func.wp Γ cpc_arr_find_ext_cand_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconclLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  dsimp only [Func.wp, cpc_arr_find_ext_cand_body]
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconclLt rfl fun cnr _ hcnr hmNode0 => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hconclLt) hcnr with
    ⟨_, _, _, _, _, ha1EqC, _, hopLoC, hopHiC, _, _, _, hInl2BC, _⟩
  refine wp_join_same (ts := [i32]) (fun xs => xs.1.toNat < p.nodes.size + c.nodesX.size)
    (fun _ ⟨cur0, ⟨⟩⟩ hcur0Lt => ?_) (fun _ hJCur0 => by
      refine wp_nr_ld_opar hmNode0 ?_; fsteps_straight
      fguard_split himpEq _; rotate_left; { fsteps_straight; exact hJCur0 (concl, ()) hconclLt }
      rcases arr_op_ar_of_eq hopLoC hopHiC NodeOp.implies.toUInt16 .inline2 himpEq with
        ⟨harImp, hopImp⟩
      have ⟨_, ha1Lt⟩ := inl2_children_lt (hInl2BC harImp) (by rw [hopImp]; decide)
      refine wp_nr_ld_a1 hmNode0 ?_; rw [ha1EqC]; fsteps_straight
      exact hJCur0 (cnr.a1.toBitVec, ()) (UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hconclLt))
  fsteps_straight
  refine wp_loop_same2 (fun _ budget => budget.toNat)
    (fun cur _ => cur.toNat < p.nodes.size + c.nodesX.size)
    (fun _ cur budget ih hcurLt => ?_)
    (fun _ hJ => by fsteps_straight; exact hJ cur0 1024#64 hcur0Lt)
  fsteps_straight; fguard_split hbudPos _; rotate_left; { fsteps_straight; exact hQ _ }
  fsteps_straight
  refine wp_call_try_lit_ret hTryExt hctx hm rfl rfl hcurLt rfl hQ ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hcurLt rfl fun nr _ hnr hmNode => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
  rcases cpc_raw_op_ar_decode hopLo hopHi with ⟨_, hopIff, harIff⟩
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight
  refine wp_nr_ld_opar hmNode ?_; fsteps_straight; fguard_ok (hQ _) => hopOrEq
  have hopOr : nr.op = NodeOp.or.toUInt16 := (hopIff NodeOp.or.toUInt16).mp hopOrEq
  fguard_split har2Eq _
  · have har2 : nr.ar = .inline2 := (harIff .inline2).mp har2Eq
    have ⟨ha0Lt, ha1Lt⟩ := inl2_children_lt (hInl2B har2) (by rw [hopOr]; decide)
    refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]
    refine wp_call_try_lit_ret hTryExt hctx hm rfl rfl (Nat.lt_trans ha0Lt hcurLt)
      (UInt32.toNat_toBitVec _) hQ ?_
    refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
    exact ih nr.a1.toBitVec (budget - (1 : Val i64)) (bv64_sub1_lt hbudPos)
      (UInt32.toNat_toBitVec _ ▸ Nat.lt_trans ha1Lt hcurLt)
  · fsteps_straight; fguard_split har3Eq _; rotate_left; { fsteps_straight; exact hQ _ }
    have har3 : nr.ar = .pooled := (harIff .pooled).mp har3Eq
    rcases hPoolB har3 with ⟨hpoolSz, hpoolCh⟩
    have hchildLt := pool_children_lt hpoolCh (by rw [hopOr]; decide)
    refine wp_call_pool_base_ctx hPoolBase cur.toNat hctx hm rfl rfl rfl ?_
    fsteps_straight
    refine wp_loop_same1 (fun k => nr.a1.toNat - k.toNat) (fun k => k.toNat ≤ nr.a1.toNat)
      (fun _ k ihK _ => ?_) (fun _ hJk => by fsteps_straight; exact hJk 0#32 (Nat.zero_le _))
    refine wp_nr_ld_a1 hmNode ?_; rw [ha1Eq]; fsteps_straight
    fguard_split hkLt' _; rotate_left; { fsteps_straight; exact hQ _ }
    have hkLt : k.toNat < nr.a1.toNat := UInt32.toNat_toBitVec nr.a1 ▸ hkLt'
    have hidxLt := pool_idx_lt hkLt hpoolSz
    refine wp_ld_nr_a0 hmNode rfl ?_; rw [ha0Eq]; fsteps_straight
    refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := nr.a0.toNat + k.toNat)
      (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add_toNat, UInt32.toNat_toBitVec]) hidxLt ?_
    let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
    have hlkLt := Nat.lt_trans (hchildLt k.toNat hkLt hidxLt) hcurLt
    refine wp_call_try_lit_ret hTryExt hctx hm rfl rfl hlkLt (UInt32.toNat_toBitVec _) hQ ?_
    fsteps_straight
    have hkSucc := cpc_bv32_succ_val_toNat
      (Nat.lt_of_le_of_lt hkLt (UInt32.toNat_toBitVec nr.a1 ▸ nr.a1.toBitVec.isLt))
    exact ihK (k + (1 : Val i32)) (hkSucc ▸ sub_succ_lt hkLt) (hkSucc ▸ hkLt)

public theorem cpc_arr_verify_ext_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec) :
    ∀ xs m Q X, cpcArrVerifyExtSpec xs m Q X →
      Func.wp Γ cpc_arr_verify_ext_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, saTid, sbTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, _, _, _, _, _, _, hstIn0, hstCert, _, _, _, hstTotN, _, _, _, _, _, _, _, _, _⟩
  have hctx := hact.1; obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm; have hmIC := sep_assoc4_r hm
  dsimp only [Func.wp, cpc_arr_verify_ext_body]
  refine wp_st_ld_totn hmSt ?_; fsteps_straight; fguard_ok herr0 => hsaLt'
  have hsaLt := totn_lt hsaLt' hstTotN
  refine wp_st_ld_totn hmSt ?_; fsteps_straight; fguard_ok herr0 => hsbLt'
  have hsbLt := totn_lt hsbLt' hstTotN
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hsaLt rfl fun anr _ hanr hmNodeA => ?_
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hsbLt rfl fun bnr _ hbnr hmNodeB => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hsaLt) hanr with
    ⟨_, _, _, _, ha0EqA, ha1EqA, _, hopLoA, hopHiA, _, _, _, hInl2BA, _⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hsbLt) hbnr with
    ⟨_, _, _, _, ha0EqB, ha1EqB, _, hopLoB, hopHiB, _⟩
  refine wp_nr_check_opar hmNodeA herr0 fun haSelEq => ?_
  refine wp_nr_check_opar hmNodeB herr0 fun hbSelEq => ?_
  rcases arr_op_ar_of_eq hopLoA hopHiA NodeOp.arraySelect.toUInt16 .inline2 haSelEq with
    ⟨harA, hopA⟩
  rcases arr_op_ar_of_eq hopLoB hopHiB NodeOp.arraySelect.toUInt16 .inline2 hbSelEq with
    ⟨harB, hopB⟩
  have ⟨_, hkLt⟩ := inl2_children_lt (hInl2BA harA) (by rw [hopA]; decide)
  have hkSz := Nat.lt_trans hkLt hsaLt
  refine wp_ld_nr_a0 hmNodeA rfl ?_; rw [ha0EqA]; refine wp_nr_ld_a1 hmNodeA ?_; rw [ha1EqA]
  refine wp_ld_nr_a0 hmNodeB rfl ?_; rw [ha0EqB]; refine wp_nr_ld_a1 hmNodeB ?_; rw [ha1EqB]
  fsteps_straight; fguard_ok herr0 => hkEq'
  have hkEq : anr.a1 = bnr.a1 := UInt32.toBitVec_inj.mp hkEq'
  refine wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := anr.a1.toNat) hkSz
    (UInt32.toNat_toBitVec _) fun knr _ hknr hmNodeK => ?_
  rcases nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hkSz) hknr with
    ⟨_, _, _, _, ha0EqK, ha1EqK, _, hopLoK, hopHiK, _⟩
  refine wp_nr_ld_opar hmNodeK ?_; fsteps_straight; fguard_ok herr0 => hdiffEq
  rcases arr_op_ar_of_eq hopLoK hopHiK NodeOp.arrayDeqDiff.toUInt16 .inline2 hdiffEq with
    ⟨harK, hopK⟩
  refine wp_ld_nr_a0 hmNodeK rfl ?_; rw [ha0EqK]; fsteps_straight; fguard_ok herr0 => hka0Eq
  refine wp_nr_ld_a1 hmNodeK ?_; rw [ha1EqK]; fsteps_straight; fguard_ok herr0 => hka1Eq
  refine wp_call_arr_justify_eq' hJust rfl rfl rfl rfl hstepPtr hact hm fun _ hrAB01 hrABOk => ?_
  fsteps_straight; fguard_ok herr0 => hrABNe
  have habJ : DagArrJustifiesEq d premTerms s.header.concl anr.a0 bnr.a0 true :=
    hrABOk (hrAB01.resolve_left hrABNe)
  refine wp_call_arr_justify_eq' hJust rfl rfl rfl rfl hstepPtr hact hm fun rSab hrSab01 hrSabOk =>
    ?_
  fsteps_straight
  exact hQ rSab hrSab01 fun h1 => ⟨anr.a0, bnr.a0, anr.a1,
    ⟨anr, by rw [hdNodes]; exact hsaLt, hanr, harA, hopA, rfl, rfl⟩,
    ⟨bnr, by rw [hdNodes]; exact hsbLt, hbnr, harB, hopB, rfl, hkEq.symm⟩,
    ⟨knr, by rw [hdNodes]; exact hkSz, hknr, harK, hopK,
     UInt32.toBitVec_inj.mp hka0Eq, UInt32.toBitVec_inj.mp hka1Eq⟩,
    habJ, hrSabOk h1⟩

public theorem cpc_check_array_wp (Γ : Env)
    (hCheckRow1 : Γ.Has "cpc_arr_check_row1" cpcArrCheckRow1Spec)
    (hFindRow2 : Γ.Has "cpc_arr_find_row2_cand" cpcArrFindRow2CandSpec)
    (hVerRow2 : Γ.Has "cpc_arr_verify_row2" cpcArrVerifyRow2Spec)
    (hFindExt : Γ.Has "cpc_arr_find_ext_cand" cpcArrFindExtCandSpec)
    (hVerExt : Γ.Has "cpc_arr_verify_ext" cpcArrVerifyExtSpec) :
    ∀ xs m Q X, cpcCheckArraySpec xs m Q X →
      Func.wp Γ cpc_check_array_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx,
     ws, s, premTerms, F, hstepBase, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, _, _, hstTotN, _,
     _, hshEnd, _, hhdrMatch, _, _, _, _⟩
  have hctx := hact.1
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨_, hopcNatEq, hflagsIff, hconclW, _, _⟩
  have hshConcl : sh.concl = s.header.concl.toBitVec := by rw [hconclW]
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (pos_shl2_lt64 hcertFit hshEnd), BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmIC := sep_assoc4_r hm
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd (len_le64 hcertFit)
    (sep_mid4_front hm)
  obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm
  dsimp only [Func.wp, cpc_check_array_body]
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]; fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  fsteps_straight; fguard_ok herr0 => hflEq
  have hfl0 : s.header.flags = stepFlagNone := hflagsIff.mp hflEq
  fguard_ok herr0 => hopcLo'
  have hopcLo : 0x00B0 ≤ s.header.opc.toNat := by rwa [← hopcNatEq] at hopcLo'
  fguard_ok herr0 => hopcHi'
  have hopcHi : s.header.opc.toNat ≤ 0x00B3 := by rwa [← hopcNatEq] at hopcHi'
  refine wp_st_ld_totn hmSt ?_; fsteps_straight; fguard_ok herr0 => hconclLt'
  have hconclSz : s.header.concl.toNat < p.nodes.size + c.nodesX.size := by
    have h1 := totn_lt hconclLt' hstTotN; rwa [hshConcl, UInt32.toNat_toBitVec] at h1
  have hconclDag : s.header.concl.toNat < (⟨p, c⟩ : DagView).nNodes := hconclSz
  fguard_split hEqB2 hNeB2
  · have hopcRow1 : s.header.opc = StepOp.arraysReadOverWrite1.toUInt16 :=
      UInt16.toNat_inj.mp (opc_eq_of_bv hopcNatEq (by decide) hEqB2)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCheckRow1
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
      hshAddr, hshConcl, hact, hm, fun r hr01 hrOk => ?_⟩
    fsteps_straight; exact hQ r hr01 fun h1 => ⟨hfl0, hconclDag, Or.inl ⟨hopcRow1, hrOk h1⟩⟩
  · have hneRow1 := opc_ne_of_bv hopcNatEq (by decide) hNeB2
    refine wp_join0_same
      (s.header.opc = StepOp.arraysReadOverWrite.toUInt16 ∨
       s.header.opc = StepOp.arraysReadOverWriteContra.toUInt16)
      (fun _ hopcRow2 => ?_) (fun _ hJRow2 => ?_)
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindRow2
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
        hshAddr, hshConcl, hact, hm, fun _ => ?_⟩
      fsteps_straight; fguard_ok herr0; fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerRow2
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
        hshAddr, hact, hm, fun r hr01 hrOk => ?_⟩
      fsteps_straight
      exact hQ r hr01 fun h1 => ⟨hfl0, hconclDag, Or.inr (Or.inl ⟨hopcRow2, _, _, hrOk h1⟩)⟩
    · fsteps_straight; fguard_split hEqB0 hNeB0
      · fsteps_straight
        exact hJRow2 (Or.inl (UInt16.toNat_inj.mp (opc_eq_of_bv hopcNatEq (by decide) hEqB0)))
      · have hneRow := opc_ne_of_bv hopcNatEq (by decide) hNeB0
        fsteps_straight; fguard_split hEqB1 hNeB1
        · fsteps_straight
          exact hJRow2 (Or.inr (UInt16.toNat_inj.mp (opc_eq_of_bv hopcNatEq (by decide) hEqB1)))
        · have hneRowC := opc_ne_of_bv hopcNatEq (by decide) hNeB1
          have hopcExt : s.header.opc = StepOp.arraysExt.toUInt16 :=
            UInt16.toNat_inj.mp (nat_eq_b3 hopcLo hopcHi hneRow hneRowC hneRow1)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindExt
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx,
            by rw [hshConcl, UInt32.toNat_toBitVec]; exact hconclSz, hmIC, fun _ => ?_⟩
          fsteps_straight; fguard_ok herr0; fsteps_straight
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerExt
          refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
            allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
            hshAddr, hact, hm, fun r hr01 hrOk => ?_⟩
          fsteps_straight
          exact hQ r hr01 fun h1 => ⟨hfl0, hconclDag, Or.inr (Or.inr ⟨hopcExt, _, _, hrOk h1⟩)⟩

/-! ## 3. 14-Function `RulesArray` Segment Certificate (`cpcRulesArray_tableImpl`) -/

private theorem has_at_arr {Γ : Env} {specs : List SpecEntry} (h : Γ.Sat specs)
    (k : Nat) {nm : String} {as bs : List Ty} {sp : Spec as bs}
    (hget : specs[k]? = some ⟨nm, as, bs, sp, true⟩) (hxf : sp.XFree) : Γ.Has nm sp :=
  h.has (List.mem_of_getElem? hget) hxf
private theorem has_arr_pool {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec := has_at_arr h 1 rfl (by xfree)
private theorem has_arr_unw {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec := has_at_arr h 2 rfl (by xfree)
private theorem has_arr_liteq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec := has_at_arr h 7 rfl (by xfree)
private theorem has_arr_justeq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_justify_eq" cpcJustifyEqSpec := has_at_arr h 8 rfl (by xfree)

public section

/-- All 14 functions of `cpc_rules_array_fns` satisfy `rulesArraySpecs` (`<= std3`). -/
theorem cpcRulesArray_tableImpl (Γ : Env)
    (hV : Γ.Sat Validate.specs) (hR : Γ.Sat rulesSpecs)
    (hC : Γ.Sat subCcLfkSpecs) (hArr : Γ.Sat rulesArraySpecs) :
    TableImpl Γ cpc_rules_array_fns rulesArraySpecs :=
  ⟨SpecEntry.Impl.of (cpc_arr_or_has_lit_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR) (has_arr_liteq hC)),
   SpecEntry.Impl.of (cpc_arr_justify_eq_wp Γ (has_arr_justeq hC) (has_cpc_node_addr hV)
     (has_arr_liteq hC) (has_cpc_arr_or_has_lit hArr)),
   SpecEntry.Impl.of (cpc_arr_eq_or_just_wp Γ (has_cpc_arr_justify_eq hArr)),
   SpecEntry.Impl.of (cpc_arr_find_pos_eq_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR)),
   SpecEntry.Impl.of (cpc_arr_verify_row1_dir_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR) (has_cpc_arr_justify_eq hArr) (has_cpc_arr_eq_or_just hArr)),
   SpecEntry.Impl.of (cpc_arr_check_row1_wp Γ (has_cpc_node_addr hV)
     (has_cpc_arr_find_pos_eq hArr) (has_cpc_arr_verify_row1_dir hArr)),
   SpecEntry.Impl.of (cpc_arr_match_row2_dir_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR)),
   SpecEntry.Impl.of (cpc_arr_try_row2_lit_wp Γ (has_arr_unw hR) (has_cpc_node_addr hV)
     (has_cpc_arr_match_row2_dir hArr)),
   SpecEntry.Impl.of (cpc_arr_find_row2_cand_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR) (has_cpc_arr_try_row2_lit hArr)),
   SpecEntry.Impl.of (cpc_arr_verify_row2_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR) (has_cpc_arr_match_row2_dir hArr) (has_cpc_arr_justify_eq hArr)),
   SpecEntry.Impl.of (cpc_arr_try_ext_lit_wp Γ (has_arr_unw hR) (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_arr_find_ext_cand_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_arr_pool hR) (has_cpc_arr_try_ext_lit hArr)),
   SpecEntry.Impl.of (cpc_arr_verify_ext_wp Γ (has_cpc_node_addr hV)
     (has_cpc_arr_justify_eq hArr)),
   SpecEntry.Impl.of (cpc_check_array_wp Γ (has_cpc_arr_check_row1 hArr)
     (has_cpc_arr_find_row2_cand hArr) (has_cpc_arr_verify_row2 hArr)
     (has_cpc_arr_find_ext_cand hArr) (has_cpc_arr_verify_ext hArr)),
   trivial⟩

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
