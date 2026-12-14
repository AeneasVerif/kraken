/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
/-!
# FrameCalc WP Proofs: Worklist Closedness, Substitution, & Quantifier Dispatch (`Rules.Helpers3`)
Proves `<= std3` FrameCalc WP soundness (`cpc_term_is_closed_wp`, `cpc_check_subst_iter_wp`,
`cpc_check_dt_quant_wp`) for `Cpc.CheckCore.Src.Rules`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64
  LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire
  LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.CheckCore.Src
  LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
private theorem nat_eq_of_le_lt_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
private theorem nat_eq_of_not_lt_lt_succ {a b : Nat} (h1 : ¬ a < b) (h2 : a < b + 1) : a = b :=
  nat_eq_of_le_lt_succ (Nat.le_of_not_lt h1) h2
private theorem nat_eq_or_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 2) : a = b ∨ a = b + 1 :=
  if h : a < b + 1 then .inl (nat_eq_of_le_lt_succ h1 h) else .inr (nat_eq_of_not_lt_lt_succ h h2)
private theorem nat_add_lt_of_lt_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem nat_sub_shift_lt {sp sk j a1 : Nat} (hsk : sk ≤ a1) (hlo : sp ≤ j) (hhi : j < sp +
    (a1 - sk)) : sk + (j - sp) < a1 :=
  Nat.add_sub_of_le hsk ▸ Nat.add_lt_add_left
    (Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm sp _ ▸ hhi)) sk
private theorem nat_sub_shift_cancel {sp sk j : Nat} (hlo : sp ≤ j) :
    sp + (sk + (j - sp) - sk) = j := by rw [Nat.add_sub_cancel_left, Nat.add_sub_of_le hlo]
private theorem nat_sub_succ_eq {a b c d : Nat} (hlo : a ≤ b) (heq : c = d + (b - a)) :
    c + 1 = d + (b + 1 - a) := by rw [heq, Nat.add_assoc, ← Nat.sub_add_comm hlo]
private theorem nat_two_mul_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem nat_two_mul_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 h)
private theorem nat_two_mul_ne_add1 (a b : Nat) : 2 * a ≠ 2 * b + 1 := fun h => by
  have h1 := congrArg (· % 2) h; simp only [Nat.mul_mod_right, Nat.mul_add_mod] at h1
  exact absurd h1 (by decide)
private theorem nat_two_mul_add1_ne (a b : Nat) : 2 * a + 1 ≠ 2 * b :=
  (nat_two_mul_ne_add1 b a).symm
private theorem nat_mul4_lt_of_lt_le {a b c : Nat} (h1 : a < b) (h2 : 4 * b ≤ c) : 4 * a < c :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by decide)) h2
private theorem nat_mul8_lt_of_lt_le {a b c : Nat} (h1 : a < b) (h2 : 4 * (2 * b) ≤ c) :
    8 * a < c :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by decide)) (Nat.mul_assoc 4 2 b ▸ h2)
private theorem nat_mul8_add4_lt {a b c : Nat} (h1 : a < b) (h2 : 4 * (2 * b) ≤ c) :
    8 * a + 4 < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 8) _) (Nat.le_trans
    (Nat.mul_le_mul_left 8 h1) (Nat.mul_assoc 4 2 b ▸ h2))
private theorem nat_mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
private theorem nat_sub_pos_lt {a b : Nat} (h1 : 0 < a) (h2 : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h1 (by decide)) h2
private theorem nat_add1_sub1 {a i : Nat} (h : 1 ≤ i) : a + 1 + (i - 1) = a + i := by
  rw [Nat.add_assoc, Nat.add_sub_of_le h]
private theorem u32_sub1_toNat {a : BitVec 32} {u : UInt32} (h : a = u.toBitVec) (hge : 1 ≤ u.toNat)
    : (a - (1 : Val i32)).toNat = u.toNat - 1 := by
  change (a - 1#32).toNat = _; rw [h, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [UInt32.toNat_toBitVec]; exact hge)), UInt32.toNat_toBitVec]; rfl
private theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = _; rw [bv64_sub_toNat (b := 1#64) h]; rfl
private theorem pair_set_getD_self {stk : List (BitVec 32)} {k : Nat} {a b : BitVec 32} (h : 2 * k +
    1 < stk.length) : ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * k) 0#32 = a ∧ ((stk.set (2 *
    k) a).set (2 * k + 1) b).getD (2 * k + 1) 0#32 = b :=
  ⟨by rw [cpc_list_getD_set_ne _ _ _ (nat_two_mul_add1_ne k k),
        cpc_list_getD_set_self _ _ _ (Nat.lt_trans (Nat.lt_succ_self _) h)],
   cpc_list_getD_set_self _ _ _ (by rw [List.length_set]; exact h)⟩
private theorem pair_set_getD_ne {stk : List (BitVec 32)} {k j : Nat} {a b : BitVec 32} (hne : j ≠
    k) : ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧
    ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32 :=
  have h2 : 2 * k ≠ 2 * j := fun h => hne (Nat.eq_of_mul_eq_mul_left (by decide) h).symm
  ⟨by rw [cpc_list_getD_set_ne _ _ _ (nat_two_mul_add1_ne k j), cpc_list_getD_set_ne _ _ _ h2],
   by rw [cpc_list_getD_set_ne _ _ _ (fun h => h2 (Nat.add_right_cancel h)),
        cpc_list_getD_set_ne _ _ _ (nat_two_mul_ne_add1 k j)]⟩
private abbrev RDCtx (in0Ptr certPtr : BitVec 64) (in0 cert : List UInt8) (p : Prob)
    (rom : List UInt8) (c : Cert) (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
    (allNodes : Array ValidNodeInfo) :=
  RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes
private abbrev WorkAt (workPtr workLen : BitVec 64) (p : Prob) (c : Cert) (ws : CpcWork) :=
  CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws
private abbrev ScrAt (in0Ptr certPtr workPtr : BitVec 64) (in0 cert : List UInt8) (wl : WorkLayout)
    (remScr capN : Nat) (ws : CpcWork) (F : Mem 64 → Prop) (stk : List (BitVec 32)) :=
  array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
    cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capN ws F
private abbrev MemW (in0Ptr certPtr workPtr workLen : BitVec 64) (in0 cert : List UInt8)
    (p : Prob) (c : Cert) (ws : CpcWork) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ WorkAt workPtr workLen p c ws ⋆ F) m
private noncomputable abbrev dP (p : Prob) (c : Cert) (n : Nat) := (DagView.mk p c).poolForNode n
private noncomputable abbrev dR (p : Prob) (c : Cert) (n : Nat) := (DagView.mk p c).nodeRec? n
private noncomputable abbrev dN (p : Prob) (c : Cert) := (DagView.mk p c).nNodes
private noncomputable abbrev dS (p : Prob) (c : Cert) (n : Nat) := (DagView.mk p c).nodeSortExt n
section DagProjHelpers
variable {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
  {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {nid : Nat} {nr : NodeRec}
private theorem rawDagCtx_nNodes_eq (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
    allNodes) : p.nodes.size = p.header.nNodes.toNat ∧ c.nodesX.size = c.header.nNodesX.toNat :=
  have h := rawDagCtx_inv hctx; ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
private theorem nr_a0_eq (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : dR p c nid = some nr) : (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.1
private theorem nr_a1_eq (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : dR p c nid = some nr) : (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.1
private theorem nr_sort_eq (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : dR p c nid = some nr) : (rawNodeRec in0 cert nid).sort_id = nr.sortId.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.1
private theorem nr_op_ar_decode (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
    allNodes) (hlt : nid < p.nodes.size + c.nodesX.size) (hnr : dR p c nid = some nr) : (∀ (opC :
    UInt16) (arC : ArityCode), (rawNodeRec in0 cert nid).op_ar = BitVec.ofNat 32 (opC.toNat +
    arC.toUInt16.toNat * 65536) ↔ (nr.ar = arC ∧ nr.op = opC)) ∧ (∀ (opC : UInt16), ((rawNodeRec in0
    cert nid).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 opC.toNat ↔ nr.op = opC) ∧ (∀ (arC :
    ArityCode), ((rawNodeRec in0 cert nid).op_ar >>> 16) = BitVec.ofNat 32 arC.toUInt16.toNat ↔
    nr.ar = arC) :=
  have h := nodeRec_bounds_of_rawDagCtx hctx hlt hnr
  cpc_raw_op_ar_decode h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
private theorem nr_inl1_lt (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : dR p c nid = some nr) (har : nr.ar = .inline1) : nr.a0.toNat < nid :=
  ((nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.1 har).1
private theorem nr_inl2_bounds (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
    allNodes) (hlt : nid < p.nodes.size + c.nodesX.size) (hnr : dR p c nid = some nr) (har : nr.ar =
    .inline2) : (nr.op = NodeOp.dtTester.toUInt16 ∧ WfMode.fullDtQuant = .fullDtQuant ∧ nr.a0.toNat
    < (DagView.mk p c).nSyms ∧ nr.a1.toNat < nid) ∨ (nr.op ≠ NodeOp.dtTester.toUInt16 ∧ nr.a0.toNat
    < nid ∧ nr.a1.toNat < nid) :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har
private theorem nr_pool_bounds (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
    allNodes) (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : dR p c nid = some nr) (har : nr.ar = .pooled) :
    nr.a0.toNat + nr.a1.toNat ≤ (dP p c nid).size ∧
    ((nr.op = NodeOp.dtUpdater.toUInt16 ∧ WfMode.fullDtQuant = .fullDtQuant ∧ nr.a1.toNat = 3 ∧ ∀
      (h0 : nr.a0.toNat < (dP p c nid).size) (h1 : nr.a0.toNat + 1 < (dP p c nid).size) (h2 :
      nr.a0.toNat + 2 < (dP p c nid).size), ((dP p c nid)[nr.a0.toNat]'h0).toNat < (DagView.mk p
      c).nSyms ∧ ((dP p c nid)[nr.a0.toNat + 1]'h1).toNat < nid ∧ ((dP p c nid)[nr.a0.toNat +
      2]'h2).toNat < nid) ∨ (nr.op ≠ NodeOp.dtUpdater.toUInt16 ∧ 2 ≤ nr.a1.toNat ∧ ∀ j, j <
      nr.a1.toNat → ∀ (h : nr.a0.toNat + j < (dP p c nid).size), ((dP p c nid)[nr.a0.toNat +
      j]'h).toNat < nid))
    := (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 har
private theorem nr_app_bounds (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
    allNodes) (hlt : nid < p.nodes.size + c.nodesX.size) (hnr : dR p c nid = some nr) (har : nr.ar =
    .symApp) : nr.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (dP p
    c nid).size ∧ ∀ (h0 : nr.a0.toNat < (dP p c nid).size), ((dP p c nid)[nr.a0.toNat]'h0).toNat <
    (DagView.mk p c).nSyms ∧ ∀ j, j < nr.a1.toNat - 1 → ∀ (h : nr.a0.toNat + 1 + j < (dP p c
    nid).size), ((dP p c nid)[nr.a0.toNat + 1 + j]'h).toNat < nid :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 har
end DagProjHelpers
section WpMicro
variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem wp_nr_ld_a1 {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 →
    Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) : wp Γ Q X
    (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_a1 hm rfl hk
private theorem wp_nr_ld_opar {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32
    → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) : wp Γ Q
    X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_opar hm rfl hk
private theorem wp_ld_nr_sort_id {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m)
    (ha : a.val = addr + 12#64) (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk
private theorem wp_nr_ld_sort_id {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val
    i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_sort_id hm rfl hk
private theorem wp_st_ld_u64 (off : Nat) {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {v : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hm : (bytes workPtr st.toBytes ⋆ R) m)
    (hoff : off + 8 ≤ 128) (hslice : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm (BitVec.ofNat 64 off),
      ())⟩ fun p => .load i64 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_load_state_u64 off hm rfl hoff hslice hk
private theorem wp_st_ld_u32 (off : Nat) {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes workPtr st.toBytes ⋆ R) m)
    (hoff : off + 4 ≤ 128) (hslice : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm (BitVec.ofNat 64 off),
      ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_load_state_u32 off hm rfl hoff hslice hk
private theorem wp_peel_p_i64 {J : Cont [i64]} {P : Tup Val [i64] → Mem 64 → Prop}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs} (hJo : ∀ xs mN, P xs mN → J xs mN)
    (hk : ∀ Jn : Cont [i64], (∀ xs mN, P xs mN → Jn xs mN) → wp Γ Q X (entry (Jn, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun p => .jump J (.var p.1, ())) .nil)
      entry) m :=
  wp_join_group P (fun _ xs mN hP => by
    (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
    exact hJo xs mN hP) hk
private theorem wp_cmp_ugt64_j_r {a b : Arg Val i64} {hmC : Ty.bool = i64.mask} {J : Cont []} {eT :
    Expr Val Cont rs} (hJ : J () m) (hk : b.val.toNat < a.val.toNat → wp Γ Q X eT m) : wp Γ Q X
    (.let_ ⟨.cmp .ugt i64 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) eT (.jump J ())) m := by
  c0_hsplit_nobound <;> first | exact hk hc | (c0_hfast_nogrp_nobound; exact hJ)
private theorem wp_jnz_eq_jump0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {J : Cont []} {eF :
    Expr Val Cont rs} (hEq : a.val = b.val → J () m) (hNe : a.val ≠ b.val → wp Γ Q X eF m) : wp Γ Q
    X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) (.jump J ()) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact hEq hc) | exact hNe hc
private theorem wp_cmp_eq32_split {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eT eF : Expr Val
    Cont rs} (hT : a.val = b.val → wp Γ Q X eT m) (hF : a.val ≠ b.val → wp Γ Q X eF m) : wp Γ Q X
    (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) eT eF) m := by
  c0_hsplit_nobound <;> first | exact hT hc | exact hF hc
private theorem wp_cmp_ult32_split {a b : Arg Val i32} {hmC : Ty.bool = i32.mask}
    {eT eF : Expr Val Cont rs} (hT : a.val.toNat < b.val.toNat → wp Γ Q X eT m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) eT eF) m := by
  c0_hsplit_nobound <;> first | exact hT hc | exact hF hc
end WpMicro
section WpMicro64
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {eF : Expr Val Cont [i64]}
private theorem wp_cmp_ne_var_ret0 {x y : Val i32} {hmC : Ty.bool = i32.mask} (herr0 : Q (0#64, ())
    m) (hk : x = y → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool hmC, (.var x, .var y, ())⟩
    fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact herr0) | exact hk hc
private theorem wp_cmp_ne_ret0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} (herr0 : Q (0#64, ())
    m) (hk : a.val = b.val → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool hmC, (a, b, ())⟩
    fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact herr0) | exact hk hc
private theorem wp_cmp_eq_ret0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} (herr0 : Q (0#64, ())
    m) (hk : a.val ≠ b.val → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩
    fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact herr0) | exact hk hc
private theorem wp_cmp_ult32_ret0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} (herr0 : Q (0#64,
    ()) m) (hk : ¬ a.val.toNat < b.val.toNat → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool
    hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact herr0) | exact hk hc
private theorem wp_cmp_uge64_ret0 {a b : Arg Val i64} {hmC : Ty.bool = i64.mask} (herr0 : Q (0#64,
    ()) m) (hk : ¬ b.val.toNat ≤ a.val.toNat → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .uge i64 .bool
    hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact herr0) | exact hk hc
private theorem wp_spack_arr_sort {spA spB aA aB : BitVec 64} {nrA nrB : CpcNodeRec}
    {RA RB : Mem 64 → Prop} {hm1 hm2 : Ty.bool = i64.mask} {hm3 : Ty.bool = i32.mask}
    {body : Expr Val Cont [i64]} (hmA : (bytes aA nrA.toBytes ⋆ RA) m)
    (hmB : (bytes aB nrB.toBytes ⋆ RB) m) (herr0 : Q (0#64, ()) m)
    (hk : spA = spB → ((spA >>> 32) = 4#64 → nrA.sort_id.toNat = nrB.sort_id.toNat) → wp Γ Q X body
      m) : wp Γ Q X (.let_ ⟨.cmp .ne i64 .bool hm1, (.var spA, .var spB, ())⟩ fun p => .jnz (.var
      p.1) (.ret (.imm 0, ())) (.group (sig := [[]]) (fun _ => .cons (fun _ => body) .nil) fun Js =>
      .let_ ⟨.lshr i64, (.var spA, .imm 32, ())⟩ fun p1 => .let_ ⟨.cmp .eq i64 .bool hm2, (.var
      p1.1, .imm 4, ())⟩ fun p2 => .jnz (.var p2.1) (.let_ ⟨.add i64, (.var aA, .imm 12, ())⟩ fun p3
      => .load i32 (.var p3.1) fun ldA => .let_ ⟨.add i64, (.var aB, .imm 12, ())⟩ fun p4 => .load
      i32 (.var p4.1) fun ldB => .let_ ⟨.cmp .ne i32 .bool hm3, (.var ldA, .var ldB, ())⟩ fun p5 =>
            .jnz (.var p5.1) (.ret (.imm 0, ())) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact herr0
  have hsp : spA = spB := hc; refine wp_join0_same ((spA >>> 32) = 4#64 →
    nrA.sort_id.toNat = nrB.sort_id.toNat) (fun _ harr => hk hsp harr) (fun _ hJ => ?_)
  c0_hsplit_nobound
  · refine wp_nr_ld_sort_id hmA (wp_nr_ld_sort_id hmB (wp_cmp_ne_var_ret0 herr0 fun heq => by
      c0_hfast_nogrp_nobound; exact hJ fun _ => congrArg BitVec.toNat heq))
  · c0_hfast_nogrp_nobound; exact hJ fun h4 => absurd h4 hc
private theorem wp_ret_eq0_bool {sp : BitVec 64} {hmC : Ty.bool = i64.mask}
    (h0 : sp.toNat = 0 → Q (1#64, ()) m) (hne : sp.toNat ≠ 0 → Q (0#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil)
      fun Js => .let_ ⟨.cmp .eq i64 .bool hmC, (.var sp, .imm 0, ())⟩ fun p =>
        .jnz (.var p.1) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))) m := by
  refine wp_join_same (ts := [i64]) (fun pr => Q pr m) (fun _ pr h => by
    dsimp (config := { zeta := false }) only [Blocks.get_here]; c0_hfast_nogrp_nobound; exact h)
    fun _ hJ => by
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound; exact hJ (1#64, ()) (h0 (by rw [hc]; rfl))
      · c0_hfast_nogrp_nobound; exact hJ (0#64, ()) (hne fun h => hc (BitVec.eq_of_toNat_eq h))
end WpMicro64
local fc_recipe! fg := "c0_hfast_nogrp_nobound"
local fc_recipe! ld_nr (hm) := "
  first
  | refine wp_nr_ld_opar $hm ?_
  | refine wp_nr_ld_a1 $hm ?_
  | refine wp_nr_ld_sort_id $hm ?_
  | ((try c0_hfast_nogrp_nobound); first
    | refine wp_ld_nr_a0 $hm rfl ?_
    | refine wp_ld_nr_a1 $hm rfl ?_
    | refine wp_ld_nr_opar $hm rfl ?_
    | refine wp_ld_nr_sort_id $hm rfl ?_)"
local fc_recipe! guard_f (ret) := "
  first
  | refine wp_cmp_ne_var_ret0 $ret fun hc => ?_
  | refine wp_cmp_ne_ret0 $ret fun hc => ?_
  | refine wp_cmp_eq_ret0 $ret fun hc => ?_
  | refine wp_cmp_ult32_ret0 $ret fun hc => ?_
  | refine wp_cmp_uge64_ret0 $ret fun hc => ?_
  | (c0_hsplit_nobound
     · c0_hfast_nogrp_nobound; exact $ret)"
local fc_recipe! guard_t (ret) := "
  first
  | refine wp_cmp_ugt64_j_r $ret fun hc => ?_
  | (c0_hsplit_nobound
     rotate_left
     · c0_hfast_nogrp_nobound; exact $ret)"
local fc_recipe! jnz_or (hJ body) := "
  first
  | refine wp_jnz_eq_jump0 (fun hc => $hJ $body) fun _ => ?_
  | (c0_hsplit_nobound
     · c0_hfast_nogrp_nobound; exact $hJ $body)"
local fc_recipe! split1 := "
  first
  | refine wp_cmp_eq32_split (fun hc => ?_) (fun hc => ?_)
  | refine wp_cmp_ult32_split (fun hc => ?_) (fun hc => ?_)
  | c0_hsplit_nobound"

/-! ## 1. `cpc_term_is_closed` WP Proof (`ClosedContOk` Scratch Worklist Invariant) -/
private def ClosedContOk (d : DagView) (root : Nat) (stk : List (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD j 0#32).toNat < d.nNodes) ∧
  ((∀ j < sp, DagTermIsClosed d (stk.getD j 0#32).toNat) → DagTermIsClosed d root)
private abbrev ClosedInv (in0Ptr certPtr workPtr capW : BitVec 64) (in0 cert : List UInt8)
    (p : Prob) (c : Cert) (wl : WorkLayout) (remScr root : Nat) (ws : CpcWork) (F : Mem 64 → Prop)
    (xs : Tup Val [i64]) (mNext : Mem 64) : Prop :=
  xs.1.toNat ≤ capW.toNat ∧ ∃ stkNext : List (BitVec 32), stkNext.length = capW.toNat ∧
    ScrAt in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F stkNext mNext ∧
    ClosedContOk ⟨p, c⟩ root stkNext xs.1.toNat
private theorem closedContOk_init {d : DagView} {root : BitVec 32} {stk0 : List (BitVec 32)} (hlen :
    1 ≤ stk0.length) (hroot : root.toNat < d.nNodes) : ClosedContOk d root.toNat (stk0.set 0 root) 1
    := by
  have h0 : (stk0.set 0 root).getD 0 0#32 = root :=
    cpc_list_getD_set_self stk0 root 0#32 (Nat.lt_of_lt_of_le (by decide) hlen)
  exact ⟨fun j hj => by rw [Nat.lt_one_iff.mp hj, h0]; exact hroot,
    fun hall => by have h := hall 0 (by decide); rwa [h0] at h⟩
private theorem closedContOk_replace_top {d : DagView} {root sp sp' : Nat} {stk stk' : List (BitVec
    32)} (hcont : ClosedContOk d root stk (sp + 1)) (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD j
    0#32 = stk.getD j 0#32) (hbnd : ∀ j, sp ≤ j → j < sp' → (stk'.getD j 0#32).toNat < d.nNodes)
    (hstep : (∀ j, sp ≤ j → j < sp' → DagTermIsClosed d (stk'.getD j 0#32).toNat) → DagTermIsClosed
    d (stk.getD sp 0#32).toNat) : ClosedContOk d root stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then (hpres j hlt).symm ▸ hcont.1 j (Nat.lt_succ_of_lt hlt)
    else hbnd j (Nat.le_of_not_lt hlt) hj,
   fun hall' => hcont.2 fun j hj => if hlt : j < sp then hpres j hlt ▸ hall' j
      (Nat.lt_of_lt_of_le hlt hle)
    else (nat_eq_of_not_lt_lt_succ hlt hj) ▸ hstep fun i _ hhi => hall' i hhi⟩
private theorem closedContOk_push1 {d : DagView} {root sp sp' : Nat} {stk : List (BitVec 32)} {c0 :
    BitVec 32} {c0U : UInt32} (hcont : ClosedContOk d root stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen
    : sp < stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc0Lt : c0U.toNat < d.nNodes) (hmk :
    DagTermIsClosed d c0U.toNat → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    (stk.set sp c0) sp' := by
  subst hsp'; refine closedContOk_replace_top hcont (Nat.le_succ sp) (fun j hj =>
    cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt hj)) (fun j hlo hhi => by
      rw [nat_eq_of_le_lt_succ hlo hhi, cpc_list_getD_set_self _ _ _ hlen, hc0Eq]; exact hc0Lt)
    (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [cpc_list_getD_set_self _ _ _ hlen, hc0Eq] at hc0; exact hmk hc0)
private theorem closedContOk_push2 {d : DagView} {root sp sp' : Nat} {stk : List (BitVec 32)} {c0 c1
    : BitVec 32} {c0U c1U : UInt32} (hcont : ClosedContOk d root stk (sp + 1)) (hsp' : sp' = sp + 2)
    (hlen : sp + 2 ≤ stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc1Eq : c1 = c1U.toBitVec) (hc0Lt :
    c0U.toNat < d.nNodes) (hc1Lt : c1U.toNat < d.nNodes) (hmk : DagTermIsClosed d c0U.toNat →
    DagTermIsClosed d c1U.toNat → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    ((stk.set sp c0).set (sp + 1) c1) sp' := by
  subst hsp'
  have hgd0 : ((stk.set sp c0).set (sp + 1) c1).getD sp 0#32 = c0 := by
    rw [cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self sp)),
      cpc_list_getD_set_self _ _ _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hlen)]
  have hgd1 : ((stk.set sp c0).set (sp + 1) c1).getD (sp + 1) 0#32 = c1 :=
    cpc_list_getD_set_self _ _ _ (by
      rw [List.length_set]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen)
  refine closedContOk_replace_top hcont (Nat.le_add_right sp 2) (fun j hj => by rw
    [cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)), cpc_list_getD_set_ne _ _ _
    (Nat.ne_of_gt hj)]) (fun j hlo hhi => (nat_eq_or_succ hlo hhi).elim
    (fun h => by subst h; rw [hgd0, hc0Eq]; exact hc0Lt)
    (fun h => by subst h; rw [hgd1, hc1Eq]; exact hc1Lt))
    (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))
      have hc1 := hcl (sp + 1) (Nat.le_succ sp) (Nat.lt_succ_self _)
      rw [hgd0, hc0Eq] at hc0; rw [hgd1, hc1Eq] at hc1; exact hmk hc0 hc1)
private theorem closedContOk_push_pool {d : DagView} {root sp spC startK : Nat} {stk stkC : List
    (BitVec 32)} {tid : Nat} {wnr : NodeRec} (hcont : ClosedContOk d root stk (sp + 1)) (hskLe :
    startK ≤ wnr.a1.toNat) (hspC : spC = sp + (wnr.a1.toNat - startK)) (hpoolLe : wnr.a0.toNat +
    wnr.a1.toNat ≤ (d.poolForNode tid).size) (hpres : ∀ j < sp, stkC.getD j 0#32 = stk.getD j 0#32)
    (hpushed : ∀ i, startK ≤ i → i < wnr.a1.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp + (i -
    startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi
    hpoolLe)).toBitVec)) (hchildLt : ∀ i, startK ≤ i → (hhi : i < wnr.a1.toNat) → ((d.poolForNode
    tid)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hhi hpoolLe)).toNat < d.nNodes) (hmk : (∀ k, startK
    ≤ k → k < wnr.a1.toNat → ∀ c, (d.poolForNode tid)[wnr.a0.toNat + k]? = some c → DagTermIsClosed
    d c.toNat) → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root stkC spC := by
  subst hspC; refine closedContOk_replace_top hcont (Nat.le_add_right sp _) hpres
    (fun j hlo hhi => by
      have hiLt := nat_sub_shift_lt hskLe hlo hhi
      have hgd := hpushed (startK + (j - sp)) (Nat.le_add_right _ _) hiLt hiLt
      rw [nat_sub_shift_cancel hlo] at hgd; rw [hgd]; exact hchildLt _ (Nat.le_add_right _ _) hiLt)
    (fun hclosedRange => hmk fun k hlo hhi c hcAt => by
      have hlt := nat_add_lt_of_lt_le hhi hpoolLe
      have hcEq := Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hcAt)
      have hcl := hclosedRange (sp + (k - startK)) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right hlo hhi) sp)
      rwa [hpushed k hlo hhi hhi, hcEq] at hcl)
private def ClosedPoolLoopInv (d : DagView) (scrBase : BitVec 64) (Rscr : Mem 64 → Prop) (stk : List
    (BitVec 32)) (sp1 capN startK tid : Nat) (wnr : NodeRec) (hpoolLe : wnr.a0.toNat + wnr.a1.toNat
    ≤ (d.poolForNode tid).size) (spC : BitVec 64) (kW : BitVec 32) (mI : Mem 64) : Prop :=
  startK ≤ kW.toNat ∧ kW.toNat ≤ wnr.a1.toNat ∧ spC.toNat = sp1 + (kW.toNat - startK) ∧ spC.toNat ≤
    capN ∧ ∃ stkC : List (BitVec 32), stkC.length = capN ∧ (array (t := i32) scrBase stkC ⋆ Rscr) mI
    ∧ (∀ j < sp1, stkC.getD j 0#32 = stk.getD j 0#32) ∧ (∀ i, startK ≤ i → i < kW.toNat → (hi : i <
    wnr.a1.toNat) → stkC.getD (sp1 + (i - startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat +
    i]'(nat_add_lt_of_lt_le hi hpoolLe)).toBitVec))
private theorem closedPoolLoopInv_step {d : DagView} {scrBase : BitVec 64} {Rscr : Mem 64 → Prop}
    {stk stkC : List (BitVec 32)} {sp1 capN startK tid : Nat} {wnr : NodeRec} {hpoolLe :
    wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tid).size} {spC spC' : BitVec 64} {kW kW' : BitVec
    32} {mI' : Mem 64} (hkLo : startK ≤ kW.toNat) (hkLt : kW.toNat < wnr.a1.toNat) (hspCEq :
    spC.toNat = sp1 + (kW.toNat - startK)) (hspCLt : spC.toNat < capN) (hkSucc : kW'.toNat =
    kW.toNat + 1) (hspCSucc : spC'.toNat = spC.toNat + 1) (hstkCLen : stkC.length = capN) (hmI' :
    (array (t := i32) scrBase (stkC.set spC.toNat (((d.poolForNode tid)[wnr.a0.toNat +
    kW.toNat]'(nat_add_lt_of_lt_le hkLt hpoolLe)).toBitVec)) ⋆ Rscr) mI') (hpresC : ∀ j < sp1,
    stkC.getD j 0#32 = stk.getD j 0#32) (hpushedC : ∀ i, startK ≤ i → i < kW.toNat → (hi : i <
    wnr.a1.toNat) → stkC.getD (sp1 + (i - startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat +
    i]'(nat_add_lt_of_lt_le hi hpoolLe)).toBitVec)) :
    ClosedPoolLoopInv d scrBase Rscr stk sp1 capN startK tid wnr hpoolLe spC' kW' mI' :=
  have hsp1LeSpC : sp1 ≤ spC.toNat := hspCEq ▸ Nat.le_add_right sp1 _
  ⟨hkSucc ▸ Nat.le_succ_of_le hkLo, hkSucc ▸ hkLt, hkSucc ▸ hspCSucc ▸ nat_sub_succ_eq hkLo hspCEq,
   hspCSucc ▸ hspCLt, _, (by rw [List.length_set, hstkCLen]), hmI',
   fun j hj => (cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hsp1LeSpC))).trans
     (hpresC j hj),
   fun i hlo hhi hiA1 => if hilt : i < kW.toNat then
      (cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (hspCEq ▸ Nat.add_lt_add_left
        (Nat.sub_lt_sub_right hlo hilt) sp1))).trans (hpushedC i hlo hilt hiA1)
    else by
      have hiEq := nat_eq_of_not_lt_lt_succ hilt (hkSucc ▸ hhi)
      subst hiEq; rw [← hspCEq, cpc_list_getD_set_self _ _ _ (hstkCLen ▸ hspCLt)]⟩
private noncomputable abbrev closedPoolLoopExpr (nrAddr capArg scrArg pbaseArg sp1Arg : Arg Val i64)
    (skArg : Arg Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]]) (fun Js_2 => .cons (fun p =>
    .let_ ⟨.add i64, (nrAddr, .imm 4, ())⟩ fun p_30 => .load i32 (.var p_30.1) fun ld =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.1, .var ld, ())⟩ fun p_31 => .jnz (.var p_31.1) (.let_
      ⟨.cmp .uge i64 .bool rfl, (.var p.1, capArg, ())⟩ fun p_32 => .jnz (.var p_32.1) (.ret (.imm
      0, ())) (.let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p_33 => .let_ ⟨.add i64, (scrArg, .var
      p_33.1, ())⟩ fun p_34 => .load i32 nrAddr fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun
      p_35 => .let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p_36 => .let_ ⟨.add i64, (.var p_35.1, .var
      p_36.1, ())⟩ fun p_37 => .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (pbaseArg, .var
      p_37.1, ()) fun p_38 => .store (.var p_38.1) (.var p_34.1) (.let_ ⟨.add i64, (.var p.1, .imm
      1, ())⟩ fun p_39 => .let_ ⟨.add i32, (.var p.2.1, .imm 1, ())⟩ fun p_40 => .jump Js_2.1 (.var
      p_39.1, .var p_40.1, ())))) (.jump Jexit (.var p.1, ()))) .nil)
    fun Js => .jump Js.1 (sp1Arg, skArg, ())
private theorem wp_closed_pool_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64} (hRd32 :
    Γ.Has "cpc_rd_u32" cpcRdU32Spec) {in0Ptr certPtr workPtr capW sp1 : BitVec 64} {in0 cert : List
    UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array
    (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {wl : WorkLayout} {remScr root startK tid :
    Nat} {ws : CpcWork} {F : Mem 64 → Prop} {stk : List (BitVec 32)} {wnr : NodeRec} {skArg : Arg
    Val i32} {Jexit : Cont [i64]} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
    allNodes) (htidLt : tid < p.nodes.size + c.nodesX.size) (hskVal : skArg.val.toNat = startK)
    (hskLe : startK ≤ wnr.a1.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat) (h4capFit : 4 * capW.toNat <
    2 ^ 64) (hstkLen : stk.length = capW.toNat) (hmL : ScrAt in0Ptr certPtr workPtr in0 cert wl
    remScr capW.toNat ws F stk mL) (hcont1 : ClosedContOk ⟨p, c⟩ root stk (sp1.toNat + 1)) (ha0Eq :
    (rawNodeRec in0 cert tid).a0 = wnr.a0.toBitVec) (ha1Eq : (rawNodeRec in0 cert tid).a1 =
    wnr.a1.toBitVec) (hpoolLeD : wnr.a0.toNat + wnr.a1.toNat ≤ (dP p c tid).size) (hret0 : ∀ {m' :
    Mem 64} {stk' : List (BitVec 32)}, stk'.length = capW.toNat → ScrAt in0Ptr certPtr workPtr in0
    cert wl remScr capW.toNat ws F stk' m' → Q (0#64, ()) m') (hJsp : ∀ xs mNext, ClosedInv in0Ptr
    certPtr workPtr capW in0 cert p c wl remScr root ws F xs mNext → Jexit xs mNext) (hchildLt : ∀
    i, startK ≤ i → (hhi : i < wnr.a1.toNat) → ((dP p c tid)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le
    hhi hpoolLeD)).toNat < dN p c) (hmk : (∀ k, startK ≤ k → k < wnr.a1.toNat → ∀ c0, (dP p c
    tid)[wnr.a0.toNat + k]? = some c0 → DagTermIsClosed ⟨p, c⟩ c0.toNat) → DagTermIsClosed ⟨p, c⟩
    (stk.getD sp1.toNat 0#32).toNat) : wp Γ Q X (closedPoolLoopExpr (.var (rawNodeAddr in0Ptr
    certPtr in0 cert tid)) (.var capW) (.var (workPtr + BitVec.ofNat 64 wl.scratchOff)) (.var
    (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid)) in0Ptr certPtr in0 cert))
    (.var sp1) skArg Jexit) mL := by
  refine wp_loop_inv_mu (ts := [i64, i32]) (fun pr mI => ClosedPoolLoopInv ⟨p, c⟩ (workPtr +
    BitVec.ofNat 64 wl.scratchOff) (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr
    capW.toNat ws F) stk sp1.toNat capW.toNat startK tid wnr hpoolLeD pr.1 pr.2.1 mI) (fun pr =>
    wnr.a1.toNat - pr.2.1.toNat) (fun _ hJI => by
      frecipe fg; exact hJI (sp1, skArg.val, ()) mL
        ⟨hskVal ▸ Nat.le_refl _, hskVal ▸ hskLe, by rw [hskVal, Nat.sub_self, Nat.add_zero],
         hsp1Le, stk, hstkLen, hmL, fun _ _ => rfl,
         fun _ h1 h2 _ => absurd (hskVal ▸ h2) (Nat.not_lt_of_ge h1)⟩)
    (fun _ pr mI hI ihI => by
      rcases pr with ⟨spC, kW, ⟨⟩⟩
      rcases hI with ⟨hkLo, hkLe, hspCEq, hspCLe, stkC, hstkCLen, hmI, hpresC, hpushedC⟩
      dsimp (config := { zeta := false }) only [Blocks.get_here]
      rcases cpcWorkRestFrame_node hctx htidLt hmI with ⟨_, _, _, hmNodeI⟩
      frecipe fg; refine wp_ld_nr_a1 hmNodeI rfl ?_; frecipe split1
      · have hkLt : kW.toNat < wnr.a1.toNat := by
          have h1 : kW.toNat < (rawNodeRec in0 cert tid).a1.toNat := hc
          rwa [ha1Eq, UInt32.toNat_toBitVec] at h1
        frecipe guard_f (hret0 hstkCLen hmI); have hspCLtCap : spC.toNat < capW.toNat :=
          Nat.lt_of_not_ge hc
        rcases cpcWorkRestFrame_node hctx htidLt hmI with ⟨_, _, hmDagI0, hmNodeI0⟩
        frecipe fg; refine wp_ld_nr_a0 hmNodeI0 rfl ?_; frecipe fg
        refine wp_call_rd_pool_at hRd32 hctx hmDagI0 rfl (idx := wnr.a0.toNat + kW.toNat)
          ((cpc_bv64_sw_add_toNat _ _).trans (by rw [ha0Eq, UInt32.toNat_toBitVec]))
          (nat_add_lt_of_lt_le hkLt hpoolLeD) ?_
        refine wp_store_array32 hmI (i := spC.toNat) (congrArg (_ + ·) (cpc_bv64_mul4_eq_ofNat
          (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hspCLtCap (by decide)) h4capFit)))
          (hstkCLen ▸ hspCLtCap) fun mI' hmI' => ?_
        have hkSucc := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hkLt wnr.a1.toBitVec.isLt)
        have hspCSucc := bv64_add1_val_toNat (x := spC) (Nat.lt_of_le_of_lt hspCLtCap capW.isLt)
        frecipe fg; exact ihI (spC + (1 : Val i64), kW + (1 : Val i32), ()) mI'
          (by dsimp only; rw [hkSucc]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
          (closedPoolLoopInv_step hkLo hkLt hspCEq hspCLtCap hkSucc hspCSucc hstkCLen hmI'
            hpresC hpushedC)
      · have hkEq := Nat.le_antisymm hkLe (Nat.le_of_not_lt (by
          have h1 : ¬ kW.toNat < (rawNodeRec in0 cert tid).a1.toNat := hc; rwa [ha1Eq] at h1))
        frecipe fg; exact hJsp (spC, ()) mI ⟨hspCLe, stkC, hstkCLen, hmI,
          closedContOk_push_pool (spC := spC.toNat) hcont1 hskLe (hkEq ▸ hspCEq) hpoolLeD hpresC
            (fun i h1 _ h3 => hpushedC i h1 (hkEq.symm ▸ h3) h3) hchildLt hmk⟩)
public theorem cpc_term_is_closed_wp (Γ : Env) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPoolBase : Γ.Has
    "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) : ∀ xs m Q
    X, cpcTermIsClosedSpec xs m Q X → Func.wp Γ cpc_term_is_closed_body xs m Q X := by
  rintro ⟨workPtr, rootTid, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
    c, allSorts, allSyms, allNodes, ws, F, hctx, hwFit, hwlLe, hstEq, hrootLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; rcases cpc_workScratch_setup hctx hwlLe hstEq with
    ⟨_, hstIn0, hstCert, hstWorkLen, _, hstScrOff, _, _, hremLt64, hcapNat, _⟩
  let capW : BitVec 64 := (workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Val i64)
  change capW.toNat = remScr / 4 at hcapNat; rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩
  unfold Func.wp cpc_term_is_closed_body; refine wp_load_state_0 hmSt0 rfl ?_; rw [hstIn0]
  refine wp_st_ld_u64 16 hmSt0 (by decide) ws.state.slice_cert_ptr ?_; rw [hstCert]
  refine wp_st_ld_u64 40 hmSt0 (by decide) ws.state.slice_work_len ?_; rw [hstWorkLen]
  refine wp_st_ld_u64 72 hmSt0 (by decide) ws.state.slice_scratch_off ?_; rw [hstScrOff]
  frecipe guard_f (hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide)))
  clear hmSt0; have hcapGe8 : 8 ≤ capW.toNat := Nat.le_of_not_lt hc
  have h4capLe : 4 * capW.toNat ≤ remScr := hcapNat ▸ Nat.mul_div_le remScr 4
  have h4capFit : 4 * capW.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h4capLe hremLt64
  have hremLe64 := Nat.le_of_lt hremLt64
  obtain ⟨stk0, hstk0Len, hmScr0⟩ := cpcWork_carve_scratch32 h4capLe hremLe64 hm; clear hm
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let Rscr := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F
  have hret0 : ∀ {m' : Mem 64} {stk : List (BitVec 32)}, stk.length = capW.toNat → (array (t := i32)
    scrBase stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' => hQ 0#64 _ (Or.inl rfl)
    (cpcWork_restore_scratch32 h4capLe hremLe64 hlen hm') (fun h => absurd h (by decide))
  rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hmStInit⟩
  refine wp_st_ld_u64 72 hmStInit (by decide) ws.state.slice_scratch_off ?_
  rw [hstScrOff]; clear hmStInit; frecipe fg
  refine wp_store_array32 hmScr0 (i := 0) (by dsimp [Arg.val])
    (hstk0Len ▸ Nat.lt_of_lt_of_le (by decide) hcapGe8) fun m1 hmScr1 => ?_
  clear hmScr0; rcases cpcWorkRestFrame_state hmScr1 with ⟨_, hmSt1⟩
  refine wp_st_ld_u32 108 hmSt1 (by decide) ws.state.slice_total_nodes ?_; clear hmSt1
  let Psp := ClosedInv in0Ptr certPtr workPtr capW in0 cert p c wl remScr rootTid.toNat ws F
  frecipe fg; refine wp_loop_inv_mu (ts := [i64, i64]) (fun pr mL => Psp (pr.1, ()) mL)
    (fun pr => pr.2.1.toNat) (fun J hJ => by
      frecipe fg; exact hJ (1#64, _, ()) m1 ⟨Nat.le_trans (by decide : 1 ≤ 8) hcapGe8,
        stk0.set 0 rootTid, (by rw [List.length_set, hstk0Len]), hmScr1,
        closedContOk_init (hstk0Len ▸ Nat.le_trans (by decide : 1 ≤ 8) hcapGe8) hrootLt⟩)
    (fun J pr mL hL ih => ?_)
  rcases pr with ⟨sp, budget, ⟨⟩⟩; rcases hL with ⟨hspLeCap, stk, hstkLen, hmL, hcont⟩
  (try dsimp (config := { zeta := false }) only [Blocks.get]); refine wp_join0_same_unit
    (fun _ => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); exact wp_ret_eq0_bool
        (fun hz => hQ 1#64 mL (Or.inr rfl) (cpcWork_restore_scratch32 h4capLe hremLe64 hstkLen hmL)
          fun _ => hcont.2 fun j hj => absurd (hz ▸ hj) (Nat.not_lt_zero _))
        (fun _ => hret0 hstkLen hmL)) (fun _ hJexit => ?_)
  frecipe guard_t hJexit; have hspPos : 0 < sp.toNat := hc
  frecipe guard_t hJexit; have hbudPos : 0 < budget.toNat := hc
  let sp1 : BitVec 64 := sp - (1 : Val i64); let bud1 : BitVec 64 := budget - (1 : Val i64)
  have hsp1Nat := bv64_sub1_toNat hspPos; have hbud1Nat := bv64_sub1_toNat hbudPos
  have hsp1LtCap : sp1.toNat < capW.toNat := hsp1Nat ▸ nat_sub_pos_lt hspPos hspLeCap
  have hsp1LeCap := Nat.le_of_lt hsp1LtCap; have hsp1LtLen := hstkLen ▸ hsp1LtCap
  have hcont1 : ClosedContOk d rootTid.toNat stk (sp1.toNat + 1) :=
    (hsp1Nat ▸ Nat.sub_add_cancel hspPos).symm ▸ hcont
  have h4sp1Fit : 4 * sp1.toNat < 2 ^ 64 := nat_mul4_lt_of_lt_le hsp1LtCap (Nat.le_of_lt h4capFit)
  frecipe fg; refine wp_load_array32 hmL (i := sp1.toNat)
    (congrArg (scrBase + ·) (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen ?_
  let tidW := stk[sp1.toNat]'hsp1LtLen
  have htidGetD : stk.getD sp1.toNat 0#32 = tidW := list_getD_eq_getElem stk 0#32 hsp1LtLen
  have htidLt : tidW.toNat < p.nodes.size + c.nodesX.size := by
    rw [← htidGetD]; exact hcont1.1 sp1.toNat (Nat.lt_succ_self _)
  rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩
  frecipe fg; refine wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl htidLt rfl ?_
  frecipe guard_f (hret0 hstkLen hmL); have hnotVar : dagIsVarSymNodeB d tidW.toNat = false :=
    Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ hc) (by decide)
  frecipe fg
  refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl htidLt rfl fun wnr _ hwnr hmNode => ?_
  let nr := rawNodeRec in0 cert tidW.toNat
  rcases nr_op_ar_decode hctx htidLt hwnr with ⟨_, hopIff, harIff⟩
  frecipe ld_nr hmNode; frecipe ld_nr hmNode; frecipe guard_f (hret0 hstkLen hmL)
  have hnotForall : wnr.op ≠ NodeOp.forallOp.toUInt16 := fun he => hc ((hopIff _).mpr he)
  frecipe guard_f (hret0 hstkLen hmL)
  have hnotExists : wnr.op ≠ NodeOp.existsOp.toUInt16 := fun he => hc ((hopIff _).mpr he)
  frecipe fg; refine LeanQbe.T.wp_join_group Psp (fun _ pr mNext hP => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe fg
      exact ih (pr.1, bud1, ()) mNext (hbud1Nat ▸ Nat.sub_lt hbudPos (by decide)) hP)
    (fun _ hJsp => ?_); frecipe split1
  · have har1 : wnr.ar = .inline1 := (harIff .inline1).mp hc
    have ha0Lt : wnr.a0.toNat < d.nNodes := Nat.lt_trans (nr_inl1_lt hctx htidLt hwnr har1) htidLt
    frecipe guard_f (hret0 hstkLen hmL); frecipe ld_nr hmNode
    refine wp_store_array32 hmL (i := sp1.toNat)
      (congrArg (scrBase + ·) (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen fun mL' hmL' => ?_
    have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1LtCap capW.isLt)
    frecipe fg; exact hJsp (sp1 + (1 : Val i64), ()) mL' ⟨hsp1Succ ▸ hsp1LtCap, stk.set sp1.toNat
      nr.a0, (by rw [List.length_set, hstkLen]), hmL',
      closedContOk_push1 hcont1 hsp1Succ hsp1LtLen (nr_a0_eq hctx htidLt hwnr) ha0Lt fun hc0 => by
        rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
          (fun _ => hc0) (fun h _ => nomatch har1 ▸ h) (fun h _ => nomatch har1 ▸ h)
          (fun h _ => nomatch har1 ▸ h) (fun h => nomatch har1 ▸ h) (fun h => nomatch har1 ▸ h)⟩
  · have hneInl1 : wnr.ar ≠ .inline1 := fun he => hc ((harIff .inline1).mpr he)
    refine wp_peel_p_i64 hJsp fun _ hJsp2 => ?_; frecipe split1
    · have har2 : wnr.ar = .inline2 := (harIff .inline2).mp hc
      have hInl2B := nr_inl2_bounds hctx htidLt hwnr har2
      refine wp_peel_p_i64 hJsp2 fun _ hJsp2T => ?_; frecipe split1
      · have hopT : wnr.op = NodeOp.dtTester.toUInt16 := (hopIff _).mp hc
        have ha1Lt : wnr.a1.toNat < d.nNodes := hInl2B.elim (fun h => Nat.lt_trans h.2.2.2 htidLt)
          (fun h => absurd hopT h.1)
        frecipe guard_f (hret0 hstkLen hmL); frecipe ld_nr hmNode
        refine wp_store_array32 hmL (i := sp1.toNat)
          (congrArg (scrBase + ·) (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen fun mL' hmL' => ?_
        have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1LtCap capW.isLt)
        frecipe fg; exact hJsp2T (sp1 + (1 : Val i64), ()) mL' ⟨hsp1Succ ▸ hsp1LtCap, stk.set
          sp1.toNat nr.a1, (by rw [List.length_set, hstkLen]), hmL',
          closedContOk_push1 hcont1 hsp1Succ hsp1LtLen (nr_a1_eq hctx htidLt hwnr) ha1Lt fun hc1 =>
            by rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
                (fun h => nomatch har2 ▸ h) (fun _ _ => hc1) (fun _ hne => absurd hopT hne)
                (fun _ hne => absurd hopT hne) (fun h => nomatch har2 ▸ h)
                (fun h => nomatch har2 ▸ h)⟩
      · have hopNT : wnr.op ≠ NodeOp.dtTester.toUInt16 := fun he => hc ((hopIff _).mpr he)
        have ha01Lt : wnr.a0.toNat < d.nNodes ∧ wnr.a1.toNat < d.nNodes := hInl2B.elim (fun h =>
          absurd h.1 hopNT) (fun h => ⟨Nat.lt_trans h.2.1 htidLt, Nat.lt_trans h.2.2 htidLt⟩)
        frecipe guard_f (hret0 hstkLen hmL)
        have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1LtCap capW.isLt)
        have hsp1Add2 := bv64_add2_val_toNat (x := sp1) (Nat.lt_of_le_of_lt (Nat.add_le_add_right
          hsp1LtCap 1) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt
          (Nat.lt_of_mul_lt_mul_left (a := 4) (Nat.lt_of_lt_of_le h4capFit (by decide) : 4 *
          capW.toNat < 4 * 2 ^ 62))) 1) (by decide)))
        have hsp2LeCap : sp1.toNat + 2 ≤ capW.toNat := by
          have h1 : ¬ capW.toNat < (sp1 + (2 : Val i64)).toNat := by
            dsimp only [capW, wl, sp1]; rw [BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_add_mod]
            exact hc
          rw [hsp1Add2] at h1; exact Nat.le_of_not_lt h1
        frecipe ld_nr hmNode; refine wp_store_array32 hmL (i := sp1.toNat)
          (congrArg (scrBase + ·) (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen fun mL1 hmL1 => ?_
        rcases cpcWorkRestFrame_node hctx htidLt hmL1 with ⟨_, _, _, hmNode1⟩; frecipe ld_nr hmNode1
        have hsp1p1LtCap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsp2LeCap
        refine wp_store_array32 hmL1 (i := sp1.toNat + 1) (congrArg (scrBase + ·)
          ((cpc_bv64_mul4_eq_ofNat (by
            dsimp only [Arg.val, lift2]; rw [hsp1Add1]
            exact nat_mul4_lt_of_lt_le hsp1p1LtCap (Nat.le_of_lt h4capFit))).trans
          (by dsimp only [Arg.val, lift2]; rw [hsp1Add1])))
          (by rw [List.length_set, hstkLen]; exact hsp1p1LtCap) fun mL2 hmL2 => ?_
        frecipe fg; exact hJsp2T (sp1 + (2 : Val i64), ()) mL2 ⟨hsp1Add2 ▸ hsp2LeCap, _,
          (by rw [List.length_set, List.length_set, hstkLen]), hmL2,
          closedContOk_push2 hcont1 hsp1Add2 (hstkLen ▸ hsp2LeCap) (nr_a0_eq hctx htidLt hwnr)
            (nr_a1_eq hctx htidLt hwnr) ha01Lt.1 ha01Lt.2 fun hc0 hc1 => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
              (fun h => nomatch har2 ▸ h) (fun _ he => absurd he hopNT) (fun _ _ => hc0)
              (fun _ _ => hc1) (fun h => nomatch har2 ▸ h) (fun h => nomatch har2 ▸ h)⟩
    · have hneInl2 : wnr.ar ≠ .inline2 := fun he => hc ((harIff .inline2).mpr he)
      refine wp_peel_p_i64 hJsp2 fun _ hJsp3 => ?_; frecipe split1
      · have harA : wnr.ar = .symApp := (harIff .symApp).mp hc
        rcases nr_app_bounds hctx htidLt hwnr harA with ⟨_, ha1Ge2, hpoolLeD, hchildrenA⟩
        frecipe fg; refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
        exact wp_closed_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx htidLt (startK := 1) rfl
          (Nat.le_trans (by decide) ha1Ge2) hsp1LeCap h4capFit hstkLen hmL hcont1 (nr_a0_eq hctx
          htidLt hwnr) (nr_a1_eq hctx htidLt hwnr) hpoolLeD hret0 hJsp3 (fun i hlo hhi => by
            have hlt1 := nat_add_lt_of_lt_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2)
              hpoolLeD
            have h1 := (hchildrenA hlt1).2 (i - 1) (Nat.sub_lt_sub_right hlo hhi)
              (nat_add1_sub1 hlo ▸ nat_add_lt_of_lt_le hhi hpoolLeD)
            have hEq : (d.poolForNode tidW.toNat)[wnr.a0.toNat + 1 + (i - 1)]'(nat_add1_sub1 hlo ▸
                nat_add_lt_of_lt_le hhi hpoolLeD) =
                (d.poolForNode tidW.toNat)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hhi hpoolLeD) :=
              by congr 1; exact nat_add1_sub1 hlo
            exact Nat.lt_trans (hEq ▸ h1) htidLt)
          (fun hargs => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
              (fun h => nomatch harA ▸ h) (fun h _ => nomatch harA ▸ h)
              (fun h _ => nomatch harA ▸ h) (fun h _ => nomatch harA ▸ h)
              (fun _ => hargs) (fun h => nomatch harA ▸ h))
      · have hneApp : wnr.ar ≠ .symApp := fun he => hc ((harIff .symApp).mpr he)
        refine wp_peel_p_i64 hJsp3 fun _ hJsp4 => ?_; frecipe split1
        · have harP : wnr.ar = .pooled := (harIff .pooled).mp hc
          rcases nr_pool_bounds hctx htidLt hwnr harP with ⟨hpoolLeD, hpCases⟩
          frecipe fg; refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
          let startK : Nat := if wnr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
          frecipe fg; refine wp_join_same (ts := [i32]) (fun pr => pr.1.toNat = startK ∧ startK ≤
            wnr.a1.toNat) (fun _ pr hsk => by
              rcases pr with ⟨skW, ⟨⟩⟩; rcases hsk with ⟨hskVal, hskLeA1⟩
              (try dsimp (config := { zeta := false }) only [Blocks.get])
              exact wp_closed_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx htidLt hskVal
                hskLeA1 hsp1LeCap h4capFit hstkLen hmL hcont1 (nr_a0_eq hctx htidLt hwnr)
                (nr_a1_eq hctx htidLt hwnr) hpoolLeD hret0 hJsp4 (fun i hlo hhi => by
                  rcases hpCases with ⟨hopU, _, ha13, hupdB⟩ | ⟨_, _, hgenB⟩
                  · have hsk1 : startK = 1 := by simp [startK, hopU]
                    have hlo1 : 1 ≤ i := hsk1 ▸ hlo; have hhi3 : i < 3 := ha13 ▸ hhi
                    rcases hupdB (nat_add_lt_of_lt_le (ha13 ▸ (by decide : 0 < 3)) hpoolLeD)
                      (nat_add_lt_of_lt_le (ha13 ▸ (by decide : 1 < 3)) hpoolLeD)
                      (nat_add_lt_of_lt_le (ha13 ▸ (by decide : 2 < 3)) hpoolLeD) with ⟨_, hb1, hb2⟩
                    rcases nat_eq_or_succ hlo1 hhi3 with rfl | rfl
                    · exact Nat.lt_trans hb1 htidLt
                    · exact Nat.lt_trans hb2 htidLt
                  · exact Nat.lt_trans (hgenB i hhi (nat_add_lt_of_lt_le hhi hpoolLeD)) htidLt)
                (fun hpargs => by
                  rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
                    (fun h => absurd h hneInl1) (fun h _ => absurd h hneInl2)
                    (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2)
                    (fun h => absurd h hneApp) (fun _ => hpargs)))
            (fun _ hJsk => by
              frecipe split1
              · have hopU : wnr.op = NodeOp.dtUpdater.toUInt16 := (hopIff _).mp hc
                have hsk1 : startK = 1 := by simp [startK, hopU]
                have ha13 : 1 ≤ wnr.a1.toNat :=
                  hpCases.elim (fun h => h.2.2.1 ▸ (by decide)) (fun h => absurd hopU h.1)
                frecipe fg; exact hJsk (1#32, ()) ⟨hsk1.symm, hsk1 ▸ ha13⟩
              · have hnotU : wnr.op ≠ NodeOp.dtUpdater.toUInt16 := fun he => hc ((hopIff _).mpr he)
                have hsk0 : startK = 0 := by
                  simp [startK, Bool.eq_false_iff.mpr fun h => hnotU (beq_iff_eq.mp h)]
                frecipe fg; exact hJsk (0#32, ()) ⟨hsk0.symm, hsk0 ▸ Nat.zero_le _⟩)
        · have hnePool : wnr.ar ≠ .pooled := fun he => hc ((harIff .pooled).mpr he)
          frecipe fg
          exact hJsp4 (sp1, ()) mL ⟨hsp1LeCap, stk, hstkLen, hmL, closedContOk_replace_top hcont1
            (Nat.le_refl _) (fun _ _ => rfl) (fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1))
            (fun _ => by
              rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
                (fun h => absurd h hneInl1) (fun h _ => absurd h hneInl2)
                (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2)
                (fun h => absurd h hneApp) (fun h => absurd h hnePool))⟩
/-! ## 2. `cpc_check_dt_quant` WP Proof (`cpcCheckDtQuantSpec`) -/
private theorem step_arg0_eq_of_bv {cert : List UInt8} {a0 q : UInt32} {w1 w2 : Nat}
    {v : BitVec 32} (ha0 : a0 = UInt32.ofNat (u32AtBytes cert w1)) (hw : w1 = w2)
    (heq : BitVec.ofNat 32 (u32AtBytes cert w2) = v) (hv : v.toNat = q.toNat) : a0 = q := by
  rw [ha0, hw]; apply UInt32.toNat_inj.mp; have h2 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at h2
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]; exact h2.trans hv
private theorem wp_rd_step_word {rs : List Ty} {Γ : Env} {Q' : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {certPtr stepBase : BitVec 64} {cert : List UInt8}
    {stepWordOff w : Nat} {R : Mem 64 → Prop} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr
    Val Cont rs} (hbase : aBase.val = stepBase) (hstepBase4 : stepBase = certPtr + BitVec.ofNat 64
    (4 * stepWordOff)) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hmCert : (bytes certPtr
    cert ⋆ R) m) (hbnd : 4 * (stepWordOff + w) + 4 ≤ cert.length) (hword : aWord.val.toNat = w) (hk
    : wp Γ Q' X (k (BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + w)), ())) m) : wp Γ Q' X (.call
    (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  exact ⟨certPtr, cert, stepWordOff, R, hbase.trans hstepBase4, hcertFit,
    by rwa [hword], hmCert, by rwa [hword]⟩
section DtDagPriv
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {in0Ptr in0Len certPtr certLen workPtr workLen stepBase : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
  {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
  {ws : CpcWork} {F : Mem 64 → Prop}
private theorem wp_call_subst_iter (hSubst : Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec)
    {aWork aBase aTidx : Arg Val i64} {aQ aInst : Arg Val i32} {qN instN tidxN : Nat}
    {wqnr : NodeRec} {targs : List UInt32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hwFit : workPtr.toNat
      + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
      p c ws.state.cur_depth)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff) (hm : MemW in0Ptr
      certPtr workPtr workLen in0 cert p c ws F m)
    (haW : aWork.val = workPtr) (haB : aBase.val = stepBase) (haQ : aQ.val.toNat = qN)
    (haI : aInst.val.toNat = instN) (haT : aTidx.val.toNat = tidxN)
    (hqL : qN < p.nodes.size + c.nodesX.size) (hiL : instN < p.nodes.size + c.nodesX.size)
    (hwq : dR p c qN = some wqnr) (har : wqnr.ar = .pooled)
    (hqop : wqnr.op = NodeOp.forallOp.toUInt16 ∨ wqnr.op = NodeOp.existsOp.toUInt16)
    (hge : 2 ≤ wqnr.a1.toNat)
    (hbnd : 4 * (c.header.layout.stepOff / 4 + tidxN + (wqnr.a1.toNat - 1)) ≤ cert.length)
    (ht : targs = ((List.range (wqnr.a1.toNat - 1)).map fun j =>
      UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + tidxN + j))))
    (hk : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) → MemW in0Ptr certPtr workPtr
      workLen in0 cert p c ws F m' →
      (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qN instN targs) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32, i64, i64]) (bs := [i64]) "cpc_check_subst_iter"
      (aWork, aQ, aInst, aBase, aTidx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haB]; apply hSubst
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
    allNodes, ws, wqnr, targs, F, hctx, hwFit, hwlLe, hstEq, hstepBase, by rwa [haQ],
    by rwa [haI], by rwa [haQ], har, hqop, hge, by rwa [haT], by rwa [haT], hm, ?_⟩
  rw [haQ, haI]; exact hk
private theorem step_word_pos_lt64 {sw pos k len : Nat} (h : 4 * (sw + (pos + k)) ≤ len)
    (hlen : len < 2 ^ 64) : pos + k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) h)) hlen
private theorem step_word_rd_bnd {sw pos np na k len : Nat} (hnext : 4 * (sw + pos + 4 + np + na) ≤
    len) (hk : k + 1 ≤ 4 + np + na) : 4 * (sw + (pos + k)) + 4 ≤ len := by
  have h1 : sw + (pos + k) + 1 ≤ sw + pos + 4 + np + na := by
    rw [← Nat.add_assoc sw pos k, Nat.add_assoc (sw + pos) k 1, Nat.add_assoc (sw + pos) 4 np,
      Nat.add_assoc (sw + pos) (4 + np) na]; exact Nat.add_le_add_left hk (sw + pos)
  exact Nat.le_trans (Nat.mul_le_mul_left 4 h1) hnext
private theorem step_word_targs_bnd {sw pos np na k n len : Nat} (hnext : 4 * (sw + pos + 4 + np +
    na) ≤ len) (hkn : k + n ≤ 4 + np + na) : 4 * (sw + (pos + k) + n) ≤ len := by
  have h1 : sw + (pos + k) + n ≤ sw + pos + 4 + np + na := by
    rw [← Nat.add_assoc sw pos k, Nat.add_assoc (sw + pos) k n, Nat.add_assoc (sw + pos) 4 np,
      Nat.add_assoc (sw + pos) (4 + np) na]; exact Nat.add_le_add_left hkn (sw + pos)
  exact Nat.le_trans (Nat.mul_le_mul_left 4 h1) hnext
private noncomputable abbrev dtQuantDisjTailExpr (workPtr stepBase pos in0Ptr certPtr : Val i64)
    (qArg instArg naArg : Val i32) (wantOp : BitVec 32) : Expr Val Cont [i64] :=
  .let_ ⟨.add i64, (.var pos, .imm 4, ())⟩ fun p_5 => .call (as := [i64, i64]) (bs := [i32])
    "cpc_rd_u32" (.var stepBase, .var p_5.1, ()) fun p_6 => .let_ ⟨.cmp .ne i32 .bool rfl,
    (.var qArg, .var p_6.1, ())⟩ fun p_7 => .jnz (.var p_7.1) (.ret (.imm 0, ()))
    (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (.var in0Ptr, .var certPtr,
      .var qArg, ()) fun p_8 => .let_ ⟨.add i64, (.var p_8.1, .imm 8, ())⟩ fun p_9 => .load i32
      (.var p_9.1) fun ld => .let_ ⟨.shl i32, (.imm 3, .imm 16, ())⟩ fun p_10 => .let_ ⟨.or i32,
      (.imm wantOp, .var p_10.1, ())⟩ fun p_11 => .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld,
      .var p_11.1, ())⟩ fun p_12 => .jnz (.var p_12.1) (.ret (.imm 0, ())) (.let_ ⟨.add i64,
      (.var p_8.1, .imm 4, ())⟩ fun p_13 => .load i32 (.var p_13.1) fun ld => .let_ ⟨.cmp .ne i32
      .bool rfl, (.var ld, .var naArg, ())⟩ fun p_14 => .jnz (.var p_14.1) (.ret (.imm 0, ()))
      (.let_ ⟨.add i64, (.var pos, .imm 5, ())⟩ fun p_15 => .call (as := [i64, i32, i32, i64, i64])
      (bs := [i64]) "cpc_check_subst_iter" (.var workPtr, .var qArg, .var instArg, .var stepBase,
      .var p_15.1, ()) fun p => .ret (.var p.1, ()))))
private theorem wp_dt_quant_disj_tail (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has
    "cpc_node_addr" cpcNodeAddrSpec) (hSubst : Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec)
    {pos : BitVec 64} {qArg instArg naArg : BitVec 32} {wantOp : NodeOp} {s : StepRec} {Rbuf : Mem
    64 → Prop} {qTid instTid : UInt32} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts
    allSyms allNodes) (hwFit : workPtr.toNat + workLen.toNat < 2 ^ 64) (hwlLe : (computeWorkLayout
    p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat) (hstEq : ws.state =
    mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c ws.state.cur_depth)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff) (hstepBase4 :
    stepBase = certPtr + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4))) (hcertFit :
    certPtr.toNat + cert.length < 2 ^ 64) (hnextEnd : 4 * (c.header.layout.stepOff / 4 + pos.toNat +
    4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length) (hnp0 : s.header.nPrem.toNat = 0)
    (hargSz : s.args.size = s.header.nArg.toNat) (hnaBv : naArg = s.header.nArg.toBitVec) (hnaGe2 :
    2 ≤ s.args.size) (hargAt : ∀ j (hj : j < s.args.size), s.args[j]'hj = UInt32.ofNat (u32AtBytes
    cert (c.header.layout.stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j))) (hqArg :
    qArg.toNat = qTid.toNat) (hinstArg : instArg.toNat = instTid.toNat) (hqLt : qTid.toNat <
    p.nodes.size + c.nodesX.size) (hinstLt : instTid.toNat < p.nodes.size + c.nodesX.size) (hwant :
    wantOp.toUInt16 = NodeOp.forallOp.toUInt16 ∨ wantOp.toUInt16 = NodeOp.existsOp.toUInt16) (hm :
    MemW in0Ptr certPtr workPtr workLen in0 cert p c ws F m) (hmBuf : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ Rbuf) m) (hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m) (hret0 : Q
    (0#64, ()) m) (hcont : ∀ (wqnr : NodeRec) (targs : List UInt32) (r : BitVec 64) (m' : Mem 64),
    dR p c qTid.toNat = some wqnr → wqnr.ar = .pooled → wqnr.op = wantOp.toUInt16 → 2 ≤
    wqnr.a1.toNat → s.args.toList = qTid :: targs → (r = 0#64 ∨ r = 1#64) → MemW in0Ptr certPtr
    workPtr workLen in0 cert p c ws F m' → (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qTid.toNat
    instTid.toNat targs) → Q (r, ()) m') : wp Γ Q X (dtQuantDisjTailExpr workPtr stepBase pos in0Ptr
    certPtr qArg instArg naArg (BitVec.ofNat 32 wantOp.toUInt16.toNat)) m := by
  let stepWordOff := c.header.layout.stepOff / 4
  have hcertLt64 : cert.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  have harg0Lt : 0 < s.args.size := Nat.lt_of_lt_of_le (by decide) hnaGe2
  have hrb4 : 4 * (stepWordOff + (pos.toNat + 4)) + 4 ≤ cert.length := step_word_rd_bnd hnextEnd
    (by rw [hnp0, Nat.add_zero, ← hargSz]; exact Nat.add_le_add_left (Nat.le_trans (by decide)
      hnaGe2) 4)
  have hpos4 := bv64_add_const_toNat (x := pos) (c := 4)
    (step_word_pos_lt64 (Nat.le_trans (Nat.le_add_right _ 4) hrb4) hcertLt64)
  unfold dtQuantDisjTailExpr
  frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 4)
    hrb4 hpos4 ?_
  frecipe guard_f hret0
  have harg0EqQ : s.args[0]'harg0Lt = qTid := step_arg0_eq_of_bv (hargAt 0 harg0Lt) (by
    rw [hnp0, Nat.add_zero, Nat.add_zero, Nat.add_assoc stepWordOff pos.toNat 4]) hc.symm hqArg
  frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hqLt hqArg
    fun wqnr _ hwqnr hmQnr => ?_
  have hqa1Eq := nr_a1_eq hctx hqLt hwqnr; have hqExact := (nr_op_ar_decode hctx hqLt hwqnr).1
  frecipe ld_nr hmQnr; frecipe guard_f hret0
  have hwantEq : (BitVec.ofNat 32 wantOp.toUInt16.toNat ||| (3#32 <<< (16 : Val i32))) =
      BitVec.ofNat 32 (wantOp.toUInt16.toNat + ArityCode.pooled.toUInt16.toNat * 65536) := by
    rcases hwant with h | h <;> rw [h] <;> decide
  have hqWant : wqnr.ar = .pooled ∧ wqnr.op = wantOp.toUInt16 :=
    (hqExact wantOp.toUInt16 .pooled).mp (hc.trans hwantEq)
  frecipe ld_nr hmQnr; frecipe guard_f hret0; have hqa1Sz : wqnr.a1.toNat = s.args.size := by
    have h1 := congrArg BitVec.toNat hc
    rw [hqa1Eq, hnaBv, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1; exact h1
  have hqGe2 : 2 ≤ wqnr.a1.toNat := hqa1Sz ▸ hnaGe2
  have htb5 : 4 * (stepWordOff + (pos.toNat + 5) + (wqnr.a1.toNat - 1)) ≤ cert.length :=
    step_word_targs_bnd hnextEnd (by
      rw [hnp0, Nat.add_zero, ← hargSz, ← hqa1Sz, Nat.add_assoc 4 1 (wqnr.a1.toNat - 1),
        Nat.add_sub_of_le (Nat.le_trans (by decide) hqGe2)]; exact Nat.le_refl _)
  have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (step_word_pos_lt64 (Nat.le_trans
    (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) htb5) hcertLt64)
  let targs := (List.range (wqnr.a1.toNat - 1)).map fun k =>
    UInt32.ofNat (u32AtBytes cert (stepWordOff + (pos.toNat + 5) + k))
  have hargsCons : s.args.toList = qTid :: targs := by
    rw [← harg0EqQ]; exact cpc_step_args_eq_cons_map_u32 (baseWord := stepWordOff + (pos.toNat + 4))
      (by rw [← hqa1Sz, Nat.sub_add_cancel (Nat.le_trans (by decide) hqGe2)])
      (fun j hj => by rw [hargAt j hj, hnp0, Nat.add_zero, Nat.add_assoc stepWordOff pos.toNat 4])
  frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl hqArg
    hinstArg hpos5 hqLt hinstLt hwqnr hqWant.1 (hqWant.2 ▸ hwant) hqGe2 htb5 rfl
    fun r m' hr01 hm' hrOk => ?_
  frecipe fg; exact hcont wqnr targs r m' hwqnr hqWant.1 hqWant.2 hqGe2 hargsCons hr01 hm' hrOk
end DtDagPriv

public theorem cpc_check_dt_quant_wp (Γ : Env) (hSplit : Γ.Has "cpc_check_dt_split"
    cpcCheckDtSplitSpec) (hCore : Γ.Has "cpc_check_dt_core" cpcCheckDtCoreSpec) (hCycle : Γ.Has
    "cpc_check_dt_cycle" cpcCheckDtCycleSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSubst : Γ.Has "cpc_check_subst_iter"
    cpcCheckSubstIterSpec) (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) : ∀ xs m Q X, cpcCheckDtQuantSpec xs m Q X → Func.wp Γ
    cpc_check_dt_quant_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert,
    p, rom, c, allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hactOrig, hm,
    hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hactCopy := hactOrig; rcases rawStepRuleActiveCtx_unpack hactOrig with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, hstFactOff, _, _, hstepLeFact,
     hstepMod4, hshEnd, hnextEnd, hhdrMatch, hpremSz, hargSz, hpremAt, hargAt⟩
  rcases hactOrig with ⟨hctx, hwFit, hwlLe, hstEq, _, _, _, hfactBnd, _, _, _, _,
    hconclLtH, hresPrems⟩
  have ⟨hpnEq, hcnEq⟩ := rawDagCtx_nNodes_eq hctx
  have hnodEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = p.nodes.size + c.nodesX.size :=
    by rw [hpnEq, hcnEq]
  have hconclLt := hnodEq ▸ hconclLtH
  have hcertLt64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff; let stepWordOff := stepOff / 4
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat); let opcW := sh.opc_flags &&& 0xFFFF#32
  rcases cpc_stepHdr_opc_props hhdrMatch with ⟨hconclBv, hnpBv, hnaBv, _, hopcLt16, hopcEq, hopcIff⟩
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    rw [hstepBase, nat_mul4_div4 hstepMod4]
  let Rbuf : Mem 64 → Prop := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) m := by fperm hm
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m := by fperm hm
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd (Nat.le_of_lt hcertLt64)
    hmCert; rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  rcases cpcWork_focus_fact hm with ⟨_, hmFact⟩
  have hshAddr : stepBase + (pos <<< (2 : BitVec 64)) = certPtr + BitVec.ofNat 64 (stepOff + 4 *
      pos.toNat) := by
    have h4p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_right _ 16) hshEnd)) hcertLt64
    rw [hstepBase, show pos <<< (2 : BitVec 64) = pos <<< 2#64 from rfl, bv64_shl2_eq h4p,
      ptr_add_ofNat_assoc]
  unfold Func.wp cpc_check_dt_quant_body; refine wp_load_state_0 hmSt rfl ?_; rw [hstIn0]
  refine wp_st_ld_u64 16 hmSt (by decide) ws.state.slice_cert_ptr ?_; rw [hstCert]
  have hshLen := sh.toBytes_length; have hshFit : sh.toBytes.length ≤ 2 ^ 64 := hshLen ▸ (by decide)
  frecipe fg; refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr (by rw [hshLen]; decide)
    hshFit sh.slice_opc_flags ?_
  frecipe fg; refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [hshLen]; decide) hshFit sh.slice_concl ?_
  frecipe fg; refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [hshLen]; decide) hshFit sh.slice_n_prem ?_
  frecipe fg; refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [hshLen]; decide) hshFit sh.slice_n_arg ?_
  frecipe fg; refine wp_join0_same (s.header.opc = StepOp.dtSplit.toUInt16 ∨ s.header.opc =
    StepOp.dtTesterSplit.toUInt16) (fun _ hsplitOpc => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe fg
      apply wp_call_of_spec; dsimp only [vals]; apply hSplit
      refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rbuf, hctx,
        by rw [hconclBv]; exact hconclLt, hmBuf, fun r hr01 hrOk => ?_⟩
      frecipe fg; exact hQ r m hr01 hm fun h1 =>
        Or.inl ⟨hsplitOpc, by rw [hconclBv] at hrOk; exact hrOk h1⟩)
    (fun _ hJsplit => ?_)
  frecipe jnz_or hJsplit (Or.inl ((hopcIff _).mp hc))
  frecipe jnz_or hJsplit (Or.inr ((hopcIff _).mp hc))
  frecipe fg; refine wp_join0_same (s.header.opc = StepOp.dtClash.toUInt16 ∨ s.header.opc =
    StepOp.dtInjective.toUInt16 ∨ s.header.opc = StepOp.dtCollapseSelector.toUInt16 ∨ s.header.opc =
    StepOp.dtCollapseTester.toUInt16 ∨ s.header.opc = StepOp.dtConsEq.toUInt16)
    (fun _ hcoreOpc => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe fg
      apply wp_call_of_spec; dsimp only [vals]; apply hCore
      refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rbuf, hctx,
        by rw [hconclBv]; exact hconclLt, hopcLt16, hmBuf, fun r hr01 hrOk => ?_⟩
      frecipe fg; exact hQ r m hr01 hm fun h1 => Or.inr (Or.inl ⟨hcoreOpc, by
        have h1' := hrOk h1
        change DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opcW.toNat) sh.concl.toNat at h1'
        rwa [hopcEq, hconclBv, UInt32.toNat_toBitVec] at h1'⟩))
    (fun _ hJcore => ?_)
  frecipe jnz_or hJcore (Or.inl ((hopcIff _).mp hc))
  frecipe jnz_or hJcore (Or.inr (Or.inl ((hopcIff _).mp hc)))
  frecipe jnz_or hJcore (Or.inr (Or.inr (Or.inl ((hopcIff _).mp hc))))
  frecipe jnz_or hJcore (Or.inr (Or.inr (Or.inr (Or.inl ((hopcIff _).mp hc)))))
  frecipe jnz_or hJcore (Or.inr (Or.inr (Or.inr (Or.inr ((hopcIff _).mp hc))))); frecipe split1
  · have hcycOpc : s.header.opc = StepOp.dtCycle.toUInt16 := (hopcIff _).mp hc
    frecipe fg; apply wp_call_of_spec; dsimp only [vals]; apply hCycle
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
      allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hconclBv, hactCopy, hm, fun r hr01 hrOk
      => ?_⟩
    frecipe fg; exact hQ r m hr01 hm fun h1 =>
      Or.inr (Or.inr (Or.inl ⟨hcycOpc, by rw [hconclBv] at hrOk; exact hrOk h1⟩))
  frecipe split1
  · have hinstOpc : s.header.opc = StepOp.instantiate.toUInt16 := (hopcIff _).mp hc; frecipe split1
    · have hnp1 : s.header.nPrem.toNat = 1 :=
        (UInt32.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hnpBv.symm.trans hc))
      have hpremSz1 := hpremSz.trans hnp1; have hp0Lt : 0 < s.prems.size := hpremSz1 ▸ (by decide)
      rcases rawResolvePrems?_one_of_active hpremSz1 hstepLeFact hfactBnd hresPrems with
        ⟨hpf0Lt, _, hqLtTot, hpremsEq⟩; have hqLt := hnodEq ▸ hqLtTot
      refine wp_st_ld_u64 48 hmSt (by decide) ws.state.slice_fact_off ?_; rw [hstFactOff]
      have hrb4 := step_word_rd_bnd hnextEnd (by rw [hnp1]; exact Nat.le_add_right 5 _)
      have hpos4 := bv64_add_const_toNat (x := pos) (c := 4)
        (step_word_pos_lt64 (Nat.le_trans (Nat.le_add_right _ 4) hrb4) hcertLt64)
      frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 4)
        hrb4 hpos4 ?_
      have hprem0Bv : BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + (pos.toNat + 4))) =
          (s.prems[0]'hp0Lt).toBitVec := by
        have hp0 := hpremAt 0 hp0Lt; rw [Nat.add_zero, Nat.add_assoc stepWordOff pos.toNat 4] at hp0
        rw [hp0]; exact BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat'])
      rw [hprem0Bv]; frecipe fg
      have hpf0Mul4 : 4 * (s.prems[0]'hp0Lt).toNat < 2 ^ 64 := Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_left (s.prems[0]'hp0Lt).toBitVec.isLt (by decide)) (by decide)
      refine wp_load_array32 hmFact (i := (s.prems[0]'hp0Lt).toNat) (congrArg ((workPtr +
        BitVec.ofNat 64 wl.factOff) + ·) ((cpc_bv64_mul4_eq_ofNat
        (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]; exact hpf0Mul4)).trans
        (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]))) hpf0Lt ?_
      let qW := ws.fact[(s.prems[0]'hp0Lt).toNat]'hpf0Lt; frecipe fg
      refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hqLt rfl fun wqnr _ hwqnr hmQnr => ?_
      have hqa1Eq := nr_a1_eq hctx hqLt hwqnr; have hqExact := (nr_op_ar_decode hctx hqLt hwqnr).1
      frecipe ld_nr hmQnr; frecipe guard_f hret0
      have hqForall := (hqExact NodeOp.forallOp.toUInt16 .pooled).mp hc
      frecipe ld_nr hmQnr; frecipe guard_f hret0
      have hqGe2 : 2 ≤ wqnr.a1.toNat := Nat.le_of_not_lt (by
        have h1 : ¬ (rawNodeRec in0 cert qW.toNat).a1.toNat < 2 := hc
        rwa [hqa1Eq, UInt32.toNat_toBitVec] at h1)
      frecipe ld_nr hmQnr; have hnvNat := u32_sub1_toNat hqa1Eq (Nat.le_trans (by decide) hqGe2)
      frecipe split1
      · have hnaEqNv : s.args.size = wqnr.a1.toNat - 1 := by
          have h1 := congrArg BitVec.toNat hc
          rwa [hnaBv, UInt32.toNat_toBitVec, ← hargSz, hnvNat] at h1
        have htb5 := step_word_targs_bnd hnextEnd (by
          rw [hnp1, ← hargSz, hnaEqNv]; exact Nat.le_refl _)
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (step_word_pos_lt64 (Nat.le_trans
          (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) htb5) hcertLt64)
        frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl rfl
          (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos5 hqLt hconclLt hwqnr
          hqForall.1 (Or.inl hqForall.2) hqGe2 htb5 (cpc_step_args_eq_map_u32 hnaEqNv fun j hj => by
          rw [hargAt j hj, hnp1, Nat.add_assoc stepWordOff pos.toNat 5]) fun r m' h01 hm' hOk => ?_
        frecipe fg; exact hQ r m' h01 hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc,
          Or.inl ⟨UInt32.ofBitVec qW, wqnr, s.args.toList, hpremsEq, hwqnr, hqForall.1, hqForall.2,
          hqGe2, Or.inl rfl, hOk h1⟩⟩)))
      · frecipe ld_nr hmQnr; frecipe guard_t hret0
        have hnaEqA1 : s.args.size = wqnr.a1.toNat := by
          have h1 := congrArg BitVec.toNat hc
          rwa [hnaBv, hqa1Eq, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1
        have harg0Lt : 0 < s.args.size := hnaEqA1 ▸ Nat.lt_of_lt_of_le (by decide) hqGe2
        have hrb5 := step_word_rd_bnd hnextEnd (by
          rw [hnp1, ← hargSz, hnaEqA1]; exact Nat.add_le_add_left (Nat.le_trans (by decide) hqGe2)
            5)
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5)
          (step_word_pos_lt64 (Nat.le_trans (Nat.le_add_right _ 4) hrb5) hcertLt64)
        frecipe fg; refine wp_rd_step_word hRd32 rfl hstepBase4 hcertFit hmCert (w := pos.toNat + 5)
          hrb5 hpos5 ?_
        frecipe guard_t hret0; have harg0EqQ := step_arg0_eq_of_bv (hargAt 0 harg0Lt)
          (by rw [hnp1, Nat.add_zero, Nat.add_assoc stepWordOff pos.toNat 5]) hc
          UInt32.toNat_ofBitVec.symm
        have htb6 := step_word_targs_bnd hnextEnd (by
          rw [hnp1, ← hargSz, hnaEqA1, Nat.add_assoc 5 1 (wqnr.a1.toNat - 1),
            Nat.add_sub_of_le (Nat.le_trans (by decide) hqGe2)]; exact Nat.le_refl _)
        have hpos6 := bv64_add_const_toNat (x := pos) (c := 6) (step_word_pos_lt64 (Nat.le_trans
          (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) htb6) hcertLt64)
        let targs := (List.range (wqnr.a1.toNat - 1)).map fun k =>
          UInt32.ofNat (u32AtBytes cert (stepWordOff + (pos.toNat + 6) + k))
        have hargsCons : s.args.toList = UInt32.ofBitVec qW :: targs := harg0EqQ ▸
          cpc_step_args_eq_cons_map_u32 (baseWord := stepWordOff + (pos.toNat + 5))
            (by rw [hnaEqA1, Nat.sub_add_cancel (Nat.le_trans (by decide) hqGe2)])
            (fun j hj => by rw [hargAt j hj, hnp1, Nat.add_assoc stepWordOff pos.toNat 5])
        frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hstepBase hm rfl rfl rfl
          (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos6 hqLt hconclLt hwqnr
          hqForall.1 (Or.inl hqForall.2) hqGe2 htb6 rfl fun r m' hr01 hm' hrOk => ?_
        frecipe fg; exact hQ r m' hr01 hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc,
          Or.inl ⟨UInt32.ofBitVec qW, wqnr, targs, hpremsEq, hwqnr, hqForall.1, hqForall.2, hqGe2,
          Or.inr hargsCons, hrOk h1⟩⟩)))
    · frecipe guard_f hret0
      have hnp0 : s.header.nPrem.toNat = 0 :=
        (UInt32.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hnpBv.symm.trans hc))
      frecipe guard_f hret0
      have hpremsNil := rawResolvePrems?_zero_of_size (hpremSz.trans hnp0) hresPrems
      have hnaGe2 : 2 ≤ s.args.size := Nat.le_of_not_lt (by
        have h1 : ¬ sh.n_arg.toNat < 2 := hc; rwa [hnaBv, UInt32.toNat_toBitVec, ← hargSz] at h1)
      frecipe fg; refine wp_call_bin_children_or_ctx hBin hctx hmBuf rfl rfl hconclLt
        (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) rfl fun l01W hl01Ok => ?_
      frecipe guard_f hret0; rcases hl01Ok hc with ⟨l0, l1, hbinOr, hlo0, hhi1, hl0Lt, hl1Lt⟩
      frecipe fg; refine wp_call_unwrap_not_ctx hUnwrap hctx hmBuf rfl rfl hl0Lt
        (by dsimp [Arg.val]; rw [hlo0, UInt32.toNat_toBitVec]) fun uW _ huOk => ?_
      frecipe guard_f hret0; rcases huOk hc with ⟨qTid, hqUnw, hqNe, huBv, hqLt⟩; subst huBv
      exact wp_dt_quant_disj_tail (wantOp := .forallOp) hRd32 hAddr hSubst hctx hwFit hwlLe hstEq
        hstepBase hstepBase4 hcertFit hnextEnd hnp0 hargSz hnaBv hnaGe2 hargAt
        (UInt32.toNat_toBitVec qTid) ((congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
        hqLt hl1Lt (Or.inl rfl) hm hmBuf hmCert hret0 fun wqnr targs r m' hwqnr har hop hqGe2
        hargsCons hr01 hm' hrOk => hQ r m' hr01 hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hinstOpc, Or.inr ⟨hpremsNil, l0, l1, qTid, wqnr, targs, hbinOr, hqUnw, hqNe, hwqnr, har,
        hop, hqGe2, hargsCons, hrOk h1⟩⟩)))
  · frecipe fg; refine wp_join0_same (s.header.opc = StepOp.skolemize.toUInt16 ∨ s.header.opc =
      StepOp.skolemIntro.toUInt16) (fun _ hskOpc => ?_) (fun _ hJsk => by
        frecipe jnz_or hJsk (Or.inl ((hopcIff _).mp hc))
        frecipe jnz_or hJsk (Or.inr ((hopcIff _).mp hc)); frecipe fg; exact hret0)
    (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe guard_f hret0
    have hnp0 : s.header.nPrem.toNat = 0 :=
      (UInt32.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hnpBv.symm.trans hc))
    frecipe guard_f hret0
    have hpremsNil := rawResolvePrems?_zero_of_size (hpremSz.trans hnp0) hresPrems
    have hnaGe2 : 2 ≤ s.args.size := Nat.le_of_not_lt (by
      have h1 : ¬ sh.n_arg.toNat < 2 := hc; rwa [hnaBv, UInt32.toNat_toBitVec, ← hargSz] at h1)
    frecipe fg; refine wp_call_bin_children_or_ctx hBin hctx hmBuf rfl rfl hconclLt
      (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) rfl fun l01W hl01Ok => ?_
    frecipe guard_f hret0; rcases hl01Ok hc with ⟨l0, qTid, hbinOr, hlo0, hhi1, hl0Lt, hqLt⟩
    frecipe fg; refine wp_call_unwrap_not_ctx hUnwrap hctx hmBuf rfl rfl hl0Lt
      (by dsimp [Arg.val]; rw [hlo0, UInt32.toNat_toBitVec]) fun uW _ huOk => ?_
    frecipe guard_f hret0; rcases huOk hc with ⟨instTid, hinstU, hinstNe, huBv, hinstLt⟩; subst huBv
    exact wp_dt_quant_disj_tail (wantOp := .existsOp) hRd32 hAddr hSubst hctx hwFit hwlLe hstEq
      hstepBase hstepBase4 hcertFit hnextEnd hnp0 hargSz hnaBv hnaGe2 hargAt ((congrArg BitVec.toNat
      hhi1).trans (UInt32.toNat_toBitVec qTid)) (UInt32.toNat_toBitVec instTid) hqLt hinstLt (Or.inr
      rfl) hm hmBuf hmCert hret0 fun wqnr targs r m' hwqnr har hop hqGe2 hargsCons hr01 hm' hrOk =>
      hQ r m' hr01 hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inr ⟨hskOpc, hpremsNil, l0, qTid,
      instTid, wqnr, targs, hbinOr, hinstU, hinstNe, hwqnr, har, hop, hqGe2, hargsCons, hrOk h1⟩)))
/-! ## 3. `cpc_check_subst_iter` WP Proof (`cpcCheckSubstIterSpec` & `SubstContOk`) -/
private theorem stk_even_addr (base s : BitVec 64) (hs : 8 * s.toNat < 2 ^ 64) : base + ((s <<< (1 :
    Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat)) := by
  have h2 := cpc_bv64_shl1_toNat (s := s) (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right s.toNat (by decide : 2 ≤ 8)) hs)
  rw [cpc_bv64_mul4_eq_ofNat (by rw [h2, ← Nat.mul_assoc]; exact hs), h2]
private theorem stk_odd_addr (base s : BitVec 64) (hs : 8 * s.toNat + 4 < 2 ^ 64) : base + (((s <<<
    (1 : Val i64)) + (1 : Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat +
    1)) := by
  have h8 : 8 * s.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) hs
  have h2 := cpc_bv64_shl1_toNat (s := s) (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right s.toNat (by decide : 2 ≤ 8)) h8)
  have h21 : ((s <<< (1 : Val i64)) + (1 : Val i64)).toNat = 2 * s.toNat + 1 := by
    rw [bv64_add1_val_toNat (by rw [h2]; exact Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.mul_le_mul_right s.toNat (by decide : 2 ≤ 8)) (by decide : 1 ≤ 4)) hs), h2]
  rw [cpc_bv64_mul4_eq_ofNat (by rw [h21, Nat.mul_add, ← Nat.mul_assoc]; exact hs), h21]
private theorem wp_call_rd_targ_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {certPtr stepBase : BitVec 64} {cert : List UInt8} {stepWordOff targsIdxN nv i : Nat} {targs :
    List UInt32} {R : Mem 64 → Prop} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont
    rs} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hbase : aBase.val = stepBase) (hstep4 : stepBase
    = certPtr + BitVec.ofNat 64 (4 * stepWordOff)) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hbnd : 4 * (stepWordOff + targsIdxN + nv) ≤ cert.length) (htargs : targs = ((List.range nv).map
    fun j => UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdxN + j)))) (hi : i < nv) (hword :
    aWord.val.toNat = targsIdxN + i) (hm : (bytes certPtr cert ⋆ R) m) (hk : wp Γ Q X (k
    ((targs.getD i 0).toBitVec, ())) m) : wp Γ Q X (.call (as := [i64, i64]) (bs := [i32])
    "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  have h1 : 4 * (stepWordOff + aWord.val.toNat) + 4 ≤ cert.length := by
    rw [hword, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hi _)) hbnd
  refine ⟨certPtr, cert, stepWordOff, R, hbase.trans hstep4, hfit, h1, hm, ?_⟩
  have hgd : (targs.getD i 0).toBitVec = BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + (targsIdxN
      + i))) := by
    subst htargs; have hiL : i < ((List.range nv).map fun j =>
        UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdxN + j))).length := by simp [hi]
    rw [list_getD_eq_getElem _ 0 hiL, List.getElem_map, List.getElem_range]
    exact BitVec.eq_of_toNat_eq (by
      rw [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat, Nat.add_assoc])
  rwa [hword, ← hgd]
private theorem rawNodeSpack_inj_of_sortInj {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p
    : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts
    allSyms allNodes) (hsortInj : ∀ i j (hi : i < allSorts.size) (hj : j < allSorts.size),
    rawSortPack in0 cert p.sorts.size i = rawSortPack in0 cert p.sorts.size j → ((rawSortPack in0
    cert p.sorts.size i >>> 32) = 4#64 → i = j) → allSorts[i]'hi = allSorts[j]'hj) {w u : Nat} (hw
    : w < p.nodes.size + c.nodesX.size) (hu : u < p.nodes.size + c.nodesX.size) (hsp : rawNodeSpack
    in0 cert w = rawNodeSpack in0 cert u) (harr : (rawNodeSpack in0 cert w >>> 32) = 4#64 →
    (rawNodeRec in0 cert w).sort_id.toNat = (rawNodeRec in0 cert u).sort_id.toNat) : (⟨p, c⟩ :
    DagView).nodeSortExt w = (⟨p, c⟩ : DagView).nodeSortExt u := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, hsP, _, _, _, _, _, hsC, _, _, _, _, _,
    haSortsEq, _, haSortsSz, _, haNodesSz, _, hnodePack⟩
  have hsbEq : rawSortBound true in0 cert = allSorts.size := by
    unfold rawSortBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hsP, ← hsC]; rw [haSortsSz]; rfl
  have hnsAt : ∀ nid (hn : nid < p.nodes.size + c.nodesX.size), ∃ hsid : (rawNodeRec in0 cert
    nid).sort_id.toNat < allSorts.size, (⟨p, c⟩ : DagView).nodeSortExt nid =
      allSorts[(rawNodeRec in0 cert nid).sort_id.toNat]'hsid := fun nid hn => by
    rcases cpc_rawDagCtx_node_lookup hctx hn with ⟨_, hnidD, nr, hnr⟩
    have hsidEq : (rawNodeRec in0 cert nid).sort_id.toNat = nr.sortId.toNat := by
      rw [nr_sort_eq hctx hnidD hnr, UInt32.toNat_toBitVec]
    have hsidLt : (rawNodeRec in0 cert nid).sort_id.toNat < allSorts.size :=
      hsbEq ▸ (hnodePack nid (haNodesSz ▸ hnidD)).1
    refine ⟨hsidLt, ?_⟩; unfold DagView.nodeSortExt DagView.sortOfExt; rw [hnr, ← haSortsEq]
    dsimp only; rw [← hsidEq, Array.getElem?_eq_getElem hsidLt]; rfl
  rcases hnsAt w hw with ⟨hsw, hnsw⟩; rcases hnsAt u hu with ⟨hsu, hnsu⟩
  rw [hnsw, hnsu]; apply hsortInj _ _ hsw hsu
  · unfold rawNodeSpack at hsp; dsimp only at hsp; rwa [← hpHdr, ← hsP] at hsp
  · intro h4; apply harr; unfold rawNodeSpack; dsimp only; rwa [← hpHdr, ← hsP]
private theorem splitInitLast?_mem_init {α : Type} : ∀ (xs init : List α) (last : α),
    splitInitLast? xs = some (init, last) → ∀ k, k + 1 < xs.length → ∀ a, xs[k]? = some a → a ∈ init
  | [], _, _, h, _, _, _, _ => by cases h
  | [_], _, _, _, _, hk, _, _ => absurd hk (by simp)
  | _ :: y :: zs, init, last, h, k, hk, a, hget => by
    dsimp only [splitInitLast?] at h
    cases hs : splitInitLast? (y :: zs) with | none => rw [hs] at h; cases h | some pr =>
      rcases pr with ⟨init', last'⟩; rw [hs] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; cases k with
      | zero => rw [List.getElem?_cons_zero] at hget; cases Option.some.inj hget; exact .head _
      | succ k' => exact List.mem_cons_of_mem _ (splitInitLast?_mem_init (y :: zs) init' last' hs
          k' (Nat.lt_of_succ_lt_succ (by simpa only [List.length_cons] using hk)) a
          (by rwa [List.getElem?_cons_succ] at hget))
private theorem allVarSymNodesB_mem {acc : Array ValidNodeInfo} {vs : List Nat} {c : Nat}
    (h : allVarSymNodesB acc vs = true) (hmem : c ∈ vs) :
    ∃ hc : c < acc.size, acc[c].varSymId?.isSome = true := by
  induction vs with | nil => cases hmem | cons v rest ih =>
    dsimp only [allVarSymNodesB] at h; by_cases hvLt : v < acc.size
    · rw [dite_eq_left hvLt, Bool.and_eq_true] at h
      exact (List.mem_cons.mp hmem).elim (fun e => e ▸ ⟨hvLt, h.1⟩) (ih h.2)
    · rw [dite_eq_right hvLt] at h; cases h
private instance : LawfulBEq NodeOp where
  eq_of_beq {a b} h := (NodeOp.ofNat_ctorIdx a).symm.trans
    ((congrArg NodeOp.ofNat (_root_.of_decide_eq_true h)).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp
private theorem varSymId?_isSome_of_validateNodeRecMode? {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array
    ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo} (hvn : validateNodeRecMode? .fullDtQuant
    pool lits sorts syms symRecs pref r = some info) (hvs : info.varSymId?.isSome = true) : r.ar =
    .symRef ∧ r.op = NodeOp.symRef.toUInt16 ∧ r.a1 = 0 ∧ ∃ hsym : r.a0.toNat < syms.size,
    (syms[r.a0.toNat]'hsym).1 = .varSym := by
  rcases Option.isSome_iff_exists.mp hvs with ⟨vid, hvid⟩
  dsimp only [validateNodeRecMode?, Bind.bind] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop, Option.bind_none] at hvn; cases hvn
  | some op =>
    have hopEq := toUInt16_of_nodeOpOfUInt16? hop; rw [hop, Option.bind_some] at hvn
    have hnotSr : validateNodeRec? pool lits sorts syms pref r = some info → r.ar ≠ .symRef →
      False := fun hv hne => hne ((validateNodeRec?_inv hv).2.2.2.2.2.2 vid hvid).1
    cases har : r.ar with
    | inline0 | inline1 | literal => rw [har] at hvn; exact (hnotSr hvn (by rw [har]; decide)).elim
    | inline2 =>
      rw [har] at hvn; change (if (op == .dtTester) = true then _ else _) = some info at hvn
      by_cases hdtT : (op == .dtTester) = true
      · rw [ite_eq_left hdtT] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
        cases hsy : syms[r.a0.toNat]? with | none => rw [hsy] at hvn; cases hvn | some pr =>
          rcases pr with ⟨sk, _⟩; rw [hsy] at hvn; cases sk <;> try cases hvn
          cases hsr : pref[r.a1.toNat].sort <;> (rw [hsr] at hvn; try cases hvn)
          rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
      · rw [ite_eq_right hdtT] at hvn; exact (hnotSr hvn (by rw [har]; decide)).elim
    | pooled =>
      rw [har] at hvn; change (if (op == .dtUpdater) = true then _ else _) = some info at hvn
      by_cases hdtU : (op == .dtUpdater) = true
      · rw [ite_eq_left hdtU] at hvn; rcases cpc_bool_ite_none_inv hvn with ⟨_, hvn⟩
        rcases Wire.dite_none_elim hvn with ⟨h0, hvn⟩; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
        rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
        have hlt0 := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) h0
        have hlt1 := Nat.lt_trans (Nat.lt_succ_self _) h0
        cases hsy : syms[(pool[r.a0.toNat]'hlt0).toNat]? with
        | none => rw [hsy] at hvn; cases hvn
        | some pr =>
          rcases pr with ⟨sk, _⟩; rw [hsy] at hvn; cases sk <;> try cases hvn
          cases hsr : pref[(pool[r.a0.toNat + 1]'hlt1).toNat].sort <;>
            (rw [hsr] at hvn; try cases hvn)
          rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
      · rw [ite_eq_right hdtU] at hvn; exact (hnotSr hvn (by rw [har]; decide)).elim
    | symApp =>
      rw [har] at hvn; rcases cpc_bool_ite_none_inv hvn with ⟨_, hvn⟩
      rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
      rcases cpc_bool_ite_none_inv hvn with ⟨_, hvn⟩
      cases hex : extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1) with
      | none => rw [hex, Option.bind_none] at hvn; cases hvn
      | some _ => rw [hex, Option.bind_some] at hvn
                  rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
    | symRef =>
      rw [har] at hvn; rcases cpc_bool_ite_none_inv hvn with ⟨hbad, hvn⟩
      rcases Bool.or_eq_false_iff.mp hbad with ⟨hopB, ha1B⟩
      have hopS : op = .symRef := Classical.byContradiction fun h => by
        rw [bne_iff_ne.mpr h] at hopB; cases hopB
      have ha1 : r.a1 = 0 := Classical.byContradiction fun h => by
        rw [bne_iff_ne.mpr h] at ha1B; cases ha1B
      rcases Wire.dite_none_elim hvn with ⟨hSym, hvn⟩
      rcases cpc_bool_ite_some_inv hvn with ⟨_, hinfo⟩
      rw [← hinfo] at hvid; dsimp only at hvid; exact ⟨rfl, by rw [← hopEq, hopS], ha1, hSym,
        (symKind_beq_iff _ _).mp (cpc_bool_ite_some_inv hvid).1⟩
private theorem checkOpTypingB_quant_vars {pref : Array ValidNodeInfo} {declSort : SmtSort} {op :
    NodeOp} {cs : List Nat} (hop : op = .forallOp ∨ op = .existsOp) (hge2 : 2 ≤ cs.length) (hchk :
    checkOpTypingB pref op cs declSort = true) : ∃ varNodes bodyNode, splitInitLast? cs = some
    (varNodes, bodyNode) ∧ allVarSymNodesB pref varNodes = true := by
  have hbody : (if cs.length < 2 then false else match splitInitLast? cs with
      | some (varNodes, bodyNode) => (!varNodes.isEmpty && allVarSymNodesB pref varNodes &&
          (if h : bodyNode < pref.size then pref[bodyNode].sort == .bool else false)) &&
          (declSort == .bool)
      | none => false) = true := by
    rcases hop with rfl | rfl <;> (dsimp only [checkOpTypingB] at hchk; exact hchk)
  rw [ite_eq_right (Nat.not_lt_of_ge hge2)] at hbody
  cases hsp : splitInitLast? cs with
  | none => rw [hsp] at hbody; cases hbody
  | some vb =>
    rcases vb with ⟨varNodes, bodyNode⟩; rw [hsp] at hbody; dsimp only at hbody
    exact ⟨varNodes, bodyNode, rfl, (Bool.and_eq_true _ _ |>.mp
      (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hbody).1).1).2⟩
private theorem quant_binders_of_rawDagCtx {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p :
    Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} {qTid : Nat} {qnr : NodeRec} (hctx : RDCtx in0Ptr
    certPtr in0 cert p rom c allSorts allSyms allNodes) (hqLt : qTid < p.nodes.size + c.nodesX.size)
    (hqnr : dR p c qTid = some qnr) (hqar : qnr.ar = .pooled) (hqop : qnr.op =
    NodeOp.forallOp.toUInt16 ∨ qnr.op = NodeOp.existsOp.toUInt16) (hqge2 : 2 ≤ qnr.a1.toNat) :
    let d : DagView := ⟨p, c⟩; qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid).size ∧
    (∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (d.poolForNode qTid).size),
      ((d.poolForNode qTid)[qnr.a0.toNat + j]'h).toNat < d.nNodes) ∧
    (∀ k (_hk : k < qnr.a1.toNat - 1) (h : qnr.a0.toNat + k < (d.poolForNode qTid).size),
      dagIsVarSymNodeB d ((d.poolForNode qTid)[qnr.a0.toNat + k]'h).toNat = true) := by
  dsimp only; let d : DagView := ⟨p, c⟩
  rcases nr_pool_bounds hctx hqLt hqnr hqar with ⟨hqpoolLe, ⟨hU, _⟩ | ⟨_, _, hqch⟩⟩
  · exfalso; rcases hqop with h | h <;> (rw [h] at hU; cases hU)
  refine ⟨hqpoolLe, fun j hj h => Nat.lt_trans (hqch j hj h) hqLt, ?_⟩
  have hvt := hctx.2.2.2.1; unfold validateDagTablesMode? at hvt
  have hiteNone : ∀ {b : Bool} {α : Type} {x : Option α} {y : α},
      (if !b then none else x) = some y → x = some y := fun {b} _ _ _ h => by
    cases b <;> simp at h ⊢; exact h
  have htables : ∃ pSorts pSyms pNodes, resolveSymTableMode? .fullDtQuant p.pool pSorts
      p.syms.toList #[] = some pSyms ∧ validateNodeTableMode? .fullDtQuant p.pool p.lits pSorts
      pSyms p.syms p.nodes.toList #[] = some pNodes ∧ resolveSymTableMode? .fullDtQuant c.poolX
      allSorts c.symsX.toList pSyms = some allSyms ∧ validateNodeTableMode? .fullDtQuant c.poolX
      c.litsX allSorts allSyms (p.syms ++ c.symsX) c.nodesX.toList pNodes = some allNodes := by
    rcases Option.bind_eq_some_iff.mp (hiteNone hvt) with ⟨⟨pS, pSy, pN⟩, hvp, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨_, _, h2⟩
    rcases Option.bind_eq_some_iff.mp h2 with ⟨_, hsyC, h3⟩
    rcases Option.bind_eq_some_iff.mp h3 with ⟨_, hnC, h4⟩
    rcases Option.some.inj h4 with ⟨rfl, rfl, rfl⟩; unfold validateProbTablesMode? at hvp
    rcases Option.bind_eq_some_iff.mp (hiteNone hvp) with ⟨_, _, hp1⟩
    rcases Option.bind_eq_some_iff.mp hp1 with ⟨_, hsyP, hp2⟩
    rcases Option.bind_eq_some_iff.mp (hiteNone hp2) with ⟨pN', hnP, hp3⟩
    cases hp4 : (allBoolNodeIdsB pN' p.asserts.toList && allBoolNodeIdsB pN' p.lemmas.toList)
    · rw [hp4] at hp3; cases hp3
    · rw [hp4] at hp3; rcases Option.some.inj hp3 with ⟨rfl, rfl, rfl⟩
      exact ⟨pS, pSy, pN, hsyP, hnP, hsyC, hnC⟩
  rcases htables with ⟨pSorts, pSyms, pNodes, hsyP, hnP, hsyC, hnC⟩
  rcases resolveSymTableMode?_inv .fullDtQuant p.pool pSorts p.syms.toList #[] pSyms hsyP with
    ⟨_, hpSymsSz, hpSymKind⟩
  rcases resolveSymTableMode?_inv .fullDtQuant c.poolX allSorts c.symsX.toList pSyms allSyms hsyC
    with ⟨hpfxSy, haSymsSz, hcSymKind⟩
  rcases validateNodeTableMode?_inv .fullDtQuant p.pool p.lits pSorts pSyms p.syms p.nodes.toList
    #[] pNodes hnP with ⟨_, hpNodesSz, hpNodesIt⟩
  rcases validateNodeTableMode?_inv .fullDtQuant c.poolX c.litsX allSorts allSyms
    (p.syms ++ c.symsX) c.nodesX.toList pNodes allNodes hnC with ⟨hpfxN, haNodesSz, hcNodesIt⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList]
    at hpSymsSz haSymsSz hpNodesSz haNodesSz
  have hsymKindOf : ∀ sid (hs : sid < allSyms.size),
      ∃ yr, d.symRec? sid = some yr ∧ (allSyms[sid]'hs).1 = yr.kind := fun sid hs => by
    unfold DagView.symRec?; dsimp only [d]; by_cases hlt : sid < p.syms.size
    · rcases hpSymKind sid (by simpa using hlt) with ⟨_, vp, _, _, hgetP, _, hkP⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hkP
      have hltP : sid < pSyms.size := hpSymsSz ▸ hlt; have h1 := hpfxSy.2 sid hltP
      rw [Array.getElem?_eq_getElem hs] at h1; rw [Array.getElem?_eq_getElem hltP] at hgetP
      exact ⟨p.syms[sid], by simp [hlt], by rw [Option.some.inj h1, Option.some.inj hgetP]; exact
        hkP⟩
    · have hge := Nat.le_of_not_lt hlt
      have hltX : sid - p.syms.size < c.symsX.size :=
        Nat.sub_lt_left_of_lt_add hge (by rw [haSymsSz, hpSymsSz] at hs; exact hs)
      rcases hcSymKind (sid - p.syms.size) (by simpa using hltX) with ⟨_, vc, _, _, hgetC, _, hkC⟩
      rw [hpSymsSz, Nat.add_sub_of_le hge, Array.getElem?_eq_getElem hs] at hgetC
      exact ⟨c.symsX[sid - p.syms.size], by simp [hlt, hltX],
        by rw [Option.some.inj hgetC, hkC, Array.getElem_toList]⟩
  have hnodeItem : ∀ nid (hn : nid < allNodes.size), ∃ (nr : NodeRec) (lits : Array UInt64) (sorts :
    Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array
    ValidNodeInfo), d.nodeRec? nid = some nr ∧ ArrayPrefix syms allSyms ∧ ArrayPrefix pref allNodes
    ∧ validateNodeRecMode? .fullDtQuant (d.poolForNode nid) lits sorts syms symRecs pref nr =
        some (allNodes[nid]'hn) := fun nid hn => by
    by_cases hlt : nid < p.nodes.size
    · rcases hpNodesIt nid (by simpa using hlt) with ⟨pref, info, _, hpfxP, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hvn
      have hltP : nid < pNodes.size := hpNodesSz ▸ hlt; have h1 := hpfxN.2 nid hltP
      have hinfoP := Option.some.inj ((Array.getElem?_eq_getElem hltP).symm.trans hgetP)
      rw [Array.getElem?_eq_getElem hn, hinfoP] at h1
      exact ⟨p.nodes[nid], p.lits, pSorts, pSyms, p.syms, pref, by simp [d, DagView.nodeRec?, hlt],
        hpfxSy, arrayPrefix_trans hpfxP hpfxN,
        by simp only [d, DagView.poolForNode, hlt, ↓reduceIte]; rwa [Option.some.inj h1]⟩
    · have hge := Nat.le_of_not_lt hlt
      have hltX : nid - p.nodes.size < c.nodesX.size :=
        Nat.sub_lt_left_of_lt_add hge (by rw [haNodesSz, hpNodesSz] at hn; exact hn)
      rcases hcNodesIt (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, _, hpfxC, hgetC, hvn⟩
      rw [hpNodesSz, Nat.add_sub_of_le hge, Array.getElem?_eq_getElem hn] at hgetC
      rw [Array.getElem_toList] at hvn
      exact ⟨c.nodesX[nid - p.nodes.size], c.litsX, allSorts, allSyms, p.syms ++ c.symsX, pref,
        by simp [d, DagView.nodeRec?, hlt, hltX], ⟨Nat.le_refl _, fun _ hi =>
          Array.getElem?_eq_getElem hi⟩, hpfxC,
        by simp only [d, DagView.poolForNode, hlt, ↓reduceIte]; rwa [Option.some.inj hgetC]⟩
  have hvarNodeOf : ∀ nid (hn : nid < allNodes.size), (allNodes[nid]'hn).varSymId?.isSome = true →
      dagIsVarSymNodeB d nid = true := fun nid hn hvs => by
    rcases hnodeItem nid hn with ⟨nr, _, _, syms, _, _, hnr, hpfxS, _, hvn⟩
    rcases varSymId?_isSome_of_validateNodeRecMode? hvn hvs with ⟨harR, hopR, ha1R, hsymLt, hskR⟩
    have hsymAll := Nat.lt_of_lt_of_le hsymLt hpfxS.1
    have h2 := hpfxS.2 nr.a0.toNat hsymLt; rw [Array.getElem?_eq_getElem hsymAll] at h2
    rcases hsymKindOf nr.a0.toNat hsymAll with ⟨yr, hyr, hyrK⟩
    rw [Option.some.inj h2, hskR] at hyrK; dsimp only [d] at hnr hyr
    unfold dagIsVarSymNodeB; dsimp only [d]; rw [hnr]; simp only [harR, hopR, ha1R, hyr, ← hyrK]
    rfl
  rcases hnodeItem qTid (by rw [haNodesSz, hpNodesSz]; exact hqLt) with
    ⟨qnr', lits, sorts, syms, _, pref, hqnr', _, hpfxPref, hvnQ⟩
  rw [Option.some.inj (hqnr'.symm.trans hqnr)] at hvnQ; clear qnr' hqnr'
  have hnotDtU : qnr.op ≠ NodeOp.dtUpdater.toUInt16 := by
    rcases hqop with h | h <;> (rw [h]; decide)
  have hv0 := validateNodeRec?_of_mode_nonDt hvnQ
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqar, hnotDtU⟩))))
  dsimp only [validateNodeRec?, Bind.bind] at hv0; rcases Wire.dite_none_elim hv0 with ⟨_, hv0⟩
  rcases (show ∃ op, NodeOp.ofUInt16? qnr.op = some op ∧ (op = .forallOp ∨ op = .existsOp) from
    hqop.elim (fun h => ⟨.forallOp, by rw [h]; rfl, .inl rfl⟩)
              (fun h => ⟨.existsOp, by rw [h]; rfl, .inr rfl⟩)) with ⟨op, hopQ, hopFE⟩
  rw [hopQ, Option.bind_some, hqar] at hv0; rcases cpc_bool_ite_none_inv hv0 with ⟨_, hv0⟩
  cases hex : extractPoolChildren? (d.poolForNode qTid) pref.size qnr.a0.toNat qnr.a1.toNat with
  | none => rw [hex, Option.bind_none] at hv0; cases hv0
  | some cs =>
    rw [hex, Option.bind_some] at hv0; have hchk := (cpc_bool_ite_some_inv hv0).1
    rcases extractPoolChildren?_bounds (d.poolForNode qTid) pref.size qnr.a1.toNat qnr.a0.toNat
      hex with ⟨hcsLen, hcsGet⟩
    rcases checkOpTypingB_quant_vars hopFE (hcsLen ▸ hqge2) hchk with ⟨varNodes, bodyNode, hsp,
      hvarsB⟩
    intro k hk hltK; rcases hcsGet k (Nat.lt_of_lt_of_le hk (Nat.sub_le _ 1)) with ⟨_, _, hgetK⟩
    have hk1Lt : k + 1 < cs.length := by
      rw [hcsLen, ← Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hqge2)]
      exact Nat.add_lt_add_right hk 1
    rcases allVarSymNodesB_mem hvarsB (splitInitLast?_mem_init cs varNodes bodyNode hsp k hk1Lt _
      hgetK) with ⟨hprefLt, hvsP⟩
    have hallLt := Nat.lt_of_lt_of_le hprefLt hpfxPref.1
    have hpEq := hpfxPref.2 _ hprefLt; rw [Array.getElem?_eq_getElem hallLt] at hpEq
    rw [← Option.some.inj hpEq] at hvsP; exact hvarNodeOf _ hallLt hvsP
private theorem nodup_map_range {n : Nat} {f : Nat → Nat} (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    : ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun i j hij hjm => hinj i j hij (Nat.lt_succ_of_lt hjm)), by simp,
      fun a ha b hb hEq => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    exact hinj i m (List.mem_range.mp hi) (Nat.lt_succ_self m) hEq
private theorem substLookup?_eq_none {bvars : List (Nat × Nat)} {symId : Nat} (h : ∀ pr ∈ bvars,
    pr.1 ≠ symId) : substLookup? bvars symId = none := by
  unfold substLookup?; rw [List.find?_eq_none.mpr fun pr hpr => by simp [beq_iff_eq, h pr hpr]]; rfl
private theorem substLookup?_eq_some_of_nodup {bvars : List (Nat × Nat)} {symId w : Nat}
    (hnd : (bvars.map Prod.fst).Nodup) (hmem : (symId, w) ∈ bvars) :
    substLookup? bvars symId = some w := by
  induction bvars with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨s, v⟩; rcases List.nodup_cons.mp hnd with ⟨hnotMem, hndRest⟩
    unfold substLookup?; dsimp only [List.find?]; by_cases hs : (s == symId) = true
    · simp only [hs, Option.map]; have hsEq := beq_iff_eq.mp hs; subst hsEq
      rcases List.mem_cons.mp hmem with hEq | htail
      · exact congrArg (some ∘ Prod.snd) hEq.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) htail) hnotMem
    · simp only [Bool.eq_false_iff.mpr hs]; rcases List.mem_cons.mp hmem with hEq | htail
      · cases hEq; simp at hs
      · exact ih hndRest htail
private def SubstContOk (d : DagView) (bvars : List (Nat × Nat)) (bodyTid instTid : Nat) (stk : List
    (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk.getD (2 * j + 1) 0#32).toNat <
    d.nNodes) ∧ ((∀ j < sp, DagSubstRel d bvars (stk.getD (2 * j) 0#32).toNat (stk.getD (2 * j + 1)
    0#32).toNat) → DagSubstRel d bvars bodyTid instTid)
private abbrev SubstInv (in0Ptr certPtr workPtr capW : BitVec 64) (in0 cert : List UInt8) (p : Prob)
    (c : Cert) (wl : WorkLayout) (remScr bodyTid instTid : Nat) (bvars : List (Nat × Nat)) (ws :
    CpcWork) (F : Mem 64 → Prop) (xs : Tup Val [i64]) (mNext : Mem 64) : Prop :=
  xs.1.toNat ≤ capW.toNat ∧ ∃ stkNext : List (BitVec 32), stkNext.length = 2 * capW.toNat ∧
    ScrAt in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F stkNext mNext ∧
    SubstContOk ⟨p, c⟩ bvars bodyTid instTid stkNext xs.1.toNat
private theorem substContOk_init {d : DagView} {bvars : List (Nat × Nat)} {bodyW instW : BitVec 32}
    {stk0 : List (BitVec 32)} (hlen : 2 ≤ stk0.length) (hbody : bodyW.toNat < d.nNodes) (hinst :
    instW.toNat < d.nNodes) : SubstContOk d bvars bodyW.toNat instW.toNat ((stk0.set 0 bodyW).set 1
    instW) 1 := by
  have ⟨h0, h1⟩ := pair_set_getD_self (stk := stk0) (k := 0) (a := bodyW) (b := instW)
    (Nat.lt_of_lt_of_le (by decide) hlen)
  exact ⟨fun j hj => by rw [Nat.lt_one_iff.mp hj, h0, h1]; exact ⟨hbody, hinst⟩,
    fun hall => by have hr := hall 0 (by decide); rwa [h0, h1] at hr⟩
private theorem substContOk_replace_top {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp
    sp' : Nat} {stk stk' : List (BitVec 32)} (hcont : SubstContOk d bvars bodyTid instTid stk (sp +
    1)) (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧
    stk'.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hnewB : ∀ j, sp ≤ j → j < sp' →
    (stk'.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk'.getD (2 * j + 1) 0#32).toNat < d.nNodes) (htop
    : (∀ j, sp ≤ j → j < sp' → DagSubstRel d bvars (stk'.getD (2 * j) 0#32).toNat (stk'.getD (2 * j
    + 1) 0#32).toNat) → DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1)
    0#32).toNat) : SubstContOk d bvars bodyTid instTid stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩; rw [e0, e1]; exact hcont.1 j (Nat.lt_succ_of_lt hlt)
    else hnewB j (Nat.le_of_not_lt hlt) hj,
   fun hall => hcont.2 fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩
      have hr := hall j (Nat.lt_of_lt_of_le hlt hle); rwa [e0, e1] at hr
    else (nat_eq_of_not_lt_lt_succ hlt hj) ▸ htop fun i _ hhi => hall i hhi⟩
private theorem substContOk_pop {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp : Nat}
    {stk : List (BitVec 32)} (hcont : SubstContOk d bvars bodyTid instTid stk (sp + 1)) (htop :
    DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk d bvars bodyTid instTid stk sp :=
  substContOk_replace_top hcont (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)) (fun _ => htop)
private theorem substContOk_push1 {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp sp' :
    Nat} {stk : List (BitVec 32)} {cu cw : BitVec 32} {cuU cwU : UInt32} (hcont : SubstContOk d
    bvars bodyTid instTid stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen : 2 * sp + 2 ≤ stk.length) (hcu
    : cu = cuU.toBitVec) (hcw : cw = cwU.toBitVec) (hcuLt : cuU.toNat < d.nNodes) (hcwLt : cwU.toNat
    < d.nNodes) (hmk : DagSubstRel d bvars cuU.toNat cwU.toNat → DagSubstRel d bvars (stk.getD (2 *
    sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid
    ((stk.set (2 * sp) cu).set (2 * sp + 1) cw) sp' := by
  subst hsp'; have ⟨hg0, hg1⟩ := pair_set_getD_self (a := cu) (b := cw)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen)
  refine substContOk_replace_top hcont (Nat.le_succ sp) (fun j hj => pair_set_getD_ne (Nat.ne_of_lt
    hj)) (fun j hlo hhi => by
      rw [nat_eq_of_le_lt_succ hlo hhi, hg0, hg1, hcu, hcw]; exact ⟨hcuLt, hcwLt⟩)
    (fun hrel => by
      have hr := hrel sp (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [hg0, hg1, hcu, hcw] at hr; exact hmk hr)
private theorem substContOk_push2 {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp sp' :
    Nat} {stk : List (BitVec 32)} {u0 w0 u1 w1 : BitVec 32} {u0U w0U u1U w1U : UInt32} (hcont :
    SubstContOk d bvars bodyTid instTid stk (sp + 1)) (hsp' : sp' = sp + 2) (hlen : 2 * sp + 4 ≤
    stk.length) (hu0 : u0 = u0U.toBitVec) (hw0 : w0 = w0U.toBitVec) (hu1 : u1 = u1U.toBitVec) (hw1 :
    w1 = w1U.toBitVec) (hu0Lt : u0U.toNat < d.nNodes) (hw0Lt : w0U.toNat < d.nNodes) (hu1Lt :
    u1U.toNat < d.nNodes) (hw1Lt : w1U.toNat < d.nNodes) (hmk : DagSubstRel d bvars u0U.toNat
    w0U.toNat → DagSubstRel d bvars u1U.toNat w1U.toNat → DagSubstRel d bvars (stk.getD (2 * sp)
    0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid
    ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1) + 1) w1)
    sp' := by
  subst hsp'; let s1 := (stk.set (2 * sp) u0).set (2 * sp + 1) w0
  have ⟨hs0, hs1⟩ := pair_set_getD_self (stk := stk) (a := u0) (b := w0)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hlen)
  have ⟨hn0, hn1⟩ := pair_set_getD_ne (stk := s1) (a := u1) (b := w1) (Nat.ne_of_lt
    (Nat.lt_succ_self sp))
  have hgu0 := hn0.trans hs0; have hgw0 := hn1.trans hs1
  have ⟨hgu1, hgw1⟩ := pair_set_getD_self (stk := s1) (k := sp + 1) (a := u1) (b := w1) (by
    rw [List.length_set, List.length_set]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hlen)
  refine substContOk_replace_top hcont (Nat.le_add_right sp 2)
    (fun j hj => by
      have ⟨a0, a1⟩ := pair_set_getD_ne (stk := s1) (k := sp + 1) (a := u1) (b := w1)
        (Nat.ne_of_lt (Nat.lt_succ_of_lt hj))
      have ⟨b0, b1⟩ := pair_set_getD_ne (stk := stk) (k := sp) (a := u0) (b := w0) (Nat.ne_of_lt hj)
      exact ⟨a0.trans b0, a1.trans b1⟩)
    (fun j hlo hhi => (nat_eq_or_succ hlo hhi).elim
      (fun h => by subst h; rw [hgu0, hgw0, hu0, hw0]; exact ⟨hu0Lt, hw0Lt⟩)
    (fun h => by subst h; rw [hgu1, hgw1, hu1, hw1]; exact ⟨hu1Lt, hw1Lt⟩))
    (fun hrel => by
      have hr0 := hrel sp (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))
      have hr1 := hrel (sp + 1) (Nat.le_succ sp) (Nat.lt_succ_self _)
      rw [hgu0, hgw0, hu0, hw0] at hr0; rw [hgu1, hgw1, hu1, hw1] at hr1; exact hmk hr0 hr1)
private def SubstPoolLoopInv (d : DagView) (scrBase : BitVec 64) (Rscr : Mem 64 → Prop) (stk : List
    (BitVec 32)) (sp1 capN startK u w : Nat) (unr wnr : NodeRec) (huPool : unr.a0.toNat +
    unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode
    w).size) (spC : BitVec 64) (ciW : BitVec 32) (mI : Mem 64) : Prop :=
  startK ≤ ciW.toNat ∧ ciW.toNat ≤ unr.a1.toNat ∧ spC.toNat = sp1 + (ciW.toNat - startK) ∧ spC.toNat
    ≤ capN ∧ ∃ stkC : List (BitVec 32), stkC.length = 2 * capN ∧ (array (t := i32) scrBase stkC ⋆
    Rscr) mI ∧ (∀ j < sp1, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1)
    0#32 = stk.getD (2 * j + 1) 0#32) ∧ (∀ i, startK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) →
    stkC.getD (2 * (sp1 + (i - startK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat +
    i]'(nat_add_lt_of_lt_le hi huPool)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i - startK)) + 1) 0#32 =
    (((d.poolForNode w)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi hwPool)).toBitVec))
private theorem substPoolLoopInv_step {d : DagView} {scrBase : BitVec 64} {Rscr : Mem 64 → Prop}
    {stk stkC : List (BitVec 32)} {sp1 capN startK u w : Nat} {unr wnr : NodeRec} {huPool :
    unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size} {hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    (d.poolForNode w).size} {spC spC' : BitVec 64} {ciW ciW' : BitVec 32} {mI2 : Mem 64} (hciLo :
    startK ≤ ciW.toNat) (hciLt : ciW.toNat < unr.a1.toNat) (hspCEq : spC.toNat = sp1 + (ciW.toNat -
    startK)) (hspCLt : spC.toNat < capN) (hciSucc : ciW'.toNat = ciW.toNat + 1) (hspCSucc :
    spC'.toNat = spC.toNat + 1) (hstkCLen : stkC.length = 2 * capN) (hmI2 : (array (t := i32)
    scrBase ((stkC.set (2 * spC.toNat) (((d.poolForNode u)[unr.a0.toNat +
    ciW.toNat]'(nat_add_lt_of_lt_le hciLt huPool)).toBitVec)).set (2 * spC.toNat + 1)
    (((d.poolForNode w)[wnr.a0.toNat + ciW.toNat]'(nat_add_lt_of_lt_le hciLt hwPool)).toBitVec)) ⋆
    Rscr) mI2) (hpresC : ∀ j < sp1, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 *
    j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushedC : ∀ i, startK ≤ i → i < ciW.toNat → (hi : i
    < unr.a1.toNat) → stkC.getD (2 * (sp1 + (i - startK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat +
    i]'(nat_add_lt_of_lt_le hi huPool)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i - startK)) + 1) 0#32 =
    (((d.poolForNode w)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi hwPool)).toBitVec)) :
    SubstPoolLoopInv d scrBase Rscr stk sp1 capN startK u w unr wnr huPool hwPool spC' ciW' mI2 :=
    by
  have hsp1LeSpC : sp1 ≤ spC.toNat := hspCEq ▸ Nat.le_add_right sp1 _
  let au := ((d.poolForNode u)[unr.a0.toNat + ciW.toNat]'(nat_add_lt_of_lt_le hciLt
    huPool)).toBitVec
  let bw := ((d.poolForNode w)[wnr.a0.toNat + ciW.toNat]'(nat_add_lt_of_lt_le hciLt
    hwPool)).toBitVec
  refine ⟨hciSucc ▸ Nat.le_succ_of_le hciLo, hciSucc ▸ hciLt, hciSucc ▸ hspCSucc ▸ nat_sub_succ_eq
    hciLo hspCEq, hspCSucc ▸ hspCLt, _, (by rw [List.length_set, List.length_set, hstkCLen]), hmI2,
    fun j hj => by
      have ⟨e0, e1⟩ := pair_set_getD_ne (stk := stkC) (k := spC.toNat) (j := j) (a := au) (b := bw)
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hsp1LeSpC))
      exact ⟨e0.trans (hpresC j hj).1, e1.trans (hpresC j hj).2⟩,
    fun i hlo hhi hiA1 => if hilt : i < ciW.toNat then by
      have ⟨e0, e1⟩ := pair_set_getD_ne (stk := stkC) (k := spC.toNat) (j := sp1 + (i - startK))
        (a := au) (b := bw) (Nat.ne_of_lt (hspCEq ▸ Nat.add_lt_add_left
        (Nat.sub_lt_sub_right hlo hilt) sp1))
      exact ⟨e0.trans (hpushedC i hlo hilt hiA1).1, e1.trans (hpushedC i hlo hilt hiA1).2⟩
    else by
      have hiEq := nat_eq_of_not_lt_lt_succ hilt (hciSucc ▸ hhi)
      subst hiEq; rw [← hspCEq]; exact pair_set_getD_self (hstkCLen ▸ nat_two_mul_add1_lt hspCLt)⟩
private theorem substContOk_push_pool {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp
    spC startK u w : Nat} {stk stkC : List (BitVec 32)} {unr wnr : NodeRec} (hcont : SubstContOk d
    bvars bodyTid instTid stk (sp + 1)) (hskLe : startK ≤ unr.a1.toNat) (hspC : spC = sp +
    (unr.a1.toNat - startK)) (huPool : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool
    : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode w).size) (hpres : ∀ j < sp, stkC.getD (2 * j)
    0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushed
    : ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → stkC.getD (2 * (sp + (i - startK))) 0#32 =
    (((d.poolForNode u)[unr.a0.toNat + i]'(nat_add_lt_of_lt_le hi huPool)).toBitVec) ∧ stkC.getD (2
    * (sp + (i - startK)) + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi
    hwPool)).toBitVec)) (hchildLt : ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → ((d.poolForNode
    u)[unr.a0.toNat + i]'(nat_add_lt_of_lt_le hi huPool)).toNat < d.nNodes ∧ ((d.poolForNode
    w)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi hwPool)).toNat < d.nNodes) (hmk : (∀ k, startK ≤ k
    → k < unr.a1.toNat → ((d.poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧ ((d.poolForNode
    w)[wnr.a0.toNat + k]?).isSome = true) → (∀ k, startK ≤ k → k < unr.a1.toNat → ∀ cu cw,
    (d.poolForNode u)[unr.a0.toNat + k]? = some cu → (d.poolForNode w)[wnr.a0.toNat + k]? = some cw
    → DagSubstRel d bvars cu.toNat cw.toNat) → DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat
    (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid stkC spC := by
  subst hspC; refine substContOk_replace_top hcont (Nat.le_add_right sp _) hpres
    (fun j hlo hhi => by
      have hiLt := nat_sub_shift_lt hskLe hlo hhi
      rcases hpushed (startK + (j - sp)) (Nat.le_add_right _ _) hiLt with ⟨e0, e1⟩
      rw [nat_sub_shift_cancel hlo] at e0 e1; rw [e0, e1]
      exact hchildLt (startK + (j - sp)) (Nat.le_add_right _ _) hiLt)
    (fun hrel => hmk
      (fun k _ hk => ⟨by rw [Array.getElem?_eq_getElem (nat_add_lt_of_lt_le hk huPool)]; rfl,
                      by rw [Array.getElem?_eq_getElem (nat_add_lt_of_lt_le hk hwPool)]; rfl⟩)
      (fun k hkLo hkHi cu cw hcu hcw => by
        rw [Array.getElem?_eq_getElem (nat_add_lt_of_lt_le hkHi huPool), Option.some.injEq] at hcu
        rw [Array.getElem?_eq_getElem (nat_add_lt_of_lt_le hkHi hwPool), Option.some.injEq] at hcw
        subst hcu hcw; rcases hpushed k hkLo hkHi with ⟨e0, e1⟩
        have hr := hrel (sp + (k - startK)) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (Nat.sub_lt_sub_right hkLo hkHi) sp); rwa [e0, e1] at hr))
section SubstDagPriv
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
  {in0Ptr certPtr workPtr capW sp1 : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
  {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
  {wl : WorkLayout} {remScr bodyTid instTid : Nat} {bvars : List (Nat × Nat)}
  {ws : CpcWork} {F : Mem 64 → Prop} {stk : List (BitVec 32)} {unr wnr : NodeRec}
private theorem subst_app_children_lt {u w : Nat} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c
    allSorts allSyms allNodes) (huLt : u < dN p c) (hwLt : w < dN p c) (hunr : dR p c u = some unr)
    (hwnr : dR p c w = some wnr) (huar : unr.ar = .symApp) (hwar : wnr.ar = .symApp) (ha1 : unr.a1 =
    wnr.a1) (huPool : unr.a0.toNat + unr.a1.toNat ≤ (dP p c u).size) (hwPool : wnr.a0.toNat +
    unr.a1.toNat ≤ (dP p c w).size) : ∀ i, 1 ≤ i → (hi : i < unr.a1.toNat) → ((dP p c
    u)[unr.a0.toNat + i]'(nat_add_lt_of_lt_le hi huPool)).toNat < dN p c ∧ ((dP p c w)[wnr.a0.toNat
    + i]'(nat_add_lt_of_lt_le hi hwPool)).toNat < dN p c :=
    fun i hlo hi => by
  have hunb := nr_app_bounds hctx huLt hunr huar; have hwnb := nr_app_bounds hctx hwLt hwnr hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  have hu0Lt : unr.a0.toNat < (dP p c u).size :=
    nat_add_lt_of_lt_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) hunb.2.1) huPool
  have hw0Lt : wnr.a0.toNat < (dP p c w).size :=
    nat_add_lt_of_lt_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) hwnb.2.1) (ha1N ▸ hwPool)
  have hu1 := (hunb.2.2.2 hu0Lt).2 (i - 1) (Nat.sub_lt_sub_right hlo hi)
    (nat_add1_sub1 hlo ▸ nat_add_lt_of_lt_le hi huPool)
  have hw1 := (hwnb.2.2.2 hw0Lt).2 (i - 1) (Nat.sub_lt_sub_right hlo (ha1N ▸ hi))
    (nat_add1_sub1 hlo ▸ nat_add_lt_of_lt_le hi hwPool)
  have huEq : (dP p c u)[unr.a0.toNat + 1 + (i - 1)]'(nat_add1_sub1 hlo ▸
      nat_add_lt_of_lt_le hi huPool) = (dP p c u)[unr.a0.toNat + i]'(nat_add_lt_of_lt_le hi
      huPool) := by congr 1; exact nat_add1_sub1 hlo
  have hwEq : (dP p c w)[wnr.a0.toNat + 1 + (i - 1)]'(nat_add1_sub1 hlo ▸
      nat_add_lt_of_lt_le hi hwPool) = (dP p c w)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi
      hwPool) := by congr 1; exact nat_add1_sub1 hlo
  exact ⟨Nat.lt_trans (huEq ▸ hu1) huLt, Nat.lt_trans (hwEq ▸ hw1) hwLt⟩
private theorem subst_pooled_children_lt {u w : Nat} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c
    allSorts allSyms allNodes) (huLt : u < dN p c)
    (hwLt : w < dN p c) (hunr : dR p c u = some unr) (hwnr : dR p c w = some wnr)
    (huar : unr.ar = .pooled) (hwar : wnr.ar = .pooled) (hop : wnr.op = unr.op)
    (ha1 : unr.a1 = wnr.a1) (huPool : unr.a0.toNat + unr.a1.toNat ≤ (dP p c u).size)
    (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (dP p c w).size) :
    let startK := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
    ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) →
      ((dP p c u)[unr.a0.toNat + i]'(nat_add_lt_of_lt_le hi huPool)).toNat < dN p c ∧
      ((dP p c w)[wnr.a0.toNat + i]'(nat_add_lt_of_lt_le hi hwPool)).toNat < dN p c :=
    fun i hlo hi => by
  have hunb := nr_pool_bounds hctx huLt hunr huar; have hwnb := nr_pool_bounds hctx hwLt hwnr hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  rcases hunb.2 with ⟨huU, _, hu3, huUpdB⟩ | ⟨huNU, _, huGenB⟩
  · have hwU : wnr.op = NodeOp.dtUpdater.toUInt16 := hop.trans huU
    simp only [huU, beq_self_eq_true, ↓reduceIte] at hlo
    rcases hwnb.2 with ⟨_, _, hw3, hwUpdB⟩ | ⟨hwNU, _⟩
    · rcases huUpdB (nat_add_lt_of_lt_le (hu3 ▸ (by decide : 0 < 3)) huPool)
        (nat_add_lt_of_lt_le (hu3 ▸ (by decide : 1 < 3)) huPool)
        (nat_add_lt_of_lt_le (hu3 ▸ (by decide : 2 < 3)) huPool) with ⟨_, hu1, hu2⟩
      rcases hwUpdB (nat_add_lt_of_lt_le (hu3 ▸ (by decide : 0 < 3)) hwPool)
        (nat_add_lt_of_lt_le (hu3 ▸ (by decide : 1 < 3)) hwPool)
        (nat_add_lt_of_lt_le (hu3 ▸ (by decide : 2 < 3)) hwPool) with ⟨_, hw1, hw2⟩
      rcases nat_eq_or_succ hlo (by rw [show (1 + 2 : Nat) = 3 from rfl, ← hu3]; exact hi) with
        rfl | rfl
      · exact ⟨Nat.lt_trans hu1 huLt, Nat.lt_trans hw1 hwLt⟩
      · exact ⟨Nat.lt_trans hu2 huLt, Nat.lt_trans hw2 hwLt⟩
    · exact absurd hwU hwNU
  · have hwNU : wnr.op ≠ NodeOp.dtUpdater.toUInt16 := by rwa [hop]
    rcases hwnb.2 with ⟨hwU, _⟩ | ⟨_, _, hwGenB⟩
    · exact absurd hwU hwNU
    · exact ⟨Nat.lt_trans (huGenB i hi (nat_add_lt_of_lt_le hi huPool)) huLt,
        Nat.lt_trans (hwGenB i (ha1N ▸ hi) (nat_add_lt_of_lt_le hi hwPool)) hwLt⟩
private noncomputable abbrev substPool0EqExpr (uAddr upbArg wAddr wpbArg : Arg Val i64)
    (okExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .load i32 uAddr fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_65 => .call
    (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (upbArg, .var p_65.1, ()) fun p_66 => .load i32
    wAddr fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_67 => .call (as := [i64, i64])
    (bs := [i32]) "cpc_rd_u32" (wpbArg, .var p_67.1, ()) fun p_68 => .let_ ⟨.cmp .ne i32 .bool rfl,
    (.var p_66.1, .var p_68.1, ())⟩ fun p_69 => .jnz (.var p_69.1) (.ret (.imm 0, ())) okExpr
private theorem wp_subst_pool0_eq (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {u w : Nat} {Rdag RnrU
    RnrW : Mem 64 → Prop} {okExpr : Expr Val Cont [i64]} (hctx : RDCtx in0Ptr certPtr in0 cert p rom
    c allSorts allSyms allNodes) (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) mL) (hmUnr
    : (bytes (rawNodeAddr in0Ptr certPtr in0 cert u) (rawNodeRec in0 cert u).toBytes ⋆ RnrU) mL)
    (hmWnr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert w) (rawNodeRec in0 cert w).toBytes ⋆ RnrW)
    mL) (hua0Eq : (rawNodeRec in0 cert u).a0 = unr.a0.toBitVec) (hwa0Eq : (rawNodeRec in0 cert w).a0
    = wnr.a0.toBitVec) (hu0Lt : unr.a0.toNat < (dP p c u).size) (hw0Lt : wnr.a0.toNat < (dP p c
    w).size) (herr0 : Q (0#64, ()) mL) (hok : (dP p c u)[unr.a0.toNat]? = (dP p c w)[wnr.a0.toNat]?
    → wp Γ Q X okExpr mL) : wp Γ Q X (substPool0EqExpr (.var (rawNodeAddr in0Ptr certPtr in0 cert
    u)) (.var (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ u)) in0Ptr certPtr
    in0 cert)) (.var (rawNodeAddr in0Ptr certPtr in0 cert w)) (.var (rawLocalPoolBase (decide
    ((probHdrAt in0).toWire.nNodes.toNat ≤ w)) in0Ptr certPtr in0 cert)) okExpr) mL := by
  refine wp_ld_nr_a0 hmUnr rfl ?_; frecipe fg
  refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (nid := u) (idx := unr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hua0Eq, UInt32.toNat_toBitVec]) hu0Lt ?_
  refine wp_ld_nr_a0 hmWnr rfl ?_; frecipe fg
  refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (nid := w) (idx := wnr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hwa0Eq, UInt32.toNat_toBitVec]) hw0Lt ?_
  frecipe guard_f herr0; refine hok ?_
  rw [Array.getElem?_eq_getElem hu0Lt, Array.getElem?_eq_getElem hw0Lt]
  congr 1; exact UInt32.toBitVec_inj.mp hc
private noncomputable abbrev substPoolLoopExpr (uAddr wAddr capArg scrArg upbArg wpbArg sp1Arg :
    Arg Val i64) (sciArg : Arg Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]]) (fun Js_5 => .cons (fun p_67 => .let_ ⟨.add i64, (uAddr, .imm 4,
    ())⟩ fun p_68 => .load i32 (.var p_68.1) fun ld => .let_ ⟨.cmp .ult i32 .bool rfl, (.var
    p_67.2.1, .var ld, ())⟩ fun p_69 => .jnz (.var p_69.1) (.let_ ⟨.cmp .uge i64 .bool rfl, (.var
    p_67.1, capArg, ())⟩ fun p_70 => .jnz (.var p_70.1) (.ret (.imm 0, ())) (.let_ ⟨.shl i64, (.var
    p_67.1, .imm 1, ())⟩ fun p_71 => .let_ ⟨.mul i64, (.var p_71.1, .imm 4, ())⟩ fun p_72 => .let_
    ⟨.add i64, (scrArg, .var p_72.1, ())⟩ fun p_73 => .load i32 uAddr fun ld => .let_ ⟨.zext 32 64,
    (.var ld, ())⟩ fun p_74 => .let_ ⟨.zext 32 64, (.var p_67.2.1, ())⟩ fun p_75 => .let_ ⟨.add i64,
    (.var p_74.1, .var p_75.1, ())⟩ fun p_76 => .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
    (upbArg, .var p_76.1, ()) fun p_77 => .store (.var p_77.1) (.var p_73.1) (.let_ ⟨.shl i64, (.var
    p_67.1, .imm 1, ())⟩ fun p_78 => .let_ ⟨.add i64, (.var p_78.1, .imm 1, ())⟩ fun p_79 => .let_
    ⟨.mul i64, (.var p_79.1, .imm 4, ())⟩ fun p_80 => .let_ ⟨.add i64, (scrArg, .var p_80.1, ())⟩
    fun p_81 => .load i32 wAddr fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p_82a => .let_
    ⟨.zext 32 64, (.var p_67.2.1, ())⟩ fun p_82 => .let_ ⟨.add i64, (.var p_82a.1, .var p_82.1, ())⟩
    fun p_82b => .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (wpbArg, .var p_82b.1, ())
    fun p_82c => .store (.var p_82c.1) (.var p_81.1) (.let_ ⟨.add i64, (.var p_67.1, .imm 1, ())⟩
    fun p_82d => .let_ ⟨.add i32, (.var p_67.2.1, .imm 1, ())⟩ fun p_83 => .jump Js_5.1 (.var
    p_82d.1, .var p_83.1, ()))))) (.jump Jexit (.var p_67.1, ()))) .nil) fun Js => .jump Js.1
    (sp1Arg, sciArg, ())
private theorem wp_subst_pool_loop (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {startK u w : Nat}
    {sciArg : Arg Val i32} {Jexit : Cont [i64]} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c
    allSorts allSyms allNodes) (huLt : u < p.nodes.size + c.nodesX.size) (hwLt : w < p.nodes.size +
    c.nodesX.size) (hsciVal : sciArg.val.toNat = startK) (hskLe : startK ≤ unr.a1.toNat) (hsp1Le :
    sp1.toNat ≤ capW.toNat) (h8capFit : 8 * capW.toNat < 2 ^ 64) (hstkLen : stk.length = 2 *
    capW.toNat) (hmL : ScrAt in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F stk mL)
    (hcont1 : SubstContOk ⟨p, c⟩ bvars bodyTid instTid stk (sp1.toNat + 1)) (hua0Eq : (rawNodeRec
    in0 cert u).a0 = unr.a0.toBitVec) (hua1Eq : (rawNodeRec in0 cert u).a1 = unr.a1.toBitVec)
    (hwa0Eq : (rawNodeRec in0 cert w).a0 = wnr.a0.toBitVec) (huPoolD : unr.a0.toNat + unr.a1.toNat ≤
    (dP p c u).size) (hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (dP p c w).size) (hret0 : ∀ {m' : Mem
    64} {stk' : List (BitVec 32)}, stk'.length = 2 * capW.toNat → ScrAt in0Ptr certPtr workPtr in0
    cert wl remScr (2 * capW.toNat) ws F stk' m' → Q (0#64, ()) m') (hJspC3 : ∀ xs mNext, SubstInv
    in0Ptr certPtr workPtr capW in0 cert p c wl remScr bodyTid instTid bvars ws F xs mNext → Jexit
    xs mNext) (hchildLt : ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → ((dP p c u)[unr.a0.toNat +
    i]'(nat_add_lt_of_lt_le hi huPoolD)).toNat < dN p c ∧ ((dP p c w)[wnr.a0.toNat +
    i]'(nat_add_lt_of_lt_le hi hwPoolD)).toNat < dN p c) (hmk : (∀ k, startK ≤ k → k < unr.a1.toNat
    → ((dP p c u)[unr.a0.toNat + k]?).isSome = true ∧ ((dP p c w)[wnr.a0.toNat + k]?).isSome = true)
    → (∀ k, startK ≤ k → k < unr.a1.toNat → ∀ cu cw, (dP p c u)[unr.a0.toNat + k]? = some cu → (dP p
    c w)[wnr.a0.toNat + k]? = some cw → DagSubstRel ⟨p, c⟩ bvars cu.toNat cw.toNat) → DagSubstRel
    ⟨p, c⟩ bvars (stk.getD (2 * sp1.toNat) 0#32).toNat (stk.getD (2 * sp1.toNat + 1) 0#32).toNat) :
    wp Γ Q X (substPoolLoopExpr (.var (rawNodeAddr in0Ptr certPtr in0 cert u)) (.var (rawNodeAddr
    in0Ptr certPtr in0 cert w)) (.var capW) (.var (workPtr + BitVec.ofNat 64 wl.scratchOff)) (.var
    (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ u)) in0Ptr certPtr in0 cert))
    (.var (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ w)) in0Ptr certPtr in0
    cert)) (.var sp1) sciArg Jexit) mL := by
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have h42cap : 4 * (2 * capW.toNat) < 2 ^ 64 := by rwa [← Nat.mul_assoc]
  refine wp_loop_inv_mu (ts := [i64, i32]) (fun pr mI => SubstPoolLoopInv ⟨p, c⟩ scrBase
    (cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F) stk sp1.toNat
    capW.toNat startK u w unr wnr huPoolD hwPoolD pr.1 pr.2.1 mI) (fun pr => unr.a1.toNat -
    pr.2.1.toNat) (fun _ hJI => by
      frecipe fg; exact hJI (sp1, sciArg.val, ()) mL ⟨hsciVal ▸ Nat.le_refl _, hsciVal ▸ hskLe,
        by rw [hsciVal, Nat.sub_self, Nat.add_zero], hsp1Le, stk, hstkLen, hmL,
        fun _ _ => ⟨rfl, rfl⟩, fun _ h1 h2 _ => absurd (hsciVal ▸ h2) (Nat.not_lt_of_ge h1)⟩)
    (fun _ pr mI hI ihI => by
      rcases pr with ⟨spC, ciW, ⟨⟩⟩
      rcases hI with ⟨hciLo, hciLe, hspCEq, hspCLe, stkC, hstkCLen, hmI, hpresC, hpushedC⟩
      dsimp (config := { zeta := false }) only [Blocks.get_here]
      rcases cpcWorkRestFrame_node hctx huLt hmI with ⟨_, _, _, hmUnrI⟩
      frecipe fg; refine wp_ld_nr_a1 hmUnrI rfl ?_; frecipe split1
      · have hciLt : ciW.toNat < unr.a1.toNat := by
          have h1 : ciW.toNat < (rawNodeRec in0 cert u).a1.toNat := hc
          rwa [hua1Eq, UInt32.toNat_toBitVec] at h1
        frecipe guard_f (hret0 hstkCLen hmI); have hspCLtCap : spC.toNat < capW.toNat :=
          Nat.lt_of_not_ge hc
        rcases cpcWorkRestFrame_node hctx huLt hmI with ⟨_, _, hmDagI0, hmUnrI0⟩
        frecipe fg; refine wp_ld_nr_a0 hmUnrI0 rfl ?_; frecipe fg
        refine wp_call_rd_pool_at hRd32 hctx hmDagI0 rfl (nid := u) (idx := unr.a0.toNat +
          ciW.toNat) ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hua0Eq, UInt32.toNat_toBitVec]))
          (nat_add_lt_of_lt_le hciLt huPoolD) ?_
        refine wp_store_array32 hmI (i := 2 * spC.toNat) (stk_even_addr scrBase spC
          (nat_mul8_lt_of_lt_le hspCLtCap (Nat.le_of_lt h42cap)))
          (hstkCLen ▸ nat_two_mul_lt hspCLtCap) fun mI1 hmI1 => ?_
        rcases cpcWorkRestFrame_node hctx hwLt hmI1 with ⟨_, _, hmDagI1, hmWnrI1⟩
        frecipe fg; refine wp_ld_nr_a0 hmWnrI1 rfl ?_; frecipe fg
        refine wp_call_rd_pool_at hRd32 hctx hmDagI1 rfl (nid := w) (idx := wnr.a0.toNat +
          ciW.toNat) ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hwa0Eq, UInt32.toNat_toBitVec]))
          (nat_add_lt_of_lt_le hciLt hwPoolD) ?_
        refine wp_store_array32 hmI1 (i := 2 * spC.toNat + 1) (stk_odd_addr scrBase spC
          (nat_mul8_add4_lt hspCLtCap (Nat.le_of_lt h42cap)))
          (by rw [List.length_set, hstkCLen]; exact nat_two_mul_add1_lt hspCLtCap)
          fun mI2 hmI2 => ?_
        have hciSucc := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hciLt unr.a1.toBitVec.isLt)
        have hspCSucc := bv64_add1_val_toNat (x := spC) (Nat.lt_of_le_of_lt hspCLtCap capW.isLt)
        frecipe fg; exact ihI (spC + (1 : Val i64), ciW + (1 : Val i32), ()) mI2
          (by dsimp only; rw [hciSucc]; exact Nat.sub_lt_sub_left hciLt (Nat.lt_succ_self _))
          (substPoolLoopInv_step hciLo hciLt hspCEq hspCLtCap hciSucc hspCSucc hstkCLen hmI2
            hpresC hpushedC)
      · have hciEq := Nat.le_antisymm hciLe (Nat.le_of_not_lt (by
          have h1 : ¬ ciW.toNat < (rawNodeRec in0 cert u).a1.toNat := hc; rwa [hua1Eq] at h1))
        frecipe fg; exact hJspC3 (spC, ()) mI ⟨hspCLe, stkC, hstkCLen, hmI,
          substContOk_push_pool (spC := spC.toNat) hcont1 hskLe (hciEq ▸ hspCEq) huPoolD hwPoolD
            hpresC (fun i h1 h2 => hpushedC i h1 (hciEq.symm ▸ h2) h2) hchildLt hmk⟩)
private noncomputable abbrev substVarBranchExpr (uAddr qpbaseArg in0Arg certArg stepBaseArg tidxArg
    sp1Arg : Arg Val i64) (nvArg bpoArg uArg wArg : Arg Val i32) (Jexit : Cont [i64]) :
    Expr Val Cont [i64] :=
  .load i32 uAddr fun ld_12 => .group (sig := [[i32, i32]]) (fun Js_2 => .cons (fun p_48 => .let_
    ⟨.cmp .ult i32 .bool rfl, (.var p_48.2.1, nvArg, ())⟩ fun p_49 => .jnz (.var p_49.1) (.let_
    ⟨.zext 32 64, (bpoArg, ())⟩ fun p_50 => .let_ ⟨.zext 32 64, (.var p_48.2.1, ())⟩ fun p_51 =>
    .let_ ⟨.add i64, (.var p_50.1, .var p_51.1, ())⟩ fun p_52 => .call (as := [i64, i64])
    (bs := [i32]) "cpc_rd_u32" (qpbaseArg, .var p_52.1, ()) fun p_53 => .call
    (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (in0Arg, certArg, .var p_53.1, ())
    fun p_54 => .group (sig := [[i32]]) (fun _ => .cons (fun p => .let_ ⟨.add i32, (.var p_48.2.1,
      .imm 1, ())⟩ fun p_55 => .jump Js_2.1 (.var p.1, .var p_55.1, ())) .nil) fun Js => .load i32
      (.var p_54.1) fun ld => .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, .var ld_12, ())⟩ fun p_55 =>
      .jnz (.var p_55.1) (.let_ ⟨.zext 32 64, (.var p_48.2.1, ())⟩ fun p_56 => .let_ ⟨.add i64,
        (tidxArg, .var p_56.1, ())⟩ fun p_57 => .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (stepBaseArg, .var p_57.1, ()) fun p => .let_ ⟨.cmp .ne i32 .bool rfl, (wArg, .var p.1, ())⟩
        fun p => .jnz (.var p.1) (.ret (.imm 0, ())) (.jump Js.1 (.imm 1, ()))) (.jump Js.1
        (.var p_48.1, ()))) (.let_ ⟨.cmp .eq i32 .bool rfl, (.var p_48.1, .imm 0, ())⟩ fun p => .jnz
    (.var p.1) (.let_ ⟨.cmp .ne i32 .bool rfl, (uArg, wArg, ())⟩ fun p => .jnz (.var p.1) (.ret
      (.imm 0, ())) (.jump Jexit (sp1Arg, ()))) (.jump Jexit (sp1Arg, ())))) .nil) fun Js => .jump
    Js.1 (.imm 0, .imm 0, ())
private theorem wp_subst_var_branch (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has
    "cpc_node_addr" cpcNodeAddrSpec) {stepBase targsIdx : BitVec 64} {qTid uW wW nvW bpoW : BitVec
    32} {stepWordOff nv : Nat} {RdagL RnrU : Mem 64 → Prop} {qnr : NodeRec} {targs : List UInt32}
    {bvarSym : Nat → Nat} {Jexit : Cont [i64]} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c
    allSorts allSyms allNodes) (hmDagL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ RdagL) mL) (hmUnr
    : (bytes (rawNodeAddr in0Ptr certPtr in0 cert uW.toNat) (rawNodeRec in0 cert uW.toNat).toBytes ⋆
    RnrU) mL) (hmL : ScrAt in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F stk mL)
    (hstkLen : stk.length = 2 * capW.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat) (hcont1 : SubstContOk
    ⟨p, c⟩ bvars bodyTid instTid stk (sp1.toNat + 1)) (huGetD : stk.getD (2 * sp1.toNat) 0#32 = uW)
    (hwGetD : stk.getD (2 * sp1.toNat + 1) 0#32 = wW) (huLt : uW.toNat < p.nodes.size +
    c.nodesX.size) (hwLt : wW.toNat < p.nodes.size + c.nodesX.size) (hunr : dR p c uW.toNat = some
    unr) (hua0Eq : (rawNodeRec in0 cert uW.toNat).a0 = unr.a0.toBitVec) (huVar : dagIsVarSymNodeB
    ⟨p, c⟩ uW.toNat = true) (hnvDef : nv = qnr.a1.toNat - 1) (hqpoolLe : qnr.a0.toNat + qnr.a1.toNat
    ≤ (dP p c qTid.toNat).size) (hqchildLt : ∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j <
    (dP p c qTid.toNat).size), ((dP p c qTid.toNat)[qnr.a0.toNat + j]'h).toNat < dN p c) (hbvarOf :
    ∀ i (hi : qnr.a0.toNat + i < (dP p c qTid.toNat).size) {vnr : NodeRec}, dR p c ((dP p c
    qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr → bvarSym i = vnr.a0.toNat) (hbvarsDef :
    bvars = (List.range nv).map fun i => (bvarSym i, (targs.getD i 0).toNat)) (hbvarsNd : (bvars.map
    Prod.fst).Nodup) (hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff)) (hcertFit
    : certPtr.toNat + cert.length < 2 ^ 64) (htargsBnd : 4 * (stepWordOff + targsIdx.toNat + nv) ≤
    cert.length) (htargsEq : targs = ((List.range nv).map fun j => UInt32.ofNat (u32AtBytes cert
    (stepWordOff + targsIdx.toNat + j)))) (hnvArg : nvW.toNat = nv) (hbpoArg : bpoW =
    qnr.a0.toBitVec) (herr0 : Q (0#64, ()) mL) (hJsp : ∀ xs mNext, SubstInv in0Ptr certPtr workPtr
    capW in0 cert p c wl remScr bodyTid instTid bvars ws F xs mNext → Jexit xs mNext) : wp Γ Q X
    (substVarBranchExpr (.var (rawNodeAddr in0Ptr certPtr in0 cert uW.toNat)) (.var
    (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ qTid.toNat)) in0Ptr certPtr in0
    cert)) (.var in0Ptr) (.var certPtr) (.var stepBase) (.var targsIdx) (.var sp1) (.var nvW) (.var
    bpoW) (.var uW) (.var wW) Jexit) mL := by
  let d : DagView := ⟨p, c⟩
  have hcertLt64 : cert.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  have hnvLeA1 : nv ≤ qnr.a1.toNat := hnvDef ▸ Nat.sub_le _ 1
  refine wp_ld_nr_a0 hmUnr rfl ?_
  frecipe fg; refine wp_loop_inv_mu (ts := [i32, i32]) (fun pr mI => mI = mL ∧ pr.2.1.toNat ≤ nv ∧
    ((pr.1 = 0#32 ∧ ∀ i < pr.2.1.toNat, bvarSym i ≠ unr.a0.toNat) ∨ (pr.1 = 1#32 ∧ (unr.a0.toNat,
    wW.toNat) ∈ bvars))) (fun pr => nv - pr.2.1.toNat) (fun _ hJI => by
      frecipe fg; exact hJI (0#32, 0#32, ()) mL
        ⟨rfl, Nat.zero_le _, Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    (fun _ pr mI hI ihI => by
      rcases pr with ⟨foundW, idxW, ⟨⟩⟩; rcases hI with ⟨hmIEq, hidxLe, hfoundInv⟩
      subst hmIEq; dsimp (config := { zeta := false }) only [Blocks.get_here]; frecipe split1
      · have hidxLt : idxW.toNat < nv := hnvArg ▸ hc
        have hidxLtA1 : idxW.toNat < qnr.a1.toNat := Nat.lt_of_lt_of_le hidxLt hnvLeA1
        have hbtidPool : qnr.a0.toNat + idxW.toNat < (d.poolForNode qTid.toNat).size :=
          nat_add_lt_of_lt_le hidxLtA1 hqpoolLe
        frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDagL rfl (nid := qTid.toNat)
          (idx := qnr.a0.toNat + idxW.toNat)
          (by dsimp only [Arg.val]; rw [cpc_bv64_sw_add_toNat, hbpoArg, UInt32.toNat_toBitVec])
          hbtidPool ?_
        let btid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + idxW.toNat]'hbtidPool
        have hbtidLt := hqchildLt idxW.toNat hidxLtA1 hbtidPool
        frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl hbtidLt
          (UInt32.toNat_toBitVec btid) fun bnr _ hbnr hmBnr => ?_
        have hba0Eq := nr_a0_eq hctx hbtidLt hbnr
        have hbvarIdx : bvarSym idxW.toNat = bnr.a0.toNat := hbvarOf idxW.toNat hbtidPool hbnr
        have hidxSucc := cpc_bv32_succ_val_toNat (x := idxW)
          (Nat.lt_of_le_of_lt hidxLtA1 qnr.a1.toBitVec.isLt)
        frecipe fg; refine wp_join_same (ts := [i32])
          (fun pr => (pr.1 = 0#32 ∧ ∀ i < idxW.toNat + 1, bvarSym i ≠ unr.a0.toNat) ∨
            (pr.1 = 1#32 ∧ (unr.a0.toNat, wW.toNat) ∈ bvars))
          (fun _ pr hfNext => by
            dsimp (config := { zeta := false }) only [Blocks.get_here]; frecipe fg
            exact ihI (pr.1, idxW + (1 : Val i32), ()) mI
              (by dsimp only; rw [hidxSucc]; exact Nat.sub_lt_sub_left hidxLt (Nat.lt_succ_self _))
              ⟨rfl, hidxSucc ▸ hidxLt, by rwa [hidxSucc]⟩)
          (fun _ hJf => ?_)
        refine wp_ld_nr_a0 hmBnr rfl ?_; clear hmBnr; frecipe split1
        · have hsymEq : bvarSym idxW.toNat = unr.a0.toNat := by
            have h1 := congrArg BitVec.toNat hc
            rw [hba0Eq, hua0Eq, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at h1; rwa [hbvarIdx]
          have htidxAddLt : targsIdx.toNat + idxW.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left hidxLt targsIdx.toNat) (Nat.le_trans (Nat.le_add_left _
            stepWordOff) (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (Nat.le_trans
            (by rw [← Nat.add_assoc]; exact htargsBnd) (Nat.le_of_lt hcertLt64))))
          have htidxAddI : (targsIdx + BitVec.setWidth 64 idxW).toNat =
              targsIdx.toNat + idxW.toNat := by
            rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; exact htidxAddLt),
              bv32_setWidth64_toNat]
          frecipe fg; refine wp_call_rd_targ_at hRd32 rfl hstepBase4 hcertFit htargsBnd htargsEq
            hidxLt htidxAddI (by fperm hmDagL) ?_
          frecipe guard_f herr0; have hwEqTarg : wW.toNat = (targs.getD idxW.toNat 0).toNat := by
            have h1 := congrArg BitVec.toNat hc; rwa [UInt32.toNat_toBitVec] at h1
          frecipe fg; exact hJf (1#32, ()) (Or.inr ⟨rfl, by
            rw [hbvarsDef, ← hsymEq, hwEqTarg]
            exact List.mem_map_of_mem (f := fun i => (bvarSym i, (targs.getD i 0).toNat))
              (List.mem_range.mpr hidxLt)⟩)
        · have hsymNe : bvarSym idxW.toNat ≠ unr.a0.toNat := by
            rw [hbvarIdx]; intro hEq; exact hc (by rw [hba0Eq, hua0Eq, UInt32.toNat_inj.mp hEq])
          frecipe fg; exact hJf (foundW, ()) (by
            rcases hfoundInv with ⟨hf0, hno⟩ | hfound1
            · exact Or.inl ⟨hf0, fun i hi => if hilt : i < idxW.toNat then hno i hilt
                else (nat_eq_of_not_lt_lt_succ hilt hi) ▸ hsymNe⟩
            · exact Or.inr hfound1)
      · have hidxGe : nv ≤ idxW.toNat := hnvArg ▸ Nat.le_of_not_lt hc
        rw [Nat.le_antisymm hidxLe hidxGe] at hfoundInv; frecipe split1
        · have hf0 : foundW = 0#32 := hc
          frecipe guard_f herr0; have huwEq : uW = wW := hc
          rcases hfoundInv with ⟨_, hnoAll⟩ | ⟨hf1, _⟩
          · frecipe fg; exact hJsp (sp1, ()) mI ⟨hsp1Le, stk, hstkLen, hmL, substContOk_pop hcont1
              (by rw [huGetD, hwGetD, ← huwEq]
                  exact DagSubstRel.varFree huLt hunr huVar (substLookup?_eq_none fun pr hpr h1 =>
                    by rw [hbvarsDef] at hpr; rcases List.mem_map.mp hpr with ⟨i, hi, hEq⟩
                       exact hnoAll i (List.mem_range.mp hi) ((congrArg Prod.fst hEq).trans h1)))⟩
          · exact absurd (hf0.symm.trans hf1) (by decide)
        · rcases hfoundInv with ⟨hf0, _⟩ | ⟨_, hmemBv⟩
          · exact absurd hf0 hc
          · frecipe fg; exact hJsp (sp1, ()) mI ⟨hsp1Le, stk, hstkLen, hmL, substContOk_pop hcont1
              (by rw [huGetD, hwGetD]; exact DagSubstRel.varBound huLt hwLt hunr huVar
                    (substLookup?_eq_some_of_nodup hbvarsNd hmemBv))⟩)
private noncomputable abbrev substInline2BranchExpr (uAddr wAddr sp1Arg capArg scrArg : Arg Val i64)
    (uopArg : Arg Val i32) (Jexit : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump Jexit (.var p.1, ())) .nil) fun Js =>
    .let_ ⟨.cmp .eq i32 .bool rfl, (uopArg, .imm 163, ())⟩ fun p_57 => .jnz (.var p_57.1) (.load i32
      uAddr fun ld => .load i32 wAddr fun ld_14 => .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, .var
      ld_14, ())⟩ fun p_58 => .jnz (.var p_58.1) (.ret (.imm 0, ())) (.let_ ⟨.cmp .uge i64 .bool
      rfl, (sp1Arg, capArg, ())⟩ fun p_59 => .jnz (.var p_59.1) (.ret (.imm 0, ())) (.let_ ⟨.shl
      i64, (sp1Arg, .imm 1, ())⟩ fun p_60 => .let_ ⟨.mul i64, (.var p_60.1, .imm 4, ())⟩ fun p_61 =>
      .let_ ⟨.add i64, (scrArg, .var p_61.1, ())⟩ fun p_62 => .let_ ⟨.add i64, (uAddr, .imm 4, ())⟩
      fun p_63 => .load i32 (.var p_63.1) fun ld => .store (.var ld) (.var p_62.1) (.let_ ⟨.shl i64,
      (sp1Arg, .imm 1, ())⟩ fun p_64 => .let_ ⟨.add i64, (.var p_64.1, .imm 1, ())⟩ fun p_65 =>
      .let_ ⟨.mul i64, (.var p_65.1, .imm 4, ())⟩ fun p_66 => .let_ ⟨.add i64, (scrArg, .var p_66.1,
      ())⟩ fun p_67 => .let_ ⟨.add i64, (wAddr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) fun ld =>
      .store (.var ld) (.var p_67.1) (.let_ ⟨.add i64, (sp1Arg, .imm 1, ())⟩ fun p => .jump Js.1
      (.var p.1, ())))))) (.let_ ⟨.add i64, (sp1Arg, .imm 2, ())⟩ fun p_58 => .let_ ⟨.cmp .ugt i64
      .bool rfl, (.var p_58.1, capArg, ())⟩ fun p_59 => .jnz (.var p_59.1) (.ret (.imm 0, ()))
      (.let_ ⟨.shl i64, (sp1Arg, .imm 1, ())⟩ fun p_60 => .let_ ⟨.mul i64, (.var p_60.1, .imm 4,
      ())⟩ fun p_61 => .let_ ⟨.add i64, (scrArg, .var p_61.1, ())⟩ fun p_62 => .load i32 uAddr fun
      ld => .store (.var ld) (.var p_62.1) (.let_ ⟨.shl i64, (sp1Arg, .imm 1, ())⟩ fun p_63 => .let_
      ⟨.add i64, (.var p_63.1, .imm 1, ())⟩ fun p_64 => .let_ ⟨.mul i64, (.var p_64.1, .imm 4, ())⟩
      fun p_65 => .let_ ⟨.add i64, (scrArg, .var p_65.1, ())⟩ fun p_66 => .load i32 wAddr fun ld =>
      .store (.var ld) (.var p_66.1) (.let_ ⟨.add i64, (sp1Arg, .imm 1, ())⟩ fun p_67 => .let_ ⟨.shl
      i64, (.var p_67.1, .imm 1, ())⟩ fun p_68 => .let_ ⟨.mul i64, (.var p_68.1, .imm 4, ())⟩ fun
      p_69 => .let_ ⟨.add i64, (scrArg, .var p_69.1, ())⟩ fun p_70 => .let_ ⟨.add i64, (uAddr, .imm
      4, ())⟩ fun p_71 => .load i32 (.var p_71.1) fun ld => .store (.var ld) (.var p_70.1) (.let_
      ⟨.add i64, (sp1Arg, .imm 1, ())⟩ fun p_72 => .let_ ⟨.shl i64, (.var p_72.1, .imm 1, ())⟩ fun
      p_73 => .let_ ⟨.add i64, (.var p_73.1, .imm 1, ())⟩ fun p_74 => .let_ ⟨.mul i64, (.var p_74.1,
      .imm 4, ())⟩ fun p_75 => .let_ ⟨.add i64, (scrArg, .var p_75.1, ())⟩ fun p_76 => .let_ ⟨.add
      i64, (wAddr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) fun ld => .store (.var ld) (.var
      p_76.1) (.let_ ⟨.add i64, (sp1Arg, .imm 2, ())⟩ fun p => .jump Js.1 (.var p.1, ())))))))
private theorem wp_subst_inline2_branch {u w : Nat} {RnrU RnrW : Mem 64 → Prop} {Jexit : Cont [i64]}
    (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (huLt : u <
    p.nodes.size + c.nodesX.size) (hwLt : w < p.nodes.size + c.nodesX.size) (hunr : dR p c u = some
    unr) (hwnr : dR p c w = some wnr) (huNotVar : dagIsVarSymNodeB ⟨p, c⟩ u = false) (hmUnr : (bytes
    (rawNodeAddr in0Ptr certPtr in0 cert u) (rawNodeRec in0 cert u).toBytes ⋆ RnrU) mL) (hmWnr :
    (bytes (rawNodeAddr in0Ptr certPtr in0 cert w) (rawNodeRec in0 cert w).toBytes ⋆ RnrW) mL) (hmL
    : ScrAt in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F stk mL) (hstkLen :
    stk.length = 2 * capW.toNat) (hsp1Le : sp1.toNat ≤ capW.toNat) (h8capFit : 8 * capW.toNat <
    2 ^ 64) (hcont1 : SubstContOk ⟨p, c⟩ bvars bodyTid instTid stk (sp1.toNat + 1)) (huGetD :
    (stk.getD (2 * sp1.toNat) 0#32).toNat = u) (hwGetD : (stk.getD (2 * sp1.toNat + 1) 0#32).toNat =
    w) (hua0Eq : (rawNodeRec in0 cert u).a0 = unr.a0.toBitVec) (hua1Eq : (rawNodeRec in0 cert u).a1
    = unr.a1.toBitVec) (hwa0Eq : (rawNodeRec in0 cert w).a0 = wnr.a0.toBitVec) (hwa1Eq : (rawNodeRec
    in0 cert w).a1 = wnr.a1.toBitVec) (huopIff : ∀ opC : UInt16, ((rawNodeRec in0 cert u).op_ar &&&
    0xFFFF#32) = BitVec.ofNat 32 opC.toNat ↔ unr.op = opC) (huar2 : unr.ar = .inline2) (hwuOpAr :
    wnr.ar = unr.ar ∧ wnr.op = unr.op) (hwuSort : dS p c w = dS p c u) (hret0 : ∀ {m' : Mem 64}
    {stk' : List (BitVec 32)}, stk'.length = 2 * capW.toNat → ScrAt in0Ptr certPtr workPtr in0 cert
    wl remScr (2 * capW.toNat) ws F stk' m' → Q (0#64, ()) m') (hJspC2 : ∀ xs mNext, SubstInv in0Ptr
    certPtr workPtr capW in0 cert p c wl remScr bodyTid instTid bvars ws F xs mNext → Jexit xs
    mNext) : wp Γ Q X (substInline2BranchExpr (.var (rawNodeAddr in0Ptr certPtr in0 cert u)) (.var
    (rawNodeAddr in0Ptr certPtr in0 cert w)) (.var sp1) (.var capW) (.var (workPtr + BitVec.ofNat 64
    wl.scratchOff)) (.var ((rawNodeRec in0 cert u).op_ar &&& 0xFFFF#32)) Jexit) mL := by
  let d : DagView := ⟨p, c⟩; let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have h42cap : 4 * (2 * capW.toNat) < 2 ^ 64 := by rwa [← Nat.mul_assoc]
  have hwar2 : wnr.ar = .inline2 := hwuOpAr.1.trans huar2
  have huInl2B := nr_inl2_bounds hctx huLt hunr huar2
  have hwInl2B := nr_inl2_bounds hctx hwLt hwnr hwar2
  refine wp_peel_p_i64 hJspC2 fun _ hJspC2T => ?_; frecipe split1
  · have huopT : unr.op = NodeOp.dtTester.toUInt16 := (huopIff _).mp hc
    have hwopT : wnr.op = NodeOp.dtTester.toUInt16 := hwuOpAr.2.trans huopT
    have hua1Lt : unr.a1.toNat < d.nNodes :=
      huInl2B.elim (fun h => Nat.lt_trans h.2.2.2 huLt) (fun h => absurd huopT h.1)
    have hwa1Lt : wnr.a1.toNat < d.nNodes :=
      hwInl2B.elim (fun h => Nat.lt_trans h.2.2.2 hwLt) (fun h => absurd hwopT h.1)
    refine wp_ld_nr_a0 hmUnr rfl ?_; refine wp_ld_nr_a0 hmWnr rfl ?_
    frecipe guard_f (hret0 hstkLen hmL)
    have ha0EqUW : unr.a0 = wnr.a0 := UInt32.toBitVec_inj.mp (by rw [← hua0Eq, ← hwa0Eq]; exact hc)
    frecipe guard_f (hret0 hstkLen hmL); have hsp1LtCap : sp1.toNat < capW.toNat :=
      Nat.lt_of_not_ge hc
    frecipe fg; refine wp_ld_nr_a1 hmUnr rfl ?_
    refine wp_store_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1
      (nat_mul8_lt_of_lt_le hsp1LtCap (Nat.le_of_lt h42cap))) (hstkLen ▸ nat_two_mul_lt hsp1LtCap)
      fun mMid hmMid => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmMid with ⟨_, _, _, hmWnrMid⟩
    frecipe fg; refine wp_ld_nr_a1 hmWnrMid rfl ?_
    refine wp_store_array32 hmMid (i := 2 * sp1.toNat + 1) (stk_odd_addr scrBase sp1
      (nat_mul8_add4_lt hsp1LtCap (Nat.le_of_lt h42cap)))
      (by rw [List.length_set, hstkLen]; exact nat_two_mul_add1_lt hsp1LtCap) fun mL2 hmL2 => ?_
    have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1LtCap capW.isLt)
    frecipe fg; exact hJspC2T (sp1 + (1 : Val i64), ()) mL2
      ⟨hsp1Succ ▸ hsp1LtCap, _, by rw [List.length_set, List.length_set, hstkLen], hmL2,
       substContOk_push1 hcont1 hsp1Succ (hstkLen ▸ Nat.mul_le_mul_left 2 hsp1LtCap) hua1Eq hwa1Eq
         hua1Lt hwa1Lt fun hscr => by
           rw [huGetD, hwGetD]; exact DagSubstRel.dtTester huLt hwLt hunr hwnr huNotVar huar2 hwar2
             huopT hwuOpAr.2 hwuSort ha0EqUW hscr⟩
  · have huopNT : unr.op ≠ NodeOp.dtTester.toUInt16 := fun he => hc ((huopIff _).mpr he)
    have hwopNT : wnr.op ≠ NodeOp.dtTester.toUInt16 := by rwa [hwuOpAr.2]
    have hu01Lt : unr.a0.toNat < d.nNodes ∧ unr.a1.toNat < d.nNodes := huInl2B.elim (fun h => absurd
      h.1 huopNT) (fun h => ⟨Nat.lt_trans h.2.1 huLt, Nat.lt_trans h.2.2 huLt⟩)
    have hw01Lt : wnr.a0.toNat < d.nNodes ∧ wnr.a1.toNat < d.nNodes := hwInl2B.elim (fun h => absurd
      h.1 hwopNT) (fun h => ⟨Nat.lt_trans h.2.1 hwLt, Nat.lt_trans h.2.2 hwLt⟩)
    frecipe guard_f (hret0 hstkLen hmL)
    have hcapLe64 : capW.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (a := 8) h8capFit : capW.toNat < 2 ^ 61)) 2)
      (by decide)
    have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsp1Le
      1) (Nat.lt_trans (Nat.lt_succ_self _) hcapLe64))
    have hsp1Add2 := bv64_add2_val_toNat (x := sp1)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsp1Le 2) hcapLe64)
    have hsp2LeCap : sp1.toNat + 2 ≤ capW.toNat := Nat.le_of_not_lt (hsp1Add2 ▸ hc)
    have hsp1p1LtCap : sp1.toNat + 1 < capW.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsp2LeCap
    have hsp1LtCap : sp1.toNat < capW.toNat := Nat.lt_trans (Nat.lt_succ_self _) hsp1p1LtCap
    frecipe fg; refine wp_ld_nr_a0 hmUnr rfl ?_
    refine wp_store_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1
      (nat_mul8_lt_of_lt_le hsp1LtCap (Nat.le_of_lt h42cap))) (hstkLen ▸ nat_two_mul_lt hsp1LtCap)
      fun mM1 hmM1 => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmM1 with ⟨_, _, _, hmWnr1⟩
    frecipe fg; refine wp_ld_nr_a0 hmWnr1 rfl ?_
    refine wp_store_array32 hmM1 (i := 2 * sp1.toNat + 1) (stk_odd_addr scrBase sp1
      (nat_mul8_add4_lt hsp1LtCap (Nat.le_of_lt h42cap)))
      (by rw [List.length_set, hstkLen]; exact nat_two_mul_add1_lt hsp1LtCap) fun mL2 hmL2 => ?_
    rcases cpcWorkRestFrame_node hctx huLt hmL2 with ⟨_, _, _, hmUnr2⟩
    frecipe fg; refine wp_ld_nr_a1 hmUnr2 rfl ?_
    refine wp_store_array32 hmL2 (i := 2 * (sp1.toNat + 1)) (hsp1Add1 ▸ stk_even_addr scrBase (sp1 +
      (1 : Val i64)) (hsp1Add1 ▸ nat_mul8_lt_of_lt_le hsp1p1LtCap (Nat.le_of_lt h42cap)))
      (by rw [List.length_set, List.length_set, hstkLen]; exact nat_two_mul_lt hsp1p1LtCap)
      fun mM3 hmM3 => ?_
    rcases cpcWorkRestFrame_node hctx hwLt hmM3 with ⟨_, _, _, hmWnr3⟩
    frecipe fg; refine wp_ld_nr_a1 hmWnr3 rfl ?_
    refine wp_store_array32 hmM3 (i := 2 * (sp1.toNat + 1) + 1) (hsp1Add1 ▸ stk_odd_addr scrBase
      (sp1 + (1 : Val i64)) (hsp1Add1 ▸ nat_mul8_add4_lt hsp1p1LtCap (Nat.le_of_lt h42cap)))
      (by rw [List.length_set, List.length_set, List.length_set, hstkLen]
          exact nat_two_mul_add1_lt hsp1p1LtCap) fun mL4 hmL4 => ?_
    frecipe fg; exact hJspC2T (sp1 + (2 : Val i64), ()) mL4 ⟨hsp1Add2 ▸ hsp2LeCap, _,
      by rw [List.length_set, List.length_set, List.length_set, List.length_set, hstkLen], hmL4,
      substContOk_push2 hcont1 hsp1Add2 (hstkLen ▸ Nat.mul_le_mul_left 2 hsp2LeCap) hua0Eq hwa0Eq
        hua1Eq hwa1Eq hu01Lt.1 hw01Lt.1 hu01Lt.2 hw01Lt.2 fun hc0 hc1 => by
          rw [huGetD, hwGetD]; exact DagSubstRel.inline2 huLt hwLt hunr hwnr huNotVar huar2 hwar2
            huopNT hwuOpAr.2 hwuSort hc0 hc1⟩
private noncomputable abbrev substKLoopExpr (workPtr stepBase targsIdx in0Ptr certPtr qpbase :
    Val i64) (nvW bpoW : Val i32) (afterK : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i32]]) (fun Js => .cons (fun p => .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1,
    .var nvW, ())⟩ fun p_1 => .jnz (.var p_1.1) (.let_ ⟨.zext 32 64, (.var bpoW, ())⟩ fun p_2 =>
    .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p_3 => .let_ ⟨.add i64, (.var p_2.1, .var p_3.1, ())⟩
    fun p_4 => .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (.var qpbase, .var p_4.1, ())
    fun p_5 => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (.var in0Ptr,
    .var certPtr, .var p_5.1, ()) fun p_6 => .load i32 (.var p_6.1) fun ld_3 => .let_ ⟨.zext 32 64,
    (.var p.1, ())⟩ fun p_7 => .let_ ⟨.add i64, (.var targsIdx, .var p_7.1, ())⟩ fun p_8 => .call
    (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (.var stepBase, .var p_8.1, ()) fun p_9 => .let_
    ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p_10 => .load i32 (.var p_10.1) fun ld_4 => .let_
    ⟨.cmp .uge i32 .bool rfl, (.var p_9.1, .var ld_4, ())⟩ fun p_11 => .jnz (.var p_11.1) (.ret
    (.imm 0, ())) (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (.var in0Ptr,
    .var certPtr, .var p_9.1, ()) fun p_12 => .call (as := [i64, i64, i32]) (bs := [i64])
    "cpc_node_spack" (.var in0Ptr, .var certPtr, .var p_9.1, ()) fun p_13 => .call
    (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (.var in0Ptr, .var certPtr, .var p_5.1,
    ()) fun p_14 => .let_ ⟨.cmp .ne i64 .bool rfl, (.var p_13.1, .var p_14.1, ())⟩ fun p_15 => .jnz
    (.var p_15.1) (.ret (.imm 0, ())) (.group (sig := [[]]) (fun _ => .cons (fun _ => .call
      (as := [i64, i32]) (bs := [i64]) "cpc_term_is_closed" (.var workPtr, .var p_9.1, ()) fun p_17
      => .let_ ⟨.cmp .eq i64 .bool rfl, (.var p_17.1, .imm 0, ())⟩ fun p_18 => .jnz (.var p_18.1)
      (.ret (.imm 0, ())) (.group (sig := [[i32]]) (fun Js_2 => .cons (fun pJ => .let_ ⟨.cmp .ult
        i32 .bool rfl, (.var pJ.1, .var p.1, ())⟩ fun p_19 => .jnz (.var p_19.1) (.let_ ⟨.zext 32
        64, (.var bpoW, ())⟩ fun p_20 => .let_ ⟨.zext 32 64, (.var pJ.1, ())⟩ fun p_21 => .let_
        ⟨.add i64, (.var p_20.1, .var p_21.1, ())⟩ fun p_22 => .call (as := [i64, i64])
        (bs := [i32]) "cpc_rd_u32" (.var qpbase, .var p_22.1, ()) fun p_23 => .call
        (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (.var in0Ptr, .var certPtr,
        .var p_23.1, ()) fun p_24 => .load i32 (.var p_24.1) fun ld => .let_ ⟨.cmp .eq i32 .bool
        rfl, (.var ld, .var ld_3, ())⟩ fun p_25 => .jnz (.var p_25.1) (.ret (.imm 0, ())) (.let_
        ⟨.add i32, (.var pJ.1, .imm 1, ())⟩ fun p_26 => .jump Js_2.1 (.var p_26.1, ()))) (.let_
        ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun p_27 => .jump Js.1 (.var p_27.1, ()))) .nil)
      fun Js_2 => .jump Js_2.1 (.imm 0, ()))) .nil) fun Js_1 => .let_ ⟨.lshr i64, (.var p_13.1,
      .imm 32, ())⟩ fun p_a => .let_ ⟨.cmp .eq i64 .bool rfl, (.var p_a.1, .imm 4, ())⟩ fun p_b =>
      .jnz (.var p_b.1) (.let_ ⟨.add i64, (.var p_12.1, .imm 12, ())⟩ fun p_c => .load i32
        (.var p_c.1) fun ldA => .let_ ⟨.add i64, (.var p_6.1, .imm 12, ())⟩ fun p_d => .load i32
        (.var p_d.1) fun ldB => .let_ ⟨.cmp .ne i32 .bool rfl, (.var ldA, .var ldB, ())⟩ fun p_e =>
        .jnz (.var p_e.1) (.ret (.imm 0, ())) (.jump Js_1.1 ())) (.jump Js_1.1 ())))) afterK) .nil)
    fun Js => .jump Js.1 (.imm 0, ())
private theorem wp_subst_k_loop {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hRd32
    : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hClosed :
    Γ.Has "cpc_term_is_closed" cpcTermIsClosedSpec) {in0Len certLen workLen stepBase targsIdx :
    BitVec 64} {qTid : BitVec 32} {qnr : NodeRec} {targs : List UInt32} {bvarSym : Nat → Nat}
    {afterK : Expr Val Cont [i64]} (hctx : RDCtx in0Ptr certPtr in0 cert p rom c allSorts allSyms
      allNodes) (hwFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat) (hstEq :
    ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
    ws.state.cur_depth) (hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 *
    (c.header.layout.stepOff / 4))) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hqLt :
    qTid.toNat < p.nodes.size + c.nodesX.size) (hqnr : dR p c qTid.toNat = some qnr) (hqge2 : 2 ≤
    qnr.a1.toNat) (hqpoolD : qnr.a0.toNat + qnr.a1.toNat ≤ (dP p c qTid.toNat).size) (hqchildLt : ∀
    j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (dP p c qTid.toNat).size), ((dP p c
    qTid.toNat)[qnr.a0.toNat + j]'h).toNat < dN p c) (hbvarOf : ∀ i (hi : qnr.a0.toNat + i < (dP p c
    qTid.toNat).size) {vnr : NodeRec}, dR p c ((dP p c qTid.toNat)[qnr.a0.toNat + i]'hi).toNat =
    some vnr → bvarSym i = vnr.a0.toNat) (htargsBnd : 4 * (c.header.layout.stepOff / 4 +
    targsIdx.toNat + (qnr.a1.toNat - 1)) ≤ cert.length) (htargsEq : targs = ((List.range
    (qnr.a1.toNat - 1)).map fun j => UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 +
    targsIdx.toNat + j)))) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ WorkAt workPtr workLen p c
    ws ⋆ F) m) (hret0Work : ∀ {mCur : Mem 64}, (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ WorkAt
    workPtr workLen p c ws ⋆ F) mCur → Q (0#64, ()) mCur) (hafter : ∀ {mK : Mem 64}, (bytes in0Ptr
    in0 ⋆ bytes certPtr cert ⋆ WorkAt workPtr workLen p c ws ⋆ F) mK → (∀ i (hi : i < qnr.a1.toNat -
    1), (targs.getD i 0).toNat < dN p c ∧ dS p c (targs.getD i 0).toNat = dS p c ((dP p c
    qTid.toNat)[qnr.a0.toNat + i]'(nat_add_lt_of_lt_le (Nat.lt_trans hi (Nat.sub_lt
    (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide))) hqpoolD)).toNat ∧ DagTermIsClosed ⟨p, c⟩
    (targs.getD i 0).toNat) → (∀ i j, i < j → j < qnr.a1.toNat - 1 → bvarSym i ≠ bvarSym j) → wp Γ Q
    X afterK mK) : wp Γ Q X (substKLoopExpr workPtr stepBase targsIdx in0Ptr certPtr
      (rawLocalPoolBase (decide ((probHdrAt
    in0).toWire.nNodes.toNat ≤ qTid.toNat)) in0Ptr certPtr in0 cert) ((rawNodeRec in0 cert
    qTid.toNat).a1 - 1#32) (rawNodeRec in0 cert qTid.toNat).a0 afterK) m := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepWordOff := c.header.layout.stepOff / 4
  let nv := qnr.a1.toNat - 1; let targAt (i : Nat) : Nat := (targs.getD i 0).toNat
  have hsortInj := (hctx.2.2.2.2.2 rfl).2
  have hcertLt64 : cert.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  have hnvLtA1 : nv < qnr.a1.toNat := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide)
  rcases cpc_workScratch_setup hctx hwlLe hstEq with ⟨_, _, _, _, _, _, hstTotNodes, _⟩
  have hqa0Eq := nr_a0_eq hctx hqLt hqnr; have hqa1Eq := nr_a1_eq hctx hqLt hqnr
  have hqa1Lt32 : qnr.a1.toNat < 2 ^ 32 := qnr.a1.toBitVec.isLt
  have hnvNat : ((rawNodeRec in0 cert qTid.toNat).a1 - 1#32).toNat = nv :=
    u32_sub1_toNat hqa1Eq (Nat.le_trans (by decide) hqge2)
  unfold substKLoopExpr; refine wp_loop_inv_mu (ts := [i32])
    (fun pr mK => ∃ _hkLe0 : pr.1.toNat ≤ nv, (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At
      workPtr wl remScr ws ⋆ F) mK ∧ (∀ i (hi : i < pr.1.toNat), targAt i < d.nNodes ∧ d.nodeSortExt
      (targAt i) = d.nodeSortExt ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'(nat_add_lt_of_lt_le
      (Nat.lt_trans (Nat.lt_of_lt_of_le hi _hkLe0) hnvLtA1) hqpoolD)).toNat ∧ DagTermIsClosed d
      (targAt i)) ∧ (∀ i j, i < j → j < pr.1.toNat → bvarSym i ≠ bvarSym j))
    (fun pr => nv - pr.1.toNat) (fun JK hJK => by
      frecipe fg; exact hJK (0#32, ()) m ⟨Nat.zero_le _, hm,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun JK pr mK hK ihK => ?_)
  rcases pr with ⟨kW, ⟨⟩⟩; rcases hK with ⟨hkLe, hmK, hprevT, hprevNd⟩
  clear hm; (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe split1
  · have hkLt : kW.toNat < nv := hnvNat ▸ hc
    have hkLtA1 : kW.toNat < qnr.a1.toNat := Nat.lt_trans hkLt hnvLtA1
    have hkPool : qnr.a0.toNat + kW.toNat < (d.poolForNode qTid.toNat).size :=
      nat_add_lt_of_lt_le hkLtA1 hqpoolD
    have hmDagK : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mK
      := by fperm hmK
    have hmCertK : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F))
      mK := by fperm hmK
    frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDagK rfl (idx := qnr.a0.toNat + kW.toNat)
      ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec])) hkPool ?_
    let vtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + kW.toNat]'hkPool
    have hvtidLt : vtid.toNat < p.nodes.size + c.nodesX.size := hqchildLt kW.toNat hkLtA1 hkPool
    frecipe fg
    refine wp_call_node_addr_ctx hAddr hctx hmDagK rfl rfl hvtidLt (UInt32.toNat_toBitVec vtid)
      fun vnr _ hvnr hmVnr => ?_
    have hva0Eq := nr_a0_eq hctx hvtidLt hvnr; frecipe ld_nr hmVnr
    have hbvarK : bvarSym kW.toNat = vnr.a0.toNat := hbvarOf kW.toNat hkPool hvnr
    have htidxAddLtK : targsIdx.toNat + kW.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      hkLt targsIdx.toNat) (Nat.le_trans (Nat.le_add_left _ stepWordOff) (Nat.le_trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (Nat.le_trans
        (by rw [← Nat.add_assoc]; exact htargsBnd) (Nat.le_of_lt hcertLt64))))
    have htidxAddK : (targsIdx + BitVec.setWidth 64 kW).toNat = targsIdx.toNat + kW.toNat := by
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; exact htidxAddLtK), bv32_setWidth64_toNat]
    frecipe fg
    refine wp_call_rd_targ_at hRd32 rfl hstepBase4 hcertFit htargsBnd htargsEq hkLt htidxAddK
      hmCertK ?_; rcases cpcWork_focus_state hmK with ⟨_, hmStK⟩
    refine wp_st_ld_u32 108 hmStK (by decide) ws.state.slice_total_nodes ?_; clear hmStK
    frecipe guard_f (hret0Work hmK)
    have htkLt : targAt kW.toNat < p.nodes.size + c.nodesX.size := by
      have h1 : ¬ ws.state.total_nodes.toNat ≤ (targs.getD kW.toNat 0).toBitVec.toNat := hc
      rw [hstTotNodes, UInt32.toNat_toBitVec] at h1; exact Nat.lt_of_not_ge h1
    frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmDagK rfl rfl htkLt (UInt32.toNat_toBitVec
      (targs.getD kW.toNat 0)) fun _ _ _ hmTnr => ?_
    frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagK rfl rfl htkLt (UInt32.toNat_toBitVec
      (targs.getD kW.toNat 0)) fun _ => ?_
    frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagK rfl rfl hvtidLt
      (UInt32.toNat_toBitVec vtid) fun _ => ?_
    refine wp_spack_arr_sort hmTnr hmVnr (hret0Work hmK) fun hspEq harrK => ?_; clear hmTnr hmVnr
    have hsortK := rawNodeSpack_inj_of_sortInj hctx hsortInj htkLt hvtidLt hspEq harrK
    frecipe fg; apply wp_call_of_spec; dsimp only [vals]; apply hClosed
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
      allNodes, ws, F, hctx, hwFit, hwlLe, hstEq, htkLt, hmK, fun rCl mK' hrCl01 hmK' hrClOk => ?_⟩
    clear hmK hmDagK hmCertK; frecipe guard_f (hret0Work hmK')
    have hclK : DagTermIsClosed d (targAt kW.toNat) := hrClOk (hrCl01.resolve_left hc)
    have hmDagK' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F))
      mK' := by fperm hmK'
    frecipe fg; refine wp_loop_inv_mu (ts := [i32]) (fun pr mJ => mJ = mK' ∧ pr.1.toNat ≤ kW.toNat
      ∧ ∀ i < pr.1.toNat, bvarSym i ≠ bvarSym kW.toNat) (fun pr => kW.toNat - pr.1.toNat)
      (fun JJ hJJ => by
        frecipe fg; exact hJJ (0#32, ()) mK' ⟨rfl, Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun JJ pr mJ hJ ihJ => ?_)
    rcases pr with ⟨jW, ⟨⟩⟩; rcases hJ with ⟨hmJEq, hjLe, hjDisj⟩
    subst hmJEq; (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe split1
    · have hjLt : jW.toNat < kW.toNat := hc
      have hjLtA1 := Nat.lt_trans hjLt hkLtA1
      have hjPool := nat_add_lt_of_lt_le hjLtA1 hqpoolD
      frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hmDagK' rfl (idx := qnr.a0.toNat + jW.toNat)
        ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec])) hjPool ?_
      let jtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + jW.toNat]'hjPool
      have hjtidLt := hqchildLt jW.toNat hjLtA1 hjPool; frecipe fg
      refine wp_call_node_addr_ctx hAddr hctx hmDagK' rfl rfl hjtidLt (UInt32.toNat_toBitVec jtid)
        fun jnr _ hjnr hmJnr => ?_
      have hja0Eq := nr_a0_eq hctx hjtidLt hjnr
      frecipe ld_nr hmJnr; clear hmJnr; frecipe guard_f (hret0Work hmK')
      have hbvarJNe : bvarSym jW.toNat ≠ bvarSym kW.toNat := by
        rw [hbvarOf jW.toNat hjPool hjnr, hbvarK]; intro hEq
        exact hc (by rw [hja0Eq, hva0Eq, UInt32.toNat_inj.mp hEq])
      have hjSucc := cpc_bv32_succ_val_toNat (x := jW) (Nat.lt_of_le_of_lt hjLt kW.isLt)
      frecipe fg; exact ihJ (jW + (1 : Val i32), ()) mJ (by
        dsimp only; rw [hjSucc]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
        ⟨rfl, hjSucc ▸ hjLt, fun i hi => if hilt : i < jW.toNat then hjDisj i hilt
          else (nat_eq_of_not_lt_lt_succ hilt (hjSucc ▸ hi)) ▸ hbvarJNe⟩
    · have hjGe := Nat.le_of_not_lt hc
      have hkSucc := cpc_bv32_succ_val_toNat (x := kW) (Nat.lt_of_le_of_lt hkLtA1 hqa1Lt32)
      frecipe fg; exact ihK (kW + (1 : Val i32), ()) mJ (by
        dsimp only; rw [hkSucc]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
        ⟨hkSucc ▸ hkLt, hmK', fun i hi => if hilt : i < kW.toNat then hprevT i hilt else
          (by have h := nat_eq_of_not_lt_lt_succ hilt (hkSucc ▸ hi); subst h
              exact ⟨htkLt, hsortK, hclK⟩),
         fun i j hij hjk => if hjlt : j < kW.toNat then hprevNd i j hij hjlt else
          (nat_eq_of_not_lt_lt_succ hjlt (hkSucc ▸ hjk)) ▸
          hjDisj i (Nat.lt_of_lt_of_le (nat_eq_of_not_lt_lt_succ hjlt (hkSucc ▸ hjk) ▸ hij) hjGe)⟩
  · have hkEqNv := Nat.le_antisymm hkLe (hnvNat ▸ Nat.le_of_not_lt hc); rw [hkEqNv] at hprevNd
    exact hafter hmK (fun i hi => hprevT i (hkEqNv.symm ▸ hi)) hprevNd
end SubstDagPriv

public theorem cpc_check_subst_iter_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr"
    cpcNodeAddrSpec) (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hClosed : Γ.Has
    "cpc_term_is_closed" cpcTermIsClosedSpec) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) : ∀ xs m Q X, cpcCheckSubstIterSpec xs m Q X → Func.wp Γ
    cpc_check_subst_iter_body xs m Q X := by
  rintro ⟨workPtr, qTid, instTid, stepBase, targsIdx, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen,
    workLen, in0, cert, p, rom, c, allSorts, allSyms, allNodes, ws, qnr, targs, F, hctx,
    hwFit, hwlLe, hstEq, hstepBase, hqLt, hinstLt, hqnr, hqar, hqop, hqge2, htargsBnd, htargsEq, hm,
    hQ⟩; have hsortInj := (hctx.2.2.2.2.2 rfl).2
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepWordOff := c.header.layout.stepOff / 4
  let nv := qnr.a1.toNat - 1
  rcases cpc_workScratch_setup hctx hwlLe hstEq with ⟨_, hstIn0, hstCert, hstWorkLen, _, hstScrOff,
    _, _, hremLt64, _, hcap3Val⟩
  rcases quant_binders_of_rawDagCtx hctx hqLt hqnr hqar hqop hqge2 with
    ⟨hqpoolLe, hqchildLt, hqvarB⟩
  have hqpoolD : qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid.toNat).size := hqpoolLe
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    have h8 : 4 ∣ c.header.layout.stepOff :=
      Nat.dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero (Wire.align8_mod _))
    rw [hstepBase, Nat.mul_div_cancel' h8]
  have hnvLtA1 : nv < qnr.a1.toNat := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide)
  let bvarSym (i : Nat) : Nat := match (d.poolForNode qTid.toNat)[qnr.a0.toNat + i]? with
    | some vtid => match d.nodeRec? vtid.toNat with | some vnr => vnr.a0.toNat | none => 0
    | none => 0
  have hbvarOf : ∀ i (hi : qnr.a0.toNat + i < (d.poolForNode qTid.toNat).size) {vnr : NodeRec},
    d.nodeRec? ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr →
      bvarSym i = vnr.a0.toNat := fun i hi _ h => by
    dsimp only [bvarSym, d]; rw [Array.getElem?_eq_getElem hi]; dsimp only; rw [h]
  let bvars := (List.range nv).map fun i => (bvarSym i, (targs.getD i 0).toNat)
  have hret0Work : ∀ {mCur : Mem 64}, MemW in0Ptr certPtr workPtr workLen in0 cert p c ws F mCur →
      Q (0#64, ()) mCur := fun hmC => hQ 0#64 _ (Or.inl rfl) hmC (fun h => absurd h (by decide))
  rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩
  have hmDag0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    (by fperm hm); unfold Func.wp cpc_check_subst_iter_body
  refine wp_load_state_0 hmSt0 rfl ?_; rw [hstIn0]
  refine wp_st_ld_u64 16 hmSt0 (by decide) ws.state.slice_cert_ptr ?_; rw [hstCert]; clear hmSt0
  frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmDag0 rfl rfl hqLt rfl fun _ _ _ hmQnr0 => ?_
  have hqa0Eq := nr_a0_eq hctx hqLt hqnr; have hqa1Eq := nr_a1_eq hctx hqLt hqnr
  frecipe ld_nr hmQnr0; have hnvNat := u32_sub1_toNat hqa1Eq (Nat.le_trans (by decide) hqge2)
  frecipe fg; refine wp_call_pool_base_ctx hPoolBase qTid.toNat hctx hmDag0 rfl rfl rfl ?_
  frecipe ld_nr hmQnr0; clear hmQnr0; frecipe fg
  have hbodyPool := nat_add_lt_of_lt_le hnvLtA1 hqpoolD
  refine wp_call_rd_pool_at hRd32 hctx hmDag0 rfl (idx := qnr.a0.toNat + nv) ((cpc_bv64_sw_add_toNat
    _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec]; exact congrArg _ hnvNat)) hbodyPool ?_
  clear hmDag0; let bodyTid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + nv]'hbodyPool
  have hbodyLt := hqchildLt nv hnvLtA1 hbodyPool; frecipe fg
  refine wp_subst_k_loop hAddr hRd32 hSpack hClosed hctx hwFit hwlLe hstEq hstepBase4 hcertFit
    hqLt hqnr hqge2 hqpoolD hqchildLt hbvarOf htargsBnd htargsEq hm hret0Work
    fun {mK} hmK hprevT hprevNd => ?_; clear hm
  have hbvarsNd : (bvars.map Prod.fst).Nodup := by
    rw [show bvars.map Prod.fst = (List.range nv).map bvarSym by simp [bvars, List.map_map]]
    exact nodup_map_range hprevNd
  rcases cpcWork_focus_state hmK with ⟨_, hmStP⟩
  refine wp_st_ld_u64 40 hmStP (by decide) ws.state.slice_work_len ?_; rw [hstWorkLen]
  refine wp_st_ld_u64 72 hmStP (by decide) ws.state.slice_scratch_off ?_; rw [hstScrOff]
  clear hmStP; let capW : BitVec 64 := (workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Val i64)
  have hcapNat : capW.toNat = remScr / 8 := hcap3Val; frecipe guard_f (hret0Work hmK)
  have hcapGe4 : 4 ≤ capW.toNat := Nat.le_of_not_lt hc
  have h8capLe : 4 * (2 * capW.toNat) ≤ remScr :=
    Nat.mul_assoc 4 2 capW.toNat ▸ hcapNat ▸ Nat.mul_div_le remScr 8
  have h42capFit := Nat.lt_of_le_of_lt h8capLe hremLt64
  have h8capFit : 8 * capW.toNat < 2 ^ 64 := Nat.mul_assoc 4 2 capW.toNat ▸ h42capFit
  have hremLe64 := Nat.le_of_lt hremLt64
  obtain ⟨stk0, hstk0Len, hmScr0⟩ := cpcWork_carve_scratch32 h8capLe hremLe64 hmK; clear hmK
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let Rscr := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F
  have hret0 : ∀ {m' : Mem 64} {stk : List (BitVec 32)}, stk.length = 2 * capW.toNat →
      (array (t := i32) scrBase stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' =>
    hret0Work (cpcWork_restore_scratch32 h8capLe hremLe64 hlen hm')
  rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hmStI0⟩
  refine wp_st_ld_u64 72 hmStI0 (by decide) ws.state.slice_scratch_off ?_
  rw [hstScrOff]; clear hmStI0; frecipe fg; have h2capGe2 : 2 ≤ 2 * capW.toNat :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (by decide : 1 ≤ 4) hcapGe4)
  refine wp_store_array32 hmScr0 (i := 0) rfl
    (hstk0Len ▸ Nat.lt_of_lt_of_le (by decide) h2capGe2) fun mS1 hmScr1 => ?_; clear hmScr0
  frecipe fg; refine wp_store_array32 hmScr1 (i := 1) rfl
    (by rw [List.length_set, hstk0Len]; exact Nat.lt_of_lt_of_le (by decide) h2capGe2)
    fun mS2 hmScr2 => ?_
  clear hmScr1; rcases cpcWorkRestFrame_state hmScr2 with ⟨_, hmStI2⟩
  refine wp_st_ld_u32 108 hmStI2 (by decide) ws.state.slice_total_nodes ?_; clear hmStI2
  let Psp := SubstInv in0Ptr certPtr workPtr capW in0 cert p c wl remScr bodyTid.toNat
    instTid.toNat bvars ws F
  frecipe fg; refine wp_loop_inv_mu (ts := [i64, i64]) (fun pr mL => Psp (pr.1, ()) mL)
    (fun pr => pr.2.1.toNat) (fun JW hJW => by
      frecipe fg; exact hJW (1#64, _, ()) mS2 ⟨Nat.le_trans (by decide : 1 ≤ 4) hcapGe4, (stk0.set 0
        bodyTid.toBitVec).set 1 instTid, (by rw [List.length_set, List.length_set, hstk0Len]),
        hmScr2, substContOk_init (hstk0Len ▸ h2capGe2)
        (by rw [UInt32.toNat_toBitVec]; exact hbodyLt) hinstLt⟩) (fun JW pr mL hL ih => ?_)
  rcases pr with ⟨sp, budget, ⟨⟩⟩; rcases hL with ⟨hspLeCap, stk, hstkLen, hmL, hcont⟩
  clear hmScr2; (try dsimp (config := { zeta := false }) only [Blocks.get])
  refine wp_join0_same_unit (fun _ => by
      (try dsimp (config := { zeta := false }) only [Blocks.get])
      exact wp_ret_eq0_bool (fun hz => by
        refine hQ 1#64 mL (Or.inr rfl) (cpcWork_restore_scratch32 h8capLe hremLe64 hstkLen hmL)
          fun _ => ⟨qnr, bodyTid, bvars, hqLt, hinstLt, hqnr, hqar, hqge2,
            (by rw [htargsEq, List.length_map, List.length_range]),
            by rw [show bvars.length = nv by simp [bvars]], hbvarsNd,
            Array.getElem?_eq_getElem hbodyPool, fun k hk => ?_,
            hcont.2 fun j hj => absurd (hz ▸ hj) (Nat.not_lt_zero _)⟩
        have hkLtA1 := Nat.lt_trans hk hnvLtA1; have hkPool := nat_add_lt_of_lt_le hkLtA1 hqpoolD
        rcases cpc_rawDagCtx_node_lookup hctx (hqchildLt k hkLtA1 hkPool) with ⟨_, _, vnr, hvnr⟩
        have hbk : bvars.getD k (0, 0) = (vnr.a0.toNat, (targs.getD k 0).toNat) := by
          rw [list_getD_eq_getElem _ (0, 0) (by simp [bvars]; exact hk)]
          simp only [bvars, List.getElem_map, List.getElem_range]
          exact congrArg (·, (targs.getD k 0).toNat) (hbvarOf k hkPool hvnr)
        rcases hprevT k hk with ⟨htLt, htSort, htCl⟩
        exact ⟨_, vnr, Array.getElem?_eq_getElem hkPool, hvnr, hqvarB k hk hkPool, hbk,
          htLt, htSort, htCl⟩) (fun _ => hret0 hstkLen hmL)) (fun _ hJexit => ?_)
  frecipe guard_t hJexit; have hspPos : 0 < sp.toNat := hc
  frecipe guard_t hJexit; have hbudPos : 0 < budget.toNat := hc
  let sp1 : BitVec 64 := sp - (1 : Val i64); let bud1 : BitVec 64 := budget - (1 : Val i64)
  have hsp1Nat := bv64_sub1_toNat hspPos; have hbud1Nat := bv64_sub1_toNat hbudPos
  have hsp1LtCap : sp1.toNat < capW.toNat := hsp1Nat ▸ nat_sub_pos_lt hspPos hspLeCap
  have hsp1LeCap := Nat.le_of_lt hsp1LtCap
  have h2sp1Lt : 2 * sp1.toNat + 1 < stk.length := hstkLen ▸ nat_two_mul_add1_lt hsp1LtCap
  have h2sp0Lt : 2 * sp1.toNat < stk.length := hstkLen ▸ nat_two_mul_lt hsp1LtCap
  have h8sp1Fit := nat_mul8_lt_of_lt_le hsp1LtCap (Nat.le_of_lt h42capFit)
  have h8sp1p4Fit := nat_mul8_add4_lt hsp1LtCap (Nat.le_of_lt h42capFit)
  have hcont1 : SubstContOk d bvars bodyTid.toNat instTid.toNat stk (sp1.toNat + 1) :=
    (hsp1Nat ▸ Nat.sub_add_cancel hspPos).symm ▸ hcont
  frecipe fg
  refine wp_load_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1 h8sp1Fit) h2sp0Lt ?_
  frecipe fg; refine wp_load_array32 hmL (i := 2 * sp1.toNat + 1)
    (stk_odd_addr scrBase sp1 h8sp1p4Fit) h2sp1Lt ?_
  let uW := stk[2 * sp1.toNat]'h2sp0Lt; let wW := stk[2 * sp1.toNat + 1]'h2sp1Lt
  have huGetD : stk.getD (2 * sp1.toNat) 0#32 = uW := list_getD_eq_getElem stk 0#32 h2sp0Lt
  have hwGetD : stk.getD (2 * sp1.toNat + 1) 0#32 = wW := list_getD_eq_getElem stk 0#32 h2sp1Lt
  have huLt : uW.toNat < p.nodes.size + c.nodesX.size := by
    rw [← huGetD]; exact (hcont1.1 sp1.toNat (Nat.lt_succ_self _)).1
  have hwLt : wW.toNat < p.nodes.size + c.nodesX.size := by
    rw [← hwGetD]; exact (hcont1.1 sp1.toNat (Nat.lt_succ_self _)).2
  rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩
  frecipe fg
  refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl huLt rfl fun unr _ hunr hmUnr => ?_
  rcases nr_op_ar_decode hctx huLt hunr with ⟨huExact, huopIff, huarIff⟩
  frecipe ld_nr hmUnr; frecipe ld_nr hmUnr
  frecipe fg; refine LeanQbe.T.wp_join_group Psp (fun _ pr mNext hP => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); frecipe fg
      exact ih (pr.1, bud1, ()) mNext (hbud1Nat ▸ Nat.sub_lt hbudPos (by decide)) hP)
    (fun _ hJsp => ?_)
  frecipe fg; refine wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl huLt rfl ?_
  frecipe split1
  · have huVar : dagIsVarSymNodeB d uW.toNat = true := Classical.byContradiction fun hv =>
      hc (by rw [Bool.eq_false_iff.mpr hv]; rfl)
    exact wp_subst_var_branch hRd32 hAddr hctx hmDagL hmUnr hmL hstkLen hsp1LeCap hcont1 huGetD
      hwGetD huLt hwLt hunr (nr_a0_eq hctx huLt hunr) huVar rfl hqpoolLe hqchildLt hbvarOf rfl
      hbvarsNd hstepBase4 hcertFit htargsBnd htargsEq hnvNat hqa0Eq (hret0 hstkLen hmL) hJsp
  · have huNotVar : dagIsVarSymNodeB d uW.toNat = false :=
      Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ hc) (by decide)
    refine wp_peel_p_i64 hJsp fun _ hJsp2 => ?_
    frecipe fg; refine wp_join0_same (unr.ar = .symRef ∨ unr.ar = .inline0 ∨ unr.ar = .literal)
      (fun _ hleafAr => by
        (try dsimp (config := { zeta := false }) only [Blocks.get])
        frecipe guard_f (hret0 hstkLen hmL); have huwEq : uW = wW := hc; frecipe fg
        exact hJsp2 (sp1, ()) mL ⟨hsp1LeCap, stk, hstkLen, hmL, substContOk_pop hcont1 (by
          rw [huGetD, hwGetD, ← huwEq]; exact DagSubstRel.leafSame huLt hunr huNotVar hleafAr)⟩)
      (fun _ hJleaf => ?_)
    frecipe jnz_or hJleaf (Or.inl ((huarIff .symRef).mp hc))
    frecipe jnz_or hJleaf (Or.inr (Or.inl ((huarIff .inline0).mp hc)))
    frecipe jnz_or hJleaf (Or.inr (Or.inr ((huarIff .literal).mp hc))); frecipe fg
    refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl hwLt rfl fun wnr _ hwnr hmWnr => ?_
    have hwExact := (nr_op_ar_decode hctx hwLt hwnr).1
    have hua0Eq := nr_a0_eq hctx huLt hunr; have hua1Eq := nr_a1_eq hctx huLt hunr
    have hwa0Eq := nr_a0_eq hctx hwLt hwnr; have hwa1Eq := nr_a1_eq hctx hwLt hwnr
    frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl hwLt rfl fun _ => ?_
    frecipe ld_nr hmWnr; frecipe ld_nr hmUnr; frecipe guard_f (hret0 hstkLen hmL)
    have hwuOpAr : wnr.ar = unr.ar ∧ wnr.op = unr.op :=
      (hwExact unr.op unr.ar).mp (hc.trans ((huExact unr.op unr.ar).mpr ⟨rfl, rfl⟩))
    frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl huLt rfl fun _ => ?_
    refine wp_spack_arr_sort hmWnr hmUnr (hret0 hstkLen hmL) fun hspWUeq harrWU => ?_
    have hwuSort : d.nodeSortExt wW.toNat = d.nodeSortExt uW.toNat := rawNodeSpack_inj_of_sortInj
      hctx hsortInj hwLt huLt hspWUeq harrWU
    refine wp_peel_p_i64 hJsp2 fun _ hJspC1 => ?_; frecipe split1
    · have huar1 : unr.ar = .inline1 := (huarIff .inline1).mp hc
      have hwar1 : wnr.ar = .inline1 := hwuOpAr.1.trans huar1
      frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hstkLen hmL)
      have ha1EqUW : unr.a1 = wnr.a1 :=
        UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc)
      frecipe guard_f (hret0 hstkLen hmL); frecipe ld_nr hmUnr
      refine wp_store_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1 h8sp1Fit)
        h2sp0Lt fun mMid hmMid => ?_
      rcases cpcWorkRestFrame_node hctx hwLt hmMid with ⟨_, _, _, hmWnrMid⟩
      frecipe ld_nr hmWnrMid; refine wp_store_array32 hmMid (i := 2 * sp1.toNat + 1) (stk_odd_addr
        scrBase sp1 h8sp1p4Fit) (by rw [List.length_set]; exact h2sp1Lt) fun mL2 hmL2 => ?_
      have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1LtCap capW.isLt)
      frecipe fg; exact hJspC1 (sp1 + (1 : Val i64), ()) mL2 ⟨hsp1Succ ▸ hsp1LtCap, _,
        (by rw [List.length_set, List.length_set, hstkLen]), hmL2,
        substContOk_push1 hcont1 hsp1Succ (hstkLen ▸ Nat.mul_le_mul_left 2 hsp1LtCap) hua0Eq hwa0Eq
          (Nat.lt_trans (nr_inl1_lt hctx huLt hunr huar1) huLt)
          (Nat.lt_trans (nr_inl1_lt hctx hwLt hwnr hwar1) hwLt) fun hch => by
          rw [huGetD, hwGetD]
          exact DagSubstRel.inline1 huLt hwLt hunr hwnr huNotVar huar1 hwar1 hwuOpAr.2 hwuSort
            ha1EqUW hch⟩
    · refine wp_peel_p_i64 hJspC1 fun _ hJspC2 => ?_; frecipe split1
      · have huar2 : unr.ar = .inline2 := (huarIff .inline2).mp hc
        exact wp_subst_inline2_branch (sp1 := sp1) hctx huLt hwLt hunr hwnr huNotVar hmUnr hmWnr
          hmL hstkLen hsp1LeCap h8capFit hcont1 (congrArg BitVec.toNat huGetD)
          (congrArg BitVec.toNat hwGetD) hua0Eq hua1Eq hwa0Eq hwa1Eq huopIff huar2 hwuOpAr hwuSort
          hret0 hJspC2
      · refine wp_peel_p_i64 hJspC2 fun _ hJspC3 => ?_; frecipe split1
        · have huarA : unr.ar = .symApp := (huarIff .symApp).mp hc
          have hwarA : wnr.ar = .symApp := hwuOpAr.1.trans huarA
          rcases nr_app_bounds hctx huLt hunr huarA with ⟨_, huGe2, huPoolD, _⟩
          rcases nr_app_bounds hctx hwLt hwnr hwarA with ⟨_, _, hwPoolLe, _⟩
          frecipe fg; refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDagL rfl rfl rfl ?_
          frecipe fg; refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDagL rfl rfl rfl ?_
          frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hstkLen hmL)
          have ha1EqUW : unr.a1 = wnr.a1 :=
            UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc)
          frecipe ld_nr hmUnr; frecipe guard_f (hret0 hstkLen hmL)
          have hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size :=
            (congrArg UInt32.toNat ha1EqUW).symm ▸ hwPoolLe
          refine wp_subst_pool0_eq hRd32 hctx hmDagL hmUnr hmWnr hua0Eq hwa0Eq
            (nat_add_lt_of_lt_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) huGe2) huPoolD)
            (nat_add_lt_of_lt_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) huGe2) hwPoolD)
            (hret0 hstkLen hmL) fun hsymUW => ?_
          exact wp_subst_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx huLt hwLt (startK := 1)
            rfl (Nat.le_trans (by decide) huGe2) hsp1LeCap h8capFit hstkLen hmL hcont1 hua0Eq hua1Eq
            hwa0Eq huPoolD hwPoolD hret0 hJspC3
            (subst_app_children_lt hctx huLt hwLt hunr hwnr huarA hwarA ha1EqUW huPoolD hwPoolD)
            (fun hbnds hargs => by
              rw [huGetD, hwGetD]; exact DagSubstRel.symApp huLt hwLt hunr hwnr huNotVar huarA hwarA
                hwuOpAr.2 hwuSort ha1EqUW huGe2 hsymUW hbnds hargs)
        · frecipe guard_t (hret0 hstkLen hmL)
          have huarP : unr.ar = .pooled := (huarIff .pooled).mp hc
          frecipe guard_t (hret0 hstkLen hmL)
          have huNotForall : unr.op ≠ NodeOp.forallOp.toUInt16 := fun he => hc ((huopIff _).mpr he)
          frecipe guard_t (hret0 hstkLen hmL)
          have huNotExists : unr.op ≠ NodeOp.existsOp.toUInt16 := fun he => hc ((huopIff _).mpr he)
          have hwarP : wnr.ar = .pooled := hwuOpAr.1.trans huarP
          rcases nr_pool_bounds hctx huLt hunr huarP with ⟨huPoolD, huPCases⟩
          rcases nr_pool_bounds hctx hwLt hwnr hwarP with ⟨hwPoolLe, _⟩
          frecipe fg; refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDagL rfl rfl rfl ?_
          frecipe fg; refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDagL rfl rfl rfl ?_
          frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hstkLen hmL)
          have ha1EqUW : unr.a1 = wnr.a1 :=
            UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc)
          have hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size :=
            (congrArg UInt32.toNat ha1EqUW).symm ▸ hwPoolLe
          let startK : Nat := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
          frecipe fg; refine wp_join_same (ts := [i32])
            (fun pr => pr.1.toNat = startK ∧ startK ≤ unr.a1.toNat ∧
              (unr.op = NodeOp.dtUpdater.toUInt16 → (d.poolForNode uW.toNat)[unr.a0.toNat]? =
                (d.poolForNode wW.toNat)[wnr.a0.toNat]?))
            (fun _ pr hsci => by
              rcases pr with ⟨sciW, ⟨⟩⟩; rcases hsci with ⟨hsciVal, hskLeA1, hupdSym⟩
              (try dsimp (config := { zeta := false }) only [Blocks.get])
              exact wp_subst_pool_loop (capW := capW) (sp1 := sp1) hRd32 hctx huLt hwLt hsciVal
                hskLeA1 hsp1LeCap h8capFit hstkLen hmL hcont1 hua0Eq hua1Eq hwa0Eq huPoolD hwPoolD
                hret0 hJspC3 (subst_pooled_children_lt hctx huLt hwLt hunr hwnr huarP hwarP
                  hwuOpAr.2 ha1EqUW huPoolD hwPoolD) (fun hbnds hchs => by
                    rw [huGetD, hwGetD]; exact DagSubstRel.pooled huLt hwLt hunr hwnr huNotVar huarP
                      hwarP huNotForall huNotExists hwuOpAr.2 hwuSort ha1EqUW hupdSym hbnds hchs))
            (fun _ hJsci => by
              frecipe split1
              · have huopU : unr.op = NodeOp.dtUpdater.toUInt16 := (huopIff _).mp hc
                have ha13 : unr.a1.toNat = 3 := huPCases.elim (fun h => h.2.2.1) (fun h => absurd
                  huopU h.1)
                refine wp_subst_pool0_eq hRd32 hctx hmDagL hmUnr hmWnr hua0Eq hwa0Eq
                  (nat_add_lt_of_lt_le (ha13 ▸ (by decide : 0 < 3)) huPoolD) (nat_add_lt_of_lt_le
                  (ha13 ▸ (by decide : 0 < 3)) hwPoolD) (hret0 hstkLen hmL) fun hselUW => ?_
                have hsk1 : startK = 1 := by simp [startK, huopU]
                frecipe fg; exact hJsci (1#32, ()) ⟨hsk1.symm, hsk1 ▸ ha13 ▸ (by decide),
                  fun _ => hselUW⟩
              · have huopNU : unr.op ≠ NodeOp.dtUpdater.toUInt16 := fun he => hc ((huopIff _).mpr
                he)
                have hsk0 : startK = 0 := by
                  simp [startK, Bool.eq_false_iff.mpr fun h => huopNU (beq_iff_eq.mp h)]
                frecipe fg
                exact hJsci (0#32, ()) ⟨hsk0.symm, hsk0 ▸ Nat.zero_le _, fun h => absurd h huopNU⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
