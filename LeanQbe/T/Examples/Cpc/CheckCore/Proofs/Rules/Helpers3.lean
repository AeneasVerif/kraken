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
private abbrev E64 := Expr Val Cont [i64]
private abbrev MP := Mem 64 → Prop
private abbrev L32 := List (BitVec 32)
private abbrev A32 (a : BitVec 64) (xs : L32) : MP := array (t := i32) a xs
private abbrev WL (p : Prob) (c : Cert) := computeWorkLayout p.header.nNodes.toNat c.header
private noncomputable abbrev rNA (i c : BitVec 64) (a b : List UInt8) (n : Nat) :=
  rawNodeAddr i c a b n
private noncomputable abbrev rNR (a b : List UInt8) (n : Nat) := rawNodeRec a b n
private abbrev faOp : UInt16 := NodeOp.forallOp.toUInt16
private abbrev exOp : UInt16 := NodeOp.existsOp.toUInt16
private abbrev dtTOp : UInt16 := NodeOp.dtTester.toUInt16
private abbrev dtUOp : UInt16 := NodeOp.dtUpdater.toUInt16
local fc_recipe! dg := "try dsimp (config := { zeta := false }) only [Blocks.get]"
local fc_recipe! dgh := "dsimp (config := { zeta := false }) only [Blocks.get_here]"
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → E64} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) : wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → E64} {a : α} {b : β} {c : γ} (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 →
    wp Γ Q X (f k1 k2 k3) m) : wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem opt_bind_dest {α β : Type} {x : Option α} {f : α → Option β} {y : β} {P : Prop}
    (h : (x >>= f) = some y) (k : ∀ a, x = some a → f a = some y → P) : P := by
  cases x with | none => cases h | some a => exact k a rfl h
private theorem memW_to_dag {A B C D : MP} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ B ⋆ (C ⋆ D)) m := by fperm h
private theorem memW_to_cert {A B C D : MP} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (B ⋆ (A ⋆ C ⋆ D)) m := by fperm h
private theorem dag_to_cert {A B C : MP} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  fperm h
private abbrev cj32 (op : CmpOp) (a b : Arg Val i32) (eT eF : E64) : E64 :=
  .let_ ⟨.cmp op i32 .bool rfl, (a, b, ())⟩ fun p => .jnz (.var p.1) eT eF
private abbrev cj64 (op : CmpOp) (a b : Arg Val i64) (eT eF : E64) : E64 :=
  .let_ ⟨.cmp op i64 .bool rfl, (a, b, ())⟩ fun p => .jnz (.var p.1) eT eF
private abbrev cA64 (a b : Arg Val i64) (k : Tup Val [i64] → E64) : E64 :=
  .let_ ⟨.add i64, (a, b, ())⟩ k
private abbrev cLd64 (a : Arg Val i64) (o : BitVec 64) (k : Val i64 → E64) : E64 :=
  .let_ ⟨.add i64, (a, .imm o, ())⟩ fun p => .load i64 (.var p.1) k
private abbrev cLd32 (a : Arg Val i64) (o : BitVec 64) (k : Val i32 → E64) : E64 :=
  .let_ ⟨.add i64, (a, .imm o, ())⟩ fun p => .load i32 (.var p.1) k
private abbrev cZext (a : Arg Val i32) (k : Tup Val [i64] → E64) : E64 :=
  .let_ ⟨.zext 32 64, (a, ())⟩ k
private abbrev cRd32 (b idx : Arg Val i64) (k : Tup Val [i32] → E64) : E64 :=
  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (b, idx, ()) k
private abbrev cAddr (i c : Arg Val i64) (n : Arg Val i32) (k : Tup Val [i64] → E64) : E64 :=
  .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (i, c, n, ()) k
private theorem nEqLe {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
private theorem nEqNLt {a b : Nat} (h1 : ¬ a < b) (h2 : a < b + 1) : a = b :=
  nEqLe (Nat.le_of_not_lt h1) h2
private theorem nat_eq_or_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 2) : a = b ∨ a = b + 1 :=
  if h : a < b + 1 then .inl (nEqLe h1 h) else .inr (nEqNLt h h2)
private theorem nALt {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem nat_sub_shift_lt {sp sk j a1 : Nat} (hsk : sk ≤ a1) (hlo : sp ≤ j)
    (hhi : j < sp + (a1 - sk)) : sk + (j - sp) < a1 :=
  Nat.add_sub_of_le hsk ▸
    Nat.add_lt_add_left (Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm sp _ ▸ hhi)) sk
private theorem nSubSC {sp sk j : Nat} (hlo : sp ≤ j) : sp + (sk + (j - sp) - sk) = j := by
  rw [Nat.add_sub_cancel_left, Nat.add_sub_of_le hlo]
private theorem nat_sub_succ_eq {a b c d : Nat} (hlo : a ≤ b) (heq : c = d + (b - a)) :
    c + 1 = d + (b + 1 - a) := by rw [heq, Nat.add_assoc, ← Nat.sub_add_comm hlo]
private theorem n2Lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem n2p1Lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 h)
private theorem n2Ne1 (a b : Nat) : 2 * a ≠ 2 * b + 1 := fun h => by
  have h1 := congrArg (· % 2) h; simp only [Nat.mul_mod_right, Nat.mul_add_mod] at h1
  exact absurd h1 (by decide)
private theorem n2p1Ne (a b : Nat) : 2 * a + 1 ≠ 2 * b := (n2Ne1 b a).symm
private theorem nat_mul4_lt_of_lt_le {a b c : Nat} (h1 : a < b) (h2 : 4 * b ≤ c) : 4 * a < c :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by decide)) h2
private theorem n8Lt {a b c : Nat} (h1 : a < b) (h2 : 4 * (2 * b) ≤ c) : 8 * a < c :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by decide)) (Nat.mul_assoc 4 2 b ▸ h2)
private theorem n8p4Lt {a b c : Nat} (h1 : a < b) (h2 : 4 * (2 * b) ≤ c) : 8 * a + 4 < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 8) _) (Nat.le_trans
    (Nat.mul_le_mul_left 8 h1) (Nat.mul_assoc 4 2 b ▸ h2))
private theorem nat_mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
private theorem nat_sub_pos_lt {a b : Nat} (h1 : 0 < a) (h2 : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h1 (by decide)) h2
private theorem nat_add1_sub1 {a i : Nat} (h : 1 ≤ i) : a + 1 + (i - 1) = a + i := by
  rw [Nat.add_assoc, Nat.add_sub_of_le h]
private theorem u32Sub1 {a : BitVec 32} {u : UInt32} (h : a = u.toBitVec) (hge : 1 ≤ u.toNat) :
    (a - (1 : Val i32)).toNat = u.toNat - 1 := by
  change (a - 1#32).toNat = _; rw [h, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [UInt32.toNat_toBitVec]; exact hge)), UInt32.toNat_toBitVec]; rfl
private theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) : (x - (1 : Val i64)).toNat =
    x.toNat - 1 := by change (x - 1#64).toNat = _; rw [bv64_sub_toNat (b := 1#64) h]; rfl
private theorem pSetSelf {stk : L32} {k : Nat} {a b : BitVec 32} (h : 2 * k + 1 < stk.length) :
    ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * k) 0#32 = a ∧
    ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * k + 1) 0#32 = b :=
  ⟨by rw [cpc_list_getD_set_ne _ _ _ (n2p1Ne k k),
        cpc_list_getD_set_self _ _ _ (Nat.lt_trans (Nat.lt_succ_self _) h)],
   cpc_list_getD_set_self _ _ _ (by rw [List.length_set]; exact h)⟩
private theorem pSetNe {stk : L32} {k j : Nat} {a b : BitVec 32} (hne : j ≠ k) :
    ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧
    ((stk.set (2 * k) a).set (2 * k + 1) b).getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32 :=
  have h2 : 2 * k ≠ 2 * j := fun h => hne (Nat.eq_of_mul_eq_mul_left (by decide) h).symm
  ⟨by rw [cpc_list_getD_set_ne _ _ _ (n2p1Ne k j), cpc_list_getD_set_ne _ _ _ h2],
   by rw [cpc_list_getD_set_ne _ _ _ (fun h => h2 (Nat.add_right_cancel h)),
        cpc_list_getD_set_ne _ _ _ (n2Ne1 k j)]⟩
private abbrev RDCtx (iP cP : BitVec 64) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8)
    (c : Cert) (aS : Array SmtSort) (aY : Array (SymKind × FunSig)) (aN : Array ValidNodeInfo) :=
  RawDagCtx .fullDtQuant iP cP in0 cert p rom c aS aY aN
private abbrev WorkAt (wP wL : BitVec 64) (p : Prob) (c : Cert) (ws : CpcWork) :=
  CpcWork.At wP (WL p c) (wL.toNat - (WL p c).scratchOff) ws
private abbrev ScrAt (iP cP wP : BitVec 64) (a b : List UInt8) (wl : WorkLayout) (rm capN : Nat)
    (ws : CpcWork) (F : MP) (stk : L32) :=
  A32 (wP + BitVec.ofNat 64 wl.scratchOff) stk ⋆ cpcWorkRestFrame iP cP wP a b wl rm capN ws F
private abbrev MemW (iP cP wP wL : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert)
    (ws : CpcWork) (F : MP) (m : Mem 64) : Prop :=
  (bytes iP in0 ⋆ bytes cP cert ⋆ WorkAt wP wL p c ws ⋆ F) m
private noncomputable abbrev dP (p : Prob) (c : Cert) (n : Nat) := (DagView.mk p c).poolForNode n
private noncomputable abbrev dR (p : Prob) (c : Cert) (n : Nat) := (DagView.mk p c).nodeRec? n
private noncomputable abbrev dN (p : Prob) (c : Cert) := (DagView.mk p c).nNodes
private noncomputable abbrev dS (p : Prob) (c : Cert) (n : Nat) := (DagView.mk p c).nodeSortExt n
private abbrev DagAt (i c : BitVec 64) (a b : List UInt8) (R : MP) (m : Mem 64) :=
  (bytes i a ⋆ bytes c b ⋆ R) m
private abbrev NodeAt (i c : BitVec 64) (a b : List UInt8) (n : Nat) (R : MP) (m : Mem 64) :=
  (bytes (rNA i c a b n) (rNR a b n).toBytes ⋆ R) m
private noncomputable abbrev PoolB (i c : BitVec 64) (a b : List UInt8) (n : Nat) :=
  rawLocalPoolBase (decide ((probHdrAt a).toWire.nNodes.toNat ≤ n)) i c a b
section DagProjHelpers
variable {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {aS : Array SmtSort} {aY : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo}
  {nid : Nat} {nr : NodeRec}
private theorem rawDagCtx_nNodes_eq (h : RDCtx iP cP in0 cert p rom c aS aY aN) : p.nodes.size =
    p.header.nNodes.toNat ∧ c.nodesX.size = c.header.nNodesX.toNat :=
  have h := rawDagCtx_inv h; ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
section
variable (hctx : RDCtx iP cP in0 cert p rom c aS aY aN)
  (hlt : nid < p.nodes.size + c.nodesX.size) (hnr : dR p c nid = some nr)
include hctx hlt hnr
private theorem nr_a0_eq : (rNR in0 cert nid).a0 = nr.a0.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.1
private theorem nr_a1_eq : (rNR in0 cert nid).a1 = nr.a1.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.1
private theorem nr_sort_eq : (rNR in0 cert nid).sort_id = nr.sortId.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.1
private theorem nr_op_ar_decode : (∀ (opC : UInt16) (arC : ArityCode), (rNR in0 cert nid).op_ar =
    BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔ (nr.ar = arC ∧ nr.op = opC)) ∧ (∀
    (opC : UInt16), ((rNR in0 cert nid).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 opC.toNat ↔ nr.op =
    opC) ∧ (∀ (arC : ArityCode), ((rNR in0 cert nid).op_ar >>> 16) = BitVec.ofNat 32
    arC.toUInt16.toNat ↔ nr.ar = arC) := have h := nodeRec_bounds_of_rawDagCtx hctx hlt hnr
    cpc_raw_op_ar_decode h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
private theorem nr_inl1_lt (har : nr.ar = .inline1) : nr.a0.toNat < nid :=
  ((nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.1 har).1
private theorem nr_inl2_bounds (har : nr.ar = .inline2) : (nr.op = dtTOp ∧ WfMode.fullDtQuant =
    .fullDtQuant ∧ nr.a0.toNat < (DagView.mk p c).nSyms ∧ nr.a1.toNat < nid) ∨ (nr.op ≠ dtTOp ∧
    nr.a0.toNat < nid ∧ nr.a1.toNat < nid) :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har
private theorem nr_pool_bounds (har : nr.ar = .pooled) : nr.a0.toNat + nr.a1.toNat ≤ (dP p c
    nid).size ∧ ((nr.op = dtUOp ∧ WfMode.fullDtQuant = .fullDtQuant ∧ nr.a1.toNat = 3 ∧ ∀ (h0 :
    nr.a0.toNat < (dP p c nid).size) (h1 : nr.a0.toNat + 1 < (dP p c nid).size) (h2 : nr.a0.toNat +
    2 < (dP p c nid).size), ((dP p c nid)[nr.a0.toNat]'h0).toNat < (DagView.mk p c).nSyms ∧ ((dP p c
    nid)[nr.a0.toNat + 1]'h1).toNat < nid ∧ ((dP p c nid)[nr.a0.toNat + 2]'h2).toNat < nid) ∨ (nr.op
    ≠ dtUOp ∧ 2 ≤ nr.a1.toNat ∧ ∀ j, j < nr.a1.toNat → ∀ (h : nr.a0.toNat + j < (dP p c nid).size),
    ((dP p c nid)[nr.a0.toNat + j]'h).toNat < nid)) :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 har
private theorem nr_app_bounds (har : nr.ar = .symApp) : nr.op = NodeOp.symApp.toUInt16 ∧ 2 ≤
    nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (dP p c nid).size ∧ ∀ (h0 : nr.a0.toNat < (dP p c
    nid).size), ((dP p c nid)[nr.a0.toNat]'h0).toNat < (DagView.mk p c).nSyms ∧ ∀ j, j < nr.a1.toNat
    - 1 → ∀ (h : nr.a0.toNat + 1 + j < (dP p c nid).size), ((dP p c nid)[nr.a0.toNat + 1 +
    j]'h).toNat < nid :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 har
end
end DagProjHelpers
section WpMicro
variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem wp_nr_ld_a1 {a : BitVec 64} {nr : CpcNodeRec} {R : MP} {k : Val i32 → Expr Val Cont
    rs} (hm : (bytes a nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) : wp Γ Q X (.let_ ⟨.add i64,
    (.var a, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_a1 hm rfl hk
private theorem wp_nr_ld_opar {a : BitVec 64} {nr : CpcNodeRec} {R : MP} {k : Val i32 → Expr Val
    Cont rs} (hm : (bytes a nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) : wp Γ Q X (.let_
    ⟨.add i64, (.var a, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_opar hm rfl hk
private theorem wp_ld_nr_sort_id {addr : BitVec 64} {nr : CpcNodeRec} {R : MP} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr +
    12#64) (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk
private theorem wp_nr_ld_sort_id {a : BitVec 64} {nr : CpcNodeRec} {R : MP} {k : Val i32 → Expr Val
    Cont rs} (hm : (bytes a nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.let_
    ⟨.add i64, (.var a, .imm 12, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_sort_id hm rfl hk
private theorem wp_st_ld_u64 (off : Nat) {wP : BitVec 64} {st : CpcState} {R : MP} {v v' : BitVec
    64} {k : Val i64 → Expr Val Cont rs} (hm : (bytes wP st.toBytes ⋆ R) m) (hoff : off + 8 ≤ 128)
    (hslice : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (heq : v = v')
    (hk : wp Γ Q X (k v') m) : wp Γ Q X (.let_ ⟨.add i64, (.var wP, .imm (BitVec.ofNat 64 off), ())⟩
    fun p => .load i64 (.var p.1) k) m := by
  subst heq; c0_hfast_nogrp_nobound; exact wp_load_state_u64 off hm rfl hoff hslice hk
private theorem wp_st_ld_0 {wP : BitVec 64} {st : CpcState} {R : MP} {v' : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes wP st.toBytes ⋆ R) m) (heq : st.in0_ptr = v')
    (hk : wp Γ Q X (k v') m) : wp Γ Q X (.load i64 (.var wP) k) m := by
  subst heq; exact wp_load_state_0 hm rfl hk
private theorem wp_st_ld_u32 (off : Nat) {wP : BitVec 64} {st : CpcState} {R : MP} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes wP st.toBytes ⋆ R) m) (hoff : off + 4 ≤ 128)
    (hslice : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var wP, .imm (BitVec.ofNat 64 off), ())⟩ fun p => .load i32 (.var
    p.1) k) m := by c0_hfast_nogrp_nobound; exact wp_load_state_u32 off hm rfl hoff hslice hk
private theorem wp_peel_p_i64 {J : Cont [i64]} {P : Tup Val [i64] → MP} {entry : Tup Cont [[i64]] →
    Expr Val Cont rs} (hJo : ∀ xs mN, P xs mN → J xs mN) (hk : ∀ Jn : Cont [i64], (∀ xs mN, P xs mN
    → Jn xs mN) → wp Γ Q X (entry (Jn, ())) m) : wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons
    (fun p => .jump J (.var p.1, ())) .nil) entry) m :=
  wp_join_group P (fun _ xs mN hP => by frecipe dg; c0_hfast_nogrp_nobound; exact hJo xs mN hP) hk
private theorem wp_cmp_ugt64_j_r {a b : Arg Val i64} {hmC : Ty.bool = i64.mask} {J : Cont []}
    {eT : Expr Val Cont rs} (hJ : J () m) (hk : b.val.toNat < a.val.toNat → wp Γ Q X eT m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt i64 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) eT (.jump J ()))
    m := by c0_hsplit_nobound <;> first | exact hk hc | (c0_hfast_nogrp_nobound; exact hJ)
private theorem wp_jnz_eq_jump0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {J : Cont []}
    {eF : Expr Val Cont rs} (hEq : a.val = b.val → J () m) (hNe : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1) (.jump J ()) eF)
    m := by c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact hEq hc) | exact hNe hc
private theorem wp_cmp_eq32_split {a b : Arg Val i32} {hmC : Ty.bool = i32.mask}
    {eT eF : Expr Val Cont rs} (hT : a.val = b.val → wp Γ Q X eT m)
    (hF : a.val ≠ b.val → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩
    fun p => .jnz (.var p.1) eT eF) m := by c0_hsplit_nobound <;> first | exact hT hc | exact hF hc
private theorem wp_cmp_ult32_split {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eT eF : Expr Val
    Cont rs} (hT : a.val.toNat < b.val.toNat → wp Γ Q X eT m) (hF : ¬ a.val.toNat < b.val.toNat →
    wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool hmC, (a, b, ())⟩ fun p => .jnz (.var p.1)
    eT eF) m := by c0_hsplit_nobound <;> first | exact hT hc | exact hF hc
private theorem wp_ld_nr_op_ar {a : BitVec 64} {nr : CpcNodeRec} {R : MP} {k : Tup Val [i32] → Tup
    Val [i32] → Expr Val Cont rs} (hm : (bytes a nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k (nr.op_ar &&&
    65535#32, ()) (nr.op_ar >>> 16#32, ())) m) : wp Γ Q X (.let_ ⟨.add i64, (.var a, .imm 8, ())⟩
    fun p1 => .load i32 (.var p1.1) fun ld1 => .let_ ⟨.and i32, (.var ld1, .imm 65535, ())⟩ fun p2
    => .let_ ⟨.add i64, (.var a, .imm 8, ())⟩ fun p3 => .load i32 (.var p3.1) fun ld2 => .let_
    ⟨.lshr i32, (.var ld2, .imm 16, ())⟩ fun p4 => k p2 p4) m := wp_nr_ld_opar hm (by
  c0_hfast_nogrp_nobound; exact wp_nr_ld_opar hm (by c0_hfast_nogrp_nobound; exact hk))
private theorem wp_rd_pool_zext (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {iP cP : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort}
    {aY : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {R : MP} {nid idx : Nat}
    {a0V idxV : BitVec 32} {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (hm : DagAt iP cP in0 cert R m)
    (hbase : aBase.val = PoolB iP cP in0 cert nid) (hidx : a0V.toNat + idxV.toNat = idx)
    (hlt : idx < (dP p c nid).size) (hk : wp Γ Q X (k (((dP p c nid)[idx]'hlt).toBitVec, ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var a0V, ())⟩ fun p1 => .let_ ⟨.zext 32 64, (.var idxV, ())⟩
    fun p2 => .let_ ⟨.add i64, (.var p1.1, .var p2.1, ())⟩ fun p3 => .call (as := [i64, i64])
    (bs := [i32]) "cpc_rd_u32" (aBase, .var p3.1, ()) k) m := by
  c0_hfast_nogrp_nobound
  exact wp_call_rd_pool_at hRd32 hctx hm hbase ((cpc_bv64_sw_add_toNat a0V idxV).trans hidx) hlt hk
private theorem wp_jnz_or5 {x c1 c2 c3 c4 c5 : BitVec 32} {hmC : Ty.bool = i32.mask} {J : Cont []}
    {eF : Expr Val Cont rs} (h1 : x = c1 → J () m) (h2 : x = c2 → J () m) (h3 : x = c3 → J () m)
    (h4 : x = c4 → J () m) (h5 : x = c5 → J () m) (hF : x ≠ c1 → x ≠ c2 → x ≠ c3 → x ≠ c4 → x ≠ c5
    → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (.var x, .imm c1, ())⟩ fun p =>
    .jnz (.var p.1) (.jump J ()) (.let_ ⟨.cmp .eq i32 .bool hmC, (.var x, .imm c2, ())⟩ fun p =>
    .jnz (.var p.1) (.jump J ()) (.let_ ⟨.cmp .eq i32 .bool hmC, (.var x, .imm c3, ())⟩ fun p =>
    .jnz (.var p.1) (.jump J ()) (.let_ ⟨.cmp .eq i32 .bool hmC, (.var x, .imm c4, ())⟩ fun p =>
    .jnz (.var p.1) (.jump J ()) (.let_ ⟨.cmp .eq i32 .bool hmC, (.var x, .imm c5, ())⟩ fun p =>
    .jnz (.var p.1) (.jump J ()) eF))))) m := wp_jnz_eq_jump0 h1 fun n1 => wp_jnz_eq_jump0 h2 fun
  n2 => wp_jnz_eq_jump0 h3 fun n3 => wp_jnz_eq_jump0 h4 fun n4 => wp_jnz_eq_jump0 h5 fun n5 =>
  hF n1 n2 n3 n4 n5
private theorem wp_ld_stepHdr4 {cP stB pos : BitVec 64} {c_off : Nat} {sh : CpcStepHdr} {R : MP}
    {k : Tup Val [i32] → Val i32 → Val i32 → Val i32 → Expr Val Cont rs}
    (hm : (bytes (cP + BitVec.ofNat 64 c_off) sh.toBytes ⋆ R) m)
    (haddr : stB + (pos <<< (2 : BitVec 64)) = cP + BitVec.ofNat 64 c_off)
    (hk : wp Γ Q X (k (sh.opc_flags &&& 65535#32, ()) sh.concl sh.n_prem sh.n_arg) m) :
    wp Γ Q X (.let_ ⟨.shl i64, (.var pos, .imm 2, ())⟩ fun p => .let_ ⟨.add i64, (.var stB, .var
    p.1, ())⟩ fun p => .load i32 (.var p.1) fun ld2 => .let_ ⟨.and i32, (.var ld2, .imm 65535, ())⟩
    fun p1 => .let_ ⟨.add i64, (.var p.1, .imm 4, ())⟩ fun p2 => .load i32 (.var p2.1) fun ld3 =>
    .let_ ⟨.add i64, (.var p.1, .imm 8, ())⟩ fun p3 => .load i32 (.var p3.1) fun ld4 => .let_
    ⟨.add i64, (.var p.1, .imm 12, ())⟩ fun p4 => .load i32 (.var p4.1) fun ld5 => k p1 ld3 ld4
    ld5) m := by
  have hL := sh.toBytes_length; have hF : sh.toBytes.length ≤ 2 ^ 64 := hL ▸ (by decide)
  c0_hfast_nogrp_nobound; refine wp_load_bytes_zero rfl (by decide) hm haddr (by rw [hL]; decide)
    hF sh.slice_opc_flags ?_; c0_hfast_nogrp_nobound; refine wp_load_bytes_off 4 rfl (by decide) hm
    (congrArg (· + 4#64) haddr) (by rw [hL]; decide) hF sh.slice_concl ?_; c0_hfast_nogrp_nobound
  refine wp_load_bytes_off 8 rfl (by decide) hm (congrArg (· + 8#64) haddr) (by rw [hL]; decide) hF
    sh.slice_n_prem ?_; c0_hfast_nogrp_nobound; exact wp_load_bytes_off 12 rfl (by decide) hm
    (congrArg (· + 12#64) haddr) (by rw [hL]; decide) hF sh.slice_n_arg hk
private theorem wp_stk_ld_pair {base s : BitVec 64} {stk : L32} {R : MP} {k : Val i32 → Val i32 →
    Expr Val Cont rs} (hm : (A32 base stk ⋆ R) m) (h0 : base + ((s <<< (1 : Val i64)) * (4 : Val
    i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat))) (h1 : base + (((s <<< (1 : Val i64)) + (1 :
    Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat + 1))) (hi0 : 2 * s.toNat
    < stk.length) (hi1 : 2 * s.toNat + 1 < stk.length) (hk : wp Γ Q X (k (stk[2 * s.toNat]'hi0)
    (stk[2 * s.toNat + 1]'hi1)) m) : wp Γ Q X (.let_ ⟨.shl i64, (.var s, .imm 1, ())⟩ fun p0 =>
    .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 => .let_ ⟨.add i64, (.var base, .var p1.1,
    ())⟩ fun p2 => .load i32 (.var p2.1) fun ld0 => .let_ ⟨.shl i64, (.var s, .imm 1, ())⟩ fun p3
    => .let_ ⟨.add i64, (.var p3.1, .imm 1, ())⟩ fun p4 => .let_ ⟨.mul i64, (.var p4.1, .imm 4,
    ())⟩ fun p5 => .let_ ⟨.add i64, (.var base, .var p5.1, ())⟩ fun p6 => .load i32 (.var p6.1) fun
    ld1 => k ld0 ld1) m := by
  c0_hfast_nogrp_nobound
  exact wp_load_array32 hm h0 hi0 (by c0_hfast_nogrp_nobound; exact wp_load_array32 hm h1 hi1 hk)
end WpMicro
section WpMicro64
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {eF : E64}
private theorem wp_cmp_ne_var_ret0 {x y : Val i32} {hmC : Ty.bool = i32.mask} (h0 : Q (0#64, ()) m)
    (hk : x = y → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool hmC, (.var x, .var y, ())⟩
    fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact h0) | exact hk hc
private theorem wp_cmp_ne_ret0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} (h0 : Q (0#64, ()) m)
    (hk : a.val = b.val → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool hmC, (a, b, ())⟩
    fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact h0) | exact hk hc
private theorem wp_cmp_eq_ret0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask} (h0 : Q (0#64, ()) m)
    (hk : a.val ≠ b.val → wp Γ Q X eF m) : wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool hmC, (a, b, ())⟩
    fun p => .jnz (.var p.1) (.ret (.imm 0, ())) eF) m := by
  c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact h0) | exact hk hc
private theorem wp_cmp_ult32_ret0 {a b : Arg Val i32} {hmC : Ty.bool = i32.mask}
    (h0 : Q (0#64, ()) m) (hk : ¬ a.val.toNat < b.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ()))
    eF) m := by c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact h0) | exact hk hc
private theorem wp_cmp_uge64_ret0 {a b : Arg Val i64} {hmC : Ty.bool = i64.mask}
    (h0 : Q (0#64, ()) m) (hk : ¬ b.val.toNat ≤ a.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .uge i64 .bool hmC, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0, ()))
    eF) m := by c0_hsplit_nobound <;> first | (c0_hfast_nogrp_nobound; exact h0) | exact hk hc
private theorem wp_spack_arr_sort {spA spB aA aB : BitVec 64} {nrA nrB : CpcNodeRec} {RA RB : MP}
    {hm1 hm2 : Ty.bool = i64.mask} {hm3 : Ty.bool = i32.mask} {body : E64}
    (hmA : (bytes aA nrA.toBytes ⋆ RA) m) (hmB : (bytes aB nrB.toBytes ⋆ RB) m)
    (h0 : Q (0#64, ()) m)
    (hk : spA = spB → ((spA >>> 32) = 4#64 → nrA.sort_id.toNat = nrB.sort_id.toNat) →
      wp Γ Q X body m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i64 .bool hm1, (.var spA, .var spB, ())⟩ fun p => .jnz (.var p.1)
    (.ret (.imm 0, ())) (.group (sig := [[]]) (fun _ => .cons (fun _ => body) .nil) fun Js => .let_
    ⟨.lshr i64, (.var spA, .imm 32, ())⟩ fun p1 => .let_ ⟨.cmp .eq i64 .bool hm2,
    (.var p1.1, .imm 4,
    ())⟩ fun p2 => .jnz (.var p2.1) (.let_ ⟨.add i64, (.var aA, .imm 12, ())⟩ fun p3 => .load i32
    (.var p3.1) fun ldA => .let_ ⟨.add i64, (.var aB, .imm 12, ())⟩ fun p4 => .load i32 (.var p4.1)
    fun ldB => .let_ ⟨.cmp .ne i32 .bool hm3, (.var ldA, .var ldB, ())⟩ fun p5 => .jnz (.var p5.1)
    (.ret (.imm 0, ())) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  c0_hsplit_nobound; · c0_hfast_nogrp_nobound; exact h0
  have hsp : spA = spB := hc; refine wp_join0_same ((spA >>> 32) = 4#64 → nrA.sort_id.toNat =
    nrB.sort_id.toNat) (fun _ harr => hk hsp harr) (fun _ hJ => ?_); c0_hsplit_nobound
  · refine wp_nr_ld_sort_id hmA (wp_nr_ld_sort_id hmB (wp_cmp_ne_var_ret0 h0 fun heq => by
      c0_hfast_nogrp_nobound; exact hJ fun _ => congrArg BitVec.toNat heq))
  · c0_hfast_nogrp_nobound; exact hJ fun h4 => absurd h4 hc
private theorem wp_ret_eq0_bool {sp : BitVec 64} {hmC : Ty.bool = i64.mask} (h0 : sp.toNat = 0 → Q
    (1#64, ()) m) (hne : sp.toNat ≠ 0 → Q (0#64, ()) m) : wp Γ Q X (.group (sig := [[i64]])
    (fun _ =>
    .cons (fun p => .ret (.var p.1, ())) .nil) fun Js => .let_ ⟨.cmp .eq i64 .bool hmC, (.var sp,
    .imm 0, ())⟩ fun p => .jnz (.var p.1) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))) m
    := by
  refine wp_join_same (ts := [i64]) (fun pr => Q pr m) (fun _ pr h => by
    frecipe dgh; c0_hfast_nogrp_nobound; exact h) fun _ hJ => by
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; exact hJ (1#64, ()) (h0 (by rw [hc]; rfl))
    · c0_hfast_nogrp_nobound; exact hJ (0#64, ()) (hne fun h => hc (BitVec.eq_of_toNat_eq h))
end WpMicro64
local fc_recipe! fg := "c0_hfast_nogrp_nobound"
local fc_recipe! ld_nr (hm) := "
  first
  | refine wp_nr_ld_opar $hm ?_ | refine wp_nr_ld_a1 $hm ?_ | refine wp_nr_ld_sort_id $hm ?_
  | ((try c0_hfast_nogrp_nobound); first
    | refine wp_ld_nr_a0 $hm rfl ?_ | refine wp_ld_nr_a1 $hm rfl ?_
    | refine wp_ld_nr_opar $hm rfl ?_ | refine wp_ld_nr_sort_id $hm rfl ?_)"
local fc_recipe! guard_f (ret) := "
  first
  | refine wp_cmp_ne_var_ret0 $ret fun hc => ?_ | refine wp_cmp_ne_ret0 $ret fun hc => ?_
  | refine wp_cmp_eq_ret0 $ret fun hc => ?_ | refine wp_cmp_ult32_ret0 $ret fun hc => ?_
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
local fc_recipe! split1 := "first | refine wp_cmp_eq32_split (fun hc => ?_) (fun hc => ?_) |
  refine wp_cmp_ult32_split (fun hc => ?_) (fun hc => ?_) | c0_hsplit_nobound"
/-! ## 1. `cpc_term_is_closed` WP Proof (`ClosedContOk` Scratch Worklist Invariant) -/
section ClosedPriv
variable {d : DagView} {root sp sp' spC sK tid : Nat} {stk stk' stkC : L32}
  {wnr : NodeRec}
private def ClosedContOk (d : DagView) (root : Nat) (stk : L32) (sp : Nat) : Prop := (∀ j < sp,
    (stk.getD j 0#32).toNat < d.nNodes) ∧ ((∀ j < sp, DagTermIsClosed d (stk.getD j 0#32).toNat) →
    DagTermIsClosed d root)
private def ClosedInv (iP cP wP cW : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert) (wl :
    WorkLayout) (rm root : Nat) (ws : CpcWork) (F : MP) (xs : Tup Val [i64]) (mNext : Mem 64) : Prop
    := xs.1.toNat ≤ cW.toNat ∧ ∃ stkNext : L32, stkNext.length = cW.toNat ∧ ScrAt iP cP wP in0 cert
    wl rm cW.toNat ws F stkNext mNext ∧ ClosedContOk ⟨p, c⟩ root stkNext xs.1.toNat
private theorem ClosedInv.elim {iP cP wP cW : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c :
    Cert} {wl : WorkLayout} {rm root : Nat} {ws : CpcWork} {F : MP} {xs : Tup Val [i64]} {mNext :
    Mem 64} {P : Prop} (h : ClosedInv iP cP wP cW in0 cert p c wl rm root ws F xs mNext) (k :
    xs.1.toNat ≤ cW.toNat → ∀ stkNext : L32, stkNext.length = cW.toNat → ScrAt iP cP wP in0 cert wl
    rm cW.toNat ws F stkNext mNext → ClosedContOk ⟨p, c⟩ root stkNext xs.1.toNat → P) : P := by
  rcases h with ⟨h1, stk, h2, h3, h4⟩; exact k h1 stk h2 h3 h4
private theorem closedContOk_init {root : BitVec 32} {stk0 : L32} (hlen : 1 ≤ stk0.length) (hroot :
    root.toNat < d.nNodes) : ClosedContOk d root.toNat (stk0.set 0 root) 1 := by
  have h0 := cpc_list_getD_set_self (i := 0) stk0 root 0#32 (Nat.lt_of_lt_of_le (by decide) hlen)
  exact ⟨fun j hj => by rw [Nat.lt_one_iff.mp hj, h0]; exact hroot,
    fun hall => by have h := hall 0 (by decide); rwa [h0] at h⟩
private theorem closedContOk_replace_top (hcont : ClosedContOk d root stk (sp + 1)) (hle : sp ≤ sp')
    (hpres : ∀ j < sp, stk'.getD j 0#32 = stk.getD j 0#32) (hbnd : ∀ j, sp ≤ j → j < sp' →
    (stk'.getD j 0#32).toNat < d.nNodes) (hstep : (∀ j, sp ≤ j → j < sp' → DagTermIsClosed d
    (stk'.getD j 0#32).toNat) → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    stk' sp' := ⟨fun j hj => if hlt : j < sp then (hpres j hlt).symm ▸ hcont.1 j (Nat.lt_succ_of_lt
    hlt) else hbnd j (Nat.le_of_not_lt hlt) hj, fun hall' => hcont.2 fun j hj => if hlt : j < sp
    then hpres j hlt ▸ hall' j (Nat.lt_of_lt_of_le hlt hle) else (nEqNLt hlt hj) ▸ hstep fun i _ hhi
    => hall' i hhi⟩
private theorem closedContOk_push1 {c0 : BitVec 32} {c0U : UInt32} (hcont : ClosedContOk d root stk
    (sp + 1)) (hsp' : sp' = sp + 1) (hlen : sp < stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc0Lt :
    c0U.toNat < d.nNodes) (hmk : DagTermIsClosed d c0U.toNat → DagTermIsClosed d (stk.getD sp
    0#32).toNat) : ClosedContOk d root (stk.set sp c0) sp' := by
  subst hsp'; refine closedContOk_replace_top hcont (Nat.le_succ sp) (fun j hj =>
    cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt hj)) (fun j hlo hhi => by
      rw [nEqLe hlo hhi, cpc_list_getD_set_self _ _ _ hlen, hc0Eq]; exact hc0Lt) (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [cpc_list_getD_set_self _ _ _ hlen, hc0Eq] at hc0; exact hmk hc0)
private theorem closedContOk_push2 {c0 c1 : BitVec 32} {c0U c1U : UInt32} (hcont : ClosedContOk d
    root stk (sp + 1)) (hsp' : sp' = sp + 2) (hlen : sp + 2 ≤ stk.length) (hc0Eq : c0 =
    c0U.toBitVec) (hc1Eq : c1 = c1U.toBitVec) (hc0Lt : c0U.toNat < d.nNodes) (hc1Lt : c1U.toNat <
    d.nNodes) (hmk : DagTermIsClosed d c0U.toNat → DagTermIsClosed d c1U.toNat → DagTermIsClosed d
    (stk.getD sp 0#32).toNat) : ClosedContOk d root ((stk.set sp c0).set (sp + 1) c1) sp' := by
  subst hsp'
  have hgd0 : ((stk.set sp c0).set (sp + 1) c1).getD sp 0#32 = c0 := by
    rw [cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self sp)),
      cpc_list_getD_set_self _ _ _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hlen)]
  have hgd1 : ((stk.set sp c0).set (sp + 1) c1).getD (sp + 1) 0#32 = c1 :=
    cpc_list_getD_set_self _ _ _
      (by rw [List.length_set]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen)
  refine closedContOk_replace_top hcont (Nat.le_add_right sp 2) (fun j hj => by
    rw [cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)),
      cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt hj)]) (fun j hlo hhi => (nat_eq_or_succ hlo hhi).elim
    (fun h => by subst h; rw [hgd0, hc0Eq]; exact hc0Lt)
    (fun h => by subst h; rw [hgd1, hc1Eq]; exact hc1Lt)) (fun hcl => by
    have hc0 := hcl sp (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))
    have hc1 := hcl (sp + 1) (Nat.le_succ sp) (Nat.lt_succ_self _)
    rw [hgd0, hc0Eq] at hc0; rw [hgd1, hc1Eq] at hc1; exact hmk hc0 hc1)
private theorem closedContOk_push_pool (hcont : ClosedContOk d root stk (sp + 1)) (hskLe : sK ≤
    wnr.a1.toNat) (hspC : spC = sp + (wnr.a1.toNat - sK)) (hpoolLe : wnr.a0.toNat + wnr.a1.toNat ≤
    (d.poolForNode tid).size) (hpres : ∀ j < sp, stkC.getD j 0#32 = stk.getD j 0#32) (hpushed : ∀ i,
    sK ≤ i → i < wnr.a1.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp + (i - sK)) 0#32 =
    (((d.poolForNode tid)[wnr.a0.toNat + i]'(nALt hi hpoolLe)).toBitVec)) (hchildLt : ∀ i, sK ≤ i →
    (hhi : i < wnr.a1.toNat) → ((d.poolForNode tid)[wnr.a0.toNat + i]'(nALt hhi hpoolLe)).toNat <
    d.nNodes) (hmk : (∀ k, sK ≤ k → k < wnr.a1.toNat → ∀ c, (d.poolForNode tid)[wnr.a0.toNat + k]? =
    some c → DagTermIsClosed d c.toNat) → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk
    d root stkC spC := by
  subst hspC; refine closedContOk_replace_top hcont (Nat.le_add_right sp _) hpres
    (fun j hlo hhi => by
      have hiLt := nat_sub_shift_lt hskLe hlo hhi
      have hgd := hpushed (sK + (j - sp)) (Nat.le_add_right _ _) hiLt hiLt
      rw [nSubSC hlo] at hgd; rw [hgd]; exact hchildLt _ (Nat.le_add_right _ _) hiLt)
    (fun hclosedRange => hmk fun k hlo hhi c hcAt => by
      have hlt := nALt hhi hpoolLe; have hcEq := Option.some.inj ((Array.getElem?_eq_getElem
        hlt).symm.trans hcAt); have hcl := hclosedRange (sp + (k - sK)) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right hlo hhi) sp)
      rwa [hpushed k hlo hhi hhi, hcEq] at hcl)
private def ClosedPoolLoopInv (d : DagView) (sB : BitVec 64) (Rscr : MP) (stk : L32) (sp1 capN sK
    tid : Nat) (wnr : NodeRec) (hpoolLe : wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tid).size)
    (spC : BitVec 64) (kW : BitVec 32) (mI : Mem 64) : Prop := sK ≤ kW.toNat ∧ kW.toNat ≤
    wnr.a1.toNat ∧ spC.toNat = sp1 + (kW.toNat - sK) ∧ spC.toNat ≤ capN ∧ ∃ stkC : L32, stkC.length
    = capN ∧ (A32 sB stkC ⋆ Rscr) mI ∧ (∀ j < sp1, stkC.getD j 0#32 = stk.getD j 0#32) ∧ (∀ i, sK ≤
    i → i < kW.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp1 + (i - sK)) 0#32 = (((d.poolForNode
    tid)[wnr.a0.toNat + i]'(nALt hi hpoolLe)).toBitVec))
private theorem ClosedPoolLoopInv.elim {sB : BitVec 64} {Rscr : MP} {sp1 capN : Nat} {hpoolLe :
    wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tid).size} {spC : BitVec 64} {kW : BitVec 32} {mI :
    Mem 64} {P : Prop} (h : ClosedPoolLoopInv d sB Rscr stk sp1 capN sK tid wnr hpoolLe spC kW mI)
    (k : sK ≤ kW.toNat → kW.toNat ≤ wnr.a1.toNat → spC.toNat = sp1 + (kW.toNat - sK) → spC.toNat ≤
    capN → ∀ stkC : L32, stkC.length = capN → (A32 sB stkC ⋆ Rscr) mI → (∀ j < sp1, stkC.getD j 0#32
    = stk.getD j 0#32) → (∀ i, sK ≤ i → i < kW.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp1 + (i
    - sK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat + i]'(nALt hi hpoolLe)).toBitVec)) → P) : P :=
    by
  rcases h with ⟨h1, h2, h3, h4, stkC, h5, h6, h7, h8⟩; exact k h1 h2 h3 h4 stkC h5 h6 h7 h8
private theorem closedPoolLoopInv_step {sB : BitVec 64} {Rscr : MP} {sp1 capN : Nat}
    {hpoolLe : wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tid).size} {spC spC' : BitVec 64}
    {kW kW' : BitVec 32} {mI' : Mem 64} (hkLo : sK ≤ kW.toNat) (hkLt : kW.toNat < wnr.a1.toNat)
    (hspCEq : spC.toNat = sp1 + (kW.toNat - sK)) (hspCLt : spC.toNat < capN) (hkSucc : kW'.toNat
    = kW.toNat + 1) (hsS : spC'.toNat = spC.toNat + 1) (hsCL : stkC.length = capN) (hmI' :
    (A32 sB (stkC.set spC.toNat (((d.poolForNode tid)[wnr.a0.toNat +
    kW.toNat]'(nALt hkLt hpoolLe)).toBitVec)) ⋆ Rscr) mI') (hpresC : ∀ j < sp1,
    stkC.getD j 0#32 = stk.getD j 0#32) (hpushedC : ∀ i, sK ≤ i → i < kW.toNat → (hi : i <
    wnr.a1.toNat) → stkC.getD (sp1 + (i - sK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat +
    i]'(nALt hi hpoolLe)).toBitVec)) :
    ClosedPoolLoopInv d sB Rscr stk sp1 capN sK tid wnr hpoolLe spC' kW' mI' :=
  have hsp1LeSpC : sp1 ≤ spC.toNat := hspCEq ▸ Nat.le_add_right sp1 _
  ⟨hkSucc ▸ Nat.le_succ_of_le hkLo, hkSucc ▸ hkLt, hkSucc ▸ hsS ▸ nat_sub_succ_eq hkLo hspCEq,
   hsS ▸ hspCLt, _, (by rw [List.length_set, hsCL]), hmI',
   fun j hj => (cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hsp1LeSpC))).trans
     (hpresC j hj),
   fun i hlo hhi hiA1 => if hilt : i < kW.toNat then
      (cpc_list_getD_set_ne _ _ _ (Nat.ne_of_gt (hspCEq ▸ Nat.add_lt_add_left
        (Nat.sub_lt_sub_right hlo hilt) sp1))).trans (hpushedC i hlo hilt hiA1)
    else by
      have hiEq := nEqNLt hilt (hkSucc ▸ hhi)
      subst hiEq; rw [← hspCEq, cpc_list_getD_set_self _ _ _ (hsCL ▸ hspCLt)]⟩
private noncomputable def closedPoolLoopExpr (nrAddr capArg scrArg pbaseArg sp1Arg : Arg Val i64)
    (skArg : Arg Val i32) (Jexit : Cont [i64]) : E64 := .group (sig := [[i64, i32]]) (fun Js2 =>
    .cons (fun p => cLd32 nrAddr 4 fun ld => cj32 .ult (.var p.2.1) (.var ld) (cj64 .uge (.var p.1)
    capArg (.ret (.imm 0, ())) (.let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p33 => cA64 scrArg
    (.var p33.1) fun p34 => .load i32 nrAddr fun ld => cZext (.var ld) fun p35 => cZext (.var p.2.1)
    fun p36 => cA64 (.var p35.1) (.var p36.1) fun p37 => cRd32 pbaseArg (.var p37.1) fun p38 =>
    .store (.var p38.1) (.var p34.1) (cA64 (.var p.1) (.imm 1) fun p39 => .let_ ⟨.add i32, (.var
    p.2.1, .imm 1, ())⟩ fun p40 => .jump Js2.1 (.var p39.1, .var p40.1, ())))) (.jump Jexit (.var
    p.1, ()))) .nil) fun Js => .jump Js.1 (sp1Arg, skArg, ())
private theorem wp_closed_pool_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64} (hRd32 :
    Γ.Has "cpc_rd_u32" cpcRdU32Spec) {iP cP wP cW sp1 : BitVec 64} {in0 cert : List UInt8} {p :
    Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aY : Array (SymKind × FunSig)} {aN :
    Array ValidNodeInfo} {wl : WorkLayout} {rm : Nat} {ws : CpcWork} {F : MP} {skArg : Arg Val i32}
    {Jexit : Cont [i64]} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (htidLt : tid < p.nodes.size
    + c.nodesX.size) (hskVal : skArg.val.toNat = sK) (hskLe : sK ≤ wnr.a1.toNat) (hsp1Le : sp1.toNat
    ≤ cW.toNat) (h4cF : 4 * cW.toNat < 2 ^ 64) (hsL : stk.length = cW.toNat) (hmL : ScrAt iP cP wP
    in0 cert wl rm cW.toNat ws F stk mL) (hcont1 : ClosedContOk ⟨p, c⟩ root stk (sp1.toNat + 1))
    (ha0Eq : (rNR in0 cert tid).a0 = wnr.a0.toBitVec) (ha1Eq : (rNR in0 cert tid).a1 =
    wnr.a1.toBitVec) (hpLD : wnr.a0.toNat + wnr.a1.toNat ≤ (dP p c tid).size) (hret0 : ∀ {m' : Mem
    64} {stk' : List (BitVec 32)}, stk'.length = cW.toNat → ScrAt iP cP wP in0 cert wl rm cW.toNat
    ws F stk' m' → Q (0#64, ()) m') (hJsp : ∀ xs mNext, ClosedInv iP cP wP cW in0 cert p c wl rm
    root ws F xs mNext → Jexit xs mNext) (hchildLt : ∀ i, sK ≤ i → (hhi : i < wnr.a1.toNat) → ((dP p
    c tid)[wnr.a0.toNat + i]'(nALt hhi hpLD)).toNat < dN p c) (hmk : (∀ k, sK ≤ k → k < wnr.a1.toNat
    → ∀ c0, (dP p c tid)[wnr.a0.toNat + k]? = some c0 → DagTermIsClosed ⟨p, c⟩ c0.toNat) →
    DagTermIsClosed ⟨p, c⟩ (stk.getD sp1.toNat 0#32).toNat) : wp Γ Q X (closedPoolLoopExpr (.var
    (rNA iP cP in0 cert tid)) (.var cW) (.var (wP + BitVec.ofNat 64 wl.scratchOff)) (.var
    (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid)) iP cP in0 cert)) (.var
    sp1) skArg Jexit) mL := by
  dsimp only [closedPoolLoopExpr, cj32, cj64, cA64, cLd32, cZext, cRd32]
  refine wp_loop_inv_mu (ts := [i64, i32]) (fun pr mI => ClosedPoolLoopInv ⟨p, c⟩ (wP + BitVec.ofNat
    64 wl.scratchOff) (cpcWorkRestFrame iP cP wP in0 cert wl rm cW.toNat ws F) stk sp1.toNat
    cW.toNat sK tid wnr hpLD pr.1 pr.2.1 mI) (fun pr => wnr.a1.toNat - pr.2.1.toNat) (fun _ hJI =>
      by
        frecipe fg; exact hJI (sp1, skArg.val, ()) mL ⟨hskVal ▸ Nat.le_refl _, hskVal ▸ hskLe,
          by rw [hskVal, Nat.sub_self, Nat.add_zero], hsp1Le, stk, hsL, hmL, fun _ _ => rfl,
          fun _ h1 h2 _ => absurd (hskVal ▸ h2) (Nat.not_lt_of_ge h1)⟩) (fun _ pr mI hI ihI => by
      let spC := pr.1; let kW := pr.2.1; refine ClosedPoolLoopInv.elim hI fun hkLo hkLe hspCEq
        hspCLe stkC hsCL hmI hpresC hpushedC => ?_; frecipe dgh
      rcases cpcWorkRestFrame_node hctx htidLt hmI with ⟨_, _, hndI⟩
      refine wp_nr_ld_a1 hndI.2 ?_; frecipe split1
      · have hkLt : kW.toNat < wnr.a1.toNat := by
          have h1 : kW.toNat < (rNR in0 cert tid).a1.toNat := hc
          rwa [ha1Eq, UInt32.toNat_toBitVec] at h1
        frecipe guard_f (hret0 hsCL hmI); have hspCLt : spC.toNat < cW.toNat := Nat.lt_of_not_ge hc;
          frecipe fg; refine wp_ld_nr_a0 hndI.2 rfl ?_; refine wp_rd_pool_zext hRd32 hctx hndI.1 rfl
          (nid := tid) (idx := wnr.a0.toNat + kW.toNat) (by rw [ha0Eq, UInt32.toNat_toBitVec])
          (nALt hkLt hpLD) ?_; refine wp_store_array32 hmI (i := spC.toNat) (congrArg (_ + ·)
          (cpc_bv64_mul4_eq_ofNat (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hspCLt (by decide))
          h4cF))) (hsCL ▸ hspCLt) fun mI' hmI' => ?_; have hkSucc := cpc_bv32_succ_val_toNat
          (Nat.lt_of_le_of_lt hkLt wnr.a1.toBitVec.isLt); have hsS := bv64_add1_val_toNat
          (x := spC) (Nat.lt_of_le_of_lt hspCLt cW.isLt); frecipe fg
        exact ihI (spC + (1 : Val i64), kW + (1 : Val i32), ()) mI'
          (by dsimp only; rw [hkSucc]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
          (closedPoolLoopInv_step hkLo hkLt hspCEq hspCLt hkSucc hsS hsCL hmI' hpresC hpushedC)
      · have hkEq := Nat.le_antisymm hkLe (Nat.le_of_not_lt (by
          have h1 : ¬ kW.toNat < (rNR in0 cert tid).a1.toNat := hc; rwa [ha1Eq] at h1))
        frecipe fg; exact hJsp (spC, ()) mI ⟨hspCLe, stkC, hsCL, hmI, closedContOk_push_pool
          (spC := spC.toNat) hcont1 hskLe (hkEq ▸ hspCEq) hpLD hpresC (fun i h1 _ h3 => hpushedC i
            h1 (hkEq.symm ▸ h3) h3) hchildLt hmk⟩)
end ClosedPriv
private noncomputable def clProlExpr (w : Val i64) (r : Val i32) (kLoop : Val i64 → Val i64 → Tup
    Val [i64] → Tup Val [i64] → Tup Val [i64] → E64) : E64 := .load i64 (.var w) fun ld => cLd64
    (.var w) 16 fun ld1 => cLd64 (.var w) 40 fun ld2 => cLd64 (.var w) 72 fun ld3 => .let_ ⟨.sub
    i64, (.var ld2, .var ld3, ())⟩ fun p => .let_ ⟨.lshr i64, (.var p.1, .imm 2, ())⟩ fun p => cj64
    .ult (.var p.1) (.imm 8) (.ret (.imm 0, ())) (cLd64 (.var w) 72 fun ld4 => cA64 (.var w) (.var
    ld4) fun p3 => .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun p4 => .let_ ⟨.mul i64, (.var p4.1, .imm 4,
    ())⟩ fun p5 => cA64 (.var p3.1) (.var p5.1) fun p6 => .store (.var r) (.var p6.1) (cLd32 (.var
    w) 108 fun ld5 => cZext (.var ld5) fun p8 => .let_ ⟨.shl i64, (.var p8.1, .imm 3, ())⟩ fun p9 =>
    cA64 (.var p9.1) (.imm 64) fun p10 => kLoop ld ld1 p p3 p10))
private noncomputable def clLoopExpr (ld ld1 scr tot : Val i64) (kDisp : Tup Cont [[i64, i64]] → Tup
    Val [i64] → Tup Val [i64] → Val i32 → Tup Val [i64] → Tup Val [i32] → Tup Val [i32] → Expr Val
    Cont [i64]) : E64 := .group (sig := [[i64, i64]]) (fun Js => .cons (fun p => .group (sig :=
    [[]]) (fun _ => .cons (fun _ => .group (sig := [[i64]]) (fun _ => .cons (fun p => .ret (.var
    p.1, ())) .nil) fun Js => cj64 .eq (.var p.1) (.imm 0) (.jump Js.1 (.imm 1, ())) (.jump Js.1
    (.imm 0, ()))) .nil) fun Js1 => cj64 .ugt (.var p.1) (.imm 0) (cj64 .ugt (.var p.2.1) (.imm 0)
    (.let_ ⟨.sub i64, (.var p.2.1, .imm 1, ())⟩ fun p3 => .let_ ⟨.sub i64, (.var p.1, .imm 1, ())⟩
    fun p => .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p4 => cA64 (.var scr) (.var p4.1) fun p5
    => .load i32 (.var p5.1) fun ld2 => .call (as := [i64, i64, i32]) (bs := [i64])
    "cpc_node_is_var_sym" (.var ld, .var ld1, .var ld2, ()) fun p6 => cj64 .ne (.var p6.1) (.imm 0)
    (.ret (.imm 0, ())) (cAddr (.var ld) (.var ld1) (.var ld2) fun p8 => cLd32 (.var p8.1) 8 fun ld3
    => .let_ ⟨.and i32, (.var ld3, .imm 65535, ())⟩ fun p10 => cLd32 (.var p8.1) 8 fun ld4 => .let_
    ⟨.lshr i32, (.var ld4, .imm 16, ())⟩ fun p12 => cj32 .eq (.var p10.1) (.imm 160) (.ret (.imm 0,
    ())) (cj32 .eq (.var p10.1) (.imm 161) (.ret (.imm 0, ())) (kDisp Js p3 p ld2 p8 p10 p12))))
    (.jump Js1.1 ())) (.jump Js1.1 ())) .nil) fun Js => .jump Js.1 (.imm 1, .var tot, ())
public theorem cpc_term_is_closed_wp (Γ : Env) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPoolBase : Γ.Has
    "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) : ∀ xs m Q
    X, cpcTermIsClosedSpec xs m Q X → Func.wp Γ cpc_term_is_closed_body xs m Q X := by
  rintro ⟨wP, rootTid, ⟨⟩⟩ m Q X ⟨iP, iL, cP, cL, wL, in0, cert, p, rom,
    c, aS, aY, aN, ws, F, hSp⟩
  have hctx := hSp.1; have hwlLe := hSp.2.2.1; have hstEq := hSp.2.2.2.1; have hrootLt :=
    hSp.2.2.2.2.1; have hm := hSp.2.2.2.2.2.1; have hQ := hSp.2.2.2.2.2.2; clear hSp; let d :
    DagView := ⟨p, c⟩; let wl := WL p c; let rm := wL.toNat - wl.scratchOff; let sB := wP +
    BitVec.ofNat 64 wl.scratchOff; have hws := (cpc_workScratch_setup hctx hwlLe hstEq).2; have
    hstIn0 := hws.1; have hws := hws.2; have hstCert := hws.1; have hws := hws.2; have hstWorkLen :=
    hws.1; have hws := hws.2.2; have hstScrOff := hws.1; have hws := hws.2.2.2; have hr64 :=
    hws.1; have hcN := hws.2.1; clear hws; let cW : BitVec 64 := (wL - BitVec.ofNat 64
    wl.scratchOff) >>> (2 : Val i64)
  change cW.toNat = rm / 4 at hcN; rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩; unfold Func.wp
    cpc_term_is_closed_body; refine wp_let_tail (f := clProlExpr wP rootTid) fun kLoop hkLoop => ?_
  dsimp only [clProlExpr, cj64, cA64, cLd64, cLd32, cZext]; refine wp_st_ld_0 hmSt0 hstIn0
    (wp_st_ld_u64 16 hmSt0 (by decide) ws.state.slice_cert_ptr hstCert (wp_st_ld_u64 40 hmSt0
    (by decide) ws.state.slice_work_len hstWorkLen (wp_st_ld_u64 72 hmSt0 (by decide)
    ws.state.slice_scratch_off hstScrOff ?_)));
    frecipe guard_f (hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))); clear hmSt0; have
    hcapGe8 : 8 ≤ cW.toNat := Nat.le_of_not_lt hc; have h4capLe : 4 * cW.toNat ≤ rm := hcN ▸
    Nat.mul_div_le rm 4; have h4cF : 4 * cW.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h4capLe hr64;
    have hrLe := Nat.le_of_lt hr64; obtain ⟨stk0, hs0L, hmScr0⟩ :=
    cpcWork_carve_scratch32 h4capLe hrLe hm; clear hm; let Rscr := cpcWorkRestFrame iP cP wP in0
    cert wl rm cW.toNat ws F; have hret0 : ∀ {m' : Mem 64} {stk : L32}, stk.length = cW.toNat → (A32
    sB stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' => hQ 0#64 _ (Or.inl rfl)
    (cpcWork_restore_scratch32 h4capLe hrLe hlen hm') (fun h => absurd h (by decide)); rcases
    cpcWorkRestFrame_state hmScr0 with ⟨_, hmStInit⟩; refine wp_st_ld_u64 72 hmStInit (by decide)
    ws.state.slice_scratch_off hstScrOff ?_; clear hmStInit; frecipe fg; refine wp_store_array32
    hmScr0 (i := 0) (by dsimp [Arg.val]) (hs0L ▸ Nat.lt_of_lt_of_le (by decide) hcapGe8) fun m1
    hmScr1 => ?_; clear hmScr0; rcases cpcWorkRestFrame_state hmScr1 with ⟨_, hmSt1⟩; refine
    wp_st_ld_u32 108 hmSt1 (by decide) ws.state.slice_total_nodes ?_; clear hmSt1; let Psp :=
    ClosedInv iP cP wP cW in0 cert p c wl rm rootTid.toNat ws F; frecipe fg; rw [← hkLoop]; clear
    hkLoop; dsimp only; refine wp_let_tail (f := clLoopExpr iP cP sB _) fun kDisp hkDisp => ?_
  dsimp only [clLoopExpr, cj32, cj64, cA64, cLd32, cAddr]; refine wp_loop_inv_mu (ts := [i64, i64])
    (fun pr mL => Psp (pr.1, ()) mL) (fun pr => pr.2.1.toNat) (fun J hJ => by
      frecipe fg; exact hJ (1#64, _, ()) m1 ⟨Nat.le_trans (by decide : 1 ≤ 8) hcapGe8, stk0.set 0
        rootTid, (by rw [List.length_set, hs0L]), hmScr1, closedContOk_init (hs0L ▸
        Nat.le_trans (by decide : 1 ≤ 8) hcapGe8) hrootLt⟩) (fun J pr mL hL ih => ?_)
  let sp := pr.1; let budget := pr.2.1; refine ClosedInv.elim hL fun hspLe stk hsL hmL hcont => ?_
  frecipe dg; refine wp_join0_same_unit (fun _ => by
    frecipe dg; exact wp_ret_eq0_bool (fun hz => hQ 1#64 mL (Or.inr rfl)
      (cpcWork_restore_scratch32 h4capLe hrLe hsL hmL) fun _ => hcont.2 fun j hj =>
        absurd (hz ▸ hj) (Nat.not_lt_zero _)) (fun _ => hret0 hsL hmL)) (fun _ hJexit => ?_)
  frecipe guard_t hJexit; have hspPos : 0 < sp.toNat := hc; frecipe guard_t hJexit; have hbudPos : 0
    < budget.toNat := hc; let sp1 : BitVec 64 := sp - (1 : Val i64); let bud1 : BitVec 64 := budget
    - (1 : Val i64); have hsp1Nat := bv64_sub1_toNat hspPos; have hbud1Nat := bv64_sub1_toNat
    hbudPos; have hsp1Lt : sp1.toNat < cW.toNat := hsp1Nat ▸ nat_sub_pos_lt hspPos hspLe; have
    hsp1Le := Nat.le_of_lt hsp1Lt; have hsp1LtLen := hsL ▸ hsp1Lt; have hcont1 : ClosedContOk d
    rootTid.toNat stk (sp1.toNat + 1) := (hsp1Nat ▸ Nat.sub_add_cancel hspPos).symm ▸ hcont; have
    h4sp1Fit : 4 * sp1.toNat < 2 ^ 64 := nat_mul4_lt_of_lt_le hsp1Lt (Nat.le_of_lt h4cF);
    frecipe fg; refine wp_load_array32 hmL (i := sp1.toNat) (congrArg (sB + ·)
    (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen ?_; let tidW := stk[sp1.toNat]'hsp1LtLen; have
    htidGetD : stk.getD sp1.toNat 0#32 = tidW := list_getD_eq_getElem stk 0#32 hsp1LtLen; have
    htidLt : tidW.toNat < p.nodes.size + c.nodesX.size := htidGetD ▸ hcont1.1 sp1.toNat
    (Nat.lt_succ_self _); rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩; frecipe fg; refine
    wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl htidLt rfl ?_; frecipe guard_f (hret0 hsL hmL)
  have hnotVar : dagIsVarSymNodeB d tidW.toNat = false := Bool.eq_false_iff.mpr fun hv => absurd
    (hv ▸ hc) (by decide); frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl htidLt
    rfl fun wnr _ hwnr hmNode => ?_; let nr := rNR in0 cert tidW.toNat; have hnrOpAr :=
    nr_op_ar_decode hctx htidLt hwnr; have hopIff := hnrOpAr.2.1; have harIff := hnrOpAr.2.2; clear
    hnrOpAr; refine wp_ld_nr_op_ar hmNode ?_; frecipe guard_f (hret0 hsL hmL); have hnFa :
    wnr.op ≠ faOp := fun he => hc ((hopIff _).mpr he); frecipe guard_f (hret0 hsL hmL); have
    hnEx : wnr.op ≠ exOp := fun he => hc ((hopIff _).mpr he); rw [← hkDisp]; clear hkDisp;
    dsimp only; refine LeanQbe.T.wp_join_group Psp (fun _ pr mNext hP => by
      frecipe dg; frecipe fg
      exact ih (pr.1, bud1, ()) mNext (hbud1Nat ▸ Nat.sub_lt hbudPos (by decide)) hP)
    (fun _ hJsp => ?_); frecipe split1
  · have har1 : wnr.ar = .inline1 := (harIff .inline1).mp hc; have ha0Lt : wnr.a0.toNat < d.nNodes
      := Nat.lt_trans (nr_inl1_lt hctx htidLt hwnr har1) htidLt; frecipe guard_f (hret0 hsL hmL);
      frecipe ld_nr hmNode; refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (sB + ·)
      (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen fun mL' hmL' => ?_; have hsp1Succ :=
      bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1Lt cW.isLt); frecipe fg
    exact hJsp (sp1 + (1 : Val i64), ()) mL' ⟨hsp1Succ ▸ hsp1Lt, stk.set sp1.toNat nr.a0, (by rw
      [List.length_set, hsL]), hmL', closedContOk_push1 hcont1 hsp1Succ hsp1LtLen (nr_a0_eq hctx
      htidLt hwnr) ha0Lt fun hc0 => by
        rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnFa hnEx
          (fun _ => hc0) (fun h _ => nomatch har1 ▸ h) (fun h _ => nomatch har1 ▸ h)
          (fun h _ => nomatch har1 ▸ h) (fun h => nomatch har1 ▸ h) (fun h => nomatch har1 ▸ h)⟩
  · have hneInl1 : wnr.ar ≠ .inline1 := fun he => hc ((harIff .inline1).mpr he)
    refine wp_peel_p_i64 hJsp fun _ hJsp2 => ?_; frecipe split1
    · have har2 : wnr.ar = .inline2 := (harIff .inline2).mp hc; have hInl2B := nr_inl2_bounds hctx
        htidLt hwnr har2; refine wp_peel_p_i64 hJsp2 fun _ hJsp2T => ?_; frecipe split1
      · have hopT : wnr.op = dtTOp := (hopIff _).mp hc; have ha1Lt : wnr.a1.toNat < d.nNodes :=
          hInl2B.elim (fun h => Nat.lt_trans h.2.2.2 htidLt) (fun h => absurd hopT h.1);
          frecipe guard_f (hret0 hsL hmL); frecipe ld_nr hmNode; refine wp_store_array32 hmL (i :=
          sp1.toNat) (congrArg (sB + ·) (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen fun mL' hmL' =>
          ?_; have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1Lt cW.isLt);
          frecipe fg
        exact hJsp2T (sp1 + (1 : Val i64), ()) mL' ⟨hsp1Succ ▸ hsp1Lt, stk.set sp1.toNat nr.a1,
          (by rw [List.length_set, hsL]), hmL', closedContOk_push1 hcont1 hsp1Succ hsp1LtLen
          (nr_a1_eq hctx htidLt hwnr) ha1Lt fun hc1 => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnFa hnEx
              (fun h => nomatch har2 ▸ h) (fun _ _ => hc1) (fun _ hne => absurd hopT hne)
              (fun _ hne => absurd hopT hne) (fun h => nomatch har2 ▸ h)
              (fun h => nomatch har2 ▸ h)⟩
      · have hopNT : wnr.op ≠ dtTOp := fun he => hc ((hopIff _).mpr he); have ha01Lt : wnr.a0.toNat
          < d.nNodes ∧ wnr.a1.toNat < d.nNodes := hInl2B.elim (fun h => absurd h.1 hopNT) (fun h =>
          ⟨Nat.lt_trans h.2.1 htidLt, Nat.lt_trans h.2.2 htidLt⟩); frecipe guard_f (hret0 hsL hmL);
          have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1Lt cW.isLt); have
          hsp1Add2 := bv64_add2_val_toNat (x := sp1) (Nat.lt_of_le_of_lt (Nat.add_le_add_right
          hsp1Lt 1) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt
          (Nat.lt_of_mul_lt_mul_left (a := 4) (Nat.lt_of_lt_of_le h4cF (by decide) : 4 * cW.toNat <
          4 * 2 ^ 62))) 1) (by decide)))
        have hsp2Le : sp1.toNat + 2 ≤ cW.toNat := by
          have h1 : ¬ cW.toNat < (sp1 + (2 : Val i64)).toNat := by
            dsimp only [cW, wl, sp1]; rw [BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_add_mod]
            exact hc
          rw [hsp1Add2] at h1; exact Nat.le_of_not_lt h1
        frecipe ld_nr hmNode; refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (sB + ·)
          (cpc_bv64_mul4_eq_ofNat h4sp1Fit)) hsp1LtLen fun mL1 hmL1 => ?_; rcases
          cpcWorkRestFrame_node hctx htidLt hmL1 with ⟨_, _, hnd1⟩; have hmNode1 := hnd1.2;
          frecipe ld_nr hmNode1; have hsp1p1LtCap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsp2Le
        refine wp_store_array32 hmL1 (i := sp1.toNat + 1) (congrArg (sB + ·)
          ((cpc_bv64_mul4_eq_ofNat (by
            dsimp only [Arg.val, lift2]; rw [hsp1Add1]
            exact nat_mul4_lt_of_lt_le hsp1p1LtCap (Nat.le_of_lt h4cF))).trans
          (by dsimp only [Arg.val, lift2]; rw [hsp1Add1])))
          (by rw [List.length_set, hsL]; exact hsp1p1LtCap) fun mL2 hmL2 => ?_; frecipe fg
        exact hJsp2T (sp1 + (2 : Val i64), ()) mL2 ⟨hsp1Add2 ▸ hsp2Le, _, (by rw [List.length_set,
          List.length_set, hsL]), hmL2, closedContOk_push2 hcont1 hsp1Add2 (hsL ▸ hsp2Le) (nr_a0_eq
          hctx htidLt hwnr) (nr_a1_eq hctx htidLt hwnr) ha01Lt.1 ha01Lt.2 fun hc0 hc1 => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnFa hnEx
              (fun h => nomatch har2 ▸ h) (fun _ he => absurd he hopNT) (fun _ _ => hc0)
              (fun _ _ => hc1) (fun h => nomatch har2 ▸ h) (fun h => nomatch har2 ▸ h)⟩
    · have hneInl2 : wnr.ar ≠ .inline2 := fun he => hc ((harIff .inline2).mpr he)
      refine wp_peel_p_i64 hJsp2 fun _ hJsp3 => ?_; frecipe split1
      · have harA : wnr.ar = .symApp := (harIff .symApp).mp hc; have hAppB := nr_app_bounds hctx
          htidLt hwnr harA; have ha1Ge2 := hAppB.2.1; have hpLD := hAppB.2.2.1; have hchildrenA :=
          hAppB.2.2.2; clear hAppB; frecipe fg; refine wp_call_pool_base_ctx hPoolBase tidW.toNat
          hctx hmDagL rfl rfl rfl ?_
        exact wp_closed_pool_loop (cW := cW) (sp1 := sp1) hRd32 hctx htidLt (sK := 1) rfl
          (Nat.le_trans (by decide) ha1Ge2) hsp1Le h4cF hsL hmL hcont1 (nr_a0_eq hctx htidLt hwnr)
          (nr_a1_eq hctx htidLt hwnr) hpLD hret0 hJsp3 (fun i hlo hhi => by
            have hlt1 := nALt (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2) hpLD; have h1 :=
              (hchildrenA hlt1).2 (i - 1) (Nat.sub_lt_sub_right hlo hhi) (nat_add1_sub1 hlo ▸ nALt
              hhi hpLD); have hEq : (d.poolForNode tidW.toNat)[wnr.a0.toNat + 1 + (i - 1)]'
              (nat_add1_sub1 hlo ▸ nALt hhi hpLD) = (d.poolForNode tidW.toNat)[wnr.a0.toNat + i]'
              (nALt hhi hpLD) := by congr 1; exact nat_add1_sub1 hlo
            exact Nat.lt_trans (hEq ▸ h1) htidLt) (fun hargs => by
              rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnFa hnEx
                (fun h => nomatch harA ▸ h) (fun h _ => nomatch harA ▸ h)
                (fun h _ => nomatch harA ▸ h) (fun h _ => nomatch harA ▸ h)
                (fun _ => hargs) (fun h => nomatch harA ▸ h))
      · have hneApp : wnr.ar ≠ .symApp := fun he => hc ((harIff .symApp).mpr he)
        refine wp_peel_p_i64 hJsp3 fun _ hJsp4 => ?_; frecipe split1
        · have harP : wnr.ar = .pooled := (harIff .pooled).mp hc; have hPoolB := nr_pool_bounds hctx
            htidLt hwnr harP; have hpLD := hPoolB.1; have hpCases := hPoolB.2; clear hPoolB;
            frecipe fg; refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
          let sK : Nat := if wnr.op == dtUOp then 1 else 0; frecipe fg
          refine wp_join_same (ts := [i32]) (fun pr => pr.1.toNat = sK ∧ sK ≤ wnr.a1.toNat)
            (fun _ pr hsk => by
              rcases pr with ⟨skW, ⟨⟩⟩; rcases hsk with ⟨hskVal, hskLeA1⟩; frecipe dg
              exact wp_closed_pool_loop (cW := cW) (sp1 := sp1) hRd32 hctx htidLt hskVal hskLeA1
                hsp1Le h4cF hsL hmL hcont1 (nr_a0_eq hctx htidLt hwnr) (nr_a1_eq hctx htidLt hwnr)
                hpLD hret0 hJsp4 (fun i hlo hhi => by
                  rcases hpCases with ⟨hopU, _, ha13, hupdB⟩ | ⟨_, _, hgenB⟩
                  · have hsk1 : sK = 1 := by simp [sK, hopU]
                    have hlo1 : 1 ≤ i := hsk1 ▸ hlo; have hhi3 : i < 3 := ha13 ▸ hhi; rcases hupdB
                      (nALt (ha13 ▸ (by decide : 0 < 3)) hpLD) (nALt (ha13 ▸ (by decide : 1 < 3))
                      hpLD) (nALt (ha13 ▸ (by decide : 2 < 3)) hpLD) with ⟨_, hb1, hb2⟩
                    rcases nat_eq_or_succ hlo1 hhi3 with rfl | rfl
                    · exact Nat.lt_trans hb1 htidLt
                    · exact Nat.lt_trans hb2 htidLt
                  · exact Nat.lt_trans (hgenB i hhi (nALt hhi hpLD)) htidLt)
                (fun hpargs => by
                  rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnFa hnEx
                    (fun h => absurd h hneInl1) (fun h _ => absurd h hneInl2)
                    (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2)
                    (fun h => absurd h hneApp) (fun _ => hpargs)))
            (fun _ hJsk => by
              frecipe split1
              · have hopU : wnr.op = dtUOp := (hopIff _).mp hc
                have hsk1 : sK = 1 := by simp [sK, hopU]
                have ha13 : 1 ≤ wnr.a1.toNat := hpCases.elim (fun h => h.2.2.1 ▸ (by decide)) (fun h
                  => absurd hopU h.1); frecipe fg; exact hJsk (1#32, ()) ⟨hsk1.symm, hsk1 ▸ ha13⟩
              · have hnotU : wnr.op ≠ dtUOp := fun he => hc ((hopIff _).mpr he)
                have hsk0 : sK = 0 := by
                  simp [sK, Bool.eq_false_iff.mpr fun h => hnotU (beq_iff_eq.mp h)]
                frecipe fg; exact hJsk (0#32, ()) ⟨hsk0.symm, hsk0 ▸ Nat.zero_le _⟩)
        · have hnePool : wnr.ar ≠ .pooled := fun he => hc ((harIff .pooled).mpr he); frecipe fg
          exact hJsp4 (sp1, ()) mL ⟨hsp1Le, stk, hsL, hmL, closedContOk_replace_top hcont1
            (Nat.le_refl _) (fun _ _ => rfl) (fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1))
            (fun _ => by
              rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnFa hnEx
                (fun h => absurd h hneInl1) (fun h _ => absurd h hneInl2)
                (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2)
                (fun h => absurd h hneApp) (fun h => absurd h hnePool))⟩
/-! ## 2. `cpc_check_dt_quant` WP Proof (`cpcCheckDtQuantSpec`) -/
private theorem step_arg0_eq_of_bv {cert : List UInt8} {a0 q : UInt32} {w1 w2 : Nat} {v : BitVec 32}
    (ha0 : a0 = UInt32.ofNat (u32AtBytes cert w1)) (hw : w1 = w2) (heq : BitVec.ofNat 32 (u32AtBytes
    cert w2) = v) (hv : v.toNat = q.toNat) : a0 = q := by
  rw [ha0, hw]; apply UInt32.toNat_inj.mp; have h2 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at h2
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]; exact h2.trans hv
private theorem wp_rd_step_word {rs : List Ty} {Γ : Env} {Q' : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {cP stB : BitVec 64} {cert : List UInt8} {sWO w : Nat}
    {R : MP} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs} (hbase : aBase.val =
    stB) (hsB4 : stB = cP + BitVec.ofNat 64 (4 * sWO)) (hcF : cP.toNat + cert.length < 2 ^ 64)
    (hmCert : (bytes cP cert ⋆ R) m) (hbnd : 4 * (sWO + w) + 4 ≤ cert.length) (hword :
    aWord.val.toNat = w) (hk : wp Γ Q' X (k (BitVec.ofNat 32 (u32AtBytes cert (sWO + w)), ())) m) :
    wp Γ Q' X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  exact ⟨cP, cert, sWO, R, hbase.trans hsB4, hcF,
    by rwa [hword], hmCert, by rwa [hword]⟩
section DtDagPriv
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {iP iL cP cL wP wL stB : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort}
  {aY : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo}
  {ws : CpcWork} {F : MP}
private theorem wp_call_subst_iter (hSubst : Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec)
    {aWork aBase aTidx : Arg Val i64} {aQ aInst : Arg Val i32} {qN instN tidxN : Nat}
    {wqnr : NodeRec} {targs : List UInt32} {k : Tup Val [i64] → E64} (hctx : RDCtx iP cP in0 cert p
    rom c aS aY aN) (hwFit : wP.toNat + wL.toNat < 2 ^ 64) (hwlLe : (WL p c).totalBytes ≤ wL.toNat)
    (hstEq : ws.state = mkExpectedCpcState iP iL cP cL wP wL p c ws.state.cur_depth) (hsB : stB = cP
    + BitVec.ofNat 64 c.header.layout.stepOff) (hm : MemW iP cP wP wL in0 cert p c ws F m)
    (haW : aWork.val = wP) (haB : aBase.val = stB) (haQ : aQ.val.toNat = qN)
    (haI : aInst.val.toNat = instN) (haT : aTidx.val.toNat = tidxN) (hqL : qN < p.nodes.size +
    c.nodesX.size) (hiL : instN < p.nodes.size + c.nodesX.size) (hwq : dR p c qN = some wqnr)
    (har : wqnr.ar = .pooled) (hqop : wqnr.op = faOp ∨ wqnr.op = exOp) (hge : 2 ≤ wqnr.a1.toNat)
    (hbnd : 4 * (c.header.layout.stepOff / 4 + tidxN + (wqnr.a1.toNat - 1)) ≤ cert.length)
    (ht : targs = ((List.range (wqnr.a1.toNat - 1)).map fun j => UInt32.ofNat (u32AtBytes cert
      (c.header.layout.stepOff / 4 + tidxN + j)))) (hk : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64
      ∨ r = 1#64) → MemW iP cP wP wL in0 cert p c ws F m' → (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qN
      instN targs) → wp Γ Q X (k (r, ())) m') : wp Γ Q X (.call (as := [i64, i32, i32, i64, i64])
    (bs := [i64]) "cpc_check_subst_iter" (aWork, aQ, aInst, aBase, aTidx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haB]; apply hSubst
  refine ⟨iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aY, aN, ws, wqnr, targs, F, hctx, hwFit,
    hwlLe, hstEq, hsB, by rwa [haQ], by rwa [haI], by rwa [haQ], har, hqop, hge, by rwa [haT],
    by rwa [haT], hm, ?_⟩; rw [haQ, haI]; exact hk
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
private noncomputable def dtQuantDisjTailExpr (wP stB pos iP cP : Val i64) (qArg instArg naArg : Val
    i32) (wantOp : BitVec 32) : E64 := cA64 (.var pos) (.imm 4) fun p5 => cRd32 (.var stB) (.var
    p5.1) fun p6 => cj32 .ne (.var qArg) (.var p6.1) (.ret (.imm 0, ())) (cAddr (.var iP) (.var cP)
    (.var qArg) fun p8 => cLd32 (.var p8.1) 8 fun ld => .let_ ⟨.shl i32, (.imm 3, .imm 16, ())⟩ fun
    p10 => .let_ ⟨.or i32, (.imm wantOp, .var p10.1, ())⟩ fun p11 => cj32 .ne (.var ld) (.var p11.1)
    (.ret (.imm 0, ())) (cLd32 (.var p8.1) 4 fun ld => cj32 .ne (.var ld) (.var naArg) (.ret (.imm
    0, ())) (cA64 (.var pos) (.imm 5) fun p15 => .call (as := [i64, i32, i32, i64, i64]) (bs :=
    [i64]) "cpc_check_subst_iter" (.var wP, .var qArg, .var instArg, .var stB, .var p15.1, ()) fun p
    => .ret (.var p.1, ()))))
private theorem wp_dt_quant_disj_tail (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has
    "cpc_node_addr" cpcNodeAddrSpec) (hSubst : Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec)
    {pos : BitVec 64} {qArg instArg naArg : BitVec 32} {wantOp : NodeOp} {s : StepRec} {Rbuf : MP}
    {qTid iT : UInt32} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (hwFit : wP.toNat + wL.toNat <
    2 ^ 64) (hwlLe : (WL p c).totalBytes ≤ wL.toNat) (hstEq : ws.state = mkExpectedCpcState iP iL cP
    cL wP wL p c ws.state.cur_depth) (hsB : stB = cP + BitVec.ofNat 64 c.header.layout.stepOff)
    (hsB4 : stB = cP + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4))) (hcF : cP.toNat +
    cert.length < 2 ^ 64) (hnextEnd : 4 * (c.header.layout.stepOff / 4 + pos.toNat + 4 +
    s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length) (hnp0 : s.header.nPrem.toNat = 0)
    (hargSz : s.args.size = s.header.nArg.toNat) (hnaBv : naArg = s.header.nArg.toBitVec) (hnaGe2 :
    2 ≤ s.args.size) (hargAt : ∀ j (hj : j < s.args.size), s.args[j]'hj = UInt32.ofNat (u32AtBytes
    cert (c.header.layout.stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j))) (hqArg :
    qArg.toNat = qTid.toNat) (hinstArg : instArg.toNat = iT.toNat) (hqLt : qTid.toNat < p.nodes.size
    + c.nodesX.size) (hiL : iT.toNat < p.nodes.size + c.nodesX.size) (hwant : wantOp.toUInt16 =
    faOp ∨ wantOp.toUInt16 = exOp) (hm : MemW iP cP wP wL in0 cert p c ws F m) (hmBuf : DagAt iP cP
    in0 cert Rbuf m) (hmCert : (bytes cP cert ⋆ (bytes iP in0 ⋆ Rbuf)) m) (hret0 : Q (0#64, ()) m)
    (hcont : ∀ (wqnr : NodeRec) (targs : List UInt32) (r : BitVec 64) (m' : Mem 64), dR p c
    qTid.toNat = some wqnr → wqnr.ar = .pooled → wqnr.op = wantOp.toUInt16 → 2 ≤ wqnr.a1.toNat →
    s.args.toList = qTid :: targs → (r = 0#64 ∨ r = 1#64) → MemW iP cP wP wL in0 cert p c ws F m' →
    (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qTid.toNat iT.toNat targs) → Q (r, ()) m') : wp Γ Q X
    (dtQuantDisjTailExpr wP stB pos iP cP qArg instArg naArg (BitVec.ofNat 32
    wantOp.toUInt16.toNat)) m := by
  let sWO := c.header.layout.stepOff / 4; have hc64 : cert.length < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_add_left _ _) hcF; have harg0Lt : 0 < s.args.size := Nat.lt_of_lt_of_le (by decide)
    hnaGe2; have hrb4 : 4 * (sWO + (pos.toNat + 4)) + 4 ≤ cert.length := step_word_rd_bnd hnextEnd
    (by rw [hnp0, Nat.add_zero, ← hargSz]; exact Nat.add_le_add_left (Nat.le_trans (by decide)
      hnaGe2) 4); have hpos4 := bv64_add_const_toNat (x := pos) (c := 4) (step_word_pos_lt64
    (Nat.le_trans (Nat.le_add_right _ 4) hrb4) hc64); dsimp only [dtQuantDisjTailExpr, cj32, cA64,
    cLd32, cRd32, cAddr]; frecipe fg; refine wp_rd_step_word hRd32 rfl hsB4 hcF hmCert (w :=
    pos.toNat + 4) hrb4 hpos4 ?_; frecipe guard_f hret0; have harg0EqQ : s.args[0]'harg0Lt = qTid :=
    step_arg0_eq_of_bv (hargAt 0 harg0Lt) (by rw [hnp0, Nat.add_zero, Nat.add_zero, Nat.add_assoc
      sWO pos.toNat 4]) hc.symm hqArg; frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl
    rfl hqLt hqArg fun wqnr _ hwqnr hmQnr => ?_; have ha1E := nr_a1_eq hctx hqLt hwqnr; have
    hqExact := (nr_op_ar_decode hctx hqLt hwqnr).1; frecipe ld_nr hmQnr; frecipe guard_f hret0
  have hwantEq : (BitVec.ofNat 32 wantOp.toUInt16.toNat ||| (3#32 <<< (16 : Val i32))) =
      BitVec.ofNat 32 (wantOp.toUInt16.toNat + ArityCode.pooled.toUInt16.toNat * 65536) := by
    rcases hwant with h | h <;> rw [h] <;> decide
  have hqWant : wqnr.ar = .pooled ∧ wqnr.op = wantOp.toUInt16 :=
    (hqExact wantOp.toUInt16 .pooled).mp
    (hc.trans hwantEq); frecipe ld_nr hmQnr; frecipe guard_f hret0
  have hqa1Sz : wqnr.a1.toNat = s.args.size := by
    have h1 := congrArg BitVec.toNat hc
    rw [ha1E, hnaBv, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1; exact h1
  have hqGe2 : 2 ≤ wqnr.a1.toNat := hqa1Sz ▸ hnaGe2
  have htb5 : 4 * (sWO + (pos.toNat + 5) + (wqnr.a1.toNat - 1)) ≤ cert.length :=
    step_word_targs_bnd hnextEnd (by
      rw [hnp0, Nat.add_zero, ← hargSz, ← hqa1Sz, Nat.add_assoc 4 1 (wqnr.a1.toNat - 1),
        Nat.add_sub_of_le (Nat.le_trans (by decide) hqGe2)]; exact Nat.le_refl _)
  have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (step_word_pos_lt64 (Nat.le_trans
    (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) htb5) hc64); let targs := (List.range
    (wqnr.a1.toNat - 1)).map fun k => UInt32.ofNat (u32AtBytes cert (sWO + (pos.toNat + 5) + k))
  have hargsCons : s.args.toList = qTid :: targs := by
    rw [← harg0EqQ]; exact cpc_step_args_eq_cons_map_u32 (baseWord := sWO + (pos.toNat + 4))
      (by rw [← hqa1Sz, Nat.sub_add_cancel (Nat.le_trans (by decide) hqGe2)])
      (fun j hj => by rw [hargAt j hj, hnp0, Nat.add_zero, Nat.add_assoc sWO pos.toNat 4])
  frecipe fg; refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hsB hm rfl rfl hqArg hinstArg
    hpos5 hqLt hiL hwqnr hqWant.1 (hqWant.2 ▸ hwant) hqGe2 htb5 rfl fun r m' hr01 hm' hrOk => ?_
  frecipe fg; exact hcont wqnr targs r m' hwqnr hqWant.1 hqWant.2 hqGe2 hargsCons hr01 hm' hrOk
private noncomputable def dtQuantDisjPreExpr (iP cP : Val i64) (concl np na : Val i32) (k : Val i32
    → Val i32 → E64) : E64 := cj32 .ne (.var np) (.imm 0) (.ret (.imm 0, ())) (cj32 .ult (.var na)
    (.imm 2) (.ret (.imm 0, ())) (.call (as := [i64, i64, i32, i32]) (bs := [i64])
    "cpc_bin_children" (.var iP, .var cP, .var concl, .imm 10, ()) fun p0 => cj64 .eq (.var p0.1)
    (.imm 0xFFFFFFFFFFFFFFFF) (.ret (.imm 0, ())) (.let_ ⟨.trunc 64 32, (.var p0.1, ())⟩ fun p1 =>
    .let_ ⟨.lshr i64, (.var p0.1, .imm 32, ())⟩ fun p2 => .let_ ⟨.trunc 64 32, (.var p2.1, ())⟩ fun
    p3 => .call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not" (.var iP, .var cP, .var p1.1,
    ()) fun p4 => cj32 .eq (.var p4.1) (.imm 0xFFFFFFFF) (.ret (.imm 0, ())) (k p4.1 p3.1))))
private theorem wp_dt_quant_disj_pre (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) (hUnwrap :
    Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec) {conclW npW naW : BitVec 32} {s : StepRec} {Rbuf : MP}
    {k : Val i32 → Val i32 → E64} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (hconclLt :
    s.header.concl.toNat < p.nodes.size + c.nodesX.size) (hconclBv : conclW =
    s.header.concl.toBitVec) (hnpBv : npW = s.header.nPrem.toBitVec) (hnaBv : naW =
    s.header.nArg.toBitVec) (hargSz : s.args.size = s.header.nArg.toNat) (hmBuf : (bytes iP in0 ⋆
    bytes cP cert ⋆ Rbuf) m) (hret0 : Q (0#64, ()) m) (hk : s.header.nPrem.toNat = 0 → 2 ≤
    s.args.size → ∀ (l0 l1 uTid : UInt32) (hiW : BitVec 32), dagBinChildren? ⟨p, c⟩
    s.header.concl.toNat NodeOp.or.toUInt16 = some (l0, l1) → dagUnwrapNot? ⟨p, c⟩ l0.toNat = some
    uTid → uTid ≠ noneId → hiW = l1.toBitVec → l1.toNat < p.nodes.size + c.nodesX.size → uTid.toNat
    < p.nodes.size + c.nodesX.size → wp Γ Q X (k uTid.toBitVec hiW) m) : wp Γ Q X
    (dtQuantDisjPreExpr iP cP conclW npW naW k) m := by
  dsimp only [dtQuantDisjPreExpr, cj32, cj64]; frecipe guard_f hret0; have hnp0 :
    s.header.nPrem.toNat = 0 := (UInt32.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat
    (hnpBv.symm.trans hc)); frecipe guard_f hret0; have hnaGe2 : 2 ≤ s.args.size := Nat.le_of_not_lt
    (by have h1 : ¬ naW.toNat < 2 := hc; rwa [hnaBv, UInt32.toNat_toBitVec, ← hargSz] at h1);
    frecipe fg; refine wp_call_bin_children_or_ctx hBin hctx hmBuf rfl rfl hconclLt
    (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) rfl fun l01W hl01Ok => ?_
  frecipe guard_f hret0; rcases hl01Ok hc with ⟨l0, l1, hbinOr, hlo0, hhi1, hl0Lt, hl1Lt⟩
  frecipe fg; refine wp_call_unwrap_not_ctx hUnwrap hctx hmBuf rfl rfl hl0Lt
    (by dsimp [Arg.val]; rw [hlo0, UInt32.toNat_toBitVec]) fun uW _ huOk => ?_
  frecipe guard_f hret0; rcases huOk hc with ⟨uTid, huUnw, huNe, huBv, huLt⟩; subst huBv
  exact hk hnp0 hnaGe2 l0 l1 uTid _ hbinOr huUnw huNe hhi1 hl1Lt huLt
end DtDagPriv
private noncomputable def dtQHeadExpr (w sb pos : Val i64) (kInst1 : Val i64 → Val i64 → Val i32 →
    Val i32 → E64) (kInst0 : Val i64 → Val i64 → Val i32 → Val i32 → Val i32 → Expr Val Cont [i64])
    (kSkol : Val i64 → Val i64 → Tup Val [i32] → Val i32 → Val i32 → Val i32 → Expr Val Cont [i64])
    : E64 := .load i64 (.var w) fun ld => cLd64 (.var w) 16 fun ld1 => .let_ ⟨.shl i64, (.var pos,
    .imm 2, ())⟩ fun p => cA64 (.var sb) (.var p.1) fun p => .load i32 (.var p.1) fun ld2 => .let_
    ⟨.and i32, (.var ld2, .imm 65535, ())⟩ fun p1 => cLd32 (.var p.1) 4 fun ld3 => cLd32 (.var p.1)
    8 fun ld4 => cLd32 (.var p.1) 12 fun ld5 => .group (sig := [[]]) (fun _ => .cons (fun _ => .call
    (as := [i64, i64, i32]) (bs := [i64]) "cpc_check_dt_split" (.var ld, .var ld1, .var ld3, ()) fun
    p => .ret (.var p.1, ())) .nil) fun Js => cj32 .eq (.var p1.1) (.imm 208) (.jump Js.1 ()) (cj32
    .eq (.var p1.1) (.imm 215) (.jump Js.1 ()) (.group (sig := [[]]) (fun _ => .cons (fun _ => .call
    (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_check_dt_core" (.var ld, .var ld1, .var p1.1,
    .var ld3, ()) fun p => .ret (.var p.1, ())) .nil) fun Js => cj32 .eq (.var p1.1) (.imm 210)
    (.jump Js.1 ()) (cj32 .eq (.var p1.1) (.imm 209) (.jump Js.1 ()) (cj32 .eq (.var p1.1) (.imm
    211) (.jump Js.1 ()) (cj32 .eq (.var p1.1) (.imm 212) (.jump Js.1 ()) (cj32 .eq (.var p1.1)
    (.imm 216) (.jump Js.1 ()) (cj32 .eq (.var p1.1) (.imm 214) (.call (as := [i64, i64, i64, i32])
    (bs := [i64]) "cpc_check_dt_cycle" (.var w, .var sb, .var pos, .var ld3, ()) fun p => .ret (.var
    p.1, ())) (cj32 .eq (.var p1.1) (.imm 192) (cj32 .eq (.var ld4) (.imm 1) (kInst1 ld ld1 ld3 ld5)
    (kInst0 ld ld1 ld3 ld4 ld5)) (kSkol ld ld1 p1 ld3 ld4 ld5)))))))))
public theorem cpc_check_dt_quant_wp (Γ : Env) (hSplit : Γ.Has "cpc_check_dt_split"
    cpcCheckDtSplitSpec) (hCore : Γ.Has "cpc_check_dt_core" cpcCheckDtCoreSpec) (hCycle : Γ.Has
    "cpc_check_dt_cycle" cpcCheckDtCycleSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSubst : Γ.Has "cpc_check_subst_iter"
    cpcCheckSubstIterSpec) (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) : ∀ xs m Q X, cpcCheckDtQuantSpec xs m Q X → Func.wp Γ
    cpc_check_dt_quant_body xs m Q X := by
  rintro ⟨wP, stB, pos, ⟨⟩⟩ m Q X ⟨iP, iL, cP, cL, wL, in0, cert,
    p, rom, c, aS, aY, aN, stepIdx, ws, s, premTerms, F, hSp⟩
  have hsB := hSp.1; have hactOrig := hSp.2.1; have hm := hSp.2.2.1; have hQ := hSp.2.2.2; clear
    hSp; have hret0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide));
    have hactCopy := hactOrig; have hu := (rawStepRuleActiveCtx_unpack hactOrig).2; have hcF :=
    hu.1; have hu := hu.2.2.2.2.2.2; have hstIn0 := hu.1; have hu := hu.2; have hstCert := hu.1;
    have hu := hu.2.2; have hstFactOff := hu.1; have hu := hu.2.2.2; have hstepLeFact := hu.1; have
    hu := hu.2; have hstepMod4 := hu.1; have hu := hu.2; have hshEnd := hu.1; have hu := hu.2; have
    hnextEnd := hu.1; have hu := hu.2; have hhdrMatch := hu.1; have hu := hu.2; have hpremSz :=
    hu.1; have hu := hu.2; have hargSz := hu.1; have hu := hu.2; have hpremAt := hu.1; have hargAt
    := hu.2; clear hu; have hctx := hactOrig.1; have ha := hactOrig.2; have hwFit := ha.1; have ha
    := ha.2; have hwlLe := ha.1; have ha := ha.2; have hstEq := ha.1; have ha := ha.2.2.2.2; have
    hfactBnd := ha.1; have ha := ha.2.2.2.2.2; have hconclLtH := ha.1; have hresPrems := ha.2; clear
    ha hactOrig; have ⟨hpnEq, hcnEq⟩ := rawDagCtx_nNodes_eq hctx
  have hnodEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = p.nodes.size + c.nodesX.size :=
    by rw [hpnEq, hcnEq]
  have hconclLt := hnodEq ▸ hconclLtH; have hc64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcF;
    let wl := WL p c; let stepOff := c.header.layout.stepOff; let sWO := stepOff / 4; let sh :=
    stepHdrAt cert (stepOff + 4 * pos.toNat); let opcW := sh.opc_flags &&& 0xFFFF#32; have hopcP :=
    cpc_stepHdr_opc_props hhdrMatch; have hconclBv := hopcP.1; have hopcP := hopcP.2; have hnpBv :=
    hopcP.1; have hopcP := hopcP.2; have hnaBv := hopcP.1; have hopcP := hopcP.2.2; have hopcLt16 :=
    hopcP.1; have hopcEq := hopcP.2.1; have hopcIff := hopcP.2.2; clear hopcP
  have hsB4 : stB = cP + BitVec.ofNat 64 (4 * sWO) := by rw [hsB, nat_mul4_div4 hstepMod4]
  let Rbuf : MP := CpcWork.At wP wl (wL.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : DagAt iP cP in0 cert Rbuf m := memW_to_dag hm; have hmCert : (bytes cP cert ⋆ (bytes
    iP in0 ⋆ Rbuf)) m := dag_to_cert hmBuf; have hmSh := bytes_focus_stepHdr (off := stepOff + 4 *
    pos.toNat) hshEnd (Nat.le_of_lt hc64) hmCert; rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  rcases cpcWork_focus_fact hm with ⟨_, hmFact⟩
  have hshAddr : stB + (pos <<< (2 : BitVec 64)) = cP + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) :=
    by have h4p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans
      (Nat.le_add_right _ 16) hshEnd)) hc64; rw [hsB, show pos <<< (2 : BitVec 64) = pos <<< 2#64
      from rfl, bv64_shl2_eq h4p, ptr_add_ofNat_assoc]
  unfold Func.wp cpc_check_dt_quant_body; refine wp_let_tail3 (f := dtQHeadExpr wP stB pos) fun
    kInst1 kInst0 kSkol hkInst1 hkInst0 hkSkol => ?_; dsimp only [dtQHeadExpr, cj32, cA64, cLd64,
    cLd32]; refine wp_st_ld_0 hmSt hstIn0 (wp_st_ld_u64 16 hmSt (by decide) ws.state.slice_cert_ptr
    hstCert (wp_ld_stepHdr4 hmSh hshAddr ?_)); frecipe fg
  refine wp_join0_same (s.header.opc = StepOp.dtSplit.toUInt16 ∨ s.header.opc =
    StepOp.dtTesterSplit.toUInt16) (fun _ hsplitOpc => by
      frecipe dg; frecipe fg; apply wp_call_of_spec; dsimp only [vals]; apply hSplit; refine ⟨in0,
        cert, p, rom, c, aS, aY, aN, Rbuf, hctx, by rw [hconclBv]; exact hconclLt, hmBuf, fun r hr01
        hrOk => ?_⟩; frecipe fg; exact hQ r m hr01 hm fun h1 => Or.inl ⟨hsplitOpc, by
          rw [hconclBv] at hrOk; exact hrOk h1⟩) (fun _ hJsplit => ?_)
  frecipe jnz_or hJsplit (Or.inl ((hopcIff _).mp hc))
  frecipe jnz_or hJsplit (Or.inr ((hopcIff _).mp hc)); frecipe fg
  refine wp_join0_same (s.header.opc = StepOp.dtClash.toUInt16 ∨ s.header.opc =
    StepOp.dtInjective.toUInt16 ∨ s.header.opc = StepOp.dtCollapseSelector.toUInt16 ∨ s.header.opc =
    StepOp.dtCollapseTester.toUInt16 ∨ s.header.opc = StepOp.dtConsEq.toUInt16) (fun _ hcoreOpc =>
      by
        frecipe dg; frecipe fg; apply wp_call_of_spec; dsimp only [vals]; apply hCore
        refine ⟨in0, cert, p, rom, c, aS, aY, aN, Rbuf, hctx, by rw [hconclBv]; exact hconclLt,
          hopcLt16, hmBuf, fun r hr01 hrOk => ?_⟩; frecipe fg
        exact hQ r m hr01 hm fun h1 => Or.inr (Or.inl ⟨hcoreOpc, by
          have h1' := hrOk h1; change DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opcW.toNat) sh.concl.toNat
            at h1'; rwa [hopcEq, hconclBv, UInt32.toNat_toBitVec] at h1'⟩)) (fun _ hJcore => ?_)
  refine wp_jnz_or5 (fun hc => hJcore (Or.inl ((hopcIff _).mp hc))) (fun hc => hJcore (Or.inr
    (Or.inl ((hopcIff _).mp hc)))) (fun hc => hJcore (Or.inr (Or.inr (Or.inl ((hopcIff _).mp hc)))))
    (fun hc => hJcore (Or.inr (Or.inr (Or.inr (Or.inl ((hopcIff _).mp hc)))))) (fun hc => hJcore
    (Or.inr (Or.inr (Or.inr (Or.inr ((hopcIff _).mp hc)))))) fun _ _ _ _ _ => ?_; frecipe split1
  · have hcycOpc : s.header.opc = StepOp.dtCycle.toUInt16 := (hopcIff _).mp hc; frecipe fg; apply
      wp_call_of_spec; dsimp only [vals]; apply hCycle; refine ⟨iP, iL, cP, cL, wL, in0, cert, p,
      rom, c, aS, aY, aN, stepIdx, ws, s, premTerms, F, hsB, hconclBv, hactCopy, hm, fun r hr01 hrOk
      => ?_⟩
    frecipe fg; exact hQ r m hr01 hm fun h1 =>
      Or.inr (Or.inr (Or.inl ⟨hcycOpc, by rw [hconclBv] at hrOk; exact hrOk h1⟩))
  frecipe split1
  · have hinstOpc : s.header.opc = StepOp.instantiate.toUInt16 := (hopcIff _).mp hc; frecipe split1
    · rw [← hkInst1]; clear hkInst1 hkInst0 hkSkol; dsimp only; have hnp1 : s.header.nPrem.toNat = 1
        := (UInt32.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hnpBv.symm.trans hc)); have
        hpremSz1 := hpremSz.trans hnp1; have hp0Lt : 0 < s.prems.size := hpremSz1 ▸ (by decide)
      rcases rawResolvePrems?_one_of_active hpremSz1 hstepLeFact hfactBnd hresPrems with
        ⟨hpf0Lt, _, hqLtTot, hpremsEq⟩; have hqLt := hnodEq ▸ hqLtTot
      refine wp_st_ld_u64 48 hmSt (by decide) ws.state.slice_fact_off hstFactOff ?_
      have hrb4 := step_word_rd_bnd hnextEnd (by rw [hnp1]; exact Nat.le_add_right 5 _); have hpos4
        := bv64_add_const_toNat (x := pos) (c := 4) (step_word_pos_lt64 (Nat.le_trans
        (Nat.le_add_right _ 4) hrb4) hc64); frecipe fg; refine wp_rd_step_word hRd32 rfl hsB4 hcF
        hmCert (w := pos.toNat + 4) hrb4 hpos4 ?_
      have hprem0Bv : BitVec.ofNat 32 (u32AtBytes cert (sWO + (pos.toNat + 4))) =
          (s.prems[0]'hp0Lt).toBitVec := by
        have hp0 := hpremAt 0 hp0Lt; rw [Nat.add_zero, Nat.add_assoc sWO pos.toNat 4] at hp0
        rw [hp0]; exact BitVec.eq_of_toNat_eq
          (by rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat'])
      rw [hprem0Bv]; frecipe fg; have hpf0Mul4 : 4 * (s.prems[0]'hp0Lt).toNat < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (s.prems[0]'hp0Lt).toBitVec.isLt (by decide))
        (by decide); refine wp_load_array32 hmFact (i := (s.prems[0]'hp0Lt).toNat) (congrArg ((wP +
        BitVec.ofNat 64 wl.factOff) + ·) ((cpc_bv64_mul4_eq_ofNat
        (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]; exact hpf0Mul4)).trans
        (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]))) hpf0Lt ?_; let qW :=
        ws.fact[(s.prems[0]'hp0Lt).toNat]'hpf0Lt; frecipe fg; refine wp_call_node_addr_ctx hAddr
        hctx hmBuf rfl rfl hqLt rfl fun wqnr _ hwqnr hmQnr => ?_; have ha1E := nr_a1_eq hctx hqLt
        hwqnr; have hqExact := (nr_op_ar_decode hctx hqLt hwqnr).1; frecipe ld_nr hmQnr
      frecipe guard_f hret0; have hqForall := (hqExact faOp .pooled).mp hc; frecipe ld_nr hmQnr
      frecipe guard_f hret0; have hqGe2 : 2 ≤ wqnr.a1.toNat := Nat.le_of_not_lt (by
        have h1 : ¬ (rNR in0 cert qW.toNat).a1.toNat < 2 := hc
        rwa [ha1E, UInt32.toNat_toBitVec] at h1)
      frecipe ld_nr hmQnr; have hnvNat := u32Sub1 ha1E (Nat.le_trans (by decide) hqGe2)
      frecipe split1
      · have hnaEqNv : s.args.size = wqnr.a1.toNat - 1 := by
          have h1 := congrArg BitVec.toNat hc
          rwa [hnaBv, UInt32.toNat_toBitVec, ← hargSz, hnvNat] at h1
        have htb5 := step_word_targs_bnd hnextEnd
          (by rw [hnp1, ← hargSz, hnaEqNv]; exact Nat.le_refl _)
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (step_word_pos_lt64 (Nat.le_trans
          (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) htb5) hc64); frecipe fg
        refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hsB hm rfl rfl rfl
          (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos5 hqLt hconclLt hwqnr
          hqForall.1 (Or.inl hqForall.2) hqGe2 htb5 (cpc_step_args_eq_map_u32 hnaEqNv fun j hj => by
          rw [hargAt j hj, hnp1, Nat.add_assoc sWO pos.toNat 5]) fun r m' h01 hm' hOk => ?_
        frecipe fg; exact hQ r m' h01 hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc,
          Or.inl ⟨UInt32.ofBitVec qW, wqnr, s.args.toList, hpremsEq, hwqnr, hqForall.1, hqForall.2,
          hqGe2, Or.inl rfl, hOk h1⟩⟩)))
      · frecipe ld_nr hmQnr; frecipe guard_t hret0
        have hnaEqA1 : s.args.size = wqnr.a1.toNat := by
          have h1 := congrArg BitVec.toNat hc
          rwa [hnaBv, ha1E, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1
        have harg0Lt : 0 < s.args.size := hnaEqA1 ▸ Nat.lt_of_lt_of_le (by decide) hqGe2
        have hrb5 := step_word_rd_bnd hnextEnd (by
          rw [hnp1, ← hargSz, hnaEqA1]; exact Nat.add_le_add_left (Nat.le_trans (by decide) hqGe2)
            5)
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (step_word_pos_lt64 (Nat.le_trans
          (Nat.le_add_right _ 4) hrb5) hc64); frecipe fg; refine wp_rd_step_word hRd32 rfl hsB4 hcF
          hmCert (w := pos.toNat + 5) hrb5 hpos5 ?_; frecipe guard_t hret0; have harg0EqQ :=
          step_arg0_eq_of_bv (hargAt 0 harg0Lt) (by rw [hnp1, Nat.add_zero, Nat.add_assoc sWO
          pos.toNat 5]) hc UInt32.toNat_ofBitVec.symm
        have htb6 := step_word_targs_bnd hnextEnd (by
          rw [hnp1, ← hargSz, hnaEqA1, Nat.add_assoc 5 1 (wqnr.a1.toNat - 1),
            Nat.add_sub_of_le (Nat.le_trans (by decide) hqGe2)]; exact Nat.le_refl _)
        have hpos6 := bv64_add_const_toNat (x := pos) (c := 6) (step_word_pos_lt64 (Nat.le_trans
          (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) htb6) hc64); let targs := (List.range
          (wqnr.a1.toNat - 1)).map fun k => UInt32.ofNat (u32AtBytes cert (sWO + (pos.toNat + 6) +
          k)); have hargsCons : s.args.toList = UInt32.ofBitVec qW :: targs := harg0EqQ ▸
          cpc_step_args_eq_cons_map_u32 (baseWord := sWO + (pos.toNat + 5)) (by rw [hnaEqA1,
            Nat.sub_add_cancel (Nat.le_trans (by decide) hqGe2)]) (fun j hj => by rw [hargAt j hj,
            hnp1, Nat.add_assoc sWO pos.toNat 5]); frecipe fg
        refine wp_call_subst_iter hSubst hctx hwFit hwlLe hstEq hsB hm rfl rfl rfl
          (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos6 hqLt hconclLt hwqnr
          hqForall.1 (Or.inl hqForall.2) hqGe2 htb6 rfl fun r m' hr01 hm' hrOk => ?_
        frecipe fg; exact hQ r m' hr01 hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc,
          Or.inl ⟨UInt32.ofBitVec qW, wqnr, targs, hpremsEq, hwqnr, hqForall.1, hqForall.2, hqGe2,
          Or.inr hargsCons, hrOk h1⟩⟩)))
    · rw [← hkInst0]; clear hkInst1 hkInst0 hkSkol; dsimp only; exact wp_dt_quant_disj_pre (k := fun
        u hi => dtQuantDisjTailExpr wP stB pos iP cP u hi sh.n_arg (BitVec.ofNat 32 faOp.toNat))
        hBin hUnwrap hctx hconclLt hconclBv hnpBv hnaBv hargSz hmBuf hret0 fun hnp0 hnaGe2 l0 l1
        qTid _ hbinOr hqUnw hqNe hhi1 hl1Lt hqLt => wp_dt_quant_disj_tail (wantOp := .forallOp)
        hRd32 hAddr hSubst hctx hwFit hwlLe hstEq hsB hsB4 hcF hnextEnd hnp0 hargSz hnaBv hnaGe2
        hargAt (UInt32.toNat_toBitVec qTid) ((congrArg BitVec.toNat hhi1).trans
        (UInt32.toNat_toBitVec l1)) hqLt hl1Lt (Or.inl rfl) hm hmBuf hmCert hret0 fun wqnr targs r
        m' hwqnr har hop hqGe2 hargsCons hr01 hm' hrOk => hQ r m' hr01 hm' fun h1 => Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hinstOpc, Or.inr ⟨rawResolvePrems?_zero_of_size (hpremSz.trans hnp0)
        hresPrems, l0, l1, qTid, wqnr, targs, hbinOr, hqUnw, hqNe, hwqnr, har, hop, hqGe2,
        hargsCons, hrOk h1⟩⟩)))
  · rw [← hkSkol]; clear hkInst1 hkInst0 hkSkol; dsimp only
    frecipe fg; refine wp_join0_same (s.header.opc = StepOp.skolemize.toUInt16 ∨ s.header.opc =
      StepOp.skolemIntro.toUInt16) (fun _ hskOpc => ?_) (fun _ hJsk => by
        frecipe jnz_or hJsk (Or.inl ((hopcIff _).mp hc))
        frecipe jnz_or hJsk (Or.inr ((hopcIff _).mp hc)); frecipe fg; exact hret0)
    frecipe dg; exact wp_dt_quant_disj_pre (k := fun u hi => dtQuantDisjTailExpr wP stB pos iP cP hi
      u sh.n_arg (BitVec.ofNat 32 exOp.toNat)) hBin hUnwrap hctx hconclLt hconclBv hnpBv hnaBv
      hargSz hmBuf hret0 fun hnp0 hnaGe2 l0 qTid iT _ hbinOr hinstU hinstNe hhi1 hqLt hiL =>
      wp_dt_quant_disj_tail (wantOp := .existsOp) hRd32 hAddr hSubst hctx hwFit hwlLe hstEq hsB hsB4
      hcF hnextEnd hnp0 hargSz hnaBv hnaGe2 hargAt ((congrArg BitVec.toNat hhi1).trans
      (UInt32.toNat_toBitVec qTid)) (UInt32.toNat_toBitVec iT) hqLt hiL (Or.inr rfl) hm hmBuf
      hmCert hret0 fun wqnr targs r m' hwqnr har hop hqGe2 hargsCons hr01 hm' hrOk => hQ r m' hr01
      hm' fun h1 => Or.inr (Or.inr (Or.inr (Or.inr ⟨hskOpc, rawResolvePrems?_zero_of_size
      (hpremSz.trans hnp0) hresPrems, l0, qTid, iT, wqnr, targs, hbinOr, hinstU, hinstNe, hwqnr,
      har, hop, hqGe2, hargsCons, hrOk h1⟩)))
/-! ## 3. `cpc_check_subst_iter` WP Proof (`cpcCheckSubstIterSpec` & `SubstContOk`) -/
private theorem stk_even_addr (base s : BitVec 64) (hs : 8 * s.toNat < 2 ^ 64) : base + ((s <<< (1 :
    Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat)) := by
  have h2 := cpc_bv64_shl1_toNat (s := s) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right s.toNat
    (by decide : 2 ≤ 8)) hs)
  rw [cpc_bv64_mul4_eq_ofNat (by rw [h2, ← Nat.mul_assoc]; exact hs), h2]
private theorem stk_odd_addr (base s : BitVec 64) (hs : 8 * s.toNat + 4 < 2 ^ 64) : base + (((s <<<
    (1 : Val i64)) + (1 : Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat +
    1)) := by
  have h8 : 8 * s.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) hs; have h2 :=
    cpc_bv64_shl1_toNat (s := s) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right s.toNat (by decide : 2 ≤
    8)) h8); have h21 : ((s <<< (1 : Val i64)) + (1 : Val i64)).toNat = 2 * s.toNat + 1 := by
    rw [bv64_add1_val_toNat (by rw [h2]; exact Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.mul_le_mul_right s.toNat (by decide : 2 ≤ 8)) (by decide : 1 ≤ 4)) hs), h2]
  rw [cpc_bv64_mul4_eq_ofNat (by rw [h21, Nat.mul_add, ← Nat.mul_assoc]; exact hs), h21]
private theorem wp_call_rd_targ_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cP stB : BitVec 64} {cert : List UInt8} {sWO tN nv i : Nat} {targs : List UInt32} {R : MP}
    {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs} (hRd32 : Γ.Has "cpc_rd_u32"
    cpcRdU32Spec) (hbase : aBase.val = stB) (hstep4 : stB = cP + BitVec.ofNat 64 (4 * sWO)) (hfit :
    cP.toNat + cert.length < 2 ^ 64) (hbnd : 4 * (sWO + tN + nv) ≤ cert.length) (htargs : targs =
    ((List.range nv).map fun j => UInt32.ofNat (u32AtBytes cert (sWO + tN + j)))) (hi : i < nv)
    (hword : aWord.val.toNat = tN + i) (hm : (bytes cP cert ⋆ R) m)
    (hk : wp Γ Q X (k ((targs.getD i 0).toBitVec, ())) m) : wp Γ Q X (.call (as := [i64, i64])
    (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  have h1 : 4 * (sWO + aWord.val.toNat) + 4 ≤ cert.length := by
    rw [hword, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hi _)) hbnd
  refine ⟨cP, cert, sWO, R, hbase.trans hstep4, hfit, h1, hm, ?_⟩
  have hgd : (targs.getD i 0).toBitVec = BitVec.ofNat 32 (u32AtBytes cert (sWO + (tN + i))) := by
    subst htargs; have hiL : i < ((List.range nv).map fun j => UInt32.ofNat (u32AtBytes cert (sWO +
      tN + j))).length := by simp [hi]
    rw [list_getD_eq_getElem _ 0 hiL, List.getElem_map, List.getElem_range]
    exact BitVec.eq_of_toNat_eq
      (by rw [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat, Nat.add_assoc])
  rwa [hword, ← hgd]
private theorem targs_add_toNat {sWO nv cL : Nat} {tI : BitVec 64} {kW : BitVec 32} (hc64 : cL < 2 ^
    64) (htB : 4 * (sWO + tI.toNat + nv) ≤ cL) (hkLt : kW.toNat < nv) : (tI + BitVec.setWidth 64
    kW).toNat = tI.toNat + kW.toNat := by
  have hlt : tI.toNat + kW.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt tI.toNat)
    (Nat.le_trans (Nat.le_add_left _ sWO) (Nat.le_trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 4)) (Nat.le_trans (by rw [← Nat.add_assoc]; exact htB) (Nat.le_of_lt hc64))))
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; exact hlt), bv32_setWidth64_toNat]
private theorem wp_rd_targ_zext {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} {cP
    stB tidx : BitVec 64} {cert : List UInt8} {sWO nv : Nat} {idxV : BitVec 32} {targs : List
    UInt32} {R : MP} {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs} (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hbase : aBase.val = stB) (hstep4 : stB = cP + BitVec.ofNat 64 (4 *
    sWO)) (hfit : cP.toNat + cert.length < 2 ^ 64) (hbnd : 4 * (sWO + tidx.toNat + nv) ≤
    cert.length) (htargs : targs = ((List.range nv).map fun j => UInt32.ofNat (u32AtBytes cert (sWO
    + tidx.toNat + j)))) (hi : idxV.toNat < nv) (hm : (bytes cP cert ⋆ R) m) (hk : wp Γ Q X (k
    ((targs.getD idxV.toNat 0).toBitVec, ())) m) : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idxV, ())⟩
    fun p1 => .let_ ⟨.add i64, (.var tidx, .var p1.1, ())⟩ fun p2 => .call (as := [i64, i64]) (bs :=
    [i32]) "cpc_rd_u32" (aBase, .var p2.1, ()) k) m := by
  have hc64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit; c0_hfast_nogrp_nobound
  exact wp_call_rd_targ_at hRd32 hbase hstep4 hfit hbnd htargs hi
    (targs_add_toNat hc64 hbnd hi) hm hk
private theorem rawNodeSpack_inj_of_sortInj {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aY : Array (SymKind × FunSig)} {aN : Array
    ValidNodeInfo} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (hsortInj : ∀ i j (hi : i <
    aS.size) (hj : j < aS.size), rawSortPack in0 cert p.sorts.size i = rawSortPack in0 cert
    p.sorts.size j → ((rawSortPack in0 cert p.sorts.size i >>> 32) = 4#64 → i = j) → aS[i]'hi =
    aS[j]'hj) {w u : Nat} (hw : w < p.nodes.size + c.nodesX.size) (hu : u < p.nodes.size +
    c.nodesX.size) (hsp : rawNodeSpack in0 cert w = rawNodeSpack in0 cert u) (harr : (rawNodeSpack
    in0 cert w >>> 32) = 4#64 → (rNR in0 cert w).sort_id.toNat = (rNR in0 cert u).sort_id.toNat) :
    (⟨p, c⟩ : DagView).nodeSortExt w = (⟨p, c⟩ : DagView).nodeSortExt u := by
  have hi := (rawDagCtx_inv hctx).2.2; have hpHdr := hi.1; have hi := hi.2; have hcHdr := hi.1; have
    hi := hi.2; have hsP := hi.1; have hi := hi.2.2.2.2.2.2; have hsC := hi.1; have hi :=
    hi.2.2.2.2.2.2; have haSortsEq := hi.1; have hi := hi.2.2; have haSortsSz := hi.1; have hi :=
    hi.2.2; have haNodesSz := hi.1; have hnodePack := hi.2.2; clear hi
  have hsbEq : rawSortBound true in0 cert = aS.size := by
    unfold rawSortBound; rw [ite_eq_left rfl, ← hpHdr, ← hcHdr, ← hsP, ← hsC, haSortsSz]; rfl
  have hnsAt : ∀ nid (hn : nid < p.nodes.size + c.nodesX.size), ∃ hsid : (rNR in0 cert
      nid).sort_id.toNat < aS.size, (⟨p, c⟩ : DagView).nodeSortExt nid =
      aS[(rNR in0 cert nid).sort_id.toNat]'hsid := fun nid hn => by
    rcases cpc_rawDagCtx_node_lookup hctx hn with ⟨_, hnidD, nr, hnr⟩
    have hsidEq : (rNR in0 cert nid).sort_id.toNat = nr.sortId.toNat := by
      rw [nr_sort_eq hctx hnidD hnr, UInt32.toNat_toBitVec]
    have hsidLt : (rNR in0 cert nid).sort_id.toNat < aS.size := hsbEq ▸ (hnodePack nid (haNodesSz ▸
      hnidD)).1; refine ⟨hsidLt, ?_⟩; unfold DagView.nodeSortExt DagView.sortOfExt; rw [hnr, ←
      haSortsEq]; dsimp only; rw [← hsidEq, Array.getElem?_eq_getElem hsidLt]; rfl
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
private theorem allVarSymNodesB_mem {acc : Array ValidNodeInfo} {vs : List Nat} {c : Nat} (h :
    allVarSymNodesB acc vs = true) (hmem : c ∈ vs) : ∃ hc : c < acc.size, acc[c].varSymId?.isSome =
    true := by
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
  rcases Option.isSome_iff_exists.mp hvs with ⟨vid, hvid⟩; clear hvs
  rcases r with ⟨ra0, ra1, rop, rar, rsid⟩
  have hnotSr : validateNodeRec? pool lits sorts syms pref ⟨ra0, ra1, rop, rar, rsid⟩ = some info →
      rar ≠ .symRef → False := fun hv hne => hne ((validateNodeRec?_inv hv).2.2.2.2.2.2 vid hvid).1
  have hbad : (none : Option ValidNodeInfo) = some info → False := fun h => by cases h
  cases rar with
  | inline0 | inline1 | literal =>
    dsimp only [validateNodeRecMode?] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn0⟩
    exact opt_bind_dest hvn0 fun _ _ hvn => (hnotSr hvn (by decide)).elim
  | symApp =>
    dsimp only [validateNodeRecMode?] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn0⟩
    refine opt_bind_dest hvn0 fun _ _ hvn => ?_; clear hvn0
    have h1 := cpc_bool_ite_none_inv hvn; clear hvn; have h1 := Wire.dite_none_elim h1.2
    have h1 := Wire.dite_none_elim h1.2; have h1 := cpc_bool_ite_none_inv h1.2
    exact opt_bind_dest h1.2 fun _ _ h2 => by
      rw [← (cpc_bool_ite_some_inv h2).2] at hvid; cases hvid
  | inline2 =>
    dsimp only [validateNodeRecMode?] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn0⟩
    refine opt_bind_dest hvn0 fun op _ hvn => ?_; clear hvn0
    by_cases hdt : (op == .dtTester) = true
    · rw [ite_eq_left hdt] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn⟩
      generalize syms[ra0.toNat]? = os at hvn; generalize pref[ra1.toNat].sort = sr at hvn
      cases os with | none => exact (hbad hvn).elim | some pr =>
        rcases pr with ⟨sk, _⟩; cases sk <;> try exact (hbad hvn).elim
        cases sr <;> try exact (hbad hvn).elim
        rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
    · rw [ite_eq_right hdt] at hvn; exact (hnotSr hvn (by decide)).elim
  | pooled =>
    dsimp only [validateNodeRecMode?] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn0⟩
    refine opt_bind_dest hvn0 fun op _ hvn => ?_; clear hvn0
    by_cases hdt : (op == .dtUpdater) = true
    · rw [ite_eq_left hdt] at hvn; have h2 := (cpc_bool_ite_none_inv hvn).2
      rcases Wire.dite_none_elim h2 with ⟨h0, h3⟩; rcases Wire.dite_none_elim h3 with ⟨_, h4⟩
      rcases Wire.dite_none_elim h4 with ⟨_, hvn⟩
      have hlt0 := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) h0
      have hlt1 := Nat.lt_trans (Nat.lt_succ_self _) h0
      generalize syms[(pool[ra0.toNat]'hlt0).toNat]? = os at hvn
      generalize pref[(pool[ra0.toNat + 1]'hlt1).toNat].sort = sr at hvn
      cases os with | none => exact (hbad hvn).elim | some pr =>
        rcases pr with ⟨sk, _⟩; cases sk <;> try exact (hbad hvn).elim
        cases sr <;> try exact (hbad hvn).elim
        rw [← (cpc_bool_ite_some_inv hvn).2] at hvid; cases hvid
    · rw [ite_eq_right hdt] at hvn; exact (hnotSr hvn (by decide)).elim
  | symRef =>
    dsimp only [validateNodeRecMode?] at hvn; rcases Wire.dite_none_elim hvn with ⟨_, hvn0⟩
    refine opt_bind_dest hvn0 fun op hop hvn => ?_; clear hvn0
    have hopEq := toUInt16_of_nodeOpOfUInt16? hop; have h1 := cpc_bool_ite_none_inv hvn; clear hvn
    obtain ⟨hopB, ha1B⟩ := Bool.or_eq_false_iff.mp h1.1
    have hopS : op = .symRef := Classical.byContradiction fun h => by
      rw [bne_iff_ne.mpr h] at hopB; cases hopB
    have ha1 : ra1 = 0 := Classical.byContradiction fun h => by
      rw [bne_iff_ne.mpr h] at ha1B; cases ha1B
    have h2 := Wire.dite_none_elim h1.2; have h3 := cpc_bool_ite_some_inv h2.2
    rw [← h3.2] at hvid; dsimp only at hvid; exact ⟨rfl, by rw [← hopEq, hopS], ha1, h2.1,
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
private theorem validateNodeRec?_pooled_inv {pool : Array UInt32} {lits : Array UInt64} {sorts :
    Array SmtSort} {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} {op : NodeOp} (hv : validateNodeRec? pool lits sorts syms pref r = some
    info) (har : r.ar = .pooled) (hop : NodeOp.ofUInt16? r.op = some op) : ∃ (hs : r.sortId.toNat <
    sorts.size) (cs : List Nat), extractPoolChildren? pool pref.size r.a0.toNat r.a1.toNat = some cs
    ∧ checkOpTypingB pref op cs (sorts[r.sortId.toNat]'hs) = true := by
  rcases r with ⟨ra0, ra1, rop, rar, rsid⟩; subst har
  dsimp only [validateNodeRec?] at hv; obtain ⟨hs, hv⟩ := Wire.dite_none_elim hv
  refine opt_bind_dest hv fun op' hop' hv => ?_
  have := Option.some.inj (hop'.symm.trans hop); subst this; obtain ⟨_, hv⟩ := cpc_bool_ite_none_inv
    hv; exact opt_bind_dest hv fun cs hcs hv => ⟨hs, cs, hcs, (cpc_bool_ite_some_inv hv).1⟩
private theorem quant_binders_of_rawDagCtx {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aY : Array (SymKind × FunSig)}
    {aN : Array ValidNodeInfo} {qTid : Nat} {qnr : NodeRec} (hctx : RDCtx iP cP in0 cert p rom c aS
    aY aN) (hqLt : qTid < p.nodes.size + c.nodesX.size) (hqnr : dR p c qTid = some qnr)
    (hqar : qnr.ar = .pooled) (hqop : qnr.op = faOp ∨ qnr.op = exOp) (hqge2 : 2 ≤ qnr.a1.toNat) :
    let d : DagView := ⟨p, c⟩; qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid).size ∧
    (∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (d.poolForNode qTid).size),
      ((d.poolForNode qTid)[qnr.a0.toNat + j]'h).toNat < d.nNodes) ∧
    (∀ k (_hk : k < qnr.a1.toNat - 1) (h : qnr.a0.toNat + k < (d.poolForNode qTid).size),
      dagIsVarSymNodeB d ((d.poolForNode qTid)[qnr.a0.toNat + k]'h).toNat = true) := by
  dsimp only; let d : DagView := ⟨p, c⟩; have hpb := nr_pool_bounds hctx hqLt hqnr hqar
  rcases hpb.2 with ⟨hU, _⟩ | ⟨_, _, hqch⟩
  · exfalso; rcases hqop with h | h <;> (rw [h] at hU; cases hU)
  refine ⟨hpb.1, fun j hj h => Nat.lt_trans (hqch j hj h) hqLt, ?_⟩; clear hpb hqch; obtain ⟨pSorts,
    pSyms, pNodes, _, hsyP, hnP, _, hsyC, hnC⟩ := validateDagTablesMode?_tables hctx.2.2.2.1; have
    hspI := resolveSymTableMode?_inv .fullDtQuant p.pool pSorts p.syms.toList #[] pSyms hsyP; have
    hscI := resolveSymTableMode?_inv .fullDtQuant c.poolX aS c.symsX.toList pSyms aY hsyC; have hnpI
    := validateNodeTableMode?_inv .fullDtQuant p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[]
    pNodes hnP; have hncI := validateNodeTableMode?_inv .fullDtQuant c.poolX c.litsX aS aY (p.syms
    ++ c.symsX) c.nodesX.toList pNodes aN hnC; clear hsyP hnP hsyC hnC
  have hpSymsSz : pSyms.size = p.syms.size := by simpa only [Array.size_empty, Nat.zero_add,
    Array.length_toList] using hspI.2.1
  have haSymsSz : aY.size = pSyms.size + c.symsX.size := Array.length_toList ▸ hscI.2.1
  have hpNodesSz : pNodes.size = p.nodes.size := by simpa only [Array.size_empty, Nat.zero_add,
    Array.length_toList] using hnpI.2.1
  have haNodesSz : aN.size = pNodes.size + c.nodesX.size := Array.length_toList ▸ hncI.2.1
  have hsymKindOf : ∀ sid (hs : sid < aY.size), ∃ yr, d.symRec? sid = some yr ∧ (aY[sid]'hs).1 =
      yr.kind := fun sid hs => by
    unfold DagView.symRec?; dsimp only [d]; by_cases hlt : sid < p.syms.size
    · obtain ⟨_, vp, _, _, hgetP, _, hkP⟩ := hspI.2.2 sid (Array.length_toList.symm ▸ hlt); rw
        [Array.size_empty, Nat.zero_add] at hgetP; rw [Array.getElem_toList] at hkP; have hltP : sid
        < pSyms.size := hpSymsSz ▸ hlt; have h1 := hscI.1.2 sid hltP; rw [Array.getElem?_eq_getElem
        hs] at h1; rw [Array.getElem?_eq_getElem hltP] at hgetP; exact ⟨p.syms[sid], by rw
        [dite_eq_left hlt], by rw [Option.some.inj h1, Option.some.inj hgetP]; exact hkP⟩
    · have hge := Nat.le_of_not_lt hlt; have hltX : sid - p.syms.size < c.symsX.size :=
        Nat.sub_lt_left_of_lt_add hge (by rw [haSymsSz, hpSymsSz] at hs; exact hs); obtain ⟨_, vc,
        _, _, hgetC, _, hkC⟩ := hscI.2.2 (sid - p.syms.size) (Array.length_toList.symm ▸ hltX); rw
        [hpSymsSz, Nat.add_sub_of_le hge, Array.getElem?_eq_getElem hs] at hgetC; exact
        ⟨c.symsX[sid - p.syms.size], by rw [dite_eq_right hlt, dite_eq_left hltX],
          by rw [Option.some.inj hgetC, hkC, Array.getElem_toList]⟩
  have hmkVar : ∀ (nid : Nat) (nr : NodeRec) (syms : Array (SymKind × FunSig)), d.nodeRec? nid =
      some nr → ArrayPrefix syms aY → (nr.ar = .symRef ∧ nr.op = NodeOp.symRef.toUInt16 ∧ nr.a1 = 0
      ∧ ∃ hs : nr.a0.toNat < syms.size, (syms[nr.a0.toNat]'hs).1 = .varSym) → dagIsVarSymNodeB d nid
      = true := fun nid nr syms hnr hpfxS hvr => by
    have hsymLt := hvr.2.2.2.1; have hsymAll := Nat.lt_of_lt_of_le hsymLt hpfxS.1; have h2 :=
      hpfxS.2 nr.a0.toNat hsymLt; rw [Array.getElem?_eq_getElem hsymAll] at h2; obtain ⟨yr, hyr,
      hyrK⟩ := hsymKindOf nr.a0.toNat hsymAll; rw [Option.some.inj h2, hvr.2.2.2.2] at hyrK; dsimp
      only [d] at hnr hyr; unfold dagIsVarSymNodeB; dsimp only [d]; rw [hnr]; simp only [hvr.1,
      hvr.2.1, hvr.2.2.1, hyr, ← hyrK]; rfl
  have hnodeInfo : ∀ nid (hn : nid < aN.size), ∃ (nr : NodeRec) (lits : Array UInt64)
      (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec)
      (pref : Array ValidNodeInfo), d.nodeRec? nid = some nr ∧ ArrayPrefix syms aY ∧ ArrayPrefix
      pref aN ∧ validateNodeRecMode? .fullDtQuant (d.poolForNode nid) lits sorts syms symRecs pref
      nr = some (aN[nid]'hn) := fun nid hn => by
    by_cases hlt : nid < p.nodes.size
    · obtain ⟨pref, _, _, hpfxP, hgetP, hvn⟩ := hnpI.2.2 nid (Array.length_toList.symm ▸ hlt); rw
        [Array.size_empty, Nat.zero_add] at hgetP; rw [Array.getElem_toList] at hvn; have hltP : nid
        < pNodes.size := hpNodesSz ▸ hlt; have h1 := hncI.1.2 nid hltP; have hinfoP :=
        Option.some.inj ((Array.getElem?_eq_getElem hltP).symm.trans hgetP); rw
        [Array.getElem?_eq_getElem hn, hinfoP] at h1; exact ⟨p.nodes[nid], p.lits, pSorts, pSyms,
        p.syms, pref, by dsimp only [d, DagView.nodeRec?]; rw [dite_eq_left hlt], hscI.1,
        arrayPrefix_trans hpfxP hncI.1, by dsimp only [d, DagView.poolForNode]; rw [ite_eq_left hlt]
                                           exact Option.some.inj h1 ▸ hvn⟩
    · have hge := Nat.le_of_not_lt hlt; have hltX : nid - p.nodes.size < c.nodesX.size :=
        Nat.sub_lt_left_of_lt_add hge (by rw [haNodesSz, hpNodesSz] at hn; exact hn); obtain ⟨pref,
        _, _, hpfxC, hgetC, hvn⟩ := hncI.2.2 (nid - p.nodes.size) (Array.length_toList.symm ▸ hltX)
      rw [hpNodesSz, Nat.add_sub_of_le hge, Array.getElem?_eq_getElem hn] at hgetC; rw
        [Array.getElem_toList] at hvn; exact ⟨c.nodesX[nid - p.nodes.size], c.litsX, aS, aY,
        p.syms ++ c.symsX, pref, by dsimp only [d, DagView.nodeRec?]; rw [dite_eq_right hlt,
          dite_eq_left hltX], ⟨Nat.le_refl _, fun _ hi => Array.getElem?_eq_getElem hi⟩, hpfxC,
        by dsimp only [d, DagView.poolForNode]; rw [ite_eq_right hlt]
           exact Option.some.inj hgetC ▸ hvn⟩
  have hnotDtU : qnr.op ≠ dtUOp := by rcases hqop with h | h <;> (rw [h]; decide)
  obtain ⟨op, hopQ, hopFE⟩ : ∃ op, NodeOp.ofUInt16? qnr.op = some op ∧ (op = .forallOp ∨ op =
      .existsOp) := hqop.elim (fun h => ⟨.forallOp, by rw [h]; rfl, .inl rfl⟩) (fun h =>
      ⟨.existsOp, by rw [h]; rfl, .inr rfl⟩)
  obtain ⟨nr, _, _, _, _, pref, hnr, _, hpfxPref, hvn⟩ :=
    hnodeInfo qTid (by rw [haNodesSz, hpNodesSz]; exact hqLt)
  have hnrE : nr = qnr := Option.some.inj (hnr.symm.trans hqnr); subst nr; have hv0 :=
    validateNodeRec?_of_mode_nonDt hvn (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqar, hnotDtU⟩)))); obtain
    ⟨_, cs, hex, hchk⟩ := validateNodeRec?_pooled_inv hv0 hqar hopQ; have hcsB :=
    extractPoolChildren?_bounds (d.poolForNode qTid) pref.size qnr.a1.toNat qnr.a0.toNat hex; obtain
    ⟨varNodes, bodyNode, hsp, hvarsB⟩ := checkOpTypingB_quant_vars hopFE (hcsB.1 ▸ hqge2) hchk
  intro k hk _; have hgetK := (hcsB.2 k (Nat.lt_of_lt_of_le hk (Nat.sub_le _ 1))).2.2
  have hk1Lt : k + 1 < cs.length := by
    rw [hcsB.1, ← Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hqge2)]
    exact Nat.add_lt_add_right hk 1
  obtain ⟨hprefLt, hvsP⟩ := allVarSymNodesB_mem hvarsB (splitInitLast?_mem_init cs varNodes bodyNode
    hsp k hk1Lt _ hgetK); have hallLt := Nat.lt_of_lt_of_le hprefLt hpfxPref.1; have hpEq :=
    hpfxPref.2 _ hprefLt; rw [Array.getElem?_eq_getElem hallLt] at hpEq; rw [← Option.some.inj hpEq]
    at hvsP; obtain ⟨nr', _, _, syms', _, _, hnr', hpfxS', _, hvn'⟩ := hnodeInfo _ hallLt
  exact hmkVar _ nr' syms' hnr' hpfxS' (varSymId?_isSome_of_validateNodeRecMode? hvn' hvsP)
private theorem nodup_map_range {n : Nat} {f : Nat → Nat} (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    : ((List.range n).map f).Nodup := by
  induction n with | zero => simp | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun i j hij hjm => hinj i j hij (Nat.lt_succ_of_lt hjm)), by simp,
      fun a ha b hb hEq => ?_⟩; rw [List.mem_singleton] at hb; subst hb
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    exact hinj i m (List.mem_range.mp hi) (Nat.lt_succ_self m) hEq
private theorem substLookup?_eq_none {bv : List (Nat × Nat)} {symId : Nat} (h : ∀ pr ∈ bv, pr.1 ≠
    symId) : substLookup? bv symId = none := by
  unfold substLookup?; rw [List.find?_eq_none.mpr fun pr hpr => by simp [beq_iff_eq, h pr hpr]]; rfl
private theorem substLookup?_eq_some_of_nodup {bv : List (Nat × Nat)} {symId w : Nat} (hnd : (bv.map
    Prod.fst).Nodup) (hmem : (symId, w) ∈ bv) : substLookup? bv symId = some w := by
  induction bv with | nil => cases hmem | cons hd rest ih =>
    rcases hd with ⟨s, v⟩; rcases List.nodup_cons.mp hnd with ⟨hnotMem, hndRest⟩
    unfold substLookup?; dsimp only [List.find?]; by_cases hs : (s == symId) = true
    · simp only [hs, Option.map]; have hsEq := beq_iff_eq.mp hs; subst hsEq
      rcases List.mem_cons.mp hmem with hEq | htail
      · exact congrArg (some ∘ Prod.snd) hEq.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) htail) hnotMem
    · simp only [Bool.eq_false_iff.mpr hs]; rcases List.mem_cons.mp hmem with hEq | htail
      · cases hEq; simp at hs
      · exact ih hndRest htail
section SubstDagPriv
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64} {d : DagView}
  {iP cP wP cW sp1 : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort}
  {aY : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo}
  {wl : WorkLayout} {rm bT iT sp sp' spC sK : Nat} {bv : List (Nat × Nat)}
  {ws : CpcWork} {F : MP} {stk stk' stkC : L32} {unr wnr : NodeRec}
private def SubstContOk (d : DagView) (bv : List (Nat × Nat)) (bT iT : Nat) (stk : L32) (sp : Nat) :
    Prop := (∀ j < sp, (stk.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk.getD (2 * j + 1) 0#32).toNat
    < d.nNodes) ∧ ((∀ j < sp, DagSubstRel d bv (stk.getD (2 * j) 0#32).toNat (stk.getD (2 * j + 1)
    0#32).toNat) → DagSubstRel d bv bT iT)
private def SubstInv (iP cP wP cW : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert) (wl :
    WorkLayout) (rm bT iT : Nat) (bv : List (Nat × Nat)) (ws : CpcWork) (F : MP) (xs : Tup Val
    [i64]) (mNext : Mem 64) : Prop := xs.1.toNat ≤ cW.toNat ∧ ∃ stkNext : L32, stkNext.length = 2 *
    cW.toNat ∧ ScrAt iP cP wP in0 cert wl rm (2 * cW.toNat) ws F stkNext mNext ∧ SubstContOk ⟨p, c⟩
    bv bT iT stkNext xs.1.toNat
private theorem SubstInv.elim {xs : Tup Val [i64]} {mNext : Mem 64} {P : Prop} (h : SubstInv iP cP
    wP cW in0 cert p c wl rm bT iT bv ws F xs mNext) (k : xs.1.toNat ≤ cW.toNat → ∀ stkNext : L32,
    stkNext.length = 2 * cW.toNat → ScrAt iP cP wP in0 cert wl rm (2 * cW.toNat) ws F stkNext mNext
    → SubstContOk ⟨p, c⟩ bv bT iT stkNext xs.1.toNat → P) : P := by
  rcases h with ⟨h1, stk, h2, h3, h4⟩; exact k h1 stk h2 h3 h4
private theorem substContOk_init {bodyW instW : BitVec 32} {stk0 : L32} (hlen : 2 ≤ stk0.length)
    (hbody : bodyW.toNat < d.nNodes) (hinst : instW.toNat < d.nNodes) : SubstContOk d bv bodyW.toNat
    instW.toNat ((stk0.set 0 bodyW).set 1 instW) 1 := by
  have ⟨h0, h1⟩ := pSetSelf (stk := stk0) (k := 0) (a := bodyW) (b := instW)
    (Nat.lt_of_lt_of_le (by decide) hlen)
  exact ⟨fun j hj => by rw [Nat.lt_one_iff.mp hj, h0, h1]; exact ⟨hbody, hinst⟩,
    fun hall => by have hr := hall 0 (by decide); rwa [h0, h1] at hr⟩
private theorem substContOk_replace_top (hcont : SubstContOk d bv bT iT stk (sp + 1))
    (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stk'.getD
    (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hnewB : ∀ j, sp ≤ j → j < sp' → (stk'.getD (2 *
    j) 0#32).toNat < d.nNodes ∧ (stk'.getD (2 * j + 1) 0#32).toNat < d.nNodes) (htop : (∀ j, sp ≤ j
    → j < sp' → DagSubstRel d bv (stk'.getD (2 * j) 0#32).toNat (stk'.getD (2 * j + 1)
    0#32).toNat) → DagSubstRel d bv (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1)
    0#32).toNat) : SubstContOk d bv bT iT stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩; rw [e0, e1]; exact hcont.1 j (Nat.lt_succ_of_lt hlt)
    else hnewB j (Nat.le_of_not_lt hlt) hj,
   fun hall => hcont.2 fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩
      have hr := hall j (Nat.lt_of_lt_of_le hlt hle); rwa [e0, e1] at hr
    else (nEqNLt hlt hj) ▸ htop fun i _ hhi => hall i hhi⟩
private theorem substContOk_pop (hcont : SubstContOk d bv bT iT stk (sp + 1)) (htop : DagSubstRel d
    bv (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bv bT iT
    stk sp := substContOk_replace_top hcont (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ h1 h2 =>
    absurd h2 (Nat.not_lt_of_ge h1)) (fun _ => htop)
private theorem substContOk_push1 {cu cw : BitVec 32} {cuU cwU : UInt32} (hcont : SubstContOk d bv
    bT iT stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen : 2 * sp + 2 ≤ stk.length) (hcu : cu =
    cuU.toBitVec) (hcw : cw = cwU.toBitVec) (hcuLt : cuU.toNat < d.nNodes) (hcwLt : cwU.toNat <
    d.nNodes) (hmk : DagSubstRel d bv cuU.toNat cwU.toNat → DagSubstRel d bv (stk.getD (2 * sp)
    0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bv bT iT ((stk.set (2 * sp)
    cu).set (2 * sp + 1) cw) sp' := by
  subst hsp'; have ⟨hg0, hg1⟩ := pSetSelf (a := cu) (b := cw)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen)
  refine substContOk_replace_top hcont (Nat.le_succ sp) (fun j hj => pSetNe (Nat.ne_of_lt
    hj)) (fun j hlo hhi => by
      rw [nEqLe hlo hhi, hg0, hg1, hcu, hcw]; exact ⟨hcuLt, hcwLt⟩)
    (fun hrel => by
      have hr := hrel sp (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [hg0, hg1, hcu, hcw] at hr; exact hmk hr)
private theorem substContOk_push2 {u0 w0 u1 w1 : BitVec 32} {u0U w0U u1U w1U : UInt32} (hcont :
    SubstContOk d bv bT iT stk (sp + 1)) (hsp' : sp' = sp + 2) (hlen : 2 * sp + 4 ≤ stk.length) (hu0
    : u0 = u0U.toBitVec) (hw0 : w0 = w0U.toBitVec) (hu1 : u1 = u1U.toBitVec) (hw1 : w1 =
    w1U.toBitVec) (hu0Lt : u0U.toNat < d.nNodes) (hw0Lt : w0U.toNat < d.nNodes) (hu1Lt : u1U.toNat <
    d.nNodes) (hw1Lt : w1U.toNat < d.nNodes) (hmk : DagSubstRel d bv u0U.toNat w0U.toNat →
    DagSubstRel d bv u1U.toNat w1U.toNat → DagSubstRel d bv (stk.getD (2 * sp) 0#32).toNat (stk.getD
    (2 * sp + 1) 0#32).toNat) : SubstContOk d bv bT iT ((((stk.set (2 * sp) u0).set (2 * sp + 1)
    w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1) + 1) w1) sp' := by
  subst hsp'; let s1 := (stk.set (2 * sp) u0).set (2 * sp + 1) w0; have ⟨hs0, hs1⟩ :=
    pSetSelf (stk := stk) (a := u0) (b := w0) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
    (by decide : 1 < 4) _) hlen); have ⟨hn0, hn1⟩ := pSetNe (stk := s1) (a := u1) (b :=
    w1) (Nat.ne_of_lt (Nat.lt_succ_self sp)); have hgu0 := hn0.trans hs0; have hgw0 := hn1.trans hs1
  have ⟨hgu1, hgw1⟩ := pSetSelf (stk := s1) (k := sp + 1) (a := u1) (b := w1) (by
    rw [List.length_set, List.length_set]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hlen)
  refine substContOk_replace_top hcont (Nat.le_add_right sp 2) (fun j hj => by
      have ⟨a0, a1⟩ := pSetNe (stk := s1) (k := sp + 1) (a := u1) (b := w1) (Nat.ne_of_lt
        (Nat.lt_succ_of_lt hj)); have ⟨b0, b1⟩ := pSetNe (stk := stk) (k := sp) (a := u0) (b := w0)
        (Nat.ne_of_lt hj); exact ⟨a0.trans b0, a1.trans b1⟩) (fun j hlo hhi => (nat_eq_or_succ hlo
      hhi).elim (fun h => by subst h; rw [hgu0, hgw0, hu0, hw0]; exact ⟨hu0Lt, hw0Lt⟩) (fun h => by
      subst h; rw [hgu1, hgw1, hu1, hw1]; exact ⟨hu1Lt, hw1Lt⟩)) (fun hrel => by
      have hr0 := hrel sp (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide)); have hr1 := hrel
        (sp + 1) (Nat.le_succ sp) (Nat.lt_succ_self _); rw [hgu0, hgw0, hu0, hw0] at hr0
      rw [hgu1, hgw1, hu1, hw1] at hr1; exact hmk hr0 hr1)
private def SubstPoolLoopInv (d : DagView) (sB : BitVec 64) (Rscr : MP) (stk : List (BitVec 32))
    (sp1 capN sK u w : Nat) (unr wnr : NodeRec) (huPool : unr.a0.toNat + unr.a1.toNat ≤
    (d.poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode w).size) (spC :
    BitVec 64) (ciW : BitVec 32) (mI : Mem 64) : Prop := sK ≤ ciW.toNat ∧ ciW.toNat ≤ unr.a1.toNat ∧
    spC.toNat = sp1 + (ciW.toNat - sK) ∧ spC.toNat ≤ capN ∧ ∃ stkC : L32, stkC.length = 2 * capN ∧
    (A32 sB stkC ⋆ Rscr) mI ∧ (∀ j < sp1, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD
    (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) ∧ (∀ i, sK ≤ i → i < ciW.toNat → (hi : i <
    unr.a1.toNat) → stkC.getD (2 * (sp1 + (i - sK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat +
    i]'(nALt hi huPool)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i - sK)) + 1) 0#32 = (((d.poolForNode
    w)[wnr.a0.toNat + i]'(nALt hi hwPool)).toBitVec))
private theorem SubstPoolLoopInv.elim {sB : BitVec 64} {Rscr : MP} {sp1 capN u w : Nat} {huPool :
    unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size} {hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    (d.poolForNode w).size} {spC : BitVec 64} {ciW : BitVec 32} {mI : Mem 64} {P : Prop} (h :
    SubstPoolLoopInv d sB Rscr stk sp1 capN sK u w unr wnr huPool hwPool spC ciW mI) (k : sK ≤
    ciW.toNat → ciW.toNat ≤ unr.a1.toNat → spC.toNat = sp1 + (ciW.toNat - sK) → spC.toNat ≤ capN → ∀
    stkC : L32, stkC.length = 2 * capN → (A32 sB stkC ⋆ Rscr) mI → (∀ j < sp1, stkC.getD (2 * j)
    0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) → (∀ i,
    sK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) → stkC.getD (2 * (sp1 + (i - sK))) 0#32 =
    (((d.poolForNode u)[unr.a0.toNat + i]'(nALt hi huPool)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i -
    sK)) + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat + i]'(nALt hi hwPool)).toBitVec)) → P) : P :=
    by
  rcases h with ⟨h1, h2, h3, h4, stkC, h5, h6, h7, h8⟩; exact k h1 h2 h3 h4 stkC h5 h6 h7 h8
private theorem substPoolLoopInv_step {sB : BitVec 64} {Rscr : MP} {sp1 capN u w : Nat} {huPool :
    unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size} {hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    (d.poolForNode w).size} {spC spC' : BitVec 64} {ciW ciW' : BitVec 32} {mI2 : Mem 64} (hciLo :
    sK ≤ ciW.toNat) (hciLt : ciW.toNat < unr.a1.toNat) (hspCEq : spC.toNat = sp1 + (ciW.toNat - sK))
    (hspCLt : spC.toNat < capN) (hciSucc : ciW'.toNat = ciW.toNat + 1) (hsS : spC'.toNat = spC.toNat
    + 1) (hsCL : stkC.length = 2 * capN) (hmI2 : (A32 sB ((stkC.set (2 * spC.toNat) (((d.poolForNode
    u)[unr.a0.toNat + ciW.toNat]'(nALt hciLt huPool)).toBitVec)).set (2 * spC.toNat + 1)
    (((d.poolForNode w)[wnr.a0.toNat + ciW.toNat]'(nALt hciLt hwPool)).toBitVec)) ⋆ Rscr) mI2)
    (hpresC : ∀ j < sp1, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32
    = stk.getD (2 * j + 1) 0#32) (hpushedC : ∀ i, sK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) →
    stkC.getD (2 * (sp1 + (i - sK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat + i]'(nALt hi
    huPool)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i - sK)) + 1) 0#32 =
    (((d.poolForNode w)[wnr.a0.toNat + i]'(nALt hi hwPool)).toBitVec)) :
    SubstPoolLoopInv d sB Rscr stk sp1 capN sK u w unr wnr huPool hwPool spC' ciW' mI2 := by
  have hsp1LeSpC : sp1 ≤ spC.toNat := hspCEq ▸ Nat.le_add_right sp1 _; let au := ((d.poolForNode
    u)[unr.a0.toNat + ciW.toNat]'(nALt hciLt huPool)).toBitVec; let bw := ((d.poolForNode
    w)[wnr.a0.toNat + ciW.toNat]'(nALt hciLt hwPool)).toBitVec
  refine ⟨hciSucc ▸ Nat.le_succ_of_le hciLo, hciSucc ▸ hciLt, hciSucc ▸ hsS ▸ nat_sub_succ_eq
    hciLo hspCEq, hsS ▸ hspCLt, _, (by rw [List.length_set, List.length_set, hsCL]), hmI2,
    fun j hj => by
      have ⟨e0, e1⟩ := pSetNe (stk := stkC) (k := spC.toNat) (j := j) (a := au) (b := bw)
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hsp1LeSpC))
      exact ⟨e0.trans (hpresC j hj).1, e1.trans (hpresC j hj).2⟩,
    fun i hlo hhi hiA1 => if hilt : i < ciW.toNat then by
      have ⟨e0, e1⟩ := pSetNe (stk := stkC) (k := spC.toNat) (j := sp1 + (i - sK)) (a := au) (b :=
        bw) (Nat.ne_of_lt (hspCEq ▸ Nat.add_lt_add_left (Nat.sub_lt_sub_right hlo hilt) sp1))
      exact ⟨e0.trans (hpushedC i hlo hilt hiA1).1, e1.trans (hpushedC i hlo hilt hiA1).2⟩
    else by
      have hiEq := nEqNLt hilt (hciSucc ▸ hhi)
      subst hiEq; rw [← hspCEq]; exact pSetSelf (hsCL ▸ n2p1Lt hspCLt)⟩
private theorem substContOk_push_pool {u w : Nat} (hcont : SubstContOk d bv bT iT stk (sp + 1))
    (hskLe : sK ≤ unr.a1.toNat) (hspC : spC = sp + (unr.a1.toNat - sK)) (huPool : unr.a0.toNat +
    unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode
    w).size) (hpres : ∀ j < sp, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j +
    1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushed : ∀ i, sK ≤ i → (hi : i < unr.a1.toNat) →
    stkC.getD (2 * (sp + (i - sK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat + i]'(nALt hi
    huPool)).toBitVec) ∧ stkC.getD (2 * (sp + (i - sK)) + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat
    + i]'(nALt hi hwPool)).toBitVec)) (hchildLt : ∀ i, sK ≤ i → (hi : i < unr.a1.toNat) →
    ((d.poolForNode u)[unr.a0.toNat + i]'(nALt hi huPool)).toNat < d.nNodes ∧ ((d.poolForNode
    w)[wnr.a0.toNat + i]'(nALt hi hwPool)).toNat < d.nNodes) (hmk : (∀ k, sK ≤ k → k < unr.a1.toNat
    → ((d.poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧ ((d.poolForNode w)[wnr.a0.toNat +
    k]?).isSome = true) → (∀ k, sK ≤ k → k < unr.a1.toNat → ∀ cu cw, (d.poolForNode u)[unr.a0.toNat
    + k]? = some cu → (d.poolForNode w)[wnr.a0.toNat + k]? = some cw → DagSubstRel d bv cu.toNat
    cw.toNat) → DagSubstRel d bv (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat)
    : SubstContOk d bv bT iT stkC spC := by
  subst hspC; refine substContOk_replace_top hcont (Nat.le_add_right sp _) hpres (fun j hlo hhi =>
    by
      have hiLt := nat_sub_shift_lt hskLe hlo hhi
      rcases hpushed (sK + (j - sp)) (Nat.le_add_right _ _) hiLt with ⟨e0, e1⟩
      rw [nSubSC hlo] at e0 e1; rw [e0, e1]
      exact hchildLt (sK + (j - sp)) (Nat.le_add_right _ _) hiLt) (fun hrel => hmk (fun k _ hk =>
      ⟨by rw [Array.getElem?_eq_getElem (nALt hk huPool)]; rfl,
       by rw [Array.getElem?_eq_getElem (nALt hk hwPool)]; rfl⟩) (fun k hkLo hkHi cu cw hcu hcw =>
      by
        rw [Array.getElem?_eq_getElem (nALt hkHi huPool), Option.some.injEq] at hcu
        rw [Array.getElem?_eq_getElem (nALt hkHi hwPool), Option.some.injEq] at hcw
        subst hcu hcw; rcases hpushed k hkLo hkHi with ⟨e0, e1⟩
        have hr := hrel (sp + (k - sK)) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (Nat.sub_lt_sub_right hkLo hkHi) sp); rwa [e0, e1] at hr))
private theorem subst_app_children_lt {u w : Nat} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN)
    (huLt : u < dN p c) (hwLt : w < dN p c) (hunr : dR p c u = some unr) (hwnr : dR p c w = some
    wnr) (huar : unr.ar = .symApp) (hwar : wnr.ar = .symApp) (ha1 : unr.a1 = wnr.a1) (huPool :
    unr.a0.toNat + unr.a1.toNat ≤ (dP p c u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (dP p c
    w).size) : ∀ i, 1 ≤ i → (hi : i < unr.a1.toNat) → ((dP p c u)[unr.a0.toNat + i]'(nALt hi
    huPool)).toNat < dN p c ∧ ((dP p c w)[wnr.a0.toNat + i]'(nALt hi hwPool)).toNat < dN p c :=
  fun i hlo hi => by
    have hunb := nr_app_bounds hctx huLt hunr huar; have hwnb := nr_app_bounds hctx hwLt hwnr hwar;
      have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1; have hu0Lt :
      unr.a0.toNat < (dP p c u).size := nALt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hunb.2.1)
      huPool; have hw0Lt : wnr.a0.toNat < (dP p c w).size := nALt (Nat.lt_of_lt_of_le (by decide :
      0 < 2) hwnb.2.1) (ha1N ▸ hwPool); have hu1 := (hunb.2.2.2 hu0Lt).2 (i - 1)
      (Nat.sub_lt_sub_right hlo hi) (nat_add1_sub1 hlo ▸ nALt hi huPool); have hw1 := (hwnb.2.2.2
      hw0Lt).2 (i - 1) (Nat.sub_lt_sub_right hlo (ha1N ▸ hi)) (nat_add1_sub1 hlo ▸ nALt hi hwPool)
    have huEq : (dP p c u)[unr.a0.toNat + 1 + (i - 1)]'(nat_add1_sub1 hlo ▸ nALt hi huPool) =
      (dP p c u)[unr.a0.toNat + i]'(nALt hi huPool) := by congr 1; exact nat_add1_sub1 hlo
    have hwEq : (dP p c w)[wnr.a0.toNat + 1 + (i - 1)]'(nat_add1_sub1 hlo ▸ nALt hi hwPool) =
      (dP p c w)[wnr.a0.toNat + i]'(nALt hi hwPool) := by congr 1; exact nat_add1_sub1 hlo
    exact ⟨Nat.lt_trans (huEq ▸ hu1) huLt, Nat.lt_trans (hwEq ▸ hw1) hwLt⟩
private theorem subst_pooled_children_lt {u w : Nat} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN)
    (huLt : u < dN p c) (hwLt : w < dN p c) (hunr : dR p c u = some unr) (hwnr : dR p c w = some
    wnr) (huar : unr.ar = .pooled) (hwar : wnr.ar = .pooled) (hop : wnr.op = unr.op) (ha1 : unr.a1 =
    wnr.a1) (huPool : unr.a0.toNat + unr.a1.toNat ≤ (dP p c u).size) (hwPool : wnr.a0.toNat +
    unr.a1.toNat ≤ (dP p c w).size) : let sK := if unr.op == dtUOp then 1 else 0; ∀ i, sK ≤ i → (hi
    : i < unr.a1.toNat) → ((dP p c u)[unr.a0.toNat + i]'(nALt hi huPool)).toNat < dN p c ∧ ((dP p c
    w)[wnr.a0.toNat + i]'(nALt hi hwPool)).toNat < dN p c := fun i hlo hi => by
  have hunb := nr_pool_bounds hctx huLt hunr huar; have hwnb := nr_pool_bounds hctx hwLt hwnr hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  rcases hunb.2 with ⟨huU, _, hu3, huUpdB⟩ | ⟨huNU, _, huGenB⟩
  · have hwU : wnr.op = dtUOp := hop.trans huU; simp only [huU, beq_self_eq_true, ↓reduceIte] at hlo
    rcases hwnb.2 with ⟨_, _, hw3, hwUpdB⟩ | ⟨hwNU, _⟩
    · rcases huUpdB (nALt (hu3 ▸ (by decide : 0 < 3)) huPool) (nALt (hu3 ▸ (by decide : 1 < 3))
        huPool) (nALt (hu3 ▸ (by decide : 2 < 3)) huPool) with ⟨_, hu1, hu2⟩
      rcases hwUpdB (nALt (hu3 ▸ (by decide : 0 < 3)) hwPool) (nALt (hu3 ▸ (by decide : 1 < 3))
        hwPool) (nALt (hu3 ▸ (by decide : 2 < 3)) hwPool) with ⟨_, hw1, hw2⟩
      rcases nat_eq_or_succ hlo (by rw [show (1 + 2 : Nat) = 3 from rfl, ← hu3]; exact hi) with
        rfl | rfl
      · exact ⟨Nat.lt_trans hu1 huLt, Nat.lt_trans hw1 hwLt⟩
      · exact ⟨Nat.lt_trans hu2 huLt, Nat.lt_trans hw2 hwLt⟩
    · exact absurd hwU hwNU
  · have hwNU : wnr.op ≠ dtUOp := by rwa [hop]
    rcases hwnb.2 with ⟨hwU, _⟩ | ⟨_, _, hwGenB⟩
    · exact absurd hwU hwNU
    · exact ⟨Nat.lt_trans (huGenB i hi (nALt hi huPool)) huLt,
        Nat.lt_trans (hwGenB i (ha1N ▸ hi) (nALt hi hwPool)) hwLt⟩
private noncomputable def substPool0EqExpr (uAddr upbArg wAddr wpbArg : Arg Val i64) (okExpr : E64)
    : E64 := .load i32 uAddr fun ld => cZext (.var ld) fun p65 => cRd32 upbArg (.var p65.1) fun p66
    => .load i32 wAddr fun ld => cZext (.var ld) fun p67 => cRd32 wpbArg (.var p67.1) fun p68 =>
    cj32 .ne (.var p66.1) (.var p68.1) (.ret (.imm 0, ())) okExpr
private theorem wp_subst_pool0_eq (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {u w : Nat} {Rdag RnrU
    RnrW : MP} {okExpr : E64} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (hmDag : DagAt iP cP
    in0 cert Rdag mL) (hmUnr : NodeAt iP cP in0 cert u RnrU mL) (hmWnr : NodeAt iP cP in0 cert w
    RnrW mL) (hua0Eq : (rNR in0 cert u).a0 = unr.a0.toBitVec) (hwa0Eq : (rNR in0 cert w).a0 =
    wnr.a0.toBitVec) (hu0Lt :
    unr.a0.toNat < (dP p c u).size) (hw0Lt : wnr.a0.toNat < (dP p c w).size) (h0 : Q (0#64, ())
    mL) (hok : (dP p c u)[unr.a0.toNat]? = (dP p c w)[wnr.a0.toNat]? → wp Γ Q X okExpr mL) : wp Γ Q
    X (substPool0EqExpr (.var (rNA iP cP in0 cert u)) (.var (rawLocalPoolBase (decide ((probHdrAt
    in0).toWire.nNodes.toNat ≤ u)) iP cP in0 cert)) (.var (rNA iP cP in0 cert w)) (.var
    (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ w)) iP cP in0 cert)) okExpr) mL
    := by
  dsimp only [substPool0EqExpr, cj32, cZext, cRd32]; refine wp_ld_nr_a0 hmUnr rfl ?_; frecipe fg
  refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (nid := u) (idx := unr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hua0Eq, UInt32.toNat_toBitVec]) hu0Lt ?_
  refine wp_ld_nr_a0 hmWnr rfl ?_; frecipe fg
  refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (nid := w) (idx := wnr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hwa0Eq, UInt32.toNat_toBitVec]) hw0Lt ?_
  frecipe guard_f h0; refine hok ?_
  rw [Array.getElem?_eq_getElem hu0Lt, Array.getElem?_eq_getElem hw0Lt]
  congr 1; exact UInt32.toBitVec_inj.mp hc
private noncomputable def substPoolLoopExpr (uAddr wAddr capArg scrArg upbArg wpbArg sp1Arg : Arg
    Val i64) (sciArg : Arg Val i32) (Jexit : Cont [i64]) : E64 := .group (sig := [[i64, i32]]) (fun
    Js5 => .cons (fun p67 => cLd32 uAddr 4 fun ld => cj32 .ult (.var p67.2.1) (.var ld) (cj64 .uge
    (.var p67.1) capArg (.ret (.imm 0, ())) (.let_ ⟨.shl i64, (.var p67.1, .imm 1, ())⟩ fun p71 =>
    .let_ ⟨.mul i64, (.var p71.1, .imm 4, ())⟩ fun p72 => cA64 scrArg (.var p72.1) fun p73 => .load
    i32 uAddr fun ld => cZext (.var ld) fun p74 => cZext (.var p67.2.1) fun p75 => cA64 (.var p74.1)
    (.var p75.1) fun p76 => cRd32 upbArg (.var p76.1) fun p77 => .store (.var p77.1) (.var p73.1)
    (.let_ ⟨.shl i64, (.var p67.1, .imm 1, ())⟩ fun p78 => cA64 (.var p78.1) (.imm 1) fun p79 =>
    .let_ ⟨.mul i64, (.var p79.1, .imm 4, ())⟩ fun p80 => cA64 scrArg (.var p80.1) fun p81 => .load
    i32 wAddr fun ld => cZext (.var ld) fun p82a => cZext (.var p67.2.1) fun p82 => cA64 (.var
    p82a.1) (.var p82.1) fun p82b => cRd32 wpbArg (.var p82b.1) fun p82c => .store (.var p82c.1)
    (.var p81.1) (cA64 (.var p67.1) (.imm 1) fun p82d => .let_ ⟨.add i32, (.var p67.2.1, .imm 1,
    ())⟩ fun p83 => .jump Js5.1 (.var p82d.1, .var p83.1, ()))))) (.jump Jexit (.var p67.1, ())))
    .nil) fun Js => .jump Js.1 (sp1Arg, sciArg, ())
private theorem wp_subst_pool_loop (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {sK u w : Nat} {sciArg
    : Arg Val i32} {Jexit : Cont [i64]} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (huLt : u <
    p.nodes.size + c.nodesX.size) (hwLt : w < p.nodes.size + c.nodesX.size) (hsciVal :
    sciArg.val.toNat = sK) (hskLe : sK ≤ unr.a1.toNat) (hsp1Le : sp1.toNat ≤ cW.toNat) (h8cF : 8 *
    cW.toNat < 2 ^ 64) (hsL : stk.length = 2 * cW.toNat) (hmL : ScrAt iP cP wP in0 cert wl rm (2 *
    cW.toNat) ws F stk mL) (hcont1 : SubstContOk ⟨p, c⟩ bv bT iT stk (sp1.toNat + 1)) (hua0Eq : (rNR
    in0 cert u).a0 = unr.a0.toBitVec) (hua1Eq : (rNR in0 cert u).a1 = unr.a1.toBitVec) (hwa0Eq :
    (rNR in0 cert w).a0 = wnr.a0.toBitVec) (huPD : unr.a0.toNat + unr.a1.toNat ≤ (dP p c u).size)
    (hwPD : wnr.a0.toNat + unr.a1.toNat ≤ (dP p c w).size) (hret0 : ∀ {m' : Mem 64} {stk' : L32},
    stk'.length = 2 * cW.toNat → ScrAt iP cP wP in0 cert wl rm (2 * cW.toNat) ws F stk' m' → Q
    (0#64, ()) m') (hJspC3 : ∀ xs mNext, SubstInv iP cP wP cW in0 cert p c wl rm bT iT bv ws F xs
    mNext → Jexit xs mNext) (hchildLt : ∀ i, sK ≤ i → (hi : i < unr.a1.toNat) → ((dP p c
    u)[unr.a0.toNat + i]'(nALt hi huPD)).toNat < dN p c ∧ ((dP p c w)[wnr.a0.toNat + i]' (nALt hi
    hwPD)).toNat < dN p c) (hmk : (∀ k, sK ≤ k → k < unr.a1.toNat → ((dP p c u)[unr.a0.toNat +
    k]?).isSome = true ∧ ((dP p c w)[wnr.a0.toNat + k]?).isSome = true) → (∀ k, sK ≤ k → k <
    unr.a1.toNat → ∀ cu cw, (dP p c u)[unr.a0.toNat + k]? = some cu → (dP p c w)[wnr.a0.toNat + k]?
    = some cw → DagSubstRel ⟨p, c⟩ bv cu.toNat cw.toNat) → DagSubstRel ⟨p, c⟩ bv (stk.getD (2 *
    sp1.toNat) 0#32).toNat (stk.getD (2 * sp1.toNat + 1) 0#32).toNat) : wp Γ Q X (substPoolLoopExpr
    (.var (rNA iP cP in0 cert u)) (.var (rNA iP cP in0 cert w)) (.var cW) (.var (wP + BitVec.ofNat
    64 wl.scratchOff)) (.var (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ u)) iP
    cP in0 cert)) (.var (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ w)) iP cP
    in0 cert)) (.var sp1) sciArg Jexit) mL := by
  dsimp only [substPoolLoopExpr, cj32, cj64, cA64, cLd32, cZext, cRd32]
  let sB := wP + BitVec.ofNat 64 wl.scratchOff
  have h42cap : 4 * (2 * cW.toNat) < 2 ^ 64 := by rwa [← Nat.mul_assoc]
  refine wp_loop_inv_mu (ts := [i64, i32]) (fun pr mI => SubstPoolLoopInv ⟨p, c⟩ sB
    (cpcWorkRestFrame iP cP wP in0 cert wl rm (2 * cW.toNat) ws F) stk sp1.toNat
    cW.toNat sK u w unr wnr huPD hwPD pr.1 pr.2.1 mI) (fun pr => unr.a1.toNat -
    pr.2.1.toNat) (fun _ hJI => by
      frecipe fg; exact hJI (sp1, sciArg.val, ()) mL ⟨hsciVal ▸ Nat.le_refl _, hsciVal ▸ hskLe,
        by rw [hsciVal, Nat.sub_self, Nat.add_zero], hsp1Le, stk, hsL, hmL,
        fun _ _ => ⟨rfl, rfl⟩, fun _ h1 h2 _ => absurd (hsciVal ▸ h2) (Nat.not_lt_of_ge h1)⟩)
    (fun _ pr mI hI ihI => by
      let spC := pr.1; let ciW := pr.2.1; refine SubstPoolLoopInv.elim hI fun hciLo hciLe hspCEq
        hspCLe stkC hsCL hmI hpresC hpushedC => ?_; frecipe dgh
      rcases cpcWorkRestFrame_node hctx huLt hmI with ⟨_, _, hndU⟩
      refine wp_nr_ld_a1 hndU.2 ?_; frecipe split1
      · have hciLt : ciW.toNat < unr.a1.toNat := by
          have h1 : ciW.toNat < (rNR in0 cert u).a1.toNat := hc
          rwa [hua1Eq, UInt32.toNat_toBitVec] at h1
        frecipe guard_f (hret0 hsCL hmI); have hspCLt : spC.toNat < cW.toNat := Nat.lt_of_not_ge hc;
          frecipe fg; refine wp_ld_nr_a0 hndU.2 rfl ?_
        refine wp_rd_pool_zext hRd32 hctx hndU.1 rfl (nid := u) (idx := unr.a0.toNat + ciW.toNat)
          (by rw [hua0Eq, UInt32.toNat_toBitVec]) (nALt hciLt huPD) ?_
        refine wp_store_array32 hmI (i := 2 * spC.toNat) (stk_even_addr sB spC (n8Lt hspCLt
          (Nat.le_of_lt h42cap))) (hsCL ▸ n2Lt hspCLt) fun mI1 hmI1 => ?_
        rcases cpcWorkRestFrame_node hctx hwLt hmI1 with ⟨_, _, hndW⟩
        frecipe fg; refine wp_ld_nr_a0 hndW.2 rfl ?_
        refine wp_rd_pool_zext hRd32 hctx hndW.1 rfl (nid := w) (idx := wnr.a0.toNat + ciW.toNat)
          (by rw [hwa0Eq, UInt32.toNat_toBitVec]) (nALt hciLt hwPD) ?_
        refine wp_store_array32 hmI1 (i := 2 * spC.toNat + 1) (stk_odd_addr sB spC (n8p4Lt hspCLt
          (Nat.le_of_lt h42cap))) (by rw [List.length_set, hsCL]; exact n2p1Lt hspCLt)
          fun mI2 hmI2 => ?_
        have hciSucc := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hciLt unr.a1.toBitVec.isLt)
        have hsS := bv64_add1_val_toNat (x := spC) (Nat.lt_of_le_of_lt hspCLt cW.isLt); frecipe fg
        exact ihI (spC + (1 : Val i64), ciW + (1 : Val i32), ()) mI2
          (by dsimp only; rw [hciSucc]; exact Nat.sub_lt_sub_left hciLt (Nat.lt_succ_self _))
          (substPoolLoopInv_step hciLo hciLt hspCEq hspCLt hciSucc hsS hsCL hmI2 hpresC
            hpushedC)
      · have hciEq := Nat.le_antisymm hciLe (Nat.le_of_not_lt (by
          have h1 : ¬ ciW.toNat < (rNR in0 cert u).a1.toNat := hc; rwa [hua1Eq] at h1))
        frecipe fg; exact hJspC3 (spC, ()) mI ⟨hspCLe, stkC, hsCL, hmI, substContOk_push_pool
          (spC := spC.toNat) hcont1 hskLe (hciEq ▸ hspCEq) huPD hwPD hpresC (fun i h1 h2 =>
            hpushedC i h1 (hciEq.symm ▸ h2) h2) hchildLt hmk⟩)
private noncomputable def subProlExpr (w : Val i64) (q : Val i32) (k : Val i64 → Val i64 → Tup Val
    [i32] → Tup Val [i64] → Val i32 → Tup Val [i32] → E64) : E64 := .load i64 (.var w) fun ld0 =>
    cLd64 (.var w) 16 fun ld1 => cAddr (.var ld0) (.var ld1) (.var q) fun p1 => cLd32 (.var p1.1) 4
    fun ld2 => .let_ ⟨.sub i32, (.var ld2, .imm 1, ())⟩ fun p3 => .call (as := [i64, i64, i32]) (bs
    := [i64]) "cpc_node_pool_base" (.var ld0, .var ld1, .var q, ()) fun p4 => .load i32 (.var p1.1)
    fun ld3 => cZext (.var ld3) fun p5 => cZext (.var p3.1) fun p6 => cA64 (.var p5.1) (.var p6.1)
    fun p7 => cRd32 (.var p4.1) (.var p7.1) fun p8 => k ld0 ld1 p3 p4 ld3 p8
private noncomputable def subKLoopExpr (wP stB tI iP cP qpbase : Val i64) (nvW bpoW : Val i32)
    (afterK : E64) (kClosed : Tup Cont [[i32]] → Tup Val [i32] → Val i32 → Tup Val [i32] → E64) :
    E64 := .group (sig := [[i32]]) (fun Js => .cons (fun p => cj32 .ult (.var p.1) (.var nvW) (cZext
    (.var bpoW) fun p2 => cZext (.var p.1) fun p3 => cA64 (.var p2.1) (.var p3.1) fun p4 => cRd32
    (.var qpbase) (.var p4.1) fun p5 => cAddr (.var iP) (.var cP) (.var p5.1) fun p6 => .load i32
    (.var p6.1) fun ld3 => cZext (.var p.1) fun p7 => cA64 (.var tI) (.var p7.1) fun p8 => cRd32
    (.var stB) (.var p8.1) fun p9 => cLd32 (.var wP) 108 fun ld4 => cj32 .uge (.var p9.1) (.var ld4)
    (.ret (.imm 0, ())) (cAddr (.var iP) (.var cP) (.var p9.1) fun p12 => .call (as := [i64, i64,
    i32]) (bs := [i64]) "cpc_node_spack" (.var iP, .var cP, .var p9.1, ()) fun p13 => .call (as :=
    [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (.var iP, .var cP, .var p5.1, ()) fun p14 =>
    cj64 .ne (.var p13.1) (.var p14.1) (.ret (.imm 0, ())) (.group (sig := [[]]) (fun _ => .cons
    (fun _ => kClosed Js p ld3 p9) .nil) fun Js1 => .let_ ⟨.lshr i64, (.var p13.1, .imm 32, ())⟩ fun
    pa => cj64 .eq (.var pa.1) (.imm 4) (cLd32 (.var p12.1) 12 fun ldA => cLd32 (.var p6.1) 12 fun
    ldB => cj32 .ne (.var ldA) (.var ldB) (.ret (.imm 0, ())) (.jump Js1.1 ())) (.jump Js1.1 ()))))
    afterK) .nil) fun Js => .jump Js.1 (.imm 0, ())
private noncomputable def subKClosedExpr (wP iP cP qpbase : Val i64) (bpoW : Val i32) (Js : Tup Cont
    [[i32]]) (kW va0 targW : Val i32) : E64 := .call (as := [i64, i32]) (bs := [i64])
    "cpc_term_is_closed" (.var wP, .var targW, ()) fun p17 => cj64 .eq (.var p17.1) (.imm 0) (.ret
    (.imm 0, ())) (.group (sig := [[i32]]) (fun Js2 => .cons (fun pJ => cj32 .ult (.var pJ.1) (.var
    kW) (cZext (.var bpoW) fun p20 => cZext (.var pJ.1) fun p21 => cA64 (.var p20.1) (.var p21.1)
    fun p22 => cRd32 (.var qpbase) (.var p22.1) fun p23 => cAddr (.var iP) (.var cP) (.var p23.1)
    fun p24 => .load i32 (.var p24.1) fun ld => cj32 .eq (.var ld) (.var va0) (.ret (.imm 0, ()))
    (.let_ ⟨.add i32, (.var pJ.1, .imm 1, ())⟩ fun p26 => .jump Js2.1 (.var p26.1, ()))) (.let_
    ⟨.add i32, (.var kW, .imm 1, ())⟩ fun p27 => .jump Js.1 (.var p27.1, ()))) .nil) fun Js2 =>
    .jump Js2.1 (.imm 0, ()))
private noncomputable def subAfterKExpr (w : Val i64) (inst body : Val i32) (kW : Tup Val [i64] →
    Tup Val [i64] → Tup Val [i64] → E64) : E64 := cLd64 (.var w) 40 fun ld => cLd64 (.var w) 72 fun
    ld1 => .let_ ⟨.sub i64, (.var ld, .var ld1, ())⟩ fun p => .let_ ⟨.lshr i64, (.var p.1, .imm 3,
    ())⟩ fun p => cj64 .ult (.var p.1) (.imm 4) (.ret (.imm 0, ())) (cLd64 (.var w) 72 fun ld =>
    cA64 (.var w) (.var ld) fun p3 => .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun p4 => .let_ ⟨.mul i64,
    (.var p4.1, .imm 4, ())⟩ fun p5 => cA64 (.var p3.1) (.var p5.1) fun p6 => .store (.var body)
    (.var p6.1) (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p7 => .let_ ⟨.mul i64, (.var p7.1, .imm 4,
    ())⟩ fun p8 => cA64 (.var p3.1) (.var p8.1) fun p9 => .store (.var inst) (.var p9.1) (cLd32
    (.var w) 108 fun ld => cZext (.var ld) fun p11 => .let_ ⟨.shl i64, (.var p11.1, .imm 3, ())⟩ fun
    p12 => cA64 (.var p12.1) (.imm 64) fun p13 => kW p p3 p13)))
private noncomputable def subWLoopExpr (ld ld1 scr tot : Val i64) (kV : Tup Val [i64] → Val i32 →
    Val i32 → Tup Val [i64] → Tup Cont [[i64]] → E64) (kNV : Tup Val [i64] → Val i32 → Val i32 → Tup
    Val [i64] → Tup Val [i32] → Tup Val [i32] → Tup Cont [[i64]] → Expr Val Cont [i64]) : E64 :=
    .group (sig := [[i64, i64]]) (fun Js => .cons (fun p => .group (sig := [[]]) (fun _ => .cons
    (fun _ => .group (sig := [[i64]]) (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil) fun Js =>
    cj64 .eq (.var p.1) (.imm 0) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))) .nil) fun Js1
    => cj64 .ugt (.var p.1) (.imm 0) (cj64 .ugt (.var p.2.1) (.imm 0) (.let_ ⟨.sub i64, (.var p.2.1,
    .imm 1, ())⟩ fun p3 => .let_ ⟨.sub i64, (.var p.1, .imm 1, ())⟩ fun p => .let_ ⟨.shl i64, (.var
    p.1, .imm 1, ())⟩ fun p4 => .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 => cA64 (.var scr)
    (.var p5.1) fun p6 => .load i32 (.var p6.1) fun ld2 => .let_ ⟨.shl i64, (.var p.1, .imm 1, ())⟩
    fun p7 => cA64 (.var p7.1) (.imm 1) fun p8 => .let_ ⟨.mul i64, (.var p8.1, .imm 4, ())⟩ fun p9
    => cA64 (.var scr) (.var p9.1) fun p10 => .load i32 (.var p10.1) fun ld3 => cAddr (.var ld)
    (.var ld1) (.var ld2) fun p11 => cLd32 (.var p11.1) 8 fun ld4 => .let_ ⟨.and i32, (.var ld4,
    .imm 65535, ())⟩ fun p13 => cLd32 (.var p11.1) 8 fun ld5 => .let_ ⟨.lshr i32, (.var ld5, .imm
    16, ())⟩ fun p15 => .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump Js.1 (.var p.1, .var
    p3.1, ())) .nil) fun Js2 => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_is_var_sym"
    (.var ld, .var ld1, .var ld2, ()) fun p16 => cj64 .ne (.var p16.1) (.imm 0) (kV p ld2 ld3 p11
    Js2) (kNV p ld2 ld3 p11 p13 p15 Js2)) (.jump Js1.1 ())) (.jump Js1.1 ())) .nil) fun Js => .jump
    Js.1 (.imm 1, .var tot, ())
private noncomputable def subNonVarHeadExpr (ld ld1 sp1 : Val i64) (u w : Val i32) (ua : Val i64)
    (uar : Val i32) (Js : Tup Cont [[i64]]) (kAr : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont
    [i64]) : E64 := .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump Js.1 (.var p.1, ()))
    .nil) fun Js => .group (sig := [[]]) (fun _ => .cons (fun _ => cj32 .ne (.var u) (.var w) (.ret
    (.imm 0, ())) (.jump Js.1 (.var sp1, ()))) .nil) fun Js1 => cj32 .eq (.var uar) (.imm 5) (.jump
    Js1.1 ()) (cj32 .eq (.var uar) (.imm 0) (.jump Js1.1 ()) (cj32 .eq (.var uar) (.imm 4) (.jump
    Js1.1 ()) (cAddr (.var ld) (.var ld1) (.var w) fun p => .call (as := [i64, i64, i32]) (bs :=
    [i64]) "cpc_node_spack" (.var ld, .var ld1, .var w, ()) fun p1 => cLd32 (.var p.1) 8 fun ld4 =>
    cLd32 (.var ua) 8 fun ld5 => cj32 .ne (.var ld4) (.var ld5) (.ret (.imm 0, ())) (.call (as :=
    [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (.var ld, .var ld1, .var u, ()) fun p5 => cj64
    .ne (.var p1.1) (.var p5.1) (.ret (.imm 0, ())) (.group (sig := [[]]) (fun _ => .cons (fun _ =>
    kAr Js p) .nil) fun JsA => .let_ ⟨.lshr i64, (.var p1.1, .imm 32, ())⟩ fun p7 => cj64 .eq (.var
    p7.1) (.imm 4) (cLd32 (.var p.1) 12 fun ld6 => cLd32 (.var ua) 12 fun ld7 => cj32 .ne (.var ld6)
    (.var ld7) (.ret (.imm 0, ())) (.jump JsA.1 ())) (.jump JsA.1 ()))))))
private noncomputable def substVarBranchExpr (uAddr qpbase in0Arg certArg stB tidx sp1 : Val i64)
    (nv bpo u w : Val i32) (Jexit : Cont [i64]) : E64 := .load i32 (.var uAddr) fun ld12 => .group
    (sig := [[i32, i32]]) (fun Js2 => .cons (fun p48 => cj32 .ult (.var p48.2.1) (.var nv) (cZext
    (.var bpo) fun p50 => cZext (.var p48.2.1) fun p51 => cA64 (.var p50.1) (.var p51.1) fun p52 =>
    cRd32 (.var qpbase) (.var p52.1) fun p53 => cAddr (.var in0Arg) (.var certArg) (.var p53.1) fun
    p54 => .group (sig := [[i32]]) (fun _ => .cons (fun p => .let_ ⟨.add i32, (.var p48.2.1, .imm 1,
    ())⟩ fun p55 => .jump Js2.1 (.var p.1, .var p55.1, ())) .nil) fun Js => .load i32 (.var p54.1)
    fun ld => cj32 .eq (.var ld) (.var ld12) (cZext (.var p48.2.1) fun p56 => cA64 (.var tidx) (.var
    p56.1) fun p57 => cRd32 (.var stB) (.var p57.1) fun p => cj32 .ne (.var w) (.var p.1) (.ret
    (.imm 0, ())) (.jump Js.1 (.imm 1, ()))) (.jump Js.1 (.var p48.1, ()))) (cj32 .eq (.var p48.1)
    (.imm 0) (cj32 .ne (.var u) (.var w) (.ret (.imm 0, ())) (.jump Jexit (.var sp1, ()))) (.jump
    Jexit (.var sp1, ())))) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, ())
private noncomputable def substInline2BranchExpr (uAddr wAddr sp1 cap scr : Val i64) (uop : Val i32)
    (Jexit : Cont [i64]) : E64 := .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump Jexit
    (.var p.1, ())) .nil) fun Js => cj32 .eq (.var uop) (.imm 163) (.load i32 (.var uAddr) fun ld =>
    .load i32 (.var wAddr) fun ld14 => cj32 .ne (.var ld) (.var ld14) (.ret (.imm 0, ())) (cj64 .uge
    (.var sp1) (.var cap) (.ret (.imm 0, ())) (.let_ ⟨.shl i64, (.var sp1, .imm 1, ())⟩ fun p60 =>
    .let_ ⟨.mul i64, (.var p60.1, .imm 4, ())⟩ fun p61 => cA64 (.var scr) (.var p61.1) fun p62 =>
    cLd32 (.var uAddr) 4 fun ld => .store (.var ld) (.var p62.1) (.let_ ⟨.shl i64, (.var sp1, .imm
    1, ())⟩ fun p64 => cA64 (.var p64.1) (.imm 1) fun p65 => .let_ ⟨.mul i64, (.var p65.1, .imm 4,
    ())⟩ fun p66 => cA64 (.var scr) (.var p66.1) fun p67 => cLd32 (.var wAddr) 4 fun ld => .store
    (.var ld) (.var p67.1) (cA64 (.var sp1) (.imm 1) fun p => .jump Js.1 (.var p.1, ())))))) (cA64
    (.var sp1) (.imm 2) fun p58 => cj64 .ugt (.var p58.1) (.var cap) (.ret (.imm 0, ())) (.let_
    ⟨.shl i64, (.var sp1, .imm 1, ())⟩ fun p60 => .let_ ⟨.mul i64, (.var p60.1, .imm 4, ())⟩ fun p61
    => cA64 (.var scr) (.var p61.1) fun p62 => .load i32 (.var uAddr) fun ld => .store (.var ld)
    (.var p62.1) (.let_ ⟨.shl i64, (.var sp1, .imm 1, ())⟩ fun p63 => cA64 (.var p63.1) (.imm 1) fun
    p64 => .let_ ⟨.mul i64, (.var p64.1, .imm 4, ())⟩ fun p65 => cA64 (.var scr) (.var p65.1) fun
    p66 => .load i32 (.var wAddr) fun ld => .store (.var ld) (.var p66.1) (cA64 (.var sp1) (.imm 1)
    fun p67 => .let_ ⟨.shl i64, (.var p67.1, .imm 1, ())⟩ fun p68 => .let_ ⟨.mul i64, (.var p68.1,
    .imm 4, ())⟩ fun p69 => cA64 (.var scr) (.var p69.1) fun p70 => cLd32 (.var uAddr) 4 fun ld =>
    .store (.var ld) (.var p70.1) (cA64 (.var sp1) (.imm 1) fun p72 => .let_ ⟨.shl i64, (.var p72.1,
    .imm 1, ())⟩ fun p73 => cA64 (.var p73.1) (.imm 1) fun p74 => .let_ ⟨.mul i64, (.var p74.1, .imm
    4, ())⟩ fun p75 => cA64 (.var scr) (.var p75.1) fun p76 => cLd32 (.var wAddr) 4 fun ld => .store
    (.var ld) (.var p76.1) (cA64 (.var sp1) (.imm 2) fun p => .jump Js.1 (.var p.1, ())))))))
private def SubstVarInv (bvarSym : Nat → Nat) (bv : List (Nat × Nat)) (nv uA0 wN : Nat) (mL : Mem
    64) (pr : Tup Val [i32, i32]) (mI : Mem 64) : Prop := mI = mL ∧ pr.2.1.toNat ≤ nv ∧ ((pr.1 =
    0#32 ∧ ∀ i < pr.2.1.toNat, bvarSym i ≠ uA0) ∨ (pr.1 = 1#32 ∧ (uA0, wN) ∈ bv))
private theorem wp_subst_var_branch (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has
    "cpc_node_addr" cpcNodeAddrSpec) {stB tI : BitVec 64} {qTid uW wW nvW bpoW : BitVec 32} {sWO nv
    : Nat} {RdagL RnrU : MP} {qnr : NodeRec} {targs : List UInt32} {bvarSym : Nat → Nat} {Jexit :
    Cont [i64]} (hctx : RDCtx iP cP in0 cert p rom c aS aY aN) (hmDagL : DagAt iP cP in0 cert RdagL
    mL) (hmUnr : NodeAt iP cP in0 cert uW.toNat RnrU mL) (hmL : ScrAt iP cP wP in0 cert wl rm (2 *
    cW.toNat) ws F stk mL) (hsL : stk.length = 2 * cW.toNat) (hsp1Le : sp1.toNat ≤ cW.toNat) (hcont1
    : SubstContOk ⟨p, c⟩ bv bT iT stk (sp1.toNat + 1)) (huGetD : stk.getD (2 * sp1.toNat) 0#32 = uW)
    (hwGetD : stk.getD (2 * sp1.toNat + 1) 0#32 = wW)
    (huLt : uW.toNat < p.nodes.size + c.nodesX.size)
    (hwLt : wW.toNat < p.nodes.size + c.nodesX.size) (hunr : dR p c uW.toNat = some unr) (hua0Eq :
    (rNR in0 cert uW.toNat).a0 = unr.a0.toBitVec) (huVar : dagIsVarSymNodeB ⟨p, c⟩ uW.toNat = true)
    (hnvDef : nv = qnr.a1.toNat - 1) (hqPL : qnr.a0.toNat + qnr.a1.toNat ≤ (dP p c
    qTid.toNat).size) (hqcL : ∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (dP p c
    qTid.toNat).size), ((dP p c qTid.toNat)[qnr.a0.toNat + j]'h).toNat < dN p c) (hbOf : ∀ i (hi
    : qnr.a0.toNat + i < (dP p c qTid.toNat).size) {vnr : NodeRec}, dR p c ((dP p c
    qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr → bvarSym i = vnr.a0.toNat) (hbvarsDef : bv =
    (List.range nv).map fun i => (bvarSym i, (targs.getD i 0).toNat)) (hbvarsNd : (bv.map
    Prod.fst).Nodup) (hsB4 : stB = cP + BitVec.ofNat 64 (4 * sWO)) (hcF : cP.toNat + cert.length < 2
    ^ 64) (htB : 4 * (sWO + tI.toNat + nv) ≤ cert.length) (htE : targs = ((List.range nv).map fun j
    => UInt32.ofNat (u32AtBytes cert (sWO + tI.toNat + j)))) (hnvArg : nvW.toNat = nv) (hbpoArg :
    bpoW = qnr.a0.toBitVec) (h0 : Q (0#64, ()) mL) (hJsp : ∀ xs mNext, SubstInv iP cP wP cW in0
    cert p c wl rm bT iT bv ws F xs mNext → Jexit xs mNext) : wp Γ Q X (substVarBranchExpr
    (rNA iP cP
    in0 cert uW.toNat) (PoolB iP cP in0 cert qTid.toNat) iP cP stB tI sp1 nvW bpoW uW wW Jexit) mL
    := by
  let d : DagView := ⟨p, c⟩; have hnvLeA1 : nv ≤ qnr.a1.toNat := hnvDef ▸ Nat.sub_le _ 1; dsimp only
    [substVarBranchExpr, cj32, cA64, cZext, cRd32, cAddr]; refine wp_ld_nr_a0 hmUnr rfl ?_
  frecipe fg; refine wp_loop_inv_mu (ts := [i32, i32]) (SubstVarInv bvarSym bv nv unr.a0.toNat
    wW.toNat mL) (fun pr => nv - pr.2.1.toNat) (fun _ hJI => by
      frecipe fg; exact hJI (0#32, 0#32, ()) mL ⟨rfl, Nat.zero_le _, Or.inl ⟨rfl, fun _ h =>
        absurd h (Nat.not_lt_zero _)⟩⟩) (fun _ pr mI hI ihI => by
      let foundW := pr.1; let idxW := pr.2.1; have hmIEq := hI.1; have hidxLe := hI.2.1; have
        hfI := hI.2.2; clear hI; subst hmIEq; frecipe dgh; frecipe split1
      · have hidxLt : idxW.toNat < nv := hnvArg ▸ hc; have hidxLtA1 : idxW.toNat < qnr.a1.toNat :=
          Nat.lt_of_lt_of_le hidxLt hnvLeA1; have hbtidPool : qnr.a0.toNat + idxW.toNat <
          (d.poolForNode qTid.toNat).size := nALt hidxLtA1 hqPL; refine wp_rd_pool_zext hRd32
          hctx hmDagL rfl (nid := qTid.toNat) (idx := qnr.a0.toNat + idxW.toNat)
          (by rw [hbpoArg, UInt32.toNat_toBitVec]) hbtidPool ?_
        let btid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + idxW.toNat]'hbtidPool; have hbtidLt :=
          hqcL idxW.toNat hidxLtA1 hbtidPool; frecipe fg; refine wp_call_node_addr_ctx hAddr
          hctx hmDagL rfl rfl hbtidLt (UInt32.toNat_toBitVec btid) fun bnr _ hbnr hmBnr => ?_
        have hba0Eq := nr_a0_eq hctx hbtidLt hbnr; have hbvarIdx : bvarSym idxW.toNat = bnr.a0.toNat
          := hbOf idxW.toNat hbtidPool hbnr; have hidxSucc := cpc_bv32_succ_val_toNat (x := idxW)
          (Nat.lt_of_le_of_lt hidxLtA1 qnr.a1.toBitVec.isLt); frecipe fg
        refine wp_join_same (ts := [i32]) (fun pr => (pr.1 = 0#32 ∧ ∀ i < idxW.toNat + 1, bvarSym i
          ≠ unr.a0.toNat) ∨ (pr.1 = 1#32 ∧ (unr.a0.toNat, wW.toNat) ∈ bv)) (fun _ pr hfNext => by
            frecipe dgh; frecipe fg; exact ihI (pr.1, idxW + (1 : Val i32), ()) mI
              (by dsimp only; rw [hidxSucc]; exact Nat.sub_lt_sub_left hidxLt (Nat.lt_succ_self _))
              ⟨rfl, hidxSucc ▸ hidxLt, by rwa [hidxSucc]⟩) (fun _ hJf => ?_)
        refine wp_ld_nr_a0 hmBnr rfl ?_; clear hmBnr; frecipe split1
        · have hsymEq : bvarSym idxW.toNat = unr.a0.toNat := by
            have h1 := congrArg BitVec.toNat hc
            rw [hba0Eq, hua0Eq, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at h1; rwa [hbvarIdx]
          refine wp_rd_targ_zext hRd32 rfl hsB4 hcF htB htE hidxLt (dag_to_cert hmDagL) ?_
          frecipe guard_f h0; have hwEqTarg : wW.toNat = (targs.getD idxW.toNat 0).toNat := by
            have h1 := congrArg BitVec.toNat hc; rwa [UInt32.toNat_toBitVec] at h1
          frecipe fg; exact hJf (1#32, ()) (Or.inr ⟨rfl, by
            rw [hbvarsDef, ← hsymEq, hwEqTarg]
            exact List.mem_map_of_mem (f := fun i => (bvarSym i, (targs.getD i 0).toNat))
              (List.mem_range.mpr hidxLt)⟩)
        · have hsymNe : bvarSym idxW.toNat ≠ unr.a0.toNat := by
            rw [hbvarIdx]; intro hEq; exact hc (by rw [hba0Eq, hua0Eq, UInt32.toNat_inj.mp hEq])
          frecipe fg; exact hJf (foundW, ()) (hfI.elim (fun ⟨hf0, hno⟩ => Or.inl ⟨hf0, fun i hi
            => if hilt : i < idxW.toNat then hno i hilt else (nEqNLt hilt hi) ▸ hsymNe⟩) Or.inr)
      · have hidxGe : nv ≤ idxW.toNat := hnvArg ▸ Nat.le_of_not_lt hc
        rw [Nat.le_antisymm hidxLe hidxGe] at hfI; frecipe split1
        · have hf0 : foundW = 0#32 := hc; frecipe guard_f h0; have huwEq : uW = wW := hc
          rcases hfI with ⟨_, hnoAll⟩ | ⟨hf1, _⟩
          · frecipe fg; exact hJsp (sp1, ()) mI ⟨hsp1Le, stk, hsL, hmL, substContOk_pop hcont1
              (by
                rw [huGetD, hwGetD, ← huwEq]; exact DagSubstRel.varFree huLt hunr huVar
                  (substLookup?_eq_none fun pr hpr h1 => by
                    rw [hbvarsDef] at hpr; rcases List.mem_map.mp hpr with ⟨i, hi, hEq⟩
                    exact hnoAll i (List.mem_range.mp hi) ((congrArg Prod.fst hEq).trans h1)))⟩
          · exact absurd (hf0.symm.trans hf1) (by decide)
        · rcases hfI with ⟨hf0, _⟩ | ⟨_, hmemBv⟩
          · exact absurd hf0 hc
          · frecipe fg; exact hJsp (sp1, ()) mI ⟨hsp1Le, stk, hsL, hmL, substContOk_pop hcont1
              (by
                rw [huGetD, hwGetD]; exact DagSubstRel.varBound huLt hwLt hunr huVar
                  (substLookup?_eq_some_of_nodup hbvarsNd hmemBv))⟩)
private theorem wp_stk_pair_st_a0 {s : BitVec 64} {u w : Nat} {RnrU : MP} {cont : E64} (hctx : RDCtx
    iP cP in0 cert p rom c aS aY aN) (hwLt : w < p.nodes.size + c.nodesX.size) (hm : ScrAt iP cP wP
    in0 cert wl rm (2 * cW.toNat) ws F stk mL) (hmU : NodeAt iP cP in0 cert u RnrU mL) (hs0 : 8 *
    s.toNat < 2 ^ 64) (hs1 : 8 * s.toNat + 4 < 2 ^ 64) (hi0 : 2 * s.toNat < stk.length) (hi1 : 2 *
    s.toNat + 1 < stk.length) (hk : ∀ m', ScrAt iP cP wP in0 cert wl rm (2 * cW.toNat) ws F
    ((stk.set (2 * s.toNat) (rNR in0 cert u).a0).set (2 * s.toNat + 1) (rNR in0 cert w).a0) m' → wp
    Γ Q X cont m') : wp Γ Q X (.let_ ⟨.shl i64, (.var s, .imm 1, ())⟩ fun p0 => .let_ ⟨.mul i64,
    (.var p0.1, .imm 4, ())⟩ fun p1 => cA64 (.var (wP + BitVec.ofNat 64 wl.scratchOff)) (.var p1.1)
    fun p2 => .load i32 (.var (rNA iP cP in0 cert u)) fun ld => .store (.var ld) (.var p2.1) (.let_
    ⟨.shl i64, (.var s, .imm 1, ())⟩ fun p3 => cA64 (.var p3.1) (.imm 1) fun p4 => .let_ ⟨.mul i64,
    (.var p4.1, .imm 4, ())⟩ fun p5 => cA64 (.var (wP + BitVec.ofNat 64 wl.scratchOff)) (.var p5.1)
    fun p6 => .load i32 (.var (rNA iP cP in0 cert w)) fun ld => .store (.var ld) (.var p6.1) cont))
    mL := by
  dsimp only [cA64]; c0_hfast_nogrp_nobound; refine wp_ld_nr_a0 hmU rfl (wp_store_array32 hm
    (stk_even_addr _ s hs0) hi0 fun m1 hm1 => ?_); rcases cpcWorkRestFrame_node hctx hwLt hm1 with
    ⟨_, _, hndW⟩; c0_hfast_nogrp_nobound; exact wp_ld_nr_a0 hndW.2 rfl (wp_store_array32 hm1
    (stk_odd_addr _ s hs1) (by rw [List.length_set]; exact hi1) hk)
private theorem wp_subst_pool_prelude (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    {uW wW : BitVec 32} {Rdag RnrU RnrW : MP} {k : Tup Val [i64] → Tup Val [i64] → E64} (hctx :
    RDCtx iP cP in0 cert p rom c aS aY aN) (hmDag : DagAt iP cP in0 cert Rdag mL) (hmU : NodeAt iP
    cP in0 cert uW.toNat RnrU mL) (hmW : NodeAt iP cP in0 cert wW.toNat RnrW mL) (hua1Eq : (rNR in0
    cert uW.toNat).a1 = unr.a1.toBitVec) (hwa1Eq : (rNR in0 cert wW.toNat).a1 = wnr.a1.toBitVec)
    (h0 : Q (0#64, ()) mL) (hk : unr.a1 = wnr.a1 → wp Γ Q X (k (PoolB iP cP in0 cert uW.toNat, ())
    (PoolB iP cP in0 cert wW.toNat, ())) mL) : wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64])
    "cpc_node_pool_base" (.var iP, .var cP, .var uW, ()) fun pu => .call (as := [i64, i64, i32]) (bs
    := [i64]) "cpc_node_pool_base" (.var iP, .var cP, .var wW, ()) fun pw => cLd32 (.var (rNA iP cP
    in0 cert uW.toNat)) 4 fun lu => cLd32 (.var (rNA iP cP in0 cert wW.toNat)) 4 fun lw => cj32 .ne
    (.var lu) (.var lw) (.ret (.imm 0, ())) (k pu pw)) mL := by
  dsimp only [cLd32, cj32]
  refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDag rfl rfl rfl ?_
  refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDag rfl rfl rfl ?_
  exact wp_nr_ld_a1 hmU (wp_nr_ld_a1 hmW (wp_cmp_ne_var_ret0 h0 fun hc => hk
    (UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc))))
private noncomputable def subArDispRestExpr (iP cP sp1 cap scr : Val i64) (u w : Val i32)
    (ua wa : Val i64) (uop uar : Val i32) (J0 : Cont [i64]) : E64 :=
  .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump J0 (.var p.1, ())) .nil) fun J1 =>
  cj32 .eq (.var uar) (.imm 1)
    (cLd32 (.var ua) 4 fun l1 => cLd32 (.var wa) 4 fun l2 => cj32 .ne (.var l1) (.var l2)
      (.ret (.imm 0, ())) (cj64 .uge (.var sp1) (.var cap) (.ret (.imm 0, ()))
        (.let_ ⟨.shl i64, (.var sp1, .imm 1, ())⟩ fun p0 => .let_ ⟨.mul i64, (.var p0.1, .imm 4,
          ())⟩ fun p1 => cA64 (.var scr) (.var p1.1) fun p2 => .load i32 (.var ua) fun ld =>
          .store (.var ld) (.var p2.1) (.let_ ⟨.shl i64, (.var sp1, .imm 1, ())⟩ fun p3 => cA64
          (.var p3.1) (.imm 1) fun p4 => .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 => cA64
          (.var scr) (.var p5.1) fun p6 => .load i32 (.var wa) fun ld => .store (.var ld) (.var
          p6.1) (cA64 (.var sp1) (.imm 1) fun p7 => .jump J1.1 (.var p7.1, ()))))))
    (.group (sig := [[i64]]) (fun _ => .cons (fun p => .jump J1.1 (.var p.1, ())) .nil) fun J2 =>
    cj32 .eq (.var uar) (.imm 2) (substInline2BranchExpr ua wa sp1 cap scr uop J2.1)
      (.group (sig := [[i64]]) (fun _ => .cons (fun p => .jump J2.1 (.var p.1, ())) .nil) fun J3 =>
      cj32 .eq (.var uar) (.imm 6)
        (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base" (.var iP, .var cP, .var u,
          ()) fun pu => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base" (.var iP,
          .var cP, .var w, ()) fun pw => cLd32 (.var ua) 4 fun lu => cLd32 (.var wa) 4 fun lw =>
          cj32 .ne (.var lu) (.var lw) (.ret (.imm 0, ())) (cLd32 (.var ua) 4 fun lu2 => cj32 .ult
          (.var lu2) (.imm 2) (.ret (.imm 0, ())) (substPool0EqExpr (.var ua) (.var pu.1) (.var wa)
          (.var pw.1) (substPoolLoopExpr (.var ua) (.var wa) (.var cap) (.var scr) (.var pu.1)
          (.var pw.1) (.var sp1) (.imm 1) J3.1))))
        (cj32 .eq (.var uar) (.imm 3) (cj32 .ne (.var uop) (.imm 160) (cj32 .ne (.var uop) (.imm
          161) (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base" (.var iP, .var cP,
          .var u, ()) fun pu => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base"
          (.var iP, .var cP, .var w, ()) fun pw => cLd32 (.var ua) 4 fun lu => cLd32 (.var wa) 4
          fun lw => cj32 .ne (.var lu) (.var lw) (.ret (.imm 0, ())) (.group (sig := [[i32]]) (fun
          _ => .cons (fun p => substPoolLoopExpr (.var ua) (.var wa) (.var cap) (.var scr) (.var
          pu.1) (.var pw.1) (.var sp1) (.var p.1) J3.1) .nil) fun Jsci => cj32 .eq (.var uop) (.imm
          164) (substPool0EqExpr (.var ua) (.var pu.1) (.var wa) (.var pw.1) (.jump Jsci.1 (.imm 1,
          ()))) (.jump Jsci.1 (.imm 0, ())))) (.ret (.imm 0, ()))) (.ret (.imm 0, ()))) (.ret (.imm
          0, ())))))
private theorem cpc_check_subst_iter_body_eq (wP : Val i64) (qTid iT : Val i32) (stB tI : Val i64) :
    cpc_check_subst_iter_body Val Cont (wP, qTid, iT, stB, tI, ()) =
    subProlExpr wP qTid fun ld0 ld1 p3 p4 ld3 p8 => subKLoopExpr wP stB tI ld0 ld1 p4.1 p3.1 ld3
      (subAfterKExpr wP iT p8.1 fun pCap pScr pTot => subWLoopExpr ld0 ld1 pScr.1 pTot.1 (fun sp1 u
        w ua Jsp => substVarBranchExpr ua.1 p4.1 ld0 ld1 stB tI sp1.1 p3.1 ld3 u w Jsp.1) (fun sp1 u
        w ua uop uar Jsp => subNonVarHeadExpr ld0 ld1 sp1.1 u w ua.1 uar.1 Jsp (fun Jsp2 wa =>
        subArDispRestExpr ld0 ld1 sp1.1 pCap.1 pScr.1 u w ua.1 wa.1 uop.1 uar.1 Jsp2.1))) (fun Js p
        va0 p9 => subKClosedExpr wP ld0 ld1 p4.1 ld3 Js p.1 va0 p9.1) := rfl
private theorem wp_subst_inline2_branch {u w : Nat} {RnrU RnrW : MP} {Jexit : Cont [i64]} (hctx :
    RDCtx iP cP in0 cert p rom c aS aY aN) (huLt : u < p.nodes.size + c.nodesX.size) (hwLt : w <
    p.nodes.size + c.nodesX.size) (hunr : dR p c u = some unr) (hwnr : dR p c w = some wnr)
    (huNotVar : dagIsVarSymNodeB ⟨p, c⟩ u = false) (hmUnr : NodeAt iP cP in0 cert u RnrU mL) (hmWnr
    : NodeAt iP cP in0 cert w RnrW mL) (hmL : ScrAt iP cP wP in0 cert wl rm (2 * cW.toNat) ws F stk
    mL) (hsL : stk.length = 2 * cW.toNat) (hsp1Le : sp1.toNat ≤ cW.toNat) (h8cF : 8 * cW.toNat < 2 ^
    64) (hcont1 : SubstContOk ⟨p, c⟩ bv bT iT stk (sp1.toNat + 1)) (huGetD : (stk.getD (2 *
    sp1.toNat) 0#32).toNat = u) (hwGetD : (stk.getD (2 * sp1.toNat + 1) 0#32).toNat = w) (hua0Eq :
    (rNR in0 cert u).a0 = unr.a0.toBitVec) (hua1Eq : (rNR in0 cert u).a1 = unr.a1.toBitVec) (hwa0Eq
    : (rNR in0 cert w).a0 = wnr.a0.toBitVec) (hwa1Eq : (rNR in0 cert w).a1 = wnr.a1.toBitVec)
    (huopIff : ∀ opC : UInt16, ((rNR in0 cert u).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 opC.toNat ↔
    unr.op = opC) (huar2 : unr.ar = .inline2) (hwuOpAr : wnr.ar = unr.ar ∧ wnr.op = unr.op) (hwuSort
    : dS p c w = dS p c u) (hret0 : ∀ {m' : Mem 64} {stk' : L32}, stk'.length = 2 * cW.toNat → ScrAt
    iP cP wP in0 cert wl rm (2 * cW.toNat) ws F stk' m' → Q (0#64, ()) m') (hJspC2 : ∀ xs mNext,
    SubstInv iP cP wP cW in0 cert p c wl rm bT iT bv ws F xs mNext → Jexit xs mNext) : wp Γ Q X
    (substInline2BranchExpr (rNA iP cP in0 cert u) (rNA iP cP in0 cert w) sp1 cW (wP + BitVec.ofNat
    64 wl.scratchOff) ((rNR in0 cert u).op_ar &&& 0xFFFF#32) Jexit) mL := by
  let d : DagView := ⟨p, c⟩; have h42cap : 4 * (2 * cW.toNat) < 2 ^ 64 := by rwa [← Nat.mul_assoc]
  have hwar2 : wnr.ar = .inline2 := hwuOpAr.1.trans huar2; have huInl2B := nr_inl2_bounds hctx huLt
    hunr huar2; have hwInl2B := nr_inl2_bounds hctx hwLt hwnr hwar2; dsimp only
    [substInline2BranchExpr, cj32, cj64, cA64, cLd32]; refine wp_peel_p_i64 hJspC2 fun _ hJspC2T =>
    ?_; frecipe split1
  · have huopT : unr.op = dtTOp := (huopIff _).mp hc; have hwopT : wnr.op = dtTOp := hwuOpAr.2.trans
      huopT; have hua1Lt : unr.a1.toNat < d.nNodes := huInl2B.elim (fun h => Nat.lt_trans h.2.2.2
      huLt) (fun h => absurd huopT h.1); have hwa1Lt : wnr.a1.toNat < d.nNodes := hwInl2B.elim (fun
      h => Nat.lt_trans h.2.2.2 hwLt) (fun h => absurd hwopT h.1); refine wp_ld_nr_a0 hmUnr rfl ?_;
      refine wp_ld_nr_a0 hmWnr rfl ?_
    frecipe guard_f (hret0 hsL hmL); have ha0EqUW : unr.a0 = wnr.a0 := UInt32.toBitVec_inj.mp
      (by rw [← hua0Eq, ← hwa0Eq]; exact hc); frecipe guard_f (hret0 hsL hmL); have hsp1Lt :=
      Nat.lt_of_not_ge hc; frecipe fg; refine wp_ld_nr_a1 hmUnr rfl (wp_store_array32 hmL
      (stk_even_addr _ sp1 (n8Lt hsp1Lt (Nat.le_of_lt h42cap))) (hsL ▸ n2Lt hsp1Lt) fun m1 hm1 =>
      ?_); rcases cpcWorkRestFrame_node hctx hwLt hm1 with ⟨_, _, hndW⟩; frecipe fg; refine
      wp_ld_nr_a1 hndW.2 rfl (wp_store_array32 hm1 (stk_odd_addr _ sp1 (n8p4Lt hsp1Lt (Nat.le_of_lt
      h42cap))) (by rw [List.length_set, hsL]; exact n2p1Lt hsp1Lt) fun mL2 hmL2 => ?_)
    have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1Lt cW.isLt); frecipe fg
    exact hJspC2T (sp1 + (1 : Val i64), ()) mL2 ⟨hsp1Succ ▸ hsp1Lt, _,
      by rw [List.length_set, List.length_set, hsL], hmL2, substContOk_push1 hcont1 hsp1Succ
      (hsL ▸ Nat.mul_le_mul_left 2 hsp1Lt) hua1Eq hwa1Eq hua1Lt hwa1Lt fun hscr => by
        rw [huGetD, hwGetD]; exact DagSubstRel.dtTester huLt hwLt hunr hwnr huNotVar huar2 hwar2
          huopT hwuOpAr.2 hwuSort ha0EqUW hscr⟩
  · have huopNT : unr.op ≠ dtTOp := fun he => hc ((huopIff _).mpr he)
    have hwopNT : wnr.op ≠ dtTOp := by rwa [hwuOpAr.2]
    have hu01Lt : unr.a0.toNat < d.nNodes ∧ unr.a1.toNat < d.nNodes := huInl2B.elim (fun h => absurd
      h.1 huopNT) (fun h => ⟨Nat.lt_trans h.2.1 huLt, Nat.lt_trans h.2.2 huLt⟩); have hw01Lt :
      wnr.a0.toNat < d.nNodes ∧ wnr.a1.toNat < d.nNodes := hwInl2B.elim (fun h => absurd h.1 hwopNT)
      (fun h => ⟨Nat.lt_trans h.2.1 hwLt, Nat.lt_trans h.2.2 hwLt⟩);
      frecipe guard_f (hret0 hsL hmL); have hcapLe64 : cW.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (a := 8) h8cF : cW.toNat < 2 ^
      61)) 2) (by decide); have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right hsp1Le 1) (Nat.lt_trans (Nat.lt_succ_self _) hcapLe64)); have hsp1Add2
      := bv64_add2_val_toNat (x := sp1) (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsp1Le 2)
      hcapLe64); have hsp2Le : sp1.toNat + 2 ≤ cW.toNat := Nat.le_of_not_lt (hsp1Add2 ▸ hc); have
      hsp1p1LtCap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsp2Le; have hsp1Lt := Nat.lt_trans
      (Nat.lt_succ_self _) hsp1p1LtCap; refine wp_stk_pair_st_a0 hctx hwLt hmL hmUnr (n8Lt hsp1Lt
      (Nat.le_of_lt h42cap)) (n8p4Lt hsp1Lt (Nat.le_of_lt h42cap)) (hsL ▸ n2Lt hsp1Lt) (hsL ▸ n2p1Lt
      hsp1Lt) fun mL2 hmL2 => ?_; rcases cpcWorkRestFrame_node hctx huLt hmL2 with ⟨_, _, hndU2⟩
    frecipe fg; refine wp_ld_nr_a1 hndU2.2 rfl (wp_store_array32 hmL2 (stk_even_addr _ (sp1 + (1 :
      Val i64)) (hsp1Add1.symm ▸ n8Lt hsp1p1LtCap (Nat.le_of_lt h42cap)))
      (by rw [List.length_set, List.length_set, hsL, hsp1Add1]; exact n2Lt hsp1p1LtCap)
      fun mL3 hmL3 => ?_)
    rcases cpcWorkRestFrame_node hctx hwLt hmL3 with ⟨_, _, hndW3⟩; frecipe fg
    refine wp_ld_nr_a1 hndW3.2 rfl (wp_store_array32 hmL3 (stk_odd_addr _ (sp1 + (1 : Val i64))
      (hsp1Add1.symm ▸ n8p4Lt hsp1p1LtCap (Nat.le_of_lt h42cap)))
      (by
        rw [List.length_set, List.length_set, List.length_set, hsL, hsp1Add1]
        exact n2p1Lt hsp1p1LtCap)
      fun mL4 hmL4 => ?_); rw [hsp1Add1] at hmL4; frecipe fg
    exact hJspC2T (sp1 + (2 : Val i64), ()) mL4 ⟨hsp1Add2 ▸ hsp2Le, _,
      by rw [List.length_set, List.length_set, List.length_set, List.length_set, hsL], hmL4,
      substContOk_push2 hcont1 hsp1Add2 (hsL ▸ Nat.mul_le_mul_left 2 hsp2Le) hua0Eq hwa0Eq hua1Eq
      hwa1Eq hu01Lt.1 hw01Lt.1 hu01Lt.2 hw01Lt.2 fun hc0 hc1 => by
        rw [huGetD, hwGetD]; exact DagSubstRel.inline2 huLt hwLt hunr hwnr huNotVar huar2 hwar2
          huopNT hwuOpAr.2 hwuSort hc0 hc1⟩
private def SubstKLoopInv (iP cP wP : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert)
    (wl : WorkLayout) (rm qTidN : Nat) (qnr : NodeRec) (targs : List UInt32) (bvarSym : Nat → Nat)
    (ws : CpcWork) (F : MP) (hqge2 : 2 ≤ qnr.a1.toNat) (hqPD : qnr.a0.toNat + qnr.a1.toNat ≤
    (dP p c qTidN).size) (pr : Tup Val [i32]) (mK : Mem 64) : Prop :=
  ∃ _hkLe0 : pr.1.toNat ≤ qnr.a1.toNat - 1, (bytes iP in0 ⋆ bytes cP cert ⋆ CpcWork.At wP wl rm ws
    ⋆ F) mK ∧ (∀ i (hi : i < pr.1.toNat), (targs.getD i 0).toNat < dN p c ∧ dS p c (targs.getD i
    0).toNat = dS p c ((dP p c qTidN)[qnr.a0.toNat + i]'(nALt (Nat.lt_trans (Nat.lt_of_lt_of_le hi
    _hkLe0) (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide))) hqPD)).toNat ∧
    DagTermIsClosed ⟨p, c⟩ (targs.getD i 0).toNat) ∧ (∀ i j, i < j → j < pr.1.toNat → bvarSym i ≠
    bvarSym j)
private theorem wp_call_term_is_closed {m : Mem 64} (hClosed : Γ.Has "cpc_term_is_closed"
    cpcTermIsClosedSpec) {iL cL wL : BitVec 64} {tid : BitVec 32} {k : Tup Val [i64] → E64} (hctx :
    RDCtx iP cP in0 cert p rom c aS aY aN) (hwFit : wP.toNat + wL.toNat < 2 ^ 64) (hwlLe : (WL p
    c).totalBytes ≤ wL.toNat) (hstEq : ws.state = mkExpectedCpcState iP iL cP cL wP wL p c
    ws.state.cur_depth) (htLt : tid.toNat < p.nodes.size + c.nodesX.size) (hm : MemW iP cP wP wL in0
    cert p c ws F m) (hk : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) → MemW iP cP wP wL
    in0 cert p c ws F m' → (r = 1#64 → DagTermIsClosed ⟨p, c⟩ tid.toNat) → wp Γ Q X (k (r, ())) m')
    : wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "cpc_term_is_closed" (.var wP, .var tid, ())
    k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hClosed
  exact ⟨iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aY, aN, ws, F, hctx, hwFit, hwlLe, hstEq,
    htLt, hm, hk⟩
private theorem wp_subst_k_loop {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hRd32
    : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hClosed :
    Γ.Has "cpc_term_is_closed" cpcTermIsClosedSpec) {iL cL wL stB tI qPb : BitVec 64} {qTid nvW bpoW
    : BitVec 32} {qnr : NodeRec} {targs : List UInt32} {bvarSym : Nat → Nat} {afterK : E64} (hctx :
    RDCtx iP cP in0 cert p rom c aS aY aN) (hwFit : wP.toNat + wL.toNat < 2 ^ 64) (hwlLe : (WL p
    c).totalBytes ≤ wL.toNat) (hstEq : ws.state = mkExpectedCpcState iP iL cP cL wP wL p c
    ws.state.cur_depth) (hsB4 : stB = cP + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4))) (hcF
    : cP.toNat + cert.length < 2 ^ 64) (hqLt : qTid.toNat < p.nodes.size + c.nodesX.size) (hqnr : dR
    p c qTid.toNat = some qnr) (hqge2 : 2 ≤ qnr.a1.toNat) (hqPD : qnr.a0.toNat + qnr.a1.toNat ≤
    (dP p c qTid.toNat).size) (hqcL : ∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (dP
    p c qTid.toNat).size), ((dP p c qTid.toNat)[qnr.a0.toNat + j]'h).toNat < dN p c) (hbOf : ∀ i
    (hi : qnr.a0.toNat + i < (dP p c qTid.toNat).size) {vnr : NodeRec}, dR p c ((dP p c
    qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr → bvarSym i = vnr.a0.toNat) (htB : 4 *
    (c.header.layout.stepOff / 4 + tI.toNat + (qnr.a1.toNat - 1)) ≤ cert.length) (htE : targs =
    ((List.range (qnr.a1.toNat - 1)).map fun j => UInt32.ofNat (u32AtBytes cert
    (c.header.layout.stepOff / 4 + tI.toNat + j)))) (hqPb : qPb = PoolB iP cP in0 cert qTid.toNat)
    (hnvW : nvW = (rNR in0 cert qTid.toNat).a1 - 1#32) (hbpoW : bpoW = (rNR in0 cert qTid.toNat).a0)
    (hm : MemW iP cP wP wL in0 cert p c ws F m) (hr0W : ∀ {mCur : Mem 64}, MemW iP cP wP wL in0 cert
    p c ws F mCur → Q (0#64, ()) mCur) (hafter : ∀ {mK : Mem 64}, MemW iP cP wP wL in0 cert p c ws F
    mK → (∀ i (hi : i < qnr.a1.toNat - 1), (targs.getD i 0).toNat < dN p c ∧ dS p c (targs.getD i
    0).toNat = dS p c ((dP p c qTid.toNat)[qnr.a0.toNat + i]'(nALt (Nat.lt_trans hi (Nat.sub_lt
    (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide))) hqPD)).toNat ∧ DagTermIsClosed ⟨p, c⟩
    (targs.getD i 0).toNat) → (∀ i j, i < j → j < qnr.a1.toNat - 1 → bvarSym i ≠ bvarSym j) → wp Γ Q
    X afterK mK) : wp Γ Q X (subKLoopExpr wP stB tI iP cP qPb nvW bpoW afterK (fun Js p ld3 p9 =>
    subKClosedExpr wP iP cP qPb bpoW Js p.1 ld3 p9.1)) m := by
  let d : DagView := ⟨p, c⟩; let wl := WL p c; let rm := wL.toNat - wl.scratchOff; let sWO :=
    c.header.layout.stepOff / 4; let nv := qnr.a1.toNat - 1; let targAt (i : Nat) : Nat :=
    (targs.getD i 0).toNat; have hsortInj := (hctx.2.2.2.2.2 rfl).2; have hc64 : cert.length < 2 ^
    64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcF; have hnvLtA1 : nv < qnr.a1.toNat :=
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide); have hstTotNodes :=
    (cpc_workScratch_setup hctx hwlLe hstEq).2.2.2.2.2.2.1; have ha0E := nr_a0_eq hctx hqLt hqnr;
    have ha1E := nr_a1_eq hctx hqLt hqnr; have hqa1Lt32 : qnr.a1.toNat < 2 ^ 32 :=
    qnr.a1.toBitVec.isLt; have hnvNat : nvW.toNat = nv := hnvW ▸ u32Sub1 ha1E (Nat.le_trans
    (by decide) hqge2); have hbpoEq : bpoW = qnr.a0.toBitVec := hbpoW.trans ha0E; refine
    wp_let_tail fun kClosed hkClosed => ?_
  dsimp only [subKLoopExpr, cj32, cj64, cA64, cLd32, cZext,
    cRd32, cAddr]
  refine wp_loop_inv_mu (ts := [i32]) (SubstKLoopInv iP cP wP in0 cert p c wl rm qTid.toNat qnr
    targs bvarSym ws F hqge2 hqPD) (fun pr => nv - pr.1.toNat) (fun JK hJK => by
      frecipe fg; exact hJK (0#32, ()) m ⟨Nat.zero_le _, hm, fun _ h => absurd h
        (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun JK pr mK hK ihK => ?_)
  let kW := pr.1; rcases hK with ⟨hkLe, hK2⟩; have hmK := hK2.1; have hprevT := hK2.2.1; have
    hprevNd := hK2.2.2; clear hK2 hm; frecipe dg; frecipe split1
  · have hkLt : kW.toNat < nv := hnvNat ▸ hc; have hkLtA1 : kW.toNat < qnr.a1.toNat := Nat.lt_trans
      hkLt hnvLtA1; have hkPool : qnr.a0.toNat + kW.toNat < (d.poolForNode qTid.toNat).size := nALt
      hkLtA1 hqPD; have hDK : DagAt iP cP in0 cert (CpcWork.At wP wl rm ws ⋆ F) mK :=
      memW_to_dag hmK; have hmCertK : (bytes cP cert ⋆ (bytes iP in0 ⋆ CpcWork.At wP wl rm ws ⋆ F))
      mK := memW_to_cert hmK; refine wp_rd_pool_zext hRd32 hctx hDK hqPb (nid := qTid.toNat) (idx
      := qnr.a0.toNat + kW.toNat) (by rw [hbpoEq, UInt32.toNat_toBitVec]) hkPool ?_
    let vtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + kW.toNat]'hkPool; have hvL : vtid.toNat
      < p.nodes.size + c.nodesX.size := hqcL kW.toNat hkLtA1 hkPool; frecipe fg; refine
      wp_call_node_addr_ctx hAddr hctx hDK rfl rfl hvL (UInt32.toNat_toBitVec vtid) fun vnr _
      hvnr hmVnr => ?_; have hva0 := nr_a0_eq hctx hvL hvnr; frecipe ld_nr hmVnr; have hbK :
      bvarSym kW.toNat = vnr.a0.toNat := hbOf kW.toNat hkPool hvnr; refine wp_rd_targ_zext hRd32
      rfl hsB4 hcF htB htE hkLt hmCertK ?_; rcases cpcWork_focus_state hmK with ⟨_, hmStK⟩
    refine wp_st_ld_u32 108 hmStK (by decide) ws.state.slice_total_nodes ?_; clear hmStK
    frecipe guard_f (hr0W hmK)
    have htkLt : targAt kW.toNat < p.nodes.size + c.nodesX.size := by
      have h1 : ¬ ws.state.total_nodes.toNat ≤ (targs.getD kW.toNat 0).toBitVec.toNat := hc
      rw [hstTotNodes, UInt32.toNat_toBitVec] at h1; exact Nat.lt_of_not_ge h1
    frecipe fg; refine wp_call_node_addr_ctx hAddr hctx hDK rfl rfl htkLt (UInt32.toNat_toBitVec
      (targs.getD kW.toNat 0)) fun _ _ _ hmTnr => ?_; frecipe fg; refine wp_call_spack_ctx hSpack
      hctx hDK rfl rfl htkLt (UInt32.toNat_toBitVec (targs.getD kW.toNat 0)) fun _ => ?_; frecipe
      fg; refine wp_call_spack_ctx hSpack hctx hDK rfl rfl hvL (UInt32.toNat_toBitVec vtid)
      fun _ => ?_; refine wp_spack_arr_sort hmTnr hmVnr (hr0W hmK) fun hspEq harrK => ?_
    clear hmTnr
      hmVnr; have hsortK := rawNodeSpack_inj_of_sortInj hctx hsortInj htkLt hvL hspEq harrK; rw
      [← hkClosed]; clear hkClosed; dsimp only [subKClosedExpr, cj32, cj64, cA64, cZext, cRd32,
      cAddr]; refine wp_call_term_is_closed hClosed hctx hwFit hwlLe hstEq
      (by rw [UInt32.toNat_toBitVec]; exact htkLt) hmK fun rCl mK' hrCl01 hmK' hrClOk => ?_; clear
      hmK hDK hmCertK; frecipe guard_f (hr0W hmK')
    have hclK : DagTermIsClosed d (targAt kW.toNat) := by
      have h := hrClOk (hrCl01.resolve_left hc); rwa [UInt32.toNat_toBitVec] at h
    have hDK' : DagAt iP cP in0 cert (CpcWork.At wP wl rm ws ⋆ F) mK' := memW_to_dag hmK'; frecipe
      fg; refine wp_loop_inv_mu (ts := [i32]) (fun pr mJ => mJ = mK' ∧ pr.1.toNat ≤ kW.toNat ∧ ∀ i <
      pr.1.toNat, bvarSym i ≠ bvarSym kW.toNat) (fun pr => kW.toNat - pr.1.toNat) (fun JJ hJJ => by
        frecipe fg; exact hJJ (0#32, ()) mK' ⟨rfl, Nat.zero_le _, fun _ h => absurd h
          (Nat.not_lt_zero _)⟩) (fun JJ pr mJ hJ ihJ => ?_)
    let jW := pr.1; have hmJEq := hJ.1; have hjLe := hJ.2.1; have hjDisj := hJ.2.2; clear hJ; subst
      hmJEq; frecipe dg; frecipe split1
    · have hjLt : jW.toNat < kW.toNat := hc; have hjLtA1 := Nat.lt_trans hjLt hkLtA1; have hjPool :=
        nALt hjLtA1 hqPD; frecipe fg; refine wp_call_rd_pool_at hRd32 hctx hDK' hqPb (idx :=
        qnr.a0.toNat + jW.toNat) ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hbpoEq,
        UInt32.toNat_toBitVec])) hjPool ?_; let jtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat +
        jW.toNat]'hjPool; have hjL := hqcL jW.toNat hjLtA1 hjPool; frecipe fg; refine
        wp_call_node_addr_ctx hAddr hctx hDK' rfl rfl hjL (UInt32.toNat_toBitVec jtid) fun jnr
        _ hjnr hmJnr => ?_; have hja0 := nr_a0_eq hctx hjL hjnr; frecipe ld_nr hmJnr; clear
        hmJnr; frecipe guard_f (hr0W hmK')
      have hbvarJNe : bvarSym jW.toNat ≠ bvarSym kW.toNat := by
        rw [hbOf jW.toNat hjPool hjnr, hbK]; intro hEq
        exact hc (by rw [hja0, hva0, UInt32.toNat_inj.mp hEq])
      have hjSucc := cpc_bv32_succ_val_toNat (x := jW) (Nat.lt_of_le_of_lt hjLt kW.isLt); frecipe fg
      exact ihJ (jW + (1 : Val i32), ()) mJ
        (by dsimp only; rw [hjSucc]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
        ⟨rfl, hjSucc ▸ hjLt, fun i hi => if hilt : i < jW.toNat then hjDisj i hilt else
          (nEqNLt hilt (hjSucc ▸ hi)) ▸ hbvarJNe⟩
    · have hjGe := Nat.le_of_not_lt hc; have hkSucc := cpc_bv32_succ_val_toNat (x := kW)
        (Nat.lt_of_le_of_lt hkLtA1 hqa1Lt32); frecipe fg
      exact ihK (kW + (1 : Val i32), ()) mJ
        (by dsimp only; rw [hkSucc]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
        ⟨hkSucc ▸ hkLt, hmK', fun i hi => if hilt : i < kW.toNat then hprevT i hilt else
          (by have h := nEqNLt hilt (hkSucc ▸ hi); subst h; exact ⟨htkLt, hsortK, hclK⟩),
         fun i j hij hjk => if hjlt : j < kW.toNat then hprevNd i j hij hjlt else
          (nEqNLt hjlt (hkSucc ▸ hjk)) ▸
          hjDisj i (Nat.lt_of_lt_of_le (nEqNLt hjlt (hkSucc ▸ hjk) ▸ hij) hjGe)⟩
  · have hkEqNv : kW.toNat = nv :=
      Nat.le_antisymm hkLe (by rw [← hnvNat]; exact Nat.le_of_not_lt hc)
    rw [hkEqNv] at hprevNd; exact hafter hmK (fun i hi => hprevT i (hkEqNv.symm ▸ hi)) hprevNd
end SubstDagPriv
public theorem cpc_check_subst_iter_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has "cpc_rd_u32"
    cpcRdU32Spec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hClosed : Γ.Has
    "cpc_term_is_closed" cpcTermIsClosedSpec) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) : ∀ xs m Q X, cpcCheckSubstIterSpec xs m Q X → Func.wp Γ
    cpc_check_subst_iter_body xs m Q X := by
  rintro ⟨wP, qTid, iT, stB, tI, ⟨⟩⟩ m Q X ⟨iP, iL, cP, cL,
    wL, in0, cert, p, rom, c, aS, aY, aN, ws, qnr, targs, F, hSp⟩
  have hctx := hSp.1; have hwFit := hSp.2.1; have hwlLe := hSp.2.2.1; have hstEq := hSp.2.2.2.1;
    have hsB := hSp.2.2.2.2.1; have hqLt := hSp.2.2.2.2.2.1; have hiL := hSp.2.2.2.2.2.2.1; have
    hqnr := hSp.2.2.2.2.2.2.2.1; have hqar := hSp.2.2.2.2.2.2.2.2.1; have hqop :=
    hSp.2.2.2.2.2.2.2.2.2.1; have hqge2 := hSp.2.2.2.2.2.2.2.2.2.2.1; have htB :=
    hSp.2.2.2.2.2.2.2.2.2.2.2.1; have htE := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1; have hm :=
    hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hQ := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2; clear hSp; have
    hsortInj := (hctx.2.2.2.2.2 rfl).2; let d : DagView := ⟨p, c⟩; let wl := WL p c; let rm :=
    wL.toNat - wl.scratchOff; let sWO := c.header.layout.stepOff / 4; let nv := qnr.a1.toNat - 1;
    have hws := (cpc_workScratch_setup hctx hwlLe hstEq).2; have hstIn0 := hws.1; have hws := hws.2;
    have hstCert := hws.1; have hws := hws.2; have hstWorkLen := hws.1; have hws := hws.2.2; have
    hstScrOff := hws.1; have hws := hws.2.2.2; have hr64 := hws.1; have hcap3Val := hws.2.2;
    clear hws; have hqb := quant_binders_of_rawDagCtx hctx hqLt hqnr hqar hqop hqge2; have hqPL
    := hqb.1; have hqcL := hqb.2.1; have hqvarB := hqb.2.2; clear hqb; have hqPD :
    qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid.toNat).size := hqPL
  have hcF : cP.toNat + cert.length < 2 ^ 64 := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
  have hsB4 : stB = cP + BitVec.ofNat 64 (4 * sWO) := by
    have h8 : 4 ∣ c.header.layout.stepOff := Nat.dvd_trans (by decide : 4 ∣ 8)
      (Nat.dvd_of_mod_eq_zero (Wire.align8_mod _)); rw [hsB, Nat.mul_div_cancel' h8]
  have hnvLtA1 : nv < qnr.a1.toNat := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hqge2) (by decide)
  let bvarSym (i : Nat) : Nat := match (d.poolForNode qTid.toNat)[qnr.a0.toNat + i]? with
    | some vtid => match d.nodeRec? vtid.toNat with | some vnr => vnr.a0.toNat | none => 0
    | none => 0
  have hbOf : ∀ i (hi : qnr.a0.toNat + i < (d.poolForNode qTid.toNat).size) {vnr : NodeRec},
      d.nodeRec? ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr → bvarSym i =
      vnr.a0.toNat := fun i hi _ h => by
    dsimp only [bvarSym, d]; rw [Array.getElem?_eq_getElem hi]; dsimp only; rw [h]
  let bv := (List.range nv).map fun i => (bvarSym i, (targs.getD i 0).toNat)
  have hr0W : ∀ {mCur : Mem 64}, MemW iP cP wP wL in0 cert p c ws F mCur → Q (0#64, ()) mCur :=
    fun hmC => hQ 0#64 _ (Or.inl rfl) hmC (fun h => absurd h (by decide))
  rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩; have hD0 : DagAt iP cP in0 cert (CpcWork.At wP wl
    rm ws ⋆ F) m := memW_to_dag hm; unfold Func.wp; rw [cpc_check_subst_iter_body_eq]
  dsimp only [subProlExpr, cLd64, cLd32, cA64, cZext,
    cRd32, cAddr]; refine wp_st_ld_0 hmSt0 hstIn0 (wp_st_ld_u64 16 hmSt0 (by decide)
    ws.state.slice_cert_ptr hstCert ?_); clear hmSt0; frecipe fg; refine wp_call_node_addr_ctx hAddr
    hctx hD0 rfl rfl hqLt rfl fun _ _ _ hmQnr0 => ?_; have ha0E := nr_a0_eq hctx hqLt hqnr; have
    ha1E := nr_a1_eq hctx hqLt hqnr; frecipe ld_nr hmQnr0; have hnvNat := u32Sub1 ha1E
    (Nat.le_trans (by decide) hqge2); frecipe fg; refine wp_call_pool_base_ctx hPoolBase qTid.toNat
    hctx hD0 rfl rfl rfl ?_; frecipe ld_nr hmQnr0; clear hmQnr0; have hbP := nALt hnvLtA1
    hqPD; refine wp_rd_pool_zext hRd32 hctx hD0 rfl (nid := qTid.toNat) (idx := qnr.a0.toNat +
    nv) (by rw [ha0E, UInt32.toNat_toBitVec]; exact congrArg _ hnvNat) hbP ?_; clear hD0
  let bT := (d.poolForNode qTid.toNat)[qnr.a0.toNat + nv]'hbP; have hbL := hqcL nv
    hnvLtA1 hbP; refine wp_subst_k_loop hAddr hRd32
    hSpack hClosed hctx hwFit hwlLe hstEq hsB4 hcF hqLt hqnr hqge2 hqPD hqcL hbOf htB htE
    rfl rfl rfl hm hr0W fun {mK} hmK hprevT hprevNd => ?_; clear hm; dsimp only [subAfterKExpr,
    cLd64, cLd32, cj64, cA64, cZext]
  have hbvarsNd : (bv.map Prod.fst).Nodup := by
    rw [show bv.map Prod.fst = (List.range nv).map bvarSym by simp [bv, List.map_map]]
    exact nodup_map_range hprevNd
  rcases cpcWork_focus_state hmK with ⟨_, hmStP⟩; refine wp_st_ld_u64 40 hmStP (by decide)
    ws.state.slice_work_len hstWorkLen (wp_st_ld_u64 72 hmStP (by decide) ws.state.slice_scratch_off
    hstScrOff ?_); clear hmStP; let cW : BitVec 64 := (wL - BitVec.ofNat 64 wl.scratchOff) >>> (3 :
    Val i64); have hcN : cW.toNat = rm / 8 := hcap3Val; frecipe guard_f (hr0W hmK); have hc4 :
    4 ≤ cW.toNat := Nat.le_of_not_lt hc; have h8capLe : 4 * (2 * cW.toNat) ≤ rm := Nat.mul_assoc 4 2
    cW.toNat ▸ hcN ▸ Nat.mul_div_le rm 8; have h42cF := Nat.lt_of_le_of_lt h8capLe hr64; have
    h8cF : 8 * cW.toNat < 2 ^ 64 := Nat.mul_assoc 4 2 cW.toNat ▸ h42cF; have hrLe := Nat.le_of_lt
    hr64; obtain ⟨stk0, hs0L, hmScr0⟩ := cpcWork_carve_scratch32 h8capLe hrLe hmK; clear
    hmK; let sB := wP + BitVec.ofNat 64 wl.scratchOff; let Rscr := cpcWorkRestFrame iP cP wP in0
    cert
    wl rm (2 * cW.toNat) ws F; have hret0 : ∀ {m' : Mem 64} {stk : L32}, stk.length = 2 * cW.toNat →
    (A32 sB stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' => hr0W (cpcWork_restore_scratch32
    h8capLe hrLe hlen hm'); rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hSI0⟩; refine
    wp_st_ld_u64 72 hSI0 (by decide) ws.state.slice_scratch_off hstScrOff ?_; clear hSI0; frecipe
    fg; have h2c2 : 2 ≤ 2 * cW.toNat := Nat.mul_le_mul_left 2 (Nat.le_trans (by decide : 1 ≤ 4)
    hc4); refine wp_store_array32 hmScr0 (i := 0) rfl (hs0L ▸ Nat.lt_of_lt_of_le (by decide)
    h2c2) fun mS1 hmScr1 => ?_; clear hmScr0; frecipe fg; refine wp_store_array32 hmScr1 (i := 1)
    rfl (by rw [List.length_set, hs0L]; exact Nat.lt_of_lt_of_le (by decide) h2c2) fun mS2
    hmScr2 => ?_; clear hmScr1; rcases cpcWorkRestFrame_state hmScr2 with ⟨_, hmStI2⟩; refine
    wp_st_ld_u32 108 hmStI2 (by decide) ws.state.slice_total_nodes ?_; clear hmStI2; let Psp :=
    SubstInv iP cP wP cW in0 cert p c wl rm bT.toNat iT.toNat bv ws F; frecipe fg; dsimp only
    [subWLoopExpr, cj64, cA64, cLd32, cAddr]
  refine wp_loop_inv_mu (ts := [i64, i64]) (fun pr mL => Psp (pr.1, ()) mL) (fun pr => pr.2.1.toNat)
    (fun JW hJW => by
      frecipe fg; exact hJW (1#64, _, ()) mS2 ⟨Nat.le_trans (by decide : 1 ≤ 4) hc4,
        (stk0.set 0 bT.toBitVec).set 1 iT, (by rw [List.length_set, List.length_set, hs0L]),
        hmScr2, substContOk_init (hs0L ▸ h2c2) (by rw [UInt32.toNat_toBitVec]; exact hbL)
        hiL⟩) (fun JW pr mL hL ih => ?_)
  let sp := pr.1; let budget := pr.2.1; refine SubstInv.elim hL fun hspLe stk hsL hmL hcont => ?_
  clear hmScr2; frecipe dg; refine wp_join0_same_unit (fun _ => by
      frecipe dg; exact wp_ret_eq0_bool (fun hz => by
        refine hQ 1#64 mL (Or.inr rfl) (cpcWork_restore_scratch32 h8capLe hrLe hsL hmL) fun _ =>
          ⟨qnr, bT, bv, hqLt, hiL, hqnr, hqar, hqge2, (by rw [htE, List.length_map,
            List.length_range]), by rw [show bv.length = nv by simp [bv]], hbvarsNd,
            Array.getElem?_eq_getElem hbP, fun k hk => ?_, hcont.2 fun j hj => absurd (hz ▸ hj)
            (Nat.not_lt_zero _)⟩; have hkLtA1 := Nat.lt_trans hk hnvLtA1; have hkPool := nALt hkLtA1
          hqPD; rcases cpc_rawDagCtx_node_lookup hctx (hqcL k hkLtA1 hkPool) with ⟨_, _, vnr,
          hvnr⟩
        have hbk : bv.getD k (0, 0) = (vnr.a0.toNat, (targs.getD k 0).toNat) := by
          rw [list_getD_eq_getElem _ (0, 0) (by simp [bv]; exact hk)]
          simp only [bv, List.getElem_map, List.getElem_range]
          exact congrArg (·, (targs.getD k 0).toNat) (hbOf k hkPool hvnr)
        rcases hprevT k hk with ⟨htLt, htSort, htCl⟩
        exact ⟨_, vnr, Array.getElem?_eq_getElem hkPool, hvnr, hqvarB k hk hkPool, hbk, htLt,
          htSort, htCl⟩) (fun _ => hret0 hsL hmL)) (fun _ hJexit => ?_)
  frecipe guard_t hJexit; have hspPos : 0 < sp.toNat := hc; frecipe guard_t hJexit; have hbudPos : 0
    < budget.toNat := hc; let sp1 : BitVec 64 := sp - (1 : Val i64); let bud1 : BitVec 64 := budget
    - (1 : Val i64); have hsp1Nat := bv64_sub1_toNat hspPos; have hbud1Nat := bv64_sub1_toNat
    hbudPos; have hsp1Lt : sp1.toNat < cW.toNat := hsp1Nat ▸ nat_sub_pos_lt hspPos hspLe; have
    hsp1Le := Nat.le_of_lt hsp1Lt; have h2sp1Lt : 2 * sp1.toNat + 1 < stk.length := hsL ▸ n2p1Lt
    hsp1Lt; have h2sp0Lt : 2 * sp1.toNat < stk.length := hsL ▸ n2Lt hsp1Lt; have h8sp1Fit := n8Lt
    hsp1Lt (Nat.le_of_lt h42cF); have h8sp1p4Fit := n8p4Lt hsp1Lt (Nat.le_of_lt h42cF); have hcont1
    : SubstContOk d bv bT.toNat iT.toNat stk (sp1.toNat + 1) := (hsp1Nat ▸ Nat.sub_add_cancel
    hspPos).symm ▸ hcont; frecipe fg; refine wp_stk_ld_pair hmL (stk_even_addr sB sp1 h8sp1Fit)
    (stk_odd_addr sB sp1 h8sp1p4Fit) h2sp0Lt h2sp1Lt ?_
  let uW := stk[2 * sp1.toNat]'h2sp0Lt; let wW := stk[2 * sp1.toNat + 1]'h2sp1Lt; have huGetD :
    stk.getD (2 * sp1.toNat) 0#32 = uW := list_getD_eq_getElem stk 0#32 h2sp0Lt; have hwGetD :
    stk.getD (2 * sp1.toNat + 1) 0#32 = wW := list_getD_eq_getElem stk 0#32 h2sp1Lt; have huLt :
    uW.toNat < p.nodes.size + c.nodesX.size := huGetD ▸ (hcont1.1 sp1.toNat (Nat.lt_succ_self _)).1
  have hwLt : wW.toNat < p.nodes.size + c.nodesX.size :=
    hwGetD ▸ (hcont1.1 sp1.toNat (Nat.lt_succ_self _)).2
  rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩; refine wp_call_node_addr_ctx hAddr hctx
    hmDagL rfl rfl huLt rfl fun unr _ hunr hmUnr => ?_; have hnrU := nr_op_ar_decode hctx huLt hunr;
    have huExact := hnrU.1; have huopIff := hnrU.2.1; have huarIff := hnrU.2.2; clear hnrU; refine
    wp_ld_nr_op_ar hmUnr ?_; frecipe fg; refine LeanQbe.T.wp_join_group Psp (fun _ pr mNext hP => by
      frecipe dg; frecipe fg; exact ih (pr.1, bud1, ()) mNext (hbud1Nat ▸ Nat.sub_lt hbudPos
        (by decide)) hP) (fun _ hJsp => ?_); frecipe fg; refine wp_call_is_var_sym_ctx hVar hctx
    hmDagL rfl rfl huLt rfl ?_; frecipe split1
  · have huVar : dagIsVarSymNodeB d uW.toNat = true
      := Classical.byContradiction fun hv => hc (by rw [Bool.eq_false_iff.mpr hv]; rfl); exact
      wp_subst_var_branch hRd32 hAddr hctx hmDagL hmUnr hmL hsL hsp1Le hcont1 huGetD hwGetD huLt
      hwLt hunr (nr_a0_eq hctx huLt hunr) huVar rfl hqPL hqcL hbOf rfl hbvarsNd hsB4 hcF
      htB htE hnvNat ha0E (hret0 hsL hmL) hJsp
  · dsimp only [subNonVarHeadExpr, cj32, cj64, cLd32, cAddr]; have huNotVar : dagIsVarSymNodeB d
      uW.toNat = false := Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ hc) (by decide); refine
      wp_peel_p_i64 hJsp fun Jsp2 hJsp2 => ?_
    frecipe fg; refine wp_join0_same (unr.ar = .symRef ∨ unr.ar = .inline0 ∨ unr.ar = .literal)
      (fun _ hleafAr => by
        frecipe dg; frecipe guard_f (hret0 hsL hmL); have huwEq : uW = wW := hc; frecipe fg
        exact hJsp2 (sp1, ()) mL ⟨hsp1Le, stk, hsL, hmL, substContOk_pop hcont1 (by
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
    frecipe ld_nr hmWnr; frecipe ld_nr hmUnr; frecipe guard_f (hret0 hsL hmL)
    have hwuOpAr : wnr.ar = unr.ar ∧ wnr.op = unr.op :=
      (hwExact unr.op unr.ar).mp (hc.trans ((huExact unr.op unr.ar).mpr ⟨rfl, rfl⟩))
    frecipe fg; refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl huLt rfl fun _ => ?_
    refine wp_spack_arr_sort hmWnr hmUnr (hret0 hsL hmL) fun hspWUeq harrWU => ?_
    have hwuSort : d.nodeSortExt wW.toNat = d.nodeSortExt uW.toNat := rawNodeSpack_inj_of_sortInj
      hctx hsortInj hwLt huLt hspWUeq harrWU; dsimp only [subArDispRestExpr, cj32, cj64, cA64,
      cLd32]; refine wp_peel_p_i64 hJsp2 fun _ hJspC1 => ?_; frecipe split1
    · have huar1 : unr.ar = .inline1 := (huarIff
        .inline1).mp hc; have hwar1 : wnr.ar = .inline1 := hwuOpAr.1.trans huar1;
        frecipe ld_nr hmUnr; frecipe ld_nr hmWnr; frecipe guard_f (hret0 hsL hmL); have ha1EqUW :
        unr.a1 = wnr.a1 := UInt32.toBitVec_inj.mp (by rw [← hua1Eq, ← hwa1Eq]; exact hc);
        frecipe guard_f (hret0 hsL hmL); refine wp_stk_pair_st_a0 hctx hwLt hmL hmUnr h8sp1Fit
        h8sp1p4Fit h2sp0Lt h2sp1Lt fun mL2 hmL2 => ?_
      have hsp1Succ := bv64_add1_val_toNat (x := sp1) (Nat.lt_of_le_of_lt hsp1Lt cW.isLt)
      frecipe fg; exact hJspC1 (sp1 + (1 : Val i64), ()) mL2 ⟨hsp1Succ ▸ hsp1Lt, _,
        (by rw [List.length_set, List.length_set, hsL]), hmL2,
        substContOk_push1 hcont1 hsp1Succ (hsL ▸ Nat.mul_le_mul_left 2 hsp1Lt) hua0Eq hwa0Eq
          (Nat.lt_trans (nr_inl1_lt hctx huLt hunr huar1) huLt)
          (Nat.lt_trans (nr_inl1_lt hctx hwLt hwnr hwar1) hwLt) fun hch => by
          rw [huGetD, hwGetD]
          exact DagSubstRel.inline1 huLt hwLt hunr hwnr huNotVar huar1 hwar1 hwuOpAr.2 hwuSort
            ha1EqUW hch⟩
    · refine wp_peel_p_i64 hJspC1 fun _ hJspC2 => ?_; frecipe split1
      · have huar2 : unr.ar = .inline2 := (huarIff
          .inline2).mp hc; exact wp_subst_inline2_branch (sp1 := sp1) hctx huLt hwLt hunr hwnr
          huNotVar hmUnr hmWnr hmL hsL hsp1Le h8cF hcont1 (congrArg BitVec.toNat huGetD) (congrArg
          BitVec.toNat hwGetD) hua0Eq hua1Eq hwa0Eq hwa1Eq huopIff huar2 hwuOpAr hwuSort hret0
          hJspC2
      · refine wp_peel_p_i64 hJspC2 fun _ hJspC3 => ?_; frecipe split1
        · have huarA : unr.ar = .symApp := (huarIff
            .symApp).mp hc; have hwarA : wnr.ar = .symApp := hwuOpAr.1.trans huarA; have huAppB :=
            nr_app_bounds hctx huLt hunr huarA; have huGe2 := huAppB.2.1; have huPD := huAppB.2.2.1;
            clear huAppB; have hwPoolLe := (nr_app_bounds hctx hwLt hwnr hwarA).2.2.1; refine
            wp_subst_pool_prelude hPoolBase hctx hmDagL hmUnr hmWnr hua1Eq hwa1Eq (hret0 hsL hmL)
            fun ha1EqUW => ?_
          frecipe ld_nr hmUnr; frecipe guard_f (hret0 hsL hmL); have hwPD : wnr.a0.toNat +
            unr.a1.toNat ≤ (d.poolForNode wW.toNat).size := (congrArg UInt32.toNat ha1EqUW).symm ▸
            hwPoolLe; refine wp_subst_pool0_eq hRd32 hctx hmDagL hmUnr hmWnr hua0Eq hwa0Eq (nALt
            (Nat.lt_of_lt_of_le (by decide : 0 < 2) huGe2) huPD) (nALt (Nat.lt_of_lt_of_le
            (by decide : 0 < 2) huGe2) hwPD) (hret0 hsL hmL) fun hsymUW => ?_
          exact wp_subst_pool_loop (cW := cW) (sp1 := sp1) hRd32 hctx huLt hwLt (sK := 1)
            rfl (Nat.le_trans (by decide) huGe2) hsp1Le h8cF hsL hmL hcont1 hua0Eq
              hua1Eq hwa0Eq huPD hwPD hret0 hJspC3
            (subst_app_children_lt hctx huLt hwLt hunr hwnr huarA hwarA ha1EqUW huPD hwPD)
            (fun hbnds hargs => by
              rw [huGetD, hwGetD]; exact DagSubstRel.symApp huLt hwLt hunr hwnr huNotVar huarA hwarA
                hwuOpAr.2 hwuSort ha1EqUW huGe2 hsymUW hbnds hargs)
        · frecipe guard_t (hret0 hsL hmL); have huarP
            : unr.ar = .pooled := (huarIff .pooled).mp hc; frecipe guard_t (hret0 hsL hmL); have
            huNotForall : unr.op ≠ faOp := fun he => hc ((huopIff _).mpr he);
            frecipe guard_t (hret0 hsL hmL); have huNotExists : unr.op ≠ exOp := fun he => hc
            ((huopIff _).mpr he); have hwarP : wnr.ar = .pooled := hwuOpAr.1.trans huarP; have
            huPoolB := nr_pool_bounds hctx huLt hunr huarP; have huPD := huPoolB.1; have huPCases :=
            huPoolB.2; clear huPoolB; have hwPoolLe := (nr_pool_bounds hctx hwLt hwnr hwarP).1;
            refine wp_subst_pool_prelude hPoolBase hctx hmDagL hmUnr hmWnr hua1Eq hwa1Eq (hret0 hsL
            hmL) fun ha1EqUW => ?_
          have hwPD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size := (congrArg
            UInt32.toNat ha1EqUW).symm ▸ hwPoolLe; let sK : Nat := if unr.op == dtUOp then 1 else 0
          frecipe fg; refine wp_join_same (ts := [i32])
            (fun pr => pr.1.toNat = sK ∧ sK ≤ unr.a1.toNat ∧
              (unr.op = dtUOp → (d.poolForNode uW.toNat)[unr.a0.toNat]? =
                (d.poolForNode wW.toNat)[wnr.a0.toNat]?))
            (fun _ pr hsci => by
              rcases pr with ⟨sciW, ⟨⟩⟩; rcases hsci with ⟨hsciVal, hskLeA1, hupdSym⟩
              frecipe dg
              exact wp_subst_pool_loop (cW := cW) (sp1 := sp1) hRd32 hctx huLt hwLt hsciVal
                hskLeA1 hsp1Le h8cF hsL hmL hcont1 hua0Eq hua1Eq hwa0Eq huPD hwPD
                hret0 hJspC3 (subst_pooled_children_lt hctx huLt hwLt hunr hwnr huarP hwarP
                  hwuOpAr.2 ha1EqUW huPD hwPD) (fun hbnds hchs => by
                    rw [huGetD, hwGetD]; exact DagSubstRel.pooled huLt hwLt hunr hwnr huNotVar huarP
                      hwarP huNotForall huNotExists hwuOpAr.2 hwuSort ha1EqUW hupdSym hbnds hchs))
            (fun _ hJsci => by
              frecipe split1
              · have huopU : unr.op = dtUOp := (huopIff _).mp hc; have ha13 : unr.a1.toNat = 3 :=
                  huPCases.elim (fun h => h.2.2.1) (fun h => absurd huopU h.1); refine
                  wp_subst_pool0_eq hRd32 hctx hmDagL hmUnr hmWnr hua0Eq hwa0Eq (nALt (ha13 ▸
                  (by decide : 0 < 3)) huPD) (nALt (ha13 ▸ (by decide : 0 < 3)) hwPD) (hret0 hsL
                  hmL) fun hselUW => ?_
                have hsk1 : sK = 1 := by simp [sK, huopU]
                frecipe fg; exact hJsci (1#32, ()) ⟨hsk1.symm, hsk1 ▸ ha13 ▸ (by decide),
                  fun _ => hselUW⟩
              · have huopNU : unr.op ≠ dtUOp := fun he => hc ((huopIff _).mpr
                he)
                have hsk0 : sK = 0 := by
                  simp [sK, Bool.eq_false_iff.mpr fun h => huopNU (beq_iff_eq.mp h)]
                frecipe fg
                exact hJsci (0#32, ()) ⟨hsk0.symm, hsk0 ▸ Nat.zero_le _, fun h => absurd h huopNU⟩)
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
