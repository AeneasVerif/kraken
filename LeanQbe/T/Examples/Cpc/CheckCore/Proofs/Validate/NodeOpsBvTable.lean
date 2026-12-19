/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsCoreInt
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Indexed BitVec Operators & Node Table WP Proofs (`Cpc.Proofs.Validate.NodeOpsBvTable`)

Proves `<= std3` (`set_option framecalc.check true`) WP soundness for:
- `cpc_check_op_bv_idx`
- `cpc_check_one_node`
- `cpc_check_node_table`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Width-Product, Arithmetic, & `O(1)` Record-Load Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem wp_let_tail4 {α β γ δ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → δ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ} {d : δ}
    (h : ∀ k1 k2 k3 k4, a = k1 → b = k2 → c = k3 → d = k4 → wp Γ Q X (f k1 k2 k3 k4) m) :
    wp Γ Q X (f a b c d) m := h a b c d rfl rfl rfl rfl

private theorem wp_load_u32_zero {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base) (hlen : 4 ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) (hslice : bs.take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_prefix_rw base bs (Int.toBytes 4 v.toInt) 4 hlen hfit hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (d_true rfl)

private theorem wp_load_u32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_slice_rw base bs (Int.toBytes 4 v.toInt) off 4 hlen hfit hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (d_true rfl)

private theorem wp_ld_nr0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base nr.toBytes ⋆ R) m) (ha : a.val = base)
    (hk : wp Γ Q X (k nr.a0) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (nr.toBytes_length.symm ▸ d_true rfl)
    (nr.toBytes_length.symm ▸ d_true rfl) nr.slice_a0 hk

private theorem wp_ld_nr_add {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {m : Mem 64}
    {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hb : off + 4 ≤ 16) (hm : (bytes base nr.toBytes ⋆ R) m)
    (hslice : (nr.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off)))
      fun p => .load i32 (Arg.var p.fst) k) m := by
  fsteps_straight
  exact wp_load_u32_off hm rfl (nr.toBytes_length.symm ▸ hb)
    (nr.toBytes_length.symm ▸ d_true rfl) hslice hk

private theorem wp_ld_hdr_add {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64) (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off)))
      fun p => .load i32 (Arg.var p.fst) k) m := by
  fsteps_straight
  exact wp_load_u32_off hm rfl (hhdr.symm ▸ hb) (hhdr.symm ▸ d_true rfl) hslice hk

private theorem sep3_fst {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h

private theorem sep3_mid {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by rw [sep_comm (p := A) (q := B), sep_assoc] at h; exact h

private theorem bv64_mul_toNat_of_lt {w k : BitVec 64}
    (hw : w.toNat < 2 ^ 32) (hk : k.toNat < 2 ^ 28) : (w * k).toNat = w.toNat * k.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul'' hw hk) (d_true rfl))]

private theorem bv64_ofNat_toNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem u32_sum3_off_lt40 (a b c : UInt32) :
    64 + 16 * (a.toNat + b.toNat + c.toNat) < 2 ^ 40 :=
  Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add (Nat.add_lt_add a.toNat_lt_size b.toNat_lt_size) c.toNat_lt_size)
    (d_true rfl : 0 < 16)) 64) (d_true rfl)

private theorem rawLocalPoolLit_poolOff_lt {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) :
    (rawLocalPoolLit isCert in0 cert).2.1 < 2 ^ 40 := by
  rcases hdag with ⟨hpf, _, hcertB⟩
  cases isCert with
  | false =>
    have hpb := probLayout_bounds hpf
    simp only [rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte] at hpb ⊢
    rw [hpb.2.2.2.1]; exact u32_sum3_off_lt40 _ _ _
  | true =>
    simp only [↓reduceIte] at hcertB
    have hcb := certLayout_bounds hcertB.1
    simp only [rawLocalPoolLit, ↓reduceIte] at hcb ⊢
    rw [hcb.2.2.2.1]; exact u32_sum3_off_lt40 _ _ _

private theorem nat_le_pred_of_ne {a b : Nat} (hle : a ≤ b + 1) (hne : a ≠ b + 1) : a ≤ b :=
  Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne)

private theorem bv32_eq3_of_le3_ne012 {x : BitVec 32} (hle : x.toNat ≤ 3)
    (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) (h2 : x ≠ 2#32) : x = 3#32 := by
  apply BitVec.eq_of_toNat_eq; change x.toNat = 3
  match hx : x.toNat, hle with
  | 0, _ => exact absurd (BitVec.eq_of_toNat_eq hx) h0
  | 1, _ => exact absurd (BitVec.eq_of_toNat_eq hx) h1
  | 2, _ => exact absurd (BitVec.eq_of_toNat_eq hx) h2
  | 3, _ => rfl

private theorem bv64_add_sub_self_left (a b : BitVec 64) : (a + b) - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_sub_add1_ofNat {hi lo : BitVec 64} {w : Nat}
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat < w) (hw : w < 2 ^ 32) :
    hi - lo + (1 : Val i64) = BitVec.ofNat 64 (hi.toNat - lo.toNat + 1) := by
  have hlt : hi.toNat - lo.toNat + 1 < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hhi hw)) 1)
    (d_true rfl)
  apply BitVec.eq_of_toNat_eq
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlo)
  change (hi - lo + 1#64).toNat = _
  rw [bv64_add_toNat (by rw [hsub, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hlt),
    hsub, show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_ofNat_toNat_of_lt hlt]

private theorem nat_sub_add1_lt {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_succ n k ▸ Nat.pred_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt h))

private theorem rawOpFramedAt_mk {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hs : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (har : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3)
    (hbody :
      let nr := rawNodeRec in0 cert selfId; let t := rawLocalPoolLit isCert in0 cert
      ((nr.op_ar >>> 16) = 0#32 ∧ nr.a0 = 0#32 ∧ nr.a1 = 0#32) ∨
      ((nr.op_ar >>> 16) = 1#32 ∧ nr.a0.toNat < selfId ∧ nr.a1 = 0#32) ∨
      ((nr.op_ar >>> 16) = 2#32 ∧ nr.a0.toNat < selfId ∧ nr.a1.toNat < selfId) ∨
      ((nr.op_ar >>> 16) = 3#32 ∧ 3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ t.2.2.1 ∧
        RawPoolLt t.1 (t.2.1 / 4 + nr.a0.toNat) nr.a1.toNat selfId)) :
    RawOpFramedAt isCert in0 cert selfId := by
  cases isCert <;> exact ⟨hs, har, hbody⟩

private theorem rawOneNodeOk_of_op {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hop :
      let nr := rawNodeRec in0 cert selfId; let op := nr.op_ar &&& 0xFFFF#32
      let dsp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat
      let t := rawLocalPoolLit isCert in0 cert; let ch := rawOpChildren t.1 (t.2.1 / 4) nr
      ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧ RawOpCoreOk in0 cert ch op dsp) ∨
      (((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
        RawOpIntOk in0 cert ch op dsp) ∨
      (((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
        RawOpBvIdxOk in0 cert ch op dsp) ∨
      ((0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
        ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
        RawOpBvSimpleOk in0 cert ch op dsp)) :
    RawOneNodeOk isCert in0 cert selfId := by
  have harLe6 := Nat.le_trans hfr.2.1 (d_true rfl : 3 ≤ 6)
  cases isCert <;> exact ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, hfr.2.2, hop⟩)⟩

private theorem wp_call_childAt {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {poolBase base : BitVec 64} {bs : List UInt8} {pOff : Nat}
    {nrAddr : BitVec 64} {nr : CpcNodeRec} {Rn Rbuf : Mem 64 → Prop} {j : BitVec 32}
    {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hmN : (bytes nrAddr nr.toBytes ⋆ Rn) m) (hmBuf : (bytes base bs ⋆ Rbuf) m)
    (hpb : poolBase = base + BitVec.ofNat 64 (4 * pOff)) (hfit : base.toNat + bs.length < 2 ^ 64)
    (har1 : 1 ≤ (nr.op_ar >>> 16).toNat) (har3 : (nr.op_ar >>> 16).toNat ≤ 3)
    (h3 : (nr.op_ar >>> 16) = 3#32 → j.toNat < nr.a1.toNat ∧
      4 * (pOff + nr.a0.toNat + nr.a1.toNat) ≤ bs.length)
    (hk : wp Γ Q X (k (rawOpChildAt bs pOff (nr.op_ar >>> 16) nr.a0 nr.a1 j.toNat, ())) m) :
    wp Γ Q X (.load i32 (Arg.var nrAddr) fun a0 =>
      .let_ (op2 (.add i64) (Arg.var nrAddr) (Arg.imm 4#64)) fun p =>
      .load i32 (Arg.var p.fst) fun a1 =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [i32]) "cpc_op_child_at"
        (Arg.var poolBase, Arg.var (nr.op_ar >>> 16), Arg.var a0, Arg.var a1, Arg.imm j, ()) k)
      m := by
  refine wp_ld_nr0 hmN rfl ?_
  refine wp_ld_nr_add (d_true rfl) hmN nr.slice_a1 ?_
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
  exact ⟨base, bs, pOff, Rbuf, hpb, hfit, har1, har3, h3, hmBuf, hk⟩

private theorem wp_call_nodeSp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {isCert : Bool} {in0Ptr certPtr : Val i64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {nid : Val i32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hB : nid.toNat < rawNodeBound isCert in0 cert)
    (hS : (rawNodeRec in0 cert nid.toNat).sort_id.toNat < rawSortBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawNodeSpack in0 cert nid.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
      (Arg.var in0Ptr, Arg.var certPtr, Arg.var nid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
  exact ⟨isCert, in0, cert, R, hdag, hB, hS, hm, hk⟩

private theorem wp_call_natLit {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {isCert : Bool} {in0Ptr certPtr : Val i64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {nid : Val i32} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hNatLit : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec)
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hB : nid.toNat < rawNodeBound isCert in0 cert)
    (hOk :
      let nr := rawNodeRec in0 cert nid.toNat
      let nCert := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat)
      (nr.op_ar >>> 16) = 4#32 → (nr.op_ar &&& 0xFFFF#32) = 0x0004#32 →
        nr.a1 = 1#32 → nr.a0.toNat + 1 ≤ (rawLocalPoolLit nCert in0 cert).2.2.2.2)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawNodeNatLitCode in0 cert nid.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_nat_lit"
      (Arg.var in0Ptr, Arg.var certPtr, Arg.var nid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNatLit
  exact ⟨isCert, in0, cert, R, hdag, hB, hOk, hm, hk⟩

private theorem wp_ret_bv_spack {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {declSp v : Val i64} (herr0 : Q (0#64, ()) m)
    (h1 : declSp = (3#64 <<< 32) ||| v → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun p => .ret (Arg.var p.fst, ())) .nil)
      fun Js =>
        .let_ (op2 (.shl i64) (Arg.imm 3#64) (Arg.imm 32#64)) fun p =>
        .let_ (op2 (.or i64) (Arg.var p.fst) (Arg.var v)) fun p =>
        .let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var declSp) (Arg.var p.fst)) fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 1#64, ()))
          (.jump Js.fst (Arg.imm 0#64, ()))) m := by
  fguard_split heq _
  · fsteps_straight; exact h1 heq
  · fsteps_straight; exact herr0

/-! ## 2. `cpc_check_op_bv_idx_wp` -/

private c0_subexpr_slice! bvIdxSlice from cpc_check_op_bv_idx_body at []
  cut [kBvExt at [after_call "cpc_node_addr", to_group, body 0,
         after_call "cpc_local_pool_base", to_jnz, jnzT],
       kBvI2b at [after_call "cpc_node_addr", to_group, body 0,
         after_call "cpc_local_pool_base", to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_nat_lit",
         after_call "cpc_node_spack", to_jnz, jnzT],
       kBvZs at [after_call "cpc_node_addr", to_group, body 0,
         after_call "cpc_local_pool_base", to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_nat_lit",
         after_call "cpc_node_spack", to_jnz, jnzF, to_jnz, jnzF, to_group, body 0],
       kBvRepRot at [after_call "cpc_node_addr", to_group, body 0,
         after_call "cpc_local_pool_base", to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_node_spack", to_jnz, jnzF, after_call "cpc_node_nat_lit",
         after_call "cpc_node_spack", to_jnz, jnzF, to_jnz, jnzF, to_group, entry]]

public theorem cpc_check_op_bv_idx_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hNatLit : Γ.Has "cpc_node_nat_lit" cpcNodeNatLitSpec) :
    ∀ xs m Q X, cpcCheckOpBvIdxSpec xs m Q X →
      Func.wp Γ cpc_check_op_bv_idx_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (d_true rfl))
  have hdag := hctx.1; have hselfLt := hctx.2.1
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpBvIdxOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
  fsplit_wp bvIdxSlice_eq
  refine wp_let_tail4 fun kExt kI2b kZs kRR hkExt hkI2b hkZs hkRR => ?_
  unfold bvIdxSlice
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  refine wp_ld_nr_add (d_true rfl) hmNode nr.slice_op_ar ?_
  fsteps_straight
  refine wp_join_same (ts := [i32]) (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
    (fun _jC (cnt, ()) hcnt => ?_) (fun _jC hJC => ?_)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
    refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne, hhm.elim, ?_⟩
    dsimp only
    fguard_split hExt _
    · rw [← hkExt]; clear kExt hkExt kI2b hkI2b kZs hkZs kRR hkRR
      fguard_ok herr0 => hcnt3Eq
      have hc3 : rawOpCnt nr = 3 := by dsimp only at hcnt; rw [← hcnt, hcnt3Eq]; rfl
      rcases rawOpFramed_child_k hctx hfr (k := 0) (hc3.symm ▸ d_true rfl) with
        ⟨har1, har3, h3Imp0, hmem0, hc0B, hc0S⟩
      rcases rawOpFramed_child_k hctx hfr (k := 1) (hc3.symm ▸ d_true rfl) with
        ⟨_, _, h3Imp1, hmem1, hc1B, hc1S⟩
      rcases rawOpFramed_child_k hctx hfr (k := 2) (hc3.symm ▸ d_true rfl) with
        ⟨_, _, h3Imp2, _, hc2B, hc2S⟩
      have hc0Ok := (hctx.2.2.2 _ (rawOpFramed_children_lt hfr _ hmem0)).2
      have hc1Ok := (hctx.2.2.2 _ (rawOpFramed_children_lt hfr _ hmem1)).2
      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
      let cHi := (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat
      let cLo := (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 1).toNat
      let cBv := (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 2).toNat
      refine wp_call_childAt hChildAt hmNode hmBuf hlpB.2.2.1 hlpB.1 har1 har3 h3Imp0 ?_
      refine wp_call_childAt hChildAt hmNode hmBuf hlpB.2.2.1 hlpB.1 har1 har3 h3Imp1 ?_
      refine wp_call_childAt hChildAt hmNode hmBuf hlpB.2.2.1 hlpB.1 har1 har3 h3Imp2 ?_
      clear hmBuf Rbuf hmNode Rnode
      refine wp_call_nodeSp hNodeSp hdag hc2B hc2S hhm.elim ?_
      refine wp_call_nodeSp hNodeSp hdag hc0B hc0S hhm.elim ?_; dsimp only; fguard_ok herr0 => hspHi
      refine wp_call_nodeSp hNodeSp hdag hc1B hc1S hhm.elim ?_; dsimp only; fguard_ok herr0 => hspLo
      fguard_ok herr0 => hspBv
      refine wp_call_natLit hNatLit hdag hc0B hc0Ok hhm.elim ?_
      refine wp_call_natLit hNatLit hdag hc1B hc1Ok hhm.elim ?_; dsimp only
      fguard_ok herr0 => hhiLtW'; fguard_ok herr0 => hloLeHi
      let hi := rawNodeNatLitCode in0 cert cHi; let lo := rawNodeNatLitCode in0 cert cLo
      let w := (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv)).toNat
      have hw64 : (BitVec.setWidth 64 (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv))).toNat = w :=
        bv32_setWidth64_toNat _
      have hhiLtW : hi.toNat < w := hw64 ▸ hhiLtW'
      have houtEq := bv64_sub_add1_ofNat (hi := hi) (lo := lo) hloLeHi hhiLtW
        (BitVec.setWidth 32 (rawNodeSpack in0 cert cBv)).isLt
      fsteps_straight
      refine wp_ret_bv_spack herr0 fun hdEq => hQ' 1#64 (Or.inr rfl) fun _ =>
        Or.inl ⟨hExt, cHi, cLo, cBv, rawOpChildren_cnt3 t.1 (t.2.1 / 4) nr hc3,
          hspHi, hspLo, hspBv, hloLeHi, hhiLtW,
          by dsimp only; change declSp = 3#64 <<< 32 ||| BitVec.ofNat 64 (hi.toNat - lo.toNat + 1)
             rw [← houtEq]; exact hdEq⟩
    · clear kExt hkExt
      fguard_ok herr0 => hcnt2Eq
      have hc2 : rawOpCnt nr = 2 := by dsimp only at hcnt; rw [← hcnt, hcnt2Eq]; rfl
      rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hch2, ha0B, ha0S, ha1B, ha1S⟩
      have ha0Mem : nr.a0.toNat ∈ rawOpChildren t.1 (t.2.1 / 4) nr := by
        dsimp only [t, nr]; rw [hch2]; exact List.mem_cons_self ..
      have ha0Ok := (hctx.2.2.2 _ (rawOpFramed_children_lt hfr _ ha0Mem)).2
      refine wp_ld_nr0 hmNode rfl ?_
      refine wp_call_nodeSp hNodeSp hdag ha0B ha0S hhm.elim ?_; dsimp only; fguard_ok herr0 => hsp0
      refine wp_ld_nr0 hmNode rfl ?_
      refine wp_call_natLit hNatLit hdag ha0B ha0Ok hhm.elim ?_
      refine wp_ld_nr_add (d_true rfl) hmNode nr.slice_a1 ?_; clear hmNode Rnode
      refine wp_call_nodeSp hNodeSp hdag ha1B ha1S hhm.elim ?_; dsimp only
      let k := rawNodeNatLitCode in0 cert nr.a0.toNat
      let sp1 := rawNodeSpack in0 cert nr.a1.toNat
      fguard_split hI2B _
      · rw [← hkI2b]; clear kI2b hkI2b kZs hkZs kRR hkRR
        fguard_ok herr0 => hsp1I; fguard_ok herr0 => hk1; fguard_ok herr0 => hkMax
        fsteps_straight
        refine wp_ret_bv_spack herr0 fun hdEq => hQ' 1#64 (Or.inr rfl) fun _ =>
          Or.inr (Or.inl ⟨hI2B, nr.a0.toNat, nr.a1.toNat, hch2, hsp0, hsp1I, hk1, hkMax,
            by dsimp only; rw [bv64_ofNat_toNat_self k]; exact hdEq⟩)
      · clear kI2b hkI2b
        fguard_ok herr0 => hsp1Bv
        let w := (BitVec.setWidth 32 sp1).toNat
        have hw64 : (BitVec.setWidth 64 (BitVec.setWidth 32 sp1)).toNat = w :=
          bv32_setWidth64_toNat _
        have hwLt32 : w < 2 ^ 32 := (BitVec.setWidth 32 sp1).isLt
        fsteps_straight
        refine wp_join0_same (op = 0x0057#32 ∨ op = 0x0058#32)
          (fun _ hExtZS => ?_) (fun _ hJZS => ?_)
        · rw [← hkZs]; clear kZs hkZs kRR hkRR
          fguard_ok herr0 => hkMax; fguard_ok herr0 => hwkMax'
          have hwkEq : (BitVec.setWidth 64 (BitVec.setWidth 32 sp1) + k).toNat = w + k.toNat := by
            rw [bv64_add_toNat (by
              rw [hw64]; exact Nat.lt_trans (Nat.add_lt_add hwLt32 hkMax) (d_true rfl)), hw64]
          fsteps_straight
          refine wp_ret_bv_spack herr0 fun hdEq => hQ' 1#64 (Or.inr rfl) fun _ =>
            Or.inr (Or.inr (Or.inl ⟨hExtZS, nr.a0.toNat, nr.a1.toNat, hch2, hsp0, hsp1Bv,
              hkMax, hwkEq ▸ hwkMax',
              by dsimp only; rw [← hwkEq, bv64_ofNat_toNat_self]; exact hdEq⟩))
        · rw [← hkRR]; clear kZs hkZs kRR hkRR
          fguard_split h57 _
          · fsteps_straight; exact hJZS (Or.inl h57)
          · fguard_split h58 _
            · fsteps_straight; exact hJZS (Or.inr h58)
            · fguard_split hRep _
              · fguard_ok herr0 => hk1; fguard_ok herr0 => hkMax; fguard_ok herr0 => hwkMax'
                have hwkEq :
                    (BitVec.setWidth 64 (BitVec.setWidth 32 sp1) * k).toNat = w * k.toNat := by
                  rw [bv64_mul_toNat_of_lt (hw64.symm ▸ hwLt32) hkMax, hw64]
                fsteps_straight
                refine wp_ret_bv_spack herr0 fun hdEq => hQ' 1#64 (Or.inr rfl) fun _ =>
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨hRep, nr.a0.toNat, nr.a1.toNat, hch2,
                    hsp0, hsp1Bv, hk1, hkMax, hwkEq ▸ hwkMax',
                    by dsimp only; rw [← hwkEq, bv64_ofNat_toNat_self]; exact hdEq⟩)))
              · refine wp_join0_same (op = 0x005A#32 ∨ op = 0x005B#32)
                  (fun _ hRot => ?_) (fun _ hJR => ?_)
                · fguard_split hkNeBad _
                  · fguard_split hdEq _
                    · fsteps_straight
                      exact hQ' 1#64 (Or.inr rfl) fun _ => Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨hRot, nr.a0.toNat, nr.a1.toNat, hch2, hsp0, hsp1Bv, hkNeBad, hdEq⟩)))
                    · fsteps_straight; exact herr0
                  · fsteps_straight; exact herr0
                · fguard_split h5A _
                  · fsteps_straight; exact hJR (Or.inl h5A)
                  · fguard_split h5B _
                    · fsteps_straight; exact hJR (Or.inr h5B)
                    · fsteps_straight; exact herr0
  · fguard_split h3 hne3
    · refine wp_ld_nr_add (d_true rfl) hmNode nr.slice_a1 ?_
      fsteps_straight; exact hJC _ (rawOpCnt_of_shiftr16_eq3 h3)
    · fsteps_straight; exact hJC _ (rawOpCnt_of_shiftr16_ne3 hne3)

/-! ## 3. `cpc_check_one_node_wp` -/

private theorem cpc_check_one_node_op_dispatch_wp (Γ : Env)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId op : Val i32} {declSp : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hctx : RawNodeCtxUpTo (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hfr : RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
    (hopEq : op = (rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32)
    (hdeclEq : declSp = rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      (rawNodeRec in0 cert selfId.toNat).sort_id.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOneNodeOk (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    let args := (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
      Arg.var selfId, Arg.var op, Arg.var declSp, ())
    let callOp (s : Sym) := Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64]) s args
      fun r => Expr.ret (Arg.var r.1, ())
    ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) → wp Γ Q X (callOp "cpc_check_op_core") m) ∧
    (((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) →
      wp Γ Q X (callOp "cpc_check_op_int") m) ∧
    (((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) →
      wp Γ Q X (callOp "cpc_check_op_bv_idx") m) ∧
    ((0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
      ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) →
      wp Γ Q X (callOp "cpc_check_op_bv_simple") m) := by
  have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpTo hctx
  refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    fsteps_straight; exact hQ r hr01 fun h1 => rawOneNodeOk_of_op hfr
      (Or.inl ⟨hopEq ▸ hg, hopEq ▸ hdeclEq ▸ hr1 h1⟩)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hInt
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    fsteps_straight; exact hQ r hr01 fun h1 => rawOneNodeOk_of_op hfr
      (Or.inr (Or.inl ⟨hopEq ▸ hg, hopEq ▸ hdeclEq ▸ hr1 h1⟩))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvIdx
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    fsteps_straight; exact hQ r hr01 fun h1 => rawOneNodeOk_of_op hfr
      (Or.inr (Or.inr (Or.inl ⟨hopEq ▸ hg, hopEq ▸ hdeclEq ▸ hr1 h1⟩)))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvSimp
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    fsteps_straight; exact hQ r hr01 fun h1 => rawOneNodeOk_of_op hfr
      (Or.inr (Or.inr (Or.inr ⟨hopEq ▸ hg, hopEq ▸ hdeclEq ▸ hr1 h1⟩)))

private c0_subexpr_slice! oneNodeSlice from cpc_check_one_node_body at []
  cut [kOneHdr at [after_call "cpc_node_addr", to_group, entry],
       kOneLit at [after_call "cpc_node_addr", to_group, body 0, to_jnz 2, jnzF,
         to_group, entry, to_jnz 2, jnzF, after_call "cpc_local_pool_base", to_jnz, jnzT],
       kOneDisp at [after_call "cpc_node_addr", to_group, body 0, to_jnz 2, jnzF,
         to_group, entry, to_jnz 2, jnzF, after_call "cpc_local_pool_base", to_jnz, jnzF,
         to_group, body 0],
       kOneArity at [after_call "cpc_node_addr", to_group, body 0, to_jnz 2, jnzF,
         to_group, entry, to_jnz 2, jnzF, after_call "cpc_local_pool_base", to_jnz, jnzF,
         to_group, entry]]

public theorem cpc_check_one_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hNodeSym : Γ.Has "cpc_check_node_sym" cpcCheckNodeSymSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hNodeLit : Γ.Has "cpc_check_node_lit" cpcCheckNodeLitSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec) :
    ∀ xs m Q X, cpcCheckOneNodeSpec xs m Q X →
      Func.wp Γ cpc_check_one_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, ⟨⟩⟩ m Q X ⟨in0, cert, R, hctx, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (d_true rfl))
  have hdag := hctx.1; have hselfLt := rawNodeCtxUpTo_self_lt hctx
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hpoolOffLt := rawLocalPoolLit_poolOff_lt hdag
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆ Rboth)) m :=
    sep3_fst hmBoth
  have hmNr : (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := sep3_mid hmBoth
  fsplit_wp oneNodeSlice_eq
  refine wp_let_tail4 fun kHdr kLit kDisp kArity hkHdr hkLit hkDisp hkArity => ?_
  unfold oneNodeSlice
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  refine wp_ld_hdr_add (probHdrAt in0).toBytes_length (d_true rfl) hmPh
    (probHdrAt in0).slice_n_sorts ?_
  refine wp_ld_hdr_add (probHdrAt in0).toBytes_length (d_true rfl) hmPh
    (probHdrAt in0).slice_n_pool ?_
  refine wp_ld_hdr_add (probHdrAt in0).toBytes_length (d_true rfl) hmPh
    (probHdrAt in0).slice_n_lit ?_
  refine wp_join_same (ts := [i32, i32, i32])
    (fun (sortB, locNP, locNL, ()) =>
      sortB.toNat = rawSortBound (isCertW != 0#32) in0 cert ∧
      locNP.toNat = t.2.2.1 ∧ locNL.toNat = t.2.2.2.2)
    (fun _jH (sortB, locNP, locNL, ()) ⟨hsortB, hlocNP, hlocNL⟩ => ?_)
    (fun _jH hJH => ?_)
  · clear kHdr hkHdr
    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_sort_id ?_
    fguard_ok herr0 => hsortLt'
    have hsortLt : nr.sort_id.toNat < rawSortBound (isCertW != 0#32) in0 cert := hsortB ▸ hsortLt'
    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_op_ar ?_; fsteps_straight
    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_op_ar ?_; fsteps_straight
    fguard_ok herr0 => harLe6
    refine wp_join0_same ((nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
      (fun _ har56 => ?_) (fun _ hJSym => ?_)
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSym
      refine ⟨in0, cert, R, hctx, hsortLt, har56, hhm.elim, fun r hr01 hr1 => ?_⟩
      fsteps_straight; apply hQ r hr01; intro h1; have hsymOk := hr1 h1
      cases hisC : (isCertW != 0#32) <;>
        (rw [hisC] at hsortLt hsymOk; exact ⟨hsortLt, harLe6, Or.inl ⟨har56, hsymOk⟩⟩)
    · fguard_split h5 hne5
      · fsteps_straight; exact hJSym (Or.inl h5)
      · fguard_split h6 hne6
        · fsteps_straight; exact hJSym (Or.inr h6)
        · have harLe4 : (nr.op_ar >>> 16).toNat ≤ 4 := nat_le_pred_of_ne
            (nat_le_pred_of_ne harLe6 fun h => hne6 (BitVec.eq_of_toNat_eq h))
            fun h => hne5 (BitVec.eq_of_toNat_eq h)
          refine wp_ld_hdr_add (probHdrAt in0).toBytes_length (d_true rfl) hmPh
            (probHdrAt in0).slice_n_sorts ?_
          refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_sort_id ?_
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPk
          refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
          fsteps_straight
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
          refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne,
            hhm.elim, ?_⟩; dsimp only
          fguard_split har4 harNe4
          · rw [← hkLit]; clear kLit hkLit kDisp hkDisp kArity hkArity
            fsteps_straight
            refine wp_join_same (ts := [i64])
              (fun (bp, ()) => bp = if (isCertW != 0#32) then certPtr else in0Ptr)
              (fun _jBp (bp, ()) hbpEq => ?_)
              (fun _jBp hJBp => by
                fguard_split h0 hne0
                · fsteps_straight; apply hJBp
                  simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                · fsteps_straight; apply hJBp; simp only [bne_iff_ne.mpr hne0, ↓reduceIte])
            subst hbpEq; fsteps_straight
            refine wp_ld_nr0 hmNr rfl ?_
            refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_
            clear hmNr hmPh hmBoth Rboth
            obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeLit
            have hpbSub : rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
                (if (isCertW != 0#32) then certPtr else in0Ptr) = BitVec.ofNat 64 t.2.1 := by
              rw [hlpB.2.2.1, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlpB.2.1),
                bv64_add_sub_self_left]
            have hlitOffEq :
                (((rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
                  (if (isCertW != 0#32) then certPtr else in0Ptr)) +
                  (BitVec.setWidth 64 locNP <<< (2 : Val i64))) + (7 : Val i64)) &&&
                  (0xFFFFFFFFFFFFFFF8 : Val i64) = BitVec.ofNat 64 t.2.2.2.1 := by
              rw [hpbSub, bv64_align8_add_shl2 hpoolOffLt, hlocNP, ← hlpB.2.2.2.2.1]
            refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
              t.1, t.2.2.2.1, Rbuf, congrArg (_ + ·) hlitOffEq, hlpB.1,
              hlocNL ▸ hlpB.2.2.2.2.2.1, rawNodeCtxUpTo_bv_width_pos hctx hsortLt, hmBuf,
              fun r hr01 hr1 => ?_⟩
            clear hmBuf Rbuf; fsteps_straight
            apply hQ r hr01; intro h1; have hlitOk := hr1 h1
            rw [hlocNL] at hlitOk; dsimp only [t] at hlitOk
            cases hisC : (isCertW != 0#32) <;>
              (rw [hisC] at hsortLt hlitOk
               exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, hlitOk⟩)⟩)
          · have harLe3 : (nr.op_ar >>> 16).toNat ≤ 3 :=
              nat_le_pred_of_ne harLe4 fun h => harNe4 (BitVec.eq_of_toNat_eq h)
            refine wp_join0_same (RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
              (fun _ hfr => ?_) (fun _ hJFr => ?_)
            · rw [← hkDisp]; clear kLit hkLit kDisp hkDisp kArity hkArity hmNr hmPh hmBoth Rboth
              rcases cpc_check_one_node_op_dispatch_wp (X := X) Γ
                hCore hInt hBvIdx hBvSimp hctx hfr rfl rfl hhm.elim hQ with
                ⟨hdCore, hdInt, hdBvIdx, hdBvSimp⟩
              refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
                  (nr.op_ar &&& 0xFFFF#32) = 0x0090#32)
                (fun _ hg => hdCore hg) (fun _ hJC1 => ?_)
              fguard_split hleF _
              · fsteps_straight; exact hJC1 (Or.inl hleF)
              · fguard_split h90 _
                · fsteps_straight; exact hJC1 (Or.inr h90)
                · refine wp_join0_same ((0x0020 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                        (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x002F) ∨
                      (nr.op_ar &&& 0xFFFF#32) = 0x0091#32 ∨ (nr.op_ar &&& 0xFFFF#32) = 0x0092#32)
                    (fun _ hg => hdInt hg) (fun _ hJC2 => ?_)
                  refine wp_join0_same True (fun _ _ => ?_) (fun _ hJC2a => by
                    fguard_split hge20 _
                    · fguard_split hle2F _
                      · fsteps_straight; exact hJC2 (Or.inl ⟨hge20, hle2F⟩)
                      · fsteps_straight; exact hJC2a trivial
                    · fsteps_straight; exact hJC2a trivial)
                  fguard_split h91 _
                  · fsteps_straight; exact hJC2 (Or.inr (Or.inl h91))
                  · fguard_split h92 _
                    · fsteps_straight; exact hJC2 (Or.inr (Or.inr h92))
                    · refine wp_join0_same ((0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                            (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B) ∨
                          (nr.op_ar &&& 0xFFFF#32) = 0x006B#32)
                        (fun _ hg => hdBvIdx hg) (fun _ hJC3 => ?_)
                      refine wp_join0_same (¬ (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                          (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B))
                        (fun _ hNot56_5B => ?_) (fun _ hJC3a => by
                          fguard_split hge56 hlt56
                          · fguard_split hle5B hgt5B
                            · fsteps_straight; exact hJC3 (Or.inl ⟨hge56, hle5B⟩)
                            · fsteps_straight; exact hJC3a fun h => Nat.not_le.mpr hgt5B h.2
                          · fsteps_straight; exact hJC3a fun h => Nat.not_le.mpr hlt56 h.1)
                      fguard_split h6B hne6B
                      · fsteps_straight; exact hJC3 (Or.inr h6B)
                      · fguard_split hge40 _
                        · fguard_split hle6E _
                          · exact hdBvSimp ⟨hge40, hle6E, fun h => h.elim hNot56_5B hne6B⟩
                          · fsteps_straight; exact herr0
                        · fsteps_straight; exact herr0
            · rw [← hkArity]; clear kLit hkLit kDisp hkDisp kArity hkArity
              fguard_split har0 harNe0
              · refine wp_ld_nr0 hmNr rfl ?_; fguard_ok herr0 => ha0z
                refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_; fguard_ok herr0 => ha1z
                fsteps_straight
                exact hJFr (rawOpFramedAt_mk hsortLt harLe3 (Or.inl ⟨har0, ha0z, ha1z⟩))
              · refine wp_join0_same (RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                  (fun _ h => hJFr h) (fun _ hJFr1 => ?_)
                fguard_split har1 harNe1
                · refine wp_ld_nr0 hmNr rfl ?_; fguard_ok herr0 => ha0Lt
                  refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_; fguard_ok herr0 => ha1z
                  fsteps_straight
                  exact hJFr1 (rawOpFramedAt_mk hsortLt harLe3
                    (Or.inr (Or.inl ⟨har1, ha0Lt, ha1z⟩)))
                · refine wp_join0_same (RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                    (fun _ h => hJFr1 h) (fun _ hJFr2 => ?_)
                  fguard_split har2 harNe2
                  · refine wp_ld_nr0 hmNr rfl ?_; fguard_ok herr0 => ha0Lt
                    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_; fguard_ok herr0 => ha1Lt
                    fsteps_straight
                    exact hJFr2 (rawOpFramedAt_mk hsortLt harLe3
                      (Or.inr (Or.inr (Or.inl ⟨har2, ha0Lt, ha1Lt⟩))))
                  · have har3 := bv32_eq3_of_le3_ne012 harLe3 harNe0 harNe1 harNe2
                    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_; fguard_ok herr0 => ha1Ge3
                    refine wp_ld_nr0 hmNr rfl ?_
                    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_
                    fguard_ok herr0 => ha01Le'
                    have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ t.2.2.1 := by
                      rwa [cpc_bv64_sw_add_toNat, bv32_setWidth64_toNat, hlocNP] at ha01Le'
                    refine wp_ld_nr0 hmNr rfl ?_
                    refine wp_ld_nr_add (d_true rfl) hmNr nr.slice_a1 ?_
                    clear hmNr hmPh hmBoth Rboth
                    obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolLt
                    refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                      t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, Nat.le_sub_one_of_lt nr.a1.isLt,
                      Nat.add_assoc (t.2.1 / 4) _ _ ▸ Nat.le_trans
                        (Nat.mul_le_mul_left 4 (Nat.add_le_add_left ha01Le _)) hlpB.2.2.2.1,
                      hmBuf, fun rp hrp01 hrp1 => ?_⟩
                    clear hmBuf Rbuf; fguard_ok herr0 => hrpNe; fsteps_straight
                    exact hJFr2 (rawOpFramedAt_mk hsortLt harLe3
                      (Or.inr (Or.inr (Or.inr ⟨har3, ha1Ge3, ha01Le,
                        hrp1 (hrp01.resolve_left hrpNe)⟩))))
  · rw [← hkHdr]; clear kHdr hkHdr kLit hkLit kDisp hkDisp kArity hkArity
    fguard_split hne0 h0
    · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hne0
      clear hmNr hmPh hmBoth Rboth
      have hdagT := hdag; rw [hisC] at hdagT
      have hctxB := hctx.2.2.2; rw [hisC] at hctxB; simp only [↓reduceIte] at hctxB
      have hhmT := hhm.elim; rw [hisC] at hhmT
      obtain ⟨Rall, hmAll⟩ := focus_probHdr_certHdr_and_certNodeRec
        hdagT hctxB.1 (hisC ▸ hselfLt) hhmT
      have hmPhT := sep3_fst (sep3_fst hmAll); have hmChT := sep3_mid (sep3_fst hmAll)
      have hcB := hdagT.2.2; simp only [↓reduceIte] at hcB
      have hlim : (probHdrAt in0).toWire.nSorts.toNat +
          (certHdrAt cert).toWire.nSortsX.toNat < 4294967295 := by simpa [noneId] using hcB.2.2.1
      refine wp_ld_hdr_add (probHdrAt in0).toBytes_length (d_true rfl) hmPhT
        (probHdrAt in0).slice_n_sorts ?_
      refine wp_ld_hdr_add (certHdrAt cert).toBytes_length (d_true rfl) hmChT
        (certHdrAt cert).slice_n_sorts_x ?_; fsteps_straight
      refine wp_ld_hdr_add (certHdrAt cert).toBytes_length (d_true rfl) hmChT
        (certHdrAt cert).slice_n_pool_x ?_
      refine wp_ld_hdr_add (certHdrAt cert).toBytes_length (d_true rfl) hmChT
        (certHdrAt cert).slice_n_lit_x ?_; fsteps_straight; apply hJH
      have hsum : ((probHdrAt in0).n_sorts + (certHdrAt cert).n_sorts_x).toNat =
          (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat := by
        rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_trans hlim (d_true rfl))
      dsimp only [t]; simp only [rawSortBound, rawLocalPoolLit, hisC, ↓reduceIte]
      exact ⟨hsum, rfl, rfl⟩
    · subst h0; fsteps_straight; apply hJH; exact ⟨rfl, rfl, rfl⟩

/-! ## 4. `cpc_check_node_table_wp` -/

public theorem cpc_check_node_table_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_node" cpcCheckOneNodeSpec) :
    ∀ xs m Q X, cpcCheckNodeTableSpec xs m Q X →
      Func.wp Γ cpc_check_node_table_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, count, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hdag, hSortsP, hSymsP, hBranch, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (d_true rfl))
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  have hmPh := bytes_focus_probHdr hdag.1.1
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdag.2.1)) (cpcBufs_in0 hhm.elim)
  let wantBase := if (isCertW != 0#32) then (probHdrAt in0).toWire.nNodes.toNat else 0
  have htotBound : wantBase + count.toNat < 4294967295 := by
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hBranch
      simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hBranch ⊢
      rw [hBranch]; simpa [noneId] using hdag.1.2.2.2.2.2.1
    · rw [hisC] at hBranch hdag; have hcB := hdag.2.2; simp only [↓reduceIte] at hBranch hcB
      simp only [wantBase, hisC, ↓reduceIte]; rw [hBranch.1]; simpa [noneId] using hcB.2.2.2.2
  dsimp only [Func.wp, cpc_check_node_table_body]; fsteps_straight
  refine wp_join_same (ts := [i32]) (fun (baseId, ()) => baseId.toNat = wantBase)
    (fun _jB (baseId, ()) hbaseEq => ?_) (fun _jB hJB => ?_)
  · clear hmPh; fsteps_straight
    refine wp_loop_inv_same (ts := [i32])
      (fun (k, ()) => k.toNat ≤ count.toNat ∧ RawNodePrefixOk (isCertW != 0#32) in0 cert k.toNat)
      (fun (k, ()) => count.toNat - k.toNat)
      (fun _j0 hJ0 => by
        fsteps_straight; apply hJ0
        exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
      (fun _jL (k, ()) ⟨hkLe, hpref⟩ ih => ?_)
    fguard_split hkLt hkGe
    · have hsumNat : (baseId + k).toNat = wantBase + k.toNat := by
        rw [BitVec.toNat_add, hbaseEq, Nat.mod_eq_of_lt (Nat.lt_trans
          (Nat.add_lt_add_left hkLt wantBase) (Nat.lt_trans htotBound (d_true rfl)))]
      have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
        cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hkLt
          (Nat.lt_of_le_of_lt (Nat.le_add_left _ wantBase) (Nat.lt_trans htotBound (d_true rfl))))
      have hctxK : RawNodeCtxUpTo (isCertW != 0#32) in0Ptr in0 certPtr cert (baseId + k).toNat := by
        refine ⟨hdag, hSortsP, hSymsP, ?_⟩
        cases hisC : (isCertW != 0#32)
        · have hcertNil : cert = [] := by
            have hdF := hdag.2.2; rw [hisC] at hdF
            simp only [Bool.false_eq_true, ↓reduceIte] at hdF; exact hdF.2
          rw [hisC] at hBranch hpref; rw [hcertNil] at hpref
          simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add] at hBranch hsumNat ⊢
          rw [hsumNat]; exact ⟨hBranch ▸ hkLt, hpref⟩
        · rw [hisC] at hBranch hpref
          simp only [wantBase, hisC, ↓reduceIte] at hBranch hsumNat ⊢
          rcases hBranch with ⟨hcntEq, hNodesP, hSortsC, hSymsC⟩; rw [hsumNat]
          refine ⟨Nat.le_add_right _ _, hcntEq ▸ Nat.add_lt_add_left hkLt _,
            hNodesP, hSortsC, hSymsC, ?_⟩
          rwa [Nat.add_sub_cancel_left]
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
      refine ⟨in0, cert, R, hctxK, hhm.elim, fun r hr01 hr1 => ?_⟩
      fguard_ok herr0 => hrNe; fsteps_straight; apply ih
      · dsimp only; rw [hk1]; exact nat_sub_add1_lt hkLt
      · have honeOk := hr1 (hr01.resolve_left hrNe); rw [hsumNat] at honeOk
        dsimp only; rw [hk1]
        refine ⟨hkLt, fun i hi => ?_⟩
        by_cases hik : i = k.toNat
        · subst hik; exact honeOk
        · exact hpref i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik)
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hkLe hkGe) ▸ hpref)
  · fguard_split h0 hne0
    · subst h0; fsteps_straight; apply hJB
      simp only [wantBase, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hne0
      refine wp_ld_hdr_add (probHdrAt in0).toBytes_length (d_true rfl) hmPh
        (probHdrAt in0).slice_n_nodes ?_
      fsteps_straight; apply hJB; simp only [wantBase, hisC, ↓reduceIte]; rfl

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
