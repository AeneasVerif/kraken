/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.BvpPoly
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
/-!
# Shared BV Polynomial (`StepOp.subBvp` `0x0085`) WP Proofs Part 2 (`Cpc.CheckCore.Proofs.Sub.Bvp2`)
Proves `<= std3` (`set_option framecalc.check true`)
FrameCalc WP soundness for the remaining 5 BvPoly C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`:
`cpc_bv_lit_matches_hyp_wp`, `cpc_bv_justify_hyp_wp`, `cpc_bv_match_goal_lit_wp`,
`cpc_bv_justify_goal_wp`, `cpc_check_sub_bvp_wp`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

local fc_recipe! bvp_ret0 (herr h) := "
  c0_hsplit_nobound
  · c0fg; exact $herr
  revert hc; intro $h"

local fc_recipe! bvp_ret0_ (herr) := "
  c0_hsplit_nobound
  · c0fg; exact $herr
  clear hc"

local fc_recipe! bvp_ret0_r (herr h) := "
  c0_hsplit_nobound
  rotate_left
  · c0fg; exact $herr
  revert hc; intro $h"

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem len_le64_of_fit {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)
private theorem mul4_div4_add {a b : Nat} (h4 : a % 4 = 0) : a + 4 * b = 4 * (a / 4 + b) := by
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]
private theorem mul8_add8_le {k n : Nat} (h : k < n) : 8 * k + 8 ≤ 8 * n :=
  Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 h
private theorem off_mul8_add8_le {off n k len : Nat} (hbnd : off + 8 * n ≤ len) (hk : k < n) :
    off + 8 * k + 8 ≤ len :=
  Nat.add_assoc off (8 * k) 8 ▸ Nat.le_trans (Nat.add_le_add_left (mul8_add8_le hk) off) hbnd
private theorem off_mul8_sub_le {off n lo hi len : Nat} (hbnd : off + 8 * n ≤ len)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) : off + 8 * lo + 8 * (hi - lo) ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hlo]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hhi) off) hbnd
private theorem mul8_lt64_of_lt32 {x n : Nat} (hx : x < n) (hn : n < 2 ^ 32) : 8 * x < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hx hn) (d_true rfl)) (d_true rfl)
private theorem bv32_add1_of_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]
private theorem bv64_add1_of_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add_toNat (show x.toNat + (1#64).toNat < 2 ^ 64 from Nat.lt_of_le_of_lt hx hn)
private theorem bv64_add4_zext32 (x : BitVec 32) :
    ((4 : Val i64) + BitVec.setWidth 64 x).toNat = 4 + x.toNat := by
  rw [bv64_add_toNat (by
        rw [show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
        exact Nat.lt_trans (Nat.add_lt_add_left x.isLt 4) (d_true rfl)),
    show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
private theorem bv64_zext32_mul4 (u : BitVec 32) :
    BitVec.setWidth 64 u * 4#64 = BitVec.ofNat 64 (4 * u.toNat) := by
  have h4 : 4 * u.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left u.isLt (d_true rfl)) (d_true rfl)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, show (4#64).toNat = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h4, bv64_ofNat_toNat_of_lt h4]
private theorem sub_eq_sub_pred_succ {a b : Nat} (h : b < a) : a - b = (a - b - 1) + 1 :=
  (Nat.sub_add_cancel (Nat.sub_pos_of_lt h)).symm
private theorem le_of_add_mul2_le {a k b c : Nat} (h1 : a + 2 * k ≤ b) (h2 : b ≤ c) : k ≤ c :=
  Nat.le_trans (Nat.le_mul_of_pos_left k (d_true rfl))
    (Nat.le_trans (Nat.le_add_left _ a) (Nat.le_trans h1 h2))
private theorem bv64_sub_mod_of_le {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (2 ^ 64 - a + b) % 2 ^ 64 = b - a := by
  have ha : a ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt hle hb)
  have heq : 2 ^ 64 - a + b = 2 ^ 64 + (b - a) := by
    conv => lhs; rhs; rw [← Nat.add_sub_of_le hle]
    rw [← Nat.add_assoc, Nat.sub_add_cancel ha]
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb)]
private theorem add_le_of_not_sub_lt {a b l : Nat} (hle : a ≤ b) (h : ¬b - a < l) : a + l ≤ b :=
  Nat.add_sub_of_le hle ▸ Nat.add_le_add_left (Nat.le_of_not_lt h) a
private theorem step_prem_rd_bnd {b nP nA i len : Nat} (hi : i < nP)
    (hend : 4 * (b + 4 + nP + nA) ≤ len) : 4 * (b + (4 + i)) + 4 ≤ len := by
  rw [← Nat.mul_succ,
    show (b + (4 + i)).succ = b + 4 + (i + 1) by simp only [Nat.succ_eq_add_one, Nat.add_assoc]]
  exact Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.le_trans (Nat.add_le_add_left hi (b + 4)) (Nat.le_add_right _ nA))) hend
private theorem step_arg_rd_bnd {b nP nA k len : Nat} (hk : k < nA)
    (hend : 4 * (b + 4 + nP + nA) ≤ len) : 4 * (b + (4 + nP + k)) + 4 ≤ len := by
  rw [← Nat.mul_succ,
    show (b + (4 + nP + k)).succ = b + 4 + nP + (k + 1) by
      simp only [Nat.succ_eq_add_one, Nat.add_assoc]]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk (b + 4 + nP))) hend
private theorem bv64_mod8_of_and7 {x : BitVec 64} (h : (x &&& 7#64) = 0#64) : x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    at h1
private theorem ptr_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]
private theorem sliceBytes_len_eq {bs : List UInt8} {off len : Nat} (h : off + len ≤ bs.length) :
    (sliceBytes bs off len).length = len := by
  dsimp only [sliceBytes]
  rw [List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm off len ▸ h))]

private theorem wp_ld_st0_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p w : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m) (ha : a.val = p)
    (heq : st.in0_ptr = w) (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_state_0 hm ha (heq ▸ hk)

private theorem wp_ld_st64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p v w : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 8 ≤ 128)
    (hsl : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_state_u64 off hm ha ho hsl (heq ▸ hk)

private theorem wp_ld_st32_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {v w : BitVec 32} {st : CpcState} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 128)
    (hsl : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_state_u32 off hm ha ho hsl (heq ▸ hk)

private theorem wp_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (d_true rfl) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk

private theorem wp_ld_sh_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (d_true rfl) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk

private theorem bvp2_mem_bpArr {in0Ptr certPtr workPtr bpPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {bpWs : List (BitVec 64)}
    {RcertBp F : Mem 64 → Prop} {m : Mem 64}
    (hcertArr : bytes certPtr cert = (array (t := i64) bpPtr bpWs ⋆ RcertBp))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (array (t := i64) bpPtr bpWs ⋆ (RcertBp ⋆ bytes in0Ptr in0 ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F)) m := by
  have h : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    by fperm hm
  rw [hcertArr] at h; fperm h

private def mkAtomExpr (workPtr : Val i64) (tid flagBv : Val i32) (nvAndW : Val i64)
    (tail : Val i32 → Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .load i64 (Arg.var workPtr) fun ld => .let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 16, ()))
  fun p1 => .load i64 (Arg.var p1.fst) fun ld1 => .let_ (Op.mk (.lshr i64) (Arg.var nvAndW,
  Arg.imm 8, ())) fun p2 => .let_ (Op.mk (.and i64) (Arg.var p2.fst, Arg.imm 255, ())) fun p3 =>
  .group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p4 => .call (as := [i64, i64, i32])
  (bs := [i64]) "cpc_node_addr" (Arg.var ld, Arg.var ld1, Arg.var p4.fst, ()) fun p5 => .let_
  (Op.mk (.add i64) (Arg.var p5.fst, Arg.imm 8, ())) fun p6 => .load i32 (Arg.var p6.fst) fun ld2
  => .let_ (Op.mk (.shl i32) (Arg.imm 2, Arg.imm 16, ())) fun p7 => .let_ (Op.mk (.or i32) (Arg.var
  p4.snd.fst, Arg.var p7.fst, ())) fun p8 => .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (Arg.var
  ld2, Arg.var p8.fst, ())) fun p9 => .jnz (Arg.var p9.fst) (.ret (Arg.imm 0, ())) (.load i32
  (Arg.var p5.fst) fun ld3 => .let_ (Op.mk (.add i64) (Arg.var p5.fst, Arg.imm 4, ())) fun p10 =>
  .load i32 (Arg.var p10.fst) fun ld4 => .let_ (Op.mk (.shl i64) (Arg.imm 3, Arg.imm 32, ()))
  fun p11 => .let_ (Op.mk (.or i64) (Arg.var p11.fst, Arg.var p3.fst, ())) fun p12 => .call (as :=
  [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (Arg.var ld, Arg.var ld1, Arg.var ld3, ()) fun p13
  => .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p13.fst, Arg.var p12.fst, ())) fun p14
  => .jnz (Arg.var p14.fst) (.ret (Arg.imm 0, ())) (tail ld3 ld4))) Blocks.nil) (fun Jhdr => .let_
  (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var flagBv, Arg.imm 1, ())) fun c1 => .jnz (Arg.var
  c1.fst) (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not" (Arg.var ld, Arg.var ld1,
  Arg.var tid, ()) fun un => .group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun q => .jump
  Jhdr.fst (Arg.var q.fst, Arg.var q.snd.fst, ())) Blocks.nil) fun J2 => .let_ (Op.mk (.cmp .ne i32
  .bool (by decide)) (Arg.var un.fst, Arg.imm 4294967295, ())) fun c2 => .jnz (Arg.var c2.fst)
  (.jump J2.fst (Arg.var un.fst, Arg.imm 13, ())) (.jump J2.fst (Arg.var tid, Arg.imm 14, ())))
  (.jump Jhdr.fst (Arg.var tid, Arg.imm 13, ())))

private theorem wp_bv_atom_prefix (Γ : Env) (tail : Val i32 → Val i32 → Expr Val Cont [i64])
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec) {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64} {tid flagBv : BitVec 32}
    {nvAndW : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hw : ValidWidth ((nvAndW >>> 8) &&& 0xFF#64).toNat)
    (htidLt : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
      (computeWorkLayout p.header.nNodes.toNat c.header)
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hret0M : Q (0#64, ()) m)
    (hTail : ∀ (eqTid : Nat) (wantOp : UInt16) (nr : NodeRec),
      (((flagBv == 1#32) = false ∧ eqTid = tid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
       ((flagBv == 1#32) = true ∧
         ((∃ inner, subUnwrapNot? ⟨p, c⟩ tid.toNat = some inner ∧ inner ≠ noneId ∧
             eqTid = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
          (subUnwrapNot? ⟨p, c⟩ tid.toNat = none ∧
             eqTid = tid.toNat ∧ wantOp = NodeOp.distinct.toUInt16)))) →
      eqTid < (⟨p, c⟩ : DagView).nNodes → (⟨p, c⟩ : DagView).nodeRec? eqTid = some nr →
      nr.ar = .inline2 → nr.op = wantOp → nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes →
      nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes →
      (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat →
      (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat →
      certPtr.toNat + cert.length < 2 ^ 64 → wp Γ Q X (tail nr.a0.toBitVec nr.a1.toBitVec) m) :
    wp Γ Q X (mkAtomExpr workPtr tid flagBv nvAndW tail) m := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hi := rawDagCtx_inv hctx; have hi1 := hi.2.2.2.2.2.2; have hi2 := hi1.2.2.2.2.2.2
  have hi3 := hi2.2.2.2.2.2.2
  have hpHdr := hi.2.2.1; have hcHdr := hi.2.2.2.1; have hnP := hi1.1; have hnC := hi2.1
  have haNodesSz : allNodes.size = d.nNodes := hi3.2.2.1; have hnodePack := hi3.2.2.2.2
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC; have hcertFit := hdagC.2.1
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp [d, DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  obtain ⟨_, hmSt⟩ := cpcWork_focus_state hm
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    by fperm hm
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    by unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  dsimp only [mkAtomExpr]
  refine wp_ld_st0_eq hmSt rfl hstIn0 ?_; c0fg
  refine wp_ld_st64_eq 16 hmSt (congrArg (_ + ·) rfl) (d_true rfl) ws.state.slice_cert_ptr
    hstCert ?_; c0fg
  refine wp_unwrap_eq_or_diseq_hdr hUnwrap hctx hmDag rfl rfl rfl rfl htidLt
    fun eqBv wantBv wantOp heqLt hwantBv hwantCases hhdr => ?_
  obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt heqLt
  have hnb := nodeRec_bounds_of_rawDagCtx hctx heqLt hnr; dsimp only at hnb
  have hnb1 := hnb.2.2.2.2; have ha0Eq := hnb1.1; have ha1Eq := hnb1.2.1
  have hopEq := hnb1.2.2.2.1; have harEq := hnb1.2.2.2.2.1
  c0_hcall hAddr
  refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact heqLt, hmBufs, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact heqLt) hmBufs
  let raw := rawNodeRec in0 cert eqBv.toNat
  change (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqBv.toNat) raw.toBytes ⋆ Rnode) m at hmNode
  dsimp only; c0fg; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
  frecipe bvp_ret0 hret0M hopArEq
  obtain ⟨har2, hopW⟩ := bvp_decode_op_ar_inline2 hopEq harEq hwantBv hopArEq
  have hcs := bvp_children_sorts_eq hctx heqLt hnr har2 (by rw [hopW]; exact hwantCases)
  have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hcs.1 heqLt
  have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans hcs.2.1 heqLt
  refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_); c0fg
  refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_); c0fg
  c0_hcall hSpack
  refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact ha0Lt,
    (hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)).1, hmBufs, ?_⟩
  dsimp only; frecipe bvp_ret0 hret0M hspEqB
  have hspRaw : rawNodeSpack in0 cert nr.a0.toNat = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) := by
    have hwB : ((nvAndW >>> 8) &&& 0xFF#64) = BitVec.ofNat 64 w := by
      dsimp only [w]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change rawNodeSpack in0 cert nr.a0.toNat = ((3#64 <<< 32) ||| ((nvAndW >>> 8) &&& 0xFF#64))
      at hspEqB
    rw [hwB] at hspEqB; exact hspEqB
  have ha0Sort : d.nodeSortExt nr.a0.toNat = .bv w :=
    (((hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)).2.2.2.2.2.1 w
      (Nat.lt_of_le_of_lt (validWidth_le64 hw) (d_true rfl))).mp hspRaw).2.2
  exact hTail eqBv.toNat wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort
    (hcs.2.2.trans ha0Sort) hcertFit

public theorem cpc_bv_lit_matches_hyp_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hUnwrap : Γ.Has "cpc_unwrap_not"
    cpcUnwrapNotSpec) (hDiff : Γ.Has "cpc_bv_check_diff_eq" cpcBvCheckDiffEqSpec) : ∀ xs m Q X,
    cpcBvLitMatchesHypSpec xs m Q X → Func.wp Γ cpc_bv_lit_matches_hyp_body xs m Q X := by
  rintro ⟨workPtr, tid, isNegBv, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F, hs⟩
  have hs1 := hs.2.2.2.2; have hs2 := hs1.2.2.2.2; have hs3 := hs2.2.2.2.2
  have hQ := hs3.2.2
  dsimp only [Func.wp, cpc_bv_lit_matches_hyp_body]
  refine wp_bv_atom_prefix Γ _ hAddr hSpack hUnwrap hs.1 hs.2.2.2.1 hs1.1 hs1.2.2.2.1 hs3.2.1
    (hQ 0#64 m (Or.inl rfl) hs3.2.1 (fun h => absurd h (d_true rfl)))
    fun eqTid wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort _ => ?_
  have mkDiff : ∀ (a b : BitVec 32) (mx : Mem 64) {Q' : Post [i64]} {X' : XPost},
      a.toNat < (⟨p, c⟩ : DagView).nNodes → b.toNat < (⟨p, c⟩ : DagView).nNodes →
      (⟨p, c⟩ : DagView).nodeSortExt a.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat →
      (⟨p, c⟩ : DagView).nodeSortExt b.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) mx →
      (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
          (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          ws ⋆ F) m' →
        (r = 1#64 → ∀ val : Nat → BitVec ((nvAndW >>> 8) &&& 0xFF#64).toNat,
          IsBvHom ⟨p, c⟩ ((nvAndW >>> 8) &&& 0xFF#64).toNat val →
          val a.toNat - val b.toNat = evalPoly (fun v => val
            ((auxVmapTids (cert.drop vmapOff) 0 (nvAndW &&& 0xFF#64).toNat).getD v 0).toNat)
            poly) → Q' (r, ()) m') →
      cpcBvCheckDiffEqSpec (workPtr, BitVec.setWidth 64 a |||
        (BitVec.setWidth 64 b <<< (OfNat.ofNat 32 : Nat)), vmapPtr, nvAndW, polyPtr, ())
        mx Q' X' := by
    intro a b mx Q' X' haLt hbLt haS hbS hmx hk
    have hp := bvp_pack_pair32_parts a b
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs1.1, hs1.2.1, hs1.2.2.1,
      by rw [hp.1]; exact haLt, by rw [hp.2]; exact hbLt,
      by rw [hp.1]; exact haS, by rw [hp.2]; exact hbS,
      hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs3.1, hmx, fun r m' h01 hm' hok =>
        hk r m' h01 hm' fun hr val hHom => by have h := hok hr val hHom; rwa [hp.1, hp.2] at h⟩
  c0fg; c0_hcall hDiff
  refine mkDiff nr.a0.toBitVec nr.a1.toBitVec m ha0Lt ha1Lt ha0Sort ha1Sort hs3.2.1 ?_
  intro rc1 m1 _ hm1 hok1; dsimp only; c0_hsplit_nobound
  · c0fg
    exact hQ 1#64 m1 (Or.inr rfl) hm1 fun _ =>
      ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort, Or.inl (hok1 hc)⟩
  c0fg; c0_hcall hDiff
  refine mkDiff nr.a1.toBitVec nr.a0.toBitVec m1 ha1Lt ha0Lt ha1Sort ha0Sort hm1 ?_
  intro rc2 m2 h01_2 hm2 hok2; dsimp only; c0fg
  exact hQ rc2 m2 h01_2 hm2 fun hrc2 =>
    ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort, Or.inr (hok2 hrc2)⟩

private theorem with_bvp_step_ctx {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr
    workLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {R : Prop}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p
      rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (k : let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
      RawDagFramed true in0Ptr in0 certPtr cert → c.header = (certHdrAt cert).toWire →
      RawCertFramed cert → certPtr.toNat + cert.length < 2 ^ 64 → d.nNodes < 2 ^ 32 →
      s.header.concl.toNat < d.nNodes → stepIdx ≤ ws.fact.length →
      wl.scratchOff ≤ workLen.toNat →
      (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + (workLen.toNat - wl.scratchOff) < 2 ^ 64 →
      c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length →
      s.prems.size = s.header.nPrem.toNat → s.args.size = s.header.nArg.toNat →
      stepOff % 4 = 0 → stepOff + 4 * pos + 16 ≤ cert.length →
      4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length →
      (sh.opc_flags >>> 16 = 0#32 ↔ s.header.flags = stepFlagNone) →
      s.header.concl = UInt32.ofBitVec sh.concl → s.header.nPrem = UInt32.ofBitVec sh.n_prem →
      s.header.nArg = UInt32.ofBitVec sh.n_arg →
      (∀ j (hj : j < s.prems.size),
        s.prems[j]'hj = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + j))) →
      (∀ k (hk : k < s.args.size),
        s.args[k]'hk = UInt32.ofNat
          (u32AtBytes cert (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k))) →
      rawNodeBound true in0 cert = d.nNodes →
      (certHdrAt cert).aux_bytes = c.header.auxBytes.toBitVec →
      ws.state.in0_ptr = in0Ptr → ws.state.cert_ptr = certPtr → ws.state.work_len = workLen →
      ws.state.fact_off = BitVec.ofNat 64 wl.factOff →
      ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff →
      ws.state.total_nodes = BitVec.ofNat 32 d.nNodes → ws.state.total_nodes.toNat = d.nNodes → R) :
    R := by
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  have u1 := hu.2.2.2.2.2.2.2; have u2 := u1.2.2.2.2.2.2.2
  have hi := rawDagCtx_inv hact.1; have hi1 := hi.2.2.2.2.2.2; have hi2 := hi1.2.2.2.2.2.2
  have hnP := hi1.1; have hnC := hi2.1
  have htotND32 := hu.2.2.1; have hwFit := hact.2.1; have hwlLe := hact.2.2.1
  have hconclLt : s.header.concl.toNat < (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hnP, hnC]; exact hact.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hnP, ← hnC]; exact htotND32
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrLeWl : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrLt64 : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hscrLeWl workLen.isLt
  have hscrFit : (workPtr + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64 := by
    rw [bv64_add_toNat (by
          rw [bv64_ofNat_toNat_of_lt hscrLt64]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hscrLeWl _) hwFit),
      bv64_ofNat_toNat_of_lt hscrLt64, Nat.add_assoc, Nat.add_sub_of_le hscrLeWl]
    exact hwFit
  have hsf := stepHdr_fields_of_toWire u2.2.2.2.1
  have hstTotNat := u1.2.2.2.2.2.1
  exact k hact.1.1 hi.2.2.2.1 hu.1 hu.2.1 htotND32 hconclLt
    u1.2.2.2.2.2.2.1 hscrLeWl hscrFit hu.2.2.2.2.2.1 u2.2.2.2.2.1 u2.2.2.2.2.2.1
    u2.1 u2.2.1 u2.2.2.1 hsf.2.2.1 hsf.2.2.2.1 hsf.2.2.2.2.1 hsf.2.2.2.2.2
    u2.2.2.2.2.2.2.1 u2.2.2.2.2.2.2.2 hu.2.2.2.1 (BitVec.eq_of_toNat_eq hu.2.2.2.2.2.2.1)
    u1.1 u1.2.1 u1.2.2.1 u1.2.2.2.1 u1.2.2.2.2.1
    (BitVec.eq_of_toNat_eq (by rw [hstTotNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotND32]))
    hstTotNat

private def mkJustifyPool {V : Ty → Type} {C : List Ty → Type} (fn : String) (cf : Val i32)
    (p0 : Tup V [i64, i64, i64, i64, i64]) (in0Ld certLd p16f : V i64) (p11f : V i32) :
    Expr V C [i64] :=
  .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base"
    (Arg.var in0Ld, Arg.var certLd, Arg.var p11f, ()) fun p24 => .group (sig := [[i32]])
  (fun Jk => Blocks.cons (fun p25 => .let_ (Op.mk (.add i64) (Arg.var p16f, Arg.imm 4, ())) fun p26
  => .load i32 (Arg.var p26.fst) fun a1PLd => .let_ (Op.mk (.cmp .ult i32 .bool (by decide))
  (Arg.var p25.fst, Arg.var a1PLd, ())) fun p27 => .jnz (Arg.var p27.fst) (.load i32 (Arg.var p16f)
  fun a0PLd => .let_ (Op.mk (.zext 32 64) (Arg.var a0PLd, ())) fun p28 => .let_ (Op.mk (.zext 32 64)
  (Arg.var p25.fst, ())) fun p29 => .let_ (Op.mk (.add i64) (Arg.var p28.fst, Arg.var p29.fst, ()))
  fun p30 => .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var p24.fst, Arg.var p30.fst,
  ()) fun p31 => .call (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst,
  Arg.var p31.fst, Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst,
  Arg.var p0.snd.snd.snd.snd.fst, ()) fun rK => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
  (Arg.var rK.fst, Arg.imm 1, ())) fun cK => .jnz (Arg.var cK.fst) (.ret (Arg.imm 1, ())) (.let_
  (Op.mk (.add i32) (Arg.var p25.fst, Arg.imm 1, ())) fun kn => .jump Jk.fst (Arg.var kn.fst, ())))
  (.ret (Arg.imm 0, ()))) Blocks.nil) (fun Jk => .jump Jk.fst (Arg.imm 0, ()))

private def mkJustifyConcl {V : Ty → Type} {C : List Ty → Type} (fn : String) (cf : Val i32)
    (p0 : Tup V [i64, i64, i64, i64, i64]) (in0Ld certLd : V i64) (conclLd : V i32) :
    Expr V C [i64] :=
  .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.imm 108, ())) fun p8 => .load i32 (Arg.var p8.fst)
  fun totLd2 => .let_ (Op.mk (.zext 32 64) (Arg.var totLd2, ())) fun p9 => .let_ (Op.mk (.add i64)
  (Arg.var p9.fst, Arg.imm 1, ())) fun p10 => .group (sig := [[i32, i64]]) (fun Jc => Blocks.cons
  (fun p11 => .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p11.snd.fst, Arg.imm 0, ()))
  fun p12 => .jnz (Arg.var p12.fst) (.let_ (Op.mk (.sub i64) (Arg.var p11.snd.fst, Arg.imm 1, ()))
  fun p13 => .call (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var
  p11.fst, Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst,
  Arg.var p0.snd.snd.snd.snd.fst, ()) fun p14 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
  (Arg.var p14.fst, Arg.imm 1, ())) fun p15 => .jnz (Arg.var p15.fst) (.ret (Arg.imm 1, ())) (.call
  (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (Arg.var in0Ld, Arg.var certLd,
  Arg.var p11.fst, ()) fun p16 => .let_ (Op.mk (.add i64) (Arg.var p16.fst, Arg.imm 8, ())) fun p17
  => .load i32 (Arg.var p17.fst) fun ld6 => .let_ (Op.mk (.and i32) (Arg.var ld6, Arg.imm 65535,
  ())) fun p18 => .let_ (Op.mk (.add i64) (Arg.var p16.fst, Arg.imm 8, ())) fun p19 => .load i32
  (Arg.var p19.fst) fun ld7 => .let_ (Op.mk (.lshr i32) (Arg.var ld7, Arg.imm 16, ())) fun p20 =>
  .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (Arg.var p18.fst, Arg.imm 10, ())) fun p21 => .jnz
  (Arg.var p21.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var
  p20.fst, Arg.imm 2, ())) fun p22 => .jnz (Arg.var p22.fst) (.load i32 (Arg.var p16.fst) fun a0Ld
  => .call (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var a0Ld,
  Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst,
  ()) fun rL => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rL.fst, Arg.imm 1, ()))
  fun cL => .jnz (Arg.var cL.fst) (.ret (Arg.imm 1, ())) (.let_ (Op.mk (.add i64)
  (Arg.var p16.fst, Arg.imm 4, ())) fun pa1 => .load i32 (Arg.var pa1.fst) fun a1Ld => .jump
  Jc.fst (Arg.var a1Ld, Arg.var p13.fst, ()))) (.let_ (Op.mk (.cmp .eq i32 .bool (by decide))
  (Arg.var p20.fst, Arg.imm 3, ())) fun p23 => .jnz (Arg.var p23.fst) (mkJustifyPool fn cf p0
  in0Ld certLd p16.fst p11.fst) (.ret (Arg.imm 0, ())))))) (.ret (Arg.imm 0, ()))) Blocks.nil)
  (fun Jc => .jump Jc.fst (Arg.var conclLd, Arg.var p10.fst, ()))

private def mkJustifyFunc (fn : String) (pf cf : Val i32) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fun _ _ p0 => .load i64 (Arg.var p0.fst) fun in0Ld => .let_ (Op.mk (.add i64) (Arg.var p0.fst,
  Arg.imm 16, ())) fun p1 => .load i64 (Arg.var p1.fst) fun certLd => .let_ (Op.mk (.add i64)
  (Arg.var p0.snd.fst, Arg.imm 4, ())) fun p2 => .load i32 (Arg.var p2.fst) fun conclLd => .let_
  (Op.mk (.add i64) (Arg.var p0.snd.fst, Arg.imm 8, ())) fun p3 => .load i32 (Arg.var p3.fst)
  fun npLd => .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.imm 48, ())) fun p4 => .load i64 (Arg.var
  p4.fst) fun foLd => .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.var foLd, ())) fun p5 => .group
  (sig := [[i32]]) (fun Jp => Blocks.cons (fun p6 => .let_ (Op.mk (.cmp .ult i32 .bool (by decide))
  (Arg.var p6.fst, Arg.var npLd, ())) fun p7 => .jnz (Arg.var p7.fst) (.let_ (Op.mk (.zext 32 64)
  (Arg.var p6.fst, ())) fun p8 => .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var p8.fst, ())) fun p9 =>
  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var p0.snd.fst, Arg.var p9.fst, ())
  fun p10 => .let_ (Op.mk (.zext 32 64) (Arg.var p10.fst, ())) fun p11 => .let_ (Op.mk (.mul i64)
  (Arg.var p11.fst, Arg.imm 4, ())) fun p12 => .let_ (Op.mk (.add i64) (Arg.var p5.fst,
  Arg.var p12.fst, ())) fun p13 => .load i32 (Arg.var p13.fst) fun ftLd => .group (sig := [[]])
  (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add i32) (Arg.var p6.fst, Arg.imm 1, ())) fun pn =>
  .jump Jp.fst (Arg.var pn.fst, ())) Blocks.nil) fun Jnext => .let_ (Op.mk (.add i64)
  (Arg.var p0.fst, Arg.imm 108, ())) fun p14 => .load i32 (Arg.var p14.fst) fun totLd => .let_
  (Op.mk (.cmp .ult i32 .bool (by decide)) (Arg.var ftLd, Arg.var totLd, ())) fun p15 => .jnz
  (Arg.var p15.fst) (.call (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst,
  Arg.var ftLd, Arg.imm pf, Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst,
  Arg.var p0.snd.snd.snd.snd.fst, ()) fun rP => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
  (Arg.var rP.fst, Arg.imm 1, ())) fun cP => .jnz (Arg.var cP.fst) (.ret (Arg.imm 1, ())) (.jump
  Jnext.fst ())) (.jump Jnext.fst ())) (mkJustifyConcl fn cf p0 in0Ld certLd conclLd)) Blocks.nil)
  (fun Jp => .jump Jp.fst (Arg.imm 0, ()))

private theorem wp_bv_justify_gen (Γ : Env) (fn : String) (pf cf : Val i32)
    (litSpec : Spec [i64, i32, i32, i64, i64, i64] [i64])
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hLit : Γ.Has fn litSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {vmapPtr nvAndW payPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec}
    {premTerms : List TermId} {matchPrem matchConcl : Nat → Prop} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p
      rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
      (computeWorkLayout p.header.nNodes.toNat c.header)
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hCallP : ∀ (tidBv : BitVec 32) (mx : Mem 64) (Q' : Post [i64]) (X' : XPost),
      tidBv.toNat < (⟨p, c⟩ : DagView).nNodes →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) mx →
      (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
          (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          ws ⋆ F) m' →
        (r = 1#64 → matchPrem tidBv.toNat) → Q' (r, ()) m') →
      litSpec (workPtr, tidBv, pf, vmapPtr, nvAndW, payPtr, ()) mx Q' X')
    (hCallC : ∀ (tidBv : BitVec 32) (mx : Mem 64) (Q' : Post [i64]) (X' : XPost),
      tidBv.toNat < (⟨p, c⟩ : DagView).nNodes →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) mx →
      (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
          (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          ws ⋆ F) m' →
        (r = 1#64 → matchConcl tidBv.toNat) → Q' (r, ()) m') →
      litSpec (workPtr, tidBv, cf, vmapPtr, nvAndW, payPtr, ()) mx Q' X')
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
        (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' →
      (r = 1#64 → DagClauseJustifies ⟨p, c⟩ premTerms s.header.concl matchPrem matchConcl) →
      Q (r, ()) m') :
    Func.wp Γ (mkJustifyFunc fn pf cf) (workPtr, stepPtr, vmapPtr, nvAndW, payPtr, ()) m Q X := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepOff := c.header.layout.stepOff
  let InvMem : Mem 64 → Prop := DagWorkMem in0Ptr certPtr workPtr in0 cert wl remScr ws F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (d_true rfl))
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  refine with_bvp_step_ctx hact fun hdag _ _ hcertFit htotND32 hconclLt hnStepsLeFact _ _ _
    hpremSz _ hstep4 hstepPos16 hstepEnd _ hconclEq hnpEq _ hpremsAt _ hnodeBoundEq _
    hstIn0 hstCert _ hstFactOff _ hstTotN _ => ?_
  have hctx := hact.1; have hresPrems := hact.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, mul4_div4_add hstep4]
  have hmSt : ∀ {mx}, InvMem mx → ∃ Rst, (bytes workPtr ws.state.toBytes ⋆ Rst) mx :=
    fun hmx => cpcWork_focus_state hmx
  have hmCert : ∀ {mx}, InvMem mx →
      (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => by fperm hmx
  have hmDag : ∀ {mx}, InvMem mx →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => by fperm hmx
  have hmBufs : ∀ {mx}, InvMem mx →
      (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => by unfold cpcBufs; simp only [↓reduceIte]; fperm hmx
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hstepPos16
    (len_le64_of_fit hcertFit) (hmCert hm)
  obtain ⟨_, hmSt0⟩ := hmSt hm
  dsimp only [Func.wp, mkJustifyFunc]
  refine wp_ld_st0_eq hmSt0 rfl hstIn0 ?_; c0fg
  refine wp_ld_st64_eq 16 hmSt0 (congrArg (_ + ·) rfl) (d_true rfl)
    ws.state.slice_cert_ptr hstCert ?_; c0fg
  refine wp_ld_sh_off 4 hmSh (by rw [hstepPtr]; rfl) (d_true rfl) sh.slice_concl ?_; c0fg
  refine wp_ld_sh_off 8 hmSh (by rw [hstepPtr]; rfl) (d_true rfl) sh.slice_n_prem ?_; c0fg
  refine wp_ld_st64_eq 48 hmSt0 (congrArg (_ + ·) rfl) (d_true rfl)
    ws.state.slice_fact_off hstFactOff ?_; c0fg
  let factPtr := workPtr + BitVec.ofNat 64 wl.factOff
  refine wp_loop_inv (ts := [i32])
    (fun q mp => q.1.toNat ≤ s.header.nPrem.toNat ∧ InvMem mp)
    (fun q _ => s.header.nPrem.toNat - q.1.toNat)
    (fun _ hJp => by c0fg; exact hJp (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
    (fun _ q mp hI ihP => ?_)
  have hmP := hI.2; let pBv := q.1; c0_hsplit_nobound
  · have hpLt : pBv.toNat < s.header.nPrem.toNat := by rw [hnpEq]; exact hc
    have hpLtSz : pBv.toNat < s.prems.size := by rw [hpremSz]; exact hpLt
    have h4p := bv64_add4_zext32 pBv
    c0fg; c0_hcall hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit,
      by rw [h4p]; exact step_prem_rd_bnd hpLt hstepEnd, hmCert hmP, ?_⟩
    dsimp only
    have hpidEq : BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat)) =
        (s.prems[pBv.toNat]'hpLtSz).toBitVec := by
      rw [h4p, ← Nat.add_assoc (stepOff / 4 + pos) 4 pBv.toNat, hpremsAt pBv.toNat hpLtSz]; rfl
    rw [hpidEq]; obtain ⟨hpidFw, _, _, hftidMem⟩ := rawResolvePrems?_at_idx hresPrems
      hnStepsLeFact (pIdx := pBv.toNat) (by simpa using hpLtSz)
    simp only [Array.getElem_toList] at hpidFw hftidMem; let pid := s.prems[pBv.toNat]'hpLtSz
    obtain ⟨_, hmFactP⟩ := cpcWork_focus_fact hmP
    c0fg; refine bvp_wp_load_array_u32_loc factPtr pid.toNat hpidFw hmFactP
      (by dsimp [Arg.val, pid, factPtr]; rw [bv64_zext32_mul4 pid.toBitVec]; rfl) ?_
    let ftidBv := ws.fact[pid.toNat]'hpidFw
    have hp1 : (pBv + 1#32).toNat = pBv.toNat + 1 := bv32_add1_of_lt hpLt s.header.nPrem.toNat_lt
    obtain ⟨_, hmStP⟩ := hmSt hmP
    c0_hstep_nobound; c0fg
    refine wp_ld_st32_eq 108 hmStP (congrArg (_ + ·) rfl) (d_true rfl)
      ws.state.slice_total_nodes hstTotN ?_
    c0_hsplit_nobound
    rotate_left
    · c0_hfast_nobound
      exact ihP (pBv + 1#32, ()) mp
        (by dsimp only; rw [hp1]; exact Nat.sub_lt_sub_left hpLt (Nat.lt_succ_self _))
        ⟨hp1 ▸ hpLt, hmP⟩
    have hftLt : ftidBv.toNat < d.nNodes := by rwa [Nat.mod_eq_of_lt htotND32] at hc
    c0_hcall hLit
    refine hCallP ftidBv mp _ X hftLt hmP ?_; intro rcP mp1 _ hmp1 hokP; dsimp only
    c0_hsplit_nobound
    · c0_hfast_nobound
      exact hQ 1#64 mp1 (Or.inr rfl) hmp1 fun _ =>
        Or.inl ⟨UInt32.ofBitVec ftidBv, hftidMem, hftLt, hokP hc⟩
    · c0_hfast_nobound
      exact ihP (pBv + 1#32, ()) mp1
        (by dsimp only; rw [hp1]; exact Nat.sub_lt_sub_left hpLt (Nat.lt_succ_self _))
        ⟨hp1 ▸ hpLt, hmp1⟩
  · dsimp only [mkJustifyConcl]; obtain ⟨_, hmStP⟩ := hmSt hmP
    c0fg; refine wp_ld_st32_eq 108 hmStP (congrArg (_ + ·) rfl) (d_true rfl)
      ws.state.slice_total_nodes hstTotN ?_; c0fg
    have hconclBvEq : sh.concl = s.header.concl.toBitVec := by rw [hconclEq]
    refine wp_loop_inv (ts := [i32, i64])
      (fun q mc => q.1.toNat < d.nNodes ∧ InvMem mc ∧
        (DagOrHasDisjunct d matchConcl q.1.toNat →
         DagOrHasDisjunct d matchConcl s.header.concl.toNat))
      (fun q _ => q.2.1.toNat)
      (fun _ hJc => by
        c0fg; exact hJc (sh.concl, _, ()) mp
          ⟨by rw [hconclBvEq]; exact hconclLt, hmP, by rw [hconclBvEq]; exact id⟩)
      (fun _ q mc hI ihC => ?_)
    have hcurLt := hI.1; have hmC := hI.2.1; have hcont := hI.2.2
    let curBv := q.1; let budBv := q.2.1
    frecipe bvp_ret0_r (hret0 mc hmC) hbudPos
    have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1#64).toNat = 1 from rfl]; exact hbudPos)),
        show (1#64).toNat = 1 from rfl]; exact Nat.sub_lt hbudPos (d_true rfl)
    c0fg; c0_hcall hLit
    refine hCallC curBv mc _ X hcurLt hmC ?_; intro rc0 mc1 _ hmc1 hok0; dsimp only
    c0_hsplit_nobound
    · c0fg; exact hQ 1#64 mc1 (Or.inr rfl) hmc1 fun _ => Or.inr (hcont (.here hcurLt (hok0 hc)))
    obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt hcurLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hcurLt hnr; dsimp only at hnb
    have hnb1 := hnb.2.2.2.2; have hnb2 := hnb1.2.2.2.2; have hnb3 := hnb2.2.2.2.2
    have ha0Eq := hnb1.1; have ha1Eq := hnb1.2.1; have hopEq := hnb1.2.2.2.1
    have harEq := hnb2.1; have hInl2B := hnb3.1; have hPoolB := hnb3.2.1
    c0_hcall hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact hcurLt, hmBufs hmc1, ?_⟩
    obtain ⟨Rnode, hmNode1⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
      (hmBufs hmc1)
    let raw := rawNodeRec in0 cert curBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ Rnode) mc1
      at hmNode1
    dsimp only; c0fg; refine wp_ld_nr_opar hmNode1 (congrArg (_ + ·) rfl) ?_
    c0fg; refine wp_ld_nr_opar hmNode1 (congrArg (_ + ·) rfl) ?_
    frecipe bvp_ret0 (hret0 mc1 hmc1) hopOrB
    have hopOr : nr.op = NodeOp.or.toUInt16 :=
      bvp_u16_of_bv32 (hopEq.symm.trans hopOrB) (d_true rfl)
    c0_hstep_nobound; c0_hsplit_nobound
    · have har2 : nr.ar = .inline2 := bvp_ar_of_bv32 (harEq.symm.trans hc) (d_true rfl)
      have ⟨ha0LtCur, ha1LtCur⟩ : nr.a0.toNat < curBv.toNat ∧ nr.a1.toNat < curBv.toNat := by
        rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
        · rw [hopOr] at hdt; exact absurd hdt (d_true rfl)
        · exact ⟨h0, h1⟩
      have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans ha0LtCur hcurLt
      have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans ha1LtCur hcurLt
      refine wp_ld_nr_a0 hmNode1 rfl (ha0Eq ▸ ?_); c0_hcall hLit
      refine hCallC nr.a0.toBitVec mc1 _ X ha0Lt hmc1 ?_
      intro rcL mc2 _ hmc2 hokL; dsimp only; c0_hsplit_nobound
      · c0_hfast_nobound
        exact hQ 1#64 mc2 (Or.inr rfl) hmc2 fun _ =>
          Or.inr (hcont (.inline2Left hcurLt hnr hopOr har2 ha0Lt (hokL hc)))
      obtain ⟨_, hmNode2⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
        (hmBufs hmc2)
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ _) mc2
        at hmNode2
      c0fg; refine wp_ld_nr_a1 hmNode2 (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
      c0_hfast_nobound; exact ihC (nr.a1.toBitVec, budBv - 1#64, ()) mc2 hbud1
        ⟨ha1Lt, hmc2, fun htail => hcont (.inline2Right hcurLt hnr hopOr har2 htail)⟩
    · frecipe bvp_ret0_r (hret0 mc1 hmc1) har3B
      dsimp only [mkJustifyPool]
      have har3 : nr.ar = .pooled := bvp_ar_of_bv32 (harEq.symm.trans har3B) (d_true rfl)
      have hpB := hPoolB har3
      have hpoolFit : nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode curBv.toNat).size := hpB.1
      have hpoolCh : ∀ j (_hj : j < nr.a1.toNat)
          (h : nr.a0.toNat + j < (d.poolForNode curBv.toNat).size),
          ((d.poolForNode curBv.toNat)[nr.a0.toNat + j]'h).toNat < curBv.toNat := by
        rcases hpB.2 with ⟨hdt, _, _, _⟩ | ⟨_, _, hch⟩
        · rw [hopOr] at hdt; exact absurd hdt (d_true rfl)
        · exact hch
      c0_hcall hPool; refine ⟨in0, cert, _, hdag, hmDag hmc1, ?_⟩; dsimp only; c0fg
      refine wp_loop_inv (ts := [i32])
        (fun q mk => q.1.toNat ≤ nr.a1.toNat ∧ InvMem mk)
        (fun q _ => nr.a1.toNat - q.1.toNat)
        (fun _ hJk => by c0fg; exact hJk (0#32, ()) mc1 ⟨Nat.zero_le _, hmc1⟩)
        (fun _ q mk hIK ihK => ?_)
      have hmK := hIK.2; let kBv := q.1
      obtain ⟨_, hmNodeK⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
        (hmBufs hmK)
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ _) mk at hmNodeK
      c0fg; refine wp_ld_nr_a1 hmNodeK (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
      frecipe bvp_ret0_r (hret0 mk hmK) hkLt
      refine wp_ld_nr_a0 hmNodeK rfl (ha0Eq ▸ ?_); c0fg
      have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode curBv.toNat).size :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hpoolFit
      have hidxVal : (BitVec.setWidth 64 nr.a0.toBitVec + BitVec.setWidth 64 kBv).toNat =
          nr.a0.toNat + kBv.toNat := by
        rw [bv64_add_toNat (by
              rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
              exact Nat.lt_trans (Nat.add_lt_add nr.a0.toNat_lt kBv.isLt) (d_true rfl)),
          bv32_setWidth64_toNat, bv32_setWidth64_toNat]; rfl
      refine bvp_wp_call_pool_elem hRd32 hctx hcurLt hidxLt (hmDag hmK) rfl hidxVal ?_
      let lk := (d.poolForNode curBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
      have hlkLt : lk.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) hcurLt
      c0_hcall hLit; refine hCallC lk.toBitVec mk _ X hlkLt hmK ?_
      intro rcK mk1 _ hmk1 hokK; dsimp only; c0_hsplit_nobound
      · c0_hfast_nobound
        exact hQ 1#64 mk1 (Or.inr rfl) hmk1 fun _ =>
          Or.inr (hcont (.pooled hcurLt hnr hopOr har3 hkLt
            (Array.getElem?_eq_getElem hidxLt) hlkLt (hokK hc)))
      · c0_hfast_nobound
        have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := bv32_add1_of_lt hkLt nr.a1.toNat_lt
        exact ihK (kBv + 1#32, ()) mk1
          (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
          ⟨hk1 ▸ hkLt, hmk1⟩

public theorem cpc_bv_justify_hyp_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLit : Γ.Has "cpc_bv_lit_matches_hyp" cpcBvLitMatchesHypSpec) : ∀ xs m Q X, cpcBvJustifyHypSpec
    xs m Q X → Func.wp Γ cpc_bv_justify_hyp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, polyOff, polyWs, poly, F, hs⟩
  have hact := hs.2.1; have hs1 := hs.2.2; have hs2 := hs1.2.2.2.2
  have mkLit : ∀ (isN : BitVec 32), (isN = 0#32 ∨ isN = 1#32) →
      ∀ (tidBv : BitVec 32) (mx : Mem 64) (Q' : Post [i64]) (X' : XPost),
        tidBv.toNat < (⟨p, c⟩ : DagView).nNodes →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
          (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          ws ⋆ F) mx →
        (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
            (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
            ws ⋆ F) m' →
          (r = 1#64 → DagAtomImpliesBvpHyp ⟨p, c⟩ ((nvAndW >>> 8) &&& 0xFF#64).toNat
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndW &&& 0xFF#64).toNat) (isN == 1#32)
            tidBv.toNat poly) → Q' (r, ()) m') →
        cpcBvLitMatchesHypSpec (workPtr, tidBv, isN, vmapPtr, nvAndW, polyPtr, ()) mx Q' X' :=
    fun isN hisN tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
        hact.1, hact.2.1, hact.2.2.1, hact.2.2.2.1, hs1.1, hs1.2.1, hs1.2.2.1, htLt, hisN,
        hs1.2.2.2.1, hs2.1, hs2.2.1, hs2.2.2.1, hmx, hk⟩
  change Func.wp Γ (mkJustifyFunc "cpc_bv_lit_matches_hyp" 0 1) _ m Q X
  exact wp_bv_justify_gen Γ "cpc_bv_lit_matches_hyp" 0 1 cpcBvLitMatchesHypSpec
    hRd32 hAddr hPool hLit hs.1 hact hs2.2.2.2.1 (mkLit 0#32 (Or.inl rfl))
    (mkLit 1#32 (Or.inr rfl)) hs2.2.2.2.2

public theorem cpc_bv_match_goal_lit_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr"
    cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) (hSop : Γ.Has
    "cpc_bv_check_sop" cpcBvCheckSopSpec) : ∀ xs m Q X, cpcBvMatchGoalLitSpec xs m Q X → Func.wp
    Γ cpc_bv_match_goal_lit_body xs m Q X := by
  rintro ⟨workPtr, tid, isPremBv, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F, hs⟩
  have hs1 := hs.2.2.2.2; have hs2 := hs1.2.2.2.2; have hs3 := hs2.2.2.2.2
  have hctx := hs.1; have hwFit := hs.2.1; have hwlLe := hs.2.2.1; have hstEq := hs.2.2.2.1
  have hw := hs1.1; have hvmapPtr := hs1.2.2.1; have hvmapOk := hs1.2.2.2.1
  have hbpPtr := hs2.2.2.1; have hbpBnd := hs2.2.2.2.1; have hws32 := hs3.1
  have hbo := hs3.2.1; have hparse := hs3.2.2.1; have hm := hs3.2.2.2.1; have hQ := hs3.2.2.2.2
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let InvMem : Mem 64 → Prop := DagWorkMem in0Ptr certPtr workPtr in0 cert wl remScr ws F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (d_true rfl))
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    by fperm hm
  dsimp only [Func.wp, cpc_bv_match_goal_lit_body]
  refine wp_bv_atom_prefix Γ _ hAddr hSpack hUnwrap hctx hstEq hw hs2.1 hm (hret0 m hm)
    fun eqTid wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort hcertFit => ?_
  obtain ⟨hws6, _, _, pos1Nat, pos2Nat, hlhsP, hrhsP, _⟩ := bvp_parseProbWords_elim hparse
  have hbL := bvp_parsePairsAt_bounds hlhsP; have hbR := bvp_parsePairsAt_bounds hrhsP
  have h3Lt : 3 < bpWs.length := Nat.lt_of_lt_of_le (d_true rfl) hws6
  have h4Lt : 4 < bpWs.length := Nat.lt_of_lt_of_le (d_true rfl) hws6
  c0fg; c0_hcall hAux64
  refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit, off_mul8_add8_le hbpBnd h3Lt, hmCert, ?_⟩
  dsimp only; c0fg; c0_hcall hAux64
  refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit, off_mul8_add8_le hbpBnd h4Lt, hmCert, ?_⟩
  dsimp only; let nlhsBv := auxRd64 cert (bpOff + 24); let nrhsBv := auxRd64 cert (bpOff + 32)
  have hnlhsE : nlhsBv = bpWs.getD 3 0#64 := bvp_rd64_cert_bo (k := 3) hbo h3Lt
  have hnrhsE : nrhsBv = bpWs.getD 4 0#64 := bvp_rd64_cert_bo (k := 4) hbo h4Lt
  have hpos1Le : pos1Nat ≤ bpWs.length := by
    cases Nat.eq_zero_or_pos (bpWs.getD 3 0#64).toNat with
    | inl hz => rw [hz] at hlhsP; obtain ⟨_, rfl⟩ := bvp_pairs0_el hlhsP; exact hws6
    | inr hp => exact hbL.2 hp
  have hnlhs32 : nlhsBv.toNat < 2 ^ 32 := by
    rw [hnlhsE]; exact Nat.lt_of_le_of_lt (le_of_add_mul2_le hbL.1 hpos1Le) hws32
  have hnrhs32 : nrhsBv.toNat < 2 ^ 32 := by
    rw [hnrhsE]
    cases Nat.eq_zero_or_pos (bpWs.getD 4 0#64).toNat with
    | inl hz => rw [hz]; exact d_true rfl
    | inr hp => exact Nat.lt_of_le_of_lt (le_of_add_mul2_le hbR.1 (hbR.2 hp)) hws32
  c0fg; refine wp_loop_inv (ts := [i64, i64])
    (fun q ml => ml = m ∧ q.2.1.toNat ≤ nlhsBv.toNat ∧
      ∃ rest, parsePairsAt bpWs (nlhsBv.toNat - q.2.1.toNat) q.1.toNat = some (rest, pos1Nat))
    (fun q _ => nlhsBv.toNat - q.2.1.toNat)
    (fun _ hJl => by
      c0fg; refine hJl (6#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, bp.lhsProds, ?_⟩
      change parsePairsAt bpWs (nlhsBv.toNat - 0) 6 = _
      rw [Nat.sub_zero, hnlhsE]; exact hlhsP)
    (fun _ q ml hI ihL => ?_)
  have hml := hI.1; have hjLe := hI.2.1; obtain ⟨rest, hremP⟩ := hI.2.2; subst ml
  let posBv := q.1; let jBv := q.2.1; c0_hsplit_nobound
  · have hjLt : jBv.toNat < nlhsBv.toNat := hc
    rw [sub_eq_sub_pred_succ hjLt] at hremP
    obtain ⟨_, _, p2Nat, p3Nat, rest', haP, hbP, hrP, _⟩ := bvp_pairsS_el hremP
    have hpa := bvp_poly_pos_el haP; have hpb := bvp_poly_pos_el hbP
    have hp1Lt := hpa.1; have hp2Def := hpa.2.2.1; have hp2Le := hpa.2.2.2.1
    have hp2Lt := hpb.1; have hp3Def := hpb.2.2.1; have hp3Le := hpb.2.2.2.1
    have hsh1 := bvp_shl3_nat (x := posBv) (mul8_lt64_of_lt32 hp1Lt hws32)
    c0fg; c0_hcall hAux64
    refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit,
      by rw [hsh1]; exact off_mul8_add8_le hbpBnd hp1Lt, hmCert, ?_⟩; dsimp only
    let n1Bv := auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
      dsimp only [n1Bv]; rw [hsh1]; exact bvp_rd64_cert_bo hbo hp1Lt
    let p2Bv := posBv + (1 : Val i64) + (3 : Val i64) * n1Bv
    have hp2Eq : p2Bv.toNat = p2Nat := by
      dsimp only [p2Bv]
      rw [bvp_pos_step (by
            rw [hn1Eq, ← hp2Def]
            exact Nat.lt_trans (Nat.lt_of_le_of_lt hp2Le hws32) (d_true rfl)),
        hn1Eq, ← hp2Def]
    have hsh2 : (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * p2Nat := by
      rw [bvp_shl3_nat (by rw [hp2Eq]; exact mul8_lt64_of_lt32 hp2Lt hws32), hp2Eq]
    c0fg; c0_hcall hAux64
    refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit,
      by rw [hsh2]; exact off_mul8_add8_le hbpBnd hp2Lt, hmCert, ?_⟩; dsimp only
    let n2Bv := auxRd64 cert (bpOff + (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn2Eq : n2Bv = bpWs.getD p2Nat 0#64 := by
      dsimp only [n2Bv]; rw [hsh2]; exact bvp_rd64_cert_bo hbo hp2Lt
    c0fg; let p3Bv := p2Bv + (1 : Val i64) + (3 : Val i64) * n2Bv
    have hp3Eq : p3Bv.toNat = p3Nat := by
      dsimp only [p3Bv]
      rw [bvp_pos_step (by
            rw [hp2Eq, hn2Eq, ← hp3Def]
            exact Nat.lt_trans (Nat.lt_of_le_of_lt hp3Le hws32) (d_true rfl)),
        hp2Eq, hn2Eq, ← hp3Def]
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := bv64_add1_of_lt hjLt nlhsBv.isLt
    exact ihL (p3Bv, jBv + 1#64, ()) m
      (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
      ⟨rfl, hj1 ▸ hjLt, rest', by rw [hj1, hp3Eq, Nat.sub_add_eq]; exact hrP⟩
  · have hjEq : nlhsBv.toNat = jBv.toNat := (Nat.le_antisymm hjLe (Nat.le_of_not_lt hc)).symm
    rw [hjEq, Nat.sub_self] at hremP; have hpos1Eq := (bvp_pairs0_el hremP).2
    have hpkL := bvp_pk_nv_cap (lo := (6 : Val i64)) (hi := nlhsBv) (d_true rfl) hnlhs32
    have hpkR := bvp_pk_nv_cap (lo := posBv) (hi := nrhsBv)
      (hpos1Eq ▸ Nat.lt_of_le_of_lt hpos1Le hws32) hnrhs32
    have callSop : ∀ (tBv : BitVec 32) (pc : BitVec 64)
        (prods : List (List BvTerm × List BvTerm)) (ePos : Nat) {mx : Mem 64}
        {k : Tup Val [i64] → Expr Val Cont [i64]},
        tBv.toNat < d.nNodes → d.nodeSortExt tBv.toNat = .bv w →
        parsePairsAt bpWs (pc >>> 32).toNat (pc &&& 0xFFFFFFFF#64).toNat = some (prods, ePos) →
        InvMem mx →
        (∀ rc mx', (rc = 0#64 ∨ rc = 1#64) → InvMem mx' →
          (rc = 1#64 → ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tBv.toNat = evalSop (fun v => val
              ((auxVmapTids (cert.drop vmapOff) 0 (nvAndW &&& 0xFF#64).toNat).getD v 0).toNat)
              prods) →
          wp Γ Q X (k (rc, ())) mx') →
        wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_check_sop"
          (Arg.var workPtr, Arg.var tBv, Arg.var vmapPtr, Arg.var nvAndW, Arg.var bpPtr,
           Arg.var pc, ()) k) mx := by
      intro tBv pc prods ePos mx k htLt htSort hpP hmx hk
      c0_hcall hSop
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, ePos, bpWs, prods, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, htSort,
        hbpPtr, hbpBnd, hbo, hpP, hmx, hk⟩
    have hpL : parsePairsAt bpWs (((6 : Val i64) ||| (nlhsBv <<< (OfNat.ofNat 32 : Nat))) >>>
        32).toNat (((6 : Val i64) ||| (nlhsBv <<< (OfNat.ofNat 32 : Nat))) &&&
        0xFFFFFFFF#64).toNat = some (bp.lhsProds, pos1Nat) := by
      rw [hpkL.1, hpkL.2, hnlhsE]; exact hlhsP
    have hpR : parsePairsAt bpWs ((posBv ||| (nrhsBv <<< (OfNat.ofNat 32 : Nat))) >>> 32).toNat
        ((posBv ||| (nrhsBv <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat =
        some (bp.rhsProds, pos2Nat) := by
      rw [hpkR.1, hpkR.2, ← hpos1Eq, hnrhsE]; exact hrhsP
    c0fg
    refine wp_join_state (fun _ : Unit => ()) (fun _ mA => InvMem mA) (fun _ _ mA hmA => ?_)
      (fun Jtry2 hJtry2 => ?_)
    · (try dsimp only [Blocks.get]); c0_hstep_nobound; c0fg
      refine callSop nr.a1.toBitVec _ bp.lhsProds pos1Nat ha1Lt ha1Sort hpL hmA
        fun rc3 m3 _ hm3 hok3 => ?_
      dsimp only; frecipe bvp_ret0_r (hret0 m3 hm3) hrc3
      c0fg; refine callSop nr.a0.toBitVec _ bp.rhsProds pos2Nat ha0Lt ha0Sort hpR hm3
        fun rc4 m4 _ hm4 hok4 => ?_
      dsimp only; frecipe bvp_ret0_r (hret0 m4 hm4) hrc4
      c0_hfast_nobound
      exact hQ 1#64 m4 (Or.inr rfl) hm4 fun _ =>
        ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
          Or.inr fun val hHom => ⟨hok3 hrc3 val hHom, hok4 hrc4 val hHom⟩⟩
    · c0fg; refine callSop nr.a0.toBitVec _ bp.lhsProds pos1Nat ha0Lt ha0Sort hpL hm
        fun rc1 m1 _ hm1 hok1 => ?_
      dsimp only; c0_hsplit_nobound
      rotate_left; · c0fg; exact hJtry2 () m1 hm1
      have hrc1 : rc1 = 1#64 := hc
      c0fg; refine callSop nr.a1.toBitVec _ bp.rhsProds pos2Nat ha1Lt ha1Sort hpR hm1
        fun rc2 m2 _ hm2 hok2 => ?_
      dsimp only; c0_hsplit_nobound
      · c0fg
        exact hQ 1#64 m2 (Or.inr rfl) hm2 fun _ =>
          ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
            Or.inl fun val hHom => ⟨hok1 hrc1 val hHom, hok2 hc val hHom⟩⟩
      · c0fg; exact hJtry2 () m2 hm2

public theorem cpc_bv_justify_goal_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLit : Γ.Has "cpc_bv_match_goal_lit" cpcBvMatchGoalLitSpec) : ∀ xs m Q X, cpcBvJustifyGoalSpec
    xs m Q X → Func.wp Γ cpc_bv_justify_goal_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, bpOff, bpWs, bp, F, hs⟩
  have hact := hs.2.1; have hs1 := hs.2.2; have hs2 := hs1.2.2.2.2; have hs3 := hs2.2.2.2.2
  have mkGoal : ∀ (isP : BitVec 32), (isP = 0#32 ∨ isP = 1#32) →
      ∀ (tidBv : BitVec 32) (mx : Mem 64) (Q' : Post [i64]) (X' : XPost),
        tidBv.toNat < (⟨p, c⟩ : DagView).nNodes →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
          (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
          ws ⋆ F) mx →
        (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr
            (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
            ws ⋆ F) m' →
          (r = 1#64 → DagAtomMatchesBvpGoal ⟨p, c⟩ ((nvAndW >>> 8) &&& 0xFF#64).toNat
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndW &&& 0xFF#64).toNat) (isP == 1#32)
            tidBv.toNat bp) → Q' (r, ()) m') →
        cpcBvMatchGoalLitSpec (workPtr, tidBv, isP, vmapPtr, nvAndW, bpPtr, ()) mx Q' X' :=
    fun isP hisP tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
        hact.1, hact.2.1, hact.2.2.1, hact.2.2.2.1, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1,
        htLt, hisP, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs3.1, hmx, hk⟩
  change Func.wp Γ (mkJustifyFunc "cpc_bv_match_goal_lit" 1 0) _ m Q X
  exact wp_bv_justify_gen Γ "cpc_bv_match_goal_lit" 1 0 cpcBvMatchGoalLitSpec
    hRd32 hAddr hPool hLit hs.1 hact hs3.2.1 (mkGoal 1#32 (Or.inr rfl))
    (mkGoal 0#32 (Or.inl rfl)) hs3.2.2

private theorem bv_sub_bvp_arg_bounds {a0 a1 a2 a3 auxB : UInt32}
    (hbpOffB : ¬auxB.toNat % 2 ^ 64 < a0.toNat % 2 ^ 64)
    (hbpLenB : ¬(2 ^ 64 - a0.toNat % 2 ^ 64 + auxB.toNat) % 2 ^ 64 < a1.toNat % 2 ^ 64)
    (hbcOffB : ¬auxB.toNat % 2 ^ 64 < a2.toNat % 2 ^ 64)
    (hbcLenB : ¬(2 ^ 64 - a2.toNat % 2 ^ 64 + auxB.toNat) % 2 ^ 64 < a3.toNat % 2 ^ 64)
    (hbpModB : (BitVec.setWidth 64 a1.toBitVec &&& 7#64) = 0#64)
    (hbpGe48B : ¬a1.toNat % 2 ^ 64 < (48#64 : BitVec 64).toNat) : a0.toNat ≤
    auxB.toNat ∧ a2.toNat ≤ auxB.toNat ∧ a0.toNat + a1.toNat ≤ auxB.toNat ∧ a2.toNat + a3.toNat ≤
    auxB.toNat ∧ a1.toNat % 8 = 0 ∧ 48 ≤ a1.toNat := by
  have m32 : ∀ u : UInt32, u.toNat % 2 ^ 64 = u.toNat := fun u =>
    Nat.mod_eq_of_lt (Nat.lt_trans u.toNat_lt (d_true rfl))
  rw [m32, m32] at hbpOffB hbcOffB hbpLenB hbcLenB
  rw [m32, show (48#64 : BitVec 64).toNat = 48 from rfl] at hbpGe48B
  have h0 : a0.toNat ≤ auxB.toNat := Nat.le_of_not_lt hbpOffB
  have h2 : a2.toNat ≤ auxB.toNat := Nat.le_of_not_lt hbcOffB
  have haux64 : auxB.toNat < 2 ^ 64 := Nat.lt_trans auxB.toNat_lt (d_true rfl)
  have hSub : ∀ {x l : UInt32}, x.toNat ≤ auxB.toNat →
      ¬(2 ^ 64 - x.toNat + auxB.toNat) % 2 ^ 64 < l.toNat → x.toNat + l.toNat ≤ auxB.toNat :=
    fun hle h => add_le_of_not_sub_lt hle (bv64_sub_mod_of_le hle haux64 ▸ h)
  have hmod : a1.toNat % 8 = 0 := by
    have hm := bv64_mod8_of_and7 hbpModB; rwa [bv32_setWidth64_toNat] at hm
  exact ⟨h0, h2, hSub h0 hbpLenB, hSub h2 hbcLenB, hmod, Nat.le_of_not_lt hbpGe48B⟩

private theorem bv_sub_bvp_vmap_hdr_bounds {auxB : UInt32} {vmapOffBv : BitVec 64}
    {auxOff certLen : Nat} (hauxEnd : auxOff + auxB.toNat ≤ certLen)
    (hvoLeB : ¬auxB.toNat % 2 ^ 64 < vmapOffBv.toNat)
    (h4LeB : ¬(2 ^ 64 - vmapOffBv.toNat + auxB.toNat) % 2 ^ 64 < (4#64 : BitVec 64).toNat) :
    vmapOffBv.toNat ≤ auxB.toNat ∧ (auxOff + vmapOffBv.toNat) + 0 + 4 ≤ certLen := by
  have haux64 : auxB.toNat < 2 ^ 64 := Nat.lt_trans auxB.toNat_lt (d_true rfl)
  rw [Nat.mod_eq_of_lt haux64] at hvoLeB
  have hvoLe : vmapOffBv.toNat ≤ auxB.toNat := Nat.le_of_not_lt hvoLeB
  rw [bv64_sub_mod_of_le hvoLe haux64, show (4#64 : BitVec 64).toNat = 4 from rfl] at h4LeB
  have h4 : vmapOffBv.toNat + 4 ≤ auxB.toNat := add_le_of_not_sub_lt hvoLe h4LeB
  exact ⟨hvoLe, Nat.add_zero _ ▸ Nat.add_assoc auxOff _ 4 ▸
    Nat.le_trans (Nat.add_le_add_left h4 auxOff) hauxEnd⟩

private theorem bv_sub_bvp_vmap_rem_bounds {auxB : UInt32} {vmapOffBv nVarsBv : BitVec 64}
    {auxOff certLen : Nat} (hauxEnd : auxOff + auxB.toNat ≤ certLen)
    (hvoLe : vmapOffBv.toNat ≤ auxB.toNat)
    (hnv16B : ¬(16#64 : BitVec 64).toNat < nVarsBv.toNat)
    (hvmRemB : ¬(2 ^ 64 - vmapOffBv.toNat + auxB.toNat) % 2 ^ 64 <
      (((1 : Val i64) + nVarsBv) <<< (2 : Nat)).toNat) :
    nVarsBv.toNat ≤ 16 ∧ (auxOff + vmapOffBv.toNat) + 4 * (1 + nVarsBv.toNat) ≤ certLen := by
  have haux64 : auxB.toNat < 2 ^ 64 := Nat.lt_trans auxB.toNat_lt (d_true rfl)
  have hnv16 : nVarsBv.toNat ≤ 16 := Nat.le_of_not_lt hnv16B
  have hsh : (((1 : Val i64) + nVarsBv) <<< (2 : Nat)).toNat = 4 * (1 + nVarsBv.toNat) := by
    have h1 : ((1 : Val i64) + nVarsBv).toNat = 1 + nVarsBv.toNat :=
      bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hnv16 1) (d_true rfl))
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    change (1 + nVarsBv.toNat) * 4 % 2 ^ 64 = _
    rw [Nat.mul_comm, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnv16 1)) (d_true rfl))]
  rw [hsh, bv64_sub_mod_of_le hvoLe haux64] at hvmRemB
  have hrem := add_le_of_not_sub_lt hvoLe hvmRemB
  exact ⟨hnv16, Nat.add_assoc auxOff _ _ ▸ Nat.le_trans (Nat.add_le_add_left hrem auxOff) hauxEnd⟩

private theorem bv_sub_bvp_aidx_val {npBv : BitVec 32} {nPrem : Nat} (hnp : npBv.toNat = nPrem)
    {k : Nat} (hk : k < 4) :
    ((4#64 + BitVec.setWidth 64 npBv) + BitVec.ofNat 64 k).toNat = 4 + nPrem + k := by
  have h1 : (4#64 + BitVec.setWidth 64 npBv).toNat = 4 + nPrem :=
    (bv64_add4_zext32 npBv).trans (congrArg (4 + ·) hnp)
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (d_true rfl)
  rw [bv64_add_toNat (by
        rw [h1, bv64_ofNat_toNat_of_lt hk64]
        exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_left (hnp ▸ npBv.isLt) 4) hk)
          (d_true rfl)),
    h1, bv64_ofNat_toNat_of_lt hk64]

private theorem bv_sub_bvp_disj_le {a b c : UInt32}
    (h : (a.toNat + b.toNat) % 2 ^ 64 ≤ c.toNat % 2 ^ 64) : a.toNat + b.toNat ≤ c.toNat := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add a.toNat_lt b.toNat_lt) (d_true rfl)),
    Nat.mod_eq_of_lt (Nat.lt_trans c.toNat_lt (d_true rfl))] at h
  exact h

private theorem wp_bvp_call_poly_end {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec) {bpPtr posBv pwordsBv : BitVec 64}
    {bpWs : List (BitVec 64)} {R : Mem 64 → Prop} (hmBp : (array (t := i64) bpPtr bpWs ⋆ R) m)
    (hpwE : pwordsBv.toNat = bpWs.length) (hbp30 : bpWs.length < 2 ^ 30)
    (hret0 : Q (0#64, ()) m) (cont : Tup Val [i64] → Expr Val Cont [i64])
    (hk : ∀ pNBv : BitVec 64, pNBv.toNat ≤ bpWs.length → ∀ poly,
      parsePolyAt bpWs posBv.toNat = some (poly, pNBv.toNat) → wp Γ Q X (cont (pNBv, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_poly_end"
      (Arg.var bpPtr, Arg.var pwordsBv, Arg.var posBv, ()) fun pe =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
        (Arg.var pe.fst, Arg.imm 18446744073709551615, ())) fun p7 =>
      .jnz (Arg.var p7.fst) (.ret (Arg.imm 0, ())) (cont pe)) m := by
  c0_hcall hPE
  refine ⟨bpWs, _, hmBp, hpwE, hbp30, fun pBv hpOk => ?_⟩; dsimp only
  frecipe bvp_ret0 hret0 hpNeB
  obtain ⟨_, hpLe, _, poly, hpoly⟩ := hpOk hpNeB
  exact hk pBv hpLe poly hpoly

private c0_subexpr_slice! bvpCheckSlice from cpc_check_sub_bvp_body at []
  cut [kLoop1Body at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT],
       kLoop2Body at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
        to_group, body 0, to_jnz, jnzT],
       kVmap at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
        to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
        to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]]

public theorem cpc_check_sub_bvp_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec) (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec) (hJH : Γ.Has "cpc_bv_justify_hyp"
    cpcBvJustifyHypSpec) (hJG : Γ.Has "cpc_bv_justify_goal" cpcBvJustifyGoalSpec) : ∀ xs m Q X,
    cpcCheckSubBvpSpec xs m Q X → Func.wp Γ cpc_check_sub_bvp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0,
    cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hs⟩
  have hstepPtr := hs.1; have hact := hs.2.1; have hm := hs.2.2.1; have hQ := hs.2.2.2
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let InvMem : Mem 64 → Prop := DagWorkMem in0Ptr certPtr workPtr in0 cert wl remScr ws F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (d_true rfl))
  have hret0M := hret0 m hm
  let auxOff := c.header.layout.auxOff; let stepOff := c.header.layout.stepOff
  let ch := certHdrAt cert; let sh := stepHdrAt cert (stepOff + 4 * pos)
  refine with_bvp_step_ctx hact fun _ hcHdr hcf hcertFit _ _ _ hscrLeWl hscrFit hauxEndBnd _
    hargSz hstep4 hstepPos16 hstepEnd hflZeroIff _ hnpEq hnaEq _ hargsAt _ hchAuxB hstIn0 hstCert
    hstWorkLen _ hstScrOff _ hstTotNat => ?_
  have hmSt : ∀ {mx}, InvMem mx → ∃ Rst, (bytes workPtr ws.state.toBytes ⋆ Rst) mx :=
    fun hmx => cpcWork_focus_state hmx
  have hmCert : ∀ {mx}, InvMem mx → (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl
      remScr ws ⋆ F)) mx := fun hmx => by fperm hmx
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    by fperm hm
  have hcertLe64 := len_le64_of_fit hcertFit
  have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 (hmCert hm)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hstepPos16 hcertLe64 (hmCert hm)
  obtain ⟨_, hmSt0⟩ := hmSt hm
  fsplit_wp bvpCheckSlice_eq
  refine wp_let_tail3 fun kLoop1Body kLoop2Body kVmap hkLoop1Body hkLoop2Body hkVmap => ?_
  dsimp only [bvpCheckSlice]
  refine wp_ld_st0_eq hmSt0 rfl hstIn0 ?_; c0fg
  refine wp_ld_st64_eq 16 hmSt0 (congrArg (_ + ·) rfl) (d_true rfl)
    ws.state.slice_cert_ptr hstCert ?_; c0fg
  c0_hcall hAuxOff; refine ⟨cert, _, hcf, hcertFit, hmCert hm, ?_⟩
  dsimp only; rw [← hcHdr]; c0fg
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl)
    (CpcCertHdr.toBytes_length ch) (d_true rfl) (CpcCertHdr.slice_aux_bytes ch) ?_; rw [hchAuxB]
  c0fg; refine wp_ld_sh0 hmSh hstepPtr ?_; c0fg; refine wp_ld_sh0 hmSh hstepPtr ?_
  c0fg; refine wp_ld_sh_off 8 hmSh (by rw [hstepPtr]; rfl) (d_true rfl) sh.slice_n_prem ?_
  c0fg; refine wp_ld_sh_off 12 hmSh (by rw [hstepPtr]; rfl) (d_true rfl) sh.slice_n_arg ?_
  frecipe bvp_ret0_ hret0M; frecipe bvp_ret0 hret0M hflEqB; frecipe bvp_ret0 hret0M hna4
  have hsFlags0 : s.header.flags = stepFlagNone := hflZeroIff.mp hflEqB
  have hsNa : s.header.nArg.toNat = 4 := by rw [hnaEq, hna4]; rfl
  have hsNa4 : s.args.size = 4 := hargSz.trans hsNa
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, mul4_div4_add hstep4]
  have haidxVal : ∀ k < 4, ((4#64 + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
      4 + s.header.nPrem.toNat + k := fun k hk => bv_sub_bvp_aidx_val (by rw [hnpEq]; rfl) hk
  have readArg : ∀ (k : Nat) (hk : k < 4) {aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val
      Cont [i64]}, aIdx.val.toNat = 4 + s.header.nPrem.toNat + k → wp Γ Q X
      (cont ((s.args[k]'(hsNa4.symm ▸ hk)).toBitVec, ())) m → wp Γ Q X (.call (as := [i64, i64])
      (bs := [i32]) "cpc_rd_u32" (Arg.var stepPtr, aIdx, ()) cont) m :=
      fun k hk aIdx cont haIdx hcont => by
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit,
      by rw [haIdx]; exact step_arg_rd_bnd (hsNa.symm ▸ hk) hstepEnd, hmCert hm, ?_⟩; dsimp only
    have heq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + aIdx.val.toNat)) =
        (s.args[k]'(hsNa4.symm ▸ hk)).toBitVec := by
      rw [hargsAt k (hsNa4.symm ▸ hk), haIdx,
        show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) =
          stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k by simp only [Nat.add_assoc]]; rfl
    rwa [heq]
  c0fg; refine readArg 0 (d_true rfl) (by simpa using haidxVal 0 (d_true rfl)) ?_
  c0fg; refine readArg 1 (d_true rfl) (haidxVal 1 (d_true rfl)) ?_
  c0fg; refine readArg 2 (d_true rfl) (haidxVal 2 (d_true rfl)) ?_
  c0fg; refine readArg 3 (d_true rfl) (haidxVal 3 (d_true rfl)) ?_
  let a0 := s.args[0]'(hsNa4.symm ▸ d_true rfl); let a1 := s.args[1]'(hsNa4.symm ▸ d_true rfl)
  let a2 := s.args[2]'(hsNa4.symm ▸ d_true rfl); let a3 := s.args[3]'(hsNa4.symm ▸ d_true rfl)
  let args : SubBvpArgs := ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩
  have hsubArgs : s.subBvpArgs? = some args := by
    unfold StepRec.subBvpArgs?; simp [hsNa4, hsFlags0, stepFlagNone, args, a0, a1, a2, a3]
  frecipe bvp_ret0_ hret0M; frecipe bvp_ret0_ hret0M
  frecipe bvp_ret0 hret0M hbpOffB; frecipe bvp_ret0 hret0M hbpLenB
  frecipe bvp_ret0 hret0M hbcOffB; frecipe bvp_ret0 hret0M hbcLenB
  frecipe bvp_ret0 hret0M hbpModB; frecipe bvp_ret0_ hret0M
  frecipe bvp_ret0 hret0M hbpGe48B
  have hab := bv_sub_bvp_arg_bounds (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3)
    hbpOffB hbpLenB hbcOffB hbcLenB hbpModB hbpGe48B
  have hbpLenLe := hab.2.2.1; have hbcLenLe := hab.2.2.2.1
  have hbpMod8 := hab.2.2.2.2.1; have hbpGe48 := hab.2.2.2.2.2
  c0fg; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ (a0.toNat +
      a1.toNat ≤ a2.toNat ∨ a2.toNat + a3.toNat ≤ a0.toNat)) (fun _ _ m' hJ => ?_)
    (fun _ hJdisj => by
      c0_hsplit_nobound
      · c0fg; exact hJdisj () m ⟨rfl, Or.inl (bv_sub_bvp_disj_le hc)⟩
      · c0_hsplit_nobound
        · c0fg; exact hJdisj () m ⟨rfl, Or.inr (bv_sub_bvp_disj_le hc)⟩
        · c0fg; exact hret0M)
  have hmJ := hJ.1; have hdisjAb := hJ.2; subst m'; (try dsimp only [Blocks.get])
  let bpPtr := certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 a0.toBitVec
  let bcPtr := certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 a2.toBitVec
  have hbpPtr : bpPtr = certPtr + BitVec.ofNat 64 (auxOff + a0.toNat) := by
    dsimp only [bpPtr]; rw [bvp_bv32_zext64_eq_ofNat, ptr_add_ofNat]; rfl
  have hbcPtr : bcPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) := by
    dsimp only [bcPtr]; rw [bvp_bv32_zext64_eq_ofNat, ptr_add_ofNat]; rfl
  have hbpEndCert : (auxOff + a0.toNat) + a1.toNat ≤ cert.length :=
    Nat.add_assoc auxOff a0.toNat a1.toNat ▸
      Nat.le_trans (Nat.add_le_add_left hbpLenLe auxOff) hauxEndBnd
  have hbcEndCert : (auxOff + a2.toNat) + a3.toNat ≤ cert.length :=
    Nat.add_assoc auxOff a2.toNat a3.toNat ▸
      Nat.le_trans (Nat.add_le_add_left hbcLenLe auxOff) hauxEndBnd
  let bpBytes := sliceBytes cert (auxOff + a0.toNat) a1.toNat
  have hbpBLen : bpBytes.length = a1.toNat := sliceBytes_len_eq hbpEndCert
  have h8div : 8 * (a1.toNat / 8) = a1.toNat := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hbpMod8)
  obtain ⟨bpWs, hbpWsL, hbpBo⟩ :=
    bvp_exists_words64 (a1.toNat / 8) bpBytes (hbpBLen.trans h8div.symm)
  have hbpWs6 : 6 ≤ bpWs.length := hbpWsL.symm ▸ (Nat.le_div_iff_mul_le (d_true rfl)).mpr hbpGe48
  have hbpWs30 : bpWs.length < 2 ^ 30 :=
    hbpWsL.symm ▸ Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le a1.toNat_lt (d_true rfl))
  have h8WsEq : 8 * bpWs.length = a1.toNat := hbpWsL ▸ h8div
  have hbpBnd : (auxOff + a0.toNat) + 8 * bpWs.length ≤ cert.length := h8WsEq.symm ▸ hbpEndCert
  have hbpBo' : bytesOf (t := i64) bpWs = (cert.drop (auxOff + a0.toNat)).take (8 * bpWs.length) :=
    by rw [hbpBo, h8WsEq]; rfl
  obtain ⟨RcertBp, hcertArr⟩ := bvp_cert_bp_arr hcertFit hbpPtr hbpBnd hbpBo'
  have rdBp64 : ∀ (k : Nat) (hk : k < 6) {aOff : Arg Val i64} {cont : Tup Val [i64] → Expr Val
      Cont [i64]}, aOff.val.toNat = 8 * k → wp Γ Q X (cont (bpWs.getD k 0#64, ())) m → wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (Arg.var bpPtr, aOff, ()) cont) m :=
      fun k hk aOff cont haOff hcont => by
    apply wp_call_of_spec; dsimp only [vals]; apply hAux64
    have hkWs := Nat.lt_of_lt_of_le hk hbpWs6
    refine ⟨certPtr, cert, auxOff + a0.toNat, _, hbpPtr, hcertFit,
      by rw [haOff]; exact off_mul8_add8_le hbpBnd hkWs, hmCert hm, ?_⟩
    dsimp only; rw [haOff, bvp_rd64_cert_bo hbpBo' hkWs]; exact hcont
  c0fg; refine rdBp64 0 (d_true rfl) rfl ?_; frecipe bvp_ret0 hret0M hmagWs
  c0fg; refine rdBp64 1 (d_true rfl) rfl ?_; c0fg; c0_hcall hMask; intro maskBv hmaskOk; dsimp only
  frecipe bvp_ret0 hret0M hmaskNeB; let wBv := bpWs.getD 1 0#64
  have hwValid : ValidWidth wBv.toNat := (hmaskOk hmaskNeB).1
  c0fg; refine rdBp64 2 (d_true rfl) rfl ?_; c0fg
  refine rdBp64 3 (d_true rfl) rfl ?_; c0fg; refine rdBp64 4 (d_true rfl) rfl ?_
  c0fg; refine rdBp64 5 (d_true rfl) rfl ?_
  let modeBv := bpWs.getD 2 0#64; let nlhsBv := bpWs.getD 3 0#64
  let nrhsBv := bpWs.getD 4 0#64; let nhypsBv := bpWs.getD 5 0#64
  frecipe bvp_ret0 hret0M hmodeLeB
  have hmodeLe : modeBv.toNat ≤ 1 := Nat.le_of_not_lt hmodeLeB
  c0fg; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ (modeBv.toNat = 1 →
      nlhsBv.toNat = 0 ∧ nrhsBv.toNat = 0)) (fun _ _ m' hM => ?_)
    (fun _ hJm1 => by
      c0_hsplit_nobound
      · frecipe bvp_ret0 hret0M h1; frecipe bvp_ret0 hret0M h2; c0fg
        exact hJm1 () m ⟨rfl, fun _ => ⟨congrArg BitVec.toNat h1, congrArg BitVec.toNat h2⟩⟩
      · c0fg; exact hJm1 () m ⟨rfl, fun h => absurd (BitVec.eq_of_toNat_eq h) hc⟩)
  have hmM := hM.1; have hmode1 := hM.2; subst m'; (try dsimp only [Blocks.get])
  frecipe bvp_ret0 hret0M hnlLeB; frecipe bvp_ret0 hret0M hnrLeB; frecipe bvp_ret0 hret0M hnhLeB
  let pwordsBv := (BitVec.setWidth 64 a1.toBitVec) >>> (OfNat.ofNat 3 : Nat)
  have hpwE : pwordsBv.toNat = bpWs.length := by
    dsimp only [pwordsBv]; rw [BitVec.toNat_ushiftRight, bv32_setWidth64_toNat,
      Nat.shiftRight_eq_div_pow]; exact hbpWsL.symm
  have hnlLe : nlhsBv.toNat ≤ bpWs.length := hpwE ▸ Nat.le_of_not_lt hnlLeB
  have hnrLe : nrhsBv.toNat ≤ bpWs.length := hpwE ▸ Nat.le_of_not_lt hnrLeB
  have hlrLt64 : nlhsBv.toNat + nrhsBv.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hnlLe hbpWs30)
      (Nat.lt_of_le_of_lt hnrLe hbpWs30)) (d_true rfl)
  have hlrSum : (nlhsBv + nrhsBv).toNat = nlhsBv.toNat + nrhsBv.toNat := bv64_add_toNat hlrLt64
  have hmBpArr : ∀ {mx}, InvMem mx → (array (t := i64) bpPtr bpWs ⋆ (RcertBp ⋆ bytes in0Ptr in0 ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F)) mx := fun {mx} hmx => bvp2_mem_bpArr hcertArr hmx
  c0fg
  refine wp_loop_inv (ts := [i64, i64])
    (fun q ml => ml = m ∧ q.2.1.toNat ≤ nlhsBv.toNat + nrhsBv.toNat ∧ q.1.toNat ≤ bpWs.length ∧
      ∃ pairs, parsePairsAt bpWs q.2.1.toNat 6 = some (pairs, q.1.toNat))
    (fun q _ => nlhsBv.toNat + nrhsBv.toNat - q.2.1.toNat)
    (fun _ hJl => by
      c0fg; refine hJl (6#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, ?_, [], rfl⟩
      rw [show (6#64).toNat = 6 from rfl]; exact hbpWs6)
    (fun _ q ml hI ihL => ?_)
  have hml := hI.1; have hiLe := hI.2.1; have hposLe := hI.2.2.1
  obtain ⟨accPairs, haccP⟩ := hI.2.2.2; subst ml
  let posBv := q.1; let iBv := q.2.1; c0_hsplit_nobound
  · have hiLt : iBv.toNat < nlhsBv.toNat + nrhsBv.toNat := by
      rw [← BitVec.toNat_add, hlrSum] at hc; exact hc
    rw [← hkLoop1Body]; (try dsimp only)
    c0fg; refine wp_bvp_call_poly_end hPE (hmBpArr hm) hpwE hbpWs30 hret0M _
      fun p1Bv hp1Le poly1 hpoly1 => ?_
    (try dsimp only); c0fg
    refine wp_bvp_call_poly_end hPE (hmBpArr hm) hpwE hbpWs30 hret0M _
      fun p2Bv hp2Le poly2 hpoly2 => ?_; c0fg
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := bv64_add1_of_lt hiLt hlrLt64
    exact ihL (p2Bv, iBv + 1#64, ()) m
      (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _))
      ⟨rfl, hi1 ▸ hiLt, hp2Le, accPairs ++ [(poly1, poly2)], by
        rw [hi1]; exact bvp_parsePairsAt_snoc haccP hpoly1 hpoly2⟩
  · have hiEq : iBv.toNat = nlhsBv.toNat + nrhsBv.toNat := by
      rw [← BitVec.toNat_add, hlrSum] at hc; exact Nat.le_antisymm hiLe (Nat.le_of_not_lt hc)
    rw [hiEq] at haccP; obtain ⟨pos1Nat, lhsProds, rhsProds, hlhsP, hrhsP, _⟩ :=
      bvp_parsePairsAt_split nlhsBv.toNat nrhsBv.toNat 6 haccP
    let hypsStartBv := posBv; c0fg; refine wp_loop_inv (ts := [i64, i64])
      (fun q ml => ml = m ∧ q.2.1.toNat ≤ nhypsBv.toNat ∧ q.1.toNat ≤ bpWs.length ∧
        ∃ hyps, parsePolysAt bpWs q.2.1.toNat hypsStartBv.toNat = some (hyps, q.1.toNat))
      (fun q _ => nhypsBv.toNat - q.2.1.toNat)
      (fun _ hJh => by c0fg; exact hJh (hypsStartBv, 0#64, ()) m ⟨rfl, Nat.zero_le _, hposLe,
        [], rfl⟩)
      (fun _ q ml hI2 ihH => ?_)
    have hml2 := hI2.1; have hi2Le := hI2.2.1; obtain ⟨accHyps, haccH⟩ := hI2.2.2.2; subst ml
    let pos2Bv := q.1; let i2Bv := q.2.1; c0_hsplit_nobound
    · have hi2Lt : i2Bv.toNat < nhypsBv.toNat := hc
      rw [← hkLoop2Body]; (try dsimp only)
      c0fg
      refine wp_bvp_call_poly_end hPE (hmBpArr hm) hpwE hbpWs30 hret0M _
        fun pNBv hpNLe polyH hpolyH => ?_; c0fg
      have hi2_1 : (i2Bv + 1#64).toNat = i2Bv.toNat + 1 := bv64_add1_of_lt hi2Lt nhypsBv.isLt
      exact ihH (pNBv, i2Bv + 1#64, ()) m
        (by dsimp only; rw [hi2_1]; exact Nat.sub_lt_sub_left hi2Lt (Nat.lt_succ_self _))
        ⟨rfl, hi2_1 ▸ hi2Lt, hpNLe, accHyps ++ [polyH], by
          rw [hi2_1]; exact bvp_parsePolysAt_snoc haccH hpolyH⟩
    · have hi2Eq : i2Bv.toNat = nhypsBv.toNat := Nat.le_antisymm hi2Le (Nat.le_of_not_lt hc)
      rw [hi2Eq] at haccH; frecipe bvp_ret0 hret0M hposEndB
      have hpos2End : q.1.toNat = bpWs.length := by rw [hposEndB]; exact hpwE
      rw [hpos2End] at haccH
      let bp : BvPolyProb := ⟨wBv.toNat, modeBv.toNat, lhsProds, rhsProds, accHyps⟩
      have hparseBp : parseProbWords bpWs = some bp := bvp_parseProbWords_of_parts hbpWs6 hmagWs
        rfl hwValid rfl hmodeLe hmode1 hlhsP hrhsP haccH
      rw [← hkVmap]; (try dsimp only); c0fg
      refine wp_join_state (fun e : BitVec 64 => (e, ())) (fun _ m' => m' = m)
        (fun _ endAbBv m' hm' => ?_) (fun _ hJe => by
          c0_hsplit_nobound <;> (c0fg; exact hJe _ m rfl))
      subst m'; (try dsimp only [Blocks.get])
      frecipe bvp_ret0 hret0M hvoLeB; frecipe bvp_ret0 hret0M h4LeB
      let vmapOffBv := (endAbBv + (7 : Val i64)) &&& (18446744073709551608 : Val i64)
      have hvh := bv_sub_bvp_vmap_hdr_bounds hauxEndBnd hvoLeB h4LeB
      let vmapPtr := certPtr + BitVec.ofNat 64 auxOff + vmapOffBv
      let vmapOffC := auxOff + vmapOffBv.toNat
      have hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOffC := by
        dsimp only [vmapPtr, vmapOffC]
        have hvEqB : vmapOffBv = BitVec.ofNat 64 vmapOffBv.toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        (conv => lhs; rhs; rw [hvEqB]); exact ptr_add_ofNat certPtr auxOff vmapOffBv.toNat
      c0fg; c0_hcall hAux32
      refine ⟨certPtr, cert, vmapOffC, _, hvmapPtr, hcertFit, hvh.2, hmCert hm, ?_⟩; dsimp only
      frecipe bvp_ret0 hret0M hnv16B; frecipe bvp_ret0 hret0M hvmRemB
      let nVarsBv := auxRd32 cert (vmapOffC + (0 : Val i64).toNat)
      have hvr := bv_sub_bvp_vmap_rem_bounds (auxOff := auxOff)
        (vmapOffBv := vmapOffBv) (nVarsBv := nVarsBv) hauxEndBnd hvh.1 hnv16B hvmRemB
      have hnv16 := hvr.1; have hvmRem : vmapOffC + 4 * (1 + nVarsBv.toNat) ≤ cert.length := hvr.2
      c0fg
      refine cpc_validate_vmap_spack_zero (SortPred := fun s => s = .bv wBv.toNat)
        hSpack hAux32 hact.1 hstTotNat rfl hvmapPtr rfl rfl rfl rfl
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnv16 1)) (d_true rfl))
        hvmRem (fun _ _ hsp =>
          ((hsp.2.2.2.1 wBv.toNat (Nat.lt_of_le_of_lt (validWidth_le64 hwValid) (d_true rfl))).mp
            (congrArg ((3#64 <<< 32) ||| ·) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))).2.2)
        hmDag hmSt0 hret0M fun _ hvmapTidsOk => ?_
      have hvmapOk : RawBvpVmapOk d cert vmapOffC nVarsBv.toNat wBv.toNat :=
        ⟨hnv16, hvmRem, hvmapTidsOk⟩
      have hpk8 := bvp_pack8_nv_w (lo := nVarsBv) (hi := wBv)
        (Nat.lt_of_le_of_lt hnv16 (d_true rfl))
        (Nat.lt_of_le_of_lt (validWidth_le64 hwValid) (d_true rfl))
      let vmapTids := auxVmapTids (cert.drop vmapOffC) 0 nVarsBv.toNat
      c0fg
      refine wp_loop_inv (ts := [i64, i64])
        (fun q ml => q.2.1.toNat ≤ nhypsBv.toNat ∧ InvMem ml ∧
          ∃ doneH restH, bp.hyps = doneH ++ restH ∧
            parsePolysAt bpWs (nhypsBv.toNat - q.2.1.toNat) q.1.toNat =
              some (restH, bpWs.length) ∧
            ∀ poly ∈ doneH, DagClauseJustifies d premTerms s.header.concl
              (fun ft => DagAtomImpliesBvpHyp d wBv.toNat vmapTids false ft poly)
              (fun ct => DagAtomImpliesBvpHyp d wBv.toNat vmapTids true ct poly))
        (fun q _ => nhypsBv.toNat - q.2.1.toNat)
        (fun _ hJ4 => by
          c0_hfast_nogrp_nobound
          exact hJ4 (hypsStartBv, 0#64, ()) m ⟨Nat.zero_le _, hm, [], bp.hyps, rfl,
            by rw [show (0#64).toNat = 0 from rfl, Nat.sub_zero]; exact haccH,
            fun _ h => absurd h List.not_mem_nil⟩)
        (fun _ q ml hI4 ih4 => ?_)
      have hi3Le := hI4.1; have hmL4 := hI4.2.1
      obtain ⟨doneH, restH, hhEq, hremH, hdoneOk⟩ := hI4.2.2
      let pos3Bv := q.1; let i3Bv := q.2.1; c0_hsplit_nobound
      · have hi3Lt : i3Bv.toNat < nhypsBv.toNat := hc
        rw [sub_eq_sub_pred_succ hi3Lt] at hremH
        obtain ⟨hPol, nextPos, restH', hhPol, hremH', hrestHEq⟩ := bvp_parsePolysAt_succ_elim hremH
        have hp3 := bvp_poly_pos_el hhPol
        have hpos3Lt := hp3.1; have hnextDef := hp3.2.2.1; have hnextLe := hp3.2.2.2.1
        have hhS := hp3.2.2.2.2
        have hpos3LeNext : pos3Bv.toNat ≤ nextPos :=
          hnextDef ▸ Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)
        have hsub := bvp_cert_bo_sub hbpBo' (lo := pos3Bv.toNat) (hi := nextPos)
          hpos3LeNext hnextLe
        c0fg; c0_hcall hJH
        refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
          vmapOffC, (auxOff + a0.toNat) + 8 * pos3Bv.toNat,
          (bpWs.drop pos3Bv.toNat).take (nextPos - pos3Bv.toNat), hPol, F,
          hstepPtr, hact, by rw [hpk8.2]; exact hwValid, hvmapPtr,
          by rw [hpk8.1, hpk8.2]; exact hvmapOk,
          by change bpPtr + _ = _
             rw [hbpPtr, bvp_shl3_ofNat (mul8_lt64_of_lt32 hpos3Lt (Nat.lt_trans hbpWs30
               (d_true rfl))), BitVec.add_assoc, ← BitVec.ofNat_add],
          by rw [hsub.1]; exact off_mul8_sub_le hbpBnd hpos3LeNext hnextLe, hsub.2, hhS, hmL4, ?_⟩
        intro rcH mH h01H hmH hokH; dsimp only
        frecipe bvp_ret0 (hret0 mH hmH) hrcHNeB
        have hrcH1 : rcH = 1#64 := h01H.resolve_left hrcHNeB
        c0_hcall hPE
        refine ⟨bpWs, _, hmBpArr hmH, hpwE, hbpWs30, fun nextBv hnextOk => ?_⟩
        dsimp only; frecipe bvp_ret0 (hret0 mH hmH) hnextNeB
        obtain ⟨_, _, _, _, hhPol'⟩ := hnextOk hnextNeB
        have hnextEq : nextBv.toNat = nextPos :=
          (Prod.mk.inj (Option.some.inj (hhPol.symm.trans hhPol'))).2.symm
        c0fg
        have hi3_1 : (i3Bv + 1#64).toNat = i3Bv.toNat + 1 := bv64_add1_of_lt hi3Lt nhypsBv.isLt
        refine ih4 (nextBv, i3Bv + 1#64, ()) mH
          (by dsimp only; rw [hi3_1]; exact Nat.sub_lt_sub_left hi3Lt (Nat.lt_succ_self _))
          ⟨hi3_1 ▸ hi3Lt, hmH, doneH ++ [hPol], restH',
            by rw [hhEq, hrestHEq, List.append_assoc]; rfl,
            by rw [hi3_1, hnextEq, Nat.sub_add_eq]; exact hremH', fun poly hmem => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hmem; rcases hmem with hp | rfl
        · exact hdoneOk poly hp
        · have hok := hokH hrcH1; rwa [hpk8.1, hpk8.2] at hok
      · have hi3Eq : nhypsBv.toNat = i3Bv.toNat :=
          (Nat.le_antisymm hi3Le (Nat.le_of_not_lt hc)).symm
        rw [hi3Eq, Nat.sub_self] at hremH; obtain ⟨rfl, _⟩ := bvp_parsePolysAt_zero_elim hremH
        rw [List.append_nil] at hhEq; subst hhEq
        refine wp_join_state (fun _ : Unit => ()) (fun _ mG => InvMem mG ∧
          (bp.mode = 1 ∨ (bp.mode = 0 ∧
            DagClauseJustifies d premTerms s.header.concl
              (fun ft => DagAtomMatchesBvpGoal d bp.width vmapTids true ft bp)
              (fun ct => DagAtomMatchesBvpGoal d bp.width vmapTids false ct bp))))
          (fun _ _ mG hG => ?_)
          (fun _ hJg => ?_)
        · have hmG := hG.1; have hgoalOk := hG.2
          (try dsimp only [Blocks.get]); obtain ⟨_, hmStG⟩ := hmSt hmG; c0fg
          refine wp_ld_st64_eq 40 hmStG (congrArg (_ + ·) rfl) (d_true rfl)
            ws.state.slice_work_len hstWorkLen ?_; c0fg
          refine wp_ld_st64_eq 72 hmStG (congrArg (_ + ·) rfl) (d_true rfl)
            ws.state.slice_scratch_off hstScrOff ?_; c0fg
          have hrawSw := bvp_rawSw_nat hscrLeWl
          refine wp_sub_clamp_work_len rfl rfl (hrawSw ▸ Nat.div_mul_le_self remScr 8)
            (hrawSw ▸ Nat.mul_mod_left _ 8) rfl fun swBv hsw => ?_
          have hswLeRem := hsw.1; have hsw32 := hsw.2.1; c0fg
          refine wp_ld_st64_eq 72 hmStG (congrArg (_ + ·) rfl) (d_true rfl)
            ws.state.slice_scratch_off hstScrOff ?_
          obtain ⟨hbpBLen', hbcBLen, wb, Rsub, hwbL, hmCB, hrestCB⟩ := cpc_sub_aux_two_spans_ok
            hbpPtr hbcPtr hbpEndCert hbcEndCert (Or.inr hdisjAb) hcertFit hscrFit hswLeRem hmG
          c0fg; c0_hcall hCB
          refine ⟨bpBytes, sliceBytes cert (auxOff + a2.toNat) a3.toNat, wb, Rsub, hmCB,
            by rw [bv32_setWidth64_toNat, hbpBLen']; rfl,
            by rw [bv32_setWidth64_toNat, hbcBLen]; rfl,
            hwbL.symm, by rw [hbpBLen']; exact Nat.lt_trans a1.toNat_lt (by decide),
            by rw [hbcBLen]; exact Nat.lt_trans a3.toNat_lt (by decide),
            by rw [hwbL]; exact Nat.lt_of_le_of_lt hsw32 (by decide), ?_⟩
          intro rc wb' mF hwb'L h01F hmF hcbOk
          dsimp (config := { zeta := false }) only
          refine hQ rc mF h01F (hrestCB wb' mF (hwb'L.trans hwbL) hmF) fun hrc1 => ?_
          obtain ⟨ps, p', hpsBo, hpsParse, hpValid⟩ := hcbOk hrc1
          obtain rfl : ps = bpWs := bytesOf64_inj (hpsBo.trans hbpBo.symm)
          have hpEq : p' = bp := Option.some.inj (hpsParse.symm.trans hparseBp); subst p'
          exact ⟨args, bp, vmapTids, hsubArgs, hpValid,
            by dsimp only [vmapTids, auxVmapTids]; rw [List.length_map, List.length_range]
               exact hnv16,
            hvmapTidsOk, hdoneOk, hgoalOk⟩
        · c0_hsplit_nobound
          · have hm0 : bp.mode = 0 := by dsimp only [bp, modeBv]; rw [hc]; rfl
            c0_hcall hJG
            refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
              allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
              vmapOffC, auxOff + a0.toNat, bpWs, bp, F,
              hstepPtr, hact, by rw [hpk8.2]; exact hwValid, hpk8.2.symm, hvmapPtr,
              by rw [hpk8.1, hpk8.2]; exact hvmapOk, hbpPtr, hbpBnd,
              Nat.lt_trans hbpWs30 (d_true rfl), hbpBo', hparseBp, hmL4, ?_⟩
            intro rcG mG h01G hmG hokG; dsimp only
            frecipe bvp_ret0 (hret0 mG hmG) hrcGNeB
            have hrcG1 : rcG = 1#64 := h01G.resolve_left hrcGNeB
            c0fg; refine hJg () mG ⟨hmG, Or.inr ⟨hm0, ?_⟩⟩
            have hok := hokG hrcG1; rwa [hpk8.1, hpk8.2] at hok
          · c0fg
            have hne0 : modeBv.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
            exact hJg () ml ⟨hmL4, Or.inl (Nat.le_antisymm hmodeLe (Nat.pos_of_ne_zero hne0))⟩

#assert_std3 cpc_bv_lit_matches_hyp_wp
#assert_std3 cpc_bv_justify_hyp_wp
#assert_std3 cpc_bv_match_goal_lit_wp
#assert_std3 cpc_bv_justify_goal_wp
#assert_std3 cpc_check_sub_bvp_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
