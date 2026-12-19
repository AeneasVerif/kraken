/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head FC.Ext
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 0. Pure `Nat`, `BitVec`, Sep & Fused `FC.Head` Micro-Kit -/

private theorem sc_le_add3 {a b : Nat} : a ≤ a + 3 + b :=
  Nat.le_trans (Nat.le_add_right a 3) (Nat.le_add_right _ _)
private theorem sc_lt_add3 {a b : Nat} : a < a + 3 + b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ _)
private theorem sc_add3_le {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a + 3 + b ≤ c + 3 + d :=
  Nat.add_le_add (Nat.add_le_add_right h1 3) h2
private theorem sc_add3_lt {a b c d : Nat} (h1 : a ≤ c) (h2 : b < d) : a + 3 + b < c + 3 + d :=
  Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_right h1 3) h2
private theorem sc_two_mul_lt_2p30 {n : Nat} (h : n < 2 * dimacsBound) : 2 * n < 2 ^ 30 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) (by decide)
private theorem sc_dst_cap {h : FullHdr} {src dst : BitVec 64} {old_sz : BitVec 32}
    (hb : DenseHdrBounds h) (hds : dst.toNat ≤ src.toNat)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat) : dst.toNat ≤ h.arena_cap.toNat :=
  Nat.le_trans hds (Nat.le_trans sc_le_add3 (Nat.le_trans hsro hb.arena_len_le))
private theorem sc_addr4 {p x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    p + x * 4#64 = p + BitVec.ofNat 64 (4 * n) :=
  congrArg (p + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hx, Nat.mul_comm])
private theorem sc_addr_add3 (p base : BitVec 64) (idx : BitVec 32) :
    p + (base + 3#64 + BitVec.setWidth 64 idx) * 4#64 =
      p + BitVec.ofNat 64 (4 * (base.toNat + 3 + idx.toNat)) :=
  congrArg (p + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat,
      show (3#64 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_add_mod, Nat.mul_comm, Nat.mul_mod_mod])
private theorem sc_bv32_zext_eq {x : BitVec 32} {y : BitVec 64} :
    x.toNat = y.toNat ↔ BitVec.setWidth 64 x = y :=
  ⟨fun h => BitVec.eq_of_toNat_eq ((Common.bv32_setWidth64_toNat x).trans h),
   fun h => (Common.bv32_setWidth64_toNat x).symm.trans (congrArg BitVec.toNat h)⟩

section Sep
variable {A B C D E R : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem rf2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem rf3 (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m := by
  rw [← sep_assoc B, sep_comm B C, sep_assoc C] at h; exact rf2 h
private theorem rf4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m := by
  rw [← sep_assoc C, sep_comm C D, sep_assoc D] at h; exact rf3 h
private theorem rf5 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m := by
  rw [← sep_assoc D, sep_comm D E, sep_assoc E] at h; exact rf4 h
end Sep

private def sweepRoot4 : List ArrayFieldTag := [.arena, .flags, .level, .values]
private abbrev ScLoopMem (hp : BitVec 64) (h : FullHdr) (ar : List (BitVec 32))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i32) h.flags vs.flags ⋆
    (array (t := i32) h.level vs.level ⋆ (array (t := i8) h.values vs.values ⋆
      (ArrSet h (collectSweepClauseArrs.filter (· ∉ sweepRoot4)) vs ⋆ R)))))
private theorem sc_sep4_eq (A B C D E F G : Mem 64 → Prop) :
    (A ⋆ ((B ⋆ (C ⋆ (D ⋆ (E ⋆ emp)))) ⋆ F) ⋆ G) = (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) := by
  rw [sep_emp, sep_assoc B, sep_assoc C, sep_assoc D, sep_assoc A, sep_assoc B, sep_assoc C,
    sep_assoc D, sep_assoc E]
private theorem sc_carve4 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m) :
    ScLoopMem hp h vs.arena vs R m := by
  rw [ArrSet.carve sweepRoot4 (by decide) collectSweepClauseArrs_nodup (by decide)] at hm
  simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  rw [sc_sep4_eq] at hm; exact hm
private theorem sc_pack4 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mX : Mem 64} (hmX : ScLoopMem hp h arL vs R mX) :
    (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mX := by
  have hrest_eq : ArrSet h (collectSweepClauseArrs.filter (· ∉ sweepRoot4)) vs =
      ArrSet h (collectSweepClauseArrs.filter (· ∉ sweepRoot4)) (vs.set .arena arL) :=
    ArrSet.congr_vals fun a ha => (ArrVals.get_set_ne vs
      (fun e : a = .arena => (of_decide_eq_true (List.mem_filter.mp ha).2) (e ▸ by decide)) _).symm
  rw [ArrSet.carve sweepRoot4 (by decide) collectSweepClauseArrs_nodup (by decide), ← hrest_eq]
  simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrset_simp]; rw [sc_sep4_eq]; exact hmX

section StepComb
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem sc_hdr_slice {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m) :
    (cell64 (hp + BitVec.ofNat 64 off) val ⋆ (bytes hp (h.toBytes.take off) ⋆
      bytes (hp + BitVec.ofNat 64 (off + 8)) (h.toBytes.drop (off + 8)) ⋆ R)) m := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact hm1
private theorem sc_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_load_cell64 (sc_hdr_slice hoff hslice hm) hk)
private theorem sc_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_store_cell64 (sc_hdr_slice hoff hslice hm) fun m' hm' => hk m' <| by
    have hbl := FullHdr.toBytes_length h; show (bytes hp h'.toBytes ⋆ R) m'
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide)), sep_assoc]; exact hm')
private theorem sc_ld32_64 {R : Mem 64 → Prop} {p idx : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p, .var p1.fst, ())) fun pa => .load i32 (.var pa.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sc_addr4 rfl) hlt hm hk
private theorem sc_ld32_add_k {R : Mem 64 → Prop} {p base : BitVec 64} {xs : List (BitVec 32)}
    {c : Nat} {k : Val i32 → Expr Val Cont [i64]}
    (h64 : base.toNat + c < 2 ^ 64) (hlt : base.toNat + c < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[base.toNat + c]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .imm (BitVec.ofNat 64 c), ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sc_addr4 (Common.bv64_add_off_toNat c h64)) hlt hm hk
private theorem sc_ld32_u32 {R : Mem 64 → Prop} {p : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sc_addr4 (Common.bv32_setWidth64_toNat idx)) hlt hm hk
private theorem sc_ld8_u32 {R : Mem 64 → Prop} {p : BitVec 64} {xs : List (BitVec 8)}
    {idx : BitVec 32} {k : Val i8 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p, .var p1.fst, ())) fun pa => .load i8 (.var pa.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide)
    (congrArg (p + ·) <| BitVec.eq_of_toNat_eq <| by
      dsimp only [Arg.val]; rw [Common.bv32_setWidth64_toNat, show i8.bytes = 1 from rfl,
        Nat.one_mul, bv64_ofNat_toNat (Nat.lt_trans idx.isLt (by decide))]) hlt hm hk
private theorem sc_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem sc_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem sc_sgn0_cmp {o : CmpOp} {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : o.evalBits (x.signExtend 32) 0#32 = true → wp Γ Q X e₁ m)
    (hF : o.evalBits (x.signExtend 32) 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
      .let_ (Op.mk (.sext 8 32) (.var x, ())) fun b =>
      .let_ (Op.mk (.sext 8 32) (.var a.fst, ())) fun c =>
      .let_ (Op.mk (.cmp o i32 .bool rfl) (.var b.fst, .var c.fst, ())) fun d =>
      .jnz (.var d.fst) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF

/-- Fused 11-step entry combinator so the downstream `while` AST appears once, not 11x. -/
private theorem sc_entry_step {hp src : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Tup Val [.bool] → Tup Val [.bool] →
      Expr Val Cont [i64]} {e' : Expr Val Cont [i64]}
    (hsrc : src.toNat < vs.arena.length) (hm : ScLoopMem hp h vs.arena vs R m)
    (he : k h.arena h.values h.flags h.level h.cur_vars
      (((vs.arena[src.toNat]'hsrc &&& 0x00400000#32) != 0#32), ())
      (((vs.arena[src.toNat]'hsrc &&& 0x00200000#32) != 0#32), ()) = e')
    (hk : wp Γ Q X e' m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p1 => .load i64 (.var p1.fst) fun ar =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 64, ())) fun p2 => .load i64 (.var p2.fst) fun vals =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 800, ())) fun p3 => .load i64 (.var p3.fst) fun fl =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p4 => .load i64 (.var p4.fst) fun lvl =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun p5 => .load i64 (.var p5.fst) fun cv =>
      .let_ (Op.mk (.mul i64) (.var src, .imm 4, ())) fun m1 =>
      .let_ (Op.mk (.add i64) (.var ar, .var m1.fst, ())) fun a1 =>
      .load i32 (.var a1.fst) fun w1 =>
      .let_ (Op.mk (.and i32) (.var w1, .imm 0x00400000, ())) fun r1 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var r1.fst, .imm 0, ())) fun is_red =>
      .let_ (Op.mk (.mul i64) (.var src, .imm 4, ())) fun m2 =>
      .let_ (Op.mk (.add i64) (.var ar, .var m2.fst, ())) fun a2 =>
      .load i32 (.var a2.fst) fun w2 =>
      .let_ (Op.mk (.and i32) (.var w2, .imm 0x00200000, ())) fun r2 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var r2.fst, .imm 0, ())) fun is_rsn =>
      k ar vals fl lvl cv is_red is_rsn) m :=
  sc_ld_hdr (by decide) (FullHdr.slice_arena h) hm <|
  sc_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
  sc_ld_hdr (by decide) (FullHdr.slice_flags h) hm <|
  sc_ld_hdr (by decide) (FullHdr.slice_level h) hm <|
  sc_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm <|
  sc_ld32_64 hsrc (rf2 hm) <| head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <|
  sc_ld32_64 hsrc (rf2 hm) <| head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| he.symm ▸ hk

private theorem sc_ld_lit_v {R : Mem 64 → Prop} {p base : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : Val i32 → Tup Val [i32] → Expr Val Cont [i64]} {e' : Expr Val Cont [i64]}
    (hlt : base.toNat + 3 + idx.toNat < xs.length) (hm : (array (t := i32) p xs ⋆ R) m)
    (he : k (xs[base.toNat + 3 + idx.toNat]'hlt)
      (((xs[base.toNat + 3 + idx.toNat]'hlt) >>> 1), ()) = e') (hk : wp Γ Q X e' m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var base, .imm 3, ())) fun p1 =>
      .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var p, .var p4.fst, ())) fun pa =>
      .load i32 (.var pa.fst) fun lit =>
      .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun v => k lit v) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sc_addr_add3 p base idx) hlt hm <|
    head_wp_lshr_imm (c := 1) rfl rfl (he.symm ▸ hk)

private theorem sc_ld2_bin {R : Mem 64 → Prop} {p base : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Val i32 → Expr Val Cont [i64]} {e' : Expr Val Cont [i64]}
    (h64_3 : base.toNat + 3 < 2 ^ 64) (h64_4 : base.toNat + 4 < 2 ^ 64)
    (h3 : base.toNat + 3 < xs.length) (h4 : base.toNat + 4 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m)
    (he : k (xs[base.toNat + 3]'h3) (xs[base.toNat + 4]'h4) = e') (hk : wp Γ Q X e' m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var base, .imm 3, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) fun l0 =>
      .let_ (Op.mk (.add i64) (.var base, .imm 4, ())) fun q1 =>
      .let_ (Op.mk (.mul i64) (.var q1.fst, .imm 4, ())) fun q2 =>
      .let_ (Op.mk (.add i64) (.var p, .var q2.fst, ())) fun qa => .load i32 (.var qa.fst) fun l1 =>
      k l0 l1) m :=
  sc_ld32_add_k (c := 3) h64_3 h3 hm <| sc_ld32_add_k (c := 4) h64_4 h4 hm (he.symm ▸ hk)
end StepComb

/-! ## 1. Pure Clause-Sweeping Invariants & Postcondition Lemmas -/

private def ScPost (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (hp src dst : BitVec 64) (old_sz : BitVec 32) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    sparseSweepPost src dst old_sz F0 F_cur r h vs h' vs' →
    (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' → Q (r, ()) m'

private def ScCtx (hp src dst : BitVec 64) (old_sz : BitVec 32) (h : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  DenseHdrBounds h ∧ ArrLensOk h collectSweepClauseArrs vs ∧
  dst.toNat ≤ src.toNat ∧ src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
  h.dense_mode = 0#64 ∧ SweepClauseCoreInv F0 F_cur dst.toNat h vs ∧
  (cnfOfClauses F_cur).EntailsClause
    (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)) ∧
  ScPost h F0 F_cur vs R hp src dst old_sz Q

private def ScLoopRel (h : FullHdr) (vs : ArrVals) (src dst : Nat)
    (arL : List (BitVec 32)) (new_sz i : Nat) : Prop :=
  arL.length = h.arena_cap.toNat ∧
  (∀ k, k < dst + 3 ∨ dst + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?) ∧
  (∀ j < new_sz, (arL[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
  List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
    (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ∧
  (∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
    l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
      (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[l]?.getD 0#8 = 0xFF#8))

private def ScBt0Ok (F0 : CNF Nat) (F_cur : List (List Nat)) (dst : Nat)
    (hPre : FullHdr) (vsPre : ArrVals) (R : Mem 64 → Prop) (hp : BitVec 64)
    (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64) : Prop :=
  CollectSweepHdrFrame hPre h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' collectSweepClauseArrs vs' ∧
  (∀ a, a ∉ collectSweepClauseArrs → vs' a = vsPre a) ∧
  vs'.arena = vsPre.arena ∧ vs'.watch_vec = vsPre.watch_vec ∧ vs'.watch_stk = vsPre.watch_stk ∧
  h'.values = hPre.values ∧ SweepClauseCoreInv F0 F_cur dst h' vs' ∧
  h'.cur_level = 0#64 ∧ h'.oom = hPre.oom ∧
  (hPre.cur_level = 0#64 → hPre.trail_end.toNat ≤ h'.trail_end.toNat) ∧
  (∀ l < 2 * hPre.cur_vars.toNat, (vsPre.level[l / 2]?.getD 0#32).toNat = 0 →
    vs'.values[l]?.getD 0#8 = vsPre.values[l]?.getD 0#8) ∧
  (hPre.cur_level = 0#64 → vs'.values = vsPre.values) ∧
  (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m'

private theorem sc_step_drop_rel {h : FullHdr} {vs : ArrVals} {src dst old_sz new_sz i : Nat}
    {arL : List (BitVec 32)} (hsro : src + 3 + old_sz ≤ h.arena_len.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hi_lt : i < old_sz) (hrel : ScLoopRel h vs src dst arL new_sz i)
    (hP : (vs.arena[src + 3 + i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (vs.level[(vs.arena[src + 3 + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 ∧
      vs.values[(vs.arena[src + 3 + i]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    ScLoopRel h vs src dst arL new_sz (i + 1) := by
  obtain ⟨h1, h2, h3, hsub, hdrop⟩ := hrel
  have hs_lt : src + 3 + i < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) (Nat.le_trans hsro har_le)
  have htake : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++
        [(vs.arena[src + 3 + i]'hs_lt).toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, List.map_append, List.map_singleton]
  refine ⟨h1, h2, h3,
    by rw [htake]; simpa only [List.append_nil] using hsub.append (List.nil_sublist _),
    fun l hl => ?_⟩
  rw [htake, List.mem_append, List.mem_singleton] at hl
  exact hl.elim (hdrop l) fun he => by
    subst he; rw [List.getElem?_eq_getElem hs_lt, Option.getD_some] at hP; exact Or.inr hP

private theorem sc_step_keep_rel {h : FullHdr} {vs : ArrVals} {src dst old_sz new_sz i : Nat}
    {arL : List (BitVec 32)} {lit : BitVec 32} (hsro : src + 3 + old_sz ≤ h.arena_len.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hds : dst ≤ src) (hi_lt : i < old_sz) (hnz_i : new_sz ≤ i)
    (hrel : ScLoopRel h vs src dst arL new_sz i)
    (hlit_eq : vs.arena[src + 3 + i]? = some lit) (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) :
    ScLoopRel h vs src dst (arL.set (dst + 3 + new_sz) lit) (new_sz + 1) (i + 1) := by
  obtain ⟨harL, hout, hlits, hsub, hdrop⟩ := hrel
  let pos := dst + 3 + new_sz; let ar' := arL.set pos lit
  have hpos_lt : pos < arL.length :=
    harL.symm ▸ Nat.lt_of_lt_of_le (sc_add3_lt hds (Nat.lt_of_le_of_lt hnz_i hi_lt))
      (Nat.le_trans hsro har_le)
  have hs_lt : src + 3 + i < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) (Nat.le_trans hsro har_le)
  have hlit_get : vs.arena[src + 3 + i]'hs_lt = lit :=
    Option.some.inj ((List.getElem?_eq_getElem hs_lt).symm.trans hlit_eq)
  have hdrop_pre : (ar'.drop (dst + 3)).take new_sz = (arL.drop (dst + 3)).take new_sz :=
    List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_set, ar'])
      fun j hj1 _ => by
        have hj_lt : j < new_sz :=
          Nat.lt_of_lt_of_le (by simpa only [List.length_take, ar'] using hj1) (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop, ar']
        exact List.getElem_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj_lt _)) _
  have hbd : pos < ar'.length := List.length_set.symm ▸ hpos_lt
  have htake_ar' : ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat =
      ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hbd, hdrop_pre, List.map_append, List.map_singleton]
    have hel : ar'[pos]'hbd = lit := List.getElem_set_self hbd; simp only [pos] at hel; rw [hel]
  have htake_src : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, hlit_get, List.map_append, List.map_singleton]
  refine ⟨List.length_set.trans harL, fun k hk => ?_, fun j hj => ?_,
    by rw [htake_ar', htake_src]; exact hsub.append (List.Sublist.refl _), fun l hl => ?_⟩
  · by_cases hke : k = pos
    · subst hke; exact hk.elim (fun h1 => absurd h1 (Nat.not_lt.mpr (Nat.le_add_right _ _)))
        (fun h2 => absurd h2 (Nat.not_le.mpr (Nat.lt_succ_self _)))
    · rw [List.getElem?_set_ne (Ne.symm hke)]
      exact hout k (hk.elim Or.inl fun h2 => Or.inr (Nat.le_trans (Nat.le_add_right pos 1) h2))
  · by_cases hjn : j = new_sz
    · subst hjn; rw [List.getElem?_set_self hpos_lt, Option.getD_some]; exact hlit_lt
    · have hjl : j < new_sz := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hjl _))]
      exact hlits j hjl
  · rw [htake_src, List.mem_append, List.mem_singleton] at hl
    rw [htake_ar', List.mem_append, List.mem_singleton]
    exact hl.elim (fun hp => (hdrop l hp).elim (Or.inl ∘ Or.inl) Or.inr) (Or.inl ∘ Or.inr)

private theorem sweepClauseCoreInv_set_arena {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals} {arL : List (BitVec 32)}
    (hcore : SweepClauseCoreInv F0 F_cur dst h vs) (hdst : dst ≤ h.arena_cap.toNat)
    (har : vs.arena.length = h.arena_cap.toNat) (harL : arL.length = h.arena_cap.toNat)
    (hpre : ∀ k < dst, arL[k]? = vs.arena[k]?) :
    SweepClauseCoreInv F0 F_cur dst h (vs.set .arena arL) :=
  have hrefs : arenaClauseRefs arL dst = arenaClauseRefs vs.arena dst :=
    arenaClauseRefs_congr fun r hr =>
      let hwf := hcore.arena.refs_wf r hr
      arenaNextOff_congr_block
        (hpre r (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hwf.1))
        (hpre (r + 2) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) hwf.1))
        fun k _ hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  sweepClauseCoreInv_with_ar_watch (vs' := vs.set .arena arL) hcore hdst har harL hpre
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
    (fun l hl => watchSliceLtOk_relocate (fun _ hr _ => hrefs ▸ hr) (fun _ _ => rfl)
      (hcore.watch_slices l hl))

private theorem sc_us {vs vs0 : ArrVals} {a b : ArrayFieldTag} {v : _}
    (ha : a ∉ collectSweepClauseArrs) (hb : decide (b ∈ collectSweepClauseArrs) = true)
    (h : vs a = vs0 a) : (vs.set b v) a = vs0 a :=
  (arrVals_get_set_ne_of_not_mem ha (of_decide_eq_true hb) v).trans h
private theorem sc_pushWatchHdr2 (h : FullHdr) (w1 u1 w2 u2 : BitVec 64) :
    pushWatchHdr (pushWatchHdr h w1 u1) w2 u2 = pushWatchHdr h w2 u2 := rfl
private theorem sc_pushWatchHdr_wu (h : FullHdr) (w2 u2 u3 : BitVec 64) :
    (pushWatchHdr h w2 u2).set_wusable u3 = pushWatchHdr h w2 u3 := rfl
private theorem sc_vs_watch2 (vs : ArrVals) (a1 b1 c1 a2 b2 c2 : List (BitVec 32)) :
    ((((((vs.set .watch_vec a1).set .watch_stk b1).set .wsort c1).set .watch_vec a2).set
      .watch_stk b2).set .wsort c2) =
    ((vs.set .watch_vec a2).set .watch_stk b2).set .wsort c2 := rfl
private theorem sc_vs_watch_pop (vs : ArrVals) (a2 b2 c2 a3 b3 : List (BitVec 32)) :
    (((((vs.set .watch_vec a2).set .watch_stk b2).set .wsort c2).set .watch_vec a3).set
      .watch_stk b3) = ((vs.set .watch_vec a3).set .watch_stk b3).set .wsort c2 := rfl
private theorem sc_entails_of_filter_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals} (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    {orig kept : List Nat} (horig : (cnfOfClauses F_cur).EntailsClause (cnfClause orig))
    (hdrop : ∀ l ∈ orig, l ∈ kept ∨ (l < 2 * h.cur_vars.toNat ∧
      (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 0xFF#8)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) :=
  entails_of_mem_or_false horig fun l hl => (hdrop l hl).elim Or.inl fun ⟨hlt, h0, hff⟩ =>
    Or.inr (hcore.vals_level0_sound _ (nat_xor1_lt hlt)
      ((hcore.trail_inv.vals_neg_iff l hlt).mp hff) ((nat_xor1_div2 l).symm ▸ h0))
private theorem sc_bt0_ok_req {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 :=
  have hcv := hb.cur_vars_le; have hte := hb.trail_end_le
  have hl := fun a ha (he : expectedArrLen h a = h.max_vars.toNat) =>
    Nat.le_trans hcv (Nat.le_of_eq ((hlen a ha).trans he).symm)
  { cur_vars_le := hcv, trail_end_le := hte
    max_vars_lt := Nat.lt_trans hb.max_vars_lt (by decide : 2 * dimacsBound < 2 ^ 31)
    target_lvl_lt := fun hlt => Nat.lt_of_lt_of_le hlt (Nat.le_trans hcl_le (Nat.le_trans hte hcv))
    vals_len := Nat.le_trans (Nat.mul_le_mul_left 2 hcv)
      (Nat.le_of_eq (hlen .values (by decide)).symm)
    ptgt_len := hl .phases_target (by decide) rfl, pbst_len := hl .phases_best (by decide) rfl
    fl_len := hl .flags (by decide) rfl, lvl_len := hl .level (by decide) rfl
    rsns_len := hl .reason (by decide) rfl, trl_len := hl .trail (by decide) rfl
    tpos_len := hl .trail_pos (by decide) rfl, qs_len := hl .q_stamp (by decide) rfl
    ftrl_len := Nat.le_of_eq (hlen .frame_trail (by decide)).symm
    hp_len := hl .heap (by decide) rfl, ps_len := hl .pos (by decide) rfl
    sc_len := hl .score (by decide) rfl }
private theorem sc_old_sz_lt_code {h : FullHdr} {src : BitVec 64} {old_sz : BitVec 32}
    (hb : DenseHdrBounds h) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    {c : Nat} (hc : 2 ^ 29 ≤ c) : ¬ c ≤ old_sz.toNat := fun hle =>
  Nat.not_lt.mpr (Nat.le_trans hc hle) (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hsro hb.arena_len_le)) hb.arena_cap_lt)

section ScPostSec
variable {hp src dst : BitVec 64} {old_sz : BitVec 32} {h : FullHdr} {F0 : CNF Nat}
  {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}

private theorem sc_q_sat_early (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hrsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz.toNat, let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
        lit.toNat / 2 < h.cur_vars.toNat ∧
        (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vs.values[lit.toNat]?.getD 0#8 = 1#8)
    {new_sz i : Nat} (hnz : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL new_sz i) {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q (0xFFFFFFFF#64, ()) mL := by
  obtain ⟨hb, hlen, hds, hsro, _, hcore, _, hQ⟩ := hctx; obtain ⟨harL, hout, _⟩ := hrel
  refine hQ 0xFFFFFFFF#64 h (vs.set .arena arL) mL ⟨rfl, collectSweepHdrFrame_refl h, hb,
    arrLensOk_set hlen .arena arL harL, fun _ ha => sc_us ha rfl rfl,
    fun k hk => hout k (hk.elim Or.inl fun h1 =>
      Or.inr (Nat.le_trans (Nat.add_le_add_left hnz _) h1)),
    sweepClauseCoreInv_set_arena hcore (sc_dst_cap hb hds hsro) (hlen .arena (by decide)) harL
      (fun k hk => hout k (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 3)))),
    Nat.le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide,
      by decide, fun _ => Or.inl ⟨rfl, hrsn⟩⟩,
    fun _ => Nat.le_refl _, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    fun h0 => absurd h0 (by decide), fun h0 => absurd h0 (by decide), fun _ => rfl,
    fun h0 => absurd h0 (by decide), fun _ _ _ _ => rfl, fun h0 => absurd h0 (by decide),
    fun ⟨_, hle⟩ => absurd hle (sc_old_sz_lt_code hb hsro (by decide)), fun _ _ => rfl⟩ hmL

private theorem sc_q_keep (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    {new_sz : Nat} (hnz3 : 3 ≤ new_sz) (hnz_le : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL new_sz old_sz.toNat) {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q ((BitVec.ofNat 32 new_sz).setWidth 64, ()) mL := by
  obtain ⟨hb, hlen, hds, hsro, _, hcore, horig, hQ⟩ := hctx
  obtain ⟨harL, hout, hlits, hsub, hdrop⟩ := hrel
  have hnz_lt29 : new_sz < 2 ^ 29 := Nat.lt_of_le_of_lt
    (Nat.le_trans hnz_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hsro hb.arena_len_le)))
    hb.arena_cap_lt
  have hsw : ((BitVec.ofNat 32 new_sz).setWidth 64).toNat = new_sz := by
    rw [Common.bv32_setWidth64_toNat, bv32_ofNat_toNat (Nat.lt_of_le_of_lt hnz_le old_sz.isLt)]
  have hne : ∀ {k : BitVec 64}, k.toNat ≠ new_sz → (BitVec.ofNat 32 new_sz).setWidth 64 ≠ k :=
    fun hne h0 => hne (hsw ▸ (congrArg BitVec.toNat h0).symm)
  have hne1 := hne (k := 1#64) (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hnz3))
  have hne_hi : ∀ {k : BitVec 64}, 2 ^ 29 ≤ k.toNat → (BitVec.ofNat 32 new_sz).setWidth 64 ≠ k :=
    fun hk => hne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hnz_lt29 hk))
  refine hQ ((BitVec.ofNat 32 new_sz).setWidth 64) h (vs.set .arena arL) mL
    ⟨rfl, collectSweepHdrFrame_refl h, hb, arrLensOk_set hlen .arena arL harL,
      fun _ ha => sc_us ha rfl rfl,
      fun k hk => hout k (hk.elim Or.inl fun h1 =>
        Or.inr (Nat.le_trans (Nat.add_le_add_left hnz_le _) h1)),
      sweepClauseCoreInv_set_arena hcore (sc_dst_cap hb hds hsro) (hlen .arena (by decide)) harL
        (fun k hk => hout k (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 3)))),
      Nat.le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hne1,
        hne_hi (by decide), hne_hi (by decide), fun h0 => absurd h0 (hne_hi (by decide))⟩,
      fun _ => Nat.le_refl _,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hsw]; exact hnz3, by rw [hsw]; exact hnz_le⟩))),
      fun h0 => absurd h0 (hne_hi (by decide)), fun h0 => absurd h0 (hne_hi (by decide)),
      fun _ => rfl, fun h0 => absurd h0 hne1, fun _ _ _ _ => rfl, fun h0 => absurd h0 hne1,
      fun _ => by rw [hsw]; exact ⟨rfl, fun _ ha => ArrVals.get_set_ne vs ha arL, hlits, hsub,
        hdrop, sc_entails_of_filter_core hcore horig hdrop⟩,
      fun _ _ => rfl⟩ hmL

private theorem sc_q_bt0_code {h' : FullHdr} {vs' : ArrVals} {r : BitVec 64} {m' : Mem 64}
    (hb : DenseHdrBounds h) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q) (hfr : CollectSweepHdrFrame h h')
    (hb' : DenseHdrBounds h') (hlen' : ArrLensOk h' collectSweepClauseArrs vs')
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a)
    (hout : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs'.arena[i]? = vs.arena[i]?)
    (hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vs') (hcl0 : h'.cur_level = 0#64)
    (hte : h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat)
    (hval_mono : h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?)
    (hwlp : ∀ l < 2 * h'.cur_vars.toNat,
      Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l))
    (hrc : r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 0xFFFFFFFF#64)
    (huns : r = 0xFFFFFFFE#64 → F0.Unsat) (hoom1 : r = 0xFFFFFFFD#64 → h'.oom = 1#64)
    (hoom0 : r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m') : Q (r, ()) m' := by
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by rw [hcl0]; exact Nat.zero_le _
  have hr1 : r ≠ 1#64 := by rcases hrc with rfl | rfl | rfl <;> decide
  refine hQ r h' vs' m' ⟨hfr.cfg, hfr, hb', hlen', hunw, hout, hcore', hcl_le,
    fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (by decide), hte,
    hrc.elim Or.inl fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl),
    fun he => ⟨hcl0, huns he⟩, fun hd => ⟨hcl0, hoom1 hd⟩, hoom0,
    fun h1 => absurd h1 hr1, hval_mono, fun h1 => absurd h1 hr1,
    fun ⟨_, hle⟩ => by
      rcases hrc with rfl | rfl | rfl <;> exact absurd hle (sc_old_sz_lt_code hb hsro (by decide)),
    hwlp⟩ hm'

private theorem sc_unsat_of_bt0 {hBt : FullHdr} {vsBt : ArrVals} {arL : List (BitVec 32)}
    {mBt : Mem 64} (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL 0 old_sz.toNat)
    (hok : ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp hBt vsBt mBt) :
    Q (0xFFFFFFFE#64, ()) mBt := by
  obtain ⟨hb, _, hds, hsro, hdm, _, horig, hQ⟩ := hctx; obtain ⟨_, hout, _, _, hdrop⟩ := hrel
  rcases hok with ⟨hfr_ok, hb_ok, hlen_ok, hunw_ok, harena_eq, hwvec_eq, hwstk_eq, _,
    hcore_ok, hcl0_ok, hoom_eq, hte_keep, hlvl0_val, hval_eq0, hmem_ok⟩
  have hw_bt := sweepClauseCoreInv_to_level0 hcore_ok hcl0_ok (hfr_ok.dense_mode.trans hdm)
    dst.isLt ((hlen_ok .trail (by decide)).symm ▸ Nat.le_trans hb_ok.trail_end_le hb_ok.cur_vars_le)
  have hdrop0' : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l < 2 * (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars.toNat ∧
      vsBt.values[l]?.getD 0#8 = 0xFF#8 := fun l hl =>
    (hdrop l hl).elim (fun hin => absurd hin (by simp only [List.take_zero, List.map_nil,
      List.not_mem_nil, not_false_eq_true])) fun ⟨hlt, hl0, hff⟩ =>
      ⟨(hfr_ok.cur_vars : (hBt.set_arena_len _).cur_vars = h.cur_vars) ▸ hlt,
        (hlvl0_val l hlt hl0).trans hff⟩
  exact sc_q_bt0_code hb hsro hQ hfr_ok hb_ok hlen_ok
    (fun a ha => (hunw_ok a ha).trans (sc_us ha rfl rfl))
    (fun i hi => by rw [harena_eq]; exact hout i (hi.elim Or.inl fun h1 =>
      Or.inr (Nat.le_trans (Nat.le_add_right _ _) h1)))
    hcore_ok hcl0_ok hte_keep (fun h0 _ _ _ => by rw [hval_eq0 h0]; rfl)
    (fun _ _ => by rw [hwvec_eq, hwstk_eq]; rfl) (Or.inl rfl)
    (fun _ => sc_unsat_of_filter_nil hw_bt horig hdrop0')
    (fun h0 => absurd h0 (by decide)) (fun _ => hoom_eq) hmem_ok
private noncomputable def scBinRsn (ar0 : List (BitVec 32)) (src : BitVec 64) (cv : Nat)
    (rsns0 : List (BitVec 32)) (l0 l1 : BitVec 32) : List (BitVec 32) :=
  if (ar0[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then rsns0
  else if l0.toNat / 2 < cv ∧ (rsns0[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
    rsns0.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
  else if l1.toNat / 2 < cv ∧ (rsns0[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
    rsns0.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
  else rsns0

private theorem sc_fold_bin_rsn_core {dst : Nat} {l0 l1 : BitVec 32}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat) :
    let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
    rsnsBin.length = h.max_vars.toNat ∧
    SweepClauseCoreInv F0 F_cur dst h (vs.set .reason rsnsBin) := by
  intro rsnsBin; have hrs : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have h2cv_lt30 : 2 * h.cur_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le) (sc_two_mul_lt_2p30 hb.max_vars_lt)
  have hsrc_ne_ff : src.toNat ≠ (0xFFFFFFFF#32 : BitVec 32).toNat := Nat.ne_of_lt <| Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_trans sc_le_add3 (Nat.le_trans hsro hb.arena_len_le))
      hb.arena_cap_lt) (by decide)
  have hnz_of : ∀ {v : Nat}, v < h.cur_vars.toNat →
      (vs.reason[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
      ¬ (0 = (vs.level[v]?.getD 0#32).toNat ∧
        (vs.values[2 * v]?.getD 0#8 = 1#8 ∨ vs.values[2 * v + 1]?.getD 0#8 = 1#8)) := by
    rintro v hv hsrc ⟨hz, h1 | h1⟩
    · have h2d : (2 * v) / 2 = v := Nat.mul_div_right v (by decide)
      have hr := hcore.vals_level0_rsn_none (2 * v) (Nat.mul_lt_mul_of_pos_left hv (by decide)) h1
        (h2d.symm ▸ hz.symm)
      rw [h2d] at hr; exact hsrc_ne_ff (hr ▸ hsrc).symm
    · have h2d : (2 * v + 1) / 2 = v := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.zero_add]
      have hlt2v1 : 2 * v + 1 < 2 * h.cur_vars.toNat := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (by have hle := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hv); rwa [Nat.mul_succ] at hle)
      have hr := hcore.vals_level0_rsn_none (2 * v + 1) hlt2v1 h1 (h2d.symm ▸ hz.symm)
      rw [h2d] at hr; exact hsrc_ne_ff (hr ▸ hsrc).symm
  have hfold1 : ∀ (la lb : BitVec 32), lb.toNat < 2 * h.cur_vars.toNat →
      la.toNat / 2 < h.cur_vars.toNat ∧
        (vs.reason[la.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
      let w := (lb &&& 0x7FFFFFFF#32) ||| 0x80000000#32
      (vs.reason.set (la.toNat / 2) w).length = h.max_vars.toNat ∧
      SweepClauseCoreInv F0 F_cur dst h (vs.set .reason (vs.reason.set (la.toNat / 2) w)) :=
    fun _ lb hlb h1 => ⟨(List.length_set ..).trans hrs,
      sweepClauseCoreInv_fold_bin_rsn hcore (hrs.symm ▸ Nat.lt_of_lt_of_le h1.1 hb.cur_vars_le)
        (sc_bv32_bin_watch_props (l := lb) (Nat.lt_trans hlb h2cv_lt30)).2.1 (hnz_of h1.1 h1.2)⟩
  dsimp only [rsnsBin, scBinRsn]
  by_cases h0 : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32
  · rw [ite_eq_left h0]; exact ⟨hrs, hcore⟩
  · rw [ite_eq_right h0]
    by_cases h1 : l0.toNat / 2 < h.cur_vars.toNat ∧
        (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat
    · rw [ite_eq_left h1]; exact hfold1 l0 l1 hl1_lt h1
    · rw [ite_eq_right h1]
      by_cases h2 : l1.toNat / 2 < h.cur_vars.toNat ∧
          (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat
      · rw [ite_eq_left h2]; exact hfold1 l1 l0 hl0_lt h2
      · rw [ite_eq_right h2]; exact ⟨hrs, hcore⟩

private theorem sc_bin_prepare_and_ok (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hnz2 : 2 ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL 2 old_sz.toNat) :
    let l0 := arL[dst.toNat + 3]?.getD 0#32
    let l1 := arL[dst.toNat + 4]?.getD 0#32
    let vs0 := (vs.set .arena arL).set .reason
      (scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1)
    dst.toNat + 3 < arL.length ∧ dst.toNat + 4 < arL.length ∧
    ArrLensOk h collectSweepClauseArrs vs0 ∧
    l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
    (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i → arL[i]? = vs.arena[i]?) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
    SweepClauseCoreInv F0 F_cur dst.toNat h vs0 ∧
    ∀ (wlen' wu' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (mL : Mem 64),
      let h' := (pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)
      let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      DenseHdrBounds h' → ArrLensOk h' collectSweepClauseArrs vs' →
      SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
      (∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
          (watchSize vs0.watch_vec l)) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) mL → Q (0xFFFFFFFF#64, ()) mL := by
  intro l0 l1 vs0
  obtain ⟨hb, hlen, hds, hsro, _, hcore, horig, hQ⟩ := hctx
  obtain ⟨harL, hout, hlits, hsub, hdrop⟩ := hrel
  have hbd1 : dst.toNat + 4 < arL.length := harL.symm ▸ Nat.lt_of_lt_of_le
    (sc_add3_lt hds (Nat.lt_of_lt_of_le (by decide : 1 < 2) hnz2))
    (Nat.le_trans hsro hb.arena_len_le)
  have hbd0 : dst.toNat + 3 < arL.length := Nat.lt_trans (Nat.lt_succ_self _) hbd1
  have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := hlits 0 (by decide)
  have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := hlits 1 (by decide)
  have htake2 : ((arL.drop (dst.toNat + 3)).take 2).map BitVec.toNat = [l0.toNat, l1.toNat] := by
    rw [sc_drop_take_add_one arL (off := dst.toNat + 3) (n := 1) hbd1, List.take_one,
      List.head?_drop, List.getElem?_eq_getElem hbd0, Option.toList_some, List.map_append,
      List.map_singleton, List.map_singleton]
    dsimp only [l0, l1]
    rw [List.getElem?_eq_getElem hbd0, List.getElem?_eq_getElem hbd1, Option.getD_some,
      Option.getD_some]; rfl
  have hsub01 : List.Sublist [l0.toNat, l1.toNat]
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) := htake2 ▸ hsub
  have hdrop2 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l = l0.toNat ∨ l = l1.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8) := fun l hl =>
    (hdrop l hl).elim (fun hin => by
      rw [htake2] at hin; exact (List.mem_cons.mp hin).elim Or.inl
        (fun h2 => Or.inr (Or.inl (List.mem_singleton.mp h2)))) (Or.inr ∘ Or.inr)
  have hent01 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) :=
    sc_entails_of_filter_core hcore horig fun l hl =>
      (hdrop2 l hl).elim (fun e => e ▸ Or.inl (List.mem_cons_self ..)) fun h2 =>
        h2.elim (fun e => e ▸ Or.inl (List.mem_cons_of_mem _ (List.mem_singleton_self _))) Or.inr
  have hfold := sc_fold_bin_rsn_core hb hlen hsro hcore hl0_lt hl1_lt
  have hcoreBin : SweepClauseCoreInv F0 F_cur dst.toNat h vs0 :=
    sweepClauseCoreInv_set_arena hfold.2 (sc_dst_cap hb hds hsro) (hlen .arena (by decide)) harL
      (fun k hk => hout k (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 3))))
  have hout2 := fun k (hk : k < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ k) =>
    hout k (hk.elim Or.inl fun h1 => Or.inr (Nat.le_trans (Nat.add_le_add_left hnz2 _) h1))
  refine ⟨hbd0, hbd1, arrLensOk_set (arrLensOk_set hlen .arena arL harL) .reason _ hfold.1,
    hl0_lt, hl1_lt, hout2, hent01, hcoreBin,
    fun wlen' wu' wvec' wstk' wsort' mL hb' hlen' hcore' hwlp hmL => ?_⟩
  let h' := (pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)
  let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hfr' := collectSweepHdrFrame_trans (collectSweepHdrFrame_pushWatch h wlen' wu')
    (collectSweepHdrFrame_set_num_binary _ (h.num_binary + 1#64))
  refine hQ 0xFFFFFFFF#64 h' vs' mL ⟨hfr'.cfg, hfr', hb', hlen',
    fun _ ha => sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl rfl,
    hout2, hcore', Nat.le_refl _,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide,
      fun _ => Or.inr ⟨hl0_lt, hl1_lt, hsub01, hsub01.subset (List.mem_cons_self ..),
        hsub01.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        hdrop2, hent01, rfl⟩⟩,
    fun _ => Nat.le_refl _, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    fun h0 => absurd h0 (by decide), fun h0 => absurd h0 (by decide), fun _ => rfl,
    fun h0 => absurd h0 (by decide), fun _ _ _ _ => rfl, fun h0 => absurd h0 (by decide),
    fun ⟨_, hle⟩ => absurd hle (sc_old_sz_lt_code hb hsro (by decide)), hwlp⟩ hmL
end ScPostSec

section WatchPost
variable {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
  {ar wvec0 wstk0 wvec1 wstk1 : List (BitVec 32)}
private theorem sc_wlp_push_bin {lit : Nat} {w0 : BitVec 32}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (_hlit : lit < 2 * cv) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hsz1 : watchSize wvec1 lit = watchSize wvec0 lit + 1)
    (hpre1 : ∀ k < watchSize wvec0 lit,
      wstk1[watchOff wvec1 lit + k]? = wstk0[watchOff wvec0 lit + k]?)
    (hw0 : wstk1[watchOff wvec1 lit + watchSize wvec0 lit]? = some w0)
    (hoth : ∀ l < 2 * cv, l ≠ lit → watchSize wvec1 l = watchSize wvec0 l ∧
      ∀ k < watchSize wvec0 l, wstk1[watchOff wvec1 l + k]? = wstk0[watchOff wvec0 l + k]?) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
      Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 l) (watchSize wvec0 l) := fun l hl => by
  by_cases he : l = lit
  · subst he; rw [hsz1]; exact fb_wlp_append_bin hpre1 (hs0 l hl) hw0 hbin
  · have h := hoth l hl he; rw [h.1]; exact fb_wlp_congr h.2
private theorem sc_pop_watch_restore {wvec2 wstk2 wvec3 wstk3 : List (BitVec 32)} {l0 l1 : Nat}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (hs2 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk2 l (watchOff wvec2 l) (watchSize wvec2 l))
    (hwlp1 : ∀ l < 2 * cv, Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
      Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 l) (watchSize wvec0 l))
    (hl0 : l0 < 2 * cv) (hs1 : watchSize wvec1 l0 = watchSize wvec0 l0 + 1)
    (hp1 : ∀ k < watchSize wvec0 l0, wstk1[watchOff wvec1 l0 + k]? = wstk0[watchOff wvec0 l0 + k]?)
    (hoth2 : ∀ l < 2 * cv, l ≠ l1 → watchSize wvec2 l = watchSize wvec1 l ∧
      ∀ k < watchSize wvec1 l, wstk2[watchOff wvec2 l + k]? = wstk1[watchOff wvec1 l + k]?)
    (hf2 : l1 < 2 * cv → watchSize wvec2 l1 = watchSize wvec1 l1 ∧
      ∀ k < watchSize wvec1 l1, wstk2[watchOff wvec2 l1 + k]? = wstk1[watchOff wvec1 l1 + k]?)
    (hoth3 : ∀ l < 2 * cv, l ≠ l0 →
      watchOff wvec3 l = watchOff wvec2 l ∧ watchSize wvec3 l = watchSize wvec2 l ∧
      ∀ k < watchSize wvec2 l, wstk3[watchOff wvec3 l + k]? = wstk2[watchOff wvec2 l + k]?)
    (hsz3 : watchSize wvec3 l0 = watchSize wvec2 l0 - 1)
    (hpre3 : ∀ k < watchSize wvec2 l0 - 1,
      wstk3[watchOff wvec3 l0 + k]? = wstk2[watchOff wvec2 l0 + k]?) :
    (∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk3 l (watchOff wvec3 l) (watchSize wvec3 l)) ∧
    (∀ l < 2 * cv, Arena.arenaWatchLargePairs wstk3 (watchOff wvec3 l) (watchSize wvec3 l) =
      Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 l) (watchSize wvec0 l)) := by
  have hs2_all : ∀ q < 2 * cv, watchSize wvec2 q = watchSize wvec1 q ∧
      ∀ k < watchSize wvec1 q, wstk2[watchOff wvec2 q + k]? = wstk1[watchOff wvec1 q + k]? :=
    fun q hq => by
      by_cases hq1 : q = l1
      · rw [hq1] at hq ⊢; exact hf2 hq
      · exact hoth2 q hq hq1
  have h2_0 := hs2_all l0 hl0
  have hsub : watchSize wvec2 l0 - 1 = watchSize wvec0 l0 := by rw [h2_0.1, hs1, Nat.add_sub_cancel]
  have hpre0 : ∀ k < watchSize wvec0 l0,
      wstk3[watchOff wvec3 l0 + k]? = wstk0[watchOff wvec0 l0 + k]? := fun k hk =>
    ((hpre3 k (hsub.symm ▸ hk)).trans
      (h2_0.2 k (hs1.symm ▸ Nat.lt_succ_of_lt hk))).trans (hp1 k hk)
  refine ⟨sweep_watchSliceLtOk_pop_bin hs0 hs2 hl0 ⟨hsz3.trans hsub, hpre0⟩ hoth3, fun l hl => ?_⟩
  by_cases hl0' : l = l0
  · subst hl0'; rw [hsz3, hsub]; exact fb_wlp_congr hpre0
  · obtain ⟨_, hsz3', hpre3'⟩ := hoth3 l hl hl0'; have h2 := hs2_all l hl
    refine (?_ : Arena.arenaWatchLargePairs wstk3 (watchOff wvec3 l) (watchSize wvec3 l) =
      Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l)).trans (hwlp1 l hl)
    rw [hsz3', h2.1]; exact fb_wlp_congr fun k hk => (hpre3' k (h2.1.symm ▸ hk)).trans (h2.2 k hk)
end WatchPost

/-! ## 2. Sub-Branch WP Lemmas (`FC.Head`, opaque `vs0`, zero `c0_subexpr!`) -/

private abbrev scBt0Expr (hp : BitVec 64) (Js : Cont []) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 160, ())) fun p => .load i64 (.var p.fst) fun ld =>
    .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .imm 0, ())) fun c =>
      .jnz (.var c.fst)
        (.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
          (.var hp, .imm 0, ()) fun _ => .jump Js ()) (.jump Js ())

private theorem sc_bt0_body_wp {Γ : Env} (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    {hp : BitVec 64} {dst : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} (hb : DenseHdrBounds hPre) (hlen : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hcore : SweepClauseCoreInv F0 F_cur dst hPre vsPre)
    (hmPre : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) mL) {Js : Cont []}
    (hJs : ∀ mBt, (∃ hB vsB, ScBt0Ok F0 F_cur dst hPre vsPre R hp hB vsB mBt) → Js () mBt) :
    wp Γ Q X (scBt0Expr hp Js) mL := by
  refine sc_ld_hdr (by decide) (FullHdr.slice_cur_level hPre) (sep_f1 hmPre) <|
    head_wp_cmp_ugt (va := hPre.cur_level) (vb := 0#64) rfl rfl <| head_wp_jnz rfl
      (fun hpos => ?_) (fun hle => ?_)
  · have hpos : (0#64 : BitVec 64).toNat < hPre.cur_level.toNat := of_decide_eq_true hpos
    have h0_cl : hPre.cur_level ≠ 0#64 := fun hz => by rw [hz] at hpos; exact Nat.not_lt_zero 0 hpos
    refine head_wp_call rfl (backtrackSweepSpec_of_spec hBt (hp, 0#64, ()) mL _ X
      ⟨hPre, vsPre, R, sc_bt0_ok_req hb hlen hcore.cur_level_le, hlen, hmPre, ?_⟩)
    rw [ite_eq_right (Nat.not_le.mpr hpos)]; dsimp only
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' hbt hm'
    have hbt0 := hbt
    let hB' := backtrackHdrSet hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64
    let vsB' := ((((((((vsPre.set .values vals').set .phases_target ptgt').set
      .phases_best pbst').set .level lvl').set .reason rsns').set .trail trl').set
      .trail_pos tpos').set .heap hp').set .pos ps'
    refine head_wp_jump rfl rfl (hJs m' ⟨hB', vsB', ?_⟩)
    obtain ⟨hpt, hpb, hva, hlv, hrs, htrl, htp, hhp, hps, hte_le, hpr_le, _, _, _, _, _,
      hbt_all⟩ := hbt
    obtain ⟨_, _, _, hvals_fn, _, _⟩ := hbt_all hcore.trail_inv
    refine ⟨collectSweepHdrFrame_backtrack hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64,
      ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
        hb.wlen_le, Nat.le_trans hte_le hb.trail_end_le, hpr_le⟩,
      arrLensOk_sweep_of_backtrack hlen hva hpt hpb hlv hrs htrl htp hhp hps rfl,
      fun _ ha => sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <|
        sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl rfl,
      rfl, rfl, rfl, rfl, sweepClauseCoreInv_of_backtrack0 hcore hbt0, rfl, rfl,
      fun hz => absurd hz h0_cl, fun l hl hl0 => ?_, fun hz => absurd hz h0_cl, hm'⟩
    have hvf := hvals_fn l hl
    change vals'[l]?.getD 0#8 =
      (if (vsPre.level[l / 2]?.getD 0#32).toNat ≤ 0 then vsPre.values[l]?.getD 0#8 else 0#8) at hvf
    rw [hl0, ite_eq_left (Nat.le_refl 0)] at hvf; exact hvf
  · have hcl0 : hPre.cur_level = 0#64 :=
      BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (of_decide_eq_false hle)))
    exact head_wp_jump rfl rfl (hJs mL ⟨hPre, vsPre, collectSweepHdrFrame_refl hPre, hb, hlen,
      fun _ _ => rfl, rfl, rfl, rfl, rfl, hcore, hcl0, rfl, fun _ => Nat.le_refl _,
      fun _ _ _ => rfl, fun _ => rfl, hmPre⟩)

private abbrev scBt0OomExpr (hp : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 760, ())) fun p =>
    .store (t := i64) (.imm 1) (.var p.fst) (.ret (.imm 0xFFFFFFFD, ()))) .nil)
    (fun js => scBt0Expr hp js.fst)

private abbrev scBinRsnTestExpr (rsns src cv : BitVec 64) (la lb : BitVec 32)
    (Jhit Jmiss : Cont []) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.lshr i32) (.var la, .imm 1, ())) fun v1 =>
  .let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun z1 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var z1.fst, .var cv, ())) fun c1 =>
  .jnz (.var c1.fst)
    (.let_ (Op.mk (.lshr i32) (.var la, .imm 1, ())) fun v2 =>
    .let_ (Op.mk (.zext 32 64) (.var v2.fst, ())) fun z2 =>
    .let_ (Op.mk (.mul i64) (.var z2.fst, .imm 4, ())) fun m2 =>
    .let_ (Op.mk (.add i64) (.var rsns, .var m2.fst, ())) fun pa2 =>
    .load i32 (.var pa2.fst) fun rval =>
    .let_ (Op.mk (.zext 32 64) (.var rval, ())) fun rz =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var rz.fst, .var src, ())) fun c2 =>
    .jnz (.var c2.fst)
      (.let_ (Op.mk (.lshr i32) (.var la, .imm 1, ())) fun v3 =>
      .let_ (Op.mk (.zext 32 64) (.var v3.fst, ())) fun z3 =>
      .let_ (Op.mk (.mul i64) (.var z3.fst, .imm 4, ())) fun m3 =>
      .let_ (Op.mk (.add i64) (.var rsns, .var m3.fst, ())) fun pa3 =>
      .let_ (Op.mk (.and i32) (.var lb, .imm 0x7FFFFFFF, ())) fun bm =>
      .let_ (Op.mk (.or i32) (.var bm.fst, .imm 0x80000000, ())) fun bw =>
      .store (t := i32) (.var bw.fst) (.var pa3.fst) (.jump Jhit ()))
      (.jump Jmiss ())) (.jump Jmiss ())

private theorem sc_bin_rsn_test_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P Rest : Mem 64 → Prop} {rsns src cv : BitVec 64} {xs : List (BitVec 32)} {la lb : BitVec 32}
    {Jhit Jmiss : Cont []} (hcv : la.toNat / 2 < cv.toNat) (hlt : la.toNat / 2 < xs.length)
    (hm : (P ⋆ array (t := i32) rsns xs ⋆ Rest) m)
    (hHit : (xs[la.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
      ∀ m', (P ⋆ array (t := i32) rsns
        (xs.set (la.toNat / 2) ((lb &&& 0x7FFFFFFF#32) ||| 0x80000000#32)) ⋆ Rest) m' →
        Jhit () m')
    (hMiss : (xs[la.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat → Jmiss () m) :
    wp Γ Q X (scBinRsnTestExpr rsns src cv la lb Jhit Jmiss) m := by
  have hv_nat : (la >>> 1).toNat = la.toNat / 2 := Common.bv32_shr1_toNat la
  have hlt' : (la >>> 1).toNat < xs.length := hv_nat.symm ▸ hlt
  have hcv' : (BitVec.setWidth 64 (la >>> 1)).toNat < cv.toNat := by
    rw [Common.bv32_setWidth64_toNat, hv_nat]; exact hcv
  refine head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <|
    sc_jnz_ult (va := BitVec.setWidth 64 (la >>> 1)) (vb := cv) rfl rfl
      (fun _ => ?_) (fun h => absurd hcv' h)
  refine head_wp_lshr_imm (c := 1) rfl rfl <| sc_ld32_u32 hlt' (sep_f2 hm) <|
    head_wp_zext rfl (by decide) <|
    sc_jnz_eq (va := BitVec.setWidth 64 (xs[(la >>> 1).toNat]'hlt')) (vb := src) rfl rfl
      (fun heq => ?_) (fun hne => ?_)
  · have hget : (xs[la.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat := by
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      simpa only [hv_nat] using sc_bv32_zext_eq.mpr heq
    refine head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
      wp_store_array (t := i32) (by decide) (sc_addr4 (Common.bv32_setWidth64_toNat (la >>> 1)))
        hlt' (sep_f2 hm) fun m' hm' => head_wp_jump rfl rfl (hHit hget m' (hv_nat ▸ sep_u2 hm'))
  · refine head_wp_jump rfl rfl (hMiss fun hget => hne ?_)
    rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    exact sc_bv32_zext_eq.mp (by simpa only [hv_nat] using hget)

section ScBranchSec
variable {hp src dst : BitVec 64} {old_sz : BitVec 32} {h : FullHdr} {F0 : CNF Nat}
  {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}

private theorem sc_bt0_oom_group_wp (Γ : Env) (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    {hPre : FullHdr} {vsPre : ArrVals} (X : XPost) {mPre : Mem 64}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q) (hfrP : CollectSweepHdrFrame h hPre)
    (hbP : DenseHdrBounds hPre) (hlenP : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hunwP : ∀ a, a ∉ collectSweepClauseArrs → vsPre a = vs a)
    (houtP : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsPre.arena[i]? = vs.arena[i]?)
    (hcoreP : SweepClauseCoreInv F0 F_cur dst.toNat hPre vsPre)
    (hclP : hPre.cur_level = h.cur_level) (hteP : hPre.trail_end = h.trail_end)
    (hvalP : vsPre.values = vs.values)
    (hwlpP : ∀ l < 2 * hPre.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsPre.watch_stk (watchOff vsPre.watch_vec l)
        (watchSize vsPre.watch_vec l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l))
    (hmPre : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) mPre) :
    wp Γ Q X (scBt0OomExpr hp) mPre := by
  obtain ⟨hb, _, hds, hsro, _, _, _, hQ⟩ := hctx
  refine wp_join0 (fun mBt => ∃ hB vsB, ScBt0Ok F0 F_cur dst.toNat hPre vsPre R hp hB vsB mBt) ?_
    fun _ hJs => sc_bt0_body_wp hBt hbP hlenP hcoreP hmPre hJs
  rintro Js mBt ⟨hB, vsB, hfrB, hbB, hlenB, hunwB, harB, hwvecB, hwstkB, _,
    hcoreB, hcl0B, _, hteB, _, hval0B, hmB⟩
  refine wp_blocks_get_here _ _ _ <|
    sc_st_hdr (by decide) (FullHdr.slice_oom hB) (FullHdr.set_oom_toBytes hB 1#64) (sep_f1 hmB)
      fun m_oom hm_oom => head_wp_ret rfl ?_
  let h' := hB.set_oom 1#64
  have hm_oom' : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vsB ⋆ R) m_oom := by
    have hm1 := sep_u1 hm_oom
    rwa [← ArrSet.congr_hdr (h := hB) (h' := h') rfl (as := collectSweepClauseArrs) (vs := vsB)]
  have har_lenB : vsB.arena.length = hB.arena_cap.toNat := hlenB .arena (by decide)
  have hfr0 := collectSweepHdrFrame_trans hfrP hfrB
  have hdst_cap : dst.toNat ≤ hB.arena_cap.toNat := by
    rw [show hB.arena_cap = h.arena_cap from congrArg FullHdrCfg.arena_cap hfr0.cfg]
    exact sc_dst_cap hb hds hsro
  have hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vsB :=
    sweepClauseCoreInv_with_ar_watch hcoreB hdst_cap har_lenB har_lenB (fun _ _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcoreB.watch_layout hcoreB.watch_slices
  exact sc_q_bt0_code hb hsro hQ
    (collectSweepHdrFrame_trans hfr0 (collectSweepHdrFrame_set_oom hB 1#64))
    (denseHdrBounds_set_oom hbB 1#64)
    (arrLensOk_subset_congr_hdr (h := hB) (h' := h') rfl (List.Subset.refl _) hlenB)
    (fun a ha => (hunwB a ha).trans (hunwP a ha)) (fun i hi => by rw [harB]; exact houtP i hi)
    hcore' hcl0B (fun h0 => by change h.trail_end.toNat ≤ hB.trail_end.toNat
                               rw [← hteP]; exact hteB (hclP.trans h0))
    (fun h0 _ _ _ => by rw [hval0B (hclP.trans h0), hvalP])
    (fun l hl => by
      rw [hwvecB, hwstkB]; exact hwlpP l ((hfrB.cur_vars : h'.cur_vars = hPre.cur_vars) ▸ hl))
    (Or.inr (Or.inl rfl)) (fun h0 => absurd h0 (by decide))
    (fun _ => rfl) (fun hne => absurd rfl hne) hm_oom'

private theorem sc_unit_after_bt_wp {Γ : Env}
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec) {X : XPost} {hBt : FullHdr}
    {vsBt : ArrVals} {arL : List (BitVec 32)} {mBt : Mem 64}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q) (hnz1 : 1 ≤ old_sz.toNat)
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL 1 old_sz.toNat)
    (har_bd : dst.toNat + 3 < arL.length)
    (hok : ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp hBt vsBt mBt) :
    let ulit := arL[dst.toNat + 3]'har_bd
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var ulit, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var h.values, .var p1.fst, ())) fun pa =>
      .load i8 (.var pa.fst) fun v1 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a1 =>
      .let_ (Op.mk (.sext 8 32) (.var v1, ())) fun b1 =>
      .let_ (Op.mk (.sext 8 32) (.var a1.fst, ())) fun c1 =>
      .let_ (Op.mk (.cmp .slt i32 .bool rfl) (.var b1.fst, .var c1.fst, ())) fun d1 =>
      .jnz (.var d1.fst) (.ret (.imm 0xFFFFFFFE, ()))
        (.let_ (Op.mk (.zext 32 64) (.var ulit, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var h.values, .var p2.fst, ())) fun pa2 =>
        .load i8 (.var pa2.fst) fun v2 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a2 =>
        .let_ (Op.mk (.sext 8 32) (.var v2, ())) fun b2 =>
        .let_ (Op.mk (.sext 8 32) (.var a2.fst, ())) fun c2 =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var b2.fst, .var c2.fst, ())) fun d2 =>
        .jnz (.var d2.fst)
          (.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
            (.var hp, .var ulit, .imm 0xFFFFFFFF, .imm 0, ()) fun _ => .ret (.imm 1, ()))
          (.ret (.imm 0xFFFFFFFF, ())))) mBt := by
  intro ulit
  obtain ⟨hb, _, hds, hsro, hdm, _, horig, hQ⟩ := hctx; obtain ⟨_, hout, hlits, _, hdrop⟩ := hrel
  rcases hok with ⟨hfr_ok, hb_ok, hlen_ok, hunw_ok, harena_eq, hwvec_eq, hwstk_eq, hval_ptr,
    hcore_ok, hcl0_ok, hoom_eq, hte_keep, hlvl0_val, hval_eq0, hmem_ok⟩
  have hunw_bt : ∀ a, a ∉ collectSweepClauseArrs → vsBt a = vs a := fun a ha =>
    (hunw_ok a ha).trans (sc_us ha rfl rfl)
  have hulit_lt_bt : ulit.toNat < 2 * hBt.cur_vars.toNat := hfr_ok.cur_vars.symm ▸ by
    have h0 := hlits 0 (by decide)
    rwa [Nat.add_zero, List.getElem?_eq_getElem har_bd, Option.getD_some] at h0
  have hval_bd : ulit.toNat < vsBt.values.length := (hlen_ok .values (by decide)).symm ▸
    Nat.lt_of_lt_of_le hulit_lt_bt (Nat.mul_le_mul_left 2 hb_ok.cur_vars_le)
  have hdom := hcore_ok.trail_inv.vals_domain ulit.toNat hulit_lt_bt
  rw [List.getElem?_eq_getElem hval_bd, Option.getD_some] at hdom
  have htake1 : ((arL.drop (dst.toNat + 3)).take 1).map BitVec.toNat = [ulit.toNat] := by
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem har_bd,
      Option.toList_some, List.map_singleton]
  have hdm_bt : hBt.dense_mode = 0#64 := hfr_ok.dense_mode.trans hdm
  have hw_bt := sweepClauseCoreInv_to_level0 hcore_ok hcl0_ok hdm_bt dst.isLt
    ((hlen_ok .trail (by decide)).symm ▸ Nat.le_trans hb_ok.trail_end_le hb_ok.cur_vars_le)
  have hent_u := sc_entails_of_filter hw_bt horig fun l hl =>
    (hdrop l hl).elim (fun hin => Or.inl (htake1 ▸ hin)) fun ⟨hlt, hl0, hff⟩ =>
      Or.inr ⟨(hfr_ok.cur_vars : (hBt.set_arena_len _).cur_vars = h.cur_vars) ▸ hlt,
        (hlvl0_val l hlt hl0).trans hff⟩
  have hout_bt : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsBt.arena[i]? = vs.arena[i]? := fun i hi => by
    rw [harena_eq]; exact hout i (hi.elim Or.inl fun h1 =>
      Or.inr (Nat.le_trans (Nat.add_le_add_left hnz1 _) h1))
  have hbt0_exit := fun (r : BitVec 64) hrc (hne : r ≠ 0xFFFFFFFD#64) huns =>
    sc_q_bt0_code (r := r) hb hsro hQ hfr_ok hb_ok hlen_ok hunw_bt hout_bt hcore_ok hcl0_ok
      hte_keep (fun h0 _ _ _ => by rw [hval_eq0 h0]; rfl)
      (fun _ _ => by rw [hwvec_eq, hwstk_eq]; rfl) hrc huns (fun h0 => absurd h0 hne)
      (fun _ => hoom_eq) hmem_ok
  have hmBt_val : (array (t := i8) hBt.values vsBt.values ⋆
      (Eq (hBt.At hp) ⋆ ArrSet hBt (collectSweepClauseArrs.filter (· ≠ .values))
        vsBt ⋆ R)) mBt := by
    rw [ArrSet.extract_filter (a := .values) (by decide) collectSweepClauseArrs_nodup,
      arrAtom_values, ← sep_assoc (Eq (hBt.At hp)), sep_comm (Eq (hBt.At hp)),
      sep_assoc (array (t := i8) hBt.values vsBt.values),
      sep_assoc (array (t := i8) hBt.values vsBt.values)] at hmem_ok; exact hmem_ok
  rw [← hval_ptr]
  refine sc_ld8_u32 hval_bd hmBt_val <| sc_sgn0_cmp (o := .slt) (fun hlt => head_wp_ret rfl ?_)
    fun _ => sc_ld8_u32 hval_bd hmBt_val <| sc_sgn0_cmp (o := .eq)
      (fun heq0 => head_wp_call_ret rfl rfl (assignAtLevelSweepSpec_of_spec hAssign
        (hp, ulit, 0xFFFFFFFF#32, 0#32, ()) mBt (fun _ m' => Q (1#64, ()) m') X ?_))
      (fun _ => head_wp_ret rfl (hbt0_exit 0xFFFFFFFF#64 (Or.inr (Or.inr rfl)) (by decide)
        fun h0 => absurd h0 (by decide)))
  · exact hbt0_exit 0xFFFFFFFE#64 (Or.inl rfl) (by decide) fun _ => sc_unsat_of_unit_false hw_bt
      hulit_lt_bt hent_u (by rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
                             exact (sc_bv8_dom_lt0 hdom).mp (evalBits_slt_eq _ _ ▸ hlt))
  · have hval0 : vsBt.values[ulit.toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
      exact (sc_bv8_dom_eq0 hdom).mp (beq_iff_eq.mp (evalBits_eq_beq _ _ ▸ heq0))
    have hte_lt := level0WitnessInv_trail_end_lt_of_unassigned
      (h := hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)) hw_bt hulit_lt_bt hval0
    have hcond : ¬ (hBt.cur_vars.toNat ≤ ulit.toNat / 2 ∨ hBt.max_vars.toNat ≤ hBt.trail_end.toNat ∨
        vsBt.values[ulit.toNat]?.getD 0#8 ≠ 0#8) := fun h => h.elim
      (fun h1 => Nat.not_lt.mpr h1 (Nat.div_lt_of_lt_mul hulit_lt_bt)) fun h2 => h2.elim
        (fun h2 => Nat.not_lt.mpr h2 (Nat.lt_of_lt_of_le hte_lt hb_ok.cur_vars_le)) (· hval0)
    refine ⟨hBt, vsBt, R, hb_ok, hlen_ok, ?_, ?_⟩
    · rw [ArrSet.extract_filter (a := .values) (by decide) collectSweepClauseArrs_nodup,
        arrAtom_values, ← sep_assoc (Eq (hBt.At hp)), sep_comm (Eq (hBt.At hp)),
        sep_assoc (array (t := i8) hBt.values vsBt.values),
        sep_assoc (array (t := i8) hBt.values vsBt.values)]; exact hmBt_val
    rw [ite_eq_right hcond]; dsimp only; simp only [↓reduceIte]
    intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' hfl' hqp' hqn' hhp' hps' hm'
    have hdst_le := sc_dst_cap hb_ok hds (congrArg BitVec.toNat hfr_ok.arena_len ▸ hsro)
    let v := ulit.toNat / 2
    let ph' := if hBt.probing = 0#64 then
        vsBt.phases.set v (if (ulit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vsBt.phases
    have hph_len : ph'.length = hBt.max_vars.toNat := by
      have hpl : vsBt.phases.length = hBt.max_vars.toNat := hlen_ok .phases (by decide)
      by_cases hp0 : hBt.probing = 0#64 <;> simp only [ph', hp0, ↓reduceIte, List.length_set, hpl]
    obtain ⟨hb', hlen', hcore'⟩ := sweepClauseCoreInv_assignLvl0 hb_ok hlen_ok hcore_ok
      hcl0_ok hdm_bt hdst_le dst.isLt hulit_lt_bt hval0 hent_u
      (hfl'.trans (hlen_ok .flags (by decide))) (hqp'.trans (hlen_ok .q_prev (by decide)))
      (hqn'.trans (hlen_ok .q_next (by decide))) (hhp'.trans (hlen_ok .heap (by decide)))
      (hps'.trans (hlen_ok .pos (by decide))) hph_len unass' qsi' qss' qf' ql' hl'
    let h' := assignHdrLvl0Set hBt unass' qsi' qss' qf' ql' hl'
    let vs' := (((((((((((vsBt.set .values ((vsBt.values.set ulit.toNat 1#8).set
      (ulit.toNat ^^^ 1) 0xFF#8)).set .phases ph').set .flags fl').set
      .level (vsBt.level.set v 0#32)).set .reason (vsBt.reason.set v 0xFFFFFFFF#32)).set
      .trail (vsBt.trail.set hBt.trail_end.toNat ulit)).set
      .trail_pos (vsBt.trail_pos.set v (BitVec.ofNat 32 hBt.trail_end.toNat))).set
      .q_prev qp').set .q_next qn').set .heap hp').set .pos ps')
    have hte_inc : hBt.trail_end.toNat < h'.trail_end.toNat := by
      change hBt.trail_end.toNat < (hBt.trail_end + 1#64).toNat
      rw [bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt
        (Nat.le_trans hb_ok.trail_end_le hb_ok.cur_vars_le) hb_ok.max_vars_lt) 1) (by decide))]
      exact Nat.lt_succ_self _
    have hm_vm := sc_assign0_vals_mono hcore_ok.trail_inv hval_bd hulit_lt_bt hval0 hval_eq0
    have hfr' := collectSweepHdrFrame_trans hfr_ok
      (collectSweepHdrFrame_assignLvl0 hBt unass' qsi' qss' qf' ql' hl')
    refine hQ 1#64 h' vs' m' ⟨hfr'.cfg, hfr', hb', hlen',
      fun a ha => sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <|
        sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl <|
        sc_us ha rfl (hunw_bt a ha),
      hout_bt, hcore', by change hBt.cur_level.toNat ≤ h.cur_level.toNat
                          rw [hcl0_ok]; exact Nat.zero_le _,
      fun hp0 => False.elim (by change 0 < hBt.cur_level.toNat at hp0; rw [hcl0_ok] at hp0
                                exact Nat.not_lt_zero 0 hp0),
      fun h0 => Nat.le_of_lt (Nat.lt_of_le_of_lt (hte_keep h0) hte_inc),
      Or.inr (Or.inr (Or.inl rfl)), fun h0 => absurd h0 (by decide),
      fun h0 => absurd h0 (by decide), fun _ => hoom_eq,
      fun _ => ⟨hcl0_ok, fun h0 => Nat.lt_of_le_of_lt (hte_keep h0) hte_inc⟩,
      hm_vm.1, fun _ => hm_vm.2, fun ⟨h3, _⟩ => absurd h3 (by decide),
      fun _ _ => by rw [show vs'.watch_vec = vsBt.watch_vec from rfl,
        show vs'.watch_stk = vsBt.watch_stk from rfl, hwvec_eq, hwstk_eq]; rfl⟩ hm'

private theorem sc_bin_rsn_wp {Γ : Env} {X : XPost} (hb : DenseHdrBounds h)
    (hlen : ArrLensOk h collectSweepClauseArrs vs) {arL : List (BitVec 32)} {l0 l1 : BitVec 32}
    {mL : Mem 64} (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (h_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hm_ar : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL)
    {Js : Cont []}
    (hJs : ∀ mR, (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs ((vs.set .arena arL).set .reason
      (scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1)) ⋆ R) mR → Js () mR) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 88, ())) fun pr => .load i64 (.var pr.fst) fun rsns =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js ()) .nil) fun jm =>
      .group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .group (sig := [[]]) (fun _ => .cons (fun _ => .jump jm.fst ()) .nil)
            fun jf => scBinRsnTestExpr rsns src h.cur_vars l1 l0 jf.fst jf.fst) .nil)
        fun j1 => scBinRsnTestExpr rsns src h.cur_vars l0 l1 jm.fst j1.fst) mL := by
  let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
  have hrs_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have hv0_div : l0.toNat / 2 < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hl0_lt
  have hv1_div : l1.toNat / 2 < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hl1_lt
  have hrs0_lt : l0.toNat / 2 < vs.reason.length :=
    hrs_len.symm ▸ Nat.lt_of_lt_of_le hv0_div hb.cur_vars_le
  have hrs1_lt : l1.toNat / 2 < vs.reason.length :=
    hrs_len.symm ▸ Nat.lt_of_lt_of_le hv1_div hb.cur_vars_le
  have hmemR : (Eq (h.At hp) ⋆ array (t := i32) h.reason vs.reason ⋆
      (ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) ⋆ R)) mL := by
    have hm0 := hm_ar
    rw [ArrSet.extract_filter (a := .reason) (by decide) collectSweepClauseArrs_nodup,
      arrAtom_reason, ← sep_assoc (Eq (h.At hp)), sep_assoc] at hm0; exact hm0
  have hpackR : ∀ (rsns' : List (BitVec 32)) (mX : Mem 64), rsnsBin = rsns' →
      (Eq (h.At hp) ⋆ array (t := i32) h.reason rsns' ⋆
        (ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) ⋆ R)) mX →
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
        ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mX := fun rsns' mX heq hmX => by
    subst heq
    have hre : ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) =
        ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason))
          ((vs.set .arena arL).set .reason rsnsBin) :=
      ArrSet.congr_vals fun _ ha =>
        (ArrVals.get_set_ne _ (of_decide_eq_true (List.mem_filter.mp ha).2) _).symm
    rw [ArrSet.extract_filter (a := .reason) (by decide) collectSweepClauseArrs_nodup,
      arrAtom_reason, ← hre, ← sep_assoc (Eq (h.At hp)), sep_assoc]; exact hmX
  refine sc_ld_hdr (by decide) (FullHdr.slice_reason h) (sep_f1 hm_ar) <|
    wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
        ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR)
      (fun _ _ hmR => wp_blocks_get_here _ _ _ (head_wp_jump rfl rfl (hJs _ hmR)))
      fun _ hMid => wp_join0 (fun mE => mE = mL ∧ ¬ (l0.toNat / 2 < h.cur_vars.toNat ∧
        (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat)) ?_ ?_
  · rintro _ mE ⟨rfl, hcond0⟩
    refine wp_blocks_get_here _ _ _ <|
      wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
          ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR)
        (fun _ _ hmR => wp_blocks_get_here _ _ _ (head_wp_jump rfl rfl (hMid _ hmR)))
        fun _ hFin => sc_bin_rsn_test_wp hv1_div hrs1_lt hmemR
          (fun hget1 m' hm' => hFin m' (hpackR _ m' (by
            dsimp only [rsnsBin, scBinRsn]
            rw [ite_eq_right h_rsn, ite_eq_right hcond0, ite_eq_left ⟨hv1_div, hget1⟩]) hm'))
          (fun hne1 => hFin mE (hpackR _ mE (by
            dsimp only [rsnsBin, scBinRsn]
            rw [ite_eq_right h_rsn, ite_eq_right hcond0, ite_eq_right fun hc => hne1 hc.2]) hmemR))
  · intro _ hJ1
    exact sc_bin_rsn_test_wp hv0_div hrs0_lt hmemR
      (fun hget0 m' hm' => hMid m' (hpackR _ m' (by
        dsimp only [rsnsBin, scBinRsn]; rw [ite_eq_right h_rsn, ite_eq_left ⟨hv0_div, hget0⟩]) hm'))
      (fun hne0 => hJ1 mL ⟨rfl, fun hc => hne0 hc.2⟩)

/-- Opaque-`vs0` binary-watch promotion branch (avoids duplicating `scBinRsn` in proofs). -/
private theorem sc_bin_branch_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec) (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec) {mR : Mem 64} {X : XPost}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (vs0 : ArrVals) (hlen0 : ArrLensOk h collectSweepClauseArrs vs0)
    (hunw0 : ∀ a, a ∉ collectSweepClauseArrs → vs0 a = vs a)
    (hout0 : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs0.arena[i]? = vs.arena[i]?)
    (hval0 : vs0.values = vs.values)
    (hwlp0 : vs0.watch_vec = vs.watch_vec ∧ vs0.watch_stk = vs.watch_stk)
    (hcore0 : SweepClauseCoreInv F0 F_cur dst.toNat h vs0) (l0 l1 : BitVec 32)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hent01 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hq_ok : ∀ (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32)) (m' : Mem 64),
      let h' := (pushWatchHdr h wlen2 wu2).set_num_binary (h.num_binary + 1#64)
      let vs' := ((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
      DenseHdrBounds h' → ArrLensOk h' collectSweepClauseArrs vs' →
      SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
      (∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l) =
        Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
          (watchSize vs0.watch_vec l)) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' → Q (0xFFFFFFFF#64, ()) m')
    (hmR : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs0 ⋆ R) mR) :
    wp Γ Q X (
      .let_ (Op.mk (.and i32) (.var l1, .imm 0x7FFFFFFF, ())) fun m0 =>
      .let_ (Op.mk (.or i32) (.var m0.fst, .imm 0x80000000, ())) fun b0 =>
      .let_ (Op.mk (.and i32) (.var l0, .imm 0x7FFFFFFF, ())) fun m1 =>
      .let_ (Op.mk (.or i32) (.var m1.fst, .imm 0x80000000, ())) fun b1 =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (.var hp, .var l0, .var b0.fst, .imm 0, .imm 1, ()) fun r1 =>
      .jnz (.var r1.fst)
        (.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
          (.var hp, .var l1, .var b1.fst, .imm 0, .imm 1, ()) fun r2 =>
        .jnz (.var r2.fst)
          (.let_ (Op.mk (.add i64) (.var hp, .imm 504, ())) fun qa =>
          .load i64 (.var qa.fst) fun nb =>
          .let_ (Op.mk (.add i64) (.var nb, .imm 1, ())) fun nb1 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 504, ())) fun pa =>
          .store (t := i64) (.var nb1.fst) (.var pa.fst) (.ret (.imm 0xFFFFFFFF, ())))
          (.call (as := [i64, i32, i32]) (bs := []) "kissat_pop_watch"
            (.var hp, .var l0, .imm 1, ()) fun _ => scBt0OomExpr hp))
        (scBt0OomExpr hp)) mR := by
  have ⟨hb, _, hds, hsro, _⟩ := hctx
  have h2cv_lt30 : 2 * h.cur_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb.cur_vars_le) (sc_two_mul_lt_2p30 hb.max_vars_lt)
  have hcv_bd : 2 * h.cur_vars.toNat ≤ 2 ^ 30 := Nat.le_of_lt h2cv_lt30
  have hdst_cap := sc_dst_cap hb hds hsro
  have har0 : vs0.arena.length = h.arena_cap.toNat := hlen0 .arena (by decide)
  have hb0_p := sc_bv32_bin_watch_props (l := l1) (Nat.lt_trans hl1_lt h2cv_lt30)
  have hb1_p := sc_bv32_bin_watch_props (l := l0) (Nat.lt_trans hl0_lt h2cv_lt30)
  have hsl0 := hcore0.watch_slices
  refine head_wp_and rfl rfl <| head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    head_wp_call rfl (pushWatchSweepSpec_of_spec hPush _ mR _ X
      ⟨h, vs0, R, denseHdrBounds_to_watch hb, hlen0, hcore0.watch_layout,
        fun _ => hb0_p.2.1, fun h2 => absurd h2 (by decide), hmR, ?_⟩)
  intro ok1 wvec1 wstk1 wsort1 wlen1 wu1 m1; dsimp only [Arg.val]
  intro hwb1 hlen1 hlay1 hoth1 hok1t hok1f hm1
  let h1 := pushWatchHdr h wlen1 wu1
  let vs1 := ((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
  have hsl1 := sweep_watchSliceLtOk_push_bin hsl0 hl0_lt hl1_lt hcv_bd hent01 hoth1
    (fun ht => let ⟨ha, _, hb, hc, hd, _⟩ := hok1t ht; ⟨ha, hb, hc, hd⟩)
    (fun hf hl => (hok1f hf).1 hl)
  have hwlp1 : ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
      Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
        (watchSize vs0.watch_vec l) := fun l hl => by
    cases ok1 with
    | true =>
      obtain ⟨_, _, hs1, hp1, hw1, _⟩ := hok1t rfl
      exact sc_wlp_push_bin hsl0 hl0_lt hb0_p.1 hs1 hp1 hw1 hoth1 l hl
    | false =>
      by_cases he : l = l0.toNat
      · subst he; have hs := (hok1f rfl).1 hl0_lt; rw [hs.1]; exact fb_wlp_congr hs.2
      · have hs := hoth1 l hl he; rw [hs.1]; exact fb_wlp_congr hs.2
  refine head_wp_jnz rfl (fun hok1_t => ?_) (fun _ =>
    sc_bt0_oom_group_wp Γ hBt X hctx (collectSweepHdrFrame_pushWatch h wlen1 wu1)
      (denseHdrBounds_pushWatch hb hwb1) hlen1
      (fun a ha => sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl (hunw0 a ha)) hout0
      (sweepClauseCoreInv_with_ar_watch hcore0 hdst_cap har0 har0 (fun _ _ => rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlay1 hsl1)
      rfl rfl hval0 (fun l hl => by rw [← hwlp0.1, ← hwlp0.2]; exact hwlp1 l hl) hm1)
  refine head_wp_call rfl (pushWatchSweepSpec_of_spec hPush _ m1 _ X
    ⟨h1, vs1, R, hwb1, hlen1, hlay1, fun _ => hb1_p.2.1, fun h2 => absurd h2 (by decide), hm1, ?_⟩)
  intro ok2 wvec2 wstk2 wsort2 wlen2 wu2 m2; dsimp only [Arg.val]
  intro hwb2 hlen2 hlay2 hoth2 hok2t hok2f hm2
  dsimp only [h1, vs1] at hwb2 hlen2 hlay2 hm2
  rw [sc_pushWatchHdr2] at hwb2 hlen2 hlay2 hm2; rw [sc_vs_watch2] at hlen2 hm2
  have hsl2 := sweep_watchSliceLtOk_push_bin hsl1 hl1_lt hl0_lt hcv_bd
    (sc_entails_swap2 hent01) hoth2
    (fun ht => let ⟨ha, _, hb, hc, hd, _⟩ := hok2t ht; ⟨ha, hb, hc, hd⟩)
    (fun hf hl => (hok2f hf).1 hl)
  refine head_wp_jnz rfl (fun hok2_t => ?_) (fun hok2_f => ?_)
  · obtain ⟨_, _, hs2, hp2, hw2, _⟩ := hok2t hok2_t
    let h2 := pushWatchHdr h wlen2 wu2
    let vs2 := ((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
    refine sc_ld_hdr (by decide) (FullHdr.slice_num_binary h2) (sep_f1 hm2) <|
      head_wp_add rfl rfl <| sc_st_hdr (by decide) (FullHdr.slice_num_binary h2)
        (FullHdr.set_num_binary_toBytes h2 (h2.num_binary + 1#64)) (sep_f1 hm2)
        fun m3 hm3 => head_wp_ret rfl ?_
    have hm3' : (Eq ((h2.set_num_binary (h.num_binary + 1#64)).At hp) ⋆
        ArrSet (h2.set_num_binary (h.num_binary + 1#64)) collectSweepClauseArrs vs2 ⋆ R) m3 := by
      have hm := sep_u1 hm3
      rwa [← ArrSet.congr_hdr (h := h2) (h' := h2.set_num_binary (h.num_binary + 1#64))
        rfl (as := collectSweepClauseArrs) (vs := vs2)]
    exact hq_ok wlen2 wu2 wvec2 wstk2 wsort2 m3
      (denseHdrBounds_set_num_binary (denseHdrBounds_pushWatch hb hwb2) (h.num_binary + 1#64))
      (arrLensOk_subset_congr_hdr (h := h2) (h' := h2.set_num_binary (h.num_binary + 1#64))
        rfl (List.Subset.refl _) hlen2)
      (sweepClauseCoreInv_with_ar_watch hcore0 hdst_cap har0 har0 (fun _ _ => rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlay2 hsl2)
      (fun l hl => (sc_wlp_push_bin hsl1 hl1_lt hb1_p.1 hs2 hp2 hw2 hoth2 l hl).trans (hwlp1 l hl))
      hm3'
  · obtain ⟨_, _, hs1, hp1, _⟩ := hok1t hok1_t
    have hsz_l0 : 1 ≤ watchSize wvec2 l0.toNat := by
      have hs2 : watchSize wvec2 l0.toNat = watchSize wvec1 l0.toNat := by
        by_cases h01 : l0.toNat = l1.toNat
        · rw [h01] at hl0_lt ⊢; exact ((hok2f hok2_f).1 hl0_lt).1
        · exact (hoth2 l0.toNat hl0_lt h01).1
      rw [hs2, hs1]; exact Nat.le_add_left 1 _
    refine head_wp_call rfl (popWatchSweepSpec_of_spec hPop _ m2 _ X
      ⟨pushWatchHdr h wlen2 wu2,
        ((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2,
        R, hwb2, hlen2, hlay2, hl0_lt, by decide, hsz_l0, hm2, ?_⟩)
    intro wvec3 wstk3 wu3 m3; dsimp only [Arg.val]
    intro hlen3 hlay3 hoth3 _ hsz3 hpre3 hm3
    rw [sc_pushWatchHdr_wu] at hlen3 hlay3 hm3; rw [sc_vs_watch_pop] at hlen3 hm3
    obtain ⟨hsl3, hwlp3⟩ := sc_pop_watch_restore hsl0 hsl2 hwlp1 hl0_lt hs1 hp1
      hoth2 (hok2f hok2_f).1 hoth3 hsz3 hpre3
    exact sc_bt0_oom_group_wp Γ hBt X hctx (collectSweepHdrFrame_pushWatch h wlen2 wu3)
      (denseHdrBounds_pushWatch hb
        ⟨hwb2.max_vars_lt, hwb2.wcap_lt, hwb2.cur_vars_le, hwb2.wlen_le⟩) hlen3
      (fun a ha => sc_us ha rfl <| sc_us ha rfl <| sc_us ha rfl (hunw0 a ha)) hout0
      (sweepClauseCoreInv_with_ar_watch hcore0 hdst_cap har0 har0 (fun _ _ => rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlay3 hsl3)
      rfl rfl hval0 (fun l hl => by rw [← hwlp0.1, ← hwlp0.2]; exact hwlp3 l hl) hm3
end ScBranchSec

/-! ## 3. Main Theorem (`kissat_sparse_sweep_clause_wp`) -/

public theorem kissat_sparse_sweep_clause_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec) :
    ∀ xs m Q X, sparseSweepClauseSpec xs m Q X →
      Func.wp Γ kissat_sparse_sweep_clause_body xs m Q X := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hds, _hsz3, hsro, hdm, hlits0, hcore, horig, hm, hQ0⟩
  have hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q := fun r h' vs' m' ⟨_, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ hm' =>
      hQ0 r h' vs' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hm'
  have hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q :=
    ⟨hb, hlen, hds, hsro, hdm, hcore, horig, hQ⟩
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hdst_cap := sc_dst_cap hb hds hsro
  have hdst_lt29 : dst.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hdst_cap hb.arena_cap_lt
  have hsrc_lt : src.toNat < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le sc_lt_add3 (Nat.le_trans hsro hb.arena_len_le)
  have hm_carve : ScLoopMem hp h vs.arena vs R m := sc_carve4 hm
  clear hm hQ0 hQ horig hdm _hsz3
  let SweepInv : (Nat × Nat) → Mem 64 → Prop := fun (new_sz, i) mL =>
    new_sz ≤ i ∧ i ≤ old_sz.toNat ∧
    ∃ arL : List (BitVec 32), ScLoopRel h vs src.toNat dst.toNat arL new_sz i ∧
      ScLoopMem hp h arL vs R mL
  dsimp only [Func.wp, kissat_sparse_sweep_clause_body]
  refine sc_entry_step hsrc_lt hm_carve rfl <| wp_while_state (ts := [i32, i32])
    (fun (new_sz, i) => (BitVec.ofNat 32 new_sz, BitVec.ofNat 32 i, ()))
    (fun (_, i) => old_sz.toNat - i) SweepInv ?_ ?_
  · intro J hJ
    exact head_wp_jump rfl rfl (hJ (0, 0) m ⟨Nat.zero_le _, Nat.zero_le _, vs.arena,
      ⟨har_len, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
        List.nil_sublist _, fun _ hm => absurd hm List.not_mem_nil⟩, hm_carve⟩)
  · rintro J ⟨new_sz, i⟩ mL ⟨hnz_i, hi_le, arL, hrel, hmL⟩ hJ
    refine wp_blocks_get_here _ _ _ ?_; dsimp only
    refine sc_jnz_ult (va := BitVec.ofNat 32 i) (vb := old_sz) rfl rfl
      (fun hlt => ?_) (fun hnlt => ?_)
    · have hi_lt : i < old_sz.toNat := by
        rwa [bv32_ofNat_toNat (Nat.lt_of_le_of_lt hi_le old_sz.isLt)] at hlt
      have hi32 := Nat.lt_trans hi_lt old_sz.isLt
      have hi_bv : (BitVec.ofNat 32 i).toNat = i := bv32_ofNat_toNat hi32
      have hnz_bv : (BitVec.ofNat 32 new_sz).toNat = new_sz :=
        bv32_ofNat_toNat (Nat.lt_of_le_of_lt hnz_i hi32)
      have hs_orig_lt : src.toNat + 3 + i < vs.arena.length := har_len.symm ▸
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) (Nat.le_trans hsro hb.arena_len_le)
      have hs_arL_lt : src.toNat + 3 + (BitVec.ofNat 32 i).toNat < arL.length := by
        rw [hi_bv, hrel.1, ← har_len]; exact hs_orig_lt
      have hdst_arL_lt : dst.toNat + 3 + (BitVec.ofNat 32 new_sz).toNat < arL.length := by
        rw [hnz_bv, hrel.1]; exact Nat.lt_of_lt_of_le
          (sc_add3_lt hds (Nat.lt_of_le_of_lt hnz_i hi_lt)) (Nat.le_trans hsro hb.arena_len_le)
      have hs_eq : arL[src.toNat + 3 + (BitVec.ofNat 32 i).toNat]'hs_arL_lt =
          vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
        have hs_ag := hrel.2.1 _ (Or.inr (sc_add3_le hds hnz_i))
        rw [List.getElem?_eq_getElem (hi_bv ▸ hs_arL_lt),
          List.getElem?_eq_getElem hs_orig_lt] at hs_ag
        simpa only [hi_bv] using Option.some.inj hs_ag
      have hlit_lt := hlits0 i hi_lt
      rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some] at hlit_lt
      refine sc_ld_lit_v hs_arL_lt (rf2 hmL) rfl ?_
      let lit := arL[src.toNat + 3 + (BitVec.ofNat 32 i).toNat]'hs_arL_lt
      have hlit_cur : lit.toNat < 2 * h.cur_vars.toNat := by
        dsimp only [lit]; rw [hs_eq]; exact hlit_lt
      have hv_lt : (lit >>> 1).toNat < h.cur_vars.toNat :=
        Common.bv32_shr1_toNat lit ▸ Nat.div_lt_of_lt_mul hlit_cur
      have hfl_lt : (lit >>> 1).toNat < vs.flags.length :=
        (hlen .flags (by decide)).symm ▸ Nat.lt_of_lt_of_le hv_lt hb.cur_vars_le
      have hlv_lt : (lit >>> 1).toNat < vs.level.length :=
        (hlen .level (by decide)).symm ▸ Nat.lt_of_lt_of_le hv_lt hb.cur_vars_le
      have hval_lt : lit.toNat < vs.values.length :=
        (hlen .values (by decide)).symm ▸
          Nat.lt_of_lt_of_le hlit_cur (Nat.mul_le_mul_left 2 hb.cur_vars_le)
      have hdom := hcore.trail_inv.vals_domain lit.toNat hlit_cur
      rw [List.getElem?_eq_getElem hval_lt, Option.getD_some] at hdom
      refine wp_join_state1 (t := i32) (fun nsz => BitVec.ofNat 32 nsz)
        (fun nsz m2 => SweepInv (nsz, i + 1) m2) ?_ ?_
      · intro _ nsz m2 hInv2
        refine wp_blocks_get_here _ _ _ <| head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
        dsimp only [Arg.val, vals]
        rw [show BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) from (BitVec.ofNat_add i 1).symm]
        exact hJ (nsz, i + 1) m2 (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i)) hInv2
      · intro Js_next hNext
        refine wp_join0 (fun m1 => m1 = mL) ?_ ?_
        · intro _ m1 hm1; subst m1
          refine wp_blocks_get_here _ _ _ <| wp_join0 (fun m2 => m2 = mL) ?_ ?_
          · intro _ m2 hm2; subst m2
            refine wp_blocks_get_here _ _ _ <| head_wp_add rfl rfl <|
              head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
              head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
                (sc_addr_add3 h.arena dst (BitVec.ofNat 32 new_sz)) hdst_arL_lt (rf2 hmL)
                fun m' hm' => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            dsimp only [Arg.val, vals]
            rw [show BitVec.ofNat 32 new_sz + 1 = BitVec.ofNat 32 (new_sz + 1) from
              (BitVec.ofNat_add new_sz 1).symm]
            refine hNext (new_sz + 1) m' ⟨Nat.add_le_add_right hnz_i 1, Nat.succ_le_of_lt hi_lt,
              arL.set (dst.toNat + 3 + new_sz) (vs.arena[src.toNat + 3 + i]'hs_orig_lt),
              sc_step_keep_rel hsro har_len hb.arena_len_le hds hi_lt hnz_i hrel
                (List.getElem?_eq_getElem hs_orig_lt) hlit_lt, ?_⟩
            have hm'' := rf2 hm'; simpa only [hnz_bv, hs_eq, Arg.val] using hm''
          · intro _ hKeep
            refine head_wp_zext rfl (by decide) <| sc_jnz_ult rfl rfl (fun _ => head_wp_jnz rfl
              (fun _ => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hKeep mL rfl))
                fun hnrsn => sc_ld32_u32 hfl_lt (rf3 hmL) <| head_wp_and rfl rfl <| sc_jnz_eq rfl
                  rfl (fun _ => head_wp_ret rfl ?_) (fun _ => head_wp_jump rfl rfl (hKeep mL rfl)))
              (fun _ => head_wp_jump rfl rfl (hKeep mL rfl)))
              (fun _ => head_wp_jump rfl rfl (hKeep mL rfl))
            exact sc_q_sat_early hctx (Or.inl (by
              rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
              exact bne_eq_false_iff_eq.mp hnrsn))
              (Nat.le_of_lt (Nat.lt_of_le_of_lt hnz_i hi_lt)) hrel (sc_pack4 hmL)
        · intro _ hElse
          have hlit_orig : vs.arena[src.toNat + 3 + i]?.getD 0#32 = lit := by
            rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some, ← hs_eq]
          refine head_wp_zext rfl (by decide) <| sc_jnz_ult rfl rfl (fun _ =>
            sc_ld32_u32 hlv_lt (rf4 hmL) <| sc_jnz_eq (va := vs.level[(lit >>> 1).toNat]'hlv_lt)
              (vb := 0#32) rfl rfl (fun hlvl0 => sc_ld8_u32 hval_lt (rf5 hmL) <|
                sc_sgn0_cmp (o := .ne) (fun hne => sc_ld8_u32 hval_lt (rf5 hmL) <|
                  sc_sgn0_cmp (o := .sgt) (fun hgt => head_wp_ret rfl ?_)
                    (fun hngt => head_wp_jump rfl rfl ?_))
                  (fun _ => head_wp_jump rfl rfl (hElse mL rfl)))
              (fun _ => head_wp_jump rfl rfl (hElse mL rfl)))
            (fun _ => head_wp_jump rfl rfl (hElse mL rfl))
          · exact sc_q_sat_early hctx (Or.inr ⟨i, hi_lt, by
              dsimp only; rw [hlit_orig, ← Common.bv32_shr1_toNat lit,
                List.getElem?_eq_getElem hlv_lt, List.getElem?_eq_getElem hval_lt,
                Option.getD_some, Option.getD_some, hlvl0]
              exact ⟨hv_lt, rfl, (sc_bv8_dom_gt0 hdom).mp (evalBits_sgt_eq _ _ ▸ hgt)⟩⟩)
              (Nat.le_of_lt (Nat.lt_of_le_of_lt hnz_i hi_lt)) hrel (sc_pack4 hmL)
          · have hval_ff : vs.values[lit.toNat]'hval_lt = 0xFF#8 := by
              rcases hdom with h0 | h1 | hff
              · exact absurd (h0 ▸ rfl) (bne_iff_ne.mp (evalBits_ne_bne _ _ ▸ hne))
              · have h := evalBits_sgt_eq _ _ ▸ hngt; rw [h1] at h; exact absurd h (by decide)
              · exact hff
            exact hNext new_sz mL ⟨Nat.le_succ_of_le hnz_i, Nat.succ_le_of_lt hi_lt, arL,
              sc_step_drop_rel hsro har_len hb.arena_len_le hi_lt hrel (by
                rw [hlit_orig, ← Common.bv32_shr1_toNat lit, List.getElem?_eq_getElem hlv_lt,
                  List.getElem?_eq_getElem hval_lt, Option.getD_some, Option.getD_some, hlvl0]
                exact ⟨hlit_cur, rfl, hval_ff⟩), hmL⟩
    · have hi_eq : i = old_sz.toNat := by
        rw [bv32_ofNat_toNat (Nat.lt_of_le_of_lt hi_le old_sz.isLt)] at hnlt
        exact Nat.le_antisymm hi_le (Nat.le_of_not_lt hnlt)
      subst hi_eq
      have hnz_eq : ∀ {k : Nat}, k < 2 ^ 32 → BitVec.ofNat 32 new_sz = BitVec.ofNat 32 k →
          new_sz = k := fun hk he => by
        have h1 := congrArg BitVec.toNat he
        rwa [bv32_ofNat_toNat (Nat.lt_of_le_of_lt hnz_i old_sz.isLt), bv32_ofNat_toNat hk] at h1
      have hcore_ar : SweepClauseCoreInv F0 F_cur dst.toNat h (vs.set .arena arL) :=
        sweepClauseCoreInv_set_arena hcore hdst_cap har_len hrel.1
          (fun k hk => hrel.2.1 k (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 3))))
      have hbt0_run : ∀ Js, (∀ mBt, (∃ hB vsB, ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL)
          R hp hB vsB mBt) → Js () mBt) → wp Γ Q X (scBt0Expr hp Js) mL := fun _ hJs =>
        sc_bt0_body_wp hBt hb (arrLensOk_set hlen .arena arL hrel.1) hcore_ar (sc_pack4 hmL) hJs
      refine sc_jnz_eq (va := BitVec.ofNat 32 new_sz) (vb := 0#32) rfl rfl
        (fun h0 => ?_) (fun hne0 => ?_)
      · have hnz0 := hnz_eq (by decide) h0; subst hnz0
        exact wp_join0 (fun mBt => ∃ hB vsB, ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp
          hB vsB mBt) (fun _ _ ⟨_, _, hok⟩ => wp_blocks_get_here _ _ _
            (head_wp_ret rfl (sc_unsat_of_bt0 hctx hrel hok))) hbt0_run
      · refine sc_jnz_eq (va := BitVec.ofNat 32 new_sz) (vb := 1#32) rfl rfl
          (fun h1 => ?_) (fun hne1 => ?_)
        · have hnz1 := hnz_eq (by decide) h1; subst hnz1
          have har_bd : dst.toNat + 3 < arL.length := hrel.1.symm ▸
            Nat.lt_of_lt_of_le (sc_add3_lt hds hnz_i) (Nat.le_trans hsro hb.arena_len_le)
          exact sc_ld32_add_k (c := 3)
            (Nat.lt_trans (Nat.add_lt_add_right hdst_lt29 3) (by decide)) har_bd (rf2 hmL) <|
            wp_join0 (fun mBt => ∃ hB vsB, ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp
              hB vsB mBt) (fun _ _ ⟨_, _, hok⟩ => wp_blocks_get_here _ _ _
                (sc_unit_after_bt_wp hAssign hctx hnz_i hrel har_bd hok)) hbt0_run
        · refine sc_jnz_eq (va := BitVec.ofNat 32 new_sz) (vb := 2#32) rfl rfl
            (fun h2 => ?_) (fun hne2 => ?_)
          · have hnz2 := hnz_eq (by decide) h2; subst hnz2
            obtain ⟨har_bd0, har_bd1, hlen0, hl0_lt, hl1_lt, hout0, hent01, hcoreBin, hbin_ok⟩ :=
              sc_bin_prepare_and_ok hctx hnz_i hrel
            let l0 := arL[dst.toNat + 3]?.getD 0#32; let l1 := arL[dst.toNat + 4]?.getD 0#32
            have hl0_eq : l0 = arL[dst.toNat + 3]'har_bd0 :=
              by dsimp only [l0]; rw [List.getElem?_eq_getElem har_bd0, Option.getD_some]
            have hl1_eq : l1 = arL[dst.toNat + 4]'har_bd1 :=
              by dsimp only [l1]; rw [List.getElem?_eq_getElem har_bd1, Option.getD_some]
            let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
            let vs0 := (vs.set .arena arL).set .reason rsnsBin
            refine sc_ld2_bin
              (Nat.lt_trans (Nat.add_lt_add_right hdst_lt29 3) (by decide))
              (Nat.lt_trans (Nat.add_lt_add_right hdst_lt29 4) (by decide))
              har_bd0 har_bd1 (rf2 hmL) rfl <|
              wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs0 ⋆ R) mR) ?_ ?_
            · intro _ mR hmR
              refine wp_blocks_get_here _ _ _ ?_; rw [← hl0_eq, ← hl1_eq]
              exact sc_bin_branch_wp hBt hPush hPop hctx vs0 hlen0
                (fun _ ha => sc_us ha rfl <| sc_us ha rfl rfl)
                hout0 rfl ⟨rfl, rfl⟩ hcoreBin l0 l1 hl0_lt hl1_lt hent01 hbin_ok hmR
            · intro Js hJs
              refine head_wp_jnz rfl (fun hrsn_t => ?_) (fun hrsn_f => ?_)
              · rw [← hl0_eq, ← hl1_eq]
                exact sc_bin_rsn_wp hb hlen hl0_lt hl1_lt (by
                  rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
                  exact bne_iff_ne.mp hrsn_t) (sc_pack4 hmL) hJs
              · have hbin_eq : rsnsBin = vs.reason := by
                  dsimp only [rsnsBin, scBinRsn]; rw [ite_eq_left (by
                    rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
                    exact bne_eq_false_iff_eq.mp hrsn_f)]
                exact head_wp_jump rfl rfl
                  (hJs mL (by dsimp only [vs0]; rw [hbin_eq]; exact sc_pack4 hmL))
          · have hnz3 : 3 ≤ new_sz := match new_sz, hne0, hne1, hne2 with
              | 0, h, _, _ => absurd rfl h | 1, _, h, _ => absurd rfl h
              | 2, _, _, h => absurd rfl h | n + 3, _, _, _ => Nat.le_add_left 3 n
            exact head_wp_zext rfl (by decide) <|
              head_wp_ret rfl (sc_q_keep hctx hnz3 hnz_i hrel (sc_pack4 hmL))

end LeanQbe.T.Examples.Kissat.Proofs.Collect
