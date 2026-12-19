/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-! # Soundness Proof of `kissat_vivify_simplify` (`Proofs.Vivify.kissat_vivify_simplify`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Kit -/

private theorem vs_eq_of_le_nlt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem vs_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem vs_add_lt_of_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem vs_ne_add_pos {a k : Nat} (hk : 0 < k) : a + k ≠ a :=
  Nat.ne_of_gt (Nat.lt_add_of_pos_right hk)
private theorem vs_add_ne_add {a b c : Nat} (h : b ≠ c) : a + b ≠ a + c :=
  fun e => h (Nat.add_left_cancel e)
private theorem vs_lt_sub1 {a b c : Nat} (hb : 0 < b) (h : a + b ≤ c) : a + b - 1 < c :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hb (Nat.le_add_left b a)) (by decide)) h
private theorem vs_lt_add3_sub1 {c j n old : Nat} (hj : j < n) (hn : n < old) :
    c + 3 + j < c + 3 + old - 1 := by
  have h1 : j + 1 < old := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hn
  exact Nat.lt_sub_of_add_lt (Nat.add_assoc (c + 3) j 1 ▸ Nat.add_lt_add_left h1 (c + 3))
private theorem vs_c2_lt_c3_sub1 {c old : Nat} (ho : 1 ≤ old) : c + 2 < c + 3 + old - 1 :=
  Nat.lt_sub_of_add_lt (Nat.add_assoc c 2 1 ▸
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 1))
      (Nat.add_le_add_left ho (c + 3)))
private theorem vs_ge3_of_ne012 {n : Nat} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) : 3 ≤ n := by
  cases n with
  | zero => exact False.elim (h0 rfl)
  | succ k =>
    cases k with
    | zero => exact False.elim (h1 rfl)
    | succ m =>
      cases m with
      | zero => exact False.elim (h2 rfl)
      | succ p => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p)))
private theorem vs_lt_u32_of_2d {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem vs_succ_lt_u32 {a b : Nat} (h1 : a < b) (h2 : b < 2 * dimacsBound) :
    a + 1 < 2 ^ 32 :=
  Nat.lt_trans (Nat.succ_lt_succ h1) (Nat.lt_trans (Nat.succ_lt_succ h2) (by decide))
private theorem vs_add1_32 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat hx
private theorem vs_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem vs_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl
private theorem vs_addr_ck (base : BitVec 64) (c : BitVec 32) (k : Nat) :
    base + (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + k)) := by
  congr 1
  change (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 = BitVec.ofNat 64 (4 * (c.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, vs_ofNat64_sw32, BitVec.mul_comm]
private theorem vs_addr_c3i (base : BitVec 64) (c i : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + i.toNat)) := by
  congr 1
  change (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (c.toNat + 3 + i.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, vs_ofNat64_sw32, vs_ofNat64_sw32,
    BitVec.mul_comm]
private theorem vs_addr_c3sub1 (base : BitVec 64) (c s : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + s.setWidth 64 - 1#64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + s.toNat - 1)) := by
  have h1 : 1 ≤ c.toNat + 3 + s.toNat :=
    Nat.le_trans (by decide : 1 ≤ 3)
      (Nat.le_trans (Nat.le_add_left 3 c.toNat) (Nat.le_add_right _ _))
  congr 1
  have hsub : c.setWidth 64 + 3#64 + s.setWidth 64 - 1#64 =
      BitVec.ofNat 64 (c.toNat + 3 + s.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : c.toNat + 3 + s.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right c.isLt 3) s.isLt) (by decide)
    have hsum : (c.setWidth 64 + 3#64 + s.setWidth 64).toNat = c.toNat + 3 + s.toNat := by
      have h3 : (c.setWidth 64 + 3#64).toNat = c.toNat + 3 := by
        rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat,
          show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right c.isLt 3) (by decide))]
      rw [BitVec.toNat_add, h3, Common.bv32_setWidth64_toNat, Nat.mod_eq_of_lt hlt]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hsum.symm ▸ h1)), hsum,
      show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt)]
  change (c.setWidth 64 + 3#64 + s.setWidth 64 - 1#64) * 4#64 =
    BitVec.ofNat 64 (4 * (c.toNat + 3 + s.toNat - 1))
  rw [hsub, BitVec.ofNat_mul, BitVec.mul_comm]
private theorem vs_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, vs_ofNat64_sw32]
private theorem vs_addr_u8_shl1 (base : BitVec 64) (v : BitVec 32) :
    base + (v.setWidth 64 <<< (1 : Nat)) = base + BitVec.ofNat 64 (i8.bytes * (2 * v.toNat)) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul]
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 * v.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left v.isLt (by decide)) (by decide)
  rw [BitVec.toNat_shiftLeft, Common.bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mul_comm, Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
private theorem vs_bv8_ne0_of_sext32_ne {b : BitVec 8} (h : BitVec.signExtend 32 b ≠ 0#32) :
    b ≠ 0#8 := fun hb => h (by subst hb; rfl)

section SepKit
variable {A B C D E F : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem sep5_1 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m :=
  sep_f1 (sep_f1 (sep_f1 h))
private theorem sep5_1u (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m :=
  sep_u1 (sep_u1 (sep_u1 h))
private theorem sep5_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m :=
  sep_f2 (sep_f1 (sep_f1 h))
private theorem sep5_2u (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m :=
  sep_u1 (sep_u1 (sep_u2 h))
private theorem sep5_3 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (C ⋆ ((A ⋆ B) ⋆ (D ⋆ E))) m :=
  sep_f2 (sep_f1 h)
private theorem sep6_1 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m :=
  sep_f1 (sep_f1 (sep_f1 (sep_f1 h)))
private theorem sep6_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m :=
  sep_f2 (sep_f1 (sep_f1 (sep_f1 h)))
private theorem sep6_34 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) :
    (C ⋆ D ⋆ ((A ⋆ B) ⋆ (E ⋆ F))) m := by
  rw [sep_assoc (p := A ⋆ B ⋆ C ⋆ D), sep_assoc (p := A ⋆ B ⋆ C), sep_assoc (p := A ⋆ B)] at h
  rw [← sep_assoc (p := C), sep_comm (A ⋆ B), sep_assoc, sep_comm (E ⋆ F)] at h; exact h
private theorem sep6_34u (h : (C ⋆ D ⋆ ((A ⋆ B) ⋆ (E ⋆ F))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m := by
  rw [← sep_assoc (p := C ⋆ D), sep_comm (C ⋆ D), sep_assoc (p := A ⋆ B)] at h
  rw [← sep_assoc (p := A ⋆ B) (q := C ⋆ D), ← sep_assoc (p := A ⋆ B) (q := C), ← sep_assoc] at h
  exact h
private theorem sep5_carve4 (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E) ⋆ F) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m :=
  sep_mono (fun _ => sep_u1) h
private theorem sep5_merge4 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E) ⋆ F) m :=
  sep_mono (fun _ => sep_f1) h
end SepKit

private def vsLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .load i64 (.var p.fst) k
private def vsStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.fst) k
private def vsLd32 (p : BitVec 64) (idx : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vsSt32 (p : BitVec 64) (idx : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .store (t := i32) v (.var pa.fst) k
private def vsLd32Ck (p : BitVec 64) (c : BitVec 32) (off : Nat)
    (k : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm (BitVec.ofNat 64 off), ())) fun p2 =>
  .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p, .var p3.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vsSt32Ck (p : BitVec 64) (c : BitVec 32) (off : Nat) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm (BitVec.ofNat 64 off), ())) fun p2 =>
  .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p, .var p3.fst, ())) fun pa => .store (t := i32) v (.var pa.fst) k
private def vsLd32C3i (p : BitVec 64) (c i : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm 3, ())) fun p2 =>
  .let_ (Op.mk (.zext 32 64) (.var i, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.fst, .var p3.fst, ())) fun p4 =>
  .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4, ())) fun p5 =>
  .let_ (Op.mk (.add i64) (.var p, .var p5.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vsSt32C3i (p : BitVec 64) (c i : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm 3, ())) fun p2 =>
  .let_ (Op.mk (.zext 32 64) (.var i, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.fst, .var p3.fst, ())) fun p4 =>
  .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4, ())) fun p5 =>
  .let_ (Op.mk (.add i64) (.var p, .var p5.fst, ())) fun pa => .store (t := i32) v (.var pa.fst) k
private def vsSt32C3Sub1 (p : BitVec 64) (c s : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm 3, ())) fun p2 =>
  .let_ (Op.mk (.zext 32 64) (.var s, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.fst, .var p3.fst, ())) fun p4 =>
  .let_ (Op.mk (.sub i64) (.var p4.fst, .imm 1, ())) fun p5 =>
  .let_ (Op.mk (.mul i64) (.var p5.fst, .imm 4, ())) fun p6 =>
  .let_ (Op.mk (.add i64) (.var p, .var p6.fst, ())) fun pa => .store (t := i32) v (.var pa.fst) k
private def vsLd8 (p : BitVec 64) (idx : BitVec 32) (k : Val i8 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.fst, ())) fun pa => .load i8 (.var pa.fst) k
private def vsCmpJnz {n : Nat} (op : CmpOp) (a b : Arg Val (.bits n))
    (e1 e2 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.fst) e1 e2
private def vsSgn0Jnz (op : CmpOp) (x : BitVec 8) (e1 e2 : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
  .let_ (Op.mk (.sext 8 32) (.var x, ())) fun b =>
  .let_ (Op.mk (.sext 8 32) (.var a.fst, ())) fun c => vsCmpJnz op (.var b.fst) (.var c.fst) e1 e2

section StepKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}

private theorem vs_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (vsLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem vs_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (vsStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem vs_add_garb_wp {h : FullHdr} {hp : BitVec 64} {old_sz_bv : BitVec 32}
    {k : Expr Val Cont [i64]} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_arena_garbage
      (h.arena_garbage + 3#64 + old_sz_bv.setWidth 64)).At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (vsLdHdr hp 472 fun ld =>
      .let_ (Op.mk (.add i64) (.var ld, .imm 3, ())) fun p1 =>
      .let_ (Op.mk (.zext 32 64) (.var old_sz_bv, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
      vsStHdr hp 472 (.var p3.fst) k) m :=
  vs_ld_hdr (by decide) (FullHdr.slice_arena_garbage h) hm <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    vs_st_hdr (by decide) (FullHdr.slice_arena_garbage h) (FullHdr.set_arena_garbage_toBytes h _)
      hm hk

private theorem vs_ld32 {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (vsLd32 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (vs_addr_u32 p idx) hlt hm hk
private theorem vs_st32 {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {v : Arg Val i32} {k : Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) p (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (vsSt32 p idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (vs_addr_u32 p idx) hlt hm hk
private theorem vs_ld32_ck {p : BitVec 64} {xs : List (BitVec 32)} {c : BitVec 32} {off : Nat}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : c.toNat + off < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[c.toNat + off]'hlt)) m) :
    wp Γ Q X (vsLd32Ck p c off k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (vs_addr_ck p c off) hlt hm hk
private theorem vs_st32_ck {p : BitVec 64} {xs : List (BitVec 32)} {c : BitVec 32} {off : Nat}
    {v : Arg Val i32} {k : Expr Val Cont [i64]} (hlt : c.toNat + off < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) p (xs.set (c.toNat + off) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (vsSt32Ck p c off v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide) (vs_addr_ck p c off) hlt hm hk
private theorem vs_ld32_c3i {p : BitVec 64} {xs : List (BitVec 32)} {c i : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : c.toNat + 3 + i.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[c.toNat + 3 + i.toNat]'hlt)) m) :
    wp Γ Q X (vsLd32C3i p c i k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (vs_addr_c3i p c i) hlt hm hk
private theorem vs_st32_c3i {p : BitVec 64} {xs : List (BitVec 32)} {c i : BitVec 32}
    {v : Arg Val i32} {k : Expr Val Cont [i64]} (hlt : c.toNat + 3 + i.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) p (xs.set (c.toNat + 3 + i.toNat) v.val) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (vsSt32C3i p c i v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (vs_addr_c3i p c i) hlt hm hk
private theorem vs_st32_c3sub1 {p : BitVec 64} {xs : List (BitVec 32)} {c s : BitVec 32}
    {v : Arg Val i32} {k : Expr Val Cont [i64]} (hlt : c.toNat + 3 + s.toNat - 1 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) p (xs.set (c.toNat + 3 + s.toNat - 1) v.val) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (vsSt32C3Sub1 p c s v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_sub rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (vs_addr_c3sub1 p c s) hlt hm hk
private theorem vs_ld8 {p : BitVec 64} {xs : List (BitVec 8)} {idx : BitVec 32}
    {k : Val i8 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (vsLd8 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (vs_addr_u8 p idx) hlt hm hk

private theorem vs_jnz_ult {va vb : BitVec n}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (vsCmpJnz .ult (.var va) (.var vb) e₁ e₂) m :=
  head_wp_cmp_ult (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem vs_jnz_uge {va vb : BitVec n}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : ¬ vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (vsCmpJnz .uge (.var va) (.var vb) e₁ e₂) m :=
  head_wp_cmp_uge (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem vs_jnz_eq {va vb : BitVec n}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (vsCmpJnz .eq (.var va) (.var vb) e₁ e₂) m :=
  head_wp_cmp_eq (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem vs_jnz_eq_imm {va vb : BitVec n}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (vsCmpJnz .eq (.var va) (.imm vb) e₁ e₂) m :=
  head_wp_cmp_eq (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem vs_jnz_ne_imm {va vb : BitVec n}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (vsCmpJnz .ne (.var va) (.imm vb) e₁ e₂) m :=
  head_wp_cmp_ne (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem vs_sgn0 {op : CmpOp} {x : BitVec 8}
    (hk : wp Γ Q X (vsCmpJnz op (.var (x.signExtend 32)) (.var 0#32) e₁ e₂) m) :
    wp Γ Q X (vsSgn0Jnz op x e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| hk
private theorem vs_sgn0_sgt {x : BitVec 8}
    (hT : (0#32).slt (x.signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : (0#32).slt (x.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (vsSgn0Jnz .sgt x e₁ e₂) m :=
  vs_sgn0 <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl hT hF
private theorem vs_sgn0_eq {x : BitVec 8}
    (hT : x.signExtend 32 = 0#32 → wp Γ Q X e₁ m)
    (hF : x.signExtend 32 ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (vsSgn0Jnz .eq x e₁ e₂) m :=
  vs_sgn0 <| vs_jnz_eq hT hF
end StepKit

private theorem vs_arrSet_rem_set_arena (h h' : FullHdr) (hc : h.CfgEq h') (vs : ArrVals)
    (ar : List (BitVec 32)) :
    ArrSet h vivSimpRemArrs vs = ArrSet h' vivSimpRemArrs (vs.set .arena ar) := by
  rw [ArrSet.congr_hdr hc]
  exact ArrSet.congr_vals fun a ha =>
    (ArrVals.get_set_ne vs (show a ≠ .arena from fun h => absurd (h ▸ ha) (by decide)) ar).symm

private theorem vs_get_set_arena_out {vs : ArrVals} {a : ArrayFieldTag}
    (ha : a ∉ vivSimplifyArrs) (ar : List (BitVec 32)) :
    (vs.set .arena ar).get a = vs.get a :=
  arrVals_get_set_ne_of_not_mem_get (b := .arena) ha (by decide) ar

private theorem vs_simp_rem_carve (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSimpRemArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ ArrSet h vivSimpRemArrs.tail vs) := rfl

private theorem vs_simp_upd_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {fl1 : List (BitVec 32)}
    (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0) (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hfl1 : fl1.length = vs0.flags.length) :
    let vs2 : ArrVals := vs0.set .flags fl1
    ArrLensOk h0 vivSimplifyArrs vs2 ∧ CoreWitnessInv F0 F_cur h0 vs2 ∧
    (∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a) ∧
    ArrSet h0 vivSimpRemArrs vs2 =
      (array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs0) := by
  intro vs2
  exact ⟨arrLensOk_set hlen0 .flags fl1 (hfl1.trans (hlen0 .flags (by decide))),
    { hcw0 with }, fun a ha => arrVals_get_set_ne_of_not_mem_get (b := .flags) ha (by decide) fl1,
    rfl⟩

/-! ## 1. Shrink Phase (`nsz ≥ 3`) -/

private theorem viv_simplify_shrink_fin
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv nsz nh0 nhdr : BitVec 32} {hp : BitVec 64}
    {arL ar_in ar_shrk ar_fin : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]}
    {m3 : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = h0.oom)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hcref2_lt : cref.toNat + 2 < vs2.arena.length)
    (hhdr0 : hdr0 = arenaHdr vs2.arena cref.toNat)
    (hold_bv : old_sz_bv = vs2.arena[cref.toNat + 2]'hcref2_lt)
    (hold_bd : cref.toNat + 3 + old_sz_bv.toNat ≤ h2.arena_len.toNat)
    (har2_bd : h2.arena_len.toNat ≤ vs2.arena.length)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < old_sz_bv.toNat)
    (har_in_eq : ar_in = (arL.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32)
    (harL_len : arL.length = vs2.arena.length)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[j]?)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (hkept_len : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).length = nsz.toNat)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat,
      l.toNat < 2 * h2.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)))
    (h_nodup : (List.map (· / 2)
      ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)).Nodup)
    (hnh0 : nh0 = if hdr0 &&& 4194304#32 ≠ 0#32 then
      (if (hdr0 &&& 524287#32) ≥ nsz then
        (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32)
      else hdr0) else hdr0)
    (hnhdr : nhdr = (if hdr0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0))
    (har_s : ar_shrk = (if hdr0 &&& 8388608#32 = 0#32
      then ar_in.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else ar_in))
    (har_s_len : ar_shrk.length = vs2.arena.length)
    (har_fin : ar_fin = ar_shrk.set cref.toNat nhdr)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm3 : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_fin ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m3) :
    Q (0#64, ()) m3 := by
  have hsz_a2 : arenaClauseSize vs2.arena cref.toNat = old_sz_bv.toNat := by
    unfold arenaClauseSize; rw [hold_bv, List.getElem?_eq_getElem hcref2_lt, Option.getD_some]
  have hold_pos : 1 ≤ old_sz_bv.toNat :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (by decide) hnsz3) hnsz_lt)
  have harf_eq : ar_fin =
      (if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
       then ((arL.set (cref.toNat + 2) (BitVec.ofNat 32 nsz.toNat)).set
         (cref.toNat + 1) 2#32).set
         (cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat - 1) 4294967295#32
       else (arL.set (cref.toNat + 2) (BitVec.ofNat 32 nsz.toNat)).set
         (cref.toNat + 1) 2#32).set cref.toNat nhdr := by
    have hbv : BitVec.ofNat 32 nsz.toNat = nsz := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nsz.isLt])
    rw [har_fin, har_s, har_in_eq, hbv, hsz_a2, ← hhdr0]
  have hbits := viv_bv32_glue_shrk_bits hdr0 nsz
  have hne20 : cref.toNat ≠ cref.toNat + 2 := (vs_ne_add_pos (by decide)).symm
  have hne21 : cref.toNat + 1 ≠ cref.toNat + 2 := vs_add_ne_add (by decide)
  have hne2s : cref.toNat + 3 + old_sz_bv.toNat - 1 ≠ cref.toNat + 2 :=
    Nat.ne_of_gt (vs_c2_lt_c3_sub1 hold_pos)
  have hlits_eq : arenaClauseLits ar_fin cref.toNat =
      (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat := by
    have hsz_f : arenaClauseSize ar_fin cref.toNat = nsz.toNat := by
      unfold arenaClauseSize
      rw [harf_eq, hsz_a2, List.getElem?_set_ne hne20]
      by_cases hsh : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
      · simp only [hsh, ↓reduceIte]
        rw [List.getElem?_set_ne hne2s, List.getElem?_set_ne hne21,
          List.getElem?_set_self (harL_len.symm ▸ hcref2_lt), Option.getD_some,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt nsz.isLt]
      · simp only [hsh, ↓reduceIte]
        rw [List.getElem?_set_ne hne21,
          List.getElem?_set_self (harL_len.symm ▸ hcref2_lt), Option.getD_some,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt nsz.isLt]
    have hbd_f : cref.toNat + 3 + nsz.toNat ≤ ar_fin.length := by
      rw [har_fin, List.length_set, har_s_len]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _)
        (Nat.le_trans hold_bd har2_bd)
    rw [viv_slice_eq_range_map hsz_f hbd_f]
    congr 1
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hkept_len]) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    have hne_j0 : cref.toNat ≠ cref.toNat + 3 + j :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
        (Nat.le_add_right _ _))
    have hne_j1 : cref.toNat + 1 ≠ cref.toNat + 3 + j :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _)
        (Nat.le_add_right _ _))
    have hne_j2 : cref.toNat + 2 ≠ cref.toNat + 3 + j :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
        (Nat.le_add_right _ _))
    have hne_js : cref.toNat + 3 + old_sz_bv.toNat - 1 ≠ cref.toNat + 3 + j :=
      Nat.ne_of_gt (vs_lt_add3_sub1 hj hnsz_lt)
    have harf_j : ar_fin[cref.toNat + 3 + j]? = arL[cref.toNat + 3 + j]? := by
      rw [harf_eq, hsz_a2, List.getElem?_set_ne hne_j0]
      by_cases hsh : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
      · simp only [hsh, ↓reduceIte]
        rw [List.getElem?_set_ne hne_js, List.getElem?_set_ne hne_j1, List.getElem?_set_ne hne_j2]
      · simp only [hsh, ↓reduceIte]
        rw [List.getElem?_set_ne hne_j1, List.getElem?_set_ne hne_j2]
    rw [harf_j, hin j hj, List.getElem?_eq_getElem (hkept_len.symm ▸ hj), Option.getD_some]
  have hlits_lt_f : ∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h2.cur_vars.toNat := by
    rw [hlits_eq]; intro l hl; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl; exact hlits_lt x hx
  have hnh0_ite : nh0 =
      (if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ nsz then
        (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) := by
    rw [hnh0]
    by_cases h1 : hdr0 &&& 4194304#32 ≠ 0#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2c : (hdr0 &&& 524287#32) ≥ nsz
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2c),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2c⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2c),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h2c h.2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 h.1)]
  have hnh1_eq : nhdr = (let nh0' := if hdr0 &&& 4194304#32 ≠ 0#32 ∧
        hdr0 &&& 524287#32 ≥ nsz then
      (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0;
      if nh0' &&& 8388608#32 = 0#32 then nh0' ||| 8388608#32 else nh0') := by
    by_cases h8 : hdr0 &&& 8388608#32 = 0#32
    · rw [hnhdr, hnh0_ite]; simp only [h8, hbits.2.2.2.2.2.mpr h8, ↓reduceIte]
    · rw [hnhdr, hnh0_ite]
      simp only [h8, show ¬ ((if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ nsz then
        (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) &&& 8388608#32 = 0#32)
        from fun h => h8 (hbits.2.2.2.2.2.mp h), ↓reduceIte]
  have hscw := viv_simplify_shrink_cw hb2 hlen2 hcw2
    (by rw [har2, hal2]; exact hnd0) hl2 hdm2 href2 hgarb2 hnsz3
    (hsz_a2.symm ▸ hnsz_lt) harL_len hout
    harf_eq
    (by rw [hnh1_eq, ← hhdr0]
        exact ⟨hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1⟩)
    hlits_lt_f (hlits_eq.symm ▸ h_nodup) (hlits_eq.symm ▸ h_ent)
  let vs_f := vs2.set .arena ar_fin
  have hm_f : (Eq (h2.At hp) ⋆ ArrSet h2 vivSimplifyArrs vs_f ⋆ R) m3 :=
    viv_simplify_merge_of_carved (vs_arrSet_rem_set_arena h2 h2 rfl vs2 ar_fin ▸ hm3)
  exact viv_simplify_shrink_post (r := 0#64) hb2 hscw.1 hscw.2.1 hscw.2.2.1 hcfg02
    rfl hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 htl2 hmcl2 hext2
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => hoom2)
    (fun h2c => False.elim (by cases h2c)) hbin2
    (by rw [hscw.2.2.2.1, har2, hal2]) hun2
    (fun a ha => vs_get_set_arena_out ha ar_fin)
    hgu2 (Or.inl rfl) (fun _ => ⟨hscw.2.2.2.2.1, hscw.2.2.2.2.2⟩) hQ hm_f

private theorem viv_simplify_shrink_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv nsz : BitVec 32} {hp ar_ptr : BitVec 64}
    {arL ar_in : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_in : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = h0.oom)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hcref_lt : cref.toNat < vs2.arena.length) (hcref2_lt : cref.toNat + 2 < vs2.arena.length)
    (hhdr0 : hdr0 = arenaHdr vs2.arena cref.toNat)
    (hold_bv : old_sz_bv = vs2.arena[cref.toNat + 2]'hcref2_lt)
    (hold_bd : cref.toNat + 3 + old_sz_bv.toNat ≤ h2.arena_len.toNat)
    (har2_bd : h2.arena_len.toNat ≤ vs2.arena.length)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < old_sz_bv.toNat)
    (har_in_len : ar_in.length = vs2.arena.length)
    (har_in_eq : ar_in = (arL.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32)
    (harL_len : arL.length = vs2.arena.length)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat)[j]?)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (hkept_len : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).length = nsz.toNat)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat,
      l.toNat < 2 * h2.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)))
    (h_nodup : (List.map (· / 2)
      ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz_bv.toNat).map BitVec.toNat)).Nodup)
    (har_ptr : h2.arena = ar_ptr)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm_in : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_in ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m_in) :
    wp Γ Q X
      (.group (sig := [[i32]])
        (fun _ => .cons (fun p =>
          .group (sig := [[i32]])
            (fun _ => .cons (fun p => vsSt32 ar_ptr cref (.var p.fst) (.ret (.imm 0, ()))) .nil)
            fun Js =>
            .let_ (Op.mk (.and i32) (.var p.fst, .imm 8388608, ())) fun p1 =>
            vsCmpJnz .eq (.var p1.fst) (.imm 0)
              (vsSt32C3Sub1 ar_ptr cref old_sz_bv (.imm 4294967295)
                (.let_ (Op.mk (.or i32) (.var p.fst, .imm 8388608, ())) fun p2 =>
                  .jump Js.fst (.var p2.fst, ())))
              (.jump Js.fst (.var p.fst, ()))) .nil)
        fun Js =>
        .let_ (Op.mk (.and i32) (.var hdr0, .imm 4194304, ())) fun p =>
        vsCmpJnz .ne (.var p.fst) (.imm 0)
          (.let_ (Op.mk (.and i32) (.var hdr0, .imm 524287, ())) fun p =>
           .group (sig := [[i32]])
             (fun _ => .cons (fun p => .jump Js.fst (.var p.fst, ())) .nil) fun Js2 =>
           vsCmpJnz .uge (.var p.fst) (.var nsz)
             (.let_ (Op.mk (.not i32) (.imm 524287, ())) fun pm =>
              .let_ (Op.mk (.and i32) (.var hdr0, .var pm.fst, ())) fun pa =>
              .let_ (Op.mk (.sub i32) (.var nsz, .imm 1, ())) fun ps =>
              .let_ (Op.mk (.and i32) (.var ps.fst, .imm 524287, ())) fun pg =>
              .let_ (Op.mk (.or i32) (.var pa.fst, .var pg.fst, ())) fun pn =>
              .jump Js2.fst (.var pn.fst, ()))
             (.jump Js2.fst (.var hdr0, ())))
          (.jump Js.fst (.var hdr0, ()))) m_in := by
  rw [← har_ptr]
  let nh0_ref := if hdr0 &&& 4194304#32 ≠ 0#32 then
    (if (hdr0 &&& 524287#32) ≥ nsz then
      (hdr0 &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32) else hdr0) else hdr0
  refine wp_join_group (ts := [i32]) (fun (nh0, ()) m1 => m1 = m_in ∧ nh0 = nh0_ref) ?_ ?_
  · intro _ (nh0, ()) m1 ⟨hm1, hnh0⟩
    subst hm1; rw [Blocks.get_here]; dsimp only
    have hshrk_len : cref.toNat + 3 + old_sz_bv.toNat - 1 < ar_in.length := by
      rw [har_in_len]
      exact vs_lt_sub1 (Nat.lt_of_le_of_lt (Nat.le_trans (by decide) hnsz3) hnsz_lt)
        (Nat.le_trans hold_bd har2_bd)
    refine wp_join_group (ts := [i32]) (fun (nhdr, ()) m2 => ∃ ar_shrk,
      nhdr = (if hdr0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0) ∧
      ar_shrk = (if hdr0 &&& 8388608#32 = 0#32
        then ar_in.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else ar_in) ∧
      ar_shrk.length = vs2.arena.length ∧
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_shrk ⋆
        array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m2) ?_ ?_
    · intro _ (nhdr, ()) m2 ⟨ar_shrk, hnhdr, har_s, har_s_len, hm2⟩
      rw [Blocks.get_here]; dsimp only
      exact vs_st32 (har_s_len.symm ▸ hcref_lt) (sep5_2 hm2) fun m3 hm3 =>
        head_wp_ret rfl <| viv_simplify_shrink_fin hb2 hlen2 hcw2 hnd0 hcfg02 hl2 hdm2 hcv2 hal2
          hfr2 hpr2 hfl2 htl2 hmcl2 hext2 hoom2 hbin2 har2 hun2 hgu2 href2 hgarb2 hcref2_lt hhdr0
          hold_bv hold_bd har2_bd hnsz3 hnsz_lt har_in_eq harL_len hin hout hkept_len hlits_lt
          h_ent h_nodup hnh0 hnhdr har_s har_s_len rfl hQ (sep5_2u hm3)
    · intro Js2 hJs2; dsimp only
      have hsw : hdr0 &&& 8388608#32 = 0#32 ↔ nh0 &&& 8388608#32 = 0#32 := by
        rw [hnh0]; dsimp only [nh0_ref]
        by_cases h1 : hdr0 &&& 4194304#32 ≠ 0#32
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
          by_cases h2c : (hdr0 &&& 524287#32) ≥ nsz
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h2c)]
            simp only [BitVec.and_or_distrib_right, BitVec.and_assoc,
              show (524287#32 &&& 8388608#32) = 0#32 from rfl,
              show (~~~524287#32 &&& 8388608#32) = 8388608#32 from rfl,
              BitVec.and_zero, BitVec.or_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2c)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      refine head_wp_and rfl rfl <| vs_jnz_eq_imm (fun h8_0 => ?_) (fun h8_1 => ?_)
      · refine vs_st32_c3sub1 hshrk_len (sep5_2 hm_in) fun m2 hm2 =>
          head_wp_or rfl rfl <| head_wp_jump rfl rfl <| hJs2 _ m2 ?_
        have h0_eq : hdr0 &&& 8388608#32 = 0#32 := hsw.mpr h8_0
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0_eq), ite_eq_left_of_eq_true _ _ (eq_true h0_eq)]
        exact ⟨_, rfl, rfl, (List.length_set ..).trans har_in_len, sep5_2u hm2⟩
      · refine head_wp_jump rfl rfl <| hJs2 _ m1 ?_
        have h1_eq : hdr0 &&& 8388608#32 ≠ 0#32 := fun h => h8_1 (hsw.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1_eq),
          ite_eq_right_of_eq_false _ _ (eq_false h1_eq)]
        exact ⟨ar_in, rfl, rfl, har_in_len, hm_in⟩
  · intro Js hJs; dsimp only
    refine head_wp_and rfl rfl <| vs_jnz_ne_imm (fun hred => ?_) (fun hnred => ?_)
    · have hred' : hdr0 &&& 4194304#32 ≠ 0#32 := hred
      refine head_wp_and rfl rfl <| wp_join_group (ts := [i32])
        (fun (nh0, ()) m1 => m1 = m_in ∧ nh0 = nh0_ref) ?_ ?_
      · intro _ (nh0, ()) m1 ⟨hm1, hnh0⟩
        subst hm1; rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs _ m1 ⟨rfl, hnh0⟩)
      · intro Js2 hJs2; dsimp only
        refine vs_jnz_uge (fun hge => ?_) (fun hnge => ?_)
        · dsimp only [Arg.val, Prod.fst] at hge
          refine head_wp_not_bits rfl <| head_wp_and rfl rfl <| head_wp_sub rfl rfl <|
            head_wp_and rfl rfl <| head_wp_or rfl rfl <|
            head_wp_jump rfl rfl (hJs2 _ m_in ⟨rfl, ?_⟩)
          dsimp only [nh0_ref, Arg.val, Prod.fst]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hred'),
            ite_eq_left_of_eq_true _ _ (eq_true (show (hdr0 &&& 524287#32) ≥ nsz from hge))]; rfl
        · dsimp only [Arg.val, Prod.fst] at hnge
          refine head_wp_jump rfl rfl (hJs2 _ m_in ⟨rfl, ?_⟩)
          dsimp only [nh0_ref, Arg.val, Prod.fst]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hred'),
            ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (hdr0 &&& 524287#32) ≥ nsz from hnge))]
    · dsimp only [Arg.val, Prod.fst] at hnred
      refine head_wp_jump rfl rfl (hJs _ m_in ⟨rfl, ?_⟩)
      dsimp only [nh0_ref, Arg.val, Prod.fst]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h hnred)]

/-! ## 2. Compaction Loop Step (`loop2`) & Small-Clause Helpers -/

private theorem viv_simplify_loop2_step_wp {Γ : Env}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref i2 nsz : BitVec 32} {hp ar_ptr val_ptr : BitVec 64} {old_sz : Nat}
    {arL : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {J2 : Cont [i32, i32]}
    (hb0 : DenseHdrBounds h0)
    (hval0_len : vs0.values.length = 2 * h0.max_vars.toNat)
    (hlits_lt : ∀ j < old_sz,
      (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hbd_max : cref.toNat + 3 + old_sz < 2 * dimacsBound)
    (hi2_lt : i2.toNat < old_sz) (hval2 : vs2.values = vs0.values)
    (har2 : vs2.arena = vs0.arena)
    (hnsz_len : nsz.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat).length)
    (harL_len : arL.length = vs2.arena.length)
    (har_i2_len : cref.toNat + 3 + i2.toNat < arL.length)
    (hin : ∀ j < nsz.toNat,
      arL[cref.toNat + 3 + j]? = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat)[j]?)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (har_ptr : h2.arena = ar_ptr) (hval_ptr : h2.values = val_ptr)
    (hmL : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) mL)
    (hJ2 : ∀ nsz' : BitVec 32, ∀ m1,
      (∃ arL' : List (BitVec 32),
        nsz'.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i2.toNat + 1)).length ∧
        arL'.length = vs2.arena.length ∧
        (∀ j < nsz'.toNat, arL'[cref.toNat + 3 + j]? =
          (vivSimpKept vs0.arena vs0.values cref.toNat (i2.toNat + 1))[j]?) ∧
        (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz'.toNat ≤ q →
          arL'[q]? = vs2.arena[q]?) ∧
        (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL' ⋆
          array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m1) →
      J2 (i2 + 1#32, nsz', ()) m1) :
    wp Γ Q X
      (.group (sig := [[i32]])
        (fun _ => .cons (fun p =>
          .let_ (Op.mk (.add i32) (.var i2, .imm 1, ())) fun p2 =>
          .jump J2 (.var p2.fst, .var p.fst, ())) .nil)
        fun Js =>
        vsLd8 val_ptr (arL[cref.toNat + 3 + i2.toNat]'har_i2_len) fun ld1 =>
        vsSgn0Jnz .eq ld1
          (vsSt32C3i ar_ptr cref nsz (.var (arL[cref.toNat + 3 + i2.toNat]'har_i2_len))
            (.let_ (Op.mk (.add i32) (.var nsz, .imm 1, ())) fun pn =>
              .jump Js.fst (.var pn.fst, ())))
          (.jump Js.fst (.var nsz, ()))) mL := by
  rw [← har_ptr, ← hval_ptr]
  let kept := fun k => vivSimpKept vs0.arena vs0.values cref.toNat k
  have hnsz_le_i2 : nsz.toNat ≤ i2.toNat :=
    hnsz_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i2.toNat
  have har0_i2 : cref.toNat + 3 + i2.toNat < vs0.arena.length :=
    har2 ▸ harL_len ▸ har_i2_len
  have har_i2_eq : arL[cref.toNat + 3 + i2.toNat]'har_i2_len =
      vs0.arena[cref.toNat + 3 + i2.toNat]'har0_i2 := by
    have hq := hout (cref.toNat + 3 + i2.toNat) (Or.inr (Nat.add_le_add_left hnsz_le_i2 _))
    rw [List.getElem?_eq_getElem har_i2_len, har2, List.getElem?_eq_getElem har0_i2] at hq
    exact Option.some.inj hq
  have hget_lit : vs0.arena[cref.toNat + 3 + i2.toNat]?.getD 0#32 =
      vs0.arena[cref.toNat + 3 + i2.toNat]'har0_i2 := by
    rw [List.getElem?_eq_getElem har0_i2, Option.getD_some]
  have hlit_val_lt : (vs0.arena[cref.toNat + 3 + i2.toNat]'har0_i2).toNat < vs2.values.length := by
    rw [← hget_lit, hval2, hval0_len]
    exact Nat.lt_of_lt_of_le (hlits_lt i2.toNat hi2_lt) (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
  have hval_bd : (arL[cref.toNat + 3 + i2.toNat]'har_i2_len).toNat < vs2.values.length :=
    har_i2_eq.symm ▸ hlit_val_lt
  refine wp_join_group (ts := [i32]) (fun (nsz', ()) m1 =>
    ∃ arL' : List (BitVec 32),
      nsz'.toNat = (kept (i2.toNat + 1)).length ∧ arL'.length = vs2.arena.length ∧
      (∀ j < nsz'.toNat, arL'[cref.toNat + 3 + j]? = (kept (i2.toNat + 1))[j]?) ∧
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz'.toNat ≤ q → arL'[q]? = vs2.arena[q]?) ∧
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL' ⋆
        array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m1) ?_ ?_
  · intro _ (nsz', ()) m1 hspec
    rw [Blocks.get_here]; exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJ2 nsz' m1 hspec)
  · intro Js hJs; dsimp only
    have hnsz_len_ar : cref.toNat + 3 + nsz.toNat < arL.length :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hnsz_le_i2 _) har_i2_len
    have hsucc := vivSimpKept_succ vs0.arena vs0.values cref.toNat i2.toNat
    have hval_eq : vs2.values[(vs0.arena[cref.toNat + 3 + i2.toNat]'har0_i2).toNat]'hlit_val_lt =
        vs2.values[(arL[cref.toNat + 3 + i2.toNat]'har_i2_len).toNat]'hval_bd := by
      congr 1; exact congrArg BitVec.toNat har_i2_eq.symm
    refine vs_ld8 hval_bd (sep5_3 hmL) <| vs_sgn0_eq (fun hc_z => ?_) (fun hc_nz => ?_)
    · refine vs_st32_c3i hnsz_len_ar (sep5_2 hmL) fun m1 hm1 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJs _ m1 ?_
      have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i2.toNat]?.getD 0#32).toNat]?.getD 0#8 =
          0#8 := by
        rw [hget_lit, ← hval2, List.getElem?_eq_getElem hlit_val_lt, Option.getD_some]
        exact Common.bv8_sext32_eq0_of_eq0 (hval_eq.symm ▸ hc_z)
      simp only [hv0, ↓reduceIte] at hsucc
      have hnsz1_eq : (nsz + 1).toNat = nsz.toNat + 1 :=
        vs_add1_32 (vs_succ_lt_u32 (Nat.lt_of_le_of_lt hnsz_le_i2 hi2_lt)
          (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbd_max))
      refine ⟨_, ?_, (List.length_set ..).trans harL_len, ?_, ?_, sep5_2u hm1⟩
      · dsimp only [Arg.val, Prod.fst, kept]; rw [hnsz1_eq, hsucc, List.length_append,
          List.length_singleton, hnsz_len]
      · intro j hj; dsimp only [Arg.val, Prod.fst, kept] at hj ⊢; rw [hnsz1_eq] at hj; rw [hsucc]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
        · rw [List.getElem?_set_ne (vs_add_ne_add (Nat.ne_of_gt hj_lt)), hin j hj_lt,
            List.getElem?_append_left (hnsz_len ▸ hj_lt)]
        · rw [List.getElem?_set_self hnsz_len_ar, har_i2_eq, ← hget_lit]
          have hlen_k : (kept i2.toNat).length = nsz.toNat := hnsz_len.symm
          dsimp only [kept] at hlen_k
          rw [List.getElem?_append_right (Nat.le_of_eq hlen_k), hlen_k, Nat.sub_self]; rfl
      · intro q hq; dsimp only [Arg.val, Prod.fst] at hq; rw [hnsz1_eq] at hq
        have hne : cref.toNat + 3 + nsz.toNat ≠ q := hq.elim
          (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
          (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h))
        rw [List.getElem?_set_ne hne]
        exact hout q (hq.elim Or.inl fun h => Or.inr (Nat.le_trans (Nat.le_succ _) h))
    · refine head_wp_jump rfl rfl <| hJs _ mL ?_
      have hv_nz : vs0.values[(vs0.arena[cref.toNat + 3 + i2.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠
          0#8 := by
        rw [hget_lit, ← hval2, List.getElem?_eq_getElem hlit_val_lt, Option.getD_some]
        exact vs_bv8_ne0_of_sext32_ne (hval_eq.symm ▸ hc_nz)
      simp only [hv_nz, ↓reduceIte] at hsucc
      exact ⟨arL, by dsimp only [Arg.val, kept]; rw [hsucc]; exact hnsz_len, harL_len,
        fun j hj => by dsimp only [Arg.val, kept] at hj ⊢; rw [hsucc]; exact hin j hj, hout, hmL⟩

private theorem viv_simplify_nsz1_prep_wp {Γ : Env}
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv : BitVec 32} {hp ar_ptr : BitVec 64} {old_sz : Nat}
    {arL pk : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m' : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hcref_lt : cref.toNat < vs0.arena.length)
    (hhdr0 : hdr0 = vs0.arena[cref.toNat]'hcref_lt)
    (hcref3_bd : cref.toNat + 3 < vs0.arena.length)
    (harL_len : arL.length = vs2.arena.length)
    (hin0 : arL[cref.toNat + 3]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz)[0]?)
    (hout1 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 1 ≤ q → arL[q]? = vs2.arena[q]?)
    (hlen_k1 : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length = 1)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz,
      l.toNat < 2 * h0.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz).map BitVec.toNat)))
    (har_ptr : h2.arena = ar_ptr)
    (hpk : pk = arL.set cref.toNat (hdr0 ||| 524288#32))
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm' : (Eq ((h2.set_arena_garbage
        (h2.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv)).At hp) ⋆
      array (t := i32) h2.arena pk ⋆ array (t := i8) h2.values vs2.values ⋆
      ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m') :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .group (sig := [[i64]])
            (fun _ => .cons (fun p => .ret (.var p.fst, ())) .nil) fun Js =>
          vsLd32Ck ar_ptr cref 3 fun ld =>
          .call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit" (.var hp, .var ld, ())
            fun p => .jnz (.var p.fst) (.jump Js.fst (.imm 1, ())) (.jump Js.fst (.imm 20, ())))
          .nil)
        fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst) m' := by
  rw [← har_ptr]
  have hout_sz : ∀ q, q < cref.toNat + 3 ∨
      cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat ≤ q → arL[q]? = vs2.arena[q]? :=
    fun q hq => hout1 q (hq.elim Or.inl fun h =>
      Or.inr (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (by decide : 1 ≤ 3) (hcw2.arena.refs_wf cref.toNat href2).2.1) _) h))
  have hmg_ar := viv_simplify_nsz1_or_2_arena hb2 hlen2 hcw2.arena
    (by rw [har2, hal2]; exact hnd0) href2 harL_len hout_sz
  have hsrch_g := viv_simplify_nsz1_or_2_srch hb2 hlen2 hcw2.arena
    (by rw [har2, hal2]; exact hnd0) hcw2.srch_ok href2 harL_len hout_sz
  let ag' := h2.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
  let h3 := h2.set_arena_garbage ag'
  let ar_g := arL.set cref.toNat (arenaHdr vs2.arena cref.toNat ||| 524288#32)
  let vs3 := vs2.set .arena ar_g
  have hb3 : DenseHdrBounds h3 := viv_denseHdrBounds_of_same hb2 rfl rfl rfl rfl rfl rfl rfl rfl
  have hlen3 : ArrLensOk h3 vivSimplifyArrs vs3 :=
    viv_arrLensOk_set_arena (viv_arrLensOk_set_meta hlen2 rfl) hmg_ar.2.2.2
  have hcw3 : CoreWitnessInv F0 F_cur h3 vs3 :=
    Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h3) (vs' := vs3) hcw2 hl2 rfl hl2 rfl
      (fun hinc => hcw2.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl hmg_ar.2.1
      (viv_modeWatchesInv_with_refs hcw2.watches hdm2 hmg_ar.1) hsrch_g
  have hpk_eq : pk = ar_g := by
    rw [hpk, hhdr0]; congr 1; unfold arenaHdr
    rw [har2, List.getElem?_eq_getElem hcref_lt, Option.getD_some]
  have hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 vivSimplifyArrs vs3 ⋆ R) m' := by
    apply viv_simplify_merge_of_carved
    rw [hpk_eq, vs_arrSet_rem_set_arena h2 h3 rfl vs2 ar_g] at hm'; exact hm'
  have har_g3 : cref.toNat + 3 < ar_g.length := by
    rw [List.length_set, harL_len, har2]; exact hcref3_bd
  have hkept1 : vivSimpKept vs0.arena vs0.values cref.toNat old_sz =
      [ar_g[cref.toNat + 3]'har_g3] := by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen_k1
    have h0_eq := hin0
    have h0_pk : ar_g[cref.toNat + 3]? = arL[cref.toNat + 3]? :=
      List.getElem?_set_ne (vs_ne_add_pos (by decide)).symm
    rw [hx] at h0_eq ⊢
    change arL[cref.toNat + 3]? = some x at h0_eq
    rw [List.getElem?_eq_getElem har_g3] at h0_pk
    rw [Option.some.inj (h0_pk.trans h0_eq)]
  have hlit_lt : (ar_g[cref.toNat + 3]'har_g3).toNat < 2 * h3.cur_vars.toNat := by
    have h := hlits_lt (ar_g[cref.toNat + 3]'har_g3) (hkept1.symm ▸ List.mem_singleton_self _)
    change _ < 2 * h2.cur_vars.toNat; rw [hcv2]; exact h
  have hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(ar_g[cref.toNat + 3]'har_g3).toNat]) := by
    rwa [hkept1, List.map_singleton] at h_ent
  exact viv_simplify_nsz1_wp hUnit (h0 := h0) (h3 := h3) (vs0 := vs0) (vs3 := vs3)
    (hdr0 := hdr0) hb3 hlen3 hcw3 hmg_ar.2.2.1
    hcfg02 hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 htl2 hmcl2 hext2 hbin2
    (by change arenaClauseRefs ar_g h2.arena_len.toNat =
          arenaClauseRefs vs0.arena h0.arena_len.toNat
        rw [hmg_ar.1, har2, hal2])
    (fun a ha => (vs_get_set_arena_out ha ar_g).trans (hun2 a ha))
    hgu2 har_g3
    (Nat.lt_trans (Nat.lt_of_lt_of_eq har_g3 ((List.length_set ..).trans
      (harL_len.trans (hlen2 .arena (by decide))))) hb2.arena_cap_lt)
    hlit_lt hent hQ rfl hm3

private theorem viv_simplify_nsz2_prep_wp {Γ : Env}
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv l0 l1 : BitVec 32} {hp ar_ptr : BitVec 64} {old_sz : Nat}
    {arL : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hbin2 : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hcref_lt : cref.toNat < vs2.arena.length) (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (harL_len : arL.length = vs2.arena.length)
    (harL3 : cref.toNat + 3 < arL.length) (harL4 : cref.toNat + 4 < arL.length)
    (hl0_eq : l0 = arL[cref.toNat + 3]'harL3) (hl1_eq : l1 = arL[cref.toNat + 4]'harL4)
    (hin0 : arL[cref.toNat + 3]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz)[0]?)
    (hin1 : arL[cref.toNat + 4]? = (vivSimpKept vs0.arena vs0.values cref.toNat old_sz)[1]?)
    (hout2 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 2 ≤ q → arL[q]? = vs2.arena[q]?)
    (hlen_k2 : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length = 2)
    (hlits_lt : ∀ l ∈ vivSimpKept vs0.arena vs0.values cref.toNat old_sz,
      l.toNat < 2 * h2.cur_vars.toNat)
    (h_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vivSimpKept vs0.arena vs0.values cref.toNat old_sz).map BitVec.toNat)))
    (har_ptr : h2.arena = ar_ptr)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hmL : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) mL) :
    wp Γ Q X
      (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_impl"
          (.var hp, .var l0, .var l1, ()) fun p =>
        .let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p1 =>
        .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var ar_ptr, .var p2.fst, ())) fun p3 =>
        .let_ (Op.mk (.or i32) (.var hdr0, .imm 524288, ())) fun p4 =>
        .store (t := i32) (.var p4.fst) (.var p3.fst)
          (vsLdHdr hp 472 fun ld =>
           .let_ (Op.mk (.add i64) (.var ld, .imm 3, ())) fun p6 =>
           .let_ (Op.mk (.zext 32 64) (.var old_sz_bv, ())) fun p7 =>
           .let_ (Op.mk (.add i64) (.var p6.fst, .var p7.fst, ())) fun p8 =>
           vsStHdr hp 472 (.var p8.fst)
             (.group (sig := [[]])
               (fun _ => .cons (fun _ =>
                 vsCmpJnz .eq (.var p.fst) (.imm 20) (.ret (.imm 20, ()))
                   (vsCmpJnz .eq (.var p.fst) (.imm 2) (.ret (.imm 2, ())) (.ret (.imm 1, ()))))
                 .nil)
               fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst))) mL := by
  rw [← har_ptr]
  have hkept2 : vivSimpKept vs0.arena vs0.values cref.toNat old_sz =
      [arL[cref.toNat + 3]'harL3, arL[cref.toNat + 4]'harL4] := by
    obtain ⟨x, y, hxy⟩ : ∃ x y,
        vivSimpKept vs0.arena vs0.values cref.toNat old_sz = [x, y] := by
      cases hkl : vivSimpKept vs0.arena vs0.values cref.toNat old_sz with
      | nil => simp [hkl] at hlen_k2
      | cons x tl =>
        cases tl with
        | nil => simp [hkl] at hlen_k2
        | cons y tl2 =>
          cases tl2 with
          | nil => exact ⟨x, y, rfl⟩
          | cons _ _ => simp [hkl] at hlen_k2
    have h0_eq := hin0; have h1_eq := hin1
    rw [hxy] at h0_eq h1_eq
    rw [List.getElem?_eq_getElem harL3] at h0_eq; rw [List.getElem?_eq_getElem harL4] at h1_eq
    rw [hxy, Option.some.inj h0_eq, Option.some.inj h1_eq]
  have hl0_lt : (arL[cref.toNat + 3]'harL3).toNat < 2 * h2.cur_vars.toNat :=
    hlits_lt _ (hkept2.symm ▸ List.mem_cons_self)
  have hl1_lt : (arL[cref.toNat + 4]'harL4).toNat < 2 * h2.cur_vars.toNat :=
    hlits_lt _ (hkept2.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(arL[cref.toNat + 3]'harL3).toNat, (arL[cref.toNat + 4]'harL4).toNat]) := by
    rwa [hkept2, List.map_cons, List.map_singleton] at h_ent
  cases hl0_eq; cases hl1_eq
  exact viv_simplify_nsz2_wp hBin (h0 := h0) (h2 := h2) (vs0 := vs0) (vs2 := vs2)
    (l0 := arL[cref.toNat + 3]'harL3) (l1 := arL[cref.toNat + 4]'harL4)
    (hdr0 := hdr0) (old_sz_bv := old_sz_bv)
    hb2 hlen2 hcw2 (by rw [har2, hal2]; exact hnd0) hcfg02 hl2 hdm2 hcv2 hal2 hfr2 hpr2 hfl2
    htl2 hmcl2 hext2 hbin2 (by rw [har2, hal2]) hun2 hgu2 href2 hcref_lt
    (Nat.lt_trans (Nat.lt_of_lt_of_eq hcref_lt (hlen2 .arena (by decide))) hb2.arena_cap_lt)
    hhdr0 harL_len
    (fun q hq => hout2 q (hq.elim Or.inl fun h =>
      Or.inr (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (by decide : 2 ≤ 3) (hcw2.arena.refs_wf cref.toNat href2).2.1) _) h)))
    hl0_lt hl1_lt hent hQ rfl hmL

/-! ## 3. Variable Flag-Marking Combinators & Pure Loop Bridges -/

private noncomputable def vivMarkLitAst
    (fl_s cv_s vals_ptr : Val i64) (v : Val i32) (Jn : Cont []) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var v, ())) fun p_v64 =>
  vsCmpJnz .ult (.var p_v64.fst) (.var cv_s)
    (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p_v64b =>
     .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_sh1 =>
     .let_ (Op.mk (.shl i64) (.var p_v64b.fst, .var p_sh1.fst, ())) fun p_vidx =>
     .let_ (Op.mk (.add i64) (.var vals_ptr, .var p_vidx.fst, ())) fun p_vptr =>
     .load i8 (.var p_vptr.fst) fun ld_v =>
     vsSgn0Jnz .eq ld_v
       (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p_f1 =>
        .let_ (Op.mk (.mul i64) (.var p_f1.fst, .imm 4, ())) fun p_fo1 =>
        .let_ (Op.mk (.add i64) (.var fl_s, .var p_fo1.fst, ())) fun p_fp1 =>
        vsLd32 fl_s v fun ld_f =>
        .let_ (Op.mk (.or i32) (.var ld_f, .imm 16, ())) fun p_fn =>
        .store (.var p_fn.fst) (.var p_fp1.fst) (.jump Jn ()))
       (.jump Jn ()))
    (.jump Jn ())

private theorem viv_mark_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fl_ptr cv_s vals_ptr : BitVec 64} {v : BitVec 32} {Jn : Cont []}
    {vals : List (BitVec 8)} {fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hcv_le : cv_s.toNat ≤ fl.length) (hvals_len : vals.length = 2 * fl.length)
    (hJn : ∀ fl' m', fl'.length = fl.length →
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' → Jn () m') :
    wp Γ Q X (vivMarkLitAst fl_ptr cv_s vals_ptr v Jn) m := by
  unfold vivMarkLitAst
  refine head_wp_zext rfl (by decide) <| vs_jnz_ult (fun hv_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJn fl m rfl hm))
  rw [Common.bv32_setWidth64_toNat] at hv_lt
  have hv_fl : v.toNat < fl.length := Nat.lt_of_lt_of_le hv_lt hcv_le
  have hv2 : 2 * v.toNat < vals.length :=
    hvals_len.symm ▸ Nat.mul_lt_mul_of_pos_left hv_fl (by decide)
  refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (vs_addr_u8_shl1 vals_ptr v) hv2 (sep_f1 hm) <|
    vs_sgn0_eq (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJn fl m rfl hm))
  exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    vs_ld32 hv_fl (sep_f2 hm) <| head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide) (vs_addr_u32 fl_ptr v) hv_fl (sep_f2 hm)
      fun m' hm' => head_wp_jump rfl rfl (hJn _ m' (List.length_set ..) (sep_u2 hm'))

private theorem viv_mark_lit_jmp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fl_ptr cv_s vals_ptr : BitVec 64} {v : BitVec 32} {J : Cont []}
    {vals : List (BitVec 8)} {fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hcv_le : cv_s.toNat ≤ fl.length) (hvals_len : vals.length = 2 * fl.length)
    (hJ : ∀ fl' m', fl'.length = fl.length →
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' → J () m') :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _ => .cons (fun _ => .jump J ()) .nil)
        (fun Jn => vivMarkLitAst fl_ptr cv_s vals_ptr v Jn.fst)) m :=
  wp_join_group (ts := []) (fun _ m' => ∃ fl', fl'.length = fl.length ∧
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m')
    (fun _ _ m' ⟨fl', hfl', hm'⟩ => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ fl' m' hfl' hm'))
    (fun _ hJn => viv_mark_lit_wp hm hcv_le hvals_len fun fl' m' hlen' hm' =>
      hJn () m' ⟨fl', hlen', hm'⟩)

private theorem viv_simp_flag_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr}
    {vs0 : ArrVals} {ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]} {body : Tup Cont [[]] → Expr Val Cont [i64]}
    (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0) (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hm : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆
      array (t := i8) h0.values vs0.values ⋆ ArrSet h0 vivSimpRemArrs vs0 ⋆ R) m)
    (hBody : ∀ (J : Cont []),
      (∀ fl1 m_f, fl1.length = vs0.flags.length →
        (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
          array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m_f → J () m_f) →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
        array (t := i32) h0.flags vs0.flags ⋆ ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m →
      wp Γ Q X (body (J, ())) m)
    (hAfter : ∀ fl1 m_f,
      ArrLensOk h0 vivSimplifyArrs (vs0.set .flags fl1) →
      CoreWitnessInv F0 F_cur h0 (vs0.set .flags fl1) →
      (∀ a, a ∉ vivSimplifyArrs → (vs0.set .flags fl1).get a = vs0.get a) →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
        ArrSet h0 vivSimpRemArrs (vs0.set .flags fl1) ⋆ R) m_f →
      wp Γ Q X k m_f) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) body) m := by
  have hmf : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags vs0.flags ⋆
      ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m :=
    sep5_carve4 (vs_simp_rem_carve h0 vs0 ▸ hm)
  refine wp_join_group (ts := []) (fun _ m_f => ∃ fl1, fl1.length = vs0.flags.length ∧
    (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vs0.values ⋆
      array (t := i32) h0.flags fl1 ⋆ ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m_f) ?_ ?_
  · rintro _ ⟨⟩ m_f ⟨fl1, hfl1_len, hm_f⟩
    rw [Blocks.get_here]
    obtain ⟨hlen2, hcw2, hun2, hrem2⟩ := vs_simp_upd_flags hlen0 hcw0 hfl1_len
    exact hAfter fl1 m_f hlen2 hcw2 hun2 (hrem2.symm ▸ sep5_merge4 hm_f)
  · intro J hJ; exact hBody J (fun fl1 m_f hfl1 hm_f => hJ () m_f ⟨fl1, hfl1, hm_f⟩) hmf

private noncomputable def vivSatMarkLoopAst
    (ar_ptr fl_ptr cv_s vals_ptr : Val i64)
    (cref sz_bv : Val i32) (J : Cont []) : Expr Val Cont [i64] :=
  .group (sig := [[i32]])
    (fun Jlp => .cons (fun ks =>
      vsCmpJnz .ult (.var ks.fst) (.var sz_bv)
        (vsLd32C3i ar_ptr cref ks.fst fun ld_l =>
         .let_ (Op.mk (.lshr i32) (.var ld_l, .imm 1, ())) fun p_v =>
         .group (sig := [[]])
           (fun _ => .cons (fun _ =>
             .let_ (Op.mk (.add i32) (.var ks.fst, .imm 1, ())) fun p_k1 =>
             .jump Jlp.fst (.var p_k1.fst, ())) .nil)
           (fun Jn => vivMarkLitAst fl_ptr cv_s vals_ptr p_v.fst Jn.fst))
        (.jump J ())) .nil)
    (fun Jlp => .jump Jlp.fst (.imm 0, ()))

private theorem viv_sat_mark_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {cref : BitVec 32} {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {old_sz : Nat} {sz_bv : BitVec 32} {J : Cont []}
    (hsz_eq : sz_bv = BitVec.ofNat 32 old_sz)
    (hold_lt32 : old_sz < 2 ^ 32)
    (hblk_le : cref.toNat + 3 + old_sz ≤ vs0.arena.length)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (hval0_len : vs0.values.length = 2 * h0.max_vars.toNat)
    (hfl0_len : vs0.flags.length = h0.max_vars.toNat)
    (hm0f : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags vs0.flags ⋆
      ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m)
    (hJ : ∀ fl1 m_f, fl1.length = vs0.flags.length →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags fl1 ⋆
        ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) m_f → J () m_f) :
    wp Γ Q X (vivSatMarkLoopAst h0.arena h0.flags h0.cur_vars h0.values cref sz_bv J) m := by
  unfold vivSatMarkLoopAst
  let MInv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun st mM =>
    st.1.toNat ≤ old_sz ∧ st.2.length = vs0.flags.length ∧
    (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags st.2 ⋆
      ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) mM
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => old_sz - st.1.toNat) MInv ?_ ?_
  · intro _ hMLoop
    exact head_wp_jump rfl rfl (hMLoop (0#32, vs0.flags) m ⟨Nat.zero_le _, rfl, hm0f⟩)
  · rintro _ ⟨ks, flM⟩ mM ⟨_, hflM_len, hmM⟩ hMLoop
    rw [Blocks.get_here]; dsimp only
    refine vs_jnz_ult (fun hks_c => ?_) (fun _ => head_wp_jump rfl rfl (hJ flM mM hflM_len hmM))
    have hks_lt : ks.toNat < old_sz := by
      rw [hsz_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hks_c; exact hks_c
    have hks1 : (ks + 1#32).toNat = ks.toNat + 1 :=
      vs_add1_32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hks_lt) hold_lt32)
    refine vs_ld32_c3i (vs_add_lt_of_le hks_lt hblk_le) (sep6_2 hmM) <|
      head_wp_lshr_imm rfl rfl <|
      wp_join_group (ts := []) (fun _ mJ => ∃ flJ, flJ.length = vs0.flags.length ∧
        (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
          array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags flJ ⋆
          ArrSet h0 vivSimpRemArrs.tail vs0 ⋆ R) mJ) ?_ ?_
    · rintro _ ⟨⟩ mJ ⟨flJ, hflJ_len, hmJ⟩
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hMLoop (ks + 1#32, flJ) mJ (hks1.symm ▸ vs_sub_succ_lt hks_lt)
          ⟨hks1.symm ▸ hks_lt, hflJ_len, hmJ⟩
    · intro _ hMJ
      exact viv_mark_lit_wp (vals := vs0.values) (fl := flM) (sep6_34 hmM)
        (hflM_len.symm ▸ hfl0_len.symm ▸ hcv_le0) (hflM_len.symm ▸ hfl0_len.symm ▸ hval0_len)
        fun fl' m' hlen' hm' => hMJ () m' ⟨fl', hlen'.trans hflM_len, sep6_34u hm'⟩

private theorem viv_mark_lit2_jmp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fl_ptr cv_s vals_ptr : BitVec 64} {v0 v1 : BitVec 32} {J : Cont []}
    {vals : List (BitVec 8)} {fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hcv_le : cv_s.toNat ≤ fl.length) (hvals_len : vals.length = 2 * fl.length)
    (hJ : ∀ fl' m', fl'.length = fl.length →
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' → J () m') :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ => .jump J ()) .nil)
            (fun Jn => vivMarkLitAst fl_ptr cv_s vals_ptr v1 Jn.fst)) .nil)
        (fun Ja => vivMarkLitAst fl_ptr cv_s vals_ptr v0 Ja.fst)) m :=
  wp_join_group (ts := []) (fun _ m_a => ∃ fl_a, fl_a.length = fl.length ∧
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) fl_ptr fl_a ⋆ R) m_a)
    (fun _ _ m_a ⟨fl_a, hfl_a_len, hm_a⟩ => by
      rw [Blocks.get_here]
      exact viv_mark_lit_jmp_wp hm_a (hfl_a_len.symm ▸ hcv_le) (hfl_a_len.symm ▸ hvals_len)
        fun fl' m' hlen' hm' => hJ fl' m' (hlen'.trans hfl_a_len) hm')
    (fun _ hAfterV0 => viv_mark_lit_wp hm hcv_le hvals_len fun fl' m' hlen' hm' =>
      hAfterV0 () m' ⟨fl', hlen', hm'⟩)

private theorem viv_simplify_nsz0_branch
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {cref i2 nsz : BitVec 32} {hp : BitVec 64} {arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hb0 : DenseHdrBounds h0) (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hold_lt32 : arenaClauseSize vs0.arena cref.toNat < 2 ^ 32)
    (hi2_le : i2.toNat ≤ arenaClauseSize vs0.arena cref.toNat)
    (hi2_nlt : ¬ i2.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat)
    (hnsz0 : nsz = 0#32)
    (hnsz_len : nsz.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat).length)
    (hne1_all : ∀ j < arenaClauseSize vs0.arena cref.toNat,
      vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
    (harL_len : arL.length = vs0.arena.length)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs0.arena[q]?)
    (hQ : ∀ r h' vs' m'', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m'')
    (hm' : (Eq ((h0.set_inconsistent 1#64).At hp) ⋆ array (t := i32) h0.arena arL ⋆
      array (t := i8) h0.values vs0.values ⋆ ArrSet h0 vivSimpRemArrs vs0 ⋆ R) m') :
    Q (20#64, ()) m' := by
  have hi2_eq : i2.toNat = arenaClauseSize vs0.arena cref.toNat := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi2_nlt
    exact vs_eq_of_le_nlt hi2_le hi2_nlt
  have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
  have hnil : vivSimpKept vs0.arena vs0.values cref.toNat
      (arenaClauseSize vs0.arena cref.toNat) = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [← hi2_eq, ← hnsz_len, hnsz0]; rfl
  have hout0 : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 0 ≤ q → arL[q]? = vs0.arena[q]? :=
    fun q hq => hout q (by rw [hnsz0]; exact hq)
  have hm_fin : (Eq ((h0.set_inconsistent 1#64).At hp) ⋆
      ArrSet (h0.set_inconsistent 1#64) vivSimplifyArrs (vs0.set .arena arL) ⋆ R) m' :=
    viv_simplify_merge_of_carved
      (vs_arrSet_rem_set_arena h0 (h0.set_inconsistent 1#64) rfl vs0 arL ▸ hm')
  exact viv_simplify_nsz0_post (h0 := h0) (vs0 := vs0)
    hb0 hlen0 hcw0 hnd0 rfl hl0 hdm0 rfl rfl rfl rfl rfl rfl rfl rfl
    id rfl (fun _ _ => rfl) rfl harL_len hout0 (hkp.2.2.2.2 hnil) hQ hm_fin

private theorem viv_loop1_kept_step
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {cref k i : BitVec 32}
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hidx_len : cref.toNat + 3 + i.toNat < vs0.arena.length)
    (hlit_elem : (vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len).toNat < vs0.values.length)
    (hlit_lt : (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hi_lt : i.toNat < arenaClauseSize vs0.arena cref.toNat)
    (hsz_bd : arenaClauseSize vs0.arena cref.toNat < 2 * dimacsBound)
    (hk_len : k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i.toNat).length)
    (hc_n1 : (0#32).slt (BitVec.signExtend 32
      (vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len).toNat]'hlit_elem)) = false) :
    vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 ∧
    (i + 1#32).toNat = i.toNat + 1 ∧
    (BitVec.signExtend 32
        (vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len).toNat]'hlit_elem) = 0#32 →
      (k + 1#32).toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length) ∧
    (BitVec.signExtend 32
        (vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len).toNat]'hlit_elem) ≠ 0#32 →
      k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length) := by
  have hget : vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32 =
      vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len := by
    rw [List.getElem?_eq_getElem hidx_len, Option.getD_some]
  have hv_ne1 :
      vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 := by
    rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
    have hv_dom := hcw0.vals_domain _ hlit_lt
    rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some] at hv_dom
    rcases viv_bv8_ne_one_of_not_sext32_sgt0 hv_dom (by rw [hc_n1]; decide) with hv0 | hv0 <;>
      rw [hv0] <;> decide
  have hk_le_i : k.toNat ≤ i.toNat :=
    hk_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i.toNat
  have hk_bound : k.toNat + 1 < 2 ^ 32 := vs_succ_lt_u32 (Nat.lt_of_le_of_lt hk_le_i hi_lt) hsz_bd
  have hsucc := vivSimpKept_succ vs0.arena vs0.values cref.toNat i.toNat
  refine ⟨hv_ne1, vs_add1_32 (vs_succ_lt_u32 hi_lt hsz_bd), fun hsext => ?_, fun hnsext => ?_⟩
  · have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 =
        0#8 := by
      rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
      exact Common.bv8_sext32_eq0_of_eq0 hsext
    simp only [hv0, ↓reduceIte] at hsucc
    rw [hsucc, List.length_append, List.length_singleton, ← hk_len]
    exact vs_add1_32 hk_bound
  · have hv0 : vs0.values[(vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat]?.getD 0#8 ≠
        0#8 := by
      rw [hget, List.getElem?_eq_getElem hlit_elem, Option.getD_some]
      exact vs_bv8_ne0_of_sext32_ne hnsext
    simp only [hv0, ↓reduceIte] at hsucc; exact hsucc ▸ hk_len

private theorem viv_loop1_step_bounds
    {h0 : FullHdr} {vs0 : ArrVals} {cref i : BitVec 32}
    (hb0 : DenseHdrBounds h0) (hval0_len : vs0.values.length = 2 * h0.max_vars.toNat)
    (hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length)
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (hcb1 : cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ h0.arena_len.toNat)
    (hcb_sz : arenaClauseSize vs0.arena cref.toNat < 2 * dimacsBound)
    (hcb_eq : vs0.arena[cref.toNat + 2]?.getD 0#32 =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hcb_lits : ∀ j < arenaClauseSize vs0.arena cref.toNat,
      (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hc_lt : i.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat) :
    let old_sz := arenaClauseSize vs0.arena cref.toNat
    vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz ∧
    old_sz < 2 ^ 32 ∧ i.toNat < old_sz ∧
    (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    ∃ hidx_len : cref.toNat + 3 + i.toNat < vs0.arena.length,
      (vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len).toNat < vs0.values.length := by
  intro old_sz
  have h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz := by
    have h := hcb_eq; rwa [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at h
  have hold_lt32 : old_sz < 2 ^ 32 := vs_lt_u32_of_2d hcb_sz
  have hi_lt : i.toNat < old_sz := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hc_lt; exact hc_lt
  have hidx_len : cref.toNat + 3 + i.toNat < vs0.arena.length :=
    vs_add_lt_of_le hi_lt (Nat.le_trans hcb1 hal_len0)
  have hlit_lt := hcb_lits i.toNat hi_lt
  have hlit_elem : (vs0.arena[cref.toNat + 3 + i.toNat]'hidx_len).toNat < vs0.values.length := by
    have htmp : (vs0.arena[cref.toNat + 3 + i.toNat]?.getD 0#32).toNat < vs0.values.length :=
      hval0_len.symm ▸ Nat.lt_of_lt_of_le hlit_lt (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
    rwa [List.getElem?_eq_getElem hidx_len, Option.getD_some] at htmp
  exact ⟨h2_eq, hold_lt32, hi_lt, hlit_lt, hidx_len, hlit_elem⟩

private theorem viv_loop1_exit_kept_lt
    {vs0 : ArrVals} {cref k i : BitVec 32}
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (hcb_sz : arenaClauseSize vs0.arena cref.toNat < 2 * dimacsBound)
    (hcb_eq : vs0.arena[cref.toNat + 2]?.getD 0#32 =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hi_le : i.toNat ≤ arenaClauseSize vs0.arena cref.toNat)
    (hk_len : k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i.toNat).length)
    (hne1 : ∀ j < i.toNat,
      vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
    (hi_nlt : ¬ i.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat)
    (hk_ne : k ≠ vs0.arena[cref.toNat + 2]'hcref2_lt) :
    let old_sz := arenaClauseSize vs0.arena cref.toNat
    vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz ∧
    old_sz < 2 ^ 32 ∧ i.toNat = old_sz ∧
    (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length < old_sz ∧
    ∀ j < old_sz,
      vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8 := by
  intro old_sz
  have h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt = BitVec.ofNat 32 old_sz := by
    have h := hcb_eq; rwa [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at h
  have hold_lt32 : old_sz < 2 ^ 32 := vs_lt_u32_of_2d hcb_sz
  have hi_eq : i.toNat = old_sz := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hi_nlt
    exact vs_eq_of_le_nlt hi_le hi_nlt
  have hkept_lt : (vivSimpKept vs0.arena vs0.values cref.toNat old_sz).length < old_sz := by
    have hne_n : k.toNat ≠ old_sz := fun heq => hk_ne (by
      rw [h2_eq]; apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32])
    rw [← hi_eq, ← hk_len]
    exact Nat.lt_of_le_of_ne
      (hk_len ▸ vivSimpKept_length_le vs0.arena vs0.values cref.toNat i.toNat) (hi_eq.symm ▸ hne_n)
  exact ⟨h2_eq, hold_lt32, hi_eq, hkept_lt, hi_eq ▸ hne1⟩

private theorem viv_nsz3_facts
    {vs0 : ArrVals} {cref i2 nsz : BitVec 32} {h0 : FullHdr}
    (hcref_lt : cref.toNat < vs0.arena.length)
    (hcref2_lt : cref.toNat + 2 < vs0.arena.length)
    (hcb1 : cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ h0.arena_len.toNat)
    (h2_eq : vs0.arena[cref.toNat + 2]'hcref2_lt =
      BitVec.ofNat 32 (arenaClauseSize vs0.arena cref.toNat))
    (hold_lt32 : arenaClauseSize vs0.arena cref.toNat < 2 ^ 32)
    (hkept_lt : (vivSimpKept vs0.arena vs0.values cref.toNat
      (arenaClauseSize vs0.arena cref.toNat)).length < arenaClauseSize vs0.arena cref.toNat)
    (hi2_le : i2.toNat ≤ arenaClauseSize vs0.arena cref.toNat)
    (hi2_nlt : ¬ i2.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat)
    (hnsz_len : nsz.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i2.toNat).length)
    (hnsz0 : nsz ≠ 0#32) (hnsz1 : nsz ≠ 1#32) (hnsz2 : nsz ≠ 2#32) :
    i2.toNat = arenaClauseSize vs0.arena cref.toNat ∧
    (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat = arenaClauseSize vs0.arena cref.toNat ∧
    vs0.arena[cref.toNat]'hcref_lt = arenaHdr vs0.arena cref.toNat ∧
    cref.toNat + 3 + (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat ≤ h0.arena_len.toNat ∧
    3 ≤ nsz.toNat ∧
    nsz.toNat < (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat ∧
    (vivSimpKept vs0.arena vs0.values cref.toNat
      (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat).length = nsz.toNat := by
  have hold32 : (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat =
      arenaClauseSize vs0.arena cref.toNat := by
    rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32]
  have hi2_eq : i2.toNat = arenaClauseSize vs0.arena cref.toNat :=
    vs_eq_of_le_nlt hi2_le (hold32 ▸ hi2_nlt)
  exact ⟨hi2_eq, hold32,
    by unfold arenaHdr; rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some],
    hold32 ▸ hcb1,
    vs_ge3_of_ne012 (fun h => hnsz0 (BitVec.eq_of_toNat_eq h))
      (fun h => hnsz1 (BitVec.eq_of_toNat_eq h)) (fun h => hnsz2 (BitVec.eq_of_toNat_eq h)),
    by rw [hold32, hnsz_len, hi2_eq]; exact hkept_lt,
    by rw [hold32, ← hi2_eq, ← hnsz_len]⟩

/-! ## 4. Top-Level `kissat_vivify_simplify_wp` -/

public theorem kissat_vivify_simplify_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) :
    ∀ a m Q X, vivSimplifySpec a m Q X → Func.wp Γ kissat_vivify_simplify_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hcw0, hnd0, hdm0, hl0, href0, hgarb0, hm0, hQ⟩
  have har0_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hval0_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have hfl0_len : vs0.flags.length = h0.max_vars.toNat := hlen0 .flags (by decide)
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.cur_vars_le
  have hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length := har0_len.symm ▸ hb0.arena_len_le
  have hal_bd : h0.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb0.arena_len_le hb0.arena_cap_lt
  have hcb := viv_arena_clause_bounds hcw0.arena hal_len0 hal_bd
    (Nat.lt_of_le_of_lt hcv_le0 hb0.max_vars_lt) href0 hgarb0
  have hcref_lt : cref.toNat < vs0.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) (Nat.le_trans hcb.1 hal_len0)
  have hcref1_lt : cref.toNat + 1 < vs0.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _)
      (Nat.le_add_right _ _)) (Nat.le_trans hcb.1 hal_len0)
  have hcref2_lt : cref.toNat + 2 < vs0.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
      (Nat.le_add_right _ _)) (Nat.le_trans hcb.1 hal_len0)
  have hm0c := viv_simplify_carve_mem hm0; clear hm0
  let old_sz := arenaClauseSize vs0.arena cref.toNat
  have hblk_le : cref.toNat + 3 + old_sz ≤ vs0.arena.length := Nat.le_trans hcb.1 hal_len0
  have hblk_bd : cref.toNat + 3 + old_sz < 2 * dimacsBound := Nat.lt_of_le_of_lt hcb.1 hal_bd
  dsimp only [Func.wp, kissat_vivify_simplify_body, Prod.fst, Prod.snd]
  refine vs_ld_hdr (by decide) (FullHdr.slice_arena h0) (sep5_1 hm0c) <|
    vs_ld_hdr (by decide) (FullHdr.slice_values h0) (sep5_1 hm0c) <|
    vs_ld32 hcref_lt (sep5_2 hm0c) <| vs_ld32_ck hcref2_lt (sep5_2 hm0c) ?_
  refine wp_loop_inv (ts := [i32, i32])
    (fun (k, i, ()) mL =>
      mL = m ∧ i.toNat ≤ old_sz ∧
      k.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat i.toNat).length ∧
      ∀ j < i.toNat,
        vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8)
    (fun (_, i, ()) _ => old_sz - i.toNat)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#32, 0#32, ()) m
      ⟨rfl, Nat.zero_le _, rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩)) ?_
  intro J (k, i, ()) mL ⟨hmL, hi_le, hk_len, hne1⟩ hRec
  cases hmL; rw [Blocks.get_here]; dsimp only
  refine vs_jnz_ult (fun hc_lt => ?_) (fun hi_nlt => ?_)
  · obtain ⟨h2_eq, hold_lt32, hi_lt, hlit_lt, hidx_len, hlit_elem⟩ :=
      viv_loop1_step_bounds hb0 hval0_len hal_len0 hcref2_lt hcb.1 hcb.2.2.1
        hcb.2.2.2.1 hcb.2.2.2.2.2.2.1 hc_lt
    refine vs_ld32_c3i hidx_len (sep5_2 hm0c) <| vs_ld8 hlit_elem (sep5_3 hm0c) <|
      vs_sgn0_sgt (fun _ => ?_) (fun hc_n1 => ?_)
    · refine viv_simp_flag_branch_wp hlen0 hcw0 hm0c ?_ ?_
      · intro Jf hJf hm0f; clear hm0c
        refine head_wp_and rfl rfl <| vs_jnz_eq_imm (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJf vs0.flags m rfl hm0f))
        exact vs_ld_hdr (by decide) (FullHdr.slice_flags h0) (sep6_1 hm0f) <|
          vs_ld_hdr (by decide) (FullHdr.slice_cur_vars h0) (sep6_1 hm0f) <|
          viv_sat_mark_loop_wp h2_eq hold_lt32 hblk_le hcv_le0 hval0_len hfl0_len hm0f hJf
      · intro fl1 m_f hlen2 hcw2 hun2 hm_f2; clear hm0c
        exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_or rfl rfl <| wp_store_array (t := i32) (by decide)
            (vs_addr_u32 h0.arena cref) hcref_lt (sep5_2 hm_f2) fun m1 hm1 =>
          vs_add_garb_wp (sep5_1 (sep5_2u hm1)) fun m2 hm2 =>
          viv_simplify_early_sat_wp (h0 := h0) (h2 := h0) (vs0 := vs0)
            (vs2 := vs0.set .flags fl1) hb0 hlen2 hcw2 hnd0 rfl hl0 hdm0
            rfl rfl rfl rfl rfl rfl rfl rfl id rfl hun2 rfl
            href0 hcref_lt rfl rfl hQ hm2
    · obtain ⟨hv_ne1, hi1_eq, hstep0, hstepNe0⟩ :=
        viv_loop1_kept_step hcw0 hidx_len hlit_elem hlit_lt hi_lt hcb.2.2.1 hk_len hc_n1
      refine wp_join_group (ts := [i32]) (fun (k', ()) m1 =>
        m1 = m ∧ k'.toNat = (vivSimpKept vs0.arena vs0.values cref.toNat (i.toNat + 1)).length)
        (fun _ (k', ()) m1 ⟨hm1, hk'⟩ => by
          cases hm1; rw [Blocks.get_here]; dsimp only
          refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hRec (k', i + 1#32, ()) m
              (by change old_sz - (i + 1#32).toNat < old_sz - i.toNat
                  rw [hi1_eq]; exact vs_sub_succ_lt hi_lt)
              ⟨rfl, hi1_eq.symm ▸ hi_lt, hi1_eq.symm ▸ hk', fun j hj => ?_⟩
          rw [hi1_eq] at hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
          · exact hne1 j hj_lt
          · exact hv_ne1)
        (fun _ hJs => vs_ld8 hlit_elem (sep5_3 hm0c) <| vs_sgn0_eq
          (fun h0z => head_wp_add rfl rfl <|
            head_wp_jump rfl rfl (hJs (k + 1#32, ()) m ⟨rfl, hstep0 h0z⟩))
          (fun hnz => head_wp_jump rfl rfl (hJs (k, ()) m ⟨rfl, hstepNe0 hnz⟩)))
  · refine vs_jnz_eq (fun _ => head_wp_ret rfl <|
      hQ 0#64 h0 vs0 m rfl hb0 hlen0 hcw0 hnd0 hl0 hdm0
        rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
        (fun h2c => False.elim (by cases h2c)) id rfl (fun _ _ => rfl) rfl (Or.inl rfl)
        (fun h20 => False.elim (by cases h20)) (fun _ => ⟨href0, hgarb0⟩)
        (viv_simplify_merge_of_carved hm0c)) fun hk_ne => ?_
    obtain ⟨h2_eq, hold_lt32, _, hkept_lt, hne1_all⟩ :=
      viv_loop1_exit_kept_lt hcref2_lt hcb.2.2.1 hcb.2.2.2.1 hi_le hk_len hne1 hi_nlt hk_ne
    let kept := fun k => vivSimpKept vs0.arena vs0.values cref.toNat k
    refine wp_loop_inv (ts := [i32, i32])
      (fun (i2, nsz, ()) mL => ∃ arL : List (BitVec 32),
        i2.toNat ≤ old_sz ∧ nsz.toNat = (kept i2.toNat).length ∧ arL.length = vs0.arena.length ∧
        (∀ j < nsz.toNat, arL[cref.toNat + 3 + j]? = (kept i2.toNat)[j]?) ∧
        (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ q → arL[q]? = vs0.arena[q]?) ∧
        (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆
          array (t := i8) h0.values vs0.values ⋆ ArrSet h0 vivSimpRemArrs vs0 ⋆ R) mL)
      (fun (i2, _, ()) _ => old_sz - i2.toNat)
      (fun _ hJ2 => head_wp_jump rfl rfl (hJ2 (0#32, 0#32, ()) m
        ⟨vs0.arena, Nat.zero_le _, rfl, rfl,
          fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ _ => rfl, hm0c⟩)) ?_
    intro J2 (i2, nsz, ()) mL ⟨arL, hi2_le, hnsz_len, harL_len, hin, hout, hmL⟩ hRec2
    rw [Blocks.get_here]; dsimp only
    refine vs_jnz_ult (fun hc_i2 => ?_) (fun hi2_nlt => ?_)
    · have hi2_lt : i2.toNat < old_sz := by
        rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32] at hc_i2; exact hc_i2
      have har_i2_len : cref.toNat + 3 + i2.toNat < arL.length :=
        harL_len.symm ▸ vs_add_lt_of_le hi2_lt hblk_le
      have hi2_1 : (i2 + 1#32).toNat = i2.toNat + 1 :=
        vs_add1_32 (vs_succ_lt_u32 hi2_lt hcb.2.2.1)
      exact vs_ld32_c3i har_i2_len (sep5_2 hmL) <|
        viv_simplify_loop2_step_wp (h2 := h0) (vs2 := vs0) (R := R)
          hb0 hval0_len hcb.2.2.2.2.2.2.1 hblk_bd hi2_lt rfl rfl hnsz_len harL_len har_i2_len
          hin hout rfl rfl hmL fun nsz' m1 ⟨arL', hnsz', harL', hin', hout', hm1⟩ =>
          hRec2 (i2 + 1#32, nsz', ()) m1
            (by change old_sz - (i2 + 1#32).toNat < old_sz - i2.toNat
                rw [hi2_1]; exact vs_sub_succ_lt hi2_lt)
            ⟨arL', hi2_1.symm ▸ hi2_lt, hi2_1.symm ▸ hnsz', harL', hi2_1.symm ▸ hin', hout', hm1⟩
    · refine vs_jnz_eq_imm (fun hnsz0 => ?_) (fun hnsz0 => ?_)
      · exact vs_st_hdr (by decide) (FullHdr.slice_inconsistent h0)
          (FullHdr.set_inconsistent_toBytes h0 1#64) (sep5_1 hmL) fun m' hm' =>
          head_wp_ret rfl <| viv_simplify_nsz0_branch hb0 hlen0 hcw0 hnd0 hl0 hdm0 hal_len0
            href0 hgarb0 hcref2_lt h2_eq hold_lt32 hi2_le hi2_nlt hnsz0 hnsz_len hne1_all
            harL_len hout hQ (sep5_1u hm')
      · have hold32 : (vs0.arena[cref.toNat + 2]'hcref2_lt).toNat = old_sz := by
          rw [h2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt32]
        have hi2_eq : i2.toNat = old_sz := vs_eq_of_le_nlt hi2_le (hold32 ▸ hi2_nlt)
        have hkp := vivSimpKept_props hcw0 hnd0 hl0 hal_len0 href0 hgarb0 hne1_all
        have hcref3_bd : cref.toNat + 3 < vs0.arena.length :=
          vs_add_lt_of_le (a := cref.toNat + 3) (b := 0) (c := old_sz)
            (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcb.2.1) hblk_le
        have harL3 : cref.toNat + 3 < arL.length := harL_len.symm ▸ hcref3_bd
        refine vs_jnz_eq_imm (fun hnsz1 => ?_) (fun hnsz1 => ?_)
        · refine viv_simp_flag_branch_wp hlen0 hcw0 hmL ?_ ?_
          · intro Jf hJf hmLf; clear hmL
            refine head_wp_and rfl rfl <| vs_jnz_eq_imm (fun _ => ?_)
              (fun _ => head_wp_jump rfl rfl (hJf vs0.flags mL rfl hmLf))
            exact vs_ld_hdr (by decide) (FullHdr.slice_flags h0) (sep6_1 hmLf) <|
              vs_ld_hdr (by decide) (FullHdr.slice_cur_vars h0) (sep6_1 hmLf) <|
              vs_ld32_ck harL3 (sep6_2 hmLf) <| head_wp_lshr_imm rfl rfl <|
              viv_mark_lit_jmp_wp (vals := vs0.values) (fl := vs0.flags) (sep6_34 hmLf)
                (hfl0_len.symm ▸ hcv_le0) (hfl0_len.symm ▸ hval0_len)
                fun fl' m' hlen' hm' => hJf fl' m' hlen' (sep6_34u hm')
          · intro fl1 m_f hlen2 hcw2 hun2 hm_f2; clear hmL
            exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
              head_wp_or rfl rfl <| wp_store_array (t := i32) (by decide)
                (vs_addr_u32 h0.arena cref) (harL_len.symm ▸ hcref_lt) (sep5_2 hm_f2) fun m1 hm1 =>
              vs_add_garb_wp (sep5_1 (sep5_2u hm1)) fun m' hm' =>
              viv_simplify_nsz1_prep_wp hUnit (h0 := h0) (h2 := h0) (vs0 := vs0)
                (vs2 := vs0.set .flags fl1) (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt) (old_sz := old_sz)
                hb0 hlen2 hcw2 hnd0 rfl hl0 hdm0 rfl rfl rfl rfl rfl rfl rfl rfl id rfl hun2 rfl
                href0 hcref_lt rfl hcref3_bd harL_len
                (hi2_eq ▸ hin 0 (by rw [hnsz1]; decide))
                (fun q hq => hout q (hq.elim Or.inl fun h => Or.inr (by rw [hnsz1]; exact h)))
                (by rw [← hi2_eq, ← hnsz_len, hnsz1]; rfl)
                hkp.2.2.2.1 hkp.1 rfl rfl hQ (sep5_1u hm')
        · refine vs_jnz_eq_imm (fun hnsz2 => ?_) (fun hnsz2 => ?_)
          · have harL4 : cref.toNat + 4 < arL.length :=
              harL_len.symm ▸ vs_add_lt_of_le (a := cref.toNat + 3) (b := 1) (c := old_sz)
                (Nat.lt_of_lt_of_le (by decide : 1 < 3) hcb.2.1) hblk_le
            refine viv_simp_flag_branch_wp hlen0 hcw0 hmL ?_ ?_
            · intro Jf hJf hmLf; clear hmL
              refine head_wp_and rfl rfl <| vs_jnz_eq_imm (fun _ => ?_)
                (fun _ => head_wp_jump rfl rfl (hJf vs0.flags mL rfl hmLf))
              exact vs_ld_hdr (by decide) (FullHdr.slice_flags h0) (sep6_1 hmLf) <|
                vs_ld_hdr (by decide) (FullHdr.slice_cur_vars h0) (sep6_1 hmLf) <|
                vs_ld32_ck harL3 (sep6_2 hmLf) <| head_wp_lshr_imm rfl rfl <|
                vs_ld32_ck harL4 (sep6_2 hmLf) <| head_wp_lshr_imm rfl rfl <|
                viv_mark_lit2_jmp_wp (vals := vs0.values) (fl := vs0.flags) (sep6_34 hmLf)
                  (hfl0_len.symm ▸ hcv_le0) (hfl0_len.symm ▸ hval0_len)
                  fun fl' m' hlen' hm' => hJf fl' m' hlen' (sep6_34u hm')
            · intro fl1 m_f hlen2 hcw2 hun2 hm_f2; clear hmL
              exact vs_ld32_ck harL3 (sep5_2 hm_f2) <| vs_ld32_ck harL4 (sep5_2 hm_f2) <|
                viv_simplify_nsz2_prep_wp hBin (h0 := h0) (h2 := h0) (vs0 := vs0)
                  (vs2 := vs0.set .flags fl1) (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                  (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt) (old_sz := old_sz)
                  hb0 hlen2 hcw2 hnd0 rfl hl0 hdm0 rfl rfl rfl rfl rfl rfl rfl rfl id rfl hun2 rfl
                  href0 hcref_lt rfl harL_len harL3 harL4 rfl rfl
                  (hi2_eq ▸ hin 0 (by rw [hnsz2]; decide))
                  (hi2_eq ▸ hin 1 (by rw [hnsz2]; decide))
                  (fun q hq => hout q (hq.elim Or.inl fun h => Or.inr (by rw [hnsz2]; exact h)))
                  (by rw [← hi2_eq, ← hnsz_len, hnsz2]; rfl)
                  hkp.2.2.2.1 hkp.1 rfl hQ hm_f2
          · obtain ⟨_, _, hhdr0_eq, hold_bd, hnsz3, hnsz_lt, hkept_len⟩ :=
              viv_nsz3_facts hcref_lt hcref2_lt hcb.1 h2_eq hold_lt32 hkept_lt hi2_le hi2_nlt
                hnsz_len hnsz0 hnsz1 hnsz2
            exact vs_st32_ck (harL_len.symm ▸ hcref2_lt) (sep5_2 hmL) fun m1 hm1 =>
              vs_st32_ck ((List.length_set ..).trans harL_len |>.symm ▸ hcref1_lt) hm1 fun m2 hm2 =>
              viv_simplify_shrink_wp (h0 := h0) (h2 := h0) (vs0 := vs0) (vs2 := vs0)
                (hdr0 := vs0.arena[cref.toNat]'hcref_lt)
                (old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt) (arL := arL)
                hb0 hlen0 hcw0 hnd0 rfl hl0 hdm0 rfl rfl rfl rfl rfl rfl rfl rfl rfl id rfl
                (fun _ _ => rfl) rfl href0 hgarb0 hcref_lt hcref2_lt hhdr0_eq rfl hold_bd hal_len0
                hnsz3 hnsz_lt ((List.length_set ..).trans ((List.length_set ..).trans harL_len))
                rfl harL_len (fun j hj => by rw [hold32, ← hi2_eq]; exact hin j hj) hout
                hkept_len (hold32 ▸ hkp.2.2.2.1) (hold32 ▸ hkp.1) (hold32 ▸ hkp.2.1)
                rfl hQ (sep5_2u hm2)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
