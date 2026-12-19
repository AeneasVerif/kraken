/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.MoveRedBufferedHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_move_redundant_buffered`
(`Proofs.Collect.kissat_move_redundant_buffered`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.ExtHashMap
open LeanQbe.T
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec` & Separation Micro-Kit -/

private theorem mb_lt32 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)

private theorem mb_lt64 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem mb_le_lt64 {a b : Nat} (hab : a ≤ b) (hb : b < 2 * dimacsBound) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hab (mb_lt64 hb)

private theorem mb_ofNat_succ (w k : Nat) :
    BitVec.ofNat w k + 1#w = BitVec.ofNat w (k + 1) :=
  (BitVec.ofNat_add k 1).symm

private theorem mb_mul4_ofNat (k : Nat) : BitVec.ofNat 64 k * 4#64 = BitVec.ofNat 64 (4 * k) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm, Nat.mul_mod_mod])

private theorem mb_bv32_zext64_eq (x : BitVec 32) : x.setWidth 64 = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [bv32_setWidth64_toNat, bv64_ofNat_toNat (Nat.lt_trans x.isLt (by decide))])

private theorem mb_bv32_zext64_ofNat {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [mb_bv32_zext64_eq, bv32_ofNat_toNat h]

private theorem mb_bv64_trunc32_ofNat {n : Nat} (h : n < 2 ^ 64) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

private theorem mb_bv64_add3_zext (a : Nat) (sz : BitVec 32) :
    BitVec.ofNat 64 a + (3#64 + sz.setWidth 64) = BitVec.ofNat 64 (a + (3 + sz.toNat)) := by
  have h3 : 3#64 + sz.setWidth 64 = BitVec.ofNat 64 (3 + sz.toNat) := by
    rw [mb_bv32_zext64_eq]; exact (BitVec.ofNat_add 3 sz.toNat).symm
  rw [h3]; exact (BitVec.ofNat_add a (3 + sz.toNat)).symm

private theorem mb_bv64_eq_toNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h := congrArg BitVec.toNat heq; rwa [bv64_ofNat_toNat ha, bv64_ofNat_toNat hb] at h

private theorem mb_sub_lt_sub_add {n a d : Nat} (hd : 0 < d) (h : a + d ≤ n) :
    n - (a + d) < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hd) h)
    (Nat.lt_add_of_pos_right hd)

private theorem mb_add2_lt {r sz dst : Nat} (h : r + 3 + sz ≤ dst) : r + 2 < dst :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r)
    (Nat.le_trans (Nat.le_add_right _ _) h)

private theorem mb_add_lt_of_add_le {a k m n : Nat} (hk : k < m) (h : a + m ≤ n) : a + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h

private theorem mb_add3_add_lt {a j sz n : Nat} (hj : j < sz) (h : a + 3 + sz ≤ n) :
    a + 3 + j < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (a + 3)) h

private theorem mb_add1_lt_add3 {a sz n : Nat} (h : a + (3 + sz) ≤ n) : a + 1 < n :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right 3 sz)) a) h

private theorem mb_mid_le_r {mid blen r : Nat} (h : mid + blen = r) : mid ≤ r :=
  h ▸ Nat.le_add_right mid blen

private theorem mb_red_rw_eq {blen clen rwRem redWords : Nat} (hbl : blen ≤ redWords)
    (hstep : clen + rwRem = redWords - blen) : blen + clen + rwRem = redWords := by
  rw [Nat.add_assoc, hstep, Nat.add_sub_of_le hbl]

private theorem mb_irred_rw_eq {blen rwRem redWords : Nat} (hbl : blen ≤ redWords)
    (hstep : rwRem = redWords - blen) : blen + rwRem = redWords := by
  rw [hstep, Nat.add_sub_of_le hbl]

private theorem mb_blen_fit {blen clen rwRem redWords bufLen : Nat}
    (hrw : blen + clen + rwRem = redWords) (hbuf : redWords ≤ bufLen) : blen + clen ≤ bufLen :=
  Nat.le_trans (hrw ▸ Nat.le_add_right (blen + clen) rwRem) hbuf

private theorem mb_not_refInChain_self {ar : List (BitVec 32)} {a r : Nat}
    (h : RefInChain ar a a r) : False :=
  have hb := refInChain_bounds h
  Nat.lt_irrefl a (Nat.lt_of_le_of_lt hb.1 (Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_trans (Nat.le_add_right _ _) hb.2)))

private theorem sep_al {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ (Q ⋆ R)) m := by rw [sep_assoc] at h; exact h

private theorem sep_ar {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ (Q ⋆ R)) m) :
    (P ⋆ Q ⋆ R) m := by rw [← sep_assoc] at h; exact h

private theorem sep_sw {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    (Q ⋆ P) m := by rw [sep_comm] at h; exact h

private theorem sep_mid2 {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ R ⋆ Q) m :=
  sep_ar (sep_mono_r (fun _ => sep_sw) (sep_al h))

private theorem sep_ml {P P' Q : Mem 64 → Prop} (f : ∀ m, P m → P' m) :
    ∀ m, (P ⋆ Q) m → (P' ⋆ Q) m :=
  fun _ => sep_mono f

private theorem sep6_hdr {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m) : (H ⋆ (A ⋆ (V ⋆ (S ⋆ (B ⋆ R))))) m :=
  sep_al (sep_al (sep_al (sep_al h)))

private theorem sep6_ar_to {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m) : (A ⋆ (H ⋆ (V ⋆ (S ⋆ (B ⋆ R))))) m :=
  sep_al (sep_al (sep_al (sep_al (sep_ml (sep_ml (sep_ml (sep_ml (fun _ => sep_sw)))) m h))))

private theorem sep6_ar_from {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (H ⋆ (V ⋆ (S ⋆ (B ⋆ R))))) m) : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m :=
  sep_ml (sep_ml (sep_ml (sep_ml (fun _ => sep_sw)))) m (sep_ar (sep_ar (sep_ar (sep_ar h))))

private theorem sep6_val_to {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m) : (V ⋆ ((H ⋆ A) ⋆ (S ⋆ (B ⋆ R)))) m :=
  sep_al (sep_al (sep_al (sep_ml (sep_ml (sep_ml (fun _ => sep_sw))) m h)))

private theorem sep6_rsn_to {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m) : (S ⋆ ((H ⋆ A ⋆ V) ⋆ (B ⋆ R))) m :=
  sep_al (sep_al (sep_ml (sep_ml (fun _ => sep_sw)) m h))

private theorem sep6_rsn_from {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (S ⋆ ((H ⋆ A ⋆ V) ⋆ (B ⋆ R))) m) : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m :=
  sep_ml (sep_ml (fun _ => sep_sw)) m (sep_ar (sep_ar h))

private theorem sep6_buf_to {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m) : (B ⋆ ((H ⋆ A ⋆ V ⋆ S) ⋆ R)) m :=
  sep_al (sep_ml (fun _ => sep_sw) m h)

private theorem sep6_buf_from {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ ((H ⋆ A ⋆ V ⋆ S) ⋆ R)) m) : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m :=
  sep_ml (fun _ => sep_sw) m (sep_ar h)

private theorem sep6_pass2_in {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m) : (H ⋆ A ⋆ S ⋆ B ⋆ (V ⋆ R)) m :=
  sep_al (sep_ml (fun _ => sep_mid2) m (sep_ml (sep_ml (fun _ => sep_mid2)) m h))

private theorem sep6_pass2_out {H A V S B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ S ⋆ B ⋆ (V ⋆ R)) m) : (H ⋆ A ⋆ V ⋆ S ⋆ B ⋆ R) m :=
  sep_ml (sep_ml (fun _ => sep_mid2)) m (sep_ml (fun _ => sep_mid2) m (sep_ar h))

private theorem mb_init_inv {h : FullHdr} {arPre buf rsns : List (BitVec 32)}
    {bvals : List (BitVec 8)} {hp bufPtr : BitVec 64} {fr dst redWords : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hpre : MoveBufPre h arPre buf rsns bvals fr dst redWords)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena arPre ⋆ array (t := i8) h.values bvals ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) bufPtr buf ⋆ R) m) :
    EndBufInv h arPre bvals rsns hp bufPtr fr dst buf.length redWords R (fr, fr, 0) m :=
  ⟨Nat.add_zero _, Nat.le_refl _, hpre.1, Nat.zero_le _, arPre, buf, rsns, hpre.2.2.1, rfl, rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, .empty, hpre.2.2.2.2.2.2.2.2.2.2.1, .empty, .empty,
    fun _ h => absurd h mb_not_refInChain_self, fun _ h => absurd h mb_not_refInChain_self,
    fun _ _ => (ite_eq_right (fun h1 => Nat.not_lt.mpr h1.1.1 h1.2.1)).mpr rfl,
    fun _ _ hlive hr0_lt _ => absurd hr0_lt (Nat.not_lt.mpr hlive.1), hm⟩

/-! ## 1. Fused `O(1)` Head-Step & Loop Combinators -/

section StepComb
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem mb_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m := by
  refine head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl ?_
  have hbl : h.toBytes.length = 1152 := FullHdr.toBytes_length h
  have h1 : (h.toBytes.take off).length = off :=
    List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff)
  have h2 : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, hbl]; exact Nat.le_sub_of_add_le' hoff)
  have h3 : (h.toBytes.drop (off + 8)).length = 1152 - (off + 8) := by
    rw [List.length_drop, hbl]
  have hle1 : off + (8 + (1152 - (off + 8))) ≤ 2 ^ 64 := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hoff]; decide
  have hle2 : 8 + (1152 - (off + 8)) ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ off) hle1
  have hsplit : h.toBytes =
      h.toBytes.take off ++ ((h.toBytes.drop off).take 8 ++ h.toBytes.drop (off + 8)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hm1 : (Eq ((h.toBytes.take off).At hp) ⋆
      (cell64 (hp + BitVec.ofNat 64 off) val ⋆
        Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8)))) ⋆ R) m := by
    change (Eq (h.toBytes.At hp) ⋆ R) m at hm
    rw [hsplit, Mem.At_append_sep _ _ hp (by rw [List.length_append, h1, h2, h3]; exact hle1),
      Mem.At_append_sep _ _ _ (by rw [h2, h3]; exact hle2),
      h1, h2, hslice, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
    exact hm
  exact wp_load_cell64
    (sep_al (sep_ml (fun _ h => sep_al (sep_ml (fun _ => sep_sw) _ (sep_ar h))) m hm1)) hk

private theorem mb_ld_4hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h.arena h.values h.reason h.cur_vars) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 112#64, ())) fun p1 =>
      .load i64 (.var p1.fst) fun a =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 64#64, ())) fun p2 =>
      .load i64 (.var p2.fst) fun v =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 88#64, ())) fun p3 =>
      .load i64 (.var p3.fst) fun r =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p4 =>
      .load i64 (.var p4.fst) fun cv => k a v r cv) m :=
  mb_ld_hdr (by decide) (FullHdr.slice_arena h) hm <|
    mb_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
    mb_ld_hdr (by decide) (FullHdr.slice_reason h) hm <|
    mb_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm hk

private theorem mb_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := va.ult vb) rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem mb_jnz_ne {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := va != vb) rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem mb_jnz_and_ne0 {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (hT : (va &&& vb) ≠ 0#32 → wp Γ Q X e₁ m)
    (hF : (va &&& vb) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var va, .imm vb, ())) fun p1 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p1.fst, .imm 0#32, ())) fun p2 =>
      .jnz (.var p2.fst) e₁ e₂) m :=
  head_wp_and (va := va) (vb := vb) rfl rfl <|
    head_wp_cmp_ne (va := va &&& vb) (vb := 0#32) rfl rfl <|
    head_wp_jnz (vc := (va &&& vb) != 0#32) rfl
      (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem mb_addr_add_mul4 {base : BitVec 64} {a b : Arg Val i64} {na nb : Nat}
    {k : Tup Val [i64] → Expr Val Cont []}
    (ha : a.val = BitVec.ofNat 64 na) (hb : b.val = BitVec.ofNat 64 nb)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * (na + nb)), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) k) m :=
  head_wp_add ha hb <|
    head_wp_mul (va := BitVec.ofNat 64 na + BitVec.ofNat 64 nb) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) * 4#64) rfl rfl <|
    by rw [← BitVec.ofNat_add, mb_mul4_ofNat]; exact hk

private theorem mb_ld_hdr_sz_clen {arPtr : BitVec 64} {r : Nat}
    {ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 32 → BitVec 32 → Tup Val [i64] → Expr Val Cont []}
    (hr : r < ar.length) (hr2 : r + 2 < ar.length)
    (hm : (array (t := i32) arPtr ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[r]'hr) (ar[r + 2]'hr2) (3#64 + (ar[r + 2]'hr2).setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (BitVec.ofNat 64 r), .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var arPtr, .var p1.fst, ())) fun p2 =>
      .load i32 (.var p2.fst) fun hdr =>
      .let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 r), .imm 2#64, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4#64, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var arPtr, .var p4.fst, ())) fun p5 =>
      .load i32 (.var p5.fst) fun sz =>
      .let_ (Op.mk (.zext 32 64) (.var sz, ())) fun p6 =>
      .let_ (Op.mk (.add i64) (.imm 3#64, .var p6.fst, ())) fun p7 =>
      k hdr sz p7) m :=
  head_wp_mul (va := BitVec.ofNat 64 r) (vb := 4#64) rfl rfl <|
    head_wp_add (va := arPtr) (vb := BitVec.ofNat 64 r * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show arPtr + BitVec.ofNat 64 r * 4#64 = arPtr + BitVec.ofNat 64 (4 * r) by
        rw [mb_mul4_ofNat]) hr hm <|
    mb_addr_add_mul4 rfl rfl <|
    wp_load_array (t := i32) (by decide) rfl hr2 hm <|
    head_wp_zext (va := ar[r + 2]'hr2) rfl (by decide) <|
    head_wp_add (va := 3#64) (vb := (ar[r + 2]'hr2).setWidth 64) rfl rfl hk

private theorem mb_copy_loop_wp {dstPtr srcPtr : BitVec 64} {d0 s0 n : Nat} {clen : BitVec 64}
    {Inv : Nat → Mem 64 → Prop} {cont : Expr Val Cont []}
    (hclen : clen.toNat = n) (hn64 : n < 2 ^ 64)
    (hle : ∀ k mJ, Inv k mJ → k ≤ n) (hinit : Inv 0 m)
    (hstep : ∀ k mJ, k < n → Inv k mJ →
      ∃ srcXs dstXs Rsrc Rdst, ∃ (hs : s0 + k < srcXs.length), d0 + k < dstXs.length ∧
        (array (t := i32) srcPtr srcXs ⋆ Rsrc) mJ ∧ (array (t := i32) dstPtr dstXs ⋆ Rdst) mJ ∧
        ∀ m', (array (t := i32) dstPtr (dstXs.set (d0 + k) (srcXs[s0 + k]'hs)) ⋆ Rdst) m' →
          Inv (k + 1) m')
    (hdone : ∀ mJ, Inv n mJ → wp Γ Q X cont mJ) :
    wp Γ Q X (.group (fun (Js : Tup Cont [[i64]]) => Blocks.cons (fun (p : Tup Val [i64]) =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var clen, ())) fun p1 =>
      .jnz (.var p1.fst)
        (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 d0), .var p.fst, ())) fun p2 =>
        .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4#64, ())) fun p3 =>
        .let_ (Op.mk (.add i64) (.var dstPtr, .var p3.fst, ())) fun p4 =>
        .let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 s0), .var p.fst, ())) fun p5 =>
        .let_ (Op.mk (.mul i64) (.var p5.fst, .imm 4#64, ())) fun p6 =>
        .let_ (Op.mk (.add i64) (.var srcPtr, .var p6.fst, ())) fun p7 =>
        .load i32 (.var p7.fst) fun ld =>
        .store (t := i32) (.var ld) (.var p4.fst)
          (.let_ (Op.mk (.add i64) (.var p.fst, .imm 1#64, ())) fun p8 =>
            .jump Js.fst (.var p8.fst, ())))
        cont) .nil)
      fun Js => .jump Js.fst (.imm 0#64, ())) m := by
  refine wp_while_state1 (t := i64) (α := Nat) (fun k => BitVec.ofNat 64 k) (fun k => n - k) Inv
    (fun _ hJc => head_wp_jump rfl rfl <| hJc 0 m hinit) fun _ k mJ hki ihC => ?_
  dsimp only [Blocks.get_here]
  have hk_le := hle k mJ hki
  have hk_to64 : (BitVec.ofNat 64 k).toNat = k := bv64_ofNat_toNat (Nat.lt_of_le_of_lt hk_le hn64)
  refine mb_jnz_ult (fun hk_raw => ?_) (fun hk_ge =>
    hdone mJ ((Nat.le_antisymm hk_le (by rwa [hk_to64, hclen] at hk_ge)) ▸ hki))
  have hk_lt : k < n := by rwa [hk_to64, hclen] at hk_raw
  obtain ⟨srcXs, dstXs, Rsrc, Rdst, hs, hd, hms, hmd, hnext⟩ := hstep k mJ hk_lt hki
  exact mb_addr_add_mul4 rfl rfl <| mb_addr_add_mul4 rfl rfl <|
    wp_load_array (t := i32) (by decide) rfl hs hms <|
    wp_store_array (t := i32) (by decide) rfl hd hmd fun m' hm' =>
    head_wp_add (va := BitVec.ofNat 64 k) (vb := 1#64) rfl rfl <|
    head_wp_jump rfl rfl <| by
      dsimp only [Arg.val, vals]; rw [mb_ofNat_succ]
      exact ihC (k + 1) m' (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k)) (hnext m' hm')

private theorem mb_st_clr_rsn {base idx : BitVec 64} {hdr : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hn : idx = BitVec.ofNat 64 n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n (hdr &&& ~~~0x00200000#32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.not i32) (.imm 0x00200000#32, ())) fun p3 =>
      .let_ (Op.mk (.and i32) (.var hdr, .var p3.fst, ())) fun p4 =>
      .store (t := i32) (.var p4.fst) (.var p2.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    head_wp_not_bits (va := 0x00200000#32) rfl <|
    head_wp_and (va := hdr) (vb := ~~~0x00200000#32) rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [hn, mb_mul4_ofNat])
      hlt hm hk

private theorem mb_st_rsn_trunc {rsnPtr : BitVec 64} {v32 : BitVec 32} {mid : Nat}
    {rsns : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont []}
    (hmid64 : mid < 2 ^ 64) (hlt : v32.toNat < rsns.length)
    (hm : (array (t := i32) rsnPtr rsns ⋆ R) m)
    (hk : ∀ m', (array (t := i32) rsnPtr (rsns.set v32.toNat (BitVec.ofNat 32 mid)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v32, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var rsnPtr, .var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.trunc 64 32) (.var (BitVec.ofNat 64 mid), ())) fun p4 =>
      .store (t := i32) (.var p4.fst) (.var p3.fst) k) m :=
  head_wp_zext (va := v32) rfl (by decide) <|
    head_wp_mul (va := v32.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := rsnPtr) (vb := v32.setWidth 64 * 4#64) rfl rfl <|
    head_wp_trunc (va := BitVec.ofNat 64 mid) rfl (by decide) <|
    wp_store_array (t := i32) (by decide)
      (by rw [mb_bv32_zext64_eq, mb_mul4_ofNat]; rfl) hlt hm fun m' hm' =>
    hk m' (by rwa [mb_bv64_trunc32_ofNat hmid64] at hm')

private theorem mb_scan_loop_wp {h : FullHdr} {arPre arScan arMap rsns rsnsCurr bufScan :
    List (BitVec 32)} {bvals : List (BitVec 8)} {hp bufPtr : BitVec 64}
    {first_red base r mid dst : Nat} {sz : BitVec 32} {R : Mem 64 → Prop}
    {rs : List Ty} {Js_scan : Cont rs}
    {onHit : Tup Val [i32] → Tup Val [i32] → Expr Val Cont []}
    {onDone : Tup Val [i32] → Tup (Arg Val) rs}
    (hcv_vals : 2 * h.cur_vars.toNat ≤ bvals.length)
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length)
    (hrsns_len : rsnsCurr.length = rsns.length)
    (hmid_le : mid ≤ r) (hr_lt64 : r < 2 ^ 64)
    (hscan_lt : ∀ j < sz.toNat, base + 3 + j < arScan.length)
    (hscan_eq : ∀ j (hj : j < sz.toNat),
      arPre[r + 3 + j]? = some (arScan[base + 3 + j]'(hscan_lt j hj)))
    (hvals_tri : ∀ l < 2 * h.cur_vars.toNat,
      bvals[l]?.getD 0#8 = 0#8 ∨ bvals[l]?.getD 0#8 = 1#8 ∨ bvals[l]?.getD 0#8 = 255#8)
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre bvals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arMap first_red mid r' ∧
        (arMap[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arMap[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena arScan ⋆ array (t := i8) h.values bvals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufScan ⋆ R) m)
    (hHit : ∀ (j : Nat) (hj : j < sz.toNat) (r0s : BitVec 32),
      let lit := arScan[base + 3 + j]'(hscan_lt j hj)
      let v32 := lit >>> (1 : Nat)
      arPre[r + 3 + j]? = some lit → v32.toNat = lit.toNat / 2 → v32.toNat < h.cur_vars.toNat →
      bvals[lit.toNat]? = some 1#8 → rsns[v32.toNat]? = some r0s → r0s.toNat = r →
      wp Γ Q X (onHit (BitVec.ofNat 32 j, ()) (v32, ())) m)
    (hDone : (∀ k < sz.toNat, LitNotHitRsn arPre rsns bvals h.cur_vars.toNat r (r + 3 + k)) →
      Js_scan (vals (onDone (BitVec.ofNat 32 sz.toNat, ()))) m) :
    wp Γ Q X (.group (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p : Tup Val [i32]) =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.fst, .var sz, ())) fun p1 =>
      .jnz (.var p1.fst)
        (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 base), .imm 3#64, ())) fun p2 =>
        .let_ (Op.mk (.zext 32 64) (.var p.fst, ())) fun p3 =>
        .let_ (Op.mk (.add i64) (.var p2.fst, .var p3.fst, ())) fun p4 =>
        .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4#64, ())) fun p5 =>
        .let_ (Op.mk (.add i64) (.var h.arena, .var p5.fst, ())) fun p6 =>
        .load i32 (.var p6.fst) fun ld =>
        .let_ (Op.mk (.lshr i32) (.var ld, .imm 1#32, ())) fun p7 =>
        .group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun _ =>
          .let_ (Op.mk (.add i32) (.var p.fst, .imm 1#32, ())) fun pn =>
          .jump Js.fst (.var pn.fst, ())) .nil)
        fun Jn =>
        .let_ (Op.mk (.zext 32 64) (.var p7.fst, ())) fun p8 =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p8.fst, .var h.cur_vars, ())) fun p9 =>
        .jnz (.var p9.fst)
          (.let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p10 =>
          .let_ (Op.mk (.add i64) (.var h.values, .var p10.fst, ())) fun p11 =>
          .load i8 (.var p11.fst) fun bld =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p12 =>
          .let_ (Op.mk (.sext 8 32) (.var bld, ())) fun p13 =>
          .let_ (Op.mk (.sext 8 32) (.var p12.fst, ())) fun p14 =>
          .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var p13.fst, .var p14.fst, ())) fun p15 =>
          .jnz (.var p15.fst)
            (.let_ (Op.mk (.zext 32 64) (.var p7.fst, ())) fun p16 =>
            .let_ (Op.mk (.mul i64) (.var p16.fst, .imm 4#64, ())) fun p17 =>
            .let_ (Op.mk (.add i64) (.var h.reason, .var p17.fst, ())) fun p18 =>
            .load i32 (.var p18.fst) fun rld =>
            .let_ (Op.mk (.zext 32 64) (.var rld, ())) fun p19 =>
            .let_ (Op.mk (.cmp .eq i64 .bool rfl)
              (.var p19.fst, .var (BitVec.ofNat 64 r), ())) fun p20 =>
            .jnz (.var p20.fst) (onHit p p7) (.jump Jn.fst ()))
            (.jump Jn.fst ()))
          (.jump Jn.fst ()))
        (.jump Js_scan (onDone p))) .nil)
      fun Js => .jump Js.fst (.imm 0#32, ())) m := by
  refine wp_while_state_pure (ts := [i32]) (α := Nat) (fun j => (BitVec.ofNat 32 j, ()))
    (fun j => sz.toNat - j)
    (fun j => j ≤ sz.toNat ∧ ∀ k < j, LitNotHitRsn arPre rsns bvals h.cur_vars.toNat r (r + 3 + k))
    (fun _ hSc => head_wp_jump rfl rfl <| hSc 0
      ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    fun _ j hS ihSc => ?_
  dsimp only [Blocks.get_here]
  have hj_lt32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt hS.1 sz.isLt
  have hj_to32 : (BitVec.ofNat 32 j).toNat = j := bv32_ofNat_toNat hj_lt32
  refine mb_jnz_ult (fun hj_raw => ?_) (fun hj_ge => head_wp_jump rfl rfl <|
    (Nat.le_antisymm hS.1 (hj_to32 ▸ hj_ge)) ▸
      hDone (Nat.le_antisymm hS.1 (hj_to32 ▸ hj_ge) ▸ hS.2))
  have hj_lt : j < sz.toNat := hj_to32 ▸ hj_raw
  have har_lt := hscan_lt j hj_lt
  refine head_wp_add (va := BitVec.ofNat 64 base) (vb := 3#64) rfl rfl <|
    head_wp_zext (va := BitVec.ofNat 32 j) rfl (by decide) <|
    head_wp_add (va := BitVec.ofNat 64 base + 3#64) (vb := (BitVec.ofNat 32 j).setWidth 64)
      rfl rfl <|
    head_wp_mul (va := BitVec.ofNat 64 base + 3#64 + (BitVec.ofNat 32 j).setWidth 64) (vb := 4#64)
      rfl rfl <|
    head_wp_add (va := h.arena)
      (vb := (BitVec.ofNat 64 base + 3#64 + (BitVec.ofNat 32 j).setWidth 64) * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide) (by
      rw [mb_bv32_zext64_ofNat hj_lt32]
      change h.arena + (BitVec.ofNat 64 base + BitVec.ofNat 64 3 + BitVec.ofNat 64 j) * 4#64 = _
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, mb_mul4_ofNat]; rfl) har_lt (sep6_ar_to hm) <|
    head_wp_lshr_imm (va := arScan[base + 3 + j]'har_lt) (c := 1) rfl rfl ?_
  let lit := arScan[base + 3 + j]'har_lt
  let v32 := lit >>> (1 : Nat)
  have hv_nat : v32.toNat = lit.toNat / 2 := bv32_shr1_toNat lit
  have hlit_ar : arPre[r + 3 + j]? = some lit := hscan_eq j hj_lt
  refine wp_join_state_pure (ts := []) (α := Unit) (fun _ => ())
    (fun _ => LitNotHitRsn arPre rsns bvals h.cur_vars.toNat r (r + 3 + j)) ?_ ?_
  · intro _ _ hmiss
    dsimp only [Blocks.get_here]
    refine head_wp_add (va := BitVec.ofNat 32 j) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl ?_
    dsimp only [Arg.val, vals]; rw [mb_ofNat_succ]
    have hs := scanLoopInv_succ (h := h) (mJ := m) hj_lt hS.2 hmiss
    exact ihSc (j + 1) (Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self j)) ⟨hs.2.1, hs.2.2⟩
  · intro _ hJn
    refine head_wp_zext (va := v32) rfl (by decide) <| mb_jnz_ult (fun hv_raw => ?_)
      (fun hv_ge => head_wp_jump rfl rfl <| hJn () (litNotHit_of_ge hlit_ar hv_nat
        (Nat.not_lt.mpr (by rwa [bv32_setWidth64_toNat] at hv_ge))))
    have hv_lt : v32.toNat < h.cur_vars.toNat := by rwa [bv32_setWidth64_toNat] at hv_raw
    have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := lit_div2_lt hv_lt
    have hlit_v : lit.toNat < bvals.length := Nat.lt_of_lt_of_le hlit_lt hcv_vals
    refine head_wp_zext (va := lit) rfl (by decide) <|
      head_wp_add (va := h.values) (vb := lit.setWidth 64) rfl rfl <|
      wp_load_array (t := i8) (by decide)
        (by rw [mb_bv32_zext64_eq]; change h.values + BitVec.ofNat 64 lit.toNat =
          h.values + BitVec.ofNat 64 (1 * lit.toNat); rw [Nat.one_mul]) hlit_v (sep6_val_to hm) <|
      head_wp_trunc (va := 0#32) rfl (by decide) <|
      head_wp_sext (va := bvals[lit.toNat]'hlit_v) rfl (by decide) <|
      head_wp_sext (va := BitVec.setWidth 8 0#32) rfl (by decide) <|
      head_wp_cmp_sgt (va := BitVec.signExtend 32 (bvals[lit.toNat]'hlit_v))
        (vb := BitVec.signExtend 32 (BitVec.setWidth 8 0#32)) rfl rfl <|
      head_wp_jnz rfl (fun hsgt => ?_) (fun hsle => head_wp_jump rfl rfl <| hJn ()
        (end_buf_val_litNotHit hlit_ar hcv_vals hlit_lt hvals_tri hsle))
    have hb_1 : bvals[lit.toNat]? = some 1#8 :=
      end_buf_val_eq_one hcv_vals hlit_lt hvals_tri hsgt
    have hv_rsn : lit.toNat / 2 < rsnsCurr.length :=
      hrsns_len.symm ▸ Nat.lt_of_lt_of_le (hv_nat ▸ hv_lt) hcv_rsn
    refine head_wp_zext (va := v32) rfl (by decide) <|
      head_wp_mul (va := v32.setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.reason) (vb := v32.setWidth 64 * 4#64) rfl rfl <|
      wp_load_array (t := i32) (by decide)
        (by rw [mb_bv32_zext64_eq, hv_nat, mb_mul4_ofNat]; rfl) hv_rsn (sep6_rsn_to hm) <|
      head_wp_zext (va := rsnsCurr[lit.toNat / 2]'hv_rsn) rfl (by decide) <|
      head_wp_cmp_eq (va := (rsnsCurr[lit.toNat / 2]'hv_rsn).setWidth 64)
        (vb := BitVec.ofNat 64 r) rfl rfl <|
      head_wp_jnz (vc := (rsnsCurr[lit.toNat / 2]'hv_rsn).setWidth 64 == BitVec.ofNat 64 r) rfl
        (fun hc_t => ?_) (fun hc_f => head_wp_jump rfl rfl <| hJn ()
          (end_buf_rsn_miss_curr_hc hlit_ar hv_lt hcv_rsn hrsns_len
            (beq_eq_false_iff_ne.mp hc_f) hr_lt64 hrsn_map))
    obtain ⟨r0s, hr0s⟩ := end_buf_rsn_hit_curr_hc hv_lt hcv_rsn hrsns_len hmid_le
      (beq_iff_eq.mp hc_t) hr_lt64 hrsn_map
    exact hHit j hj_lt r0s hlit_ar hv_nat hv_lt hb_1 hr0s.1 hr0s.2

end StepComb

/-! ## 2. Main WP Proof (`kissat_move_redundant_buffered_wp`) -/

public theorem kissat_move_redundant_buffered_wp (Γ : Env)
    (hPass2 : Γ.Has "kissat_move_redundant_pass2" movePass2Spec) :
    ∀ xs m Q X, moveBufSpec xs m Q X →
      Func.wp Γ kissat_move_redundant_buffered_body xs m Q X := by
  rintro ⟨hp, first_red, dst, bufPtr, ⟨⟩⟩ m Q X
    ⟨h, arPre, buf, rsns, bvals, redWords, R, hpre, hm, hQ⟩
  dsimp only [Func.wp, kissat_move_redundant_buffered_body]
  refine mb_ld_4hdr (sep6_hdr hm) ?_
  refine wp_while_state (ts := [i64, i64, i64]) (α := Nat × Nat × Nat)
    (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, ()))
    (fun st => dst.toNat - st.1)
    (EndBufInv h arPre bvals rsns hp bufPtr first_red.toNat dst.toNat buf.length redWords R)
    ?_ ?_
  · intro J hJ
    refine head_wp_jump rfl ?_ (hJ (first_red.toNat, first_red.toNat, 0) m (mb_init_inv hpre hm))
    dsimp only [vals, Arg.val]; rw [BitVec.ofNat_toNat]; rfl
  · rintro J ⟨r, mid, blen⟩ mL hinv ih
    obtain ⟨arCurr, bufCurr, rsnsCurr, hcur⟩ := hinv.2.2.2.2
    dsimp only [Blocks.get_here]
    have hr_lt64 : r < 2 ^ 64 := mb_le_lt64 hinv.2.2.1 hpre.2.1
    have hr_to64 : (BitVec.ofNat 64 r).toNat = r := bv64_ofNat_toNat hr_lt64
    have hmid_le_r : mid ≤ r := mb_mid_le_r hinv.1
    have hmid_lt64 : mid < 2 ^ 64 := Nat.lt_of_le_of_lt hmid_le_r hr_lt64
    have hbl_lt64 : blen < 2 ^ 64 :=
      mb_le_lt64 (Nat.le_trans hinv.2.2.2.1 hpre.2.2.2.1) hpre.2.2.2.2.1
    refine mb_jnz_ult (fun hr_raw => ?_) (fun hr_ge => ?_)
    · have hr_lt : r < dst.toNat := hr_to64 ▸ hr_raw
      obtain ⟨rwRem, hstep⟩ := moveRangeChain_uncons hcur.2.2.2.2.2.2.1 hr_lt
      have hr_lt_ar : r < arCurr.length := hcur.1.symm ▸ hr_lt
      have hr2_lt : r + 2 < dst.toNat := mb_add2_lt hstep.2.2.1
      have hr2_lt_ar : r + 2 < arCurr.length := hcur.1.symm ▸ hr2_lt
      refine mb_ld_hdr_sz_clen hr_lt_ar hr2_lt_ar
        (sep6_ar_to hcur.2.2.2.2.2.2.2.2.2.2.2.2.2) ?_
      dsimp only
      let hdr := arCurr[r]'hr_lt_ar
      let sz := arCurr[r + 2]'hr2_lt_ar
      have hhdr_ar : arPre[r]? = some hdr := by
        rw [← hcur.2.2.2.2.1 r (Nat.le_refl _) hr_lt, List.getElem?_eq_getElem hr_lt_ar]
      have hsz_ar : arPre[r + 2]? = some sz := by
        rw [← hcur.2.2.2.2.1 (r + 2) (Nat.le_add_right r 2) hr2_lt,
          List.getElem?_eq_getElem hr2_lt_ar]
      have hclean : (hdr &&& 0x00880000#32) = 0#32 := by
        have h1 := hstep.1; rwa [hhdr_ar, Option.getD_some] at h1
      have hsz3 : 3 ≤ sz.toNat := by have h1 := hstep.2.1; rwa [hsz_ar, Option.getD_some] at h1
      have hfit : r + 3 + sz.toNat ≤ dst.toNat := by
        have h1 := hstep.2.2.1; rwa [hsz_ar, Option.getD_some] at h1
      have hfit' : r + (3 + sz.toNat) ≤ dst.toNat := Nat.add_assoc r 3 sz.toNat ▸ hfit
      have hmv_rem'' : MoveRangeChain arPre (r + (3 + sz.toNat)) dst.toNat rwRem := by
        have h1 := hstep.2.2.2.2; rw [hsz_ar, Option.getD_some] at h1; rwa [← Nat.add_assoc]
      have hclen_pos : 0 < 3 + sz.toNat :=
        Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right 3 sz.toNat)
      have hclen64 : 3 + sz.toNat < 2 ^ 64 :=
        mb_le_lt64 (Nat.le_trans (Nat.le_add_left _ r) hfit') hpre.2.1
      have hr_32 : r < 2 ^ 32 := Nat.lt_trans hr_lt (mb_lt32 hpre.2.1)
      refine wp_join_state (ts := [i64, i64]) (α := Nat × Nat)
        (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ()))
        (fun st mNext => EndBufInv h arPre bvals rsns hp bufPtr
          first_red.toNat dst.toNat buf.length redWords R (r + (3 + sz.toNat), st.1, st.2) mNext)
        ?_ ?_
      · rintro _ ⟨mid', blen'⟩ mNext hinvN
        dsimp only [Blocks.get_here]
        refine head_wp_add (va := BitVec.ofNat 64 r) (vb := 3#64 + sz.setWidth 64) rfl rfl <|
          head_wp_jump rfl rfl ?_
        dsimp only [Arg.val, vals]; rw [mb_bv64_add3_zext r sz]
        exact ih (r + (3 + sz.toNat), mid', blen') mNext (mb_sub_lt_sub_add hclen_pos hfit') hinvN
      · intro Js_next hJs_next
        refine mb_jnz_and_ne0 (fun hred => ?_) (fun hirred => ?_)
        · change (hdr &&& 0x00400000#32) ≠ 0#32 at hred
          have hrw_eq : blen + (3 + sz.toNat) + rwRem = redWords := by
            have h1 := hstep.2.2.2.1
            rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some, ite_eq_left hred] at h1
            exact mb_red_rw_eq hinv.2.2.2.1 h1
          have hbl_fit : blen + (3 + sz.toNat) ≤ buf.length := mb_blen_fit hrw_eq hpre.2.2.2.1
          refine mb_copy_loop_wp
            (Inv := RedCopyInv h arPre arCurr bufCurr rsnsCurr bvals hp bufPtr r blen buf.length
              (3 + sz.toNat) R)
            (bv64_add3_zext_toNat sz) hclen64 (fun _ _ hi => hi.1)
            ⟨Nat.zero_le _, bufCurr, hcur.2.1, fun _ _ => rfl,
              fun _ hk => absurd hk (Nat.not_lt_zero _), hcur.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            (fun k _ hk_lt hci => by
              obtain ⟨bufC, hbc⟩ := hci.2
              have hbk_lt : blen + k < bufC.length :=
                hbc.1.symm ▸ mb_add_lt_of_add_le hk_lt hbl_fit
              have hrk_lt : r + k < arCurr.length :=
                hcur.1.symm ▸ mb_add_lt_of_add_le hk_lt hfit'
              have hv_eq : arPre[r + k]? = some (arCurr[r + k]'hrk_lt) := by
                rw [← hcur.2.2.2.2.1 (r + k) (Nat.le_add_right r k)
                  (mb_add_lt_of_add_le hk_lt hfit'), List.getElem?_eq_getElem hrk_lt]
              have hcs := end_buf_red_copy_step hbc.1 rfl hbk_lt hv_eq hbc.2.1 hbc.2.2.1
              exact ⟨arCurr, bufC, _, _, hrk_lt, hbk_lt, sep6_ar_to hbc.2.2.2,
                sep6_buf_to hbc.2.2.2, fun _ hm' =>
                  ⟨Nat.succ_le_of_lt hk_lt, _, hcs.1, hcs.2.1, hcs.2.2, sep6_buf_from hm'⟩⟩)
            fun mJ hci => ?_
          obtain ⟨bufC, hbc⟩ := hci.2
          refine wp_join0
            (RedHdrPost h arPre arCurr bufCurr rsns rsnsCurr bvals hp bufPtr
              first_red.toNat r dst.toNat blen buf.length (3 + sz.toNat) R) ?_ ?_
          · intro _ mNext hpost
            obtain ⟨buf', hbp⟩ := hpost
            dsimp only [Blocks.get_here]
            refine head_wp_add (va := BitVec.ofNat 64 blen) (vb := 3#64 + sz.setWidth 64)
              rfl rfl <| head_wp_jump rfl rfl ?_
            dsimp only [Arg.val, vals]; rw [mb_bv64_add3_zext blen sz]
            exact hJs_next (mid, blen + (3 + sz.toNat)) mNext
              (end_buf_red_step_inv hpre.2.2.2.2.2.1 hpre.2.2.2.2.1
                hpre.2.2.2.2.2.2.2.2.2.2.2.2 hpre.2.1 hinv.1 hinv.2.1 hinv.2.2.2.1 hcur.1
                hcur.2.1 hcur.2.2.1 hcur.2.2.2.1 hcur.2.2.2.2.1 hcur.2.2.2.2.2.1
                hcur.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.1
                hcur.2.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.2.1
                hcur.2.2.2.2.2.2.2.2.2.2.2.2.1 hhdr_ar hsz_ar hclean hred hsz3 hfit hmv_rem''
                hrw_eq hbp.1 hbp.2.1 hbp.2.2.1 hbp.2.2.2.1 hbp.2.2.2.2.1 hbp.2.2.2.2.2.1
                hbp.2.2.2.2.2.2.1 hbp.2.2.2.2.2.2.2)
          · intro _ hJs_r
            have hbl_lt_buf : blen < buf.length :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hclen_pos) hbl_fit
            have hbl_lt : blen < bufC.length := hbc.1.symm ▸ hbl_lt_buf
            have hbufC_hdr : bufC[blen]? = some hdr := by
              have h0 := hbc.2.2.1 0 hclen_pos
              rw [Nat.add_zero, Nat.add_zero] at h0; rw [h0, hhdr_ar]
            refine mb_jnz_and_ne0 (fun hfl_ne => ?_) (fun hfl_eq => head_wp_jump rfl rfl <|
              hJs_r mJ (end_buf_red_clr_zero hbc.1 hbl_lt hclean hred hfl_eq hhdr_ar
                hbufC_hdr hbc.2.1 (fun k _ hk2 => hbc.2.2.1 k hk2) hbc.2.2.2))
            refine wp_join_group (ts := [i32, Ty.bool])
              (RedScanPost h arPre arCurr bufCurr rsns rsnsCurr bvals hp bufPtr
                first_red.toNat r dst.toNat blen buf.length (3 + sz.toNat) hdr R) ?_ ?_
            · rintro _ ⟨_, found, ⟨⟩⟩ mF hsp
              obtain ⟨bufF, hbf⟩ := hsp
              dsimp only [Blocks.get_here]
              exact wp_join0
                (RedHdrPost h arPre arCurr bufCurr rsns rsnsCurr bvals hp bufPtr
                  first_red.toNat r dst.toNat blen buf.length (3 + sz.toNat) R)
                (fun _ mN hp => head_wp_jump rfl rfl (hJs_r mN hp))
                fun _ hJ3 => head_wp_jnz (vc := found) rfl
                  (fun hf => head_wp_jump rfl rfl <| hJ3 mF (end_buf_red_found_true hclean hred
                    hfl_ne hbf.1 hbf.2.1 hbf.2.2.1 hbf.2.2.2.1 (hbf.2.2.2.2.1 hf)
                    hbf.2.2.2.2.2.2))
                  fun hf => mb_st_clr_rsn rfl (hbf.1.symm ▸ hbl_lt_buf)
                    (sep6_buf_to hbf.2.2.2.2.2.2) fun mF' hmF' => head_wp_jump rfl rfl <|
                    hJ3 mF' (end_buf_red_clr_post hbf.1 (hbf.1.symm ▸ hbl_lt_buf) hclean hred
                      hbf.2.1 hbf.2.2.2.1 (hbf.2.2.2.2.2.1 hf).2 (sep6_buf_from hmF'))
            · intro Js_scan hJs_scan
              exact mb_scan_loop_wp (arMap := arCurr) hpre.2.2.2.2.2.2.1
                hpre.2.2.2.2.2.2.2.2.1 hcur.2.2.1 hmid_le_r hr_lt64
                (fun j hj => hcur.1.symm ▸ mb_add3_add_lt hj hfit)
                (fun j hj => by
                  rw [← hcur.2.2.2.2.1 (r + 3 + j)
                    (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ _))
                    (mb_add3_add_lt hj hfit), List.getElem?_eq_getElem])
                hpre.2.2.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.2.1 hbc.2.2.2
                (fun j hj r0s hlit_ar hv_nat hv_lt hb_1 hr0s_eq hr0s_n =>
                  mb_addr_add_mul4 rfl rfl <|
                    wp_store_array (t := i32) (by decide) rfl
                      (hbc.1.symm ▸ mb_add1_lt_add3 hbl_fit) (sep6_buf_to hbc.2.2.2)
                      fun mF hmF => head_wp_jump rfl rfl <| hJs_scan _ mF
                        (end_buf_red_hit_buf hbl_fit hsz3 hfit
                          (Nat.le_trans hinv.2.1 hmid_le_r) hr_lt hr_32 hhdr_ar hsz_ar hclean
                          hfl_ne hj hlit_ar hv_nat hv_lt hb_1 hr0s_eq hr0s_n hcur.2.2.2.2.2.1
                          hbc.1 hbc.2.1 hbufC_hdr hbc.2.2.1 (sep6_buf_from hmF)))
                fun hno => hJs_scan _ mJ
                  (end_buf_red_none_scan rfl hsz_ar hno hbc.1 hbc.2.1 hbufC_hdr hbc.2.2.1
                    hbc.2.2.2)
        · have hrw_eq : blen + rwRem = redWords := by
            have h1 := hstep.2.2.2.1
            rw [hhdr_ar, Option.getD_some, ite_eq_right (fun h => h hirred), Nat.zero_add] at h1
            exact mb_irred_rw_eq hinv.2.2.2.1 h1
          refine wp_join0
            (IrredPost h arPre arCurr bufCurr rsns rsnsCurr bvals hp bufPtr
              first_red.toNat r mid dst.toNat (3 + sz.toNat) hdr R) ?_ ?_
          · intro _ mI hpost
            obtain ⟨ar', rsns', hip⟩ := hpost
            dsimp only [Blocks.get_here]
            have hmid_lt_ar : mid < ar'.length := hip.1.symm ▸ Nat.lt_of_le_of_lt hmid_le_r hr_lt
            refine mb_st_clr_rsn rfl hmid_lt_ar (sep6_ar_to hip.2.2.2.2.2.2.2) fun mI' hmI' =>
              head_wp_add (va := BitVec.ofNat 64 mid) (vb := 3#64 + sz.setWidth 64) rfl rfl <|
              head_wp_jump rfl rfl ?_
            have ha := end_buf_irred_ar_set (hdr := hdr) hip.1 hmid_lt_ar
              (Nat.lt_of_le_of_lt hmid_le_r (Nat.lt_add_of_pos_right hclen_pos))
              hip.2.1 hip.2.2.1 hip.2.2.2.2.1
            dsimp only [Arg.val, vals]; rw [mb_bv64_add3_zext mid sz]
            exact hJs_next (mid + (3 + sz.toNat), blen) mI'
              (end_buf_irred_step_inv hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.2.2 hpre.2.1
                hinv.1 hinv.2.1 hinv.2.2.2.1 hcur.1 hcur.2.1 hcur.2.2.1 hcur.2.2.2.1 hcur.2.2.2.2.1
                hcur.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.1
                hcur.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.2.1
                hcur.2.2.2.2.2.2.2.2.2.2.2.2.1 hhdr_ar hsz_ar hclean hirred hsz3 hfit hmv_rem''
                hrw_eq ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 hip.2.2.2.2.2.1 hip.2.2.2.2.2.2.1
                (sep6_ar_from hmI'))
          · intro _ hJs_i
            refine mb_jnz_ne (fun hmid_ne_bv => ?_) (fun hmid_eq_bv =>
              head_wp_jump rfl rfl <| hJs_i mL (end_buf_irred_id_post hcur.1 hcur.2.2.1 hr_lt hfit
                (mb_bv64_eq_toNat hmid_lt64 hr_lt64 hmid_eq_bv) hhdr_ar hcur.2.2.2.2.1
                hcur.2.2.2.2.2.2.2.2.2.2.2.2.2))
            have hmid_lt_r : mid < r :=
              Nat.lt_of_le_of_ne hmid_le_r fun he => hmid_ne_bv (congrArg (BitVec.ofNat 64) he)
            refine mb_copy_loop_wp
              (Inv := IrredCopyInv h arPre arCurr bufCurr rsnsCurr bvals hp bufPtr r mid dst.toNat
                (3 + sz.toNat) R)
              (bv64_add3_zext_toNat sz) hclen64 (fun _ _ hi => hi.1)
              ⟨Nat.zero_le _, arCurr, hcur.1, fun _ _ => rfl, fun _ _ _ => rfl,
                fun i hi _ hi3 => hcur.2.2.2.2.1 i (Nat.add_zero r ▸ hi) hi3,
                fun _ hk => absurd hk (Nat.not_lt_zero _), hcur.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              (fun k _ hk_lt hci => by
                obtain ⟨arC, hac⟩ := hci.2
                have hrk_lt_dst : r + k < dst.toNat := mb_add_lt_of_add_le hk_lt hfit'
                have hrk_lt : r + k < arC.length := hac.1.symm ▸ hrk_lt_dst
                have hmk_lt : mid + k < arC.length :=
                  Nat.lt_trans (Nat.add_lt_add_right hmid_lt_r k) hrk_lt
                have harj_val : arPre[r + k]? = some (arC[r + k]'hrk_lt) := by
                  rw [← hac.2.2.2.1 (r + k) (Nat.le_refl _)
                    (Nat.add_lt_add_left hk_lt r) hrk_lt_dst, List.getElem?_eq_getElem hrk_lt]
                have hcs := end_buf_irred_copy_step_r hac.1 hmk_lt hmid_lt_r hk_lt harj_val
                  hac.2.1 hac.2.2.1 hac.2.2.2.1 hac.2.2.2.2.1
                exact ⟨arC, arC, _, _, hrk_lt, hmk_lt, sep6_ar_to hac.2.2.2.2.2,
                  sep6_ar_to hac.2.2.2.2.2, fun _ hm' =>
                    ⟨Nat.succ_le_of_lt hk_lt, _, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1,
                      hcs.2.2.2.2, sep6_ar_from hm'⟩⟩)
              fun mJ hci => ?_
            obtain ⟨arC, hac⟩ := hci.2
            have harC_hdr : arC[mid]? = some hdr := by
              have h0 := hac.2.2.2.2.1 0 hclen_pos
              rw [Nat.add_zero, Nat.add_zero] at h0; rw [h0, hhdr_ar]
            refine wp_join0
              (IrredRsnPost h arPre arC bufCurr rsns rsnsCurr bvals hp bufPtr
                first_red.toNat r mid dst.toNat R) ?_ ?_
            · intro _ mNext hrs
              obtain ⟨rsns', hrp⟩ := hrs
              exact head_wp_jump rfl rfl (hJs_i mNext ⟨arC, rsns', hac.1, hac.2.1, hac.2.2.1,
                harC_hdr, fun k _ hk2 => hac.2.2.2.2.1 k hk2, hrp.1, hrp.2.1, hrp.2.2⟩)
            · intro _ hJs_r
              refine mb_jnz_and_ne0 (fun hfl_ne => ?_) (fun hfl_eq =>
                head_wp_jump rfl rfl <| hJs_r mJ ⟨rsnsCurr, hcur.2.2.1, Or.inr ⟨rfl,
                  fun v _ hml hrs_n => absurd hfl_eq (by
                    have h1 := hml.2.2.2.1; rwa [hrs_n, hhdr_ar, Option.getD_some] at h1)⟩,
                  hac.2.2.2.2.2⟩)
              exact wp_join_group (ts := [i32])
                (fun _ mR => IrredRsnPost h arPre arC bufCurr rsns rsnsCurr bvals hp bufPtr
                  first_red.toNat r mid dst.toNat R mR)
                (fun _ _ mR hp => head_wp_jump rfl rfl (hJs_r mR hp))
                fun Js_scan hJs_scan => mb_scan_loop_wp (arMap := arCurr) hpre.2.2.2.2.2.2.1
                  hpre.2.2.2.2.2.2.2.2.1 hcur.2.2.1 hmid_le_r hr_lt64
                  (fun j hj => Nat.lt_of_le_of_lt
                    (Nat.add_le_add_right (Nat.add_le_add_right hmid_le_r 3) j)
                    (hac.1.symm ▸ mb_add3_add_lt hj hfit))
                  (fun j hj => by
                    have h1 := hac.2.2.2.2.1 (3 + j) (Nat.add_lt_add_left hj 3)
                    rw [← Nat.add_assoc mid 3 j, ← Nat.add_assoc r 3 j,
                      List.getElem?_eq_getElem] at h1
                    exact h1.symm)
                  hpre.2.2.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.2.1 hac.2.2.2.2.2
                  (fun j hj r0s hlit_ar hv_nat hv_lt hb_1 hr0s_eq hr0s_n =>
                    mb_st_rsn_trunc hmid_lt64
                      (hcur.2.2.1.symm ▸ Nat.lt_of_lt_of_le hv_lt hpre.2.2.2.2.2.2.2.2.1)
                      (sep6_rsn_to hac.2.2.2.2.2)
                      fun mR hmR => head_wp_jump rfl rfl <| hJs_scan _ mR
                        (end_buf_irred_hit_rsn hcur.2.2.2.2.2.1 hhdr_ar hsz_ar hclean hfl_ne
                          hsz3 hfit (Nat.le_trans hinv.2.1 hmid_le_r) hr_lt hr_32 hj hlit_ar
                          hv_nat hv_lt hb_1 hr0s_eq hr0s_n hcur.2.2.1 (sep6_rsn_from hmR)))
                  fun hno => hJs_scan _ mJ
                    (end_buf_irred_none_scan rfl hsz_ar hno hcur.2.2.1 hac.2.2.2.2.2)
    · have hr_eq : r = dst.toNat := Nat.le_antisymm hinv.2.2.1 (hr_to64 ▸ hr_ge)
      subst hr_eq
      have hmid_64 : (BitVec.ofNat 64 mid).toNat = mid := bv64_ofNat_toNat hmid_lt64
      have hbl_64 : (BitVec.ofNat 64 blen).toNat = blen := bv64_ofNat_toNat hbl_lt64
      have hm_p2 : MovePass2Pre h arCurr bufCurr rsnsCurr (BitVec.ofNat 64 mid).toNat
          (BitVec.ofNat 64 blen).toNat dst.toNat := by
        rw [hmid_64, hbl_64]
        exact end_buf_exit_to_pass2_pre hinv.1 hpre.2.1 (hcur.2.1.symm ▸ hpre.2.2.2.2.1) hcur.1
          (hcur.2.1.symm ▸ Nat.le_trans hinv.2.2.2.1 hpre.2.2.2.1)
          (hcur.2.2.1.symm ▸ hpre.2.2.2.2.2.2.2.2.1)
          (hcur.2.2.1.symm ▸ hpre.2.2.2.2.2.2.2.2.2.1) hcur.2.2.2.2.2.2.2.2.1
      refine head_wp_call_ret
        (vs := (hp, BitVec.ofNat 64 mid, BitVec.ofNat 64 blen, dst, bufPtr, ()))
        (outPost := fun _ m' => Q () m') rfl rfl
        (hPass2 _ mL _ X ⟨h, arCurr, bufCurr, rsnsCurr, array (t := i8) h.values bvals ⋆ R,
          hm_p2, sep6_pass2_in hcur.2.2.2.2.2.2.2.2.2.2.2.2.2,
          fun arOut rsnsOut m' hp2_post hm' => ?_⟩)
      rw [hmid_64, hbl_64] at hp2_post
      have hbuf_post := end_buf_exit_to_pass2_post hpre.2.2.2.2.2.1 hinv.2.1 hinv.1 hpre.2.1
        hcur.2.2.1 hcur.2.2.2.1 hcur.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.1
        hcur.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.1 hcur.2.2.2.2.2.2.2.2.2.2.2.1
        hcur.2.2.2.2.2.2.2.2.2.2.2.2.1 hp2_post
      rw [hmid_64] at hm'
      exact hQ arOut bufCurr rsnsOut mid m' ⟨hbuf_post.1, hcur.2.1, hbuf_post.2.2⟩
        (sep6_pass2_out hm')

end LeanQbe.T.Examples.Kissat.Proofs.Collect
