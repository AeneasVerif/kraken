/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness of `kissat_cong_save_clear_bins`
(`Proofs.Congruence.kissat_cong_save_clear_bins`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 0. Pure Arithmetic, BitVec, Separation & Memory Abstractions -/

private theorem bv64_ofNat_toNat' {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv64_trunc32_toNat' {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

private theorem bv64_add_toNat' {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_shl1_toNat' {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv64_mul4_eq' (a : BitVec 64) : BitVec.ofNat 64 (4 * a.toNat) = a * 4#64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem scb_lt_2p64 {a n : Nat} (ha : a ≤ n) (hn : n < 2 ^ 61) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha (Nat.lt_trans hn (by decide))

private theorem scb_ofNat_succ (k : Nat) : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) :=
  (BitVec.ofNat_add k 1).symm

private theorem scb_ofNat_add2 (k : Nat) : BitVec.ofNat 64 k + 2 = BitVec.ofNat 64 (k + 2) :=
  (BitVec.ofNat_add k 2).symm

private theorem scb_2mul_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * a + 1)) h1

private theorem scb_shl1_toNat {l : Nat} (hl : 2 * l < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := by
  have h64 : (BitVec.ofNat 64 l).toNat = l :=
    bv64_ofNat_toNat' (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by decide)) hl)
  rw [bv64_shl1_toNat' (h64.symm ▸ hl), h64]

private theorem scb_shl1_add1_toNat {l : Nat} (hl : 2 * l + 1 < 2 ^ 64) :
    ((BitVec.ofNat 64 l <<< 1) + 1#64).toNat = 2 * l + 1 := by
  have h0 : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := scb_shl1_toNat (Nat.lt_of_succ_lt hl)
  rw [bv64_add_toNat' (b := 1#64) (h0.symm ▸ hl), h0]; rfl

private theorem scb_sub_lt {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab

private theorem scb_even_add2 {n : Nat} (h : n % 2 = 0) : (n + 2) % 2 = 0 := by
  rw [Nat.add_mod, h]

private theorem sep_in1 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (B ⋆ (A ⋆ R)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_in2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_in1 (sep_mono_r (fun _ => sep_in1) h)

private theorem sep_out2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_in1) (sep_in1 h)

private theorem sep_in3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_in1 (sep_mono_r (fun _ => sep_in2) h)

private theorem sep_in4 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m :=
  sep_in1 (sep_mono_r (fun _ => sep_in3) h)

private theorem sep_out4 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_out2)) (sep_mono_r (fun _ => sep_in1) (sep_in1 h))

private theorem sep_in5 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) m) : (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m :=
  sep_in1 (sep_mono_r (fun _ => sep_in4) h)

private theorem sep_out5 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) m :=
  sep_mono_r (fun _ => sep_out4) (sep_in1 h)

private noncomputable def ScbHdr (h : FullHdr) (nb_bin oom : BitVec 64) : FullHdr :=
  (h.set_num_binary nb_bin).set_oom oom

private def ScbMem (hp buf_p : BitVec 64) (h0 h : FullHdr)
    (vs_v : List (BitVec 8)) (wv wstk : List (BitVec 32))
    (lm : List (BitVec 8)) (buf : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    (array (t := i8) h0.values vs_v ⋆
      (array (t := i32) h0.watch_vec wv ⋆
        (array (t := i32) h0.watch_stk wstk ⋆
          (array (t := i8) h0.lit_mark lm ⋆
            (array (t := i32) buf_p buf ⋆ R)))))) m

/-! ## 1. O(1) Head-Step Primitives & Fused Control Combinators -/

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem scb_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem scb_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem scb_addr32 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  congr 1; rw [← bv64_mul4_eq' idx, hn]; rfl

private theorem scb_addr8 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, ← hn, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

private theorem scb_ld_u32 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hv : xs[n]'hlt = v)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (scb_addr32 hn) hlt hm (hv.symm ▸ hk)

private theorem scb_st_u32 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (scb_addr32 hn) hlt hm hk

private theorem scb_st_u32_trunc {R : Mem 64 → Prop} {base idx x : BitVec 64}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n (x.setWidth 32)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .let_ (Op.mk (.trunc 64 32) (.var x, ())) fun v32 =>
      .store (t := i32) (.var v32.fst) (.var p.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) (scb_addr32 hn) hlt hm hk

private theorem scb_ld_u8 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 8)}
    {n : Nat} {k : BitVec 8 → Expr Val Cont [i64]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.fst) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (scb_addr8 hn) hlt hm hk

private theorem scb_st_u8_trunc {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 8)}
    {n : Nat} {c : BitVec 32} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set n (c.setWidth 8)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .let_ (Op.mk (.trunc 32 8) (.imm c, ())) fun v8 =>
      .store (t := i8) (.var v8.fst) (.var p.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (scb_addr8 hn) hlt hm hk

private theorem scb_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem scb_jnz_ult_true {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hlt : a.val.toNat < b.val.toNat) (hT : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  scb_jnz_ult (fun _ => hT) (fun hge => absurd hlt (Nat.not_lt.mpr hge))

private theorem scb_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem scb_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem scb_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

/-- Fused 1-arg `while (i < lim)` eliminating `Blocks.get_here`, `jnz_ult`, and entry `jump`. -/
private theorem scb_while1_ult {α : Type} {limV : BitVec 64} {lim : Nat}
    {initArg : Arg Val i64}
    {body : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont [i64]}
    {exitE : Tup Val [i64] → Expr Val Cont [i64]}
    (idx : α → Nat) (Inv : α → Mem 64 → Prop) (st0 : α)
    (hlim : limV.toNat = lim) (hlim64 : lim < 2 ^ 64)
    (hinit : initArg.val = BitVec.ofNat 64 (idx st0)) (hInv0 : Inv st0 m)
    (hle : ∀ st m', Inv st m' → idx st ≤ lim)
    (hstep : ∀ (J : Cont [i64]) st m', Inv st m' → idx st < lim →
      (∀ st' m'', idx st < idx st' → Inv st' m'' → J (BitVec.ofNat 64 (idx st'), ()) m'') →
      wp Γ Q X (body (J, ()) (BitVec.ofNat 64 (idx st), ())) m')
    (hexit : ∀ st m', Inv st m' → idx st = lim →
      wp Γ Q X (exitE (BitVec.ofNat 64 (idx st), ())) m') :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var limV, ())) fun c =>
        .jnz (.var c.fst) (body Js p) (exitE p)) .nil)
      (fun Js => .jump Js.fst (initArg, ()))) m :=
  wp_loop_group (fun n xs m' => ∃ st, xs = (BitVec.ofNat 64 (idx st), ()) ∧ lim - idx st = n ∧
      Inv st m')
    (fun J _ _ m' ih ⟨st, hxs, hμ, hI⟩ => hxs ▸ by
      have hst_le : idx st ≤ lim := hle st m' hI
      have h64 : (BitVec.ofNat 64 (idx st)).toNat = idx st :=
        bv64_ofNat_toNat' (Nat.lt_of_le_of_lt hst_le hlim64)
      exact scb_jnz_ult
        (fun hlt => hstep J st m' hI (h64 ▸ hlim ▸ hlt) fun st' m'' hgt hI' =>
          ih (lim - idx st') (BitVec.ofNat 64 (idx st'), ()) m''
            (hμ ▸ scb_sub_lt hgt (hle st' m'' hI')) ⟨st', rfl, rfl, hI'⟩)
        (fun hge => hexit st m' hI (Nat.le_antisymm hst_le (h64 ▸ hlim ▸ hge))))
    (fun _ hJ => head_wp_jump rfl (congrArg (·, ()) hinit)
      (hJ (lim - idx st0) (BitVec.ofNat 64 (idx st0), ()) m ⟨st0, rfl, rfl, hInv0⟩))

/-- Fused 2-arg `while (b < lim)` eliminating `Blocks.get_here`, `jnz_ult`, and entry `jump`. -/
private theorem scb_while2_ult {α : Type} {limV : BitVec 64} {lim : Nat}
    {initA initB : Arg Val i64}
    {body : Tup Cont [[i64, i64]] → Tup Val [i64, i64] → Expr Val Cont [i64]}
    {exitE : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (idxA idxB : α → Nat) (Inv : α → Mem 64 → Prop) (st0 : α)
    (hlim : limV.toNat = lim) (hlim64 : lim < 2 ^ 64)
    (hinitA : initA.val = BitVec.ofNat 64 (idxA st0))
    (hinitB : initB.val = BitVec.ofNat 64 (idxB st0)) (hInv0 : Inv st0 m)
    (hle : ∀ st m', Inv st m' → idxB st ≤ lim)
    (hstep : ∀ (J : Cont [i64, i64]) st m', Inv st m' → idxB st < lim →
      (∀ st' m'', idxB st < idxB st' → Inv st' m'' →
        J (BitVec.ofNat 64 (idxA st'), BitVec.ofNat 64 (idxB st'), ()) m'') →
      wp Γ Q X (body (J, ()) (BitVec.ofNat 64 (idxA st), BitVec.ofNat 64 (idxB st), ())) m')
    (hexit : ∀ st m', Inv st m' → idxB st = lim →
      wp Γ Q X (exitE (BitVec.ofNat 64 (idxA st), BitVec.ofNat 64 (idxB st), ())) m') :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.snd.fst, .var limV, ())) fun c =>
        .jnz (.var c.fst) (body Js p) (exitE p)) .nil)
      (fun Js => .jump Js.fst (initA, initB, ()))) m :=
  wp_loop_group (fun n xs m' => ∃ st,
      xs = (BitVec.ofNat 64 (idxA st), BitVec.ofNat 64 (idxB st), ()) ∧
      lim - idxB st = n ∧ Inv st m')
    (fun J _ _ m' ih ⟨st, hxs, hμ, hI⟩ => hxs ▸ by
      have hst_le : idxB st ≤ lim := hle st m' hI
      have h64 : (BitVec.ofNat 64 (idxB st)).toNat = idxB st :=
        bv64_ofNat_toNat' (Nat.lt_of_le_of_lt hst_le hlim64)
      exact scb_jnz_ult
        (fun hlt => hstep J st m' hI (h64 ▸ hlim ▸ hlt) fun st' m'' hgt hI' =>
          ih (lim - idxB st') (BitVec.ofNat 64 (idxA st'), BitVec.ofNat 64 (idxB st'), ()) m''
            (hμ ▸ scb_sub_lt hgt (hle st' m'' hI')) ⟨st', rfl, rfl, hI'⟩)
        (fun hge => hexit st m' hI (Nat.le_antisymm hst_le (h64 ▸ hlim ▸ hge))))
    (fun _ hJ => head_wp_jump rfl (by dsimp only [vals]; rw [hinitA, hinitB])
      (hJ (lim - idxB st0) (BitVec.ofNat 64 (idxA st0), BitVec.ofNat 64 (idxB st0), ()) m
        ⟨st0, rfl, rfl, hInv0⟩))

/-- Generic state-indexed join eliminating `Blocks.get_here`. -/
private theorem scb_join {ts : List Ty} {α : Type}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont [i64]}
    {entry : Tup Cont [ts] → Expr Val Cont [i64]}
    (proj : α → Tup Val ts) (Inv : α → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) st m', Inv st m' → wp Γ Q X (body (J, ()) (proj st)) m')
    (hentry : ∀ J : Cont ts, (∀ st m', Inv st m' → J (proj st) m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun Js => .cons (body Js) .nil) entry) m :=
  wp_join_group (fun xs m' => ∃ st, proj st = xs ∧ Inv st m')
    (fun J _ m' ⟨st, hxs, hI⟩ => hxs ▸ hbody J st m' hI)
    (fun J hJ => hentry J fun st m' hI => hJ (proj st) m' ⟨st, rfl, hI⟩)

/-- Memory-preserving 0-ary join (`Js_dec`, `Js_m`). -/
private theorem scb_join0_eq {body : Tup Cont [[]] → Tup Val [] → Expr Val Cont [i64]}
    {entry : Tup Cont [[]] → Expr Val Cont [i64]}
    (hbody : ∀ J : Cont [], wp Γ Q X (body (J, ()) ()) m)
    (hentry : ∀ J : Cont [], J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun Js => .cons (body Js) .nil) entry) m :=
  wp_join_group (fun _ m' => m = m') (fun J _ _ hm' => hm' ▸ hbody J)
    (fun J hJ => hentry J (hJ () m rfl))

/-- Compound prologue: `nlits, vals, wvec, wstk, lm` header loads. -/
private theorem scb_prologue_wp {h : FullHdr} {hp buf_p : BitVec 64}
    {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : ScbMem hp buf_p h h vs_v wv wstk lm buf R m)
    (hk : wp Γ Q X (k (h.cur_vars <<< 1, ()) h.values h.watch_vec h.watch_stk h.lit_mark) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p0 =>
      .load i64 (.var p0.fst) fun cv =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
      .let_ (Op.mk (.shl i64) (.var cv, .var s1.fst, ())) fun nl =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 64#64, ())) fun p1 =>
      .load i64 (.var p1.fst) fun v1 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 104#64, ())) fun p2 =>
      .load i64 (.var p2.fst) fun v2 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 120#64, ())) fun p3 =>
      .load i64 (.var p3.fst) fun v3 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 808#64, ())) fun p4 =>
      .load i64 (.var p4.fst) fun v4 => k nl v1 v2 v3 v4) m :=
  scb_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl rfl <|
    scb_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
    scb_ld_hdr (by decide) (FullHdr.slice_watch_vec h) hm <|
    scb_ld_hdr (by decide) (FullHdr.slice_watch_stk h) hm <|
    scb_ld_hdr (by decide) (FullHdr.slice_lit_mark h) hm hk

/-- Fused outer-literal wrapper: loads `(woff, wsz)`, joins `if (wsz > 0)` (computing `lfix, wend`),
and zeroes `wvec[2*l..2*l+1]` before jumping to `Jl (nb', l + 1)`. -/
private theorem scb_lit_outer_wp {α : Type} {h0 h : FullHdr} {hp buf_p : BitVec 64}
    {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)} {R : Mem 64 → Prop} {nb l : Nat}
    {Jl : Cont [i64, i64]}
    {inner : Tup Val [i64] → Tup Val [i64] → Tup Cont [[i64]] → Tup Val [.bool] → Tup Val [i64] →
      Expr Val Cont [i64]}
    (idx : α → Nat) (Inv : α → Mem 64 → Prop) (st0 : α)
    (hshl0 : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l)
    (hshl1 : ((BitVec.ofNat 64 l <<< 1) + 1#64).toNat = 2 * l + 1)
    (h0_lt : 2 * l < wv.length) (h1_lt : 2 * l + 1 < wv.length)
    (hl64 : (BitVec.ofNat 64 l).toNat = l) (hl_v : l < vs_v.length)
    (hm : ScbMem hp buf_p h0 h vs_v wv wstk lm buf R m)
    (hst0 : idx st0 = nb) (hInv0 : Inv st0 m)
    (hclear : ∀ st m2, Inv st m2 →
      ∃ h2 lm2 buf2, ScbMem hp buf_p h0 h2 vs_v wv wstk lm2 buf2 R m2 ∧
        (∀ m4, ScbMem hp buf_p h0 h2 vs_v ((wv.set (2 * l) 0#32).set (2 * l + 1) 0#32) wstk lm2
          buf2 R m4 → Jl (BitVec.ofNat 64 (idx st), BitVec.ofNat 64 (l + 1), ()) m4))
    (hinner : ∀ (J : Cont [i64]) (lfix : Bool),
      (∀ st m2, Inv st m2 → J (BitVec.ofNat 64 (idx st), ()) m2) →
      wp Γ Q X (inner ((wv[2 * l]'h0_lt).setWidth 64, ()) ((wv[2 * l + 1]'h1_lt).setWidth 64, ())
        (J, ()) (lfix, ())
        ((wv[2 * l]'h0_lt).setWidth 64 + (wv[2 * l + 1]'h1_lt).setWidth 64, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.shl i64) (.var (BitVec.ofNat 64 l), .imm 1#64, ())) fun s0 =>
       .let_ (Op.mk (.mul i64) (.var s0.fst, .imm 4#64, ())) fun m0 =>
       .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var m0.fst, ())) fun a0 =>
       .load i32 (.var a0.fst) fun x0 =>
       .let_ (Op.mk (.zext 32 64) (.var x0, ())) fun z0 =>
       .let_ (Op.mk (.shl i64) (.var (BitVec.ofNat 64 l), .imm 1#64, ())) fun s1 =>
       .let_ (Op.mk (.add i64) (.var s1.fst, .imm 1#64, ())) fun s1' =>
       .let_ (Op.mk (.mul i64) (.var s1'.fst, .imm 4#64, ())) fun m1 =>
       .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var m1.fst, ())) fun a1 =>
       .load i32 (.var a1.fst) fun x1 =>
       .let_ (Op.mk (.zext 32 64) (.var x1, ())) fun z1 =>
       .group (sig := [[i64]])
         (fun _ => .cons (fun p =>
           .let_ (Op.mk (.shl i64) (.var (BitVec.ofNat 64 l), .imm 1#64, ())) fun s2 =>
           .let_ (Op.mk (.mul i64) (.var s2.fst, .imm 4#64, ())) fun m2 =>
           .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var m2.fst, ())) fun a2 =>
           .store (t := i32) (.imm 0#32) (.var a2.fst)
             (.let_ (Op.mk (.shl i64) (.var (BitVec.ofNat 64 l), .imm 1#64, ())) fun s3 =>
              .let_ (Op.mk (.add i64) (.var s3.fst, .imm 1#64, ())) fun s3' =>
              .let_ (Op.mk (.mul i64) (.var s3'.fst, .imm 4#64, ())) fun m3 =>
              .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var m3.fst, ())) fun a3 =>
              .store (t := i32) (.imm 0#32) (.var a3.fst)
                (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 l), .imm 1, ())) fun l1 =>
                 .jump Jl (.var p.fst, .var l1.fst, ())))) .nil)
         fun J =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var z1.fst, .imm 0#64, ())) fun c =>
         .jnz (.var c.fst)
           (.let_ (Op.mk (.add i64) (.var h0.values, .var (BitVec.ofNat 64 l), ())) fun pa =>
            .load i8 (.var pa.fst) fun vv =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
            .let_ (Op.mk (.sext 8 32) (.var vv, ())) fun v32 =>
            .let_ (Op.mk (.sext 8 32) (.var z8.fst, ())) fun z32 =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var v32.fst, .var z32.fst, ())) fun lf =>
            .let_ (Op.mk (.add i64) (.var z0.fst, .var z1.fst, ())) fun we =>
            inner z0 z1 J lf we)
           (.jump J.fst (.var (BitVec.ofNat 64 nb), ()))) m :=
  head_wp_shl_imm (c := 1) rfl rfl <| scb_ld_u32 hshl0 h0_lt rfl (sep_in2 hm) <|
    head_wp_zext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl rfl <|
    head_wp_add rfl rfl <| scb_ld_u32 hshl1 h1_lt rfl (sep_in2 hm) <|
    head_wp_zext rfl (by decide) <|
    wp_join_group (fun xs m2 => ∃ st, xs = (BitVec.ofNat 64 (idx st), ()) ∧ Inv st m2)
      (fun _ _ m2 ⟨st, hxs, hI⟩ => hxs ▸ by
        obtain ⟨_, _, _, hm2, hret⟩ := hclear st m2 hI
        exact head_wp_shl_imm (c := 1) rfl rfl <| scb_st_u32 hshl0 h0_lt (sep_in2 hm2) fun _ hm3 =>
          head_wp_shl_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <|
          scb_st_u32 hshl1 (List.length_set.symm ▸ h1_lt) hm3 fun m4 hm4 =>
          head_wp_add rfl rfl <|
          head_wp_jump rfl (congrArg (BitVec.ofNat 64 (idx st), ·, ()) (scb_ofNat_succ l))
            (hret m4 (sep_out2 hm4)))
      (fun J hJ => scb_jnz_ugt
        (fun _ => scb_ld_u8 hl64 hl_v (sep_in1 hm) <| head_wp_trunc rfl (by decide) <|
          head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
          head_wp_cmp_ne rfl rfl <| head_wp_add rfl rfl <|
          hinner J _ fun st m2 hI => hJ (BitVec.ofNat 64 (idx st), ()) m2 ⟨st, rfl, hI⟩)
        (fun _ => head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hst0])
          (hJ (BitVec.ofNat 64 (idx st0), ()) m ⟨st0, rfl, hInv0⟩)))

/-- Fused `w0 = wstk[wp]; join Js; if ((w0 & 0x80000000) != 0) { ot = ...; eBin } else eLarge`. -/
private theorem scb_wstk_dispatch_wp {ts : List Ty} {α : Type} {h0 h : FullHdr}
    {hp buf_p : BitVec 64} {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)}
    {R : Mem 64 → Prop} {wpn : Nat} {w0 : BitVec 32}
    {jbody : Tup Cont [ts] → Tup Val ts → Expr Val Cont [i64]}
    {eBin : Tup Cont [ts] → Tup Val [i32] → Expr Val Cont [i64]}
    {eLarge : Tup Cont [ts] → Expr Val Cont [i64]}
    (proj : α → Tup Val ts) (P : α → Mem 64 → Prop)
    (hwp64 : (BitVec.ofNat 64 wpn).toNat = wpn) (hlt : wpn < wstk.length) (hw0 : wstk[wpn]'hlt = w0)
    (hm : ScbMem hp buf_p h0 h vs_v wv wstk lm buf R m)
    (hjbody : ∀ (J : Cont ts) st m', P st m' → wp Γ Q X (jbody (J, ()) (proj st)) m')
    (hBin : ∀ (J : Cont ts), (∀ st m', P st m' → J (proj st) m') →
      (w0 &&& 0x80000000#32) ≠ 0#32 → wp Γ Q X (eBin (J, ()) (w0 &&& 0x7FFFFFFF#32, ())) m)
    (hLarge : ∀ (J : Cont ts), (∀ st m', P st m' → J (proj st) m') →
      (w0 &&& 0x80000000#32) = 0#32 → wp Γ Q X (eLarge (J, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var (BitVec.ofNat 64 wpn), .imm 4#64, ())) fun o =>
       .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.fst, ())) fun a =>
       .load i32 (.var a.fst) fun w =>
       .group (sig := [ts]) (fun Js => .cons (jbody Js) .nil) fun Js =>
         .let_ (Op.mk (.and i32) (.var w, .imm 0x80000000#32, ())) fun bf =>
         .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var bf.fst, .imm 0#32, ())) fun ib =>
         .jnz (.var ib.fst)
           (.let_ (Op.mk (.and i32) (.var w, .imm 0x7FFFFFFF#32, ())) (eBin Js))
           (eLarge Js)) m :=
  scb_ld_u32 hwp64 hlt hw0 (sep_in3 hm) <|
    scb_join proj P hjbody fun J hJ =>
      head_wp_and rfl rfl <| scb_jnz_ne
        (fun hf => head_wp_and rfl rfl (hBin J hJ hf)) (fun hf => hLarge J hJ hf)

/-- Compound `bool ofix = ((u64)ot < nlits && vals[ot] != (i8)0)` join block. -/
private theorem scb_ofix_wp {h0 h : FullHdr} {hp buf_p nlits : BitVec 64} {ot : BitVec 32}
    {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hot_bd : (ot.setWidth 64).toNat < nlits.toNat) (hot_v : ot.toNat < vs_v.length)
    (hm : ScbMem hp buf_p h0 h vs_v wv wstk lm buf R m)
    (hk : ∀ p_of : Bool, wp Γ Q X (k (p_of, ())) m) :
    wp Γ Q X (.group (sig := [[.bool]]) (fun _ => .cons k .nil) fun Js =>
      .let_ (Op.mk (.zext 32 64) (.var ot, ())) fun o1 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var o1.fst, .var nlits, ())) fun ib =>
      .jnz (.var ib.fst)
        (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun o2 =>
         .let_ (Op.mk (.add i64) (.var h0.values, .var o2.fst, ())) fun va =>
         .load i8 (.var va.fst) fun vv =>
         .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
         .let_ (Op.mk (.sext 8 32) (.var vv, ())) fun v32 =>
         .let_ (Op.mk (.sext 8 32) (.var z8.fst, ())) fun z32 =>
         .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var v32.fst, .var z32.fst, ())) fun vn =>
         .jnz (.var vn.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ())))
        (.jump Js.fst (.imm false, ()))) m :=
  wp_join_group (fun _ m' => m = m') (fun _ p _ hm' => hm' ▸ hk p.fst) fun _ hJ =>
    head_wp_zext rfl (by decide) <| scb_jnz_ult_true hot_bd <|
      head_wp_zext rfl (by decide) <| scb_ld_u8 (bv32_zext64_toNat ot) hot_v (sep_in1 hm) <|
      head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| scb_jnz_ne
        (fun _ => head_wp_jump rfl rfl (hJ (true, ()) m rfl))
        (fun _ => head_wp_jump rfl rfl (hJ (false, ()) m rfl))

/-- Compound `if ((u64)ot < nlits && lm[ot] != (u8)0) eT else eF` check. -/
private theorem scb_lm_ne0_wp {h0 h : FullHdr} {hp buf_p nlits : BitVec 64} {ot : BitVec 32}
    {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)} {R : Mem 64 → Prop}
    {eT eF : Expr Val Cont [i64]}
    (hot_bd : (ot.setWidth 64).toNat < nlits.toNat) (hot_lm : ot.toNat < lm.length)
    (hm : ScbMem hp buf_p h0 h vs_v wv wstk lm buf R m)
    (hT : wp Γ Q X eT m) (hF : wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun o1 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var o1.fst, .var nlits, ())) fun ib =>
      .jnz (.var ib.fst)
        (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun o2 =>
         .let_ (Op.mk (.add i64) (.var h0.lit_mark, .var o2.fst, ())) fun la =>
         .load i8 (.var la.fst) fun lv =>
         .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
         .let_ (Op.mk (.zext 8 32) (.var lv, ())) fun l32 =>
         .let_ (Op.mk (.zext 8 32) (.var z8.fst, ())) fun z32 =>
         .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var l32.fst, .var z32.fst, ())) fun nz =>
         .jnz (.var nz.fst) eT eF) eF) m :=
  head_wp_zext rfl (by decide) <| scb_jnz_ult_true hot_bd <|
    head_wp_zext rfl (by decide) <| scb_ld_u8 (bv32_zext64_toNat ot) hot_lm (sep_in4 hm) <|
    head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| scb_jnz_ne (fun _ => hT) (fun _ => hF)

/-- Compound `if ((u64)ot < nlits) { lm[ot] = (u8)c; }` join block (reused for mark & clear). -/
private theorem scb_lm_set_wp {h0 h : FullHdr} {hp buf_p nlits : BitVec 64} {ot c : BitVec 32}
    {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hot_bd : (ot.setWidth 64).toNat < nlits.toNat) (hot_lm : ot.toNat < lm.length)
    (hm : ScbMem hp buf_p h0 h vs_v wv wstk lm buf R m)
    (hk : ∀ m', ScbMem hp buf_p h0 h vs_v wv wstk (lm.set ot.toNat (c.setWidth 8)) buf R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ (Op.mk (.zext 32 64) (.var ot, ())) fun o1 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var o1.fst, .var nlits, ())) fun ib =>
      .jnz (.var ib.fst)
        (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun o2 =>
         .let_ (Op.mk (.add i64) (.var h0.lit_mark, .var o2.fst, ())) fun la =>
         .let_ (Op.mk (.trunc 32 8) (.imm c, ())) fun v8 =>
         .store (t := i8) (.var v8.fst) (.var la.fst) (.jump Js.fst ()))
        (.jump Js.fst ())) m :=
  wp_join_group (fun _ m' => ScbMem hp buf_p h0 h vs_v wv wstk (lm.set ot.toNat (c.setWidth 8)) buf
      R m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => head_wp_zext rfl (by decide) <| scb_jnz_ult_true hot_bd <|
      head_wp_zext rfl (by decide) <|
      scb_st_u8_trunc (bv32_zext64_toNat ot) hot_lm (sep_in4 hm) fun m' hm' =>
      head_wp_jump rfl rfl (hJ () m' (sep_out4 hm')))

/-- Compound `if (l < (u64)ot && h->num_binary > 0) { h->num_binary -= 1; }` (reused twice). -/
private theorem scb_dec_nb_wp {h : FullHdr} {hp buf_p nb_bin oom nb' l : BitVec 64}
    {ot : BitVec 32} {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)}
    {R : Mem 64 → Prop} {J : Cont [i64]}
    (hm : ScbMem hp buf_p h (ScbHdr h nb_bin oom) vs_v wv wstk lm buf R m)
    (hcont : ∀ nb_bin' m', ScbMem hp buf_p h (ScbHdr h nb_bin' oom) vs_v wv wstk lm buf R m' →
      J (nb', ()) m') :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => .cons (fun _ => .jump J (.var nb', ())) .nil) fun Js =>
      .let_ (Op.mk (.zext 32 64) (.var ot, ())) fun ot64 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var l, .var ot64.fst, ())) fun is_lt =>
      .jnz (.var is_lt.fst)
        (.let_ (Op.mk (.add i64) (.var hp, .imm 504#64, ())) fun pa =>
         .load i64 (.var pa.fst) fun nb_v =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var nb_v, .imm 0#64, ())) fun pos =>
         .jnz (.var pos.fst)
           (.let_ (Op.mk (.add i64) (.var hp, .imm 504#64, ())) fun pa2 =>
            .load i64 (.var pa2.fst) fun nb_v2 =>
            .let_ (Op.mk (.sub i64) (.var nb_v2, .imm 1#64, ())) fun nb_d =>
            .let_ (Op.mk (.add i64) (.var hp, .imm 504#64, ())) fun pa3 =>
            .store (t := i64) (.var nb_d.fst) (.var pa3.fst) (.jump Js.fst ()))
           (.jump Js.fst ()))
        (.jump Js.fst ())) m :=
  wp_join_group (fun _ m3 => ∃ nb3, ScbMem hp buf_p h (ScbHdr h nb3 oom) vs_v wv wstk lm buf R m3)
    (fun _ _ m3 ⟨nb3, hm3⟩ => head_wp_jump rfl rfl (hcont nb3 m3 hm3))
    (fun _ hJ => head_wp_zext rfl (by decide) <| scb_jnz_ult
      (fun _ => scb_ld_hdr (by decide) (FullHdr.slice_num_binary _) hm <| scb_jnz_ugt
        (fun _ => scb_ld_hdr (by decide) (FullHdr.slice_num_binary _) hm <|
          head_wp_sub rfl rfl <|
          scb_st_hdr (by decide) (FullHdr.slice_num_binary _)
            (FullHdr.set_num_binary_toBytes _ _) hm fun m3 hm3 =>
            head_wp_jump rfl rfl (hJ () m3 ⟨nb_bin - 1#64, hm3⟩))
        (fun _ => head_wp_jump rfl rfl (hJ () m ⟨nb_bin, hm⟩)))
      (fun _ => head_wp_jump rfl rfl (hJ () m ⟨nb_bin, hm⟩)))

/-- Compound epilogue: `h->wlen = (h->wcap > 0) ? 1 : 0; h->wusable = 0; return nb`. -/
private theorem scb_epilogue_wp {h : FullHdr} {hp buf_p nb_bin oom nbv : BitVec 64}
    {vs_v lm : List (BitVec 8)} {wv wstk buf : List (BitVec 32)} {R : Mem 64 → Prop}
    (hm : ScbMem hp buf_p h (ScbHdr h nb_bin oom) vs_v wv wstk lm buf R m)
    (hret : ∀ m', ScbMem hp buf_p h
      (((ScbHdr h nb_bin oom).set_wlen (if 0 < h.wcap.toNat then 1#64 else 0#64)).set_wusable 0#64)
      vs_v wv wstk lm buf R m' → Q (nbv, ()) m') :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 56#64, ())) fun p1 =>
        .store (t := i64) (.var p.fst) (.var p1.fst)
          (.let_ (Op.mk (.add i64) (.var hp, .imm 464#64, ())) fun p2 =>
           .store (t := i64) (.imm 0#64) (.var p2.fst) (.ret (.var nbv, ())))) .nil)
      fun Js =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 40#64, ())) fun p0 =>
      .load i64 (.var p0.fst) fun wc =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var wc, .imm 0#64, ())) fun pos =>
      .jnz (.var pos.fst) (.jump Js.fst (.imm 1#64, ())) (.jump Js.fst (.imm 0#64, ()))) m :=
  wp_join_group (fun p m' => p = (if 0 < h.wcap.toNat then 1#64 else 0#64, ()) ∧ m = m')
    (fun _ _ _ ⟨hp_eq, hm_eq⟩ => hp_eq ▸ hm_eq ▸
      scb_st_hdr (by decide) (FullHdr.slice_wlen _) (FullHdr.set_wlen_toBytes _ _) hm fun _ hm2 =>
      scb_st_hdr (by decide) (FullHdr.slice_wusable _) (FullHdr.set_wusable_toBytes _ _) hm2
        fun m3 hm3 => head_wp_ret rfl (hret m3 hm3))
    (fun _ hJ => scb_ld_hdr (by decide) (FullHdr.slice_wcap _) hm <| scb_jnz_ugt
      (fun hpos => head_wp_jump rfl rfl
        (hJ (1#64, ()) m ⟨by rw [ite_eq_left (show 0 < h.wcap.toNat from hpos)], rfl⟩))
      (fun hle0 => head_wp_jump rfl rfl
        (hJ (0#64, ()) m
          ⟨by rw [ite_eq_right (Nat.not_lt.mpr (show h.wcap.toNat ≤ 0 from hle0))], rfl⟩)))

end HeadKit

/-! ## 2. Pure Domain Invariants, Step Lemmas & Finish Helper -/

private def ScbSliceOk (F_cur : List (List Nat)) (h : FullHdr)
    (ar wstk : List (BitVec 32)) (l wp rem : Nat) : Prop :=
  if h.dense_mode = 0#64 then
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem
  else
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem

private def ScbLmCov (mv lo hi : Nat) (wstk : List (BitVec 32)) (lm : List (BitVec 8)) : Prop :=
  ∀ q < 2 * mv, lm[q]?.getD 0#8 = 0#8 ∨
    ∃ p, lo ≤ p ∧ p < hi ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
      (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q

private def ScbBufOk (F_cur : List (List Nat)) (cv nb : Nat) (buf : List (BitVec 32)) : Prop :=
  ∀ k, 2 * k + 1 < nb →
    (buf[2 * k]?.getD 0#32).toNat < 2 * cv ∧
    (buf[2 * k + 1]?.getD 0#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(buf[2 * k]?.getD 0#32).toNat, (buf[2 * k + 1]?.getD 0#32).toNat])

private def ScbOuterInv (F_cur : List (List Nat)) (h : FullHdr) (hp buf_p : BitVec 64)
    (vs : ArrVals) (buf_len cap_n : Nat) (R : Mem 64 → Prop)
    (nb l : Nat) (wv1 buf1 : List (BitVec 32)) (lm1 : List (BitVec 8))
    (nb_bin oom : BitVec 64) (m : Mem 64) : Prop :=
  l ≤ 2 * h.cur_vars.toNat ∧ nb ≤ cap_n ∧ nb % 2 = 0 ∧
  wv1.length = 4 * h.max_vars.toNat ∧
  (∀ q < l, watchOff wv1 q = 0 ∧ watchSize wv1 q = 0) ∧
  (∀ q, l ≤ q → q < 2 * h.cur_vars.toNat →
    wv1[2 * q]? = vs.watch_vec[2 * q]? ∧ wv1[2 * q + 1]? = vs.watch_vec[2 * q + 1]?) ∧
  lm1.length = 2 * h.max_vars.toNat ∧ CongLitMarksClear h.max_vars.toNat lm1 ∧
  buf1.length = buf_len ∧ ScbBufOk F_cur h.cur_vars.toNat nb buf1 ∧
  ScbMem hp buf_p h (ScbHdr h nb_bin oom) vs.values wv1 vs.watch_stk lm1 buf1 R m

private def ScbLitPost (F_cur : List (List Nat)) (h : FullHdr) (hp buf_p : BitVec 64)
    (vs : ArrVals) (wv1 : List (BitVec 32)) (buf_len cap_n : Nat) (R : Mem 64 → Prop)
    (nb : Nat) (nb_bin oom : BitVec 64) (lm : List (BitVec 8)) (buf : List (BitVec 32))
    (m : Mem 64) : Prop :=
  nb ≤ cap_n ∧ nb % 2 = 0 ∧ lm.length = 2 * h.max_vars.toNat ∧
  CongLitMarksClear h.max_vars.toNat lm ∧ buf.length = buf_len ∧
  ScbBufOk F_cur h.cur_vars.toNat nb buf ∧
  ScbMem hp buf_p h (ScbHdr h nb_bin oom) vs.values wv1 vs.watch_stk lm buf R m

private def ScbMarkPost (F_cur : List (List Nat)) (h : FullHdr) (hp buf_p : BitVec 64)
    (vs : ArrVals) (wv1 : List (BitVec 32)) (buf_len cap_n woffN wendN : Nat) (R : Mem 64 → Prop)
    (nb : Nat) (nb_bin oom : BitVec 64) (lm : List (BitVec 8)) (buf : List (BitVec 32))
    (m : Mem 64) : Prop :=
  nb ≤ cap_n ∧ nb % 2 = 0 ∧ lm.length = 2 * h.max_vars.toNat ∧
  ScbLmCov h.max_vars.toNat woffN wendN vs.watch_stk lm ∧ buf.length = buf_len ∧
  ScbBufOk F_cur h.cur_vars.toNat nb buf ∧
  ScbMem hp buf_p h (ScbHdr h nb_bin oom) vs.values wv1 vs.watch_stk lm buf R m

private def ScbMarkInv (F_cur : List (List Nat)) (h : FullHdr) (hp buf_p : BitVec 64)
    (vs : ArrVals) (ar wv1 : List (BitVec 32)) (buf_len cap_n l woffN wendN : Nat)
    (R : Mem 64 → Prop) (nb wp rem : Nat) (nb_bin oom : BitVec 64)
    (lm : List (BitVec 8)) (buf : List (BitVec 32)) (m : Mem 64) : Prop :=
  woffN ≤ wp ∧ wp ≤ wendN ∧ wp + rem = wendN ∧
  ScbSliceOk F_cur h ar vs.watch_stk l wp rem ∧
  ScbMarkPost F_cur h hp buf_p vs wv1 buf_len cap_n woffN wendN R nb nb_bin oom lm buf m

private def ScbClearInv (F_cur : List (List Nat)) (h : FullHdr) (hp buf_p : BitVec 64)
    (vs : ArrVals) (ar wv1 buf : List (BitVec 32)) (l woffN wendN : Nat)
    (nb_bin oom : BitVec 64) (R : Mem 64 → Prop)
    (wp rem : Nat) (lm : List (BitVec 8)) (m : Mem 64) : Prop :=
  woffN ≤ wp ∧ wp ≤ wendN ∧ wp + rem = wendN ∧
  ScbSliceOk F_cur h ar vs.watch_stk l wp rem ∧ lm.length = 2 * h.max_vars.toNat ∧
  ScbLmCov h.max_vars.toNat wp wendN vs.watch_stk lm ∧
  ScbMem hp buf_p h (ScbHdr h nb_bin oom) vs.values wv1 vs.watch_stk lm buf R m

private theorem scb_modeWatchesInv_cleared {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv' wstk : List (BitVec 32)} {wlen' nb_bin' oom' : BitVec 64}
    (hw0 : ∀ l < 2 * h.cur_vars.toNat, watchOff wv' l = 0 ∧ watchSize wv' l = 0) :
    let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      ar wv' wstk := by
  intro h'
  have hcv : h'.cur_vars.toNat = h.cur_vars.toNat := rfl
  have hlay : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wv' wstk :=
    { bounds := fun l hl => by
        obtain ⟨ho, hs⟩ := hw0 l (hcv ▸ hl); rw [ho, hs]; exact Nat.zero_le _
      pos_off := fun l hl hpos => by
        obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); rw [hs] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      disjoint := fun l1 _ hl1 _ _ hpos1 _ => by
        obtain ⟨_, hs⟩ := hw0 l1 (hcv ▸ hl1); rw [hs] at hpos1; exact absurd hpos1 (Nat.lt_irrefl 0)
      no_sentinel := fun l hl _ hidx => by
        obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); rw [hs] at hidx; exact absurd hidx (Nat.not_lt_zero _) }
  unfold ModeWatchesInv
  by_cases hdm : h'.dense_mode = 0#64
  · rw [ite_eq_left hdm]; refine ⟨hlay, fun l hl => ?_⟩
    obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); rw [hs]; exact .empty
  · rw [ite_eq_right hdm]; refine ⟨hlay, fun l hl => ?_⟩
    obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); rw [hs]; exact .empty

private theorem scb_lm_zero_step {mv zi : Nat} {lm : List (BitVec 8)}
    (hmk : CongLitMarksClear mv lm) (hzi : zi < 2 * mv) (hlen : lm.length = 2 * mv) :
    CongLitMarksClear mv (lm.set zi 0#8) := fun q hq => by
  by_cases hqz : q = zi
  · subst hqz; rw [List.getElem?_set_self (hlen.symm ▸ hzi), Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hqz)]; exact hmk q hq

private theorem scb_lm_mark_step {mv woff wend wp : Nat}
    {wstk : List (BitVec 32)} {lm : List (BitVec 8)} {w0 : BitVec 32}
    (hwp_lo : woff ≤ wp) (hwp_lt : wp < wend)
    (hwstk : wstk[wp]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hlm : ScbLmCov mv woff wend wstk lm) :
    ScbLmCov mv woff wend wstk (lm.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) := fun q hq => by
  by_cases hqo : q = (w0 &&& 0x7FFFFFFF#32).toNat
  · exact Or.inr ⟨wp, hwp_lo, hwp_lt, by rw [hwstk, Option.getD_some]; exact hbin,
      by rw [hwstk, Option.getD_some, hqo]⟩
  · rw [List.getElem?_set_ne (Ne.symm hqo)]; exact hlm q hq

private theorem scb_lm_clear_bin {mv wend wp ot : Nat}
    {wstk : List (BitVec 32)} {lm : List (BitVec 8)}
    (hot_lt : ot < lm.length) (hlm : ScbLmCov mv wp wend wstk lm)
    (hwp_eq : (wstk[wp]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = ot) :
    ScbLmCov mv (wp + 1) wend wstk (lm.set ot 0#8) := fun q hq => by
  by_cases hqo : q = ot
  · subst hqo; left; rw [List.getElem?_set_self hot_lt, Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hqo)]
    rcases hlm q hq with h0 | ⟨p, hp1, hp2, hb, heq⟩
    · exact Or.inl h0
    · right
      by_cases hpw : p = wp
      · subst hpw; exact absurd (heq.symm.trans hwp_eq) hqo
      · exact ⟨p, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp1 (Ne.symm hpw)), hp2, hb, heq⟩

private theorem scb_lm_clear_large {mv wend wp : Nat}
    {wstk : List (BitVec 32)} {lm : List (BitVec 8)} {w0 cref : BitVec 32}
    (hw0 : wstk[wp]? = some w0) (hcr : wstk[wp + 1]? = some cref)
    (hw0_0 : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000)
    (hlm : ScbLmCov mv wp wend wstk lm) :
    ScbLmCov mv (wp + 2) wend wstk lm := fun q hq => by
  rcases hlm q hq with h0 | ⟨p, hp1, hp2, hb, heq⟩
  · exact Or.inl h0
  · right
    have hcr_0 : (cref &&& 0x80000000#32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
        show (0#32 : BitVec 32).toNat = 0 from rfl]
      apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
      by_cases hk : k = 31
      · subst hk; simp [Nat.testBit_lt_two_pow (show cref.toNat < 2 ^ 31 from hcr_lt)]
      · have htb : Nat.testBit (2 ^ 31) k = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk)
        simp [htb]
    by_cases hp0 : p = wp
    · subst hp0; rw [hw0, Option.getD_some] at hb; exact absurd hw0_0 hb
    · have hp1' : wp + 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp1 (Ne.symm hp0))
      by_cases hp1e : p = wp + 1
      · subst hp1e; rw [hcr, Option.getD_some] at hb; exact absurd hcr_0 hb
      · exact ⟨p, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp1' (Ne.symm hp1e)), hp2, hb, heq⟩

private theorem scb_slice_of_mw {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv wstk : List (BitVec 32)} {l : Nat}
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar wv wstk) (hl : l < 2 * h.cur_vars.toNat) :
    ScbSliceOk F_cur h ar wstk l (watchOff wv l) (watchSize wv l) := by
  unfold ModeWatchesInv at hmw; unfold ScbSliceOk
  by_cases hdm : h.dense_mode = 0#64
  · rw [ite_eq_left hdm] at hmw ⊢; exact hmw.slices l hl
  · rw [ite_eq_right hdm] at hmw ⊢; exact hmw.slices l hl

private theorem scb_watch_bounds_of_mw {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv wstk : List (BitVec 32)} {l : Nat}
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar wv wstk) (hl : l < 2 * h.cur_vars.toNat) :
    watchOff wv l + watchSize wv l ≤ h.wlen.toNat := by
  unfold ModeWatchesInv at hmw
  by_cases hdm : h.dense_mode = 0#64
  · rw [ite_eq_left hdm] at hmw; exact hmw.layout.bounds l hl
  · rw [ite_eq_right hdm] at hmw; exact hmw.layout.bounds l hl

private theorem scb_slice_pop {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {l wp rem : Nat}
    (hslice : ScbSliceOk F_cur h ar wstk l wp rem) (hpos : 0 < rem) :
    ∃ w0 : BitVec 32, wstk[wp]? = some w0 ∧
      (((w0 &&& 0x80000000#32) ≠ 0#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
        ScbSliceOk F_cur h ar wstk l (wp + 1) (rem - 1)) ∨
       ((w0 &&& 0x80000000#32) = 0#32 ∧ 2 ≤ rem ∧
        ∃ cr : BitVec 32, wstk[wp + 1]? = some cr ∧ cr.toNat < 0x80000000 ∧
        ScbSliceOk F_cur h ar wstk l (wp + 2) (rem - 2))) := by
  unfold ScbSliceOk at hslice ⊢
  by_cases hdm : h.dense_mode = 0#64
  · rw [ite_eq_left hdm] at hslice
    cases hslice with
    | empty => exact absurd hpos (Nat.lt_irrefl 0)
    | bin h1 hf _ hlt hent hrest =>
      exact ⟨_, h1, Or.inl ⟨hf, hlt, hent, (ite_eq_left hdm).symm ▸ hrest⟩⟩
    | large h1 h2 hf hcr _ hrest =>
      exact ⟨_, h1, Or.inr ⟨hf, Nat.le_add_left 2 _, _, h2, hcr, (ite_eq_left hdm).symm ▸ hrest⟩⟩
  · rw [ite_eq_right hdm] at hslice
    cases hslice with
    | empty => exact absurd hpos (Nat.lt_irrefl 0)
    | bin h1 hf _ hlt hent hrest =>
      exact ⟨_, h1, Or.inl ⟨hf, hlt, hent, (ite_eq_right hdm).symm ▸ hrest⟩⟩
    | occ h1 h2 hf _ hcr _ hrest =>
      exact ⟨_, h1, Or.inr ⟨hf, Nat.le_add_left 2 _, _, h2, hcr, (ite_eq_right hdm).symm ▸ hrest⟩⟩

private theorem scb_buf_ok_set2 {F_cur : List (List Nat)} {cv nb : Nat}
    {l64 : BitVec 64} {ot : BitVec 32} {buf2 : List (BitVec 32)}
    (hl_lt : l64.toNat < 2 * cv) (hot_lt : ot.toNat < 2 * cv) (hcv_bd : 2 * cv < 2 ^ 32)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l64.toNat, ot.toNat]))
    (hnb_even : nb % 2 = 0) (hnb_bd : nb + 2 ≤ buf2.length)
    (hbuf_ok : ScbBufOk F_cur cv nb buf2) :
    ScbBufOk F_cur cv (nb + 2) ((buf2.set nb (l64.setWidth 32)).set (nb + 1) ot) := by
  intro k hk
  by_cases hlt : 2 * k + 1 < nb
  · have h2k : 2 * k < nb := Nat.lt_trans (Nat.lt_succ_self (2 * k)) hlt
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans h2k (Nat.lt_succ_self nb))),
      List.getElem?_set_ne (Nat.ne_of_gt h2k),
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hlt (Nat.lt_succ_self nb))),
      List.getElem?_set_ne (Nat.ne_of_gt hlt)]
    exact hbuf_ok k hlt
  · have hge : nb ≤ 2 * k + 1 := Nat.le_of_not_lt hlt
    have hle : 2 * k ≤ nb := Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hk)
    have hne : nb ≠ 2 * k + 1 := fun heq => by
      have h1 : (2 * k + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
      rw [← heq, hnb_even] at h1; exact Nat.zero_ne_one h1
    have hk_eq : 2 * k = nb :=
      Nat.le_antisymm hle (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hge hne))
    have hk1_eq : 2 * k + 1 = nb + 1 := congrArg (· + 1) hk_eq
    have hlen0 : nb < buf2.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hnb_bd
    have hlen1 : nb + 1 < (buf2.set nb (l64.setWidth 32)).length :=
      List.length_set.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self (nb + 1)) hnb_bd
    have hb0 : ((buf2.set nb (l64.setWidth 32)).set (nb + 1) ot)[2 * k]? =
        some (l64.setWidth 32) := by
      rw [hk_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self nb)),
        List.getElem?_set_self hlen0]
    have hb1 : ((buf2.set nb (l64.setWidth 32)).set (nb + 1) ot)[2 * k + 1]? = some ot := by
      rw [hk1_eq, List.getElem?_set_self hlen1]
    rw [hb0, hb1, Option.getD_some, Option.getD_some,
      bv64_trunc32_toNat' (Nat.lt_trans hl_lt hcv_bd)]
    exact ⟨hl_lt, hot_lt, hent⟩

private theorem scb_wvec_clear_step {mv cv l : Nat} {wv0 wv1 : List (BitVec 32)}
    (hcv_le : cv ≤ mv) (hl_lt : l < 2 * cv) (hwv1l : wv1.length = 4 * mv)
    (hcleared : ∀ q < l, watchOff wv1 q = 0 ∧ watchSize wv1 q = 0)
    (hpreserved : ∀ q, l ≤ q → q < 2 * cv →
      wv1[2 * q]? = wv0[2 * q]? ∧ wv1[2 * q + 1]? = wv0[2 * q + 1]?) :
    let wv2 := (wv1.set (2 * l) 0#32).set (2 * l + 1) 0#32
    wv2.length = 4 * mv ∧
    (∀ q < l + 1, watchOff wv2 q = 0 ∧ watchSize wv2 q = 0) ∧
    (∀ q, l + 1 ≤ q → q < 2 * cv →
      wv2[2 * q]? = wv0[2 * q]? ∧ wv2[2 * q + 1]? = wv0[2 * q + 1]?) := by
  have hl_mv : l < 2 * mv := Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le)
  have h4mv : 2 * (2 * mv) = 4 * mv := (Nat.mul_assoc 2 2 mv).symm
  have h1_lt : 2 * l + 1 < wv1.length := hwv1l.symm ▸ h4mv ▸ scb_2mul_lt hl_mv
  have h0_lt : 2 * l < wv1.length := Nat.lt_trans (Nat.lt_succ_self (2 * l)) h1_lt
  refine ⟨by simp only [List.length_set, hwv1l], fun q hq => ?_, fun q hq1 hq2 => ?_⟩
  · by_cases hql : q = l
    · rcases hql with rfl; simp only [watchOff, watchSize]
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self (2 * q))),
        List.getElem?_set_self h0_lt, List.getElem?_set_self (List.length_set.symm ▸ h1_lt)]
      exact ⟨rfl, rfl⟩
    · have hlt : q < l := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hql
      have h2q1 : 2 * q + 1 < 2 * l := scb_2mul_lt hlt
      have h2q : 2 * q < 2 * l := Nat.lt_trans (Nat.lt_succ_self (2 * q)) h2q1
      obtain ⟨ho, hs⟩ := hcleared q hlt
      simp only [watchOff, watchSize] at ho hs ⊢
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans h2q (Nat.lt_succ_self _))),
        List.getElem?_set_ne (Nat.ne_of_gt h2q),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans h2q1 (Nat.lt_succ_self _))),
        List.getElem?_set_ne (Nat.ne_of_gt h2q1)]
      exact ⟨ho, hs⟩
  · have hlt : l < q := hq1
    have h2l1 : 2 * l + 1 < 2 * q := scb_2mul_lt hlt
    have h2l : 2 * l < 2 * q := Nat.lt_trans (Nat.lt_succ_self (2 * l)) h2l1
    rw [List.getElem?_set_ne (Nat.ne_of_lt h2l1), List.getElem?_set_ne (Nat.ne_of_lt h2l),
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans h2l1 (Nat.lt_succ_self _))),
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans h2l (Nat.lt_succ_self _)))]
    exact hpreserved q (Nat.le_of_lt hlt) hq2

private theorem scb_finish {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar buf wv1 buf1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {hp buf_p cap nb_bin1 oom1 : BitVec 64} {nb : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]}
    (hvll : vs.values.length = 2 * h.max_vars.toNat)
    (hwstl : vs.watch_stk.length = h.wcap.toNat)
    (hwv1l : wv1.length = 4 * h.max_vars.toNat)
    (hlm1l : lm1.length = 2 * h.max_vars.toNat)
    (hcleared : ∀ q < 2 * h.cur_vars.toNat, watchOff wv1 q = 0 ∧ watchSize wv1 q = 0)
    (hmk1 : CongLitMarksClear h.max_vars.toNat lm1) (hbuf1l : buf1.length = buf.length)
    (hnb_le : nb ≤ cap.toNat) (hnb_even : nb % 2 = 0) (hnb_to64 : (BitVec.ofNat 64 nb).toNat = nb)
    (hbuf_ok : ScbBufOk F_cur h.cur_vars.toNat nb buf1)
    (hm' : ScbMem hp buf_p h
      (((ScbHdr h nb_bin1 oom1).set_wlen (if 0 < h.wcap.toNat then 1#64 else 0#64)).set_wusable
        0#64) vs.values wv1 vs.watch_stk lm1 buf1 R m')
    (hQ : ∀ (nb nb_bin' oom' : BitVec 64) (wv' : List (BitVec 32)) (lm' : List (BitVec 8))
      (buf' : List (BitVec 32)) (m' : Mem 64),
      let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
      let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
      let vs' := (vs.set .watch_vec wv').set .lit_mark lm'
      ArrLensOk h' congSaveClearBinsArrs vs' →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        ar vs'.watch_vec vs'.watch_stk →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      buf'.length = buf.length → nb.toNat ≤ cap.toNat → nb.toNat % 2 = 0 →
      ScbBufOk F_cur h.cur_vars.toNat nb.toNat buf' →
      (Eq (h'.At hp) ⋆ ArrSet h' congSaveClearBinsArrs vs' ⋆
        array (t := i32) buf_p buf' ⋆ R) m' →
      Q (nb, ()) m') :
    Q (BitVec.ofNat 64 nb, ()) m' := by
  let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
  let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin1).set_oom oom1
  let vs' := (vs.set .watch_vec wv1).set .lit_mark lm1
  have hlen' : ArrLensOk h' congSaveClearBinsArrs vs' := fun a ha => by
    simp only [congSaveClearBinsArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hvll
    · exact hwv1l
    · exact hwstl
    · exact hlm1l
  refine hQ (BitVec.ofNat 64 nb) nb_bin1 oom1 wv1 lm1 buf1 m' hlen'
    (scb_modeWatchesInv_cleared hcleared) hmk1 hbuf1l (hnb_to64.symm ▸ hnb_le)
    (hnb_to64.symm ▸ hnb_even) (hnb_to64.symm ▸ hbuf_ok) ?_
  simp only [congSaveClearBinsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  exact hm'

/-! ## 3. Main WP Proof (`kissat_cong_save_clear_bins_wp`) -/

public theorem kissat_cong_save_clear_bins_wp (Γ : Env) :
    ∀ a m Q X, congSaveClearBinsSpec a m Q X →
      Func.wp Γ kissat_cong_save_clear_bins_body a m Q X := by
  rintro ⟨hp, buf_p, cap, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, ar, buf, R, hwb, _har_cap, _har_len, hlen, hmw, _hvals, hlm_clr, _hlvl,
      hcap_le, hbuf_bd, hm, hQ⟩
  change BitVec 64 at hp; change BitVec 64 at buf_p; change BitVec 64 at cap
  have hcv_le := hwb.cur_vars_le
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hwb.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hwb.wcap_lt
  have hwl_le := hwb.wlen_le
  have hvll : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwstl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hcv_bd : 2 * h.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
  have hnlits_n : (h.cur_vars <<< 1).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_toNat' (Nat.lt_trans hcv_bd (by decide))
  have hnlits64 : 2 * h.cur_vars.toNat < 2 ^ 64 := Nat.lt_trans hcv_bd (by decide)
  have hm0 : ScbMem hp buf_p h h vs.values vs.watch_vec vs.watch_stk vs.lit_mark buf R m := by
    unfold ScbMem
    simp only [congSaveClearBinsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
      at hm
    exact hm
  clear hm
  dsimp only [Func.wp, kissat_cong_save_clear_bins_body]
  refine scb_prologue_wp hm0 ?_
  -- Loop 1: zero `lit_mark[0..nlits)`
  refine scb_while1_ult (α := Nat × List (BitVec 8)) Prod.fst
    (fun st m0 => st.1 ≤ 2 * h.cur_vars.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
      CongLitMarksClear h.max_vars.toNat st.2 ∧
      ScbMem hp buf_p h h vs.values vs.watch_vec vs.watch_stk st.2 buf R m0)
    (0, vs.lit_mark) hnlits_n hnlits64 rfl ⟨Nat.zero_le _, hlml, hlm_clr, hm0⟩
    (fun _ _ hI => hI.1)
    (fun _ ⟨zi, lm0⟩ m0 ⟨_, hlm0l, hmk0, hm0'⟩ hzi_lt ihzi =>
      have hzi_mv : zi < 2 * h.max_vars.toNat :=
        Nat.lt_of_lt_of_le hzi_lt (Nat.mul_le_mul_left 2 hcv_le)
      have hzi64 : (BitVec.ofNat 64 zi).toNat = zi :=
        bv64_ofNat_toNat' (Nat.lt_trans hzi_lt hnlits64)
      scb_st_u8_trunc hzi64 (hlm0l.symm ▸ hzi_mv) (sep_in4 hm0') fun m0'' hm0'' =>
        head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (scb_ofNat_succ zi))
          (ihzi (zi + 1, lm0.set zi 0#8) m0'' (Nat.lt_succ_self zi)
            ⟨Nat.succ_le_of_lt hzi_lt, List.length_set.trans hlm0l,
              scb_lm_zero_step hmk0 hzi_mv hlm0l, sep_out4 hm0''⟩))
    (fun ⟨_, lm0⟩ m0 ⟨_, hlm0l, hmk0, hm0'⟩ _ => ?_)
  clear hlml hlm_clr hm0
  have h_self : ScbHdr h h.num_binary h.oom = h := rfl
  -- Loop 2: outer literal loop `l = 0 .. nlits - 1`
  refine scb_while2_ult
    (α := Nat × Nat × List (BitVec 32) × List (BitVec 32) × List (BitVec 8) × BitVec 64 ×
      BitVec 64)
    Prod.fst (fun st => st.2.1)
    (fun st m1 => ScbOuterInv F_cur h hp buf_p vs buf.length cap.toNat R
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2 m1)
    (0, 0, vs.watch_vec, buf, lm0, h.num_binary, h.oom) hnlits_n hnlits64 rfl rfl
    ⟨Nat.zero_le _, Nat.zero_le _, rfl, hwvl, fun _ hq => absurd hq (Nat.not_lt_zero _),
      fun _ _ _ => ⟨rfl, rfl⟩, hlm0l, hmk0, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _),
      h_self.symm ▸ hm0'⟩
    (fun _ _ hI => hI.1)
    (fun _ ⟨nb, l, wv1, buf1, lm1, nb_bin1, oom1⟩ m1
      ⟨_, hnb_le, hnb_even, hwv1l, hcleared, hpreserved, hlm1l, hmk1, hbuf1l, hbuf_ok, hm1⟩
      hl_lt ihl => ?_)
    (fun ⟨nb, _, wv1, buf1, lm1, nb_bin1, oom1⟩ m1
      ⟨_, hnb_le, hnb_even, hwv1l, hcleared, _, hlm1l, hmk1, hbuf1l, hbuf_ok, hm1⟩ hl_eq =>
      have hnb_to64 : (BitVec.ofNat 64 nb).toNat = nb :=
        bv64_ofNat_toNat' (scb_lt_2p64 (Nat.le_trans hnb_le hcap_le) hbuf_bd)
      scb_epilogue_wp hm1 fun m3 hm3 =>
        scb_finish hvll hwstl hwv1l hlm1l (hl_eq ▸ hcleared) hmk1 hbuf1l hnb_le hnb_even hnb_to64
          hbuf_ok hm3 hQ)
  have hl_mv : l < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le)
  have hl_to64 : (BitVec.ofNat 64 l).toNat = l := bv64_ofNat_toNat' (Nat.lt_trans hl_lt hnlits64)
  have h4mv : 2 * (2 * h.max_vars.toNat) = 4 * h.max_vars.toNat :=
    (Nat.mul_assoc 2 2 h.max_vars.toNat).symm
  have h2l1_lt : 2 * l + 1 < 4 * h.max_vars.toNat := h4mv ▸ scb_2mul_lt hl_mv
  have h2l0_lt : 2 * l < 4 * h.max_vars.toNat := Nat.lt_trans (Nat.lt_succ_self (2 * l)) h2l1_lt
  have h2l1_64 : 2 * l + 1 < 2 ^ 64 :=
    Nat.lt_trans h2l1_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
  have hshl0 : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := scb_shl1_toNat (Nat.lt_of_succ_lt h2l1_64)
  have hshl1 : ((BitVec.ofNat 64 l <<< 1) + 1#64).toNat = 2 * l + 1 := scb_shl1_add1_toNat h2l1_64
  have hslice0 := scb_slice_of_mw hmw hl_lt
  have hwbd0 := scb_watch_bounds_of_mw hmw hl_lt
  obtain ⟨hw_ag0, hw_ag1⟩ := hpreserved l (Nat.le_refl l) hl_lt
  have hwv0_bd : 2 * l < wv1.length := hwv1l.symm ▸ h2l0_lt
  have hwv1_bd : 2 * l + 1 < wv1.length := hwv1l.symm ▸ h2l1_lt
  have hwoff_n : ((wv1[2 * l]'hwv0_bd).setWidth 64).toNat = watchOff vs.watch_vec l := by
    rw [bv32_zext64_toNat, watchOff, ← hw_ag0, List.getElem?_eq_getElem hwv0_bd, Option.getD_some]
  have hwsz_n : ((wv1[2 * l + 1]'hwv1_bd).setWidth 64).toNat = watchSize vs.watch_vec l := by
    rw [bv32_zext64_toNat, watchSize, ← hw_ag1, List.getElem?_eq_getElem hwv1_bd, Option.getD_some]
  let woffN := watchOff vs.watch_vec l
  let wszN := watchSize vs.watch_vec l
  let wendN := woffN + wszN
  have hwend_le_wc : wendN ≤ h.wcap.toNat := Nat.le_trans hwbd0 hwl_le
  have hwend_wc : wendN < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt hwend_le_wc hwc
  have hwend64 : wendN < 2 ^ 64 := Nat.lt_trans hwend_wc (by decide)
  have hwend_n : ((wv1[2 * l]'hwv0_bd).setWidth 64 +
      (wv1[2 * l + 1]'hwv1_bd).setWidth 64).toNat = wendN := by
    rw [bv64_add_toNat', hwoff_n, hwsz_n]; rw [hwoff_n, hwsz_n]; exact hwend64
  have hwoff_eq : (wv1[2 * l]'hwv0_bd).setWidth 64 = BitVec.ofNat 64 woffN := by
    dsimp only [woffN]; rw [← hwoff_n, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine scb_lit_outer_wp
    (α := Nat × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32)) Prod.fst
    (fun st m2 => ScbLitPost F_cur h hp buf_p vs wv1 buf.length cap.toNat R
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m2)
    (nb, nb_bin1, oom1, lm1, buf1) hshl0 hshl1 hwv0_bd hwv1_bd hl_to64 (hvll.symm ▸ hl_mv)
    hm1 rfl ⟨hnb_le, hnb_even, hlm1l, hmk1, hbuf1l, hbuf_ok, hm1⟩
    (fun ⟨nb', nb_bin2, oom2, lm2, buf2⟩ m2
      ⟨hnb'_le, hnb'_even, hlm2l, hmk2, hbuf2l, hbuf2_ok, hm2⟩ =>
      ⟨ScbHdr h nb_bin2 oom2, lm2, buf2, hm2, fun m4 hm4 => by
        obtain ⟨hwv2l, hcl2, hpr2⟩ := scb_wvec_clear_step hcv_le hl_lt hwv1l hcleared hpreserved
        exact ihl (nb', l + 1, _, buf2, lm2, nb_bin2, oom2) m4 (Nat.lt_succ_self l)
          ⟨Nat.succ_le_of_lt hl_lt, hnb'_le, hnb'_even, hwv2l, hcl2, hpr2,
            hlm2l, hmk2, hbuf2l, hbuf2_ok, hm4⟩⟩)
    fun _ _ hJ => ?_
  clear ihl hcleared hpreserved hshl0 hshl1 hw_ag0 hw_ag1
  -- Inner Loop A: mark & save binary watches
  let MP : Nat × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32) → Mem 64 → Prop :=
    fun st m3 => ScbMarkPost F_cur h hp buf_p vs wv1 buf.length cap.toNat woffN wendN R
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m3
  let MI : Nat × Nat × Nat × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32) →
      Mem 64 → Prop := fun st m3 =>
    ScbMarkInv F_cur h hp buf_p vs ar wv1 buf.length cap.toNat l woffN wendN R
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2 m3
  refine scb_while2_ult
    (α := Nat × Nat × Nat × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32))
    Prod.fst (fun st => st.2.1) MI
    (nb, woffN, wszN, nb_bin1, oom1, lm1, buf1) hwend_n hwend64 rfl hwoff_eq
    ⟨Nat.le_refl woffN, Nat.le_add_right woffN wszN, rfl, hslice0, hnb_le, hnb_even, hlm1l,
      fun q hq => Or.inl (hmk1 q hq), hbuf1l, hbuf_ok, hm1⟩
    (fun _ _ hI => hI.2.1)
    (fun _ ⟨nb', wp0, rem, nb_bin2, oom2, lm2, buf2⟩ m2
      ⟨hwp_lo, hwp_hi, hrem_eq, hslice, hnb'_le, hnb'_even, hlm2l, hlm2_cov, hbuf2l, hbuf2_ok, hm2⟩
      hwp_lt ihw1 => ?_)
    (fun ⟨nb', _, _, nb_bin2, oom2, lm2, buf2⟩ m2
      ⟨_, _, _, _, hnb'_le, hnb'_even, hlm2l, hlm2_cov, hbuf2l, hbuf2_ok, hm2⟩ _ => ?_)
  · have hwp_to64 : (BitVec.ofNat 64 wp0).toNat = wp0 :=
      bv64_ofNat_toNat' (Nat.lt_trans hwp_lt hwend64)
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.add_zero] at hrem_eq; exact Nat.ne_of_lt hwp_lt hrem_eq
    obtain ⟨w0, hw0_get, hpop⟩ := scb_slice_pop hslice hrem_pos
    have hwp_arr : wp0 < vs.watch_stk.length := hwstl.symm ▸ Nat.lt_of_lt_of_le hwp_lt hwend_le_wc
    have hw0_eq : vs.watch_stk[wp0]'hwp_arr = w0 := by
      rw [List.getElem?_eq_getElem hwp_arr] at hw0_get; exact Option.some.inj hw0_get
    refine scb_wstk_dispatch_wp (ts := [i64, i64])
      (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
      (fun st m3 => wp0 < st.2.1 ∧ MI st m3) hwp_to64 hwp_arr hw0_eq hm2
      (fun _ st m3 ⟨hgt, hMI⟩ => by exact head_wp_jump rfl rfl (ihw1 st m3 hgt hMI))
      (fun _ hJs hf_ne => ?_) (fun _ hJs hf_0 => ?_)
    · rcases hpop with ⟨_, hot_lt, hent, hrest⟩ | ⟨hf0, _⟩
      · have hot_mv : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.max_vars.toNat :=
          Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hcv_le)
        have hot_bd : ((w0 &&& 0x7FFFFFFF#32).setWidth 64).toNat < (h.cur_vars <<< 1).toNat := by
          rw [bv32_zext64_toNat, hnlits_n]; exact hot_lt
        refine scb_ofix_wp hot_bd (hvll.symm ▸ hot_mv) hm2 fun _ =>
          scb_join (ts := [i64])
            (α := Nat × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32))
            (fun st => (BitVec.ofNat 64 st.1, ())) MP
            (fun _ ⟨nb3, nb_bin3, oom3, lm3, buf3⟩ m3 hMP3 => by
              exact head_wp_add rfl rfl <|
                head_wp_jump rfl (congrArg (BitVec.ofNat 64 nb3, ·, ()) (scb_ofNat_succ wp0))
                  (hJs (nb3, wp0 + 1, rem - 1, nb_bin3, oom3, lm3, buf3) m3
                    ⟨Nat.lt_succ_self wp0, Nat.le_trans hwp_lo (Nat.le_succ wp0),
                      Nat.succ_le_of_lt hwp_lt,
                      by rw [Nat.add_assoc, Nat.add_sub_cancel' hrem_pos]; exact hrem_eq,
                      hrest, hMP3⟩))
            fun _ hJs_nb => scb_join0_eq
              (fun _ => scb_dec_nb_wp hm2 fun nb_bin3 m3 hm3 =>
                hJs_nb (nb', nb_bin3, oom2, lm2, buf2) m3
                  ⟨hnb'_le, hnb'_even, hlm2l, hlm2_cov, hbuf2l, hbuf2_ok, hm3⟩)
              fun _ hJs_dec => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hJs_dec) fun _ =>
                head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hJs_dec) fun _ =>
                scb_join (ts := [i64]) (fun st => (BitVec.ofNat 64 st.1, ())) MP
                  (fun _ st m3 hP => by exact head_wp_jump rfl rfl (hJs_nb st m3 hP))
                fun _ hJs_e => scb_join0_eq
                  (fun _ => scb_lm_set_wp hot_bd (hlm2l.symm ▸ hot_mv) hm2 fun m3 hm3 => by
                    let EP : Nat × BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun st m4 =>
                      st.1 ≤ cap.toNat ∧ st.1 % 2 = 0 ∧ st.2.2.length = buf.length ∧
                      ScbBufOk F_cur h.cur_vars.toNat st.1 st.2.2 ∧
                      ScbMem hp buf_p h (ScbHdr h nb_bin2 st.2.1) vs.values wv1 vs.watch_stk
                        (lm2.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) st.2.2 R m4
                    refine scb_join (ts := [i64]) (fun st => (BitVec.ofNat 64 st.1, ())) EP
                      (fun _ ⟨nb4, oom4, buf4⟩ m4 ⟨hnb4, hnev4, hbuf4l, hbuf4o, hm4⟩ => by
                        exact head_wp_jump rfl rfl (hJs_e (nb4, nb_bin2, oom4, _, buf4) m4
                          ⟨hnb4, hnev4, List.length_set.trans hlm2l,
                            scb_lm_mark_step hwp_lo hwp_lt hw0_get hf_ne hlm2_cov,
                            hbuf4l, hbuf4o, hm4⟩))
                      fun _ hEm1 => head_wp_zext rfl (by decide) <| scb_jnz_ult (fun _ => ?_)
                        (fun _ => head_wp_jump rfl rfl (hEm1 (nb', oom2, buf2) m3
                          ⟨hnb'_le, hnb'_even, hbuf2l, hbuf2_ok, hm3⟩))
                    refine scb_join (ts := [i64]) (fun st => (BitVec.ofNat 64 st.1, ())) EP
                      (fun _ st m4 h4 => by exact head_wp_jump rfl rfl (hEm1 st m4 h4))
                      fun _ hEm2 => ?_
                    have hnb'_to64 : (BitVec.ofNat 64 nb').toNat = nb' :=
                      bv64_ofNat_toNat' (scb_lt_2p64 (Nat.le_trans hnb'_le hcap_le) hbuf_bd)
                    have hnb2_to64 : (BitVec.ofNat 64 nb' + 2#64).toNat = nb' + 2 := by
                      rw [bv64_add_toNat' (b := 2#64), hnb'_to64]; rfl
                      rw [hnb'_to64]
                      exact Nat.lt_trans (Nat.add_lt_add_right
                        (Nat.lt_of_le_of_lt (Nat.le_trans hnb'_le hcap_le) hbuf_bd) 2) (by decide)
                    refine head_wp_add rfl rfl <| scb_jnz_ule (fun hfit => ?_) (fun _ =>
                      scb_st_hdr (by decide) (FullHdr.slice_oom _) (FullHdr.set_oom_toBytes _ _) hm3
                        fun m4 hm4 => head_wp_jump rfl rfl (hEm2 (nb', 1#64, buf2) m4
                          ⟨hnb'_le, hnb'_even, hbuf2l, hbuf2_ok, hm4⟩))
                    have hnb2_le : nb' + 2 ≤ cap.toNat := hnb2_to64 ▸ hfit
                    have hnb2_bl : nb' + 2 ≤ buf2.length :=
                      hbuf2l.symm ▸ Nat.le_trans hnb2_le hcap_le
                    have hnb0_bd : nb' < buf2.length :=
                      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hnb2_bl
                    have hnb1_bd : nb' + 1 < buf2.length :=
                      Nat.lt_of_lt_of_le (Nat.lt_succ_self (nb' + 1)) hnb2_bl
                    have hnb1_to64 : (BitVec.ofNat 64 nb' + 1#64).toNat = nb' + 1 := by
                      rw [bv64_add_toNat' (b := 1#64), hnb'_to64]; rfl
                      rw [hnb'_to64]
                      exact Nat.lt_of_lt_of_le hnb1_bd
                        (Nat.le_of_lt (hbuf2l.symm ▸ Nat.lt_trans hbuf_bd (by decide)))
                    refine scb_st_u32_trunc hnb'_to64 hnb0_bd (sep_in5 hm3) fun _ hm4 =>
                      head_wp_add rfl rfl <|
                      scb_st_u32 hnb1_to64 (List.length_set.symm ▸ hnb1_bd) hm4 fun m5 hm5 =>
                      head_wp_add rfl rfl <|
                      head_wp_jump rfl (congrArg (·, ()) (scb_ofNat_add2 nb'))
                        (hEm2 (nb' + 2, oom2, _) m5 ⟨hnb2_le, scb_even_add2 hnb'_even,
                          by simp only [List.length_set, hbuf2l],
                          scb_buf_ok_set2 (hl_to64.symm ▸ hl_lt) hot_lt hcv_bd
                            (hl_to64.symm ▸ hent) hnb'_even hnb2_bl hbuf2_ok, sep_out5 hm5⟩))
                  fun _ hJs_m => scb_lm_ne0_wp hot_bd (hlm2l.symm ▸ hot_mv) hm2
                    (scb_dec_nb_wp hm2 fun nb_bin3 m3 hm3 =>
                      hJs_e (nb', nb_bin3, oom2, lm2, buf2) m3
                        ⟨hnb'_le, hnb'_even, hlm2l, hlm2_cov, hbuf2l, hbuf2_ok, hm3⟩)
                    (head_wp_jump rfl rfl hJs_m)
      · exact absurd hf0 hf_ne
    · rcases hpop with ⟨hf_ne, _⟩ | ⟨_, hrem2, _, _, _, hrest⟩
      · exact absurd hf_0 hf_ne
      · have hrem2' : wp0 + 2 + (rem - 2) = wendN := by
          rw [Nat.add_assoc, Nat.add_sub_cancel' hrem2]; exact hrem_eq
        exact head_wp_add rfl rfl <|
          head_wp_jump rfl (congrArg (BitVec.ofNat 64 nb', ·, ()) (scb_ofNat_add2 wp0))
            (hJs (nb', wp0 + 2, rem - 2, nb_bin2, oom2, lm2, buf2) m2
              ⟨Nat.lt_add_of_pos_right (by decide : 0 < 2),
                Nat.le_trans hwp_lo (Nat.le_add_right wp0 2),
                hrem2' ▸ Nat.le_add_right (wp0 + 2) (rem - 2), hrem2', hrest,
                hnb'_le, hnb'_even, hlm2l, hlm2_cov, hbuf2l, hbuf2_ok, hm2⟩)
  · -- Inner Loop B: clear `lit_mark` on `[woff, wend)`
    let CI : Nat × Nat × List (BitVec 8) → Mem 64 → Prop := fun st m3 =>
      ScbClearInv F_cur h hp buf_p vs ar wv1 buf2 l woffN wendN nb_bin2 oom2 R st.1 st.2.1 st.2.2 m3
    refine scb_while1_ult Prod.fst CI (woffN, wszN, lm2) hwend_n hwend64 hwoff_eq
      ⟨Nat.le_refl woffN, Nat.le_add_right woffN wszN, rfl, hslice0, hlm2l, hlm2_cov, hm2⟩
      (fun _ _ hI => hI.2.1)
      (fun _ ⟨wp2, rem2, lm3⟩ m3 ⟨hwp2_lo, _, hrem2_eq, hslice2, hlm3l, hlm3_cov, hm3⟩
        hwp2_lt ihw2 => ?_)
      (fun ⟨wp2, _, lm3⟩ m3 ⟨_, _, _, _, hlm3l, hlm3_cov, hm3⟩ hwp2_eq =>
        have hmk3 : CongLitMarksClear h.max_vars.toNat lm3 := fun q hq => by
          rcases hlm3_cov q hq with h0 | ⟨p, hp1, hp2, _⟩
          · exact h0
          · exact absurd (Nat.lt_of_le_of_lt (hwp2_eq ▸ hp1) hp2) (Nat.lt_irrefl wendN)
        head_wp_jump rfl rfl (hJ (nb', nb_bin2, oom2, lm3, buf2) m3
          ⟨hnb'_le, hnb'_even, hlm3l, hmk3, hbuf2l, hbuf2_ok, hm3⟩))
    have hwp2_to64 : (BitVec.ofNat 64 wp2).toNat = wp2 :=
      bv64_ofNat_toNat' (Nat.lt_trans hwp2_lt hwend64)
    have hrem2_pos : 0 < rem2 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.add_zero] at hrem2_eq; exact Nat.ne_of_lt hwp2_lt hrem2_eq
    obtain ⟨w0, hw0_get, hpop⟩ := scb_slice_pop hslice2 hrem2_pos
    have hwp2_arr : wp2 < vs.watch_stk.length :=
      hwstl.symm ▸ Nat.lt_of_lt_of_le hwp2_lt hwend_le_wc
    have hw0_eq : vs.watch_stk[wp2]'hwp2_arr = w0 := by
      rw [List.getElem?_eq_getElem hwp2_arr] at hw0_get; exact Option.some.inj hw0_get
    refine scb_wstk_dispatch_wp (ts := [i64]) (fun st => (BitVec.ofNat 64 st.1, ()))
      (fun st m4 => wp2 < st.1 ∧ CI st m4) hwp2_to64 hwp2_arr hw0_eq hm3
      (fun _ st m4 ⟨hgt, hCI⟩ => by exact head_wp_jump rfl rfl (ihw2 st m4 hgt hCI))
      (fun _ hJs hf_ne => ?_) (fun _ hJs hf_0 => ?_)
    · rcases hpop with ⟨_, hot_lt, _, hrest⟩ | ⟨hf0, _⟩
      · have hot_mv : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.max_vars.toNat :=
          Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hcv_le)
        have hot_bd : ((w0 &&& 0x7FFFFFFF#32).setWidth 64).toNat < (h.cur_vars <<< 1).toNat := by
          rw [bv32_zext64_toNat, hnlits_n]; exact hot_lt
        exact scb_lm_set_wp hot_bd (hlm3l.symm ▸ hot_mv) hm3 fun m4 hm4 =>
          head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (scb_ofNat_succ wp2))
            (hJs (wp2 + 1, rem2 - 1, _) m4
              ⟨Nat.lt_succ_self wp2, Nat.le_trans hwp2_lo (Nat.le_succ wp2),
                Nat.succ_le_of_lt hwp2_lt,
                by rw [Nat.add_assoc, Nat.add_sub_cancel' hrem2_pos]; exact hrem2_eq,
                hrest, List.length_set.trans hlm3l,
                scb_lm_clear_bin (hlm3l.symm ▸ hot_mv) hlm3_cov
                  (by rw [hw0_get, Option.getD_some]), hm4⟩)
      · exact absurd hf0 hf_ne
    · rcases hpop with ⟨hf_ne, _⟩ | ⟨_, hrem2_le, cr, hcr_get, hcr_lt, hrest⟩
      · exact absurd hf_0 hf_ne
      · have hrem2' : wp2 + 2 + (rem2 - 2) = wendN := by
          rw [Nat.add_assoc, Nat.add_sub_cancel' hrem2_le]; exact hrem2_eq
        exact head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (scb_ofNat_add2 wp2))
          (hJs (wp2 + 2, rem2 - 2, lm3) m3
            ⟨Nat.lt_add_of_pos_right (by decide : 0 < 2),
              Nat.le_trans hwp2_lo (Nat.le_add_right wp2 2),
              hrem2' ▸ Nat.le_add_right (wp2 + 2) (rem2 - 2), hrem2', hrest, hlm3l,
              scb_lm_clear_large hw0_get hcr_get hf_0 hcr_lt hlm3_cov, hm3⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
