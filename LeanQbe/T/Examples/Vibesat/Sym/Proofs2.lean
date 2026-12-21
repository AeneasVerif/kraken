/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Proofs1
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# `Vibesat.Sym.Proofs2`: `O(1)` Head-Step WP Proofs for `VSB1` Generator & SBP Emitter Primitives

Proves `Func.wp` (`O(1)` head-step proofs) for:
`vsb1_check_gen_clauses`, `vsb1_check_ord_prefix`, and `vsb1_emit_sbp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Vibesat.Common LeanQbe.T.Examples.Vibesat.Xor

/-! ## 0. Pure Bounds, Separation Framing & `O(1)` Head-Step Micro-Kit -/

private theorem p2_add1 {a : BitVec 64} {n : Nat} (h : a.toNat < n) (hn : n < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_toNat a 1#64 (Nat.lt_of_le_of_lt h hn)
private theorem p2_add_k {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]
private theorem p2_sub1 {a : BitVec 64} (h : 1 ≤ a.toNat) : (a - 1#64).toNat = a.toNat - 1 :=
  bv64_sub_toNat a 1#64 h
private theorem p2_off_lt {w off k len : Nat} (hk : off < k) (h : w + k ≤ len) : w + off < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk w) h
private theorem p2_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem p2_tpos2 {tpos tp nTouch : BitVec 64} {len : Nat}
    (hcert : tpos.toNat + 2 * nTouch.toNat ≤ len) (hf : len < 2 ^ 60)
    (ht : tp.toNat < nTouch.toNat) :
    tpos.toNat + 2 * tp.toNat + 1 < len ∧ (tpos + tp * 2#64).toNat = tpos.toNat + 2 * tp.toNat ∧
    (tpos + tp * 2#64 + 1#64).toNat = tpos.toNat + 2 * tp.toNat + 1 := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt ht); rw [Nat.mul_succ] at h1
  have h2 := Nat.le_trans (Nat.add_le_add_left h1 tpos.toNat) hcert; rw [← Nat.add_assoc] at h2
  have h21 : tpos.toNat + 2 * tp.toNat + 1 < len := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
  have h20 := Nat.lt_trans (Nat.lt_succ_self _) h21
  have hf64 : len < 2 ^ 64 := Nat.lt_trans hf (by decide)
  have hm := bv64_mul2_toNat tp
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt h20)) hf64)
  have ha : (tpos + tp * 2#64).toNat = tpos.toNat + 2 * tp.toNat := by
    rw [← hm]; exact bv64_add_toNat tpos _ (Nat.lt_of_le_of_lt (hm.symm ▸ Nat.le_of_lt h20) hf64)
  exact ⟨h21, ha, by rw [← ha]; exact p2_add1 (ha.symm ▸ h20) hf64⟩
private theorem p2_shl1 {u : BitVec 32} (hu : u.toNat < 2 ^ 30) :
    (u <<< (1 : Nat)).toNat = 2 * u.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hu (by decide)) (by decide))]
private theorem p2_shl1_or1 {u : BitVec 32} (hu : u.toNat < 2 ^ 30) :
    ((u <<< (1 : Nat)) ||| 1#32).toNat = 2 * u.toNat + 1 := by
  rw [BitVec.toNat_or, p2_shl1 hu]; change (2 * u.toNat) ||| 1 = 2 * u.toNat + 1
  apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero =>
    rw [Nat.testBit_or, show Nat.testBit 1 0 = true from rfl, Bool.or_true]
    simp only [Nat.testBit_zero, Nat.mul_add_mod_self_left]; decide
  | succ i =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show 1 / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]
    congr 1; rw [Nat.mul_add_div (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2),
      show 1 / 2 = 0 from rfl, Nat.add_zero]
private theorem p2_mul2_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

section Sep
variable {P P' S A B C D R : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat}
  {v : BitVec 32} {m : Mem 64}

private theorem p2_ld_l (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 i32 a = some v) :
    loadVal m i32 a = some v := let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem p2_st_l (hm : (P ⋆ S) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 i32 a ∧ P' (storeMem m1 i32 a v)) :
    storeOk m i32 a ∧ (P' ⋆ S) (storeMem m i32 a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem p2_ld1 (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ S) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi hm
private theorem p2_ld2 (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi (sep_comm P _ ▸ hm)
private theorem p2_st1 (v : BitVec 32) (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ S) m) :
    storeOk m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) ∧ (array (t := i32) a (xs.set i v) ⋆ S)
      (storeMem m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) v) := store_array v (by decide) hi hm
private theorem p2_l31 (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ B ⋆ C ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  p2_ld_l hm fun h1 => p2_ld_l h1 fun h2 => p2_ld1 hi h2
private theorem p2_l32 (hi : i < xs.length) (hm : (A ⋆ array (t := i32) a xs ⋆ C ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  p2_ld_l hm fun h1 => p2_ld_l h1 fun h2 => p2_ld2 hi h2
private theorem p2_l41 (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ B ⋆ C ⋆ D ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  p2_ld_l hm fun h1 => p2_ld_l h1 fun h2 => p2_ld_l h2 fun h3 => p2_ld1 hi h3
private theorem p2_l42 (hi : i < xs.length) (hm : (A ⋆ array (t := i32) a xs ⋆ C ⋆ D ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  p2_ld_l hm fun h1 => p2_ld_l h1 fun h2 => p2_ld_l h2 fun h3 => p2_ld2 hi h3
private theorem p2_l43 (hi : i < xs.length) (hm : (A ⋆ B ⋆ array (t := i32) a xs ⋆ D ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  p2_ld_l hm fun h1 => p2_ld_l h1 fun h2 => p2_ld2 hi h2
private theorem p2_l44 (hi : i < xs.length) (hm : (A ⋆ B ⋆ C ⋆ array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  p2_ld_l hm fun h1 => p2_ld2 hi h1
private theorem p2_st41 (v : BitVec 32) (hi : i < xs.length)
    (hm : (array (t := i32) a xs ⋆ B ⋆ C ⋆ D ⋆ R) m) :
    storeOk m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (array (t := i32) a (xs.set i v) ⋆ B ⋆ C ⋆ D ⋆ R)
      (storeMem m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  p2_st_l hm fun h1 => p2_st_l h1 fun h2 => p2_st_l h2 fun h3 => p2_st1 v hi h3
end Sep

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem p2_zext32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) h
private theorem p2_ld_i32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
      (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (p2_addr4 hn ▸ hl) hk
private theorem p2_ld_imm {base : BitVec 64} {c : BitVec 64} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * c.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm c, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
      (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (p2_addr4 rfl ▸ hl) hk
private theorem p2_st41_arg {base wpos : BitVec 64} {off : Nat} {v : Arg Val i32} {val : BitVec 32}
    {ws : List (BitVec 32)} {B C D R : Mem 64 → Prop} {k : Expr Val Cont rs} (hv : v.val = val)
    (hlen : ws.length = 16384) (hfit : wpos.toNat + off < 16384)
    (hm : (array (t := i32) base ws ⋆ B ⋆ C ⋆ D ⋆ R) m)
    (hk : ∀ m', (ws.set (wpos.toNat + off) val).length = 16384 →
      (array (t := i32) base (ws.set (wpos.toNat + off) val) ⋆ B ⋆ C ⋆ D ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var wpos, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .let_ (Op.mk (.mul i64) (.var a.1, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
        (.var base, .var o.1, ())) fun p => .store v (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_store hv
    (p2_addr4 (p2_add_k (Nat.lt_trans hfit (by decide)))) (p2_st41 val (hlen.symm ▸ hfit) hm)
    fun m' hm' => hk m' (List.length_set.trans hlen) hm'
private theorem p2_st41_imm {base wpos : BitVec 64} {off : Nat} {val : BitVec 32}
    {ws : List (BitVec 32)} {B C D R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlen : ws.length = 16384) (hfit : wpos.toNat + off < 16384)
    (hm : (array (t := i32) base ws ⋆ B ⋆ C ⋆ D ⋆ R) m)
    (hk : ∀ m', (ws.set (wpos.toNat + off) val).length = 16384 →
      (array (t := i32) base (ws.set (wpos.toNat + off) val) ⋆ B ⋆ C ⋆ D ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var wpos, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .let_ (Op.mk (.mul i64) (.var a.1, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
        (.var base, .var o.1, ())) fun p => .store (t := i32) (.imm val) (.var p.1) k) m :=
  p2_st41_arg rfl hlen hfit hm hk
private theorem p2_st41_var {base wpos : BitVec 64} {off : Nat} {val : BitVec 32}
    {ws : List (BitVec 32)} {B C D R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlen : ws.length = 16384) (hfit : wpos.toNat + off < 16384)
    (hm : (array (t := i32) base ws ⋆ B ⋆ C ⋆ D ⋆ R) m)
    (hk : ∀ m', (ws.set (wpos.toNat + off) val).length = 16384 →
      (array (t := i32) base (ws.set (wpos.toNat + off) val) ⋆ B ⋆ C ⋆ D ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var wpos, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .let_ (Op.mk (.mul i64) (.var a.1, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
        (.var base, .var o.1, ())) fun p => .store (t := i32) (.var val) (.var p.1) k) m :=
  p2_st41_arg rfl hlen hfit hm hk
private theorem p2_st41_shl1_or1 {base wpos : BitVec 64} {off : Nat} {u : BitVec 32}
    {ws : List (BitVec 32)} {B C D R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlen : ws.length = 16384) (hfit : wpos.toNat + off < 16384)
    (hm : (array (t := i32) base ws ⋆ B ⋆ C ⋆ D ⋆ R) m)
    (hk : ∀ m', (ws.set (wpos.toNat + off) ((u <<< (1 : Nat)) ||| 1#32)).length = 16384 →
      (array (t := i32) base (ws.set (wpos.toNat + off) ((u <<< (1 : Nat)) ||| 1#32)) ⋆
        B ⋆ C ⋆ D ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var wpos, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .let_ (Op.mk (.mul i64) (.var a.1, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
        (.var base, .var o.1, ())) fun p => .let_ (Op.mk (.shl i32) (.var u, .imm 1#32, ()))
      fun s => .let_ (Op.mk (.or i32) (.var s.1, .imm 1#32, ())) fun r =>
      .store (t := i32) (.var r.1) (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_shl_imm rfl rfl <|
    head_wp_or rfl rfl <| head_wp_store rfl (p2_addr4 (p2_add_k (Nat.lt_trans hfit (by decide))))
      (p2_st41 _ (hlen.symm ▸ hfit) hm) fun m' hm' => hk m' (List.length_set.trans hlen) hm'
private theorem p2_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : va.toNat < vb.toNat → wp Γ Q X e₁ m) (h₂ : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (of_decide_eq_true h)) fun h => h₂ (of_decide_eq_false h)
private theorem p2_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (h₂ : ¬ vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (of_decide_eq_true h)) fun h => h₂ (of_decide_eq_false h)
private theorem p2_jnz_ugt_imm {n : Nat} {va c : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : c.toNat < va.toNat → wp Γ Q X e₁ m) (h₂ : ¬ c.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm c, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m := head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (of_decide_eq_true h)) fun h => h₂ (of_decide_eq_false h)
private theorem p2_jnz_ne0 {n : Nat} {va : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : va ≠ 0 → wp Γ Q X e₁ m) (h₂ : va = 0 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm 0, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m := head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (by simpa [bne_iff_ne] using h)) fun h => h₂ (by simpa [bne_eq_false_iff_eq] using h)
private theorem p2_jnz_eq0 {n : Nat} {va : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : va = 0 → wp Γ Q X e₁ m) (h₂ : va ≠ 0 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm 0, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m := head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (beq_iff_eq.mp h)) fun h => h₂ (beq_eq_false_iff_ne.mp h)
private theorem p2_join {ts : List Ty} (Inv : Tup Val ts → Mem 64 → Prop)
    {body : Tup Val ts → Expr Val Cont rs} {rest : Tup Cont [ts] → Expr Val Cont rs}
    (hb : ∀ xs ml, Inv xs ml → wp Γ Q X (body xs) ml)
    (hr : ∀ (J : Cont ts), (∀ xs ml, Inv xs ml → J xs ml) → wp Γ Q X (rest (J, ())) m) :
    wp Γ Q X (.group (fun _ => Blocks.cons body Blocks.nil) rest) m :=
  wp_join_group Inv (fun _ xs ml h => by rw [Blocks.get_here]; exact hb xs ml h) hr
end Kit

/-! ## 1. `vsb1_check_gen_clauses` -/

private theorem untouched_clause_subsumes_self {permFn : Nat → Nat} {suppWs : List (BitVec 32)}
    {nv : Nat} {c : List Nat} (hlits : ∀ l ∈ c, l < 2 * nv)
    (hid : ∀ v < nv, suppWs.getD v 0#32 = 0#32 → permFn v = 2 * v)
    (hzero : ∀ l ∈ c, suppWs.getD (l / 2) 0#32 = 0#32) :
    ∀ q ∈ c, q ∈ c.map (evalPerm permFn) := fun q hq => by
  have heq := evalPerm_id_of_fixed (hid (q / 2) (Nat.div_lt_of_lt_mul (hlits q hq)) (hzero q hq))
  rw [← heq]; exact List.mem_map_of_mem hq

private theorem vsb1_sep_sw (X Y Z : Mem 64 → Prop) : (X ⋆ Y ⋆ Z) = (X ⋆ Z ⋆ Y) := by
  rw [sep_assoc X Y Z, sep_comm Y Z, ← sep_assoc]

private theorem vsb1_sep_sub_core (A B W0 W1 W2 W3 W4 W5 W6 R : Mem 64 → Prop) :
    (A ⋆ B ⋆ (W0 ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W4 ⋆ W5 ⋆ W6) ⋆ R) =
    (A ⋆ W4 ⋆ W5 ⋆ (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W6 ⋆ R)) := by
  have h1 : (A ⋆ B ⋆ (W0 ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W4 ⋆ W5 ⋆ W6) ⋆ R) =
      (A ⋆ (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W3) ⋆ W4 ⋆ W5 ⋆ W6 ⋆ R) := by simp only [sep_assoc]
  rw [h1, vsb1_sep_sw A (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W3) W4,
    vsb1_sep_sw (A ⋆ W4) (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W3) W5,
    sep_assoc (A ⋆ W4 ⋆ W5) (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W3) W6,
    sep_assoc (A ⋆ W4 ⋆ W5) (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W6) R]

private theorem vsb1_sep_unt_core (A B W0 W1 W2 W3 W4 W5 W6 R : Mem 64 → Prop) :
    (A ⋆ B ⋆ (W0 ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W4 ⋆ W5 ⋆ W6) ⋆ R) =
    (A ⋆ W3 ⋆ (B ⋆ W0 ⋆ W1 ⋆ W2 ⋆ W4 ⋆ W5 ⋆ W6 ⋆ R)) := by
  have h1 : (A ⋆ B ⋆ (W0 ⋆ W1 ⋆ W2 ⋆ W3 ⋆ W4 ⋆ W5 ⋆ W6) ⋆ R) =
      (A ⋆ (B ⋆ W0 ⋆ W1 ⋆ W2) ⋆ W3 ⋆ W4 ⋆ W5 ⋆ W6 ⋆ R) := by simp only [sep_assoc]
  rw [h1, vsb1_sep_sw A (B ⋆ W0 ⋆ W1 ⋆ W2) W3, sep_assoc (A ⋆ W3) (B ⋆ W0 ⋆ W1 ⋆ W2) W4,
    sep_assoc (A ⋆ W3) _ W5, sep_assoc (A ⋆ W3) _ W6, sep_assoc (A ⋆ W3) _ R]

private theorem vsb1_gen_load_offs {cnf cert work : BitVec 64}
    {cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} {m : Mem 64} (hi : i < offsWs.length)
    (hm : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m) :
    loadVal m i32 (work + 65536#64 + BitVec.ofNat 64 (i32.bytes * i)) = some (offsWs[i]'hi) := by
  dsimp only [Vsb1WorkSlices] at hm
  exact p2_ld_l hm fun h1 => p2_ld_l
    (sep_comm (array (t := i32) cnf cs ⋆ array (t := i32) cert certs) _ ▸ h1) fun h2 =>
    p2_ld_l h2 fun h3 => p2_ld_l h3 fun h4 => p2_ld_l h4 fun h5 =>
      p2_ld_l h5 fun h6 => p2_ld_l h6 fun h7 => p2_ld2 hi h7

public theorem vsb1_check_gen_clauses_wp (Γ : Env)
    (hSub : Γ.Has "vsb1_check_subsumed" vsb1CheckSubsumedSpec)
    (hUnt : Γ.Has "vsb1_check_untouched" vsb1CheckUntouchedSpec) :
    ∀ xs m Q X, vsb1CheckGenClausesSpec xs m Q X →
      Func.wp Γ vsb1_check_gen_clauses_body xs m Q X := by
  rintro ⟨cnf, nCls, cert, tpos, nTouch, work, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, ordWs, suppWs, permWs, markWs, seenWs,
      nv, totW, F0, R, hm, hlens, hnv, hnCls, htot4, htotCs, hcs32,
      htposLen, hcert60, hscan, hpermBnd, hidSupp, hmarkZero, hQ⟩
  rcases hlens with ⟨_, hoffsL, _, hsuppL, hpermL, hmarkL, _⟩
  let permFn : Nat → Nat := fun v => (permWs.getD v 0#32).toNat
  have hscanB := scanClausesRel_bounds (Nat.le_trans htot4 htotCs) hscan
  have htkOffsLen : (offsWs.take nCls.toNat).length = nCls.toNat :=
    List.length_take_of_le (hoffsL.symm ▸ hnCls)
  have hF0Len : F0.length = nCls.toNat := by rw [← hscanB.2.2.1, htkOffsLen]
  have hLookup : ∀ k < nCls.toNat, let off := (offsWs.getD k 0#32).toNat
      off < cs.length ∧ off + 1 + (cs.getD off 0#32).toNat ≤ cs.length ∧
      (∀ l ∈ decodeClauseAt cs off, l < 2 * nv) ∧ decodeClauseAt cs off ∈ F0 ∧
      F0.getD k [] = decodeClauseAt cs off := by
    intro k hk
    have hkTk : k < (offsWs.take nCls.toNat).length := htkOffsLen.symm ▸ hk
    have hlk := scanClausesRel_lookup hscan hkTk
    have htkGet : (offsWs.take nCls.toNat)[k]'hkTk = offsWs.getD k 0#32 := by
      rw [List.getElem_take,
        getElem_eq_getD_u32 offsWs k (hoffsL.symm ▸ Nat.lt_of_lt_of_le hk hnCls)]
    rw [htkGet] at hlk
    exact ⟨hlk.2.2.1, hlk.2.2.2.2.1, hscanB.2.2.2 _ hlk.2.2.2.2.2.1,
      hlk.2.2.2.2.2.1, hlk.2.2.2.2.2.2⟩
  let fail0 : ∀ markWs' m', markWs'.length = 16384 → (∀ x < 2 * nv, markWs'.getD x 0#32 = 0#32) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs' seenWs ⋆ R) m' →
      Q (0#64, ()) m' := fun markWs' m' hml hmz hm' =>
    hQ 0#64 markWs' m' hml (Or.inl rfl) hmz hm' fun h => absurd h (by decide)
  have hcs60 : cs.length < 2 ^ 60 := Nat.lt_trans hcs32 (by decide)
  have hnv16 : nv ≤ 16384 := Nat.le_trans hnv (by decide)
  have h2nv16 : 2 * nv ≤ 16384 := Nat.le_trans (Nat.mul_le_mul_left 2 hnv) (by decide)
  show wp Γ Q X (@vsb1_check_gen_clauses_body Val Cont _) mem
  dsimp only [vsb1_check_gen_clauses_body]
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_loop_inv (ts := [i64, i64])
      (fun st ml => ∃ markWs' : List (BitVec 32), markWs'.length = 16384 ∧
        st.1.toNat ≤ nTouch.toNat ∧ st.2.1.toNat ≤ nCls.toNat ∧
        (∀ x < 2 * nv, markWs'.getD x 0#32 = 0#32) ∧
        (∀ k < st.2.1.toNat, ∃ w ∈ F0, ∀ q ∈ w, q ∈ (F0.getD k []).map (evalPerm permFn)) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs' seenWs ⋆ R) ml)
      (fun st _ => nCls.toNat - st.2.1.toNat)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, 0#64, ()) mem
        ⟨markWs, hmarkL, Nat.zero_le _, Nat.zero_le _, hmarkZero,
          fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩))
      fun _ ⟨tp, ci, ⟨⟩⟩ ml ⟨markWs', hmlen, htpLe, hciLe, hmz, hpres, hml⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine p2_jnz_ult (fun hciLt => ?_) fun hciNot => head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun _ => head_wp_ret rfl (fail0 markWs' ml hmlen hmz hml)) fun _ =>
      head_wp_ret rfl <| hQ 1#64 markWs' ml hmlen (Or.inr rfl) hmz hml fun _ c hc => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        have hkLt : k < ci.toNat :=
          (Nat.le_antisymm hciLe (Nat.le_of_not_lt hciNot)).symm ▸ hF0Len ▸ hk
        have hget : F0.getD k [] = F0[k]'hk := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        rw [← hget]; exact hpres k hkLt
  have hciLoad : ci.toNat < offsWs.length := hoffsL.symm ▸ Nat.lt_of_lt_of_le hciLt hnCls
  have hciLk := hLookup ci.toNat hciLt; have hci1 := p2_add1 hciLt nCls.isLt
  have hcOffEq : ((offsWs[ci.toNat]'hciLoad).setWidth 64).toNat =
      (offsWs.getD ci.toNat 0#32).toNat := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 offsWs ci.toNat hciLoad]
  refine p2_join (ts := [i64])
    (fun st mJ => ∃ markWs'' : List (BitVec 32), markWs''.length = 16384 ∧
      st.1.toNat ≤ nTouch.toNat ∧ (∀ x < 2 * nv, markWs''.getD x 0#32 = 0#32) ∧
      (∀ k < ci.toNat + 1, ∃ w ∈ F0, ∀ q ∈ w, q ∈ (F0.getD k []).map (evalPerm permFn)) ∧
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs'' seenWs ⋆ R) mJ)
    (fun ⟨tp', ⟨⟩⟩ mJ ⟨mw'', hml'', htp'', hmz'', hpr'', hmJ⟩ =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (tp', ci + 1#64, ()) mJ
        (hci1 ▸ Nat.sub_lt_sub_left hciLt (Nat.lt_succ_self _))
        ⟨mw'', hml'', htp'', hci1 ▸ Nat.succ_le_of_lt hciLt, hmz'', hci1 ▸ hpr'', hmJ⟩))
    fun J hJ => p2_join (ts := []) (fun _ mU => mU = ml) (fun _ _ hmU => hmU ▸ ?_) fun _ hU => ?_
  · refine p2_ld_i32 rfl (vsb1_gen_load_offs hciLoad hml) <| p2_zext32 <| head_wp_call rfl <|
      hUnt (cnf, (offsWs[ci.toNat]'hciLoad).setWidth 64, work + 196608#64, ()) ml _ X
        ⟨cs, suppWs, nv, _, (vsb1_sep_unt_core ..) ▸ hml, hcOffEq ▸ hciLk.1, hcOffEq ▸ hciLk.2.1,
          hcOffEq ▸ hciLk.2.2.1, hsuppL.symm ▸ hnv16, hcs60, hsuppL.symm ▸ (by decide),
          fun r hr01 hrOk => p2_jnz_eq0 (fun _ => head_wp_ret rfl (fail0 markWs' ml hmlen hmz hml))
            fun hrNe => head_wp_jump rfl rfl (hJ (tp, ()) ml ⟨markWs', hmlen, htpLe, hmz,
              fun k hk => by
                by_cases hkci : k = ci.toNat
                · subst hkci; rw [hciLk.2.2.2.2]
                  exact ⟨_, hciLk.2.2.2.1, untouched_clause_subsumes_self hciLk.2.2.1 hidSupp
                    (hcOffEq ▸ hrOk (hr01.resolve_left hrNe))⟩
                · exact hpres k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkci), hml⟩)⟩
  · refine p2_jnz_ult (fun htpLt => ?_) fun _ => head_wp_jump rfl rfl (hU () ml rfl)
    obtain ⟨hloadT1, htp2, htp21⟩ := p2_tpos2 htposLen hcert60 htpLt
    have hloadT0 := Nat.lt_trans (Nat.lt_succ_self _) hloadT1
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      p2_ld_i32 htp2 (p2_l32 hloadT0 hml) <| p2_zext32 <| head_wp_cmp_eq rfl rfl <|
      head_wp_jnz rfl (fun _ => ?_) fun _ => head_wp_jump rfl rfl (hU () ml rfl)
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      p2_ld_i32 htp21 (p2_l32 hloadT1 hml) <| p2_zext32 <|
      p2_jnz_uge (fun _ => head_wp_ret rfl (fail0 markWs' ml hmlen hmz hml)) fun hwiNot => ?_
    let wiNat := (certs[tpos.toNat + 2 * tp.toNat + 1]'hloadT1).toNat
    have hwiLt : wiNat < nCls.toNat :=
      Nat.lt_of_not_ge (by rw [bv_setWidth64_toNat] at hwiNot; exact hwiNot)
    have hwiLoad : wiNat < offsWs.length := hoffsL.symm ▸ Nat.lt_of_lt_of_le hwiLt hnCls
    have hwiLk := hLookup wiNat hwiLt
    have hwOffEq : ((offsWs[wiNat]'hwiLoad).setWidth 64).toNat =
        (offsWs.getD wiNat 0#32).toNat := by
      rw [bv_setWidth64_toNat, getElem_eq_getD_u32 offsWs wiNat hwiLoad]
    have htp1 := p2_add1 htpLt nTouch.isLt
    refine p2_ld_i32 rfl (vsb1_gen_load_offs hciLoad hml) <| p2_zext32 <|
      p2_ld_i32 (bv_setWidth64_toNat _) (vsb1_gen_load_offs hwiLoad hml) <| p2_zext32 <|
      head_wp_call rfl <| hSub (cnf, (offsWs[ci.toNat]'hciLoad).setWidth 64,
        (offsWs[wiNat]'hwiLoad).setWidth 64, work + 262144#64, work + 327680#64, ()) ml _ X
        ⟨cs, permWs, markWs', nv, _, (vsb1_sep_sub_core ..) ▸ hml, hcOffEq ▸ hciLk.1,
          hcOffEq ▸ hciLk.2.1, hwOffEq ▸ hwiLk.1, hwOffEq ▸ hwiLk.2.1, hcOffEq ▸ hciLk.2.2.1,
          hwOffEq ▸ hwiLk.2.2.1, hpermL.symm ▸ hnv16, hmlen.symm ▸ h2nv16, hcs60,
          hpermL.symm ▸ (by decide), hmlen.symm ▸ (by decide), hpermBnd, hmz,
          fun r markWs'' m2 hml2 hr01 hmz2 hm2 hrSub =>
            have hm2P := (vsb1_sep_sub_core ..).symm ▸ hm2
            p2_jnz_eq0 (fun _ => head_wp_ret rfl (fail0 markWs'' m2 (hml2.trans hmlen) hmz2 hm2P))
              fun hrNe => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJ (tp + 1#64, ()) m2
                ⟨markWs'', hml2.trans hmlen, htp1 ▸ Nat.succ_le_of_lt htpLt, hmz2, fun k hk => by
                  by_cases hkci : k = ci.toNat
                  · subst hkci; rw [hciLk.2.2.2.2]
                    have hsubOk := hrSub (hr01.resolve_left hrNe)
                    rw [hcOffEq, hwOffEq] at hsubOk; exact ⟨_, hwiLk.2.2.2.1, hsubOk⟩
                  · exact hpres k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkci), hm2P⟩)⟩

/-! ## 2. `vsb1_check_ord_prefix` -/

private def OrdPrefixAt (permFn : Nat → Nat) (ordList : List Nat) (q : Nat)
    (pairs : List (Nat × Nat)) : Prop :=
  q ≤ ordList.length ∧
  ∀ tail, OrdPrefixPairs permFn (ordList.drop q) tail →
    OrdPrefixPairs permFn ordList (pairs ++ tail)

private theorem ordPrefixAt_skip {permFn : Nat → Nat} {ordList : List Nat} {q : Nat}
    {pairs : List (Nat × Nat)} (h : OrdPrefixAt permFn ordList q pairs)
    (hq : q < ordList.length) (hfix : permFn (ordList[q]'hq) = 2 * (ordList[q]'hq)) :
    OrdPrefixAt permFn ordList (q + 1) pairs :=
  ⟨Nat.succ_le_of_lt hq, fun tail htail =>
    h.2 tail (List.drop_eq_getElem_cons hq ▸ .skip hfix htail)⟩

private theorem ordPrefixAt_take {permFn : Nat → Nat} {ordList : List Nat} {idx : Nat}
    {pairs : List (Nat × Nat)} (h : OrdPrefixAt permFn ordList idx pairs)
    (hidx : idx < ordList.length) :
    let u := ordList[idx]'hidx
    OrdPrefixAt permFn ordList (idx + 1) (pairs ++ [(u, permFn u)]) :=
  ⟨Nat.succ_le_of_lt hidx, fun _ htail =>
    List.append_assoc .. ▸ h.2 _ (List.drop_eq_getElem_cons hidx ▸ .take htail)⟩

private theorem ordPrefixAt_finish {permFn : Nat → Nat} {ordList : List Nat} {q : Nat}
    {pairs : List (Nat × Nat)} (h : OrdPrefixAt permFn ordList q pairs) :
    OrdPrefixPairs permFn ordList pairs := List.append_nil pairs ▸ h.2 [] (.done (ordList.drop q))

private theorem decodeSbpPairs_snoc (ordWs certs permWs : List (BitVec 32)) (ipos t : Nat)
    (ht : ipos + t < certs.length) :
    decodeSbpPairs ordWs certs permWs ipos (t + 1) = decodeSbpPairs ordWs certs permWs ipos t ++
      [let u := (ordWs.getD (certs[ipos + t]'ht).toNat 0#32).toNat
       (u, (permWs.getD u 0#32).toNat)] := by
  unfold decodeSbpPairs
  rw [slice32_snoc certs ipos t ht, List.map_append, List.map_cons, List.map_nil]

public theorem vsb1_check_ord_prefix_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckOrdPrefixSpec xs m Q X →
      Func.wp Γ vsb1_check_ord_prefix_body xs m Q X := by
  rintro ⟨ordArr, nOrd, cert, ipos, sbpLen, supp, ⟨⟩⟩ mem Q X
    ⟨ordWs, certs, suppWs, permWs, nv, R, hm, hordLen, hcertLen, hsuppLen, _,
      _, hfCert, _, hordBnd, hidSupp, hQ⟩
  let permFn : Nat → Nat := fun v => (permWs.getD v 0#32).toNat
  let ordList : List Nat := (ordWs.take nOrd.toNat).map BitVec.toNat
  have hordListLen : ordList.length = nOrd.toNat := by
    simp only [ordList, List.length_map, List.length_take, Nat.min_eq_left hordLen]
  have hordElem : ∀ k (hk : k < ordList.length), ordList[k]'hk = (ordWs.getD k 0#32).toNat := by
    intro k hk; have hkN : k < nOrd.toNat := hordListLen ▸ hk; dsimp only [ordList]
    rw [List.getElem_map, List.getElem_take,
      getElem_eq_getD_u32 ordWs k (Nat.lt_of_lt_of_le hkN hordLen)]
  have hfail : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) fun h => absurd h (by decide)
  show wp Γ Q X (@vsb1_check_ord_prefix_body Val Cont _) mem
  dsimp only [vsb1_check_ord_prefix_body]
  refine p2_jnz_eq0 (fun _ => head_wp_ret rfl hfail) fun hsbpNe0 =>
    head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hfail) fun hsbpLe0 => ?_
  have hsbpLe : sbpLen.toNat ≤ nOrd.toNat := Nat.le_of_not_lt (of_decide_eq_false hsbpLe0)
  have hsbpPos : 1 ≤ sbpLen.toNat := Nat.pos_of_ne_zero fun h0 => hsbpNe0 (BitVec.eq_of_toNat_eq h0)
  refine wp_loop_inv (ts := [i64, i64])
    (fun st ml => ml = mem ∧ st.2.1.toNat ≤ sbpLen.toNat ∧ st.1.toNat ≤ nOrd.toNat ∧
      (∀ idx ∈ slice32 certs ipos.toNat st.2.1.toNat, idx.toNat < nOrd.toNat) ∧
      OrdPrefixAt permFn ordList st.1.toNat
        (decodeSbpPairs ordWs certs permWs ipos.toNat st.2.1.toNat))
    (fun st _ => sbpLen.toNat - st.2.1.toNat)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, 0#64, ()) mem
      ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by
        simp only [slice32, show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
          List.not_mem_nil] at h, ⟨Nat.zero_le _, fun _ h => h⟩⟩))
    fun _ ⟨q, t, ⟨⟩⟩ ml ⟨hmEq, htLe, _, hidxBnd, hpref⟩ ih => ?_
  subst hmEq; rw [Blocks.get_here]; dsimp only
  refine p2_jnz_ult (fun htLt => ?_) fun htNot =>
    head_wp_ret rfl <| hQ 1#64 (Or.inr rfl) fun _ => by
    have htEq := Nat.le_antisymm htLe (Nat.le_of_not_lt htNot)
    exact ⟨hsbpPos, hsbpLe, htEq ▸ hidxBnd, ordPrefixAt_finish (htEq ▸ hpref)⟩
  have hloadCert := Nat.lt_of_lt_of_le (Nat.add_lt_add_left htLt ipos.toNat) hcertLen
  have hipT := bv64_add_toNat ipos t (Nat.lt_trans hloadCert (Nat.lt_trans hfCert (by decide)))
  have ht1 := p2_add1 htLt sbpLen.isLt
  let idxBv := (certs[ipos.toNat + t.toNat]'hloadCert).setWidth 64
  refine head_wp_add rfl rfl <| p2_ld_i32 hipT (p2_l32 hloadCert hm) <| p2_zext32 <|
    p2_jnz_ult (fun _ => head_wp_ret rfl hfail) fun hqLe0 =>
    p2_jnz_uge (fun _ => head_wp_ret rfl hfail) fun hidxLt0 => ?_
  have hqLeIdx : q.toNat ≤ idxBv.toNat := Nat.le_of_not_lt hqLe0
  have hidxLtN : idxBv.toNat < nOrd.toNat := Nat.lt_of_not_ge hidxLt0
  refine wp_loop_inv (ts := [i64])
    (fun st mlQ => mlQ = ml ∧ st.1.toNat ≤ idxBv.toNat ∧
      OrdPrefixAt permFn ordList st.1.toNat (decodeSbpPairs ordWs certs permWs ipos.toNat t.toNat))
    (fun st _ => idxBv.toNat - st.1.toNat)
    (fun _ hJq => head_wp_jump rfl rfl (hJq (q, ()) ml ⟨rfl, hqLeIdx, hpref⟩))
    fun _ ⟨q', ⟨⟩⟩ mlQ ⟨hmQ, hq'Le, hpref'⟩ ihQ => ?_
  subst hmQ; rw [Blocks.get_here]; dsimp only
  refine p2_jnz_ult (fun hq'Lt => ?_) fun hq'Not => ?_
  · have hq'N := Nat.lt_trans hq'Lt hidxLtN
    have hloadOrdQ := Nat.lt_of_lt_of_le hq'N hordLen
    have hvQ : (ordWs[q'.toNat]'hloadOrdQ).toNat < nv :=
      getElem_eq_getD_u32 ordWs q'.toNat hloadOrdQ ▸ hordBnd q'.toNat hq'N
    have hloadSuppQ := Nat.lt_of_lt_of_le hvQ hsuppLen
    have hq'1 := p2_add1 hq'Lt idxBv.isLt
    refine p2_ld_i32 rfl (p2_l31 hloadOrdQ hm) <| p2_zext32 <|
      p2_ld_i32 (bv_setWidth64_toNat _) (p2_ld_l hm fun h1 => p2_ld2 hloadSuppQ h1) <|
      p2_jnz_ne0 (fun _ => head_wp_ret rfl hfail) fun hsuppZ =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl (ihQ (q' + 1#64, ()) mlQ
          (hq'1 ▸ Nat.sub_lt_sub_left hq'Lt (Nat.lt_succ_self _))
          ⟨rfl, hq'1 ▸ Nat.succ_le_of_lt hq'Lt, by
            have hq'In : q'.toNat < ordList.length := hordListLen.symm ▸ hq'N
            have hfix : permFn (ordList[q'.toNat]'hq'In) = 2 * (ordList[q'.toNat]'hq'In) := by
              rw [hordElem q'.toNat hq'In]
              exact hidSupp _ (hordBnd q'.toNat hq'N) (by
                rwa [getElem_eq_getD_u32 suppWs _ hloadSuppQ, getElem_eq_getD_u32 ordWs _ hloadOrdQ]
                  at hsuppZ)
            exact hq'1 ▸ ordPrefixAt_skip hpref' hq'In hfix⟩)
  · have hq'Eq := Nat.le_antisymm hq'Le (Nat.le_of_not_lt hq'Not)
    have hloadOrdI : idxBv.toNat < ordWs.length := Nat.lt_of_lt_of_le hidxLtN hordLen
    have hvI : (ordWs[idxBv.toNat]'hloadOrdI).toNat < nv :=
      getElem_eq_getD_u32 ordWs _ hloadOrdI ▸ hordBnd _ hidxLtN
    have hloadSuppI := Nat.lt_of_lt_of_le hvI hsuppLen
    have hidx1 := p2_add1 hidxLtN nOrd.isLt
    refine p2_ld_i32 rfl (p2_l31 hloadOrdI hm) <| p2_zext32 <|
      p2_ld_i32 (bv_setWidth64_toNat _) (p2_ld_l hm fun h1 => p2_ld2 hloadSuppI h1) <|
      p2_jnz_eq0 (fun _ => head_wp_ret rfl hfail) fun _ =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl
          (ih (idxBv + 1#64, t + 1#64, ()) mlQ (ht1 ▸ Nat.sub_lt_sub_left htLt (Nat.lt_succ_self _))
            ⟨rfl, ht1 ▸ Nat.succ_le_of_lt htLt, hidx1 ▸ Nat.succ_le_of_lt hidxLtN, fun x hx => by
              rw [ht1, slice32_snoc certs ipos.toNat t.toNat hloadCert, List.mem_append] at hx
              rcases hx with hx1 | hx2
              · exact hidxBnd x hx1
              · rw [List.mem_singleton] at hx2; subst hx2; exact bv_setWidth64_toNat _ ▸ hidxLtN, by
              have hidxIn : idxBv.toNat < ordList.length := hordListLen.symm ▸ hidxLtN
              have htake := ordPrefixAt_take (hq'Eq ▸ hpref') hidxIn
              rw [hordElem _ hidxIn] at htake
              have hsnoc := decodeSbpPairs_snoc ordWs certs permWs ipos.toNat t.toNat hloadCert
              rw [bv_setWidth64_toNat] at htake; rw [hidx1, ht1, hsnoc]; exact htake⟩)

/-! ## 3. `vsb1_emit_sbp` -/

private theorem scanClausesRel_snoc2 {ws : List (BitVec 32)} {twoNv p : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)} (a b : BitVec 32)
    (h : ScanClausesRel ws twoNv 4 p offs cls) (hp4 : 4 ≤ p) (hfit : p + 3 ≤ ws.length)
    (hwlen : ws.length ≤ 16384) (ha : a.toNat < twoNv) (hb : b.toNat < twoNv) :
    let ws' := ((ws.set p 2#32).set (p + 1) a).set (p + 2) b
    ws'.take 4 = ws.take 4 ∧ ScanClausesRel ws' twoNv 4 (p + 3)
      (offs ++ [BitVec.ofNat 32 p]) (cls ++ [[a.toNat, b.toNat]]) := by
  let ws' := ((ws.set p 2#32).set (p + 1) a).set (p + 2) b
  have hws'L : ws'.length = ws.length := by dsimp only [ws']; simp only [List.length_set]
  have hp2 := p2_off_lt (by decide : 2 < 3) hfit
  have hp1 := Nat.lt_trans (Nat.lt_succ_self _) hp2
  have hp0 := Nat.lt_trans (Nat.lt_succ_self _) hp1
  have htkP : ws'.take p = ws.take p := by
    dsimp only [ws']; rw [List.take_set_of_le (Nat.le_add_right p 2),
      List.take_set_of_le (Nat.le_add_right p 1), List.take_set_of_le (Nat.le_refl p)]
  have htk4 : ws'.take 4 = ws.take 4 := by
    dsimp only [ws']; rw [List.take_set_of_le (Nat.le_trans hp4 (Nat.le_add_right p 2)),
      List.take_set_of_le (Nat.le_trans hp4 (Nat.le_add_right p 1)), List.take_set_of_le hp4]
  have hhdr : ws'.getD p 0#32 = 2#32 := by
    dsimp only [ws']
    rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
      getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self p)), getD_set_self _ _ _ _ hp0]
  have hsl : slice32 ws' (p + 1) 2 = [a, b] := by
    apply List.ext_getElem
    · simp only [slice32, List.length_take, List.length_drop, hws'L, List.length_cons,
        List.length_nil]
      exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_assoc p 1 2 ▸ hfit))
    · intro j hj1 hj2
      rw [slice32_getElem ws' (p + 1) 2 j hj1, getElem_eq_getD_u32 ws' _
        (hws'L.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj2 _) (Nat.add_assoc p 1 2 ▸ hfit))]
      match j, hj2 with
      | 0, _ => dsimp only [ws']; rw [Nat.add_zero,
          getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self (p + 1))),
          getD_set_self _ _ _ _ (by simp only [List.length_set]; exact hp1)]; rfl
      | 1, _ => dsimp only [ws']; rw [Nat.add_assoc,
          getD_set_self _ _ _ _ (by simp only [List.length_set]; exact hp2)]; rfl
  exact ⟨htk4, scanClausesRel_snoc (lits := [a, b]) h
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp0 hwlen) (by decide)) (show 2 < 2 ^ 32 by decide)
    (hws'L.symm ▸ hfit) htkP hhdr hsl fun l hl => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> assumption⟩

private theorem scanClausesRel_snoc3 {ws : List (BitVec 32)} {twoNv p : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)} (a b c : BitVec 32)
    (h : ScanClausesRel ws twoNv 4 p offs cls) (hp4 : 4 ≤ p) (hfit : p + 4 ≤ ws.length)
    (hwlen : ws.length ≤ 16384) (ha : a.toNat < twoNv) (hb : b.toNat < twoNv)
    (hc : c.toNat < twoNv) :
    let ws' := (((ws.set p 3#32).set (p + 1) a).set (p + 2) b).set (p + 3) c
    ws'.take 4 = ws.take 4 ∧ ScanClausesRel ws' twoNv 4 (p + 4)
      (offs ++ [BitVec.ofNat 32 p]) (cls ++ [[a.toNat, b.toNat, c.toNat]]) := by
  let ws' := (((ws.set p 3#32).set (p + 1) a).set (p + 2) b).set (p + 3) c
  have hws'L : ws'.length = ws.length := by dsimp only [ws']; simp only [List.length_set]
  have hp3 := p2_off_lt (by decide : 3 < 4) hfit; have hp2 := Nat.lt_trans (Nat.lt_succ_self _) hp3
  have hp1 := Nat.lt_trans (Nat.lt_succ_self _) hp2
  have hp0 := Nat.lt_trans (Nat.lt_succ_self _) hp1
  have htkP : ws'.take p = ws.take p := by
    dsimp only [ws']; rw [List.take_set_of_le (Nat.le_add_right p 3),
      List.take_set_of_le (Nat.le_add_right p 2), List.take_set_of_le (Nat.le_add_right p 1),
      List.take_set_of_le (Nat.le_refl p)]
  have htk4 : ws'.take 4 = ws.take 4 := by
    dsimp only [ws']; rw [List.take_set_of_le (Nat.le_trans hp4 (Nat.le_add_right p 3)),
      List.take_set_of_le (Nat.le_trans hp4 (Nat.le_add_right p 2)),
      List.take_set_of_le (Nat.le_trans hp4 (Nat.le_add_right p 1)), List.take_set_of_le hp4]
  have hhdr : ws'.getD p 0#32 = 3#32 := by
    dsimp only [ws']
    rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 3))),
      getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
      getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self p)), getD_set_self _ _ _ _ hp0]
  have hsl : slice32 ws' (p + 1) 3 = [a, b, c] := by
    apply List.ext_getElem
    · simp only [slice32, List.length_take, List.length_drop, hws'L, List.length_cons,
        List.length_nil]
      exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_assoc p 1 3 ▸ hfit))
    · intro j hj1 hj2
      rw [slice32_getElem ws' (p + 1) 3 j hj1, getElem_eq_getD_u32 ws' _
        (hws'L.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj2 _) (Nat.add_assoc p 1 3 ▸ hfit))]
      match j, hj2 with
      | 0, _ => dsimp only [ws']; rw [Nat.add_zero,
          getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 1 < 3) p)),
          getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self (p + 1))),
          getD_set_self _ _ _ _ (by simp only [List.length_set]; exact hp1)]; rfl
      | 1, _ => dsimp only [ws']; rw [Nat.add_assoc,
          getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self (p + 2))),
          getD_set_self _ _ _ _ (by simp only [List.length_set]; exact hp2)]; rfl
      | 2, _ => dsimp only [ws']; rw [Nat.add_assoc,
          getD_set_self _ _ _ _ (by simp only [List.length_set]; exact hp3)]; rfl
  exact ⟨htk4, scanClausesRel_snoc (lits := [a, b, c]) h
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp0 hwlen) (by decide)) (show 3 < 2 ^ 32 by decide)
    (hws'L.symm ▸ hfit) htkP hhdr hsl fun l hl => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> assumption⟩

private theorem decodeSbpPairs_cons (ordWs certs permWs : List (BitVec 32)) (pos len : Nat)
    (hlen : 1 ≤ len) (hfit : pos + len ≤ certs.length) :
    decodeSbpPairs ordWs certs permWs pos len =
      (let u := (ordWs.getD (certs.getD pos 0#32).toNat 0#32).toNat
       (u, (permWs.getD u 0#32).toNat)) ::
        decodeSbpPairs ordWs certs permWs (pos + 1) (len - 1) := by
  unfold decodeSbpPairs slice32
  have hposLt : pos < certs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlen) hfit
  rw [List.drop_eq_getElem_cons hposLt]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen) with ⟨k, rfl⟩
  simp only [List.take_succ_cons, List.map_cons, getElem_eq_getD_u32 certs pos hposLt]; rfl

private theorem sbpAuxCount_decode (ordWs certs permWs : List (BitVec 32)) (ipos sbpLen : Nat)
    (h1 : 1 ≤ sbpLen) (hfit : ipos + sbpLen ≤ certs.length) :
    sbpAuxCount (decodeSbpPairs ordWs certs permWs ipos sbpLen) = sbpLen - 1 := by
  rw [decodeSbpPairs_cons ordWs certs permWs ipos sbpLen h1 hfit]
  unfold sbpAuxCount decodeSbpPairs slice32
  simp only [List.length_map, List.length_take, List.length_drop]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le'
    (by rw [Nat.add_assoc, Nat.add_sub_of_le h1]; exact hfit))

private theorem emit_sbp_tail_step (ordWs certs permWs : List (BitVec 32))
    (ipos sbpLen curMv tNat prevUNat prevLNat : Nat) (Femit : List (List Nat))
    (ht1Ge : 1 ≤ tNat) (htLt : tNat < sbpLen) (hcertLen : ipos + sbpLen ≤ certs.length) :
    let uVal := ordWs.getD (certs.getD (ipos + tNat) 0#32).toNat 0#32
    let lVal := permWs.getD uVal.toNat 0#32
    let auxNat := curMv + (tNat - 1)
    let Fmid := (Femit ++
      (if tNat = 1 then [[prevLNat, 2 * auxNat]]
       else [[2 * (curMv + (tNat - 2)) + 1, prevLNat, 2 * auxNat]])) ++
      (if tNat = 1 then [[2 * prevUNat + 1, 2 * auxNat]]
       else [[2 * (curMv + (tNat - 2)) + 1, 2 * prevUNat + 1, 2 * auxNat]])
    (Fmid ++ [[2 * auxNat + 1, 2 * uVal.toNat + 1, lVal.toNat]]) ++
      sbpTailClauses (curMv + ((tNat + 1) - 1)) uVal.toNat lVal.toNat
        (if tNat + 1 = 1 then none else some (curMv + ((tNat + 1) - 2)))
        (decodeSbpPairs ordWs certs permWs (ipos + (tNat + 1)) (sbpLen - (tNat + 1))) =
    Femit ++ sbpTailClauses (curMv + (tNat - 1)) prevUNat prevLNat
      (if tNat = 1 then none else some (curMv + (tNat - 2)))
      (decodeSbpPairs ordWs certs permWs (ipos + tNat) (sbpLen - tNat)) := by
  intro uVal lVal auxNat Fmid
  have hsubPos : 1 ≤ sbpLen - tNat := Nat.sub_pos_of_lt htLt
  have hfitSub : ipos + tNat + (sbpLen - tNat) ≤ certs.length := by
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt htLt)]; exact hcertLen
  rw [decodeSbpPairs_cons ordWs certs permWs (ipos + tNat) (sbpLen - tNat) hsubPos hfitSub]
  dsimp only [Fmid, auxNat, uVal, lVal]
  have ht1Ne : tNat + 1 ≠ 1 := Nat.ne_of_gt (Nat.add_lt_add_right ht1Ge 1)
  have hip : ipos + tNat + 1 = ipos + (tNat + 1) := Nat.add_assoc ..
  have hsb : sbpLen - tNat - 1 = sbpLen - (tNat + 1) := Nat.sub_sub ..
  have haux : curMv + (tNat - 1) + 1 = curMv + (tNat + 1 - 1) := by
    rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.sub_add_cancel ht1Ge]
  have hprev : curMv + (tNat + 1 - 2) = curMv + (tNat - 1) := by
    rw [show tNat + 1 - 2 = tNat - 1 from by rw [show (2 : Nat) = 1 + 1 from rfl, ← Nat.sub_sub,
      Nat.add_sub_cancel]]
  by_cases ht1 : tNat = 1
  · subst ht1
    simp only [↓reduceIte, ht1Ne, haux, hprev, hip, hsb, sbpTailClauses,
      List.append_assoc, List.cons_append, List.nil_append]
  · simp only [ht1, ht1Ne, ↓reduceIte, haux, hprev, hip, hsb, sbpTailClauses,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem emit_sbp_mid_t1 {wsT : List (BitVec 32)} {newMv wpos auxNat : Nat}
    {offsT : List (BitVec 32)} {Femit : List (List Nat)} (prevU prevL auxBv : BitVec 32)
    (hwsTLen : wsT.length = 16384) (hw4 : 4 ≤ wpos) (hwFit6 : wpos + 6 ≤ 16384)
    (hnewMv : newMv ≤ 65536) (hprevU : prevU.toNat < newMv) (hprevL : prevL.toNat < 2 * newMv)
    (hauxLt : auxNat < newMv) (hposY : (auxBv <<< (1 : Nat)).toNat = 2 * auxNat)
    (hscanT : ScanClausesRel wsT (2 * newMv) 4 wpos offsT Femit) :
    let ws6 := (((((wsT.set wpos 2#32).set (wpos + 1) prevL).set (wpos + 2)
      (auxBv <<< (1 : Nat))).set (wpos + 3) 2#32).set (wpos + 4)
      ((prevU <<< (1 : Nat)) ||| 1#32)).set (wpos + 5) (auxBv <<< (1 : Nat))
    ws6.take 4 = wsT.take 4 ∧
    ScanClausesRel ws6 (2 * newMv) 4 (wpos + 6)
      ((offsT ++ [BitVec.ofNat 32 wpos]) ++ [BitVec.ofNat 32 (wpos + 3)])
      ((Femit ++ [[prevL.toNat, 2 * auxNat]]) ++ [[2 * prevU.toNat + 1, 2 * auxNat]]) := by
  have hwFit3 : wpos + 3 ≤ wsT.length :=
    hwsTLen.symm ▸ Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) wpos) hwFit6
  have h2aux : (auxBv <<< (1 : Nat)).toNat < 2 * newMv :=
    hposY.symm ▸ Nat.mul_lt_mul_of_pos_left hauxLt (by decide)
  have hsn1 := scanClausesRel_snoc2 prevL (auxBv <<< (1 : Nat)) hscanT hw4 hwFit3
    (hwsTLen ▸ Nat.le_refl _) hprevL h2aux
  rw [hposY] at hsn1
  have hprevU30 : prevU.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hprevU (Nat.le_trans hnewMv (by decide))
  have hnegU : ((prevU <<< (1 : Nat)) ||| 1#32).toNat < 2 * newMv :=
    p2_shl1_or1 hprevU30 ▸ p2_mul2_add1_lt hprevU
  have hsn2 := scanClausesRel_snoc2 ((prevU <<< (1 : Nat)) ||| 1#32) (auxBv <<< (1 : Nat)) hsn1.2
    (Nat.le_trans hw4 (Nat.le_add_right wpos 3))
    (by simp only [List.length_set, hwsTLen]; exact Nat.add_assoc wpos 3 3 ▸ hwFit6)
    (by simp only [List.length_set, hwsTLen]; exact Nat.le_refl _) hnegU h2aux
  rw [p2_shl1_or1 hprevU30, hposY, Nat.add_assoc wpos 3 3] at hsn2
  exact ⟨hsn2.1.trans hsn1.1, hsn2.2⟩

private theorem emit_sbp_mid_tge2 {wsT : List (BitVec 32)} {newMv wpos auxNat prevY : Nat}
    {offsT : List (BitVec 32)} {Femit : List (List Nat)} (prevU prevL auxBv pny : BitVec 32)
    (hwsTLen : wsT.length = 16384) (hw4 : 4 ≤ wpos) (hwFit8 : wpos + 8 ≤ 16384)
    (hnewMv : newMv ≤ 65536) (hprevU : prevU.toNat < newMv) (hprevL : prevL.toNat < 2 * newMv)
    (hauxLt : auxNat < newMv) (hpyLt : prevY < newMv) (hpny : pny.toNat = 2 * prevY + 1)
    (hposY : (auxBv <<< (1 : Nat)).toNat = 2 * auxNat)
    (hscanT : ScanClausesRel wsT (2 * newMv) 4 wpos offsT Femit) :
    let ws8 := (((((((wsT.set wpos 3#32).set (wpos + 1) pny).set (wpos + 2) prevL).set (wpos + 3)
      (auxBv <<< (1 : Nat))).set (wpos + 4) 3#32).set (wpos + 5) pny).set (wpos + 6)
      ((prevU <<< (1 : Nat)) ||| 1#32)).set (wpos + 7) (auxBv <<< (1 : Nat))
    ws8.take 4 = wsT.take 4 ∧
    ScanClausesRel ws8 (2 * newMv) 4 (wpos + 8)
      ((offsT ++ [BitVec.ofNat 32 wpos]) ++ [BitVec.ofNat 32 (wpos + 4)])
      ((Femit ++ [[2 * prevY + 1, prevL.toNat, 2 * auxNat]]) ++
        [[2 * prevY + 1, 2 * prevU.toNat + 1, 2 * auxNat]]) := by
  have hwFit4 : wpos + 4 ≤ wsT.length :=
    hwsTLen.symm ▸ Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) wpos) hwFit8
  have hpnyLt : pny.toNat < 2 * newMv := hpny.symm ▸ p2_mul2_add1_lt hpyLt
  have h2aux : (auxBv <<< (1 : Nat)).toNat < 2 * newMv :=
    hposY.symm ▸ Nat.mul_lt_mul_of_pos_left hauxLt (by decide)
  have hsn1 := scanClausesRel_snoc3 pny prevL (auxBv <<< (1 : Nat)) hscanT hw4 hwFit4
    (hwsTLen ▸ Nat.le_refl _) hpnyLt hprevL h2aux
  rw [hpny, hposY] at hsn1
  have hprevU30 : prevU.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hprevU (Nat.le_trans hnewMv (by decide))
  have hnegU : ((prevU <<< (1 : Nat)) ||| 1#32).toNat < 2 * newMv :=
    p2_shl1_or1 hprevU30 ▸ p2_mul2_add1_lt hprevU
  have hsn2 := scanClausesRel_snoc3 pny ((prevU <<< (1 : Nat)) ||| 1#32) (auxBv <<< (1 : Nat))
    hsn1.2 (Nat.le_trans hw4 (Nat.le_add_right wpos 4))
    (by simp only [List.length_set, hwsTLen]; exact Nat.add_assoc wpos 4 4 ▸ hwFit8)
    (by simp only [List.length_set, hwsTLen]; exact Nat.le_refl _) hpnyLt hnegU h2aux
  rw [hpny, p2_shl1_or1 hprevU30, hposY, Nat.add_assoc wpos 4 4] at hsn2
  exact ⟨hsn2.1.trans hsn1.1, hsn2.2⟩

private theorem emit_sbp_finalize_decoded
    {outWs wsT offsT : List (BitVec 32)} {curMv tailLen wposNat : Nat} {sbpLen : BitVec 64}
    {Femit : List (List Nat)} (houtL : outWs.length = 16384) (hwsTLen : wsT.length = 16384)
    (hmagic : outWs.getD 0 0#32 = cnf1Magic) (hmvEq : curMv = (outWs.getD 1 0#32).toNat)
    (htailEq : tailLen = sbpLen.toNat - 1) (hsbp1 : 1 ≤ sbpLen.toNat)
    (hmvFit : curMv + tailLen ≤ 65536)
    (hncFit : (outWs.getD 2 0#32).toNat + 1 + tailLen * 3 ≤ 16384)
    (hw4 : 4 ≤ wposNat) (hwFitW : wposNat ≤ 16384) (htk4 : wsT.take 4 = outWs.take 4)
    (hoffsL : offsT.length = (outWs.getD 2 0#32).toNat + 1 + 3 * tailLen)
    (hscanT : ScanClausesRel wsT (2 * (curMv + tailLen)) 4 wposNat offsT Femit) :
    let pkW := ((wsT.set 1
      (((outWs[1]'(houtL.symm ▸ by decide)).setWidth 64 + (sbpLen - 1#64)).setWidth 32)).set 2
      (((outWs[2]'(houtL.symm ▸ by decide)).setWidth 64 + 1#64 +
        (sbpLen - 1#64) * 3#64).setWidth 32)).set 3 ((BitVec.ofNat 64 wposNat).setWidth 32)
    pkW.length = 16384 ∧ Cnf1Decoded pkW (curMv + tailLen) Femit := by
  let v1 := ((outWs[1]'(houtL.symm ▸ by decide)).setWidth 64 + (sbpLen - 1#64)).setWidth 32
  let v2 := ((outWs[2]'(houtL.symm ▸ by decide)).setWidth 64 + 1#64 +
    (sbpLen - 1#64) * 3#64).setWidth 32
  let v3 := (BitVec.ofNat 64 wposNat).setWidth 32
  let pkW := ((wsT.set 1 v1).set 2 v2).set 3 v3
  have hpkWL : pkW.length = 16384 := by simp only [pkW, List.length_set, hwsTLen]
  have htailBv : (sbpLen - 1#64).toNat = tailLen := (p2_sub1 hsbp1).trans htailEq.symm
  have hscanEnd : ScanClausesRel pkW (2 * (curMv + tailLen)) 4 wposNat offsT Femit :=
    scanClausesRel_congr_ge hscanT (hpkWL.symm ▸ hwFitW) fun k hk4 _ => by
      dsimp only [pkW]
      rw [getD_set_ne _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 4) hk4)),
        getD_set_ne _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 4) hk4)),
        getD_set_ne _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 4) hk4))]
  have hget0 : pkW.getD 0 0#32 = cnf1Magic := by
    dsimp only [pkW]
    rw [getD_set_ne _ _ _ (by decide), getD_set_ne _ _ _ (by decide), getD_set_ne _ _ _ (by decide)]
    have h0 : (wsT.take 4)[0]? = (outWs.take 4)[0]? := congrArg (·[0]?) htk4
    rw [List.getElem?_take_of_lt (by decide), List.getElem?_take_of_lt (by decide)] at h0
    simp only [List.getD_eq_getElem?_getD] at hmagic ⊢; rwa [h0]
  have hget1 : (pkW.getD 1 0#32).toNat = curMv + tailLen := by
    have hmv32 : curMv + tailLen < 2 ^ 32 := Nat.lt_of_le_of_lt hmvFit (by decide)
    dsimp only [pkW, v1]
    rw [getD_set_ne _ _ _ (by decide), getD_set_ne _ _ _ (by decide),
      getD_set_self _ _ _ _ (hwsTLen.symm ▸ by decide), BitVec.toNat_setWidth, BitVec.toNat_add,
      bv_setWidth64_toNat, getElem_eq_getD_u32 outWs 1 (houtL.symm ▸ by decide), ← hmvEq, htailBv,
      Nat.mod_eq_of_lt (Nat.lt_trans hmv32 (by decide)), Nat.mod_eq_of_lt hmv32]
  have hget2 : (pkW.getD 2 0#32).toNat = (outWs.getD 2 0#32).toNat + 1 + 3 * tailLen := by
    have hnc32 : (outWs.getD 2 0#32).toNat + 1 + tailLen * 3 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hncFit (by decide)
    have hnc1 : (outWs.getD 2 0#32).toNat + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hnc32) (by decide)
    have hm3 : ((sbpLen - 1#64) * 3#64).toNat = tailLen * 3 := by
      rw [BitVec.toNat_mul, htailBv, show (3#64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hnc32)
          (by decide))]
    dsimp only [pkW, v2]
    rw [getD_set_ne _ _ _ (by decide),
      getD_set_self _ _ _ _ (by simp only [List.length_set, hwsTLen]; decide),
      BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, bv_setWidth64_toNat,
      getElem_eq_getD_u32 outWs 2 (houtL.symm ▸ by decide), hm3, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hnc1, Nat.mod_eq_of_lt (Nat.lt_trans hnc32 (by decide)),
      Nat.mod_eq_of_lt hnc32, Nat.mul_comm tailLen 3]
  have hget3 : (pkW.getD 3 0#32).toNat = wposNat := by
    have hw32 : wposNat < 2 ^ 32 := Nat.lt_of_le_of_lt hwFitW (by decide)
    dsimp only [pkW, v3]
    rw [getD_set_self _ _ _ _ (by simp only [List.length_set, hwsTLen]; decide),
      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hw32 (by decide)), Nat.mod_eq_of_lt hw32]
  refine ⟨hpkWL, hpkWL.symm ▸ (by decide), hget0, hget1.symm, Nat.lt_of_le_of_lt hmvFit (by decide),
    hget3.symm ▸ hw4, hget3.symm ▸ hpkWL.symm ▸ hwFitW, offsT, hget2.symm ▸ hoffsL,
    hget3.symm ▸ scanClausesRel_take_self (hpkWL.symm ▸ hwFitW) hscanEnd⟩

private def EmitSbpLoopInv (outCnf ordArr cert permVar ipos sbpLen : BitVec 64)
    (outWs ordWs certs permWs : List (BitVec 32))
    (mv0 curMv curNc wpos0 : Nat) (Facc : List (List Nat)) (R : Mem 64 → Prop)
    (st : Tup Val [i64, i32, i32, i64]) (ml : Mem 64) : Prop :=
  let wpos := st.1; let prevU := st.2.1; let prevL := st.2.2.1; let t := st.2.2.2.1
  ∃ (wsT offsT : List (BitVec 32)) (Femit : List (List Nat)),
    wsT.length = 16384 ∧ 1 ≤ t.toNat ∧ t.toNat ≤ sbpLen.toNat ∧ 4 ≤ wpos.toNat ∧
    wpos.toNat ≤ wpos0 + 3 + 12 * (t.toNat - 1) ∧
    offsT.length = curNc + 1 + 3 * (t.toNat - 1) ∧
    prevU.toNat < mv0 ∧ prevL.toNat < 2 * mv0 ∧ wsT.take 4 = outWs.take 4 ∧
    ScanClausesRel wsT (2 * (curMv + (sbpLen.toNat - 1))) 4 wpos.toNat offsT Femit ∧
    Femit ++ sbpTailClauses (curMv + (t.toNat - 1)) prevU.toNat prevL.toNat
      (if t.toNat = 1 then none else some (curMv + (t.toNat - 2)))
      (decodeSbpPairs ordWs certs permWs (ipos.toNat + t.toNat) (sbpLen.toNat - t.toNat)) =
      Facc ++ sbpGenClauses curMv (decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat) ∧
    (array (t := i32) outCnf wsT ⋆ array (t := i32) ordArr ordWs ⋆
      array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) ml

private def EmitSbpMidInv (outCnf ordArr cert permVar wpos t : BitVec 64)
    (prevU prevL : BitVec 32) (wsT offsT ordWs certs permWs : List (BitVec 32))
    (curMv newMv : Nat) (Femit : List (List Nat)) (R : Mem 64 → Prop)
    (st : Tup Val [i64]) (mMid : Mem 64) : Prop :=
  let wposMid := st.1; let auxNat := curMv + (t.toNat - 1)
  ∃ (wsMid offsMid : List (BitVec 32)) (Fmid : List (List Nat)),
    wsMid.length = 16384 ∧ wposMid.toNat = wpos.toNat + (if t.toNat = 1 then 6 else 8) ∧
    offsMid.length = offsT.length + 2 ∧ wsMid.take 4 = wsT.take 4 ∧
    ScanClausesRel wsMid (2 * newMv) 4 wposMid.toNat offsMid Fmid ∧
    Fmid = (Femit ++
      (if t.toNat = 1 then [[prevL.toNat, 2 * auxNat]]
       else [[2 * (curMv + (t.toNat - 2)) + 1, prevL.toNat, 2 * auxNat]])) ++
      (if t.toNat = 1 then [[2 * prevU.toNat + 1, 2 * auxNat]]
       else [[2 * (curMv + (t.toNat - 2)) + 1, 2 * prevU.toNat + 1, 2 * auxNat]]) ∧
    (array (t := i32) outCnf wsMid ⋆ array (t := i32) ordArr ordWs ⋆
      array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) mMid

private theorem emit_sbp_lookup_pair {certs ordWs permWs : List (BitVec 32)}
    {idxNat mv0 nOrd : Nat} (hidxC : idxNat < certs.length) (hordL : nOrd ≤ ordWs.length)
    (hpermL : mv0 ≤ permWs.length) (hidxOrd : (certs.getD idxNat 0#32).toNat < nOrd)
    (hordBnd : ∀ i < nOrd, (ordWs.getD i 0#32).toNat < mv0)
    (hpermBnd : ∀ v < mv0, (permWs.getD v 0#32).toNat < 2 * mv0) :
    ∃ (hloadOrd : (certs[idxNat]'hidxC).toNat < ordWs.length)
      (hloadPerm : (ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat < permWs.length),
      (ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd) =
        ordWs.getD (certs.getD idxNat 0#32).toNat 0#32 ∧
      (ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat < mv0 ∧
      (permWs[(ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat]'hloadPerm) =
        permWs.getD (ordWs.getD (certs.getD idxNat 0#32).toNat 0#32).toNat 0#32 ∧
      (permWs[(ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat]'hloadPerm).toNat < 2 * mv0 := by
  have hloadOrd : (certs[idxNat]'hidxC).toNat < ordWs.length :=
    getElem_eq_getD_u32 certs idxNat hidxC ▸ Nat.lt_of_lt_of_le hidxOrd hordL
  have huEq : (ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd) =
      ordWs.getD (certs.getD idxNat 0#32).toNat 0#32 := by
    rw [getElem_eq_getD_u32 ordWs _ hloadOrd, getElem_eq_getD_u32 certs idxNat hidxC]
  have huLt : (ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat < mv0 := huEq ▸ hordBnd _ hidxOrd
  have hloadPerm : (ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat < permWs.length :=
    Nat.lt_of_lt_of_le huLt hpermL
  have hlEq : (permWs[(ordWs[(certs[idxNat]'hidxC).toNat]'hloadOrd).toNat]'hloadPerm) =
      permWs.getD (ordWs.getD (certs.getD idxNat 0#32).toNat 0#32).toNat 0#32 := by
    rw [getElem_eq_getD_u32 permWs _ hloadPerm, huEq]
  exact ⟨hloadOrd, hloadPerm, huEq, huLt, hlEq, hlEq ▸ hpermBnd _ (hordBnd _ hidxOrd)⟩

private theorem emit_sbp_wpos_fit {wpos wpos0 t sbpLen : Nat}
    (ht1 : 1 ≤ t) (htLt : t < sbpLen) (hwBnd : wpos ≤ wpos0 + 3 + 12 * (t - 1))
    (hwFit : wpos0 + 3 + (sbpLen - 1) * 12 ≤ 16384) : wpos + 12 ≤ 16384 := by
  have hstep : 12 * (t - 1) + 12 ≤ (sbpLen - 1) * 12 := by
    rw [Nat.mul_comm (sbpLen - 1) 12, show 12 * (t - 1) + 12 = 12 * (t - 1 + 1) from by
      rw [Nat.mul_add, Nat.mul_one], Nat.sub_add_cancel ht1]
    exact Nat.mul_le_mul_left 12 (Nat.le_sub_of_add_le htLt)
  exact Nat.le_trans (Nat.add_le_add_right hwBnd 12)
    (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hstep _) hwFit)

private theorem emit_sbp_post_join_step
    {outCnf ordArr cert permVar ipos sbpLen wpos wposMid t : BitVec 64}
    {prevU prevL auxBv uBv lBv : BitVec 32}
    {outWs wsT wsMid offsT offsMid ordWs certs permWs : List (BitVec 32)}
    {mv0 curMv curNc wpos0 : Nat} {Facc Femit Fmid : List (List Nat)}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hcertLen : ipos.toNat + sbpLen.toNat ≤ certs.length)
    (hmvLe : mv0 ≤ curMv) (hmvFit : curMv + (sbpLen.toNat - 1) ≤ 65536)
    (hwFit : wpos0 + 3 + (sbpLen.toNat - 1) * 12 ≤ 16384)
    (ht1Ge : 1 ≤ t.toNat) (htLt : t.toNat < sbpLen.toNat) (hw4 : 4 ≤ wpos.toNat)
    (hwBnd : wpos.toNat ≤ wpos0 + 3 + 12 * (t.toNat - 1))
    (hoffsTLen : offsT.length = curNc + 1 + 3 * (t.toNat - 1)) (htk4 : wsT.take 4 = outWs.take 4)
    (htailEq : Femit ++ sbpTailClauses (curMv + (t.toNat - 1)) prevU.toNat prevL.toNat
      (if t.toNat = 1 then none else some (curMv + (t.toNat - 2)))
      (decodeSbpPairs ordWs certs permWs (ipos.toNat + t.toNat) (sbpLen.toNat - t.toNat)) =
      Facc ++ sbpGenClauses curMv (decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat))
    (hwsMidL : wsMid.length = 16384)
    (hwMidEq : wposMid.toNat = wpos.toNat + (if t.toNat = 1 then 6 else 8))
    (hoffsMidL : offsMid.length = offsT.length + 2) (htkMid : wsMid.take 4 = wsT.take 4)
    (hscanMid : ScanClausesRel wsMid (2 * (curMv + (sbpLen.toNat - 1))) 4 wposMid.toNat
      offsMid Fmid)
    (hFmidEq : Fmid = (Femit ++
      (if t.toNat = 1 then [[prevL.toNat, 2 * (curMv + (t.toNat - 1))]]
       else [[2 * (curMv + (t.toNat - 2)) + 1, prevL.toNat, 2 * (curMv + (t.toNat - 1))]])) ++
      (if t.toNat = 1 then [[2 * prevU.toNat + 1, 2 * (curMv + (t.toNat - 1))]]
       else [[2 * (curMv + (t.toNat - 2)) + 1, 2 * prevU.toNat + 1,
         2 * (curMv + (t.toNat - 1))]]))
    (huEq : uBv = ordWs.getD (certs.getD (ipos.toNat + t.toNat) 0#32).toNat 0#32)
    (hlEq : lBv = permWs.getD uBv.toNat 0#32) (huLt : uBv.toNat < mv0) (hlLt : lBv.toNat < 2 * mv0)
    (hnegYNat : ((auxBv <<< (1 : Nat)) ||| 1#32).toNat = 2 * (curMv + (t.toNat - 1)) + 1)
    (ht1Step : (t + 1#64).toNat = t.toNat + 1)
    (hmem4 : (array (t := i32) outCnf ((((wsMid.set wposMid.toNat 3#32).set (wposMid.toNat + 1)
      ((auxBv <<< (1 : Nat)) ||| 1#32)).set (wposMid.toNat + 2)
      ((uBv <<< (1 : Nat)) ||| 1#32)).set (wposMid.toNat + 3) lBv) ⋆ array (t := i32) ordArr ordWs ⋆
      array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) m4) :
    EmitSbpLoopInv outCnf ordArr cert permVar ipos sbpLen outWs ordWs certs permWs
      mv0 curMv curNc wpos0 Facc R (wposMid + 4#64, uBv, lBv, t + 1#64, ()) m4 := by
  have hmidLe8 : wposMid.toNat ≤ wpos.toNat + 8 := by
    rw [hwMidEq]; by_cases ht1 : t.toNat = 1
    · simp only [ht1, ↓reduceIte]; exact Nat.add_le_add_left (by decide) _
    · simp only [ht1, ↓reduceIte]; exact Nat.le_refl _
  have hwMid4 : 4 ≤ wposMid.toNat := by
    rw [hwMidEq]; exact Nat.le_trans hw4 (Nat.le_add_right _ _)
  have hw12 := emit_sbp_wpos_fit ht1Ge htLt hwBnd hwFit
  have hwMidFit4 : wposMid.toNat + 4 ≤ 16384 :=
    Nat.le_trans (Nat.add_le_add_right hmidLe8 4) (Nat.add_assoc wpos.toNat 8 4 ▸ hw12)
  have huValLt : uBv.toNat < curMv + (sbpLen.toNat - 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le huLt hmvLe) (Nat.le_add_right _ _)
  have hlValLt : lBv.toNat < 2 * (curMv + (sbpLen.toNat - 1)) :=
    Nat.lt_of_lt_of_le hlLt (Nat.mul_le_mul_left 2 (Nat.le_trans hmvLe (Nat.le_add_right _ _)))
  have hauxLt : curMv + (t.toNat - 1) < curMv + (sbpLen.toNat - 1) :=
    Nat.add_lt_add_left (Nat.sub_lt_sub_right ht1Ge htLt) curMv
  have hnegYLt : ((auxBv <<< (1 : Nat)) ||| 1#32).toNat < 2 * (curMv + (sbpLen.toNat - 1)) :=
    hnegYNat.symm ▸ p2_mul2_add1_lt hauxLt
  have hu30 : uBv.toNat < 2 ^ 30 := Nat.lt_of_lt_of_le huValLt (Nat.le_trans hmvFit (by decide))
  have hnegULt : ((uBv <<< (1 : Nat)) ||| 1#32).toNat < 2 * (curMv + (sbpLen.toNat - 1)) :=
    p2_shl1_or1 hu30 ▸ p2_mul2_add1_lt huValLt
  have hsn3 := scanClausesRel_snoc3 ((auxBv <<< (1 : Nat)) ||| 1#32) ((uBv <<< (1 : Nat)) ||| 1#32)
    lBv hscanMid hwMid4 (hwsMidL.symm ▸ hwMidFit4) (hwsMidL ▸ Nat.le_refl _) hnegYLt hnegULt hlValLt
  rw [hnegYNat, p2_shl1_or1 hu30] at hsn3
  have hwEndNat : (wposMid + 4#64).toNat = wposMid.toNat + 4 :=
    p2_add_k (Nat.lt_of_le_of_lt hwMidFit4 (by decide))
  have hwNextBnd : wposMid.toNat + 4 ≤ wpos0 + 3 + 12 * (t.toNat + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    have h1 : 12 * (t.toNat - 1) + 12 = 12 * t.toNat := by
      rw [show 12 * (t.toNat - 1) + 12 = 12 * (t.toNat - 1 + 1) from by
        rw [Nat.mul_add, Nat.mul_one], Nat.sub_add_cancel ht1Ge]
    calc wposMid.toNat + 4 ≤ wpos.toNat + 8 + 4 := Nat.add_le_add_right hmidLe8 4
      _ = wpos.toNat + 12 := Nat.add_assoc ..
      _ ≤ wpos0 + 3 + 12 * (t.toNat - 1) + 12 := Nat.add_le_add_right hwBnd 12
      _ = wpos0 + 3 + 12 * t.toNat := by rw [Nat.add_assoc, h1]
  refine ⟨_, offsMid ++ [BitVec.ofNat 32 wposMid.toNat],
    Fmid ++ [[2 * (curMv + (t.toNat - 1)) + 1, 2 * uBv.toNat + 1, lBv.toNat]],
    by simp only [List.length_set, hwsMidL],
    ht1Step.symm ▸ Nat.le_trans ht1Ge (Nat.le_succ _), ht1Step.symm ▸ Nat.succ_le_of_lt htLt,
    hwEndNat.symm ▸ Nat.le_trans hwMid4 (Nat.le_add_right _ _),
    hwEndNat.symm ▸ ht1Step.symm ▸ hwNextBnd,
    by rw [List.length_append, List.length_singleton, hoffsMidL, hoffsTLen, ht1Step,
      Nat.add_sub_cancel, Nat.add_assoc, Nat.add_assoc,
      show 3 * (t.toNat - 1) + (2 + 1) = 3 * t.toNat from by
        rw [show 3 * (t.toNat - 1) + (2 + 1) = 3 * (t.toNat - 1 + 1) from by
          rw [Nat.mul_add, Nat.mul_one], Nat.sub_add_cancel ht1Ge]],
    huLt, hlLt, hsn3.1.trans (htkMid.trans htk4), hwEndNat.symm ▸ hsn3.2, ?_, hmem4⟩
  rw [← htailEq, hFmidEq, ht1Step, hlEq, huEq]
  exact emit_sbp_tail_step ordWs certs permWs ipos.toNat sbpLen.toNat curMv t.toNat
    prevU.toNat prevL.toNat Femit ht1Ge htLt hcertLen

public theorem vsb1_emit_sbp_wp (Γ : Env) :
    ∀ xs m Q X, vsb1EmitSbpSpec xs m Q X → Func.wp Γ vsb1_emit_sbp_body xs m Q X := by
  rintro ⟨outCnf, ordArr, cert, ipos, sbpLen, permVar, ⟨⟩⟩ mem Q X
    ⟨outWs, ordWs, certs, permWs, mv0, curMv, nOrd, Facc, R, hm,
      houtL, hordL, hpermL, hnOrd, hcertLen, hfCert, hsbp1, hmvLe, hmv8192,
      hdec, hordBnd, hpermBnd, hidxSlice, hQ⟩
  rcases hdec with ⟨_, hmagic, hmvEq, hmv28, htot4, htotLe, offs0, hoffs0Len, hscanTk⟩
  let curNc := (outWs.getD 2 0#32).toNat; let wpos0 := (outWs.getD 3 0#32).toNat
  let tailLen := sbpLen.toNat - 1; let newMv := curMv + tailLen
  let fullPairs := decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat
  have hscan0 : ScanClausesRel outWs (2 * newMv) 4 wpos0 offs0 Facc :=
    scanClausesRel_mono_twoNv (Nat.mul_le_mul_left 2 (Nat.le_add_right curMv tailLen))
      (scanClausesRel_untake htotLe hscanTk)
  have hIdxAt : ∀ k < sbpLen.toNat, (certs.getD (ipos.toNat + k) 0#32).toNat < nOrd := by
    intro k hk
    have hltSl : k < (slice32 certs ipos.toNat sbpLen.toNat).length := by
      simp only [slice32, List.length_take, List.length_drop]
      exact Nat.lt_of_lt_of_le hk (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_sub_of_add_le' hcertLen⟩)
    have h1 := hidxSlice _ (List.getElem_mem hltSl)
    rwa [slice32_getElem certs ipos.toNat sbpLen.toNat k hltSl, getElem_eq_getD_u32 certs _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hcertLen)] at h1
  have fail0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs mem houtL (Or.inl rfl) hm fun h => absurd h (by decide)
  have htailBv : (sbpLen - 1#64).toNat = tailLen := p2_sub1 hsbp1
  have hw1 : 1 < outWs.length := houtL.symm ▸ by decide
  have hw2 : 2 < outWs.length := houtL.symm ▸ by decide
  have hw3 : 3 < outWs.length := houtL.symm ▸ by decide
  have hmvVal : ((outWs[1]'hw1).setWidth 64).toNat = curMv := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 outWs 1 hw1, hmvEq]
  have hncVal : ((outWs[2]'hw2).setWidth 64).toNat = curNc := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 outWs 2 hw2]
  have hwpVal : ((outWs[3]'hw3).setWidth 64).toNat = wpos0 := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 outWs 3 hw3]
  show wp Γ Q X (@vsb1_emit_sbp_body Val Cont _) mem; dsimp only [vsb1_emit_sbp_body]
  refine p2_ld_imm (p2_l41 hw1 hm) <| p2_zext32 <| p2_ld_imm (p2_l41 hw2 hm) <| p2_zext32 <|
    p2_ld_imm (p2_l41 hw3 hm) <| p2_zext32 <| head_wp_sub rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| p2_jnz_ugt_imm (fun _ => head_wp_ret rfl fail0) fun hsbp64_0 =>
    head_wp_add rfl rfl <| p2_jnz_ugt_imm (fun _ => head_wp_ret rfl fail0) fun hmvFit0 =>
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    p2_jnz_ugt_imm (fun _ => head_wp_ret rfl fail0) fun hncFit0 =>
    head_wp_add rfl rfl <| p2_jnz_ugt_imm (fun _ => head_wp_ret rfl fail0) fun hwFit0 => ?_
  have hsbp64 : sbpLen.toNat ≤ 64 := Nat.le_of_not_lt hsbp64_0
  have htail64 : tailLen ≤ 63 := Nat.sub_le_sub_right hsbp64 1
  have hmvAdd : ((outWs[1]'hw1).setWidth 64 + (sbpLen - 1#64)).toNat = curMv + tailLen := by
    rw [bv64_add_toNat _ _ (by
      rw [hmvVal, htailBv]
      exact Nat.lt_trans (Nat.add_lt_add hmv28 (Nat.lt_of_le_of_lt htail64 (by decide : 63 < 64)))
        (by decide : 2 ^ 28 + 64 < 2 ^ 64)), hmvVal, htailBv]
  have hmvFit : curMv + tailLen ≤ 65536 := hmvAdd ▸ Nat.le_of_not_lt hmvFit0
  have hnc32 : curNc < 2 ^ 32 := (outWs.getD 2 0#32).isLt
  have hncAdd : ((outWs[2]'hw2).setWidth 64 + 1#64 + (sbpLen - 1#64) * 3#64).toNat =
      curNc + 1 + tailLen * 3 := by
    have h1 : ((outWs[2]'hw2).setWidth 64 + 1#64).toNat = curNc + 1 := by
      rw [bv64_add_toNat _ 1#64 (by
        rw [hncVal]; exact Nat.lt_trans (Nat.succ_lt_succ hnc32) (by decide)), hncVal]; rfl
    have h2 : ((sbpLen - 1#64) * 3#64).toNat = tailLen * 3 := by
      rw [BitVec.toNat_mul, htailBv, show (3#64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 3 htail64) (by decide))]
    rw [bv64_add_toNat _ _ (by
      rw [h1, h2]; exact Nat.lt_trans (Nat.add_lt_add (Nat.succ_lt_succ hnc32)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 3 htail64) (by decide : 63 * 3 < 256)))
        (by decide : 2 ^ 32 + 1 + 256 < 2 ^ 64)), h1, h2]
  have hncFit : curNc + 1 + tailLen * 3 ≤ 16384 := hncAdd ▸ Nat.le_of_not_lt hncFit0
  have haddW : (3#64 + (sbpLen - 1#64) * 12#64).toNat = 3 + tailLen * 12 := by
    have hm12 : ((sbpLen - 1#64) * 12#64).toNat = tailLen * 12 := by
      rw [BitVec.toNat_mul, htailBv, show (12#64).toNat = 12 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 12 htail64) (by decide))]
    rw [bv64_add_toNat _ _ (by
      rw [hm12]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 12 htail64) 3)
        (by decide)), show (3#64).toNat = 3 from rfl, hm12]
  have hwAdd : ((outWs[3]'hw3).setWidth 64 + (3#64 + (sbpLen - 1#64) * 12#64)).toNat =
      wpos0 + 3 + tailLen * 12 := by
    have hw32 : wpos0 < 2 ^ 32 := (outWs.getD 3 0#32).isLt
    rw [bv64_add_toNat _ _ (by
      rw [hwpVal, haddW]; exact Nat.lt_trans (Nat.add_lt_add hw32
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 12 htail64) 3)
          (by decide : 3 + 63 * 12 < 1024))) (by decide : 2 ^ 32 + 1024 < 2 ^ 64)),
      hwpVal, haddW, Nat.add_assoc]
  have hwFit : wpos0 + 3 + tailLen * 12 ≤ 16384 := hwAdd ▸ Nat.le_of_not_lt hwFit0
  have hloadC0 : ipos.toNat < certs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsbp1) hcertLen
  obtain ⟨hloadOrd0, hloadPerm0, hu0Eq, hu0Lt, hl0Eq, hl0Lt⟩ := emit_sbp_lookup_pair hloadC0
    (hordL.symm ▸ hnOrd) (hpermL.symm ▸ Nat.le_trans hmv8192 (by decide))
    (Nat.add_zero ipos.toNat ▸ hIdxAt 0 hsbp1) hordBnd hpermBnd
  have hwFit3 : wpos0 + 3 ≤ 16384 := Nat.le_trans (Nat.le_add_right _ _) hwFit
  have hw3Fit : ((outWs[3]'hw3).setWidth 64).toNat + 3 ≤ 16384 := hwpVal.symm ▸ hwFit3
  refine p2_ld_i32 rfl (p2_l43 hloadC0 hm) <| p2_zext32 <|
    p2_ld_i32 (bv_setWidth64_toNat _) (p2_l42 hloadOrd0 hm) <| p2_zext32 <|
    p2_ld_i32 (bv_setWidth64_toNat _) (p2_l44 hloadPerm0 hm) <|
    p2_st41_imm (off := 0) houtL (p2_off_lt (by decide : 0 < 3) hw3Fit) hm fun mA hLA hmA =>
    p2_st41_shl1_or1 (off := 1) hLA (p2_off_lt (by decide : 1 < 3) hw3Fit) hmA fun mB hLB hmB =>
    p2_st41_var (off := 2) hLB (p2_off_lt (by decide : 2 < 3) hw3Fit) hmB fun mC hLC hmC =>
    head_wp_add rfl rfl ?_
  let u0Val := ordWs[(certs[ipos.toNat]'hloadC0).toNat]'hloadOrd0
  let l0Val := permWs[u0Val.toNat]'hloadPerm0
  have hu030 : u0Val.toNat < 2 ^ 30 := Nat.lt_of_lt_of_le hu0Lt (Nat.le_trans hmv8192 (by decide))
  have hsn0 := scanClausesRel_snoc2 ((u0Val <<< (1 : Nat)) ||| 1#32) l0Val hscan0 htot4
    (houtL.symm ▸ hwFit3) (houtL ▸ Nat.le_refl _)
    (p2_shl1_or1 hu030 ▸ p2_mul2_add1_lt (Nat.lt_of_lt_of_le hu0Lt
      (Nat.le_trans hmvLe (Nat.le_add_right _ _))))
    (Nat.lt_of_lt_of_le hl0Lt (Nat.mul_le_mul_left 2 (Nat.le_trans hmvLe (Nat.le_add_right _ _))))
  rw [p2_shl1_or1 hu030] at hsn0
  have hw0Add3 : ((outWs[3]'hw3).setWidth 64 + 3#64).toNat = wpos0 + 3 :=
    hwpVal ▸ p2_add_k (hwpVal.symm ▸ Nat.lt_of_le_of_lt hwFit3 (by decide))
  dsimp only at hmC; rw [hwpVal, Nat.add_zero] at hmC
  refine wp_loop_inv (ts := [i64, i32, i32, i64])
    (EmitSbpLoopInv outCnf ordArr cert permVar ipos sbpLen outWs ordWs certs permWs
      mv0 curMv curNc wpos0 Facc R)
    (fun st _ => sbpLen.toNat - st.2.2.2.1.toNat)
    (fun _ hJ => head_wp_jump rfl rfl (hJ ((outWs[3]'hw3).setWidth 64 + 3#64, u0Val, l0Val,
      1#64, ()) mC ⟨_, offs0 ++ [BitVec.ofNat 32 wpos0],
        Facc ++ [[2 * u0Val.toNat + 1, l0Val.toNat]],
        by simp only [List.length_set, houtL], by dsimp only; decide, hsbp1,
        hw0Add3.symm ▸ Nat.le_trans htot4 (Nat.le_add_right _ _),
        hw0Add3.symm ▸ Nat.le_add_right _ _, by rw [List.length_append, hoffs0Len]; rfl,
        hu0Lt, hl0Lt, hsn0.1, hw0Add3.symm ▸ hsn0.2, by
          dsimp only [u0Val, l0Val]
          rw [decodeSbpPairs_cons ordWs certs permWs ipos.toNat sbpLen.toNat hsbp1 hcertLen,
            hl0Eq, hu0Eq]
          simp only [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.sub_self, Nat.add_zero,
            ↓reduceIte, sbpGenClauses, List.append_assoc, List.singleton_append], hmC⟩))
    fun _ ⟨wpos, prevU, prevL, t, ⟨⟩⟩ ml ⟨wsT, offsT, Femit, hwsTLen, ht1Ge, htLe, hw4, hwBnd,
      hoffsTLen, hprevU, hprevL, htk4, hscanT, htailEq, hml⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine p2_jnz_ult (fun htLt => ?_) fun htNot => ?_
  · have hloadCT := Nat.lt_of_lt_of_le (Nat.add_lt_add_left htLt ipos.toNat) hcertLen
    have hipT := bv64_add_toNat ipos t (Nat.lt_trans hloadCT (Nat.lt_trans hfCert (by decide)))
    obtain ⟨hloadOrdT, hloadPermT, huEq, huLt, hlEq, hlLt⟩ := emit_sbp_lookup_pair hloadCT
      (hordL.symm ▸ hnOrd) (hpermL.symm ▸ Nat.le_trans hmv8192 (by decide))
      (hIdxAt t.toNat htLt) hordBnd hpermBnd
    have hw12 := emit_sbp_wpos_fit ht1Ge htLt hwBnd hwFit
    have hstFit8 : wpos.toNat + 8 ≤ 16384 :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 12) _) hw12
    have hauxLt : curMv + (t.toNat - 1) < newMv :=
      Nat.add_lt_add_left (Nat.sub_lt_sub_right ht1Ge htLt) curMv
    have haux30 : curMv + (t.toNat - 1) < 2 ^ 30 :=
      Nat.lt_of_lt_of_le hauxLt (Nat.le_trans hmvFit (by decide))
    let auxBv := ((outWs[1]'hw1).setWidth 64 + (t - 1#64)).setWidth 32
    have hauxNat : auxBv.toNat = curMv + (t.toNat - 1) := by
      dsimp only [auxBv]
      rw [BitVec.toNat_setWidth, bv64_add_toNat _ _ (by
        rw [hmvVal, p2_sub1 ht1Ge]; exact Nat.lt_trans haux30 (by decide)),
        hmvVal, p2_sub1 ht1Ge, Nat.mod_eq_of_lt (Nat.lt_trans haux30 (by decide))]
    have hposYNat : (auxBv <<< (1 : Nat)).toNat = 2 * (curMv + (t.toNat - 1)) := by
      rw [p2_shl1 (hauxNat.symm ▸ haux30), hauxNat]
    have hnegYNat : ((auxBv <<< (1 : Nat)) ||| 1#32).toNat = 2 * (curMv + (t.toNat - 1)) + 1 := by
      rw [p2_shl1_or1 (hauxNat.symm ▸ haux30), hauxNat]
    have ht1Step := p2_add1 htLt sbpLen.isLt
    let uT := ordWs[(certs[ipos.toNat + t.toNat]'hloadCT).toNat]'hloadOrdT
    let lT := permWs[uT.toNat]'hloadPermT
    refine head_wp_add rfl rfl <| p2_ld_i32 hipT (p2_l43 hloadCT hml) <| p2_zext32 <|
      p2_ld_i32 (bv_setWidth64_toNat _) (p2_l42 hloadOrdT hml) <| p2_zext32 <|
      p2_ld_i32 (bv_setWidth64_toNat _) (p2_l44 hloadPermT hml) <|
      head_wp_sub rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
      head_wp_shl_imm rfl rfl <| head_wp_or rfl rfl <|
      p2_join (ts := [i64]) (EmitSbpMidInv outCnf ordArr cert permVar wpos t prevU prevL wsT offsT
        ordWs certs permWs curMv newMv Femit R)
        (fun ⟨wposMid, ⟨⟩⟩ mMid ⟨wsMid, offsMid, Fmid, hwsMidL, hwMidEq, hoffsMidL, htkMid,
          hscanMid, hFmidEq, hmMid⟩ => ?_) fun Jg hJg => ?_
    · have hwMidFit4 : wposMid.toNat + 4 ≤ 16384 := by
        rw [hwMidEq]; by_cases ht1 : t.toNat = 1
        · simp only [ht1, ↓reduceIte]
          exact Nat.le_trans (Nat.add_assoc wpos.toNat 6 4 ▸
            Nat.add_le_add_left (by decide : 10 ≤ 12) _) hw12
        · simp only [ht1, ↓reduceIte]; exact Nat.add_assoc wpos.toNat 8 4 ▸ hw12
      refine p2_st41_imm (off := 0) hwsMidL (p2_off_lt (by decide : 0 < 4) hwMidFit4) hmMid
          fun m1 hL1 hm1 =>
        p2_st41_var (off := 1) hL1 (p2_off_lt (by decide : 1 < 4) hwMidFit4) hm1 fun m2 hL2 hm2 =>
        p2_st41_shl1_or1 (off := 2) hL2 (p2_off_lt (by decide : 2 < 4) hwMidFit4) hm2
          fun m3 hL3 hm3 =>
        p2_st41_var (off := 3) hL3 (p2_off_lt (by decide : 3 < 4) hwMidFit4) hm3 fun m4 _ hm4 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl
          (ih (wposMid + 4#64, uT, lT, t + 1#64, ()) m4
            (ht1Step ▸ Nat.sub_lt_sub_left htLt (Nat.lt_succ_self _))
            (emit_sbp_post_join_step hcertLen hmvLe hmvFit hwFit ht1Ge htLt hw4 hwBnd hoffsTLen htk4
              htailEq hwsMidL hwMidEq hoffsMidL htkMid hscanMid hFmidEq huEq
              (by dsimp only [uT, lT]; rw [hlEq, ← huEq]) huLt hlLt hnegYNat ht1Step
              (by dsimp only [auxBv, uT, lT] at hm4 ⊢; rwa [Nat.add_zero] at hm4)))
    · refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun htEq1_0 => ?_) fun htNe1_0 => ?_
      · have htEq1 : t = 1#64 := beq_iff_eq.mp htEq1_0
        have htNat1 : t.toNat = 1 := htEq1 ▸ rfl
        have hstFit6 : wpos.toNat + 6 ≤ 16384 :=
          Nat.le_trans (Nat.add_le_add_left (by decide : 6 ≤ 8) _) hstFit8
        refine p2_st41_imm (off := 0) hwsTLen (p2_off_lt (by decide : 0 < 6) hstFit6) hml
            fun m1 hL1 hm1 =>
          p2_st41_var (off := 1) hL1 (p2_off_lt (by decide : 1 < 6) hstFit6) hm1 fun m2 hL2 hm2 =>
          p2_st41_var (off := 2) hL2 (p2_off_lt (by decide : 2 < 6) hstFit6) hm2 fun m3 hL3 hm3 =>
          p2_st41_imm (off := 3) hL3 (p2_off_lt (by decide : 3 < 6) hstFit6) hm3 fun m4 hL4 hm4 =>
          p2_st41_shl1_or1 (off := 4) hL4 (p2_off_lt (by decide : 4 < 6) hstFit6) hm4
            fun m5 hL5 hm5 =>
          p2_st41_var (off := 5) hL5 (p2_off_lt (by decide : 5 < 6) hstFit6) hm5 fun m6 hL6 hm6 =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJg (wpos + 6#64, ()) m6 ?_)
        have hsnM := emit_sbp_mid_t1 prevU prevL auxBv hwsTLen hw4 hstFit6 hmvFit
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hprevU hmvLe) (Nat.le_add_right _ _))
          (Nat.lt_of_lt_of_le hprevL
            (Nat.mul_le_mul_left 2 (Nat.le_trans hmvLe (Nat.le_add_right _ _))))
          hauxLt hposYNat hscanT
        have hw6 : (wpos + 6#64).toNat = wpos.toNat + 6 :=
          p2_add_k (Nat.lt_of_le_of_lt hstFit6 (by decide))
        exact ⟨_, (offsT ++ [BitVec.ofNat 32 wpos.toNat]) ++ [BitVec.ofNat 32 (wpos.toNat + 3)],
          (Femit ++ [[prevL.toNat, 2 * (curMv + (t.toNat - 1))]]) ++
            [[2 * prevU.toNat + 1, 2 * (curMv + (t.toNat - 1))]],
          hL6, by simp only [htNat1, ↓reduceIte]; exact hw6,
          by simp only [List.length_append, List.length_singleton], hsnM.1,
          hw6.symm ▸ hsnM.2, by simp only [htNat1, ↓reduceIte],
          by simpa only [Nat.add_zero] using hm6⟩
      · have htNe1 : t.toNat ≠ 1 := fun h =>
          beq_eq_false_iff_ne.mp htNe1_0 (BitVec.eq_of_toNat_eq h)
        have htGe2 : 2 ≤ t.toNat := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ht1Ge (Ne.symm htNe1))
        let pny := ((auxBv - 1#32) <<< (1 : Nat)) ||| 1#32
        have hsub1 : (auxBv - 1#32).toNat = curMv + (t.toNat - 2) := by
          have hge1 : (1#32 : BitVec 32).toNat ≤ auxBv.toNat :=
            hauxNat.symm ▸ Nat.le_trans (Nat.sub_pos_of_lt htGe2) (Nat.le_add_left _ _)
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge1), hauxNat,
            show (1#32).toNat = 1 from rfl, Nat.add_sub_assoc (Nat.sub_pos_of_lt htGe2),
            Nat.sub_sub]
        have hpyLt : curMv + (t.toNat - 2) < newMv := Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.sub_le_sub_left (by decide : 1 ≤ 2) _) _) hauxLt
        have hprevYNat : pny.toNat = 2 * (curMv + (t.toNat - 2)) + 1 := by
          dsimp only [pny]
          rw [p2_shl1_or1 (hsub1.symm ▸ Nat.lt_of_lt_of_le hpyLt (Nat.le_trans hmvFit (by decide))),
            hsub1]
        refine head_wp_sub rfl rfl <| head_wp_shl_imm rfl rfl <| head_wp_or rfl rfl <|
          p2_st41_imm (off := 0) hwsTLen (p2_off_lt (by decide : 0 < 8) hstFit8) hml
            fun m1 hL1 hm1 =>
          p2_st41_var (off := 1) hL1 (p2_off_lt (by decide : 1 < 8) hstFit8) hm1 fun m2 hL2 hm2 =>
          p2_st41_var (off := 2) hL2 (p2_off_lt (by decide : 2 < 8) hstFit8) hm2 fun m3 hL3 hm3 =>
          p2_st41_var (off := 3) hL3 (p2_off_lt (by decide : 3 < 8) hstFit8) hm3 fun m4 hL4 hm4 =>
          p2_st41_imm (off := 4) hL4 (p2_off_lt (by decide : 4 < 8) hstFit8) hm4 fun m5 hL5 hm5 =>
          p2_st41_var (off := 5) hL5 (p2_off_lt (by decide : 5 < 8) hstFit8) hm5 fun m6 hL6 hm6 =>
          p2_st41_shl1_or1 (off := 6) hL6 (p2_off_lt (by decide : 6 < 8) hstFit8) hm6
            fun m7 hL7 hm7 =>
          p2_st41_var (off := 7) hL7 (p2_off_lt (by decide : 7 < 8) hstFit8) hm7 fun m8 hL8 hm8 =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJg (wpos + 8#64, ()) m8 ?_)
        have hsnM := emit_sbp_mid_tge2 prevU prevL auxBv pny hwsTLen hw4 hstFit8 hmvFit
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hprevU hmvLe) (Nat.le_add_right _ _))
          (Nat.lt_of_lt_of_le hprevL
            (Nat.mul_le_mul_left 2 (Nat.le_trans hmvLe (Nat.le_add_right _ _))))
          hauxLt hpyLt hprevYNat hposYNat hscanT
        have hw8 : (wpos + 8#64).toNat = wpos.toNat + 8 :=
          p2_add_k (Nat.lt_of_le_of_lt hstFit8 (by decide))
        exact ⟨_, (offsT ++ [BitVec.ofNat 32 wpos.toNat]) ++ [BitVec.ofNat 32 (wpos.toNat + 4)],
          (Femit ++ [[2 * (curMv + (t.toNat - 2)) + 1, prevL.toNat,
            2 * (curMv + (t.toNat - 1))]]) ++
            [[2 * (curMv + (t.toNat - 2)) + 1, 2 * prevU.toNat + 1, 2 * (curMv + (t.toNat - 1))]],
          hL8, by simp only [htNe1, ↓reduceIte]; exact hw8,
          by simp only [List.length_append, List.length_singleton], hsnM.1,
          hw8.symm ▸ hsnM.2, by simp only [htNe1, ↓reduceIte],
          by simpa only [Nat.add_zero] using hm8⟩
  · have htEq := Nat.le_antisymm htLe (Nat.le_of_not_lt htNot)
    have hws1 : 1 < wsT.length := hwsTLen.symm ▸ by decide
    have hws2 : 2 < wsT.length := hwsTLen.symm ▸ by decide
    have hws3 : 3 < wsT.length := hwsTLen.symm ▸ by decide
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      head_wp_trunc rfl (by decide) <| head_wp_store rfl (p2_addr4 rfl) (p2_st41 _ hws1 hml)
        fun m1 hm1 => head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
      head_wp_store rfl (p2_addr4 rfl) (p2_st41 _ (by simp only [List.length_set]; exact hws2) hm1)
        fun m2 hm2 => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_trunc rfl (by decide) <| head_wp_store rfl (p2_addr4 rfl)
        (p2_st41 _ (by simp only [List.length_set]; exact hws3) hm2) fun mEnd hmEnd =>
      head_wp_ret rfl ?_
    have hremEmpty : decodeSbpPairs ordWs certs permWs (ipos.toNat + t.toNat)
        (sbpLen.toNat - t.toNat) = [] := by rw [htEq, Nat.sub_self]; rfl
    rw [hremEmpty, sbpTailClauses, List.append_nil] at htailEq
    have hwFitW : wpos.toNat ≤ 16384 :=
      Nat.le_trans (htEq ▸ hwBnd) (Nat.mul_comm 12 tailLen ▸ hwFit)
    have hwBv : BitVec.ofNat 64 wpos.toNat = wpos :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wpos.isLt])
    have ⟨hpkWL, hdecEnd⟩ := emit_sbp_finalize_decoded houtL hwsTLen hmagic hmvEq rfl hsbp1
      hmvFit hncFit hw4 hwFitW htk4 (hoffsTLen.trans (htEq ▸ rfl)) hscanT
    have hauxEq := sbpAuxCount_decode ordWs certs permWs ipos.toNat sbpLen.toNat hsbp1 hcertLen
    rw [hwBv] at hpkWL hdecEnd
    refine hQ 1#64 _ mEnd hpkWL (Or.inr rfl) hmEnd fun _ => ?_
    change Cnf1Decoded _ (curMv + sbpAuxCount fullPairs) (Facc ++ sbpGenClauses curMv fullPairs)
    rwa [hauxEq, ← htailEq]

end LeanQbe.T.Examples.Vibesat.Sym
