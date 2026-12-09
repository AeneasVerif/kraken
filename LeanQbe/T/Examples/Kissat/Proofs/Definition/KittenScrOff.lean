/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# Kitten Scratch-Buffer Offset & C0 Step Pack (`Proofs.Definition.KittenScrOff`)

Reusable pure `BitVec 32` scratch-offset & bounds lemmas, comparison-branch WP combinators, and
pre-packaged C0 scratch-array pointer/load/store/RMW/swap WP steps shared across
`Proofs.Definition.{Fa1PropLoop, Fa2CorePhases, FcShrinkCompact, FcShrinkShuffle}`.

Discharges `pScr + zext(idx) * 4` array accesses directly via `wp_load_array` / `wp_store_array`
and `FC.Head`, eliminating modular `BitVec 32` `Grind` / `Omega` proof-term blowup (`0` tactic
imports in public interface; `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Pure `BitVec 32` Arithmetic & Scratch-Buffer Offset/Bounds Helpers -/

public theorem scr_bv32_add1 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem scr_bv32_sub1 {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega

public theorem scr_bv32_add {a b : BitVec 32} (hab : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hab]

public theorem scr_bv32_shl1_nat {x : BitVec 32} (hx : 2 * x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem scr_bv32_lshr1_nat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem scr_bv32_and_ffff_lt (x : BitVec 32) : (x &&& 65535#32).toNat < 65536 := by
  rw [BitVec.toNat_and, show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

public theorem scr_bv32_and_ffff_le (x : BitVec 32) : (x &&& 65535#32).toNat ≤ 65535 :=
  Nat.le_pred_of_lt (scr_bv32_and_ffff_lt x)

public theorem scr_bv32_ge2_of_ne {x : BitVec 32} (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) :
    2 ≤ x.toNat := by
  have h0' : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have h1' : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  omega

private theorem scr_lt_u32 {a len : Nat} (ha : a < len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  Nat.lt_trans ha (Nat.lt_trans hl (by decide))

public theorem scr_len_set_lt {α : Type _} {xs : List α} {i j : Nat} {v : α}
    (h : i < xs.length) : i < (xs.set j v).length := by
  rw [List.length_set]; exact h

public theorem scr_hdr_lt {i mv acap len : Nat}
    (hfit : 4224 + 47 * mv + acap ≤ len) (hi : i < 4224 := by decide) : i < len := by omega

public theorem scr_reg_lt (k c : Nat) {mv x len : Nat}
    (hx : x < c * mv) (hfit : 4224 + 47 * mv ≤ len) (hkc : k + c ≤ 47 := by decide) :
    4224 + k * mv + x < len := by
  have h1 : (k + c) * mv ≤ 47 * mv := Nat.mul_le_mul_right mv hkc
  rw [Nat.add_mul] at h1; omega

public theorem scr_reg_lt_ac (k c : Nat) {mv x acap len : Nat}
    (hx : x < c * mv) (hfit : 4224 + 47 * mv + acap ≤ len) (hkc : k + c ≤ 47 := by decide) :
    4224 + k * mv + x < len :=
  scr_reg_lt k c hx (Nat.le_trans (Nat.le_add_right _ _) hfit) hkc

public theorem scr_ar_lt {mv x acap len : Nat}
    (hx : x < acap) (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len := by omega

public theorem scr_ar2_lt {mv x y acap len : Nat}
    (hxy : x + y < acap) (hfit : 4224 + 47 * mv + acap ≤ len) :
    4224 + 47 * mv + x + y < len := by omega

public theorem scr_ge4224 {a b : Nat} : 4224 ≤ 4224 + a + b :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

public theorem scr_ge4224_2 {a b c : Nat} : 4224 ≤ 4224 + a + b + c :=
  Nat.le_trans scr_ge4224 (Nat.le_add_right _ _)

public theorem scr_in_lo29 (k c : Nat) {mv x : Nat}
    (hx : x < c * mv) (hkc : k + c ≤ 29 := by decide) :
    4224 ≤ 4224 + k * mv + x ∧ 4224 + k * mv + x < 4224 + 29 * mv := by
  have h1 : (k + c) * mv ≤ 29 * mv := Nat.mul_le_mul_right mv hkc
  rw [Nat.add_mul] at h1; exact ⟨scr_ge4224, by omega⟩

public theorem scr_ge41 (k : Nat) {mv x : Nat} (hk : 41 ≤ k := by decide) :
    4224 + 41 * mv ≤ 4224 + k * mv + x := by
  have h1 : 41 * mv ≤ k * mv := Nat.mul_le_mul_right mv hk
  omega

public theorem scr_ge41_2 (k : Nat) {mv x y : Nat} (hk : 41 ≤ k := by decide) :
    4224 + 41 * mv ≤ 4224 + k * mv + x + y :=
  Nat.le_trans (scr_ge41 k hk) (Nat.le_add_right _ _)

public theorem scr_off0_add {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (4224#32 + x).toNat = 4224 + x.toNat := by
  rw [BitVec.toNat_add, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
    Nat.mod_eq_of_lt (by omega)]

public theorem scr_off1_add {mv x : BitVec 32} (hmv : mv.toNat ≤ 8192) (hx : x.toNat < 2 ^ 30) :
    (4224#32 + mv + x).toNat = 4224 + mv.toNat + x.toNat := by
  have h1 : (4224#32 + mv).toNat = 4224 + mv.toNat := by
    rw [BitVec.toNat_add, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

public theorem scr_off_k_add (k : Nat) {mv x : BitVec 32}
    (hfit : 4224 + k * mv.toNat + x.toNat < 2 ^ 32) (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  have hmul : (BitVec.ofNat 32 k * mv).toNat = k * mv.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]
  have hbase : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
    rw [BitVec.toNat_add, hmul, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hbase, Nat.mod_eq_of_lt hfit]

public theorem scr_off_k_add_lt (k : Nat) {mv x : BitVec 32} {len : Nat}
    (hlt : 4224 + k * mv.toNat + x.toNat < len) (hlen : len < 2 ^ 30)
    (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat :=
  scr_off_k_add k (scr_lt_u32 hlt hlen) hk

public theorem scr_off_k_add2 (k : Nat) {mv a b : BitVec 32}
    (hfit : 4224 + k * mv.toNat + a.toNat + b.toNat < 2 ^ 32) (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + a + b).toNat =
      4224 + k * mv.toNat + a.toNat + b.toNat := by
  rw [BitVec.toNat_add, scr_off_k_add k (by omega) hk, Nat.mod_eq_of_lt hfit]

public theorem scr_off_k_add3 (k : Nat) {mv a b c : BitVec 32}
    (hfit : 4224 + k * mv.toNat + a.toNat + b.toNat + c.toNat < 2 ^ 32)
    (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + a + b + c).toNat =
      4224 + k * mv.toNat + a.toNat + b.toNat + c.toNat := by
  rw [BitVec.toNat_add, scr_off_k_add2 k (by omega) hk, Nat.mod_eq_of_lt hfit]

public theorem scr_base_add {off x : BitVec 32} {base : Nat}
    (hoff : off.toNat = base) (hlt : base + x.toNat < 2 ^ 32) :
    (off + x).toNat = base + x.toNat := by
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]

public theorem scr_base_add_lt {off x : BitVec 32} {base len : Nat}
    (hoff : off.toNat = base) (hlt : base + x.toNat < len) (hlen : len < 2 ^ 30) :
    (off + x).toNat = base + x.toNat :=
  scr_base_add hoff (scr_lt_u32 hlt hlen)

private theorem scr_base_add2 {off a b : BitVec 32} {base : Nat}
    (hoff : off.toNat = base) (hlt : base + a.toNat + b.toNat < 2 ^ 32) :
    (off + a + b).toNat = base + a.toNat + b.toNat := by
  rw [BitVec.toNat_add, scr_base_add hoff (by omega), Nat.mod_eq_of_lt hlt]

public theorem scr_base_add2_lt {off a b : BitVec 32} {base len : Nat}
    (hoff : off.toNat = base) (hlt : base + a.toNat + b.toNat < len) (hlen : len < 2 ^ 30) :
    (off + a + b).toNat = base + a.toNat + b.toNat :=
  scr_base_add2 hoff (scr_lt_u32 hlt hlen)

public theorem scr_getElem_getD {scr : List (BitVec 32)} {i : Nat} (hi : i < scr.length) :
    scr[i]'hi = scr[i]?.getD 0#32 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem scr_addr_eq (pScr : BitVec 64) (idx : BitVec 32) :
    pScr + idx.setWidth 64 * 4#64 = pScr + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; have hlt := idx.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-! ## 2. Comparison-Branch WP Combinators -/

section BranchComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

public theorem scr_jnz_ult {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X e₁ m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))

public theorem scr_jnz_ult_imm {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X e₁ m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var a, Arg.imm b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))

public theorem scr_jnz_ule {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.toNat ≤ b.toNat → wp Γ Q X e₁ m) (hf : b.toNat < a.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))

public theorem scr_jnz_ugt {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.toNat < a.toNat → wp Γ Q X e₁ m) (hf : a.toNat ≤ b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))

public theorem scr_jnz_ugt_imm {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.toNat < a.toNat → wp Γ Q X e₁ m) (hf : a.toNat ≤ b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var a, Arg.imm b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))

public theorem scr_jnz_uge {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X e₁ m) (hf : a.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))

public theorem scr_jnz_eq_imm {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X e₁ m) (hf : a ≠ b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var a, Arg.imm b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))

public theorem scr_jnz_ne {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X e₁ m) (hf : a = b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))

public theorem scr_jnz_ne64_imm {a b : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X e₁ m) (hf : a = b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var a, Arg.imm b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))

public theorem scr_jnz_and_eq0 {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : (a &&& b) = 0#32 → wp Γ Q X e₁ m) (hf : (a &&& b) ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (Arg.var a, Arg.imm b, ())) fun p =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun q =>
      .jnz (Arg.var q.fst) e₁ e₂) m :=
  head_wp_and (va := a) (vb := b) rfl rfl <| scr_jnz_eq_imm ht hf

public theorem scr_jnz_and_ne0 {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : (a &&& b) ≠ 0#32 → wp Γ Q X e₁ m) (hf : (a &&& b) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (Arg.var a, Arg.imm b, ())) fun p =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun q =>
      .jnz (Arg.var q.fst) e₁ e₂) m :=
  head_wp_and (va := a) (vb := b) rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))

end BranchComb

/-! ## 3. Scratch-Buffer Pointer, Load, Store, RMW, and Swap WP Combinators -/

/-- Transparent pointer-arithmetic AST macro `pScr + zext(idx) * 4`. -/
public noncomputable abbrev scrIdxPtr {rs : List Ty} (pScr : BitVec 64) (idx : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (Op.mk (.zext 32 64) (idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p2.fst, ())) k

/-- Transparent offset pointer-arithmetic AST macro `pScr + zext(a + b) * 4`. -/
public noncomputable abbrev scrOffPtr {rs : List Ty} (pScr : BitVec 64) (a b : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (Op.mk (.add i32) (a, b, ())) fun p0 => scrIdxPtr pScr (Arg.var p0.fst) k

section MemComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}

private theorem sep_arr_front {P A R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ R) m) : (A ⋆ (P ⋆ R)) m := by
  rw [sep_comm (p := P) (q := A), sep_assoc] at h; exact h

private theorem sep_arr_back {P A R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (P ⋆ R)) m) : (P ⋆ A ⋆ R) m := by
  rw [← sep_assoc, sep_comm (p := A) (q := P)] at h; exact h

public theorem scr_ptr_wp {pScr : BitVec 64} {idx : BitVec 32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hn : idx.toNat = n) (hk : wp Γ Q X (k (pScr + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (scrIdxPtr pScr (Arg.var idx) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := pScr) (vb := idx.setWidth 64 * 4#64) rfl rfl <| by
      rw [scr_addr_eq, hn]; exact hk

public theorem scr_imm_ptr_wp {pScr : BitVec 64} {idx : BitVec 32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hn : idx.toNat = n) (hk : wp Γ Q X (k (pScr + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (scrIdxPtr pScr (Arg.imm idx) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := pScr) (vb := idx.setWidth 64 * 4#64) rfl rfl <| by
      rw [scr_addr_eq, hn]; exact hk

private theorem scr_off_ptr_wp {pScr : BitVec 64} {a b : BitVec 32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hk : wp Γ Q X (k (pScr + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (scrOffPtr pScr (Arg.var a) (Arg.var b) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <| scr_ptr_wp (k := k) hn hk

public theorem scr_add2_ptr_wp {pScr : BitVec 64} {a b c : BitVec 32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b + c).toNat = n) (hk : wp Γ Q X (k (pScr + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      scrOffPtr pScr (Arg.var p0.fst) (Arg.var c) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <| scr_off_ptr_wp (k := k) hn hk

public theorem scr_load_at_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (.load i32 (Arg.var (pScr + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_load_array (t := i32) (by decide) rfl hlt (sep_arr_front hm) hk

public theorem scr_store_at_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs} {m : Mem 64}
    (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) (Arg.var v) (Arg.var (pScr + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_store_array (t := i32) (by decide) rfl hlt (sep_arr_front hm) fun m' hm' =>
    hk m' (sep_arr_back hm')

private theorem scr_store_imm_at_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs} {m : Mem 64}
    (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) (Arg.imm v) (Arg.var (pScr + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_store_array (t := i32) (by decide) rfl hlt (sep_arr_front hm) fun m' hm' =>
    hk m' (sep_arr_back hm')

public theorem scr_imm_load_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {idx : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hn : idx.toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (scrIdxPtr pScr (Arg.imm idx) fun p => .load i32 (Arg.var p.fst) k) m :=
  scr_imm_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (scr_load_at_wp hlt hm hk)

public theorem scr_off_load_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (scrOffPtr pScr (Arg.var a) (Arg.var b) fun p => .load i32 (Arg.var p.fst) k) m :=
  scr_off_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (scr_load_at_wp hlt hm hk)

public theorem scr_imm_off_load_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (scrOffPtr pScr (Arg.imm a) (Arg.var b) fun p => .load i32 (Arg.var p.fst) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <|
    scr_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (scr_load_at_wp hlt hm hk)

public theorem scr_add2_load_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b c : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b + c).toNat = n) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m) (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      scrOffPtr pScr (Arg.var p0.fst) (Arg.var c) fun p => .load i32 (Arg.var p.fst) k) m :=
  scr_add2_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (scr_load_at_wp hlt hm hk)

public theorem scr_add2_imm_load_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b c : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b + c).toNat = n) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m) (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      scrOffPtr pScr (Arg.var p0.fst) (Arg.imm c) fun p => .load i32 (Arg.var p.fst) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <| head_wp_add (va := a + b) (vb := c) rfl rfl <|
    scr_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (scr_load_at_wp hlt hm hk)

public theorem scr_add3_load_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b c d : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b + c + d).toNat = n) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m) (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      .let_ (Op.mk (.add i32) (Arg.var p0.fst, Arg.var c, ())) fun p1 =>
      scrOffPtr pScr (Arg.var p1.fst) (Arg.var d) fun p => .load i32 (Arg.var p.fst) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <| scr_add2_load_wp hn hlt hm hk

public theorem scr_imm_store_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {idx v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : idx.toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (scrIdxPtr pScr (Arg.imm idx) fun p =>
      .store (t := i32) (Arg.var v) (Arg.var p.fst) k) m :=
  scr_imm_ptr_wp (k := fun p => .store (t := i32) (Arg.var v) (Arg.var p.fst) k) hn
    (scr_store_at_wp hlt hm hk)

public theorem scr_imm_store_imm_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {idx v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : idx.toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (scrIdxPtr pScr (Arg.imm idx) fun p =>
      .store (t := i32) (Arg.imm v) (Arg.var p.fst) k) m :=
  scr_imm_ptr_wp (k := fun p => .store (t := i32) (Arg.imm v) (Arg.var p.fst) k) hn
    (scr_store_imm_at_wp hlt hm hk)

public theorem scr_off_store_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (scrOffPtr pScr (Arg.var a) (Arg.var b) fun p =>
      .store (t := i32) (Arg.var v) (Arg.var p.fst) k) m :=
  scr_off_ptr_wp (k := fun p => .store (t := i32) (Arg.var v) (Arg.var p.fst) k) hn
    (scr_store_at_wp hlt hm hk)

public theorem scr_off_store_imm_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (scrOffPtr pScr (Arg.var a) (Arg.var b) fun p =>
      .store (t := i32) (Arg.imm v) (Arg.var p.fst) k) m :=
  scr_off_ptr_wp (k := fun p => .store (t := i32) (Arg.imm v) (Arg.var p.fst) k) hn
    (scr_store_imm_at_wp hlt hm hk)

public theorem scr_imm_off_store_imm_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (scrOffPtr pScr (Arg.imm a) (Arg.var b) fun p =>
      .store (t := i32) (Arg.imm v) (Arg.var p.fst) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl <|
    scr_ptr_wp (k := fun p => .store (t := i32) (Arg.imm v) (Arg.var p.fst) k) hn
      (scr_store_imm_at_wp hlt hm hk)

public theorem scr_add2_store_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b c v : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b + c).toNat = n) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var a, Arg.var b, ())) fun p0 =>
      scrOffPtr pScr (Arg.var p0.fst) (Arg.var c) fun p =>
      .store (t := i32) (Arg.var v) (Arg.var p.fst) k) m :=
  scr_add2_ptr_wp (k := fun p => .store (t := i32) (Arg.var v) (Arg.var p.fst) k) hn
    (scr_store_at_wp hlt hm hk)

public theorem scr_off_or_store_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b mask : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n (scr[n]'hlt ||| mask)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (scrOffPtr pScr (Arg.var a) (Arg.var b) fun p =>
      scrOffPtr pScr (Arg.var a) (Arg.var b) fun q =>
      .load i32 (Arg.var q.fst) fun ld =>
      .let_ (Op.mk (.or i32) (Arg.var ld, Arg.imm mask, ())) fun r =>
      .store (t := i32) (Arg.var r.fst) (Arg.var p.fst) k) m :=
  scr_off_ptr_wp hn <| scr_off_load_wp hn hlt hm <|
    head_wp_or (va := scr[n]'hlt) (vb := mask) rfl rfl <| scr_store_at_wp hlt hm hk

public theorem scr_off_andnot_store_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b mask : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hn : (a + b).toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n (scr[n]'hlt &&& ~~~mask)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (scrOffPtr pScr (Arg.var a) (Arg.var b) fun p =>
      scrOffPtr pScr (Arg.var a) (Arg.var b) fun q =>
      .load i32 (Arg.var q.fst) fun ld =>
      .let_ (Op.mk (.not i32) (Arg.imm mask, ())) fun nm =>
      .let_ (Op.mk (.and i32) (Arg.var ld, Arg.var nm.fst, ())) fun r =>
      .store (t := i32) (Arg.var r.fst) (Arg.var p.fst) k) m :=
  scr_off_ptr_wp hn <| scr_off_load_wp hn hlt hm <|
    head_wp_not_bits (va := mask) rfl <|
    head_wp_and (va := scr[n]'hlt) (vb := ~~~mask) rfl rfl <| scr_store_at_wp hlt hm hk

public theorem scr_off_swap_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {base i j : BitVec 32} {ni nj : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hni : (base + i).toNat = ni) (hnj : (base + j).toNat = nj)
    (hi : ni < scr.length) (hj : nj < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr
      ((scr.set ni (scr[nj]'hj)).set nj (scr[ni]'hi)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (scrOffPtr pScr (Arg.var base) (Arg.var i) fun p =>
      .load i32 (Arg.var p.fst) fun vi =>
      scrOffPtr pScr (Arg.var base) (Arg.var i) fun q =>
      scrOffPtr pScr (Arg.var base) (Arg.var j) fun r =>
      .load i32 (Arg.var r.fst) fun vj =>
      .store (t := i32) (Arg.var vj) (Arg.var q.fst)
        (scrOffPtr pScr (Arg.var base) (Arg.var j) fun s =>
         .store (t := i32) (Arg.var vi) (Arg.var s.fst) k)) m :=
  scr_off_load_wp hni hi hm <| scr_off_ptr_wp hni <| scr_off_load_wp hnj hj hm <|
    scr_store_at_wp hi hm fun _ hm1 => scr_off_store_wp hnj (scr_len_set_lt hj) hm1 hk

public theorem scr_add2_swap_wp {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {base off i j : BitVec 32} {ni nj : Nat}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hni : (base + off + i).toNat = ni) (hnj : (base + off + j).toNat = nj)
    (hi : ni < scr.length) (hj : nj < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr
      ((scr.set ni (scr[nj]'hj)).set nj (scr[ni]'hi)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i32) (Arg.var base, Arg.var off, ())) fun a0 =>
      scrOffPtr pScr (Arg.var a0.fst) (Arg.var i) fun p => .load i32 (Arg.var p.fst) fun vi =>
      .let_ (Op.mk (.add i32) (Arg.var base, Arg.var off, ())) fun a1 =>
      scrOffPtr pScr (Arg.var a1.fst) (Arg.var i) fun q =>
      .let_ (Op.mk (.add i32) (Arg.var base, Arg.var off, ())) fun a2 =>
      scrOffPtr pScr (Arg.var a2.fst) (Arg.var j) fun r => .load i32 (Arg.var r.fst) fun vj =>
      .store (t := i32) (Arg.var vj) (Arg.var q.fst)
        (.let_ (Op.mk (.add i32) (Arg.var base, Arg.var off, ())) fun a3 =>
         scrOffPtr pScr (Arg.var a3.fst) (Arg.var j) fun s =>
         .store (t := i32) (Arg.var vi) (Arg.var s.fst) k)) m :=
  scr_add2_load_wp hni hi hm <| scr_add2_ptr_wp hni <| scr_add2_load_wp hnj hj hm <|
    scr_store_at_wp hi hm fun _ hm1 => scr_add2_store_wp hnj (scr_len_set_lt hj) hm1 hk

end MemComb

end LeanQbe.T.Examples.Kissat.Proofs.Definition
