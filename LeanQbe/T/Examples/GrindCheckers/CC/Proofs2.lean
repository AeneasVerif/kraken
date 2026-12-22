/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs1
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# `GrindCheckers.CC.Proofs2`: WP Proofs for Congruence Propagation

Verifies (`<= std3`) `cc_sig_probe` and `cc_drain_wl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure Helpers for `CcEq`, `CongrRel`, `SoundUFRel`, & Bitwise Mask -/

public theorem ccEq_equiv (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    EquivRel (CcEq ps n nEqs eqsOff) :=
  ⟨CcEq.refl, fun _ _ => CcEq.symm, fun _ _ _ => CcEq.trans⟩

public theorem ccEq_congr (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    CongrRel ps n (CcEq ps n nEqs eqsOff) :=
  ⟨fun _ hu _ hv htU htV hs h0 => CcEq.congr1 hu hv htU htV hs h0,
   fun _ hu _ hv htU htV hs h0 h1 => CcEq.congr2 hu hv htU htV hs h0 h1⟩

public theorem soundUF_init {R : Nat → Nat → Prop} (hR : EquivRel R) (n : Nat) (hn32 : n < 2 ^ 32)
    (ws : List (BitVec 32)) (hw : n ≤ ws.length)
    (hinit : ∀ i < n, ws.getD i 0#32 = BitVec.ofNat 32 i) : SoundUFRel R n ws := by
  refine ⟨hw, fun i hi => ?_⟩
  rw [hinit i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn32)]
  exact ⟨hi, hR.1 i⟩

public theorem soundUF_of_eq_lt {R : Nat → Nat → Prop} {n : Nat} {ws ws' : List (BitVec 32)}
    (huf : SoundUFRel R n ws) (hlen : ws'.length = ws.length)
    (heq : ∀ i < n, ws'.getD i 0#32 = ws.getD i 0#32) : SoundUFRel R n ws' := by
  refine ⟨hlen ▸ huf.1, fun i hi => ?_⟩
  rw [heq i hi]; exact huf.2 i hi

public theorem toNat_shr2 (x : BitVec 64) : (x >>> 2#64).toNat = x.toNat / 4 := by
  change (x >>> (2 : Nat)).toNat = x.toNat / 4
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem length_bytesOf32 (l : List (BitVec 32)) :
    (bytesOf (t := i32) l).length = 4 * l.length :=
  bytesOf_length (t := i32) l

/-! ## 2. Arithmetic, Separation, & Fused Head-Step Micro-Kit -/

private theorem sigProbe_congr1 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur r0 fca0 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n) (hTag : ps.getD (6 + 4 * u.toNat) 0#32 = 1#32)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq : fca0 = r0) : R u.toNat cur.toNat :=
  hCg.1 u.toNat hu cur.toNat hcur hTag (hCtag.trans hTag) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq ▸ hRca0)))

private theorem sigProbe_congr2 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur r0 fca0 r1 fca1 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (hu0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32) (hu1 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 1#32)
    (hu2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat) (heq0 : fca0 = r0)
    (hR1 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
      (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n ∧
      R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat)
    (hRca1 : R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.toNat)
    (heq1 : fca1 = r1) : R u.toNat cur.toNat := by
  have hTag2 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]
    rcases Nat.lt_or_eq_of_le hu2 with hlt2 | h
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | h
      · exact absurd (BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp hlt1)) hu0
      · exact absurd (BitVec.eq_of_toNat_eq h) hu1
    · exact h
  exact hCg.2 u.toNat hu cur.toNat hcur hTag2 (hCtag.trans hTag2) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq0 ▸ hRca0)))
    (hR.2.2 _ _ _ (hR1 hTag2).2 (hR.2.1 _ _ (heq1 ▸ hRca1)))

private theorem ge_n {c n x : Nat} (hc : 1 ≤ c) : n ≤ c * n + x :=
  Nat.le_trans (Nat.le_mul_of_pos_left n hc) (Nat.le_add_right _ x)
private theorem ten_le {n m len : Nat} (hfit : 10 * n + m + 1 ≤ len) : 10 * n ≤ len :=
  Nat.le_trans (Nat.le_add_right _ m) (Nat.le_trans (Nat.le_add_right _ 1) hfit)
private theorem mul_le_fit {c n m len : Nat} (hc : c ≤ 10) (hfit : 10 * n + m + 1 ≤ len) :
    c * n ≤ len := Nat.le_trans (Nat.mul_le_mul_right n hc) (ten_le hfit)
private theorem cn_lt {c n x m len : Nat} (hc : c ≤ 9) (hx : x < n)
    (hfit : 10 * n + m + 1 ≤ len) : c * n + x < len :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (Nat.succ_mul c n ▸
    Nat.mul_le_mul_right n (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hc (by decide))))) (ten_le hfit)
private theorem cn2_lt {c n e m len : Nat} (hc : c ≤ 8) (he : e < 2 * n)
    (hfit : 10 * n + m + 1 ≤ len) : c * n + e < len :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left he _)
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right n (Nat.add_le_add_right hc 2)))
    (ten_le hfit)
private theorem ten_add_lt {n b m len : Nat} (hb : b ≤ m) (hfit : 10 * n + m + 1 ≤ len) :
    10 * n + b < len := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.add_le_add_left hb _)) hfit
private theorem lt_6_4 {n k len : Nat} (j : Nat) (hk : k < n) (h4n : 6 + 4 * n ≤ len)
    (hj : j ≤ 3) : 6 + 4 * k + j < len :=
  Nat.lt_of_lt_of_le (by
    rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.mul_succ 4 k ▸ Nat.mul_le_mul_left 4 hk))) 6) h4n
private theorem bv64_mul2_toNat {n : BitVec 64} (hn : n.toNat < 2 ^ 32) :
    (2#64 * n).toNat = 2 * n.toNat := by
  rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))]
private theorem set_lt {α : Type} {l : List α} {i k : Nat} {v : α} (h : k < l.length) :
    k < (l.set i v).length := by rw [List.length_set]; exact h
private theorem sep_l {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (A ⋆ (B ⋆ R)) m := sep_assoc A B R ▸ h
private theorem sep_r {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (B ⋆ (A ⋆ R)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rb {A B R : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := by rw [← sep_assoc, sep_comm B A] at h; exact h

section StepKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem and_gen {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ x : BitVec 64, x.toNat ≤ b.val.toNat → wp Γ Q X (k (x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m :=
  head_wp_and rfl rfl (hk _ (by rw [BitVec.toNat_and]; exact Nat.and_le_right))
private theorem jnz_eq {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X e₁ m) (hf : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))
private theorem jnz_ult {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hf : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.not_lt.mp (of_decide_eq_false h)))
private theorem jnz_ugt {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.not_lt.mp (of_decide_eq_false h)))
private theorem jnz_uge {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.not_le.mp (of_decide_eq_false h)))
private theorem ld32_idx {base idx : Arg Val i64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs} {i : Nat}
    (ha : base.val + idx.val * 4#64 = base.val + BitVec.ofNat 64 (i32.bytes * i))
    (hi : i < xs.length) (hm : (array (t := i32) base.val xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (i := i) (by decide) ha hi hm hk
private theorem ld32_off {base idx off : Arg Val i64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs} {i : Nat}
    (ha : base.val + (idx.val + off.val) * 4#64 = base.val + BitVec.ofNat 64 (i32.bytes * i))
    (hi : i < xs.length) (hm : (array (t := i32) base.val xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (idx, off, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_add rfl rfl <| ld32_idx ha hi hm hk
private theorem ld32_cn {base n idx : Arg Val i64} {c : Nat} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs} (hc : c ≤ 10)
    (hi : c * n.val.toNat + idx.val.toNat < xs.length) (hxs : xs.length < 2 ^ 60)
    (hm : (array (t := i32) base.val xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[c * n.val.toNat + idx.val.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 c), n, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var p0.1, idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (base, .var p2.1, ())) fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_mul rfl rfl <| ld32_off
    (addr_cn_add_mul4 base.val c n.val idx.val hc (Nat.lt_trans hi hxs)) hi hm hk
private theorem st32_cn {base n idx : Arg Val i64} {v : Arg Val i32} {c : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hc : c ≤ 10)
    (hi : c * n.val.toNat + idx.val.toNat < xs.length) (hxs : xs.length < 2 ^ 60)
    (hm : (array (t := i32) base.val xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base.val (xs.set (c * n.val.toNat + idx.val.toNat) v.val) ⋆ R) m'
      → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 c), n, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var p0.1, idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (base, .var p2.1, ())) fun p3 => .store v (.var p3.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (addr_cn_add_mul4 base.val c n.val idx.val hc (Nat.lt_trans hi hxs)) hi hm hk
private theorem st32_cn_t {base n idx x : Arg Val i64} {c : Nat} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hc : c ≤ 10)
    (hi : c * n.val.toNat + idx.val.toNat < xs.length) (hxs : xs.length < 2 ^ 60)
    (hm : (array (t := i32) base.val xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base.val
        (xs.set (c * n.val.toNat + idx.val.toNat) (x.val.setWidth 32)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 c), n, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var p0.1, idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (base, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.trunc 64 32) (x, ())) fun p4 => .store (.var p4.1) (.var p3.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_trunc rfl (by decide) <| wp_store_array (t := i32) (by decide)
      (addr_cn_add_mul4 base.val c n.val idx.val hc (Nat.lt_trans hi hxs)) hi hm hk
private theorem cp32_cn {base n i1 i2 : Arg Val i64} {c1 c2 : Nat} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hc1 : c1 ≤ 10) (hc2 : c2 ≤ 10)
    (hi1 : c1 * n.val.toNat + i1.val.toNat < xs.length)
    (hi2 : c2 * n.val.toNat + i2.val.toNat < xs.length) (hxs : xs.length < 2 ^ 60)
    (hm : (array (t := i32) base.val xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base.val
        (xs.set (c1 * n.val.toNat + i1.val.toNat) (xs[c2 * n.val.toNat + i2.val.toNat]'hi2)) ⋆ R) m'
      → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 c1), n, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var p0.1, i1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (base, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 c2), n, ())) fun q0 =>
      .let_ (Op.mk (.add i64) (.var q0.1, i2, ())) fun q1 =>
      .let_ (Op.mk (.mul i64) (.var q1.1, .imm 4#64, ())) fun q2 =>
      .let_ (Op.mk (.add i64) (base, .var q2.1, ())) fun q3 =>
      .load i32 (.var q3.1) fun ld => .store (.var ld) (.var p3.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ld32_cn hc2 hi2 hxs hm <| wp_store_array (t := i32) (by decide)
      (addr_cn_add_mul4 base.val c1 n.val i1.val hc1 (Nat.lt_trans hi1 hxs)) hi1 hm hk
private theorem call_vs {as bs : List Ty} {f : Sym} {S : Spec as bs}
    (hF : ∀ args m Q X, S args m Q X → Γ f as bs args m Q X) (vs : Tup Val as)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    (hv : vals args = vs) (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  head_wp_call hv (hF _ _ _ _ hS)

end StepKit

/-! ## 3. WP Proofs (`cc_sig_probe`, `cc_drain_wl`) -/

/-- `cc_sig_probe` satisfies `sigProbeSpec`. -/
public theorem cc_sig_probe_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hMerge : ∀ args m Q X,
      mergeSpec args m Q X → Γ "cc_merge" [i64, i64, i64, i64, i64] [i64] args m Q X)
    (hUnlink : ∀ args m Q X,
      sigUnlinkSpec args m Q X → Γ "cc_sig_unlink" [i64, i64, i64, i64] [] args m Q X) :
    ∀ xs m Q X, sigProbeSpec xs m Q X → Func.wp Γ cc_sig_probe_body xs m Q X := by
  rintro ⟨prob, work, n, mask, u, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hu, hwl, huf, hQ⟩
  change BitVec 64 at prob work n mask u wlTail
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have hu0 : 6 + 4 * u.toNat < ps.length := lt_6_4 0 hu hpslen (by decide)
  have hu1 : 6 + 4 * u.toNat + 1 < ps.length := lt_6_4 1 hu hpslen (by decide)
  have hu2 : 6 + 4 * u.toNat + 2 < ps.length := lt_6_4 2 hu hpslen (by decide)
  have hu3 : 6 + 4 * u.toNat + 3 < ps.length := lt_6_4 3 hu hpslen (by decide)
  have hw1 : n.toNat ≤ ws.length := by
    simpa only [Nat.one_mul] using mul_le_fit (c := 1) (by decide) hfit
  have hw4 : 4 * n.toNat ≤ ws.length := mul_le_fit (c := 4) (by decide) hfit
  have hmask60 : mask.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit)) hwslt
  have hcap_eq : (mask + 1#64).toNat = mask.toNat + 1 := bv64_add1_lt60 hmask60
  let Inv : Mem 64 → Prop := fun mx => ∃ ws' : List (BitVec 32), ws'.length = ws.length ∧
    SoundUFRel R n.toNat ws' ∧ (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mx
  dsimp only [Func.wp, cc_sig_probe_body]
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ld32_idx (addr_node0_mul4 prob u (Nat.lt_trans hu0 hpslt)) hu0 (sep_l hm) <|
    jnz_eq (fun _ => head_wp_ret rfl (hQ wlTail ws mem rfl hwl huf hm)) fun htagNz =>
    jnz_ugt (fun _ => head_wp_ret rfl (hQ wlTail ws mem rfl hwl huf hm)) fun htagLe2 =>
    ld32_off (addr_node_off_mul4 prob u 1 (by decide) (Nat.lt_trans hu1 hpslt)) hu1 (sep_l hm) <|
    ld32_off (addr_node_off_mul4 prob u 2 (by decide) (Nat.lt_trans hu2 hpslt)) hu2 (sep_l hm) <|
    head_wp_zext rfl (by decide) <|
    jnz_uge (fun _ => head_wp_ret rfl (hQ wlTail ws mem rfl hwl huf hm)) fun ha0Lt => ?_
  refine call_vs hFind (work, (ps[6 + 4 * u.toNat + 2]'hu2).setWidth 64, n, ()) rfl
    ⟨ws, R, array (t := i32) prob ps ⋆ F, sep_r hm, hR, hw1, hwslt, ha0Lt, huf,
      fun r0 ws1 m1 hwl1 _ _ hRr0 huf1 hm1 => ?_⟩
  clear hm
  have hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat := by
    rw [getD0_eq_getElem ps (6 + 4 * u.toNat + 2) hu2]; simpa only [setWidth64_toNat_32] using hRr0
  refine wp_join_state1 (fun r1 : BitVec 64 => r1) (fun r1 m2 => Inv m2 ∧
      (ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
        (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat ∧
        R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat))
    (fun _ r1 m2 ⟨⟨ws2, hwl2, huf2, hm2⟩, hR1⟩ => ?_) (fun _ hJ1 => ?_)
  · clear hm1
    refine head_wp_add rfl rfl <| call_vs hUnlink (work, n, mask + 1#64, u, ()) rfl
        ⟨ws2, array (t := i32) prob ps ⋆ F, sep_r hm2, hn1, hcap_eq ▸ Nat.succ_pos _,
          by rw [hcap_eq, hwl2]; exact hfit, hwl2 ▸ hwslt, hu,
          fun ws3 m3 hwl3 hpres3 hm3 => ?_⟩
    clear hm2
    have huf3 : SoundUFRel R n.toNat ws3 := soundUF_of_eq_lt huf2 hwl3 hpres3
    have hwl3' : ws3.length = ws.length := hwl3.trans hwl2
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_xor rfl rfl <| head_wp_mul rfl rfl <| head_wp_xor rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_xor rfl rfl <| head_wp_lshr_imm rfl rfl <|
      head_wp_xor rfl rfl <| and_gen fun buck hbuckLe =>
      ld32_cn (by decide) (ten_add_lt hbuckLe (hwl3' ▸ hfit)) (hwl3' ▸ hwslt) hm3 <|
      head_wp_zext rfl (by decide) <|
      wp_while_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p => n.toNat - p.2.toNat) (fun p ml => p.2.toNat ≤ n.toNat ∧ Inv ml)
        (fun _ hJ2 => head_wp_jump rfl rfl (hJ2 (_, 0#64) m3
          ⟨Nat.zero_le _, ws3, hwl3', huf3, sep_rb hm3⟩))
        (fun _ p ml ⟨_, ws4, hwl4, huf4, hml4⟩ ih2 => ?_)
    clear hm3
    refine wp_join0 Inv (fun _ mE ⟨wsE, hwlE, hufE, hmE⟩ => ?_) (fun _ hJexit => ?_)
    · clear hml4
      have hfitE : 10 * n.toNat + mask.toNat + 1 ≤ wsE.length := hwlE ▸ hfit
      have hwsltE : wsE.length < 2 ^ 60 := hwlE ▸ hwslt
      have h10bE : 10 * n.toNat + buck.toNat < wsE.length := ten_add_lt hbuckLe hfitE
      refine cp32_cn (by decide) (by decide) (cn_lt (by decide) hu hfitE) h10bE hwsltE
          (sep_r hmE) fun _ hmE1 =>
        st32_cn_t (by decide) (set_lt h10bE) (by rw [List.length_set]; exact hwsltE) hmE1
          fun _ hmE2 =>
        st32_cn_t (by decide) (set_lt (set_lt (cn_lt (by decide) hu hfitE)))
          (by simp only [List.length_set]; exact hwsltE) hmE2 fun mE3 hmE3 =>
        head_wp_ret rfl (hQ wlTail _ mE3 (by simp only [List.length_set]; exact hwlE) hwl
          (soundUF_set_ge (soundUF_set_ge (soundUF_set_ge hufE (ge_n (by decide)))
            (ge_n (by decide))) (ge_n (by decide))) (sep_rb hmE3))
    · refine jnz_ult (fun hcurLt => jnz_ult (fun hstLt => ?_)
          fun _ => head_wp_jump rfl rfl (hJexit ml ⟨ws4, hwl4, huf4, hml4⟩))
        fun _ => head_wp_jump rfl rfl (hJexit ml ⟨ws4, hwl4, huf4, hml4⟩)
      have hc0 : 6 + 4 * p.1.toNat < ps.length := lt_6_4 0 hcurLt hpslen (by decide)
      have hc1 : 6 + 4 * p.1.toNat + 1 < ps.length := lt_6_4 1 hcurLt hpslen (by decide)
      have hc2 : 6 + 4 * p.1.toNat + 2 < ps.length := lt_6_4 2 hcurLt hpslen (by decide)
      have hc3 : 6 + 4 * p.1.toNat + 3 < ps.length := lt_6_4 3 hcurLt hpslen (by decide)
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_join0 Inv (fun _ mC ⟨wsN, hwlN, hufN, hmN⟩ => ?_) (fun _ hJcont => ?_)
      · clear hml4
        exact ld32_cn (by decide) (cn_lt (by decide) hcurLt (hwlN ▸ hfit)) (hwlN ▸ hwslt)
          (sep_r hmN) <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_jump rfl rfl (ih2 (_, p.2 + 1#64) mC (bv64_step_sub_lt hstLt hn60)
            ⟨bv64_step_le hstLt hn60, wsN, hwlN, hufN, hmN⟩)
      · refine ld32_idx (addr_node0_mul4 prob p.1 (Nat.lt_trans hc0 hpslt)) hc0 (sep_l hml4) <|
          jnz_eq (fun hctagEq =>
            ld32_off (addr_node_off_mul4 prob p.1 1 (by decide) (Nat.lt_trans hc1 hpslt))
              hc1 (sep_l hml4) <| jnz_eq (fun hcsymEq => ?_)
              fun _ => head_wp_jump rfl rfl (hJcont ml ⟨ws4, hwl4, huf4, hml4⟩))
          fun _ => head_wp_jump rfl rfl (hJcont ml ⟨ws4, hwl4, huf4, hml4⟩)
        have hCtagEq : ps.getD (6 + 4 * p.1.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32 := by
          rw [getD0_eq_getElem _ _ hc0, getD0_eq_getElem _ _ hu0]; exact hctagEq
        have hCsymEq : ps.getD (6 + 4 * p.1.toNat + 1) 0#32 =
            ps.getD (6 + 4 * u.toNat + 1) 0#32 := by
          rw [getD0_eq_getElem _ _ hc1, getD0_eq_getElem _ _ hu1]; exact hcsymEq
        refine ld32_off (addr_node_off_mul4 prob p.1 2 (by decide) (Nat.lt_trans hc2 hpslt))
          hc2 (sep_l hml4) <| head_wp_zext rfl (by decide) <|
          wp_join0 Inv (fun _ mJ hmJ => head_wp_jump rfl rfl (hJcont mJ hmJ))
            (fun _ hJ3 => jnz_ult (fun hca0lt => ?_)
              fun _ => head_wp_jump rfl rfl (hJ3 ml ⟨ws4, hwl4, huf4, hml4⟩))
        refine call_vs hFind (work, (ps[6 + 4 * p.1.toNat + 2]'hc2).setWidth 64, n, ()) rfl
          ⟨ws4, R, array (t := i32) prob ps ⋆ F, sep_r hml4, hR, hwl4 ▸ hw1, hwl4 ▸ hwslt,
            hca0lt, huf4, fun fca0 ws5 m5 hwl5' _ _ hRfca0 huf5 hm5 => ?_⟩
        clear hml4
        have hwl5 : ws5.length = ws.length := hwl5'.trans hwl4
        have hRca0 : R (ps.getD (6 + 4 * p.1.toNat + 2) 0#32).toNat fca0.toNat := by
          rw [getD0_eq_getElem ps (6 + 4 * p.1.toNat + 2) hc2]
          simpa only [setWidth64_toNat_32] using hRfca0
        refine jnz_eq (fun hfca0Eq => jnz_eq (fun hTag1B => ?_) (fun hTag1NeB => ?_))
          fun _ => head_wp_jump rfl rfl (hJ3 m5 ⟨ws5, hwl5, huf5, sep_rb hm5⟩)
        · exact call_vs hMerge (work, n, u, p.1, wlTail, ()) rfl
            ⟨ws5, R, array (t := i32) prob ps ⋆ F, hm5, hR, hn1, hn32, hwl5 ▸ hw4, hwl5 ▸ hwslt,
              hu, hcurLt, hwl, sigProbe_congr1 hR hCg hu hcurLt
                (by rw [getD0_eq_getElem _ _ hu0]; exact hTag1B) hCtagEq hCsymEq hRa0 hRca0
                hfca0Eq, huf5, fun wlT6 ws6 m6 hwl6 hwlT6 huf6 hm6 =>
                head_wp_ret rfl (hQ wlT6 ws6 m6 (hwl6.trans hwl5) hwlT6 huf6 (sep_rb hm6))⟩
        · refine ld32_off (addr_node_off_mul4 prob p.1 3 (by decide) (Nat.lt_trans hc3 hpslt))
            hc3 (sep_l (sep_rb hm5)) <| head_wp_zext rfl (by decide) <|
            jnz_ult (fun hca1lt => ?_)
              fun _ => head_wp_jump rfl rfl (hJ3 m5 ⟨ws5, hwl5, huf5, sep_rb hm5⟩)
          refine call_vs hFind (work, (ps[6 + 4 * p.1.toNat + 3]'hc3).setWidth 64, n, ()) rfl
            ⟨ws5, R, array (t := i32) prob ps ⋆ F, hm5, hR, hwl5 ▸ hw1, hwl5 ▸ hwslt, hca1lt, huf5,
              fun fca1 ws6 m6 hwl6' _ _ hRfca1 huf6 hm6 => ?_⟩
          clear hm5
          have hwl6 : ws6.length = ws.length := hwl6'.trans hwl5
          have hRca1 : R (ps.getD (6 + 4 * p.1.toNat + 3) 0#32).toNat fca1.toNat := by
            rw [getD0_eq_getElem ps (6 + 4 * p.1.toNat + 3) hc3]
            simpa only [setWidth64_toNat_32] using hRfca1
          exact jnz_eq (fun hfca1Eq =>
              call_vs hMerge (work, n, u, p.1, wlTail, ()) rfl
                ⟨ws6, R, array (t := i32) prob ps ⋆ F, hm6, hR, hn1, hn32, hwl6 ▸ hw4, hwl6 ▸ hwslt,
                  hu, hcurLt, hwl, sigProbe_congr2 hR hCg hu hcurLt
                    (by rw [getD0_eq_getElem _ _ hu0]; exact htagNz)
                    (by rw [getD0_eq_getElem _ _ hu0]; exact hTag1NeB)
                    (by rw [getD0_eq_getElem _ _ hu0]; exact htagLe2)
                    hCtagEq hCsymEq hRa0 hRca0 hfca0Eq hR1 hRca1 hfca1Eq, huf6,
                  fun wlT7 ws7 m7 hwl7 hwlT7 huf7 hm7 =>
                    head_wp_ret rfl (hQ wlT7 ws7 m7 (hwl7.trans hwl6) hwlT7 huf7 (sep_rb hm7))⟩)
            fun _ => head_wp_jump rfl rfl (hJ3 m6 ⟨ws6, hwl6, huf6, sep_rb hm6⟩)
  · refine jnz_eq (fun _ =>
        ld32_off (addr_node_off_mul4 prob u 3 (by decide) (Nat.lt_trans hu3 hpslt))
          hu3 (sep_l (sep_rb hm1)) <| head_wp_zext rfl (by decide) <|
        jnz_uge (fun _ => head_wp_ret rfl (hQ wlTail ws1 m1 hwl1 hwl huf1 (sep_rb hm1)))
          fun ha1lt =>
        call_vs hFind (work, (ps[6 + 4 * u.toNat + 3]'hu3).setWidth 64, n, ()) rfl
          ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, hwl1 ▸ hw1, hwl1 ▸ hwslt, ha1lt, huf1,
            fun r1 ws2 m2 hwl2 _ _ hRr1 huf2 hm2 =>
              head_wp_jump rfl rfl (hJ1 r1 m2 ⟨⟨ws2, hwl2.trans hwl1, huf2, sep_rb hm2⟩,
                fun _ => ⟨by rw [getD0_eq_getElem ps (6 + 4 * u.toNat + 3) hu3]
                             simpa only [Arg.val, setWidth64_toNat_32] using ha1lt,
                          by rw [getD0_eq_getElem ps (6 + 4 * u.toNat + 3) hu3]
                             simpa only [setWidth64_toNat_32] using hRr1⟩⟩)⟩)
      fun htagNe2 => head_wp_jump rfl rfl (hJ1 0#64 m1 ⟨⟨ws1, hwl1, huf1, sep_rb hm1⟩,
        fun heq => by rw [getD0_eq_getElem _ _ hu0] at heq; exact absurd heq htagNe2⟩)

/-- `cc_drain_wl` satisfies `drainWlSpec`. -/
public theorem cc_drain_wl_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hProbe : ∀ args m Q X, sigProbeSpec args m Q X →
      Γ "cc_sig_probe" [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, drainWlSpec xs m Q X → Func.wp Γ cc_drain_wl_body xs m Q X := by
  rintro ⟨prob, work, n, mask, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hwl, huf, hQ⟩
  change BitVec 64 at prob work n mask wlTail
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have hw1 : n.toNat ≤ ws.length := by
    simpa only [Nat.one_mul] using mul_le_fit (c := 1) (by decide) hfit
  let Inv : BitVec 64 → Mem 64 → Prop := fun wt mx => ∃ ws' : List (BitVec 32),
    ws'.length = ws.length ∧ wt.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws' ∧
    (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mx
  dsimp only [Func.wp, cc_drain_wl_body]
  refine jnz_ugt (fun _ => head_wp_ret rfl (hQ wlTail ws mem rfl huf hm)) fun _ =>
    wp_while_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p => n.toNat - p.2.toNat) (fun p ml => p.2.toNat ≤ n.toNat ∧ Inv p.1 ml)
      (fun _ hJ => head_wp_jump rfl rfl
        (hJ (wlTail, 0#64) mem ⟨Nat.zero_le _, ws, rfl, hwl, huf, hm⟩))
      (fun _ p ml ⟨_, ws', hwl', hwt, huf', hml⟩ ih => ?_)
  clear hm
  have hfit' : 10 * n.toNat + mask.toNat + 1 ≤ ws'.length := hwl' ▸ hfit
  have hwslt' : ws'.length < 2 ^ 60 := hwl' ▸ hwslt
  refine jnz_ult (fun hltWt => ?_) fun _ => head_wp_ret rfl (hQ p.1 ws' ml hwl' huf' hml)
  have hwhLtN : p.2.toNat < n.toNat := Nat.lt_of_lt_of_le hltWt hwt
  have h3wh : 3 * n.toNat + p.2.toNat < ws'.length := cn_lt (by decide) hwhLtN hfit'
  refine ld32_cn (by decide) h3wh hwslt' (sep_r hml) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| wp_join_state1 (fun wt' : BitVec 64 => wt') Inv
      (fun _ wt' mJ hInvJ => head_wp_jump rfl rfl
        (ih (wt', p.2 + 1#64) mJ (bv64_step_sub_lt hwhLtN hn60)
          ⟨bv64_step_le hwhLtN hn60, hInvJ⟩))
      (fun _ hJ1 => jnz_ult (fun holdLt => ?_)
        fun _ => head_wp_jump rfl rfl (hJ1 p.1 ml ⟨ws', hwl', hwt, huf', hml⟩))
  let oldRoot := (ws'[3 * n.toNat + p.2.toNat]'h3wh).setWidth 64
  have h2old : 2 * n.toNat + oldRoot.toNat < ws'.length := cn_lt (by decide) holdLt hfit'
  refine ld32_cn (by decide) h2old hwslt' (sep_r hml) <| head_wp_zext rfl (by decide) <|
    st32_cn (by decide) h2old hwslt' (sep_r hml) fun mI0 hmI0 =>
    wp_while_state (fun q : BitVec 64 × BitVec 64 × BitVec 64 => (q.1, q.2.1, q.2.2, ()))
      (fun q => 2 * n.toNat - q.2.2.toNat) (fun q m2 => q.2.2.toNat ≤ 2 * n.toNat ∧ Inv q.1 m2)
      (fun _ hJ2 => head_wp_jump rfl rfl (hJ2 (p.1, _, 0#64) mI0
        ⟨Nat.zero_le _, _, by rw [List.length_set, hwl'], hwt,
          soundUF_set_ge huf' (ge_n (by decide)), sep_rb hmI0⟩))
      (fun _ q m2 ⟨_, ws2, hwl2, hwt2, huf2, hml2⟩ ih2 => ?_)
  have hfit2 : 10 * n.toNat + mask.toNat + 1 ≤ ws2.length := hwl2 ▸ hfit
  have hwslt2 : ws2.length < 2 ^ 60 := hwl2 ▸ hwslt
  refine head_wp_mul rfl rfl <|
    jnz_ult (fun heLt => head_wp_mul rfl rfl <| jnz_ult (fun hstpLtB => ?_)
        fun _ => head_wp_jump rfl rfl (hJ1 q.1 m2 ⟨ws2, hwl2, hwt2, huf2, hml2⟩))
      fun _ => head_wp_jump rfl rfl (hJ1 q.1 m2 ⟨ws2, hwl2, hwt2, huf2, hml2⟩)
  have h2n := bv64_mul2_toNat hn32
  have hstpLt : q.2.2.toNat < 2 * n.toNat := h2n ▸ hstpLtB
  have heLtNat : q.2.1.toNat < 2 * n.toNat := h2n ▸ heLt
  have h6e : 6 * n.toNat + q.2.1.toNat < ws2.length := cn2_lt (by decide) heLtNat hfit2
  refine ld32_cn (by decide) (cn2_lt (by decide) heLtNat hfit2) hwslt2 (sep_r hml2) <|
    head_wp_zext rfl (by decide) <| ld32_cn (by decide) h6e hwslt2 (sep_r hml2) <|
    head_wp_zext rfl (by decide) <| call_vs hFind (work, oldRoot, n, ()) rfl
      ⟨ws2, R, array (t := i32) prob ps ⋆ F, sep_r hml2, hR, hwl2 ▸ hw1, hwl2 ▸ hwslt,
        holdLt, huf2, fun nr ws3 m3 hwl3' _ hnr _ huf3 hm3 => ?_⟩
  clear hml2
  have hwl3 : ws3.length = ws.length := hwl3'.trans hwl2
  have hfit3 : 10 * n.toNat + mask.toNat + 1 ≤ ws3.length := hwl3 ▸ hfit
  have hwslt3 : ws3.length < 2 ^ 60 := hwl3 ▸ hwslt
  have h2nr : 2 * n.toNat + nr.toNat < ws3.length := cn_lt (by decide) hnr hfit3
  have h8e3 : 8 * n.toNat + q.2.1.toNat < ws3.length := cn2_lt (by decide) heLtNat hfit3
  have huf5 : SoundUFRel R n.toNat
      ((ws3.set (8 * n.toNat + q.2.1.toNat) (ws3[2 * n.toNat + nr.toNat]'h2nr)).set
        (2 * n.toNat + nr.toNat) (q.2.1.setWidth 32)) :=
    soundUF_set_ge (soundUF_set_ge huf3 (ge_n (by decide))) (ge_n (by decide))
  have hwl5 : ((ws3.set (8 * n.toNat + q.2.1.toNat) (ws3[2 * n.toNat + nr.toNat]'h2nr)).set
      (2 * n.toNat + nr.toNat) (q.2.1.setWidth 32)).length = ws.length := by
    simp only [List.length_set]; exact hwl3
  have hstp1 : (q.2.2 + 1#64).toNat = q.2.2.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hstpLt
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn32 (by decide)) (by decide)))
  refine cp32_cn (by decide) (by decide) h8e3 h2nr hwslt3 hm3 fun _ hm4 =>
    st32_cn_t (by decide) (set_lt h2nr) (by rw [List.length_set]; exact hwslt3) hm4 fun m5 hm5 =>
    wp_join_state1 (fun wt3 : BitVec 64 => wt3) Inv
      (fun _ wt3 mJ2 hInvJ2 => head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (ih2 (wt3, _, q.2.2 + 1#64) mJ2
          (by dsimp only; rw [hstp1]; exact Nat.sub_succ_lt_self _ _ hstpLt)
          ⟨hstp1 ▸ hstpLt, hInvJ2⟩))
      (fun _ hJ3 => jnz_ult (fun hpNat =>
          call_vs hProbe (prob, work, n, mask, (ws2[6 * n.toNat + q.2.1.toNat]'h6e).setWidth 64,
            q.1, ()) rfl
            ⟨ps, _, R, F, sep_rb hm5, hR, hCg, hpslen, hpslt, hn1, hn32,
              hwl5 ▸ hfit, hwl5 ▸ hwslt, hpNat, hwt2, huf5,
              fun wt3 ws6 m6 hwl6 hwt3 huf6 hm6 =>
                head_wp_jump rfl rfl (hJ3 wt3 m6 ⟨ws6, hwl6.trans hwl5, hwt3, huf6, hm6⟩)⟩)
        fun _ => head_wp_jump rfl rfl (hJ3 q.1 m5 ⟨_, hwl5, hwt2, huf5, sep_rb hm5⟩))

end LeanQbe.T.Examples.GrindCheckers.CC
