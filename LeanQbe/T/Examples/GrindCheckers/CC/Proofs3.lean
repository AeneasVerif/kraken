/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
import LeanQbe.T.Examples.GrindCheckers.CC.Proofs2
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# `GrindCheckers.CC.Proofs3`: Driver WP Proofs, `ccEnv`, & `ccModule_ok`

Verifies (`<= std3`) `cc_check_nodes`, `cc_check_pairs`, `cc_run_closure`,
`cc_check_queries`, `cc_solve_words`, `cc_solve_bytes`, and proves
`ccModule_ok : ModuleOk ccEnv cc_module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Arithmetic, BitVec, Separation, & Fused Head-Step Micro-Kit -/

private theorem bv32_eq_of_sw64_zero {x : BitVec 32} (h : BitVec.setWidth 64 x = 0) :
    x.toNat = 0 := by have h1 := congrArg BitVec.toNat h; rwa [setWidth64_toNat_32] at h1
private theorem bv32_pos_of_sw64_ne_zero {x : BitVec 32} (h : ¬ BitVec.setWidth 64 x = 0) :
    0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq (by rw [setWidth64_toNat_32]; exact h0))
private theorem bv64_6_4n_toNat (n : BitVec 64) (hn : n.toNat < 2 ^ 60) :
    (6#64 + 4#64 * n).toNat = 6 + 4 * n.toNat := by
  have h4n : 4 * n.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 4)) (by decide)
  have h64n : 6 + 4 * n.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 4)) 6)
      (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (6#64 : BitVec 64).toNat = 6 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt h4n, Nat.mod_eq_of_lt h64n]
private theorem bv64_6_4n_2m_toNat (n m : BitVec 64)
    (h : 6 + 4 * n.toNat + 2 * m.toNat < 2 ^ 60) :
    (6#64 + 4#64 * n + 2#64 * m).toNat = 6 + 4 * n.toNat + 2 * m.toNat := by
  have hlt64 : 6 + 4 * n.toNat + 2 * m.toNat < 2 ^ 64 := Nat.lt_trans h (by decide)
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
    (Nat.le_trans (Nat.le_add_left _ 6) (Nat.le_add_right _ _))) h
  have h2m64 : 2 * m.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt64
  rw [BitVec.toNat_add, bv64_6_4n_toNat n hn60, BitVec.toNat_mul,
    show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2m64, Nat.mod_eq_of_lt hlt64]
private theorem bv64_exp_words_toNat (n e d : BitVec 64) (hn : n.toNat < 2 ^ 27)
    (he : e.toNat < 2 ^ 29) (hd : d.toNat < 2 ^ 29) :
    (6#64 + 4#64 * n + 2#64 * e + 2#64 * d).toNat =
      6 + 4 * n.toNat + 2 * e.toNat + 2 * d.toNat := by
  have h1 : 6 + 4 * n.toNat + 2 * e.toNat < 2 ^ 60 := Nat.lt_trans (Nat.add_lt_add
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hn (by decide)) 6)
    (Nat.mul_lt_mul_of_pos_left he (by decide))) (by decide)
  have h2d : 2 * d.toNat < 2 ^ 60 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hd (by decide)) (by decide)
  have hsum : 6 + 4 * n.toNat + 2 * e.toNat + 2 * d.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add h1 h2d) (by decide)
  rw [BitVec.toNat_add, bv64_6_4n_2m_toNat n e h1, BitVec.toNat_mul,
    show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans h2d (by decide)), Nat.mod_eq_of_lt hsum]
private theorem bv64_mul2_toNat {n : BitVec 64} (hn : n.toNat < 2 ^ 27) :
    (2#64 * n).toNat = 2 * n.toNat := by
  rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))]
private theorem bv64_10n_add_cap {n cap : BitVec 64} (hn : n.toNat < 2 ^ 27)
    (hcap : cap.toNat < 4 * n.toNat) : (10#64 * n + cap).toNat = 10 * n.toNat + cap.toNat := by
  have h10 : 10 * n.toNat < 2 ^ 60 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide)
  have h4 : cap.toNat < 2 ^ 60 :=
    Nat.lt_trans hcap (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (10#64 : BitVec 64).toNat = 10 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans h10 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add h10 h4) (by decide))]
private theorem add_2k_lt {off k c len : Nat} (hk : k < c) (j : Nat) (hj : j ≤ 1)
    (hle : off + 2 * c ≤ len) : off + 2 * k + j < len := by
  have h1 : 2 * k + 2 ≤ 2 * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 hk
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 off))) hle
private theorem lt_6_4 {n k len : Nat} (j : Nat) (hk : k < n) (h4n : 6 + 4 * n ≤ len)
    (hj : j ≤ 3) : 6 + 4 * k + j < len :=
  Nat.lt_of_lt_of_le (by
    rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.mul_succ 4 k ▸ Nat.mul_le_mul_left 4 hk))) 6) h4n
private theorem bv64_shr2_eq {n : BitVec 64} {len : Nat}
    (hmod : n &&& 3#64 = 0#64) (hlen : len = n.toNat) : len = 4 * (n >>> 2#64).toNat := by
  rw [toNat_shr2, ← hlen]
  have h1 : (n &&& 3#64).toNat = 0 := congrArg BitVec.toNat hmod
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 2), ← hlen] at h1
  exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
private theorem mul4_le_of_eq {n len : Nat} (h : len = 4 * n) (hlt : len < 2 ^ 60) :
    4 * n ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans (h ▸ hlt) (by decide))
private theorem mul_le_fit {c n m len : Nat} (hc : c ≤ 10) (hfit : 10 * n + m + 1 ≤ len) :
    c * n ≤ len := Nat.le_trans (Nat.mul_le_mul_right n hc)
  (Nat.le_trans (Nat.le_add_right _ m) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
private theorem sep_l {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (A ⋆ (B ⋆ R)) m := sep_assoc A B R ▸ h
private theorem sep_lb {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := (sep_assoc A B R).symm ▸ h
private theorem sep_r {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (B ⋆ (A ⋆ R)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rb {A B R : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := by rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem sep_swap {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ R) m) :
    (A ⋆ C ⋆ (B ⋆ R)) m := by
  rw [sep_assoc A B C, sep_comm B C, ← sep_assoc A C B, sep_assoc (A ⋆ C) B R] at h; exact h
private theorem sep_swap_b {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ C ⋆ (B ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ R) m := by
  rw [← sep_assoc (A ⋆ C) B R, sep_assoc A C B, sep_comm C B, ← sep_assoc A B C] at h; exact h

section StepKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem jnz_eq {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X e₁ m) (hf : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))
private theorem jnz_ne {w : Nat} {a b : Arg Val (.bits w)} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X e₁ m) (hf : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits w) .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))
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
private theorem ld32_imm {base : Arg Val i64} {k : Nat} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {cont : Val i32 → Expr Val Cont rs} (hk60 : k < 2 ^ 60) (hi : k < xs.length)
    (hm : (array (t := i32) base.val xs ⋆ R) m) (hc : wp Γ Q X (cont (xs[k]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 k), .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (base, .var p1.1, ())) fun p2 => .load i32 (.var p2.1) cont) m :=
  ld32_idx (addr_imm_mul4 base.val k hk60) hi hm hc
private theorem call_vs {as bs : List Ty} {f : Sym} {S : Spec as bs}
    (hF : ∀ args m Q X, S args m Q X → Γ f as bs args m Q X) (vs : Tup Val as)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    (hv : vals args = vs) (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  head_wp_call hv (hF _ _ _ _ hS)

end StepKit

/-! ## 2. Validation & Closure Helpers -/

/-- `cc_check_nodes` satisfies `checkNodesSpec`. -/
private theorem cc_check_nodes_wp (Γ : Env) :
    ∀ xs m Q X, checkNodesSpec xs m Q X → Func.wp Γ cc_check_nodes_body xs m Q X := by
  rintro ⟨prob, n, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hpslen, hpslt, hn1, hn32, hQ⟩
  change BitVec 64 at prob n
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have herr0 : Q (0#64, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, cc_check_nodes_body]
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => n.toNat - i.toNat)
    (fun i ml => mem = ml ∧ i.toNat ≤ n.toNat ∧ ∀ u < i.toNat,
      (ps.getD (6 + 4 * u) 0#32).toNat ≤ 2 ∧
      (1 ≤ (ps.getD (6 + 4 * u) 0#32).toNat → (ps.getD (6 + 4 * u + 2) 0#32).toNat < u) ∧
      (ps.getD (6 + 4 * u) 0#32 = 2#32 → (ps.getD (6 + 4 * u + 3) 0#32).toNat < u))
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#64 mem
      ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩))
    (fun _ i ml ⟨hml, hiLe, hValid⟩ ih => ?_)
  subst hml
  refine jnz_ult (fun (hiLt : i.toNat < n.toNat) => ?_) fun hiGe =>
    head_wp_ret rfl (hQ 1#64 mem (Or.inr rfl) hm fun _ => ⟨hpslen, fun u hu =>
      have hvu := hValid u (Nat.le_antisymm hiLe hiGe ▸ hu)
      ⟨hvu.1, hvu.2.1, fun h2 => hvu.2.2 (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))⟩⟩)
  have hi0 : 6 + 4 * i.toNat < ps.length := lt_6_4 0 hiLt hpslen (by decide)
  have hi2 : 6 + 4 * i.toNat + 2 < ps.length := lt_6_4 2 hiLt hpslen (by decide)
  have hi3 : 6 + 4 * i.toNat + 3 < ps.length := lt_6_4 3 hiLt hpslen (by decide)
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ld32_idx (addr_node0_mul4 prob i (Nat.lt_trans hi0 hpslt)) hi0 hm <|
    jnz_ugt (fun _ => head_wp_ret rfl herr0) fun htagLe2Raw => ?_
  have hTagLe2 : (ps.getD (6 + 4 * i.toNat) 0#32).toNat ≤ 2 := by
    rw [getD0_eq_getElem _ _ hi0]; exact htagLe2Raw
  refine wp_join0 (fun mj1 => mem = mj1 ∧ (1 ≤ (ps.getD (6 + 4 * i.toNat) 0#32).toNat →
      (ps.getD (6 + 4 * i.toNat + 2) 0#32).toNat < i.toNat))
    (fun _ mj1 ⟨hmj1, hA0Lt⟩ => ?_) (fun _ hJ2 => ?_)
  · subst hmj1
    refine wp_join0 (fun mj2 => mem = mj2 ∧ (ps.getD (6 + 4 * i.toNat) 0#32 = 2#32 →
        (ps.getD (6 + 4 * i.toNat + 3) 0#32).toNat < i.toNat))
      (fun _ mj2 ⟨hmj2, hA1Lt⟩ => ?_) (fun _ hJ3 => ?_)
    · subst hmj2
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (i + 1#64) mem
        (bv64_step_sub_lt hiLt hn60) ⟨rfl, bv64_step_le hiLt hn60, fun u hu => ?_⟩)
      rw [bv64_add1_lt60 (Nat.lt_trans hiLt hn60)] at hu
      by_cases hui : u = i.toNat
      · subst hui; exact ⟨hTagLe2, hA0Lt, hA1Lt⟩
      · exact hValid u (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) hui)
    · exact jnz_eq (fun _ =>
          ld32_off (addr_node_off_mul4 prob i 3 (by decide) (Nat.lt_trans hi3 hpslt)) hi3 hm <|
          head_wp_zext rfl (by decide) <| jnz_uge (fun _ => head_wp_ret rfl herr0) fun ha1Ok =>
          head_wp_jump rfl rfl (hJ3 mem ⟨rfl, fun _ => by
            rw [getD0_eq_getElem _ _ hi3]; simpa only [Arg.val, setWidth64_toNat_32] using ha1Ok⟩))
        fun htagNe2 => head_wp_jump rfl rfl (hJ3 mem ⟨rfl, fun heq => by
          rw [getD0_eq_getElem _ _ hi0] at heq; exact absurd heq htagNe2⟩)
  · exact jnz_uge (fun _ =>
        ld32_off (addr_node_off_mul4 prob i 2 (by decide) (Nat.lt_trans hi2 hpslt)) hi2 hm <|
        head_wp_zext rfl (by decide) <| jnz_uge (fun _ => head_wp_ret rfl herr0) fun ha0Ok =>
        head_wp_jump rfl rfl (hJ2 mem ⟨rfl, fun _ => by
          rw [getD0_eq_getElem _ _ hi2]; simpa only [Arg.val, setWidth64_toNat_32] using ha0Ok⟩))
      fun htagLt1 => head_wp_jump rfl rfl (hJ2 mem ⟨rfl, fun hge1 => by
        rw [getD0_eq_getElem _ _ hi0] at hge1; exact absurd hge1 (Nat.not_le_of_gt htagLt1)⟩)

/-- `cc_check_pairs` satisfies `checkPairsSpec`. -/
private theorem cc_check_pairs_wp (Γ : Env) :
    ∀ xs m Q X, checkPairsSpec xs m Q X → Func.wp Γ cc_check_pairs_body xs m Q X := by
  rintro ⟨prob, n, off, count, ⟨⟩⟩ mem Q X ⟨ps, F, hm, hlen, hplt, hn1, hn32, hcnt, hQ⟩
  change BitVec 64 at prob n off count
  have hcnt60 : count.toNat < 2 ^ 60 := Nat.lt_trans hcnt (by decide)
  have herr0 : Q (0#64, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, cc_check_pairs_body]
  refine wp_while_state1 (fun k : BitVec 64 => k) (fun k => count.toNat - k.toNat)
    (fun k ml => mem = ml ∧ k.toNat ≤ count.toNat ∧ ∀ r < k.toNat,
      (ps.getD (off.toNat + 2 * r) 0#32).toNat < n.toNat ∧
      (ps.getD (off.toNat + 2 * r + 1) 0#32).toNat < n.toNat)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#64 mem
      ⟨rfl, Nat.zero_le _, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩))
    (fun _ k ml ⟨hml, hkLe, hBd⟩ ih => ?_)
  subst hml
  refine jnz_ult (fun (hkLt : k.toNat < count.toNat) => ?_) fun hkGe =>
    head_wp_ret rfl (hQ 1#64 mem (Or.inr rfl) hm
      fun _ r hr => hBd r (Nat.le_antisymm hkLe hkGe ▸ hr))
  have hk0 : off.toNat + 2 * k.toNat < ps.length := add_2k_lt hkLt 0 (by decide) hlen
  have hk1 : off.toNat + 2 * k.toNat + 1 < ps.length := add_2k_lt hkLt 1 (by decide) hlen
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ld32_idx (addr_pair0_mul4 prob off k rfl (Nat.lt_trans hk0 hplt)) hk0 hm <|
    head_wp_zext rfl (by decide) <| jnz_uge (fun _ => head_wp_ret rfl herr0) fun hp0Ok =>
    ld32_off (addr_pair1_mul4 prob off k rfl (Nat.lt_trans hk1 hplt)) hk1 hm <|
    head_wp_zext rfl (by decide) <| jnz_uge (fun _ => head_wp_ret rfl herr0) fun hp1Ok =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (k + 1#64) mem
      (bv64_step_sub_lt hkLt hcnt60) ⟨rfl, bv64_step_le hkLt hcnt60, fun r hr => ?_⟩)
  rw [bv64_add1_lt60 (Nat.lt_trans hkLt hcnt60)] at hr
  by_cases hrk : r = k.toNat
  · subst hrk; rw [getD0_eq_getElem ps _ hk0, getD0_eq_getElem ps _ hk1]
    exact ⟨by simpa only [Arg.val, setWidth64_toNat_32] using hp0Ok,
      by simpa only [Arg.val, setWidth64_toNat_32] using hp1Ok⟩
  · exact hBd r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hrk)

/-- `cc_run_closure` satisfies `runClosureSpec`. -/
private theorem cc_run_closure_wp (Γ : Env)
    (hInit : ∀ args m Q X,
      initArraysSpec args m Q X → Γ "cc_init_arrays" [i64, i64, i64] [] args m Q X)
    (hBuild : ∀ args m Q X,
      buildUsesSpec args m Q X → Γ "cc_build_uses" [i64, i64, i64] [] args m Q X)
    (hMerge : ∀ args m Q X,
      mergeSpec args m Q X → Γ "cc_merge" [i64, i64, i64, i64, i64] [i64] args m Q X)
    (hProbe : ∀ args m Q X, sigProbeSpec args m Q X →
      Γ "cc_sig_probe" [i64, i64, i64, i64, i64, i64] [i64] args m Q X)
    (hDrain : ∀ args m Q X, drainWlSpec args m Q X →
      Γ "cc_drain_wl" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, runClosureSpec xs m Q X → Func.wp Γ cc_run_closure_body xs m Q X := by
  rintro ⟨prob, work, n, mask, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hplen, hplt, hn1, hn27, hneqs, hfit, hwlt, hm60, hEqBd, hQ⟩
  change BitVec 64 at prob work n mask
  have hn32 : n.toNat < 2 ^ 32 := Nat.lt_trans hn27 (by decide)
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn27 (by decide)
  have hneqs60 : (ps.getD 2 0#32).toNat < 2 ^ 60 := Nat.lt_trans hneqs (by decide)
  have hps4n : 6 + 4 * n.toNat ≤ ps.length := Nat.le_trans (Nat.le_add_right _ _) hplen
  have h2_lt : 2 < ps.length :=
    Nat.lt_of_lt_of_le (by decide : 2 < 6) (Nat.le_trans (Nat.le_add_right 6 _) hps4n)
  have hm1p : (mask + 1#64).toNat = mask.toNat + 1 := bv64_add1_lt60 hm60
  have hw10n : 10 * n.toNat ≤ ws.length := mul_le_fit (c := 10) (by decide) hfit
  have hw1n : n.toNat ≤ ws.length := by
    simpa only [Nat.one_mul] using mul_le_fit (c := 1) (by decide) hfit
  have hw4n : 4 * n.toNat ≤ ws.length := mul_le_fit (c := 4) (by decide) hfit
  let Inv : BitVec 64 → Mem 64 → Prop := fun wt mx => ∃ ws' : List (BitVec 32),
    ws'.length = ws.length ∧ wt.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws' ∧
    (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) mx
  dsimp only [Func.wp, cc_run_closure_body]
  refine head_wp_add rfl rfl <| ld32_imm (by decide) h2_lt (sep_l hm) <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    call_vs hInit (work, n, mask + 1#64, ()) rfl
      ⟨ws, array (t := i32) prob ps ⋆ F, sep_r hm, hn1, hm1p ▸ Nat.succ_pos _,
        hm1p ▸ hfit, hwlt, fun ws1 m1 hwl1 hinit1 hm1 => ?_⟩
  clear hm
  have huf1 : SoundUFRel R n.toNat ws1 := soundUF_init hR n.toNat hn32 ws1 (hwl1 ▸ hw1n) hinit1
  refine call_vs hBuild (prob, work, n, ()) rfl
    ⟨ps, ws1, F, sep_rb hm1, hps4n, hplt, hwl1 ▸ hw10n, hwl1 ▸ hwlt,
      fun ws2 m2 hwl2' hpres2 hm2 => ?_⟩
  clear hm1
  refine wp_while_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p => n.toNat - p.2.toNat) (fun p m3 => p.2.toNat ≤ n.toNat ∧ Inv p.1 m3)
    (fun _ hJ1 => head_wp_jump rfl rfl (hJ1 (0#64, 0#64) m2
      ⟨Nat.zero_le _, ws2, hwl2'.trans hwl1, Nat.zero_le _, soundUF_of_eq_lt huf1 hwl2' hpres2,
        hm2⟩))
    (fun _ p m3 ⟨_, ws3, hwl3, hwlT3, huf3, hm3⟩ ih1 => ?_)
  clear hm2
  refine jnz_ult (fun hiLt => ?_) fun _ => ?_
  · have hi0 : 6 + 4 * p.2.toNat < ps.length := lt_6_4 0 hiLt hps4n (by decide)
    exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      ld32_idx (addr_node0_mul4 prob p.2 (Nat.lt_trans hi0 hplt)) hi0 (sep_l hm3) <|
      wp_join_state1 (fun wlT' : BitVec 64 => wlT') Inv
        (fun _ wlT' mJ hInvJ => head_wp_add rfl rfl <| head_wp_jump rfl rfl
          (ih1 (wlT', p.2 + 1#64) mJ (bv64_step_sub_lt hiLt hn60)
            ⟨bv64_step_le hiLt hn60, hInvJ⟩))
        (fun _ hJ2 => jnz_uge (fun _ => call_vs hProbe (prob, work, n, mask, p.2, p.1, ()) rfl
            ⟨ps, ws3, R, F, hm3, hR, hCg, hps4n, hplt, hn1, hn32, hwl3 ▸ hfit, hwl3 ▸ hwlt,
              hiLt, hwlT3, huf3, fun wlT' ws4 m4 hwl4 hwlT4 huf4 hm4 =>
              head_wp_jump rfl rfl (hJ2 wlT' m4 ⟨ws4, hwl4.trans hwl3, hwlT4, huf4, hm4⟩)⟩)
          fun _ => head_wp_jump rfl rfl (hJ2 p.1 m3 ⟨ws3, hwl3, hwlT3, huf3, hm3⟩))
  · clear ih1
    have hps2_nat : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
      rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
    have heqsOff : (6#64 + 4#64 * n).toNat = 6 + 4 * n.toNat := bv64_6_4n_toNat n hn60
    refine wp_while_state (fun q : BitVec 64 × BitVec 64 => (q.1, q.2, ()))
      (fun q => (ps.getD 2 0#32).toNat - q.2.toNat)
      (fun q m4 => q.2.toNat ≤ (ps.getD 2 0#32).toNat ∧ Inv q.1 m4)
      (fun _ hJ2 => head_wp_jump rfl rfl
        (hJ2 (p.1, 0#64) m3 ⟨Nat.zero_le _, ws3, hwl3, hwlT3, huf3, hm3⟩))
      (fun _ q m4 ⟨_, ws4, hwl4, hwlT4, huf4, hm4⟩ ih2 => ?_)
    clear hm3
    refine jnz_ult (fun hkLtB => ?_) fun _ =>
      call_vs hDrain (prob, work, n, mask, q.1, ()) rfl
        ⟨ps, ws4, R, F, hm4, hR, hCg, hps4n, hplt, hn1, hn32, hwl4 ▸ hfit, hwl4 ▸ hwlt, hwlT4,
          huf4, fun _ ws5 m5 hwl5 huf5 hm5 =>
            head_wp_ret rfl (hQ ws5 m5 (hwl5.trans hwl4) huf5 hm5)⟩
    have hkLt : q.2.toNat < (ps.getD 2 0#32).toNat := hps2_nat ▸ hkLtB
    have hk0 : 6 + 4 * n.toNat + 2 * q.2.toNat < ps.length := add_2k_lt hkLt 0 (by decide) hplen
    have hk1 : 6 + 4 * n.toNat + 2 * q.2.toNat + 1 < ps.length := add_2k_lt hkLt 1 (by decide) hplen
    have hPair := hEqBd q.2.toNat hkLt
    have h0lt : (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * q.2.toNat]'hk0)).toNat < n.toNat := by
      rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk0]; exact hPair.1
    have h1lt : (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * q.2.toNat + 1]'hk1)).toNat <
        n.toNat := by rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk1]; exact hPair.2.1
    have hRp : R (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * q.2.toNat]'hk0)).toNat
        (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * q.2.toNat + 1]'hk1)).toNat := by
      rw [setWidth64_toNat_32, setWidth64_toNat_32, ← getD0_eq_getElem ps _ hk0,
        ← getD0_eq_getElem ps _ hk1]; exact hPair.2.2
    have hk1N : (q.2 + 1#64).toNat = q.2.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hkLt hneqs60)
    exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      ld32_idx (addr_pair0_mul4 prob _ q.2 heqsOff (Nat.lt_trans hk0 hplt)) hk0 (sep_l hm4) <|
      head_wp_zext rfl (by decide) <|
      ld32_off (addr_pair1_mul4 prob _ q.2 heqsOff (Nat.lt_trans hk1 hplt)) hk1 (sep_l hm4) <|
      head_wp_zext rfl (by decide) <|
      call_vs hMerge (work, n, (ps[6 + 4 * n.toNat + 2 * q.2.toNat]'hk0).setWidth 64,
        (ps[6 + 4 * n.toNat + 2 * q.2.toNat + 1]'hk1).setWidth 64, q.1, ()) rfl
        ⟨ws4, R, array (t := i32) prob ps ⋆ F, sep_r hm4, hR, hn1, hn32, hwl4 ▸ hw4n, hwl4 ▸ hwlt,
          h0lt, h1lt, hwlT4, hRp, huf4, fun wlT' ws5 m5 hwl5 hwlT5 huf5 hm5 =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih2 (wlT', q.2 + 1#64) m5
            (by dsimp only; rw [hk1N]; exact Nat.sub_succ_lt_self _ _ hkLt)
            ⟨hk1N ▸ hkLt, ws5, hwl5.trans hwl4, hwlT5, huf5, sep_rb hm5⟩)⟩

/-- `cc_check_queries` satisfies `checkQueriesSpec`. -/
private theorem cc_check_queries_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, checkQueriesSpec xs m Q X → Func.wp Γ cc_check_queries_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hplen, hplt, hn1, hn32, hwlen, hwlt, hGoalBd, hDisBd, huf, hQ⟩
  change BitVec 64 at prob work n
  have h6 : 6 ≤ ps.length := Nat.le_trans (Nat.le_add_right 6 _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hplen))
  have h2_lt : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) h6
  have h3_lt : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) h6
  have h4_lt : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) h6
  have h5_lt : 5 < ps.length := Nat.lt_of_lt_of_le (by decide) h6
  have hps2 : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
  have hps3 : (BitVec.setWidth 64 ps[3]).toNat = (ps.getD 3 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 3 h3_lt]
  dsimp only [Func.wp, cc_check_queries_body]
  refine ld32_imm (by decide) h2_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h3_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h4_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h5_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    jnz_eq (fun hndZ => ?_) fun hndNz => ?_
  · have hnd0 : (ps.getD 3 0#32).toNat = 0 := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact bv32_eq_of_sw64_zero hndZ
    have ⟨hlLt, hrLt⟩ := hGoalBd hnd0
    have hl64 : (BitVec.setWidth 64 ps[4]).toNat < n.toNat := by
      simpa only [← getD0_eq_getElem ps 4 h4_lt, setWidth64_toNat_32] using hlLt
    have hr64 : (BitVec.setWidth 64 ps[5]).toNat < n.toNat := by
      simpa only [← getD0_eq_getElem ps 5 h5_lt, setWidth64_toNat_32] using hrLt
    refine call_vs hFind (work, ps[4].setWidth 64, n, ()) rfl
      ⟨ws, R, array (t := i32) prob ps ⋆ F, sep_r hm, hR, hwlen, hwlt, hl64, huf,
        fun rl ws1 m1 hwl1 _ _ hRl' huf1 hm1 => ?_⟩
    clear hm
    have hRl : R (ps.getD 4 0#32).toNat rl.toNat := by
      simpa only [← getD0_eq_getElem ps 4 h4_lt, setWidth64_toNat_32] using hRl'
    refine call_vs hFind (work, ps[5].setWidth 64, n, ()) rfl
      ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, hwl1 ▸ hwlen, hwl1 ▸ hwlt, hr64, huf1,
        fun rr ws2 m2 hwl2' _ _ hRr' huf2 hm2 => ?_⟩
    clear hm1
    have hRr : R (ps.getD 5 0#32).toNat rr.toNat := by
      simpa only [← getD0_eq_getElem ps 5 h5_lt, setWidth64_toNat_32] using hRr'
    exact wp_join_state1 (fun r : BitVec 64 => r)
      (fun r m' => m2 = m' ∧ (r = 0#64 ∨ r = 1#64) ∧ (r = 1#64 → rl = rr))
      (fun _ r m' ⟨hm', hr01, hEqOf1⟩ => head_wp_ret rfl (hm' ▸ hQ r ws2 m2 (hwl2'.trans hwl1)
        hr01 huf2 (sep_rb hm2) fun hr1 => Or.inl ⟨hnd0, hR.2.2 _ _ _ hRl
          (hR.2.1 _ _ (hEqOf1 hr1 ▸ hRr))⟩))
      (fun _ hJg => jnz_eq
        (fun hrlEq => head_wp_jump rfl rfl (hJg 1#64 m2 ⟨rfl, Or.inr rfl, fun _ => hrlEq⟩))
        fun _ => head_wp_jump rfl rfl
          (hJg 0#64 m2 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩))
  · have hndPos : 0 < (ps.getD 3 0#32).toNat := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact bv32_pos_of_sw64_ne_zero hndNz
    have hnd60 : (ps.getD 3 0#32).toNat < 2 ^ 60 := by
      rw [getD0_eq_getElem ps 3 h3_lt]; exact Nat.lt_trans ps[3].isLt (by decide)
    have hdisOff : (6#64 + 4#64 * n + 2#64 * BitVec.setWidth 64 ps[2]).toNat =
        6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat := by
      have h1 := bv64_6_4n_2m_toNat n (BitVec.setWidth 64 ps[2])
        (by rw [hps2]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hplen) hplt)
      rwa [hps2] at h1
    refine wp_while_state1 (fun j : BitVec 64 => j) (fun j => (ps.getD 3 0#32).toNat - j.toNat)
      (fun j ml => ∃ ws' : List (BitVec 32), ws'.length = ws.length ∧
        j.toNat ≤ (ps.getD 3 0#32).toNat ∧ SoundUFRel R n.toNat ws' ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
      (fun _ hJ => head_wp_jump rfl rfl (hJ 0#64 mem ⟨ws, rfl, Nat.zero_le _, huf, hm⟩))
      (fun _ j ml ⟨ws', hwl', _, huf', hm'⟩ ih => ?_)
    clear hm
    refine jnz_ult (fun hjLtB => ?_) fun _ =>
      head_wp_ret rfl (hQ 0#64 ws' ml hwl' (Or.inl rfl) huf' hm' fun h => absurd h (by decide))
    have hjLt : j.toNat < (ps.getD 3 0#32).toNat := hps3 ▸ hjLtB
    have hj0 : 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat < ps.length :=
      add_2k_lt hjLt 0 (by decide) hplen
    have hj1 : 6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1 < ps.length :=
      add_2k_lt hjLt 1 (by decide) hplen
    have hPair := hDisBd j.toNat hjLt
    have hlLt : (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat +
        2 * j.toNat]'hj0)).toNat < n.toNat := by
      rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hj0]; exact hPair.1
    have hrLt : (BitVec.setWidth 64 (ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat +
        2 * j.toNat + 1]'hj1)).toNat < n.toNat := by
      rw [setWidth64_toNat_32, ← getD0_eq_getElem ps _ hj1]; exact hPair.2
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      ld32_idx (addr_pair0_mul4 prob _ j hdisOff (Nat.lt_trans hj0 hplt)) hj0 (sep_l hm') <|
      head_wp_zext rfl (by decide) <|
      call_vs hFind (work, (ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat +
        2 * j.toNat]'hj0).setWidth 64, n, ()) rfl
        ⟨ws', R, array (t := i32) prob ps ⋆ F, sep_r hm', hR, hwl' ▸ hwlen, hwl' ▸ hwlt, hlLt, huf',
          fun rl ws1 m1 hwl1' _ _ hRl' huf1 hm1 => ?_⟩
    clear hm'
    have hwl1 : ws1.length = ws.length := hwl1'.trans hwl'
    have hRl : R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat) 0#32).toNat
        rl.toNat := by
      rw [getD0_eq_getElem ps _ hj0]; simpa only [setWidth64_toNat_32] using hRl'
    refine ld32_off (addr_pair1_mul4 prob _ j hdisOff (Nat.lt_trans hj1 hplt)) hj1
        (sep_l (sep_rb hm1)) <| head_wp_zext rfl (by decide) <|
      call_vs hFind (work, (ps[6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat +
        2 * j.toNat + 1]'hj1).setWidth 64, n, ()) rfl
        ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1, hR, hwl1 ▸ hwlen, hwl1 ▸ hwlt, hrLt, huf1,
          fun rr ws2 m2 hwl2' _ _ hRr' huf2 hm2 => ?_⟩
    clear hm1
    have hwl2 : ws2.length = ws.length := hwl2'.trans hwl1
    have hRr : R (ps.getD (6 + 4 * n.toNat + 2 * (ps.getD 2 0#32).toNat + 2 * j.toNat + 1)
        0#32).toNat rr.toNat := by
      rw [getD0_eq_getElem ps _ hj1]; simpa only [setWidth64_toNat_32] using hRr'
    have hj1N : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hjLt hnd60)
    exact jnz_eq (fun (hEq : rl = rr) => head_wp_ret rfl (hQ 1#64 ws2 m2 hwl2 (Or.inr rfl) huf2
        (sep_rb hm2) fun _ => Or.inr ⟨hndPos, j.toNat, hjLt,
          hR.2.2 _ _ _ hRl (hR.2.1 _ _ (hEq ▸ hRr))⟩))
      fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (j + 1#64) m2
        (by rw [hj1N]; exact Nat.sub_succ_lt_self _ _ hjLt)
        ⟨ws2, hwl2, hj1N ▸ hjLt, huf2, sep_rb hm2⟩)

/-! ## 3. Word-Level Driver, Byte-Level Entrypoint, & `ccModule_ok` -/

/-- `cc_solve_words` satisfies `solveWordsSpec`. -/
private theorem cc_solve_words_wp (Γ : Env)
    (hNodes : ∀ args m Q X,
      checkNodesSpec args m Q X → Γ "cc_check_nodes" [i64, i64] [i64] args m Q X)
    (hPairs : ∀ args m Q X,
      checkPairsSpec args m Q X → Γ "cc_check_pairs" [i64, i64, i64, i64] [i64] args m Q X)
    (hClosure : ∀ args m Q X,
      runClosureSpec args m Q X → Γ "cc_run_closure" [i64, i64, i64, i64] [] args m Q X)
    (hQueries : ∀ args m Q X,
      checkQueriesSpec args m Q X → Γ "cc_check_queries" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, solveWordsSpec xs m Q X → Func.wp Γ cc_solve_words_body xs m Q X := by
  rintro ⟨prob, pwords, work, wwords, ⟨⟩⟩ mem Q X ⟨ps, ws, F, hm, hplen, hwlen, hplt, hwlt, hQ⟩
  change BitVec 64 at prob pwords work wwords
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 ws mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, cc_solve_words_body]
  refine jnz_ult (fun _ => head_wp_ret rfl herr0) fun hp6Ok => ?_
  have hps6 : 6 ≤ ps.length := hplen ▸ hp6Ok
  have h0_lt : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h1_lt : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h2_lt : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h3_lt : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h4_lt : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  have h5_lt : 5 < ps.length := Nat.lt_of_lt_of_le (by decide) hps6
  refine ld32_imm (by decide) h0_lt (sep_l hm) <|
    jnz_ne (fun _ => head_wp_ret rfl herr0) fun hmagicOk =>
    ld32_imm (by decide) h1_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h2_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h3_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h4_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    ld32_imm (by decide) h5_lt (sep_l hm) <| head_wp_zext rfl (by decide) <|
    jnz_eq (fun _ => head_wp_ret rfl herr0) fun hnNz =>
    jnz_ugt (fun _ => head_wp_ret rfl herr0) fun hnLe =>
    jnz_ugt (fun _ => head_wp_ret rfl herr0) fun hneqLe =>
    jnz_ugt (fun _ => head_wp_ret rfl herr0) fun hndisLe =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    jnz_ne (fun _ => head_wp_ret rfl herr0)
      fun (hpwEq : pwords = 6#64 + 4#64 * ps[1].setWidth 64 + 2#64 * ps[2].setWidth 64 +
        2#64 * ps[3].setWidth 64) => ?_
  have hMagic' : ps.getD 0 0#32 = BitVec.ofNat 32 ccMagic := by
    rw [getD0_eq_getElem ps 0 h0_lt]; exact hmagicOk
  have hps1 : (BitVec.setWidth 64 ps[1]).toNat = (ps.getD 1 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 1 h1_lt]
  have hps2 : (BitVec.setWidth 64 ps[2]).toNat = (ps.getD 2 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 2 h2_lt]
  have hps3 : (BitVec.setWidth 64 ps[3]).toNat = (ps.getD 3 0#32).toNat := by
    rw [setWidth64_toNat_32, getD0_eq_getElem ps 3 h3_lt]
  have hn1 : 1 ≤ (ps.getD 1 0#32).toNat := by
    rw [getD0_eq_getElem ps 1 h1_lt]; exact bv32_pos_of_sw64_ne_zero hnNz
  have hnLt27 : (ps.getD 1 0#32).toNat < 2 ^ 27 := by
    rw [← hps1]; exact Nat.lt_succ_of_le hnLe
  have hNeqsLt : (ps.getD 2 0#32).toNat < 2 ^ 29 := by
    rw [← hps2]; exact Nat.lt_succ_of_le hneqLe
  have hNdiseqsLt : (ps.getD 3 0#32).toNat < 2 ^ 29 := by
    rw [← hps3]; exact Nat.lt_succ_of_le hndisLe
  have hEqOff : (6#64 + 4#64 * BitVec.setWidth 64 ps[1]).toNat =
      6 + 4 * (ps.getD 1 0#32).toNat := by
    have h1 := bv64_6_4n_toNat (BitVec.setWidth 64 ps[1])
      (by rw [hps1]; exact Nat.lt_trans hnLt27 (by decide))
    rwa [hps1] at h1
  have hDisOff : (6#64 + 4#64 * BitVec.setWidth 64 ps[1] + 2#64 * BitVec.setWidth 64 ps[2]).toNat =
      6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat := by
    have h1 := bv64_6_4n_2m_toNat (BitVec.setWidth 64 ps[1]) (BitVec.setWidth 64 ps[2]) (by
      rw [hps1, hps2]; exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide)) 6)
        (Nat.mul_lt_mul_of_pos_left hNeqsLt (by decide))) (by decide))
    rwa [hps1, hps2] at h1
  have hpsEqLen : ps.length = 6 + 4 * (ps.getD 1 0#32).toNat +
      2 * (ps.getD 2 0#32).toNat + 2 * (ps.getD 3 0#32).toNat := by
    have h1 := congrArg BitVec.toNat hpwEq
    rw [bv64_exp_words_toNat _ _ _ (hps1.symm ▸ hnLt27) (hps2.symm ▸ hNeqsLt)
      (hps3.symm ▸ hNdiseqsLt), hps1, hps2, hps3] at h1
    exact hplen.symm.trans h1
  have h2n_eq := bv64_mul2_toNat (hps1.symm ▸ hnLt27)
  refine wp_while_state1 (fun cap : BitVec 64 => cap)
    (fun cap => 2 * (ps.getD 1 0#32).toNat - cap.toNat)
    (fun cap ml => 2 ≤ cap.toNat ∧ cap.toNat < 4 * (ps.getD 1 0#32).toNat ∧ mem = ml)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 2#64 mem
      ⟨by decide, Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_mul_of_pos_right 4 hn1), rfl⟩))
    (fun _ cap ml ⟨hcap2, hcap4n, hml⟩ ih => ?_)
  subst hml
  refine head_wp_mul rfl rfl <|
    jnz_ult (fun (hcapLtB : cap.toNat < (2#64 * ps[1].setWidth 64).toNat) => ?_) fun _ => ?_
  · have hcapLt : cap.toNat < 2 * (ps.getD 1 0#32).toNat := by rwa [h2n_eq, hps1] at hcapLtB
    have hsum : (cap + cap).toNat = cap.toNat + cap.toNat := bv64_add_toNat cap cap (Nat.lt_trans
      (Nat.add_lt_add hcapLt hcapLt) (Nat.lt_trans (Nat.add_lt_add
        (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide))
        (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide))) (by decide)))
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (cap + cap) mem
      (by rw [hsum]; exact Nat.sub_lt_sub_left hcapLt
            (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hcap2)))
      ⟨hsum ▸ Nat.le_trans hcap2 (Nat.le_add_right _ _),
        hsum ▸ by have h4 := Nat.add_lt_add hcapLt hcapLt; rwa [← Nat.add_mul] at h4, rfl⟩)
  · refine head_wp_sub rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      jnz_ult (fun _ => head_wp_ret rfl herr0) fun hwwGe => ?_
    have hcapSub : (cap - 1#64).toNat = cap.toNat - 1 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide) hcap2))
    have hcapSub1 : (cap - 1#64).toNat + 1 = cap.toNat := by
      rw [hcapSub]; exact Nat.sub_add_cancel (Nat.le_trans (by decide) hcap2)
    have hfit : 10 * (ps.getD 1 0#32).toNat + (cap - 1#64).toNat + 1 ≤ ws.length := by
      have h10c := bv64_10n_add_cap (hps1.symm ▸ hnLt27) (hps1.symm ▸ hcap4n)
      rw [hps1] at h10c; rw [Nat.add_assoc, hcapSub1, ← h10c]; exact hwlen.symm ▸ hwwGe
    have hmaskLt : (cap - 1#64).toNat < 2 ^ 60 := Nat.lt_trans
      (Nat.lt_of_le_of_lt (hcapSub ▸ Nat.sub_le _ 1) hcap4n)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnLt27 (by decide)) (by decide))
    refine wp_join0 (fun mg => mg = mem ∧ ((ps.getD 3 0#32).toNat = 0 →
        (ps.getD 4 0#32).toNat < (ps.getD 1 0#32).toNat ∧
        (ps.getD 5 0#32).toNat < (ps.getD 1 0#32).toNat))
      (fun _ mg ⟨hmg, hGoalBd⟩ => ?_) (fun _ hJg => ?_)
    · subst hmg
      refine call_vs hNodes (prob, ps[1].setWidth 64, ()) rfl
        ⟨ps, array (t := i32) work ws ⋆ F, sep_l hm,
          by rw [hps1, hpsEqLen]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
          hplt, hps1 ▸ hn1, hps1 ▸ Nat.lt_trans hnLt27 (by decide),
          fun rN mN hrN hmN hNodesOk => ?_⟩
      clear hm
      refine jnz_eq (fun _ => head_wp_ret rfl (hQ 0#64 ws mN rfl (Or.inl rfl) (sep_lb hmN)
          fun h => absurd h (by decide))) fun hrNNe0 => ?_
      have hValN : ValidNodes ps (ps.getD 1 0#32).toNat := by
        have hv := hNodesOk (hrN.resolve_left hrNNe0); rwa [hps1] at hv
      refine call_vs hPairs (prob, ps[1].setWidth 64, 6#64 + 4#64 * ps[1].setWidth 64,
          ps[2].setWidth 64, ()) rfl
        ⟨ps, array (t := i32) work ws ⋆ F, hmN,
          by rw [hEqOff, hps2, hpsEqLen]; exact Nat.le_add_right _ _,
          hplt, hps1 ▸ hn1, hps1 ▸ Nat.lt_trans hnLt27 (by decide), hps2 ▸ hNeqsLt,
          fun rE mE hrE hmE hEqsOk => ?_⟩
      clear hmN
      refine jnz_eq (fun _ => head_wp_ret rfl (hQ 0#64 ws mE rfl (Or.inl rfl) (sep_lb hmE)
          fun h => absurd h (by decide))) fun hrENe0 => ?_
      have hEqBd := by simpa only [hEqOff, hps2, hps1] using hEqsOk (hrE.resolve_left hrENe0)
      refine call_vs hPairs (prob, ps[1].setWidth 64,
          6#64 + 4#64 * ps[1].setWidth 64 + 2#64 * ps[2].setWidth 64, ps[3].setWidth 64, ()) rfl
        ⟨ps, array (t := i32) work ws ⋆ F, hmE,
          by rw [hDisOff, hps3, hpsEqLen]; exact Nat.le_refl _,
          hplt, hps1 ▸ hn1, hps1 ▸ Nat.lt_trans hnLt27 (by decide), hps3 ▸ hNdiseqsLt,
          fun rD mD hrD hmD hDisOk => ?_⟩
      clear hmE
      refine jnz_eq (fun _ => head_wp_ret rfl (hQ 0#64 ws mD rfl (Or.inl rfl) (sep_lb hmD)
          fun h => absurd h (by decide))) fun hrDNe0 => ?_
      have hDisBd := by simpa only [hDisOff, hps3, hps1] using hDisOk (hrD.resolve_left hrDNe0)
      let R := CcEq ps (ps.getD 1 0#32).toNat (ps.getD 2 0#32).toNat
        (6 + 4 * (ps.getD 1 0#32).toNat)
      refine call_vs hClosure (prob, work, ps[1].setWidth 64, cap - 1#64, ()) rfl
        ⟨ps, ws, R, F, sep_lb hmD, ccEq_equiv ps _ _ _,
          by rw [hps1]; exact ccEq_congr ps _ _ _,
          by rw [hps1, hpsEqLen]; exact Nat.le_add_right _ _, hplt, hps1 ▸ hn1, hps1 ▸ hnLt27,
          hNeqsLt, hps1 ▸ hfit, hwlt, hmaskLt,
          by rw [hps1]; exact fun k hk => ⟨(hEqBd k hk).1, (hEqBd k hk).2, CcEq.hyp k hk⟩,
          fun ws' mC hwl' huf' hmC => ?_⟩
      clear hmD
      have hw1' : (BitVec.setWidth 64 ps[1]).toNat ≤ ws'.length := by
        rw [hps1, hwl']; simpa only [Nat.one_mul] using mul_le_fit (c := 1) (by decide) hfit
      refine call_vs hQueries (prob, work, ps[1].setWidth 64, ()) rfl
        ⟨ps, ws', R, F, hmC, ccEq_equiv ps _ _ _, by rw [hps1, hpsEqLen]; exact Nat.le_refl _,
          hplt, hps1 ▸ hn1, hps1 ▸ Nat.lt_trans hnLt27 (by decide), hw1', hwl' ▸ hwlt,
          hps1 ▸ hGoalBd, hps1 ▸ hDisBd, huf', fun rQ ws'' mF hwl'' hrQ _ hmF hRes => ?_⟩
      refine head_wp_ret rfl (hQ rQ ws'' mF (hwl''.trans hwl') hrQ hmF fun hr1 => ?_)
      refine ⟨hps6, hMagic', (ps.getD 1 0#32).toNat, (ps.getD 2 0#32).toNat,
        (ps.getD 3 0#32).toNat, rfl, rfl, rfl, hn1, Nat.lt_trans hnLt27 (by decide), hpsEqLen,
        hValN, hEqBd, hDisBd, ?_⟩
      rw [hps1] at hRes
      rcases hRes hr1 with ⟨hd0, hcc⟩ | ⟨hpos, j, hj, hcc⟩
      · exact Or.inl ⟨hd0, (hGoalBd hd0).1, (hGoalBd hd0).2, hcc⟩
      · exact Or.inr ⟨hpos, j, hj, hcc⟩
    · exact jnz_eq (fun _ => jnz_uge (fun _ => head_wp_ret rfl herr0) fun hglLt =>
          jnz_uge (fun _ => head_wp_ret rfl herr0) fun hgrLt =>
          head_wp_jump rfl rfl (hJg mem ⟨rfl, fun _ => by
            rw [getD0_eq_getElem ps 4 h4_lt, getD0_eq_getElem ps 5 h5_lt, ← hps1]
            exact ⟨by simpa only [Arg.val, setWidth64_toNat_32] using hglLt,
              by simpa only [Arg.val, setWidth64_toNat_32] using hgrLt⟩⟩))
        fun (hndNe0 : ps[3].setWidth 64 ≠ 0#64) => head_wp_jump rfl rfl (hJg mem ⟨rfl, fun h0 =>
          absurd (BitVec.eq_of_toNat_eq (by rwa [hps3])) hndNe0⟩)

/-- `cc_solve_bytes` satisfies `solveBytesSpec`. -/
public theorem cc_solve_bytes_wp (Γ : Env)
    (hWords : ∀ args m Q X, solveWordsSpec args m Q X →
      Γ "cc_solve_words" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, solveBytesSpec xs m Q X → Func.wp Γ cc_solve_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, F, hm, hpl, hcl, hwl, hpblt, hcblt, hwblt, hQ⟩
  change BitVec 64 at prob plen cert clen work wlen
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, cc_solve_bytes_body]
  refine head_wp_and rfl rfl <| jnz_ne (fun _ => head_wp_ret rfl herr0) fun hpMod =>
    jnz_ne (fun _ => head_wp_ret rfl herr0) fun _ =>
    head_wp_and rfl rfl <| jnz_ne (fun _ => head_wp_ret rfl herr0) fun hwMod =>
    head_wp_lshr_imm rfl rfl <| head_wp_lshr_imm rfl rfl <|
    jnz_ugt (fun _ => head_wp_ret rfl herr0) fun _ =>
    jnz_ugt (fun _ => head_wp_ret rfl herr0) fun _ => ?_
  have hpDiv : pb.length = 4 * (plen >>> 2#64).toNat := bv64_shr2_eq hpMod hpl.symm
  have hwDiv : wb.length = 4 * (wlen >>> 2#64).toNat := bv64_shr2_eq hwMod hwl.symm
  obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
  obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
  have h4p : 4 * ps.length ≤ 2 ^ 64 :=
    mul4_le_of_eq (by rw [← length_bytesOf32, hpsBytes]) hpblt
  have h4w : 4 * ws.length ≤ 2 ^ 64 :=
    mul4_le_of_eq (by rw [← length_bytesOf32, hwsBytes]) hwblt
  have hmArr : (array (t := i32) prob ps ⋆ array (t := i32) work ws ⋆ (bytes cert cb ⋆ F)) mem := by
    rw [← hpsBytes, ← array32_eq_bytes prob ps h4p,
      ← hwsBytes, ← array32_eq_bytes work ws h4w] at hm
    exact sep_swap hm
  have hpsLt : ps.length < 2 ^ 60 := by
    rw [← hpsBytes, length_bytesOf32] at hpblt
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hpblt
  have hwsLt : ws.length < 2 ^ 60 := by
    rw [← hwsBytes, length_bytesOf32] at hwblt
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hwblt
  refine call_vs hWords (prob, plen >>> 2#64, work, wlen >>> 2#64, ()) rfl
    ⟨ps, ws, bytes cert cb ⋆ F, hmArr, hpsLen.symm, hwsLen.symm, hpsLt, hwsLt,
      fun r ws' mem' hwl' hr01 hm' hok => ?_⟩
  let wb' := bytesOf (t := i32) ws'
  have hwb'Len : wb'.length = wb.length := by
    rw [length_bytesOf32, hwl', ← hwsBytes, length_bytesOf32]
  have hmBytes' : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ F) mem' := by
    rw [array32_eq_bytes work ws' (hwl' ▸ h4w), array32_eq_bytes prob ps h4p, hpsBytes] at hm'
    exact sep_swap_b hm'
  exact head_wp_ret rfl (hQ r wb' mem' hwb'Len hr01 hmBytes' fun h1 => ⟨ps, hpsBytes, hok h1⟩)

/-- Contract environment binding all 14 functions of `cc_module`. -/
@[expose] public def ccEnv : Env
  | "cc_init_arrays", [.bits 64, .bits 64, .bits 64], [] => initArraysSpec
  | "cc_push_use", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => pushUseSpec
  | "cc_build_uses", [.bits 64, .bits 64, .bits 64], [] => buildUsesSpec
  | "cc_find", [.bits 64, .bits 64, .bits 64], [.bits 64] => findSpec
  | "cc_merge", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergeSpec
  | "cc_sig_unlink", [.bits 64, .bits 64, .bits 64, .bits 64], [] => sigUnlinkSpec
  | "cc_sig_probe",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sigProbeSpec
  | "cc_drain_wl", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => drainWlSpec
  | "cc_check_nodes", [.bits 64, .bits 64], [.bits 64] => checkNodesSpec
  | "cc_check_pairs", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkPairsSpec
  | "cc_run_closure", [.bits 64, .bits 64, .bits 64, .bits 64], [] => runClosureSpec
  | "cc_check_queries", [.bits 64, .bits 64, .bits 64], [.bits 64] => checkQueriesSpec
  | "cc_solve_words", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => solveWordsSpec
  | "cc_solve_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => solveBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem cc_module_acyclic : cc_module.checkAcyclic = true := rfl

/-- Every function of `cc_module` is well formed and satisfies its contract. -/
public theorem ccModule_ok : ModuleOk ccEnv cc_module := by
  refine Module.moduleOk_of_checkAcyclic cc_module_acyclic (fun fn hfn => ?_) (fun fn hfn => ?_)
  · simp only [cc_module, cc_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact cc_init_arrays_wf
    · exact cc_push_use_wf
    · exact cc_build_uses_wf
    · exact cc_find_wf
    · exact cc_merge_wf
    · exact cc_sig_unlink_wf
    · exact cc_sig_probe_wf
    · exact cc_drain_wl_wf
    · exact cc_check_nodes_wf
    · exact cc_check_pairs_wf
    · exact cc_run_closure_wf
    · exact cc_check_queries_wf
    · exact cc_solve_words_wf
    · exact cc_solve_bytes_wf
  · simp only [cc_module, cc_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact cc_init_arrays_wp ccEnv
    · exact cc_push_use_wp ccEnv
    · exact cc_build_uses_wp ccEnv (fun _ _ _ _ h => h)
    · exact cc_find_wp ccEnv
    · exact cc_merge_wp ccEnv (fun _ _ _ _ h => h)
    · exact cc_sig_unlink_wp ccEnv
    · exact cc_sig_probe_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_drain_wl_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_check_nodes_wp ccEnv
    · exact cc_check_pairs_wp ccEnv
    · exact cc_run_closure_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_check_queries_wp ccEnv (fun _ _ _ _ h => h)
    · exact cc_solve_words_wp ccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact cc_solve_bytes_wp ccEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.CC
