/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Congruence Gate Re-Evaluation XOR-Gate WP (`EvalGateTag1`)

Proves `ev_tag1_wp` for V2 `evTag1Expr` (XOR gate literal substitution, value/parity folding,
LHS rewrite, optional `kissat_sort_u32`, adjacent pair cancellation, unit/equiv folding, and
in-place scratch rewrite + padding), plus `EvCoreOkGarb` and `ev_finish_garb_wp` for the
deferred garbage-flag write in `evFinishExpr`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Pure Arithmetic, List, Address & Head-Step Micro-Helpers -/

private theorem t1_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem t1_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem t1_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem t1_sub_eq_succ {n k : Nat} (h : k < n) : n - k = (n - (k + 1)) + 1 :=
  (Nat.succ_sub_succ n k).symm.trans (Nat.sub_add_comm (m := 1) (Nat.succ_le_of_lt h))
private theorem t1_sub_eq_add2 {n k : Nat} (h : k + 1 < n) : n - k = (n - (k + 2)) + 2 :=
  (t1_sub_eq_succ (Nat.lt_trans (Nat.lt_succ_self k) h)).trans (congrArg (· + 1) (t1_sub_eq_succ h))
private theorem t1_add1_lt_of_add2_le {a b c : Nat} (h : a + 2 + b ≤ c) : a + 1 < c :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + 1)) (Nat.le_add_right _ _)) h
private theorem t1_add2_k_lt {g k n c : Nat} (hk : k < n) (hn : g + 2 + n ≤ c) : g + 2 + k < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (g + 2)) hn
private theorem t1_add2_ne_g01 {g k : Nat} : g ≠ g + 2 + k ∧ g + 1 ≠ g + 2 + k :=
  ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    (Nat.le_add_right _ _)),
   Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (g + 1)) (Nat.le_add_right _ _))⟩

private theorem t1_disj_ne_g01 {g s idx : Nat} (h : idx < g ∨ g + 2 + s ≤ idx) :
    g ≠ idx ∧ g + 1 ≠ idx := by
  rcases h with h1 | h2
  · exact ⟨Nat.ne_of_gt h1, Nat.ne_of_gt (Nat.lt_trans h1 (Nat.lt_succ_self g))⟩
  · exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ _)) h2),
      Nat.ne_of_lt (t1_add1_lt_of_add2_le h2)⟩

private theorem t1_disj_step {g j idx : Nat} (h : idx < g + 2 ∨ g + 2 + (j + 1) ≤ idx) :
    g + 2 + j ≠ idx ∧ (idx < g + 2 ∨ g + 2 + j ≤ idx) := by
  rcases h with h1 | h2
  · exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)), Or.inl h1⟩
  · exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2), Or.inr (Nat.le_of_succ_le h2)⟩

private theorem t1_bv32_succ {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat < n) (hn : n ≤ mv) (hmv : mv < 2 * 2 ^ 28) : (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hx hn))
    (Nat.lt_trans (Nat.succ_lt_succ hmv) (by decide)))

private theorem t1_bv32_add2 {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat + 1 < n) (hn : n ≤ mv) (hmv : mv < 2 * 2 ^ 28) :
    (x + 2#32).toNat = x.toNat + 2 :=
  Common.bv32_off_toNat 2 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hx hn))
    (Nat.lt_trans (Nat.succ_lt_succ hmv) (by decide)))

private theorem t1_ge2_of_ne01 {x : BitVec 32} (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) : 2 ≤ x.toNat := by
  cases hn : x.toNat with
  | zero => exact absurd (BitVec.eq_of_toNat_eq hn) h0
  | succ n => cases n with
    | zero => exact absurd (BitVec.eq_of_toNat_eq hn) h1
    | succ _ => exact Nat.le_add_left 2 _

private theorem t1_ne_ffff_of_lt {x : BitVec 32} {cv mv : Nat}
    (h1 : x.toNat < 2 * cv) (h2 : cv ≤ mv) (h3 : mv < 2 * 2 ^ 28) : x ≠ 0xFFFFFFFF#32 := by
  intro h; subst h
  exact absurd (Nat.lt_of_lt_of_le h1
    (Nat.mul_le_mul_left 2 (Nat.le_trans h2 (Nat.le_of_lt h3)))) (by decide)

private theorem t1_take_set_eq {α : Type _} {xs : List α} {n : Nat} {v : α}
    (hn : n < xs.length) : (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  induction xs generalizing n with
  | nil => cases hn
  | cons x _ ih =>
    cases n with
    | zero => rfl
    | succ _ =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih (Nat.lt_of_succ_lt_succ hn))

private theorem t1_take_one_eq {α : Type _} (xs : List α) (h : 0 < xs.length) :
    xs.take 1 = [xs[0]'h] := by cases xs with | nil => cases h | cons _ _ => rfl

private theorem t1_take_eq_drop_take {α : Type _} {xs ys : List α} {off n : Nat}
    (hxs : n ≤ xs.length) (hys : off + n ≤ ys.length) (heq : ∀ k < n, xs[k]? = ys[off + k]?) :
    xs.take n = (ys.drop off).take n := by
  have hlx : (xs.take n).length = n := List.length_take_of_le hxs
  have hly : ((ys.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left ((Nat.le_sub_iff_add_le (Nat.le_trans (Nat.le_add_right off n) hys)).mpr
      (Nat.add_comm off n ▸ hys))
  refine List.ext_getElem (hlx.trans hly.symm) fun k hk1 _ => ?_
  have hk : k < n := hlx ▸ hk1
  have h := heq k hk
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hxs),
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hys)] at h
  rw [List.getElem_take, List.getElem_take, List.getElem_drop]; exact Option.some.inj h

private theorem t1_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl
private theorem t1_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [Common.bv32_setWidth64_toNat, show i8.bytes = 1 from rfl, Nat.one_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem t1_addr_g (base g : BitVec 64) :
    base + g * 4#64 = base + BitVec.ofNat 64 (i32.bytes * g.toNat) := by
  congr 1; exact (Common.bv64_mul4_eq g).symm
private theorem t1_addr_g1 (base g : BitVec 64) :
    base + (g + 1#64) * 4#64 = base + BitVec.ofNat 64 (i32.bytes * (g.toNat + 1)) := by
  congr 1; change (g + 1#64) * 4#64 = BitVec.ofNat 64 (4 * (g.toNat + 1))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.mul_comm]; rfl
private theorem t1_addr_g2k (base g : BitVec 64) (k : BitVec 32) :
    base + (g + 2#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (g.toNat + 2 + k.toNat)) := by
  congr 1; change (g + 2#64 + k.setWidth 64) * 4#64 = BitVec.ofNat 64 (4 * (g.toNat + 2 + k.toNat))
  have hk : BitVec.ofNat 64 k.toNat = k.setWidth 64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide))])
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, hk,
    BitVec.mul_comm]; rfl

private theorem t1_sep2_in {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (B ⋆ (A ⋆ R)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem t1_sep2_out {A B R : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := by rw [sep_comm A B, sep_assoc]; exact h
private theorem t1_sep_mid2_in {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ R) m) :
    (B ⋆ (A ⋆ (C ⋆ R))) m := by rw [sep_assoc (A ⋆ B) C R] at h; exact t1_sep2_in h
private theorem t1_sep_mid2_out {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ R))) m) : (A ⋆ B ⋆ C ⋆ R) m := by
  rw [sep_assoc (A ⋆ B) C R]; exact t1_sep2_out h

section HeadHelpers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem t1_evLd32_wp {A R : Mem 64 → Prop} {p : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (A ⋆ array (t := i32) p xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (evLd32 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (t1_addr_u32 p idx) hlt (t1_sep2_in hm) hk

private theorem t1_evLd32_mid_wp {A C R : Mem 64 → Prop} {p : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (A ⋆ array (t := i32) p xs ⋆ C ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (evLd32 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (t1_addr_u32 p idx) hlt (t1_sep_mid2_in hm) hk

private theorem t1_evLdK32_0_wp {A R : Mem 64 → Prop} {p : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]}
    (hlt : 0 < xs.length) (hm : (A ⋆ array (t := i32) p xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[0]'hlt)) m) : wp Γ Q X (evLdK32 p 0 k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) rfl hlt (t1_sep2_in hm) hk

private theorem t1_evLd8_wp {A R : Mem 64 → Prop} {p : BitVec 64} {xs : List (BitVec 8)}
    {idx : BitVec 32} {k : Val i8 → Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (A ⋆ array (t := i8) p xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) : wp Γ Q X (evLd8 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (t1_addr_u8 p idx) hlt (t1_sep2_in hm) hk

private theorem t1_g2k_addr_wp {p g : BitVec 64} {idx : BitVec 32}
    {k : Val i64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (p + BitVec.ofNat 64 (i32.bytes * (g.toNat + 2 + idx.toNat)))) m) :
    wp Γ Q X (evL2 (.add i64) (.var g) (.imm 2) fun v1 =>
      .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun v2 =>
      evL2 (.add i64) (.var v1) (.var v2.1) fun v3 =>
      evL2 (.mul i64) (.var v3) (.imm 4) fun v4 =>
      evL2 (.add i64) (.var p) (.var v4) fun v5 => k v5) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| (t1_addr_g2k p g idx).symm ▸ hk

private theorem t1_jnz_ult32 {a b : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : a.toNat < b.toNat → wp Γ Q X e₁ m) (hf : ¬ a.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evCmp32 .ult (.var a) (.var b) fun v => .jnz (.var v) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))

private theorem t1_jnz_eq32_imm {a b : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : a = b → wp Γ Q X e₁ m) (hf : a ≠ b → wp Γ Q X e₂ m) :
    wp Γ Q X (evCmp32 .eq (.var a) (.imm b) fun v => .jnz (.var v) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))

private theorem t1_jnz_eq32_var {a b : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : a = b → wp Γ Q X e₁ m) (hf : a ≠ b → wp Γ Q X e₂ m) :
    wp Γ Q X (evCmp32 .eq (.var a) (.var b) fun v => .jnz (.var v) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))

private theorem t1_sgn0_ne_jnz {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : x.signExtend 32 ≠ 0#32 → wp Γ Q X e₁ m) (hf : x.signExtend 32 = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (evSgn0 .ne x fun v => .jnz (.var v) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))

private theorem t1_sgn0_sgt_jnz {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (ht : (0#32 : BitVec 32).slt (x.signExtend 32) = true → wp Γ Q X e₁ m)
    (hf : (0#32 : BitVec 32).slt (x.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (evSgn0 .sgt x fun v => .jnz (.var v) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl ht hf

private theorem t1_ld_incons_wp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : EvHeap h hp vs R m) (hk : wp Γ Q X (k h.inconsistent) m) :
    wp Γ Q X (evL2 (.add i64) (.var hp) (.imm 1024) fun v => .load i64 (.var v) k) m := by
  have hm' : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [sep_assoc] at hm
  have hbl := FullHdr.toBytes_length h
  have hsp := LeanQbe.T.FC.bytes_slice hp h.toBytes 1024 8 (hbl.symm ▸ by decide)
    (hbl.symm ▸ by decide)
  rw [FullHdr.slice_inconsistent h] at hsp; rw [hsp, sep_assoc] at hm'
  exact head_wp_add rfl rfl <| wp_load_of (loadVal_cell64 hm') hk

private theorem t1_call_tail_wp {r : BitVec 64} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val Cont [i64]} (h2 : r = 2#64 → Q (2#64, ()) m)
    (hk : ∀ chg', (chg' = true ∨ chg' = chgVal.val) → wp Γ Q X (k chg') m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 2, ()))⟩ fun v2 =>
      .jnz (.var v2.1) (.ret (.imm 2, ())) (
        .group (sig := [[.bool]]) (fun _ => .cons (fun p => k p.1) .nil) fun J =>
          .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, (.imm 1, ()))⟩ fun v1 =>
          .jnz (.var v1.1) (.jump J.1 (.imm true, ())) (.jump J.1 (chgVal, ())))) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => head_wp_ret rfl (h2 (beq_iff_eq.mp h)))
    (fun _ => wp_join_same (fun p => p.1 = true ∨ p.1 = chgVal.val)
      (fun _ p hp => hk p.1 hp)
      (fun _ hJ => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_jump rfl rfl (hJ (true, ()) (Or.inl rfl)))
        (fun _ => head_wp_jump rfl rfl (hJ (chgVal.val, ()) (Or.inr rfl)))))

end HeadHelpers

/-! ## 2. Pure XOR-Fold, ArrVals & Heap-Carve Lemmas -/

private theorem t1_xor_bit0_flip_decide (fl x : BitVec 32) (hfl : fl = 0#32 ∨ fl = 1#32) :
    decide ((fl ^^^ (x &&& 1#32)) = 1#32) =
      (decide (fl = 1#32) != decide ((x &&& 1#32) = 1#32)) := by
  rcases hfl with rfl | rfl <;> rcases ev_bv32_and1_eq01 x with h | h <;> simp [h]

private theorem t1_xor_eval_bit0_step (α : Nat → Bool) (fl x : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    (evalLitVal α (x &&& ~~~1#32).toNat != decide ((fl ^^^ (x &&& 1#32)) = 1#32)) =
      (evalLitVal α x.toNat != decide (fl = 1#32)) := by
  rw [ev_xor_bit0_eval, t1_xor_bit0_flip_decide fl x hfl]
  cases evalLitVal α x.toNat <;> cases decide (fl = 1#32) <;>
    cases decide ((x &&& 1#32) = 1#32) <;> rfl

private theorem t1_xor_eval_flip_lhs (α : Nat → Bool) (lhs fl : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    evalLitVal α (lhs ^^^ fl).toNat = (evalLitVal α lhs.toNat != decide (fl = 1#32)) := by
  rcases hfl with rfl | rfl
  · simp
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]; simp

private theorem t1_xor_take_set_append (α : Nat → Bool) {xs : List (BitVec 32)} {n : Nat}
    {v : BitVec 32} (hn : n < xs.length) :
    xorEvalList α (((xs.set n v).take (n + 1)).map BitVec.toNat) =
      (xorEvalList α ((xs.take n).map BitVec.toNat) != evalLitVal α v.toNat) := by
  rw [t1_take_set_eq hn, List.map_append, List.map_cons, List.map_nil, xorEvalList_append,
    xorEvalList_cons, xorEvalList_nil, Bool.bne_false]

private theorem t1_xor_dedup_keep (α : Nat → Bool) {tmpd tmps : List (BitVec 32)}
    {ua si na : Nat} (hua : ua < tmpd.length) (hsi : si < na) (hna : na ≤ tmps.length)
    (heval : xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop si).take (na - si)).map BitVec.toNat))) :
    xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α (((tmpd.set ua (tmps[si]'(Nat.lt_of_lt_of_le hsi hna))).take (ua + 1)).map
          BitVec.toNat) !=
        xorEvalList α (((tmps.drop (si + 1)).take (na - (si + 1))).map BitVec.toNat)) := by
  have hsi_l : si < tmps.length := Nat.lt_of_lt_of_le hsi hna
  rw [t1_xor_take_set_append α hua]
  have hdrop : (tmps.drop si).take (na - si) =
      tmps[si]'hsi_l :: (tmps.drop (si + 1)).take (na - (si + 1)) := by
    rw [t1_sub_eq_succ hsi, List.drop_eq_getElem_cons hsi_l, List.take_succ_cons]
  rw [heval, hdrop, List.map_cons, xorEvalList_cons]
  cases xorEvalList α ((tmpd.take ua).map BitVec.toNat) <;>
    cases evalLitVal α (tmps[si]'hsi_l).toNat <;>
    cases xorEvalList α (((tmps.drop (si + 1)).take (na - (si + 1))).map BitVec.toNat) <;> rfl

private theorem t1_xor_dedup_cancel (α : Nat → Bool) {tmpd tmps : List (BitVec 32)}
    {ua si na : Nat} (hsi1 : si + 1 < na) (hna : na ≤ tmps.length)
    (heq : tmps[si]'(Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self si) hsi1) hna) =
      tmps[si + 1]'(Nat.lt_of_lt_of_le hsi1 hna))
    (heval : xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop si).take (na - si)).map BitVec.toNat))) :
    xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop (si + 2)).take (na - (si + 2))).map BitVec.toNat)) := by
  have hsi1_l : si + 1 < tmps.length := Nat.lt_of_lt_of_le hsi1 hna
  have hsi_l : si < tmps.length := Nat.lt_trans (Nat.lt_succ_self si) hsi1_l
  have hdrop : (tmps.drop si).take (na - si) =
      tmps[si]'hsi_l :: tmps[si]'hsi_l :: (tmps.drop (si + 2)).take (na - (si + 2)) := by
    rw [t1_sub_eq_add2 hsi1, List.drop_eq_getElem_cons hsi_l, List.take_succ_cons,
      List.drop_eq_getElem_cons hsi1_l, List.take_succ_cons, heq]
  rw [heval, hdrop, List.map_cons, List.map_cons, xorEvalList_dedup_adj]

private theorem t1_il_step_eval (α : Nat → Bool) {lhs fl r : BitVec 32} {ts rs : List Nat}
    (hfl : fl = 0#32 ∨ fl = 1#32)
    (hev : evalLitVal α lhs.toNat =
      ((xorEvalList α ts != (evalLitVal α r.toNat != xorEvalList α rs)) != decide (fl = 1#32))) :
    evalLitVal α lhs.toNat =
      (((xorEvalList α ts != evalLitVal α (r &&& ~~~1#32).toNat) != xorEvalList α rs) !=
        decide ((fl ^^^ (r &&& 1#32)) = 1#32)) := by
  have h1 : ∀ a b c d : Bool, ((a != (c != b)) != d) = ((a != b) != (c != d)) := by decide
  have h2 : ∀ a b c d : Bool, (((a != c) != b) != d) = ((a != b) != (c != d)) := by decide
  rw [hev, h1, h2, t1_xor_eval_bit0_step α fl r hfl]

private theorem t1_vals_ne0_eval {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {l : BitVec 32} (hl : l.toNat < 2 * cv)
    (hlen : l.toNat < vals.length) (hne : BitVec.signExtend 32 (vals[l.toNat]'hlen) ≠ 0#32) :
    (BitVec.slt 0#32 (BitVec.signExtend 32 (vals[l.toNat]'hlen)) = true →
      ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l.toNat = true) ∧
    (BitVec.slt 0#32 (BitVec.signExtend 32 (vals[l.toNat]'hlen)) = false →
      ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l.toNat = false) := by
  have hget : vals[l.toNat]?.getD 0#8 = vals[l.toNat]'hlen := by
    rw [List.getElem?_eq_getElem hlen]; rfl
  rcases hvs.domain l.toNat hl with h0 | h1 | hff
  · rw [hget] at h0; exact absurd (by rw [h0]; decide) hne
  · rw [hget] at h1
    exact ⟨fun _ => (ev_bv8_dom_eval hvs hl (hget.trans h1)).1 rfl,
      fun hle => by rw [h1] at hle; exact absurd hle (by decide)⟩
  · rw [hget] at hff
    exact ⟨fun hgt => by rw [hff] at hgt; exact absurd hgt (by decide),
      fun _ => (ev_bv8_dom_eval hvs hl (hget.trans hff)).2 rfl⟩

private theorem t1_arrVals_set_idem (vs : ArrVals) (a : ArrayFieldTag)
    (v1 v2 : List (Val a.elemTy)) : (vs.set a v1).set a v2 = vs.set a v2 :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h; rw [ArrVals.get_set_self, ArrVals.get_set_self]
    · rw [ArrVals.get_set_ne _ h, ArrVals.get_set_ne _ h, ArrVals.get_set_ne _ h]

private theorem t1_arrVals_set_get (vs : ArrVals) (a : ArrayFieldTag) :
    vs.set a (vs.get a) = vs :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h; exact ArrVals.get_set_self vs b (vs.get b)
    · exact ArrVals.get_set_ne vs h (vs.get a)

private theorem t1_arrVals_set_comm (vs : ArrVals) {a b : ArrayFieldTag} (hab : a ≠ b)
    (va : List (Val a.elemTy)) (vb : List (Val b.elemTy)) :
    (vs.set a va).set b vb = (vs.set b vb).set a va :=
  ArrVals.ext fun c => by
    by_cases h1 : c = a
    · subst h1; rw [ArrVals.get_set_ne _ hab, ArrVals.get_set_self, ArrVals.get_set_self]
    · by_cases h2 : c = b
      · subst h2; rw [ArrVals.get_set_self, ArrVals.get_set_ne _ h1, ArrVals.get_set_self]
      · rw [ArrVals.get_set_ne _ h2, ArrVals.get_set_ne _ h1,
          ArrVals.get_set_ne _ h1, ArrVals.get_set_ne _ h2]

private theorem t1_get_set_scr_self (vs : ArrVals) (s : List (BitVec 32)) :
    (vs.set .scratch_buf s).get .scratch_buf = s := ArrVals.get_set_self vs .scratch_buf s
private theorem t1_get_set_scr_ne (vs : ArrVals) {c : ArrayFieldTag} (hc : c ≠ .scratch_buf)
    (s : List (BitVec 32)) : (vs.set .scratch_buf s).get c = vs.get c := ArrVals.get_set_ne vs hc s
private theorem t1_arrVals_set_scr_idem (vs : ArrVals) (s1 s2 : List (BitVec 32)) :
    (vs.set .scratch_buf s1).set .scratch_buf s2 = vs.set .scratch_buf s2 :=
  t1_arrVals_set_idem vs .scratch_buf s1 s2
private theorem t1_arrVals_set_scr_self (vs : ArrVals) (s : List (BitVec 32)) :
    (vs.set .scratch_buf s).set .scratch_buf vs.scratch_buf = vs :=
  (t1_arrVals_set_idem vs .scratch_buf s vs.scratch_buf).trans (t1_arrVals_set_get vs .scratch_buf)
private theorem t1_arrVals_set_tmp_scr_comm (vs : ArrVals) (t s : List (BitVec 32)) :
    (vs.set .tmp_lits t).set .scratch_buf s = (vs.set .scratch_buf s).set .tmp_lits t :=
  t1_arrVals_set_comm vs (a := .tmp_lits) (b := .scratch_buf) (by decide) t s

private theorem t1_core_of_scr_eq {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs1 vs2 : ArrVals} (hc : CongDenseCore F0 F_cur h vs1)
    (heq : ∀ c, c ≠ .scratch_buf → vs2 c = vs1 c) : CongDenseCore F0 F_cur h vs2 :=
  cg_congDenseCore_congr hc rfl rfl rfl rfl rfl rfl hc.cur_level_zero rfl rfl
    hc.witness.inconsistent_sound
    (heq .values (by decide)) (heq .level (by decide)) (heq .reason (by decide))
    (heq .trail (by decide)) (heq .trail_pos (by decide)) (heq .frame_trail (by decide))
    (heq .arena (by decide)) (heq .watch_vec (by decide)) (heq .watch_stk (by decide))

private theorem t1_overlay_scr_comm {arrs : List ArrayFieldTag} (vs_sub vs : ArrVals)
    (s1 s2 : List (BitVec 32)) :
    (∀ (_ : .scratch_buf ∉ arrs),
      cgOverlay arrs vs_sub (vs.set .scratch_buf s2) =
        (cgOverlay arrs vs_sub vs).set .scratch_buf s2) ∧
    (∀ (_ : .scratch_buf ∈ arrs),
      cgOverlay arrs (vs_sub.set .scratch_buf s1) (vs.set .scratch_buf s2) =
        (cgOverlay arrs vs_sub vs).set .scratch_buf s1) := by
  refine ⟨fun hnm => ArrVals.ext fun a => ?_, fun hm0 => ArrVals.ext fun a => ?_⟩
  · by_cases ha : a = .scratch_buf
    · subst ha; change (cgOverlay arrs vs_sub _).get .scratch_buf = _
      rw [cgOverlay_not_mem hnm, t1_get_set_scr_self, t1_get_set_scr_self]
    · change (cgOverlay arrs vs_sub _).get a = _; rw [t1_get_set_scr_ne _ ha]
      by_cases hm : a ∈ arrs
      · rw [cgOverlay_mem hm, cgOverlay_mem hm]
      · rw [cgOverlay_not_mem hm, cgOverlay_not_mem hm, t1_get_set_scr_ne _ ha]
  · by_cases ha : a = .scratch_buf
    · subst ha; change (cgOverlay arrs _ _).get .scratch_buf = _
      rw [cgOverlay_mem hm0, t1_get_set_scr_self, t1_get_set_scr_self]
    · change (cgOverlay arrs _ _).get a = _; rw [t1_get_set_scr_ne _ ha]
      by_cases hm : a ∈ arrs
      · rw [cgOverlay_mem hm, cgOverlay_mem hm, t1_get_set_scr_ne _ ha]
      · rw [cgOverlay_not_mem hm, cgOverlay_not_mem hm, t1_get_set_scr_ne _ ha]

private theorem t1_set_single_heap {a : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {v : List (Val a.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs)
    (hm : (Eq (h.At hp) ⋆ array (t := a.elemTy) (a.ptr h) v ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set a v) R m :=
  ev_set_single_heap ha rfl (by rw [arrAtom_eq_array, ArrVals.get_set_self vs a v]; exact hm)

private theorem t1_carve_pair {a b : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs) (hb : b ∈ congEvalGateArrs) (hne : a ≠ b)
    (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := a.elemTy) (a.ptr h) (vs.get a) ⋆
      array (t := b.elemTy) (b.ptr h) (vs.get b) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [a, b])) vs ⋆ R)) m := by
  have hsub : [a, b] ⊆ congEvalGateArrs := fun _ hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rcases List.mem_singleton.mp hx with rfl; exact hb
  dsimp only [EvHeap] at hm
  rw [ArrSet.carve [a, b] hsub congEvalGateArrs_nodup (by simp [hne]),
    ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom_eq_array, arrAtom_eq_array] at hm
  rw [sep_assoc, sep_assoc] at hm ⊢; rwa [sep_assoc] at hm

private theorem t1_pack_pair {a b : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {v : List (Val a.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs) (hb : b ∈ congEvalGateArrs) (hne : a ≠ b)
    (hm : (Eq (h.At hp) ⋆ array (t := a.elemTy) (a.ptr h) v ⋆
      array (t := b.elemTy) (b.ptr h) (vs.get b) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [a, b])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set a v) R m := by
  have hsub : [a, b] ⊆ congEvalGateArrs := fun _ hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rcases List.mem_singleton.mp hx with rfl; exact hb
  have hrem : ArrSet h (congEvalGateArrs.filter (· ∉ [a, b])) vs =
      ArrSet h (congEvalGateArrs.filter (· ∉ [a, b])) (vs.set a v) :=
    ArrSet.congr_vals fun c hc => by
      have hna : c ≠ a := fun hca => by
        subst hca; exact (of_decide_eq_true (List.mem_filter.mp hc).2) (List.mem_cons_self ..)
      exact (ArrVals.get_set_ne vs hna v).symm
  dsimp only [EvHeap]
  rw [ArrSet.carve [a, b] hsub congEvalGateArrs_nodup (by simp [hne]),
    ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom_eq_array, arrAtom_eq_array,
    ArrVals.get_set_self, ArrVals.get_set_ne vs hne.symm v, ← hrem]
  rw [sep_assoc, sep_assoc] at hm ⊢; rwa [sep_assoc]

/-! ## 3. Deferred-Garbage Invariant (`EvCoreOkGarb`) & Sub-Block Wrappers -/

/-- `EvCoreOk` holds once gate `g_n`'s meta word `scr[g_n + 1]` has `congGarbFlag` OR-ed in.
Used after V2 XOR-gate rewrites `scr[g_n] := lhs ^ flip` before deciding whether the gate
reduces to a unit/equiv (`nh = false`, marked garbage in `evFinishExpr`) or rewrites its
arguments (`nh = true`, restoring full `EvCoreOk`). -/
public def EvCoreOkGarb (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0
    (vs.set .scratch_buf
      (vs.scratch_buf.set (g_n + 1)
        ((vs.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)))

public theorem evCoreOkGarb_of_evCoreOk {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) :
    EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs := by
  obtain ⟨_, mword, _, hg⟩ := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  unfold EvCoreOkGarb; rw [hg.2.1, Option.getD_some]; exact evCoreOk_set_garb hok hg.2.1

public theorem evCoreOkGarb_cfg {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) : h0.CfgEq h := by
  unfold EvCoreOkGarb at hok; exact hok.1.hdr.cfg

section GarbHelpers
variable {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
  {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
  {h0 h : FullHdr} {vs0 vs : ArrVals}

private theorem t1_garb_scr_len
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) : vs.scratch_buf.length = h.scratch_cap.toNat := by
  have h1 := hok.1.arr_lens .scratch_buf (by decide)
  change (vs.scratch_buf.set (g_n + 1) _).length = h.scratch_cap.toNat at h1; simpa using h1

private theorem t1_congGarbFlag_fields (m : BitVec 32) :
    ((m ||| congGarbFlag) >>> 28 = m >>> 28) ∧
    ((m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32) ∧
    congGateArity (m ||| congGarbFlag) = congGateArity m ∧
    congGateStride (m ||| congGarbFlag) = congGateStride m ∧
    ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
  have h28 : (m ||| congGarbFlag) >>> 28 = m >>> 28 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, congGarbFlag, Nat.shiftRight_or_distrib]
    change m.toNat >>> 28 ||| 0 = m.toNat >>> 28; simp)
  have hmask : ∀ k : BitVec 32, (congGarbFlag &&& k) = 0#32 → (m ||| congGarbFlag) &&& k = m &&& k
    := fun k hk => by rw [BitVec.and_or_distrib_right, hk, BitVec.or_zero]
  have h27 := hmask 0x08000000#32 (by decide)
  have har : congGateArity (m ||| congGarbFlag) = congGateArity m := by
    unfold congGateArity; rw [h28, hmask 0x03FFFFFF#32 (by decide), hmask 0xFF#32 (by decide)]
  have hst : congGateStride (m ||| congGarbFlag) = congGateStride m := by
    unfold congGateStride; rw [h27, har]
  have hnz : ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := fun h0 => by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& congGarbFlag) = 0x04000000#32 from by decide] at h0
    have := congrArg (fun v : BitVec 32 => v.getLsbD 26) h0; simp at this
  exact ⟨h28, h27, har, hst, hnz⟩

private theorem evCoreOkGarb_of_set_lhs {mword lhs1 : BitVec 32}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hs1 : vs.scratch_buf[g_n + 1]? = some mword) (hlhs1 : lhs1.toNat < 2 * h0.cur_vars.toNat) :
    EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set g_n lhs1)) := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨_, m', eff_a, hg⟩ := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases Option.some.inj (hg.2.1.symm.trans hs1) with rfl
  have hf := t1_congGarbFlag_fields m'
  have hgn1_lt : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp hs1).1
  have hgn_lt : g_n < vs.scratch_buf.length := Nat.lt_trans (Nat.lt_succ_self g_n) hgn1_lt
  have hne01 : g_n ≠ g_n + 1 := Nat.ne_of_lt (Nat.lt_succ_self g_n)
  let s1 := vs.scratch_buf.set g_n lhs1
  have hs1_len : g_n + 1 < s1.length := (List.length_set ..).symm ▸ hgn1_lt
  have hs1_m : s1[g_n + 1]?.getD 0#32 = m' := by
    rw [show s1[g_n + 1]? = vs.scratch_buf[g_n + 1]? from List.getElem?_set_ne hne01,
      hs1, Option.getD_some]
  let scr' := s1.set (g_n + 1) (m' ||| congGarbFlag)
  have hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n :=
    ⟨lhs1, m' ||| congGarbFlag, eff_a,
      by rw [List.getElem?_set_ne hne01.symm, List.getElem?_set_self hgn_lt],
      List.getElem?_set_self hs1_len, hok.1.hdr.cur_vars ▸ hlhs1,
      hf.2.2.2.1.symm ▸ hg.2.2.2.1, hf.2.2.1.symm ▸ hf.2.2.2.1.symm ▸ hg.2.2.2.2.1,
      hf.2.2.1.symm ▸ hg.2.2.2.2.2.1, hf.2.2.1.symm ▸ hg.2.2.2.2.2.2.1,
      hf.2.2.1.symm ▸ hg.2.2.2.2.2.2.2.1,
      by rw [hf.2.1, hf.1, hf.2.2.1]; exact hg.2.2.2.2.2.2.2.2.1,
      fun hlt => by
        rw [hf.2.2.1] at hlt
        rw [List.getElem?_set_ne t1_add2_ne_g01.2, List.getElem?_set_ne t1_add2_ne_g01.1]
        exact hg.2.2.2.2.2.2.2.2.2.1 hlt,
      fun k hk => by
        rw [List.getElem?_set_ne t1_add2_ne_g01.2, List.getElem?_set_ne t1_add2_ne_g01.1]
        exact hg.2.2.2.2.2.2.2.2.2.2.1 k hk,
      fun hng => absurd hng hf.2.2.2.2⟩
  have hrew := evCoreOk_rewrite_g hok (by simp [scr', s1, hlen])
    (fun idx hdis => by
      have hd := t1_disj_ne_g01 hdis
      rw [List.getElem?_set_ne hd.2, List.getElem?_set_ne hd.1])
    (by rw [List.getElem?_set_self hs1_len, Option.getD_some, hs1, Option.getD_some, hf.2.2.2.1])
    (by
      rw [List.getElem?_set_self hs1_len, Option.getD_some, hf.2.2.1]
      have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2; rwa [hs1, Option.getD_some] at h)
    hgat'
  unfold EvCoreOkGarb
  rw [show (vs.set .scratch_buf s1).scratch_buf = s1 from rfl, hs1_m, t1_arrVals_set_scr_idem]
  exact hrew

private theorem evCoreOkGarb_tmp {tmp' : List (BitVec 32)}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) (hlen : tmp'.length = h.max_vars.toNat) :
    EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .tmp_lits tmp') := by
  unfold EvCoreOkGarb at hok ⊢
  rw [show (vs.set .tmp_lits tmp').scratch_buf = vs.scratch_buf from
      ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs (by decide) tmp',
    t1_arrVals_set_tmp_scr_comm]
  exact evCoreOk_tmp hok hlen

private theorem evCoreOk_of_garb_unsat {mword : BitVec 32}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword) (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vs.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vs.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (huns : (cnfOfClauses F_cur).Unsat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs := by
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := t1_garb_scr_len hok
  unfold EvCoreOkGarb at hok; rw [hmw, Option.getD_some] at hok
  obtain ⟨lhs', mw', eff0, hg⟩ := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  have hgn1_lt : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp hmw).1
  have hmw_eq : mw' = mword ||| congGarbFlag := Option.some.inj
    (hg.2.1.symm.trans (List.getElem?_set_self (a := mword ||| congGarbFlag) hgn1_lt))
  subst hmw_eq
  have hf := t1_congGarbFlag_fields mword
  have heff2 : 2 ≤ eff0 := by
    rcases Nat.lt_or_ge eff0 2 with hlt | hge
    · exfalso
      have hs := hg.2.2.2.2.2.2.2.2.2.1 (hf.2.2.1.symm ▸ Nat.lt_of_lt_of_le hlt har_lo)
      change (vs.scratch_buf.set (g_n + 1) _)[g_n + 2 + eff0]? = some 0xFFFFFFFF#32 at hs
      rw [List.getElem?_set_ne t1_add2_ne_g01.2] at hs
      cases eff0 with
      | zero => exact hns0 (by simpa using hs)
      | succ n => cases n with
        | zero => exact hns1 (by simpa using hs)
        | succ _ => exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 _))
    · exact hge
  have hgat' : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len g_n :=
    ⟨lhs', mword, eff0,
      by have h0 := hg.1; change (vs.scratch_buf.set (g_n + 1) _)[g_n]? = _ at h0
         rwa [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self g_n))] at h0,
      hmw, hg.2.2.1, hf.2.2.2.1 ▸ hg.2.2.2.1, hf.2.2.1 ▸ hf.2.2.2.1 ▸ hg.2.2.2.2.1,
      hf.2.2.1 ▸ hg.2.2.2.2.2.1, hf.2.2.1 ▸ hg.2.2.2.2.2.2.1, hf.2.2.1 ▸ hg.2.2.2.2.2.2.2.1,
      by rw [← hf.2.1, ← hf.1, ← hf.2.2.1]; exact hg.2.2.2.2.2.2.2.2.1,
      fun hlt => by
        have hs := hg.2.2.2.2.2.2.2.2.2.1 (hf.2.2.1.symm ▸ hlt)
        change (vs.scratch_buf.set (g_n + 1) _)[g_n + 2 + eff0]? = _ at hs
        rwa [List.getElem?_set_ne t1_add2_ne_g01.2] at hs,
      fun k hk => by
        have hr := hg.2.2.2.2.2.2.2.2.2.2.1 k hk
        change ∃ r, (vs.scratch_buf.set (g_n + 1) _)[g_n + 2 + k]? = _ ∧ _ at hr
        rwa [List.getElem?_set_ne t1_add2_ne_g01.2] at hr,
      fun _ => ⟨heff2, Or.inr (Or.inl ⟨htag, har_lo, har_hi, fun α hα => by
        unfold CNF.Sat at hα; rw [huns α] at hα; exact Bool.noConfusion hα⟩)⟩⟩
  have hrew := evCoreOk_rewrite_g hok hlen
    (fun idx hdis => (List.getElem?_set_ne (t1_disj_ne_g01 hdis).2).symm)
    (by
      rw [hmw, Option.getD_some,
        show ((vs.set .scratch_buf (vs.scratch_buf.set (g_n + 1)
          (mword ||| congGarbFlag))).scratch_buf)[g_n + 1]? = some (mword ||| congGarbFlag) from
          List.getElem?_set_self hgn1_lt, Option.getD_some, hf.2.2.2.1])
    (by
      rw [hmw, Option.getD_some, ← hf.2.2.1]
      have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
      rwa [show ((vs.set .scratch_buf (vs.scratch_buf.set (g_n + 1)
          (mword ||| congGarbFlag))).scratch_buf)[g_n + 1]? = some (mword ||| congGarbFlag) from
          List.getElem?_set_self hgn1_lt, Option.getD_some] at h)
    hgat'
  rwa [t1_arrVals_set_scr_self] at hrew

private theorem t1_ctrlLayout_tail_congr {scr scr' : List (BitVec 32)}
    (hlen : scr'.length = scr.length) (hne : ∀ idx, ctrl_off ≤ idx → scr'[idx]? = scr[idx]?)
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz) :
    CongCtrlLayout h scr' g_len ctrl_off o b t i q ht_off ht_sz :=
  have hq_ge : ∀ x, ctrl_off ≤ q + x := fun x =>
    Nat.le_trans (Nat.le_trans (Nat.le_add_right ctrl_off 12)
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (Nat.le_add_right q x)
  congCtrlLayout_same_tail hlay hlen
    (by rw [hne _ (Nat.le_add_right ctrl_off 5)]
        exact hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun j _ _ => hne _ (Nat.le_add_right ctrl_off j))
    (fun k hk => by
      rw [hne _ (Nat.le_add_right ctrl_off 5)] at hk
      rw [hne _ (Nat.le_add_right ctrl_off 4), hne _ (hq_ge _)]
      exact hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk)

private theorem ev_unit_garb_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp : BitVec 64} {m : Mem 64} {mword lit next_ep : BitVec 32} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword) (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vs.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vs.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evUnitExpr hp lit next_ep chgVal k) m := by
  unfold evUnitExpr
  let scr_g := vs.scratch_buf.set (g_n + 1)
    ((vs.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)
  let vs_g := vs.set .scratch_buf scr_g
  have hok_g : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs_g := hok
  have hun : ∀ c, c ≠ .scratch_buf → vs c = vs_g c := fun c hc => (ArrVals.get_set_ne vs hc _).symm
  have hlen_uf : ArrLensOk h congUnitFoldArrs vs := fun a ha => by
    have hns : a ≠ .scratch_buf := fun he => absurd (he ▸ ha) (by decide)
    rw [hun a hns]; exact hok_g.1.arr_lens a (congUnitFoldArrs_sub_evalGate ha)
  have hrepr_vs : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr := by
    rw [show vs.repr = vs_g.repr from hun .repr (by decide)]; exact hok_g.1.repr_inv
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hUnit
  refine ⟨F0, F_cur, h, vs, _, hlen_uf, t1_core_of_scr_eq hok_g.1.core hun, hrepr_vs,
    Or.inr ⟨hok_g.1.hdr.cur_vars ▸ hlit.1, hlit.2⟩,
    ev_carve_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hm, ?_⟩
  intro r h' vs_uf m' hcfg hlen_uf' hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
    hrepr' _ hr2 hm'
  have hrefs_g : arenaClauseRefs vs_uf.arena h'.arena_len.toNat =
      arenaClauseRefs vs_g.arena h.arena_len.toNat := by
    rw [show vs_g.arena = vs.arena from (hun .arena (by decide)).symm]; exact hrefs'
  have hok_g' := evCoreOk_of_coreState hok_g
    (cg_coreState_of_unitFold hok_g.1 ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
      hlen_uf' hdc' hrefs_g hrepr')
    (cgOverlay_not_mem (a := .lit_mark) (by decide))
    (cgOverlay_not_mem (a := .scratch_buf) (by decide))
  let vs' := cgOverlay congUnitFoldArrs vs_uf vs
  have hscr_eq : vs'.scratch_buf = vs.scratch_buf :=
    cgOverlay_not_mem (a := .scratch_buf) (by decide)
  have hok' : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' := by
    unfold EvCoreOkGarb
    rw [hscr_eq, ← (t1_overlay_scr_comm vs_uf vs [] scr_g).1 (by decide)]; exact hok_g'
  have hm_pack := ev_overlay_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hcfg hm'
  exact t1_call_tail_wp
    (fun hr2_eq =>
      have h2 := hr2 hr2_eq
      hQ2 h' vs' m' (evCoreOk_of_garb_unsat hok' (hscr_eq.symm ▸ hmw) htag har_lo har_hi
        (hscr_eq.symm ▸ hns0) (hscr_eq.symm ▸ hns1) (hdc'.witness.inconsistent_sound h2.1))
        h2.2 hm_pack)
    (fun chg' hch => hk chg' h' vs' m' hch hok' hm_pack)

private theorem ev_equiv_garb_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp : BitVec 64} {m : Mem 64} {mword a b_lit next_ep : BitVec 32} {ctrl64 : BitVec 64}
    {chgVal : Arg Val .bool} {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword) (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vs.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vs.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (ha : a.toNat < 2 * h0.cur_vars.toNat) (hb : b_lit.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b_lit.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evEquivExpr hp ctrl64 a b_lit next_ep chgVal k) m := by
  subst hctrl; unfold evEquivExpr
  let scr_g := vs.scratch_buf.set (g_n + 1)
    ((vs.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)
  let vs_g := vs.set .scratch_buf scr_g
  have hok_g : EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs_g := hok
  have hgat_g := congGateSeqOk_at_of_inSeq hok_g.2.2.2.1 hok_g.2.2.2.2.1
  have hgn1_gl : g_n + 1 < g_len := t1_add1_lt_of_add2_le (congGateAt_end_le hgat_g)
  have hgn2_gl : g_n + 2 < g_len ∧ g_n + 3 < g_len := by
    obtain ⟨_, mg, _, hg⟩ := hgat_g
    have hmg : mg = mword ||| congGarbFlag := Option.some.inj (hg.2.1.symm.trans (by
      change (vs.scratch_buf.set (g_n + 1) _)[g_n + 1]? = _
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hmw).1, hmw, Option.getD_some]))
    subst hmg; have hf := t1_congGarbFlag_fields mword
    have hle4 : g_n + 2 + 2 ≤ g_len := Nat.le_trans
      (Nat.add_le_add_left (Nat.le_trans har_lo (hf.2.2.1 ▸ hf.2.2.2.1 ▸ hg.2.2.2.2.1)) (g_n + 2))
      (hf.2.2.2.1 ▸ hg.2.2.2.1)
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hle4,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (g_n + 3)) hle4⟩
  have hgl_ctrl : g_len ≤ ctrl64.toNat := hok_g.2.2.2.2.2.2.2.1.2.2.2.1
  have hgn1_lt_c : g_n + 1 < ctrl64.toNat := Nat.lt_of_lt_of_le hgn1_gl hgl_ctrl
  have hlay_vs : CongCtrlLayout h vs.scratch_buf g_len ctrl64.toNat o b t i q ht_off ht_sz :=
    t1_ctrlLayout_tail_congr (List.length_set ..).symm
      (fun _ hi => (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hgn1_lt_c hi))).symm)
      hok_g.2.2.2.2.2.2.2.1
  have hsc_len_vs : vs.scratch_buf.length = h.scratch_cap.toNat := t1_garb_scr_len hok
  have hun : ∀ c, c ≠ .scratch_buf → vs c = vs_g c := fun c hc => (ArrVals.get_set_ne vs hc _).symm
  have hlen_ee : ArrLensOk h congEvalEquivArrs vs := fun c hc => by
    by_cases hs : c = .scratch_buf
    · subst hs; exact hsc_len_vs
    · rw [hun c hs]; exact hok_g.1.arr_lens c (congEvalEquivArrs_sub_evalGate hc)
  have hrepr_vs : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr := by
    rw [show vs.repr = vs_g.repr from hun .repr (by decide)]; exact hok_g.1.repr_inv
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEquiv
  refine ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, _, hlen_ee,
    t1_core_of_scr_eq hok_g.1.core hun, hrepr_vs,
    hok_g.1.hdr.cur_vars ▸ ha, hok_g.1.hdr.cur_vars ▸ hb, heqv,
    Or.inr (Or.inr ⟨o, b, t, i, q, hlay_vs⟩),
    ev_carve_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hm, ?_⟩
  intro r h' vs_ee m' hcfg hlen_ee' hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
    hrepr' hq' _ hlay_eq _ hr2 hgu' hm'
  have hle_eq := hlay_eq o b t i q hlay_vs
  have hqo := hlay_vs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoi := hlay_vs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpre_ee : ∀ idx < g_len, vs_ee.scratch_buf[idx]? = vs.scratch_buf[idx]? := fun idx hidx =>
    hle_eq.2.2.2.2.2.2.2.2.2.2.2 idx
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hidx hgl_ctrl) (Nat.le_add_right _ _)))
      (fun h => Nat.not_lt.mpr (Nat.le_trans hgl_ctrl (Nat.le_trans (Nat.le_add_right _ 12)
        (Nat.le_trans hqo h.1))) hidx)
      (fun h => Nat.not_lt.mpr (Nat.le_trans hgl_ctrl (Nat.le_trans (Nat.le_add_right _ 12)
        (Nat.le_trans hqo (Nat.le_trans (Nat.le_add_right q o) (Nat.le_trans hoi h.1))))) hidx)
  have hmw' : vs_ee.scratch_buf[g_n + 1]? = some mword := (hpre_ee (g_n + 1) hgn1_gl).trans hmw
  let scr_ee_g := vs_ee.scratch_buf.set (g_n + 1)
    ((vs_ee.scratch_buf[g_n + 1]?.getD 0#32) ||| congGarbFlag)
  let vs_ee_g := vs_ee.set .scratch_buf scr_ee_g
  have hlen_eeg : ArrLensOk h' congEvalEquivArrs vs_ee_g := fun c hc => by
    by_cases hs : c = .scratch_buf
    · subst hs
      have h1 : vs_ee.scratch_buf.length = h'.scratch_cap.toNat := hlen_ee' .scratch_buf (by decide)
      exact (List.length_set ..).trans h1
    · change (vs_ee_g.get c).length = _; rw [t1_get_set_scr_ne vs_ee hs _]; exact hlen_ee' c hc
  have hcore_eeg : CongDenseCore F0 F_cur h' vs_ee_g :=
    t1_core_of_scr_eq hdc' (fun c hc => ArrVals.get_set_ne vs_ee hc scr_ee_g)
  have hq_g' : CongQueueCtx h' vs_ee_g.scratch_buf g_len ctrl64.toNat ht_off ht_sz := by
    rcases hq' with hz | hcap | ⟨o2, b2, t2, i2, q2, hlay2⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl hcap)
    · exact Or.inr (Or.inr ⟨o2, b2, t2, i2, q2, t1_ctrlLayout_tail_congr (List.length_set ..)
        (fun _ hi => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le hgn1_gl hlay2.2.2.2.1) hi))) hlay2⟩)
  have hgt : ∀ idx, ctrl64.toNat ≤ idx → vs_ee_g.scratch_buf[idx]? = vs_ee.scratch_buf[idx]? :=
    fun _ hi => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hgn1_lt_c hi))
  have hgt0 : ∀ idx, ctrl64.toNat ≤ idx → vs_g.scratch_buf[idx]? = vs.scratch_buf[idx]? :=
    fun _ hi => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hgn1_lt_c hi))
  have hrefs_g : arenaClauseRefs vs_ee_g.arena h'.arena_len.toNat =
      arenaClauseRefs vs_g.arena h.arena_len.toNat := by
    rw [show vs_ee_g.arena = vs_ee.arena from ArrVals.get_set_ne (b := .arena) vs_ee (by decide) _,
      show vs_g.arena = vs.arena from (hun .arena (by decide)).symm]; exact hrefs'
  have hrepr_g : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_ee_g.repr := by
    rw [show vs_ee_g.repr = vs_ee.repr from ArrVals.get_set_ne (b := .repr) vs_ee (by decide) _]
    exact hrepr'
  have hgu_g : vs_ee_g.glue_used[23]? = vs_g.glue_used[23]? := by
    rw [show vs_ee_g.glue_used = vs_ee.glue_used from
        ArrVals.get_set_ne (b := .glue_used) vs_ee (by decide) _,
      show vs_g.glue_used = vs.glue_used from (hun .glue_used (by decide)).symm]; exact hgu'
  have hok_g' := evCoreOk_evalEquiv hok_g
    ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
    hlen_eeg hcore_eeg hrefs_g hrepr_g hq_g'
    ⟨(hgt _ (Nat.le_refl _)).trans hle_eq.1,
     (hgt _ (Nat.le_add_right _ _)).trans hle_eq.2.1,
     (hgt _ (Nat.le_add_right _ _)).trans hle_eq.2.2.1,
     (hgt _ (Nat.le_add_right _ _)).trans hle_eq.2.2.2.1,
     (hgt _ (Nat.le_add_right _ _)).trans
       (hle_eq.2.2.2.2.1.trans (hgt0 _ (Nat.le_add_right _ _)).symm),
     (hgt _ (Nat.le_add_right _ _)).trans hle_eq.2.2.2.2.2.1,
     (hgt _ (Nat.le_add_right _ _)).trans hle_eq.2.2.2.2.2.2.1,
     (hgt _ (Nat.le_add_right _ _)).trans
       (hle_eq.2.2.2.2.2.2.2.1.trans (hgt0 _ (Nat.le_add_right _ _)).symm),
     (hgt _ (Nat.le_add_right _ _)).trans hle_eq.2.2.2.2.2.2.2.2.1,
     (hgt _ (Nat.le_add_right _ _)).trans
       (hle_eq.2.2.2.2.2.2.2.2.2.1.trans (hgt0 _ (Nat.le_add_right _ _)).symm),
     (hgt _ (Nat.le_add_right _ _)).trans
       (hle_eq.2.2.2.2.2.2.2.2.2.2.1.trans (hgt0 _ (Nat.le_add_right _ _)).symm),
     fun idx hn5 hnq hni => by
       by_cases hgn : idx = g_n + 1
       · subst hgn; change scr_ee_g[g_n + 1]? = scr_g[g_n + 1]?
         rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hmw').1,
           List.getElem?_set_self (List.getElem?_eq_some_iff.mp hmw).1, hmw', hmw]
       · change scr_ee_g[idx]? = scr_g[idx]?
         rw [List.getElem?_set_ne (Ne.symm hgn), List.getElem?_set_ne (Ne.symm hgn)]
         exact hle_eq.2.2.2.2.2.2.2.2.2.2.2 idx hn5 hnq hni⟩ hgu_g
  let vs' := cgOverlay congEvalEquivArrs vs_ee vs
  have hscr_vs' : vs'.scratch_buf = vs_ee.scratch_buf :=
    cgOverlay_mem (a := .scratch_buf) (by decide)
  have hok' : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl64.toNat o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' := by
    unfold EvCoreOkGarb
    rw [hscr_vs', ← (t1_overlay_scr_comm vs_ee vs scr_ee_g scr_g).2 (by decide)]; exact hok_g'
  have hm_pack := ev_overlay_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hcfg hm'
  exact t1_call_tail_wp
    (fun hr2_eq =>
      have h2 := hr2 hr2_eq
      hQ2 h' vs' m' (evCoreOk_of_garb_unsat hok' (hscr_vs'.symm ▸ hmw') htag har_lo har_hi
        (by rw [hscr_vs', hpre_ee (g_n + 2) hgn2_gl.1]; exact hns0)
        (by rw [hscr_vs', hpre_ee (g_n + 3) hgn2_gl.2]; exact hns1)
        (hdc'.witness.inconsistent_sound h2.1)) h2.2 hm_pack)
    (fun chg' hch => hk chg' h' vs' m' hch hok' hm_pack)

end GarbHelpers

/-- WP proof for `evFinishExpr` with `keep = false` starting from `EvCoreOkGarb`:
setting `congGarbFlag` in `scr[g + 1]` directly discharges `EvCoreOkGarb` into full `EvCoreOk`. -/
public theorem ev_finish_garb_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {is_rehash ite_rw_and chg : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hgn : g.toNat = g_n)
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hm : EvHeap h hp vs R m)
    (hQ : ∀ (r : BitVec 64) h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evFinishExpr hp g h.scratch_buf h.tmp_lits lhs is_rehash ite_rw_and chg false)
      m := by
  subst hgn; unfold evFinishExpr
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat := t1_garb_scr_len hok
  unfold EvCoreOkGarb at hok
  have hidx_lt : g.toNat + 1 < vs.scratch_buf.length :=
    Nat.lt_of_lt_of_le
      (t1_add1_lt_of_add2_le (congGateAt_end_le (congGateSeqOk_at_of_inSeq hok.2.2.2.1
        hok.2.2.2.2.1)))
      (hsc_len.symm ▸ Nat.le_trans hok.2.2.2.2.2.2.2.1.2.2.2.1
        (Nat.le_of_lt hok.2.2.2.2.2.2.2.1.2.1))
  let P537 : Tup Val [.bool] → Mem 64 → Prop := fun _ mf => ∃ hf vsf,
    EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hf vs0 vsf ∧ EvHeap hf hp vsf R mf
  refine wp_join_group (ts := [.bool]) P537 (fun _ p mf hex => ?_) ?_
  · rcases hex with ⟨hf, vsf, hokf, hmf⟩
    let p537 := p.1
    refine t1_ld_incons_wp hmf <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun hne => head_wp_ret rfl (hQ 2#64 hf vsf mf hokf (fun _ => trivial)
        (fun _ => cg_unsat_of_inconsistent hokf.1.core.witness (bne_iff_ne.mp hne)) hmf))
      (fun _ => wp_join_same (fun q => q.1 = if p537 then 1#64 else 0#64)
        (fun _ q hq => wp_join_same (fun q4 => q4.1 = 0#64)
          (fun _ q4 hq4 => by
            refine head_wp_or (va := q.1) (vb := q4.1) rfl rfl <|
              head_wp_ret rfl <| hQ _ hf vsf mf hokf (fun _ => trivial) (fun h => absurd ?_ h) hmf
            rw [hq, hq4]; cases p537 <;> decide)
          (fun _ hJ => head_wp_jnz rfl (fun h => Bool.noConfusion h)
            (fun _ => head_wp_jump rfl rfl (hJ (0#64, ()) rfl))))
        (fun _ hJ => head_wp_jnz (vc := p537) rfl
          (fun hp => head_wp_jump rfl rfl (hJ (1#64, ()) (by rw [hp]; rfl)))
          (fun hp => head_wp_jump rfl rfl (hJ (0#64, ()) (by rw [hp]; rfl)))))
  · intro J537 hJ537
    have hm_sc : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m :=
      ev_carve_single_heap (a := .scratch_buf) (by decide) hm
    have hmv_eq : vs.scratch_buf[g.toNat + 1]'hidx_lt = vs.scratch_buf[g.toNat + 1]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    refine head_wp_jnz rfl (fun h => Bool.noConfusion h) fun _ =>
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (t1_addr_g1 h.scratch_buf g) hidx_lt (t1_sep2_in hm_sc)
        <| head_wp_or rfl rfl <|
      wp_store_array (t := i32) (by decide) (t1_addr_g1 h.scratch_buf g) hidx_lt (t1_sep2_in hm_sc)
        fun m_new hm_new => head_wp_jump rfl rfl <| hJ537 (chg, ()) m_new ?_
    let scr' := vs.scratch_buf.set (g.toNat + 1)
      ((vs.scratch_buf[g.toNat + 1]?.getD 0#32) ||| congGarbFlag)
    exact ⟨h, vs.set .scratch_buf scr', hok, t1_set_single_heap (a := .scratch_buf) (by decide)
      (by dsimp only [scr']; rw [← hmv_eq]; exact t1_sep2_out hm_new)⟩

/-! ## 4. Scratch Rewrite + Padding Loop (`t1_write_pad_scr_wp`) -/

section DedupAndPad
variable {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
  {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
  {h0 hi0 : FullHdr} {vs0 vsi : ArrVals}

private theorem t1_write_pad_scr_wp (Γ : Env)
    {hp g : BitVec 64} {m0 : Mem 64} {p16_0 ua lhs1 mword : BitVec 32}
    {J_out : Cont [i32, .bool, .bool]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n)
    (hs0 : vsi.scratch_buf[g_n]? = some lhs1) (hs1 : vsi.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hua_ge2 : 2 ≤ ua.toNat) (hua_le : ua.toNat ≤ p16_0.toNat)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (htmp_lt : ∀ r < ua.toNat, (vsi.tmp_lits[r]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hxor : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
      ((vsi.tmp_lits.take ua.toNat).map BitVec.toNat))
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi)
    (hm0 : EvHeap hi0 hp vsi R m0)
    (hJ : ∀ s' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hi0 vs0 (vsi.set .scratch_buf s') →
      EvHeap hi0 hp (vsi.set .scratch_buf s') R m' → J_out (ua, true, false, ()) m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun J857 => .cons (fun p857 =>
      evCmp32 .ult (.var p857.1) (.var ua) fun v957 => .jnz (.var v957) (
      evL2 (.add i64) (.var g) (.imm 2) fun v958 =>
      .let_ ⟨.zext 32 64, (.var p857.1, ())⟩ fun v959 =>
      evL2 (.add i64) (.var v958) (.var v959.1) fun v960 =>
      evL2 (.mul i64) (.var v960) (.imm 4) fun v961 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v961) fun v962 =>
      evLd32 hi0.tmp_lits p857.1 fun ld966 =>
      .store (t := i32) (.var ld966) (.var v962) (
      evL2 (.add i32) (.var p857.1) (.imm 1) fun v967 => .jump J857.1 (.var v967, ()) ) ) (
      .group (sig := [[i32]]) (fun J958 => .cons (fun p958 =>
      evCmp32 .ult (.var p958.1) (.var p16_0) fun v1058 => .jnz (.var v1058) (
      evL2 (.add i64) (.var g) (.imm 2) fun v1059 =>
      .let_ ⟨.zext 32 64, (.var p958.1, ())⟩ fun v1060 =>
      evL2 (.add i64) (.var v1059) (.var v1060.1) fun v1061 =>
      evL2 (.mul i64) (.var v1061) (.imm 4) fun v1062 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v1062) fun v1063 =>
      .store (t := i32) (.imm 4294967295) (.var v1063) (
      evL2 (.add i32) (.var p958.1) (.imm 1) fun v1064 => .jump J958.1 (.var v1064, ()) ) ) (
      .jump J_out (.var ua, (.imm true, (.imm false, ()))) ) ) .nil) fun J958 =>
      .jump J958.1 (.var p857.1, ()) ) ) .nil) fun J857 =>
      .jump J857.1 (.imm 0, ())) m0 := by
  subst hg_n
  have hsc_len : vsi.scratch_buf.length = hi0.scratch_cap.toNat := t1_garb_scr_len hok
  unfold EvCoreOkGarb at hok; rw [hs1, Option.getD_some] at hok
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok.1.hdr.cur_vars
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl_len : vsi.tmp_lits.length = hi0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hgn1_lt : g.toNat + 1 < vsi.scratch_buf.length := (List.getElem?_eq_some_iff.mp hs1).1
  obtain ⟨lhs', mw', _, hg⟩ := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  have hmw_eq : mw' = mword ||| congGarbFlag :=
    Option.some.inj (hg.2.1.symm.trans (List.getElem?_set_self hgn1_lt))
  have hl_eq : lhs' = lhs1 := Option.some.inj
    (hg.1.symm.trans ((List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self g.toNat))).trans hs0))
  subst mw' lhs'
  have hf := t1_congGarbFlag_fields mword
  have hbd : g.toNat + 2 + congGateStride mword ≤ g_len := hf.2.2.2.1 ▸ hg.2.2.2.1
  have har_str : congGateArity mword ≤ congGateStride mword :=
    hf.2.2.1 ▸ hf.2.2.2.1 ▸ hg.2.2.2.2.1
  have har_cv : congGateArity mword ≤ hi0.cur_vars.toNat := hf.2.2.1 ▸ hg.2.2.2.2.2.1
  have har_max : congGateArity mword ≤ maxA := hf.2.2.1 ▸ hg.2.2.2.2.2.2.1
  have hgl_cap : g_len ≤ hi0.scratch_cap.toNat :=
    Nat.le_trans hok.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.le_of_lt hok.2.2.2.2.2.2.2.1.2.1)
  have hp16_mv : p16_0.toNat ≤ hi0.max_vars.toNat := hp16.symm ▸ Nat.le_trans har_cv hcv_le
  have hua_mv : ua.toNat ≤ hi0.max_vars.toNat := Nat.le_trans hua_le hp16_mv
  have hg2p_cap : g.toNat + 2 + p16_0.toNat ≤ hi0.scratch_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left (hp16.symm ▸ har_str) (g.toNat + 2))
      (Nat.le_trans hbd hgl_cap)
  have hg2u_cap : g.toNat + 2 + ua.toNat ≤ hi0.scratch_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left hua_le (g.toNat + 2)) hg2p_cap
  have hstr_eq : congGateStride (scr0[g.toNat + 1]?.getD 0#32) = congGateStride mword := by
    have h := hok.2.2.2.2.2.1
    change congGateStride ((vsi.scratch_buf.set (g.toNat + 1) _)[g.toNat + 1]?.getD 0#32) = _ at h
    rw [List.getElem?_set_self hgn1_lt, Option.getD_some, hf.2.2.2.1] at h; exact h.symm
  refine wp_loop_inv (ts := [i32])
    (fun pk mk => pk.1.toNat ≤ ua.toNat ∧ ∃ s : List (BitVec 32),
      s.length = hi0.scratch_cap.toNat ∧
      (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + pk.1.toNat ≤ idx) →
        s[idx]? = vsi.scratch_buf[idx]?) ∧
      (∀ j < pk.1.toNat, s[g.toNat + 2 + j]? = vsi.tmp_lits[j]?) ∧
      (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s ⋆
        array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆ R)) mk)
    (fun pk _ => ua.toNat - pk.1.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#32, ()) m0
      ⟨Nat.zero_le _, vsi.scratch_buf, hsc_len, fun _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        t1_carve_pair (a := .scratch_buf) (b := .tmp_lits) (by decide) (by decide) (by decide) hm0⟩)
    (fun _ pk mk hinv ihk => ?_)
  obtain ⟨s, hs⟩ := hinv.2
  let k := pk.1
  refine t1_jnz_ult32 (a := k) (fun hk_lt => ?_) (fun hnk => ?_)
  · have hk_tl : k.toNat < vsi.tmp_lits.length := htl_len.symm ▸ Nat.lt_of_lt_of_le hk_lt hua_mv
    have hgk_s : g.toNat + 2 + k.toNat < s.length := hs.1.symm ▸ t1_add2_k_lt hk_lt hg2u_cap
    have hk1 := t1_bv32_succ hk_lt hua_mv hmx
    refine t1_g2k_addr_wp <| t1_evLd32_wp hk_tl hs.2.2.2 <|
      wp_store_array (t := i32) (by decide) rfl hgk_s (t1_sep_mid2_in hs.2.2.2) fun m_new hm_new =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihk (k + 1#32, ()) m_new (by dsimp only; rw [hk1]; exact t1_sub_succ_lt hk_lt)
        ⟨hk1.symm ▸ Nat.succ_le_of_lt hk_lt,
          s.set (g.toNat + 2 + k.toNat) (vsi.tmp_lits[k.toNat]'hk_tl),
          (List.length_set ..).trans hs.1,
          (fun idx hidx => by
            rw [hk1] at hidx; obtain ⟨hne, hprev⟩ := t1_disj_step hidx
            rw [List.getElem?_set_ne hne]; exact hs.2.1 idx hprev),
          (fun j hj => by
            rw [hk1] at hj
            by_cases hjk : j = k.toNat
            · subst hjk; rw [List.getElem?_set_self hgk_s, List.getElem?_eq_getElem hk_tl]
            · rw [List.getElem?_set_ne (fun h => hjk (Nat.add_left_cancel h).symm)]
              exact hs.2.2.1 j (t1_lt_of_lt_succ_ne hj hjk)),
          t1_sep_mid2_out hm_new⟩
  · have hk_eq : k.toNat = ua.toNat := t1_eq_of_le_not_lt hinv.1 hnk
    refine wp_loop_inv (ts := [i32])
      (fun pj mj => ua.toNat ≤ pj.1.toNat ∧ pj.1.toNat ≤ p16_0.toNat ∧
        ∃ s' : List (BitVec 32), s'.length = hi0.scratch_cap.toNat ∧
          (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + pj.1.toNat ≤ idx) →
            s'[idx]? = vsi.scratch_buf[idx]?) ∧
          (∀ r < ua.toNat, s'[g.toNat + 2 + r]? = vsi.tmp_lits[r]?) ∧
          (∀ r, ua.toNat ≤ r → r < pj.1.toNat → s'[g.toNat + 2 + r]? = some 0xFFFFFFFF#32) ∧
          (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s' ⋆
            array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆ R)) mj)
      (fun pj _ => p16_0.toNat - pj.1.toNat)
      (fun _ hJ => head_wp_jump rfl rfl <| hJ (k, ()) mk
        ⟨hk_eq ▸ Nat.le_refl _, hk_eq ▸ hua_le, s, hs.1,
          fun idx hidx => hs.2.1 idx (hk_eq ▸ hidx), fun r hr => hs.2.2.1 r (hk_eq.symm ▸ hr),
          fun _ h1 h2 => absurd (hk_eq ▸ h2) (Nat.not_lt.mpr h1), hs.2.2.2⟩)
      (fun _ pj mj hinvj ihj => ?_)
    obtain ⟨s', hs'⟩ := hinvj.2.2
    let j := pj.1
    refine t1_jnz_ult32 (a := j) (fun hj_lt => ?_) (fun hnj => ?_)
    · have hgj_s : g.toNat + 2 + j.toNat < s'.length := hs'.1.symm ▸ t1_add2_k_lt hj_lt hg2p_cap
      have hj1 := t1_bv32_succ hj_lt hp16_mv hmx
      refine t1_g2k_addr_wp <|
        wp_store_array (t := i32) (by decide) rfl hgj_s (t1_sep_mid2_in hs'.2.2.2.2)
          fun m_new hm_new => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihj (j + 1#32, ()) m_new (by dsimp only; rw [hj1]; exact t1_sub_succ_lt hj_lt)
          ⟨hj1.symm ▸ Nat.le_trans hinvj.1 (Nat.le_succ _), hj1.symm ▸ Nat.succ_le_of_lt hj_lt,
            s'.set (g.toNat + 2 + j.toNat) 0xFFFFFFFF#32, (List.length_set ..).trans hs'.1,
            (fun idx hidx => by
              rw [hj1] at hidx; obtain ⟨hne, hprev⟩ := t1_disj_step hidx
              rw [List.getElem?_set_ne hne]; exact hs'.2.1 idx hprev),
            (fun r hr => by
              rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left
                (Nat.lt_of_lt_of_le hr hinvj.1) (g.toNat + 2)))]
              exact hs'.2.2.1 r hr),
            (fun r hr1 hr2 => by
              rw [hj1] at hr2
              by_cases hrj : r = j.toNat
              · subst hrj; exact List.getElem?_set_self hgj_s
              · rw [List.getElem?_set_ne (fun h => hrj (Nat.add_left_cancel h).symm)]
                exact hs'.2.2.2.1 r hr1 (t1_lt_of_lt_succ_ne hr2 hrj)),
            t1_sep_mid2_out hm_new⟩
    · have hj_eq : j.toNat = p16_0.toNat := t1_eq_of_le_not_lt hinvj.2.1 hnj
      have htake_eq : (s'.drop (g.toNat + 2)).take ua.toNat = vsi.tmp_lits.take ua.toNat :=
        (t1_take_eq_drop_take (htl_len.symm ▸ hua_mv) (hs'.1.symm ▸ hg2u_cap)
          (fun r hr => (hs'.2.2.1 r hr).symm)).symm
      have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat s' g_len g.toNat := by
        refine ⟨lhs1, mword, ua.toNat,
          (hs'.2.1 g.toNat (Or.inl (Nat.lt_add_of_pos_right (by decide : 0 < 2)))).trans hs0,
          (hs'.2.1 (g.toNat + 1) (Or.inl (Nat.lt_succ_self (g.toNat + 1)))).trans hs1,
          hg.2.2.1, hbd, har_str, har_cv, har_max, hp16 ▸ hua_le,
          by rw [← hf.2.1, ← hf.1, ← hf.2.2.1]; exact hg.2.2.2.2.2.2.2.2.1,
          (fun hlt => hs'.2.2.2.1 ua.toNat (Nat.le_refl _) (hj_eq.symm ▸ hp16.symm ▸ hlt)),
          (fun r hr => ?_),
          (fun _ => ⟨hua_ge2, Or.inr (Or.inl ⟨htag, har_lo, har_hi, by rwa [htake_eq]⟩)⟩)⟩
        have hr_tl : r < vsi.tmp_lits.length := htl_len.symm ▸ Nat.lt_of_lt_of_le hr hua_mv
        have hr_lt := htmp_lt r hr; rw [List.getElem?_eq_getElem hr_tl, Option.getD_some] at hr_lt
        refine ⟨vsi.tmp_lits[r]'hr_tl, (hs'.2.2.1 r hr).trans (List.getElem?_eq_getElem hr_tl),
          t1_ne_ffff_of_lt (hcv ▸ hr_lt) hcv_le hmx, hcv ▸ hr_lt⟩
      have hok' := evCoreOk_rewrite_g hok hs'.1
        (fun idx hdis => by
          have h1 := hs'.2.1 idx (by
            rcases hdis with h1 | h2
            · exact Or.inl (Nat.lt_trans h1 (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
            · exact Or.inr (Nat.le_trans (Nat.add_le_add_left
                (hj_eq.symm ▸ hp16.symm ▸ hstr_eq.symm ▸ har_str) (g.toNat + 2)) h2))
          exact h1.trans (List.getElem?_set_ne (t1_disj_ne_g01 hdis).2).symm)
        (by
          dsimp only [ArrVals.set, ArrVals.scratch_buf]
          rw [(hs'.2.1 (g.toNat + 1) (Or.inl (Nat.lt_succ_self _))).trans hs1, Option.getD_some,
            List.getElem?_set_self hgn1_lt, Option.getD_some, hf.2.2.2.1])
        (by
          rw [(hs'.2.1 (g.toNat + 1) (Or.inl (Nat.lt_succ_self _))).trans hs1, Option.getD_some,
            ← hf.2.2.1]
          have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
          change congGateArity
            ((vsi.scratch_buf.set (g.toNat + 1) _)[g.toNat + 1]?.getD 0#32) ≤ _ at h
          rwa [List.getElem?_set_self hgn1_lt, Option.getD_some] at h)
        hgat'
      rw [t1_arrVals_set_scr_idem] at hok'
      exact head_wp_jump rfl rfl <| hJ s' mj hok' <|
        t1_pack_pair (a := .scratch_buf) (b := .tmp_lits) (by decide) (by decide) (by decide)
          hs'.2.2.2.2

/-! ## 5. Dedup & Dispatch Sub-Block (`ev_tag1_dedup_wp`) -/

private theorem ev_tag1_dedup_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep p16_0 gtype p233_0 lhs1 mword na : BitVec 32} {is_simp : Bool}
    {J543 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 1#32)
    (hs0 : vsi.scratch_buf[g_n]? = some lhs1) (hs1 : vsi.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword) (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vsi.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vsi.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (hna_le : na.toNat ≤ p233_0.toNat) (hp233_le : p233_0.toNat ≤ p16_0.toNat)
    (hp233_le4 : p233_0.toNat ≤ 4)
    (hp233_cv : p233_0.toNat ≤ h0.cur_vars.toNat) (hp233_max : p233_0.toNat ≤ maxA)
    (hlhs1_lt : lhs1.toNat < 2 * h0.cur_vars.toNat)
    (htmp_lt : ∀ k < na.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hxor0 : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
      ((vsi.tmp_lits.take na.toNat).map BitVec.toNat))
    (hok : EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi)
    (hm0 : EvHeap hi0 hp vsi R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ543 : ∀ har' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs1 vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J543 (lhs1, gtype, har', nh', ch', false, ()) m') :
    wp Γ Q X (evTag1DedupExpr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits next_ep p16_0 gtype p233_0
      lhs1 na is_simp J543) m0 := by
  subst hctrl hg_n; unfold evTag1DedupExpr
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok.1.hdr.cur_vars
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl_len : vsi.tmp_lits.length = hi0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hna_mv : na.toNat ≤ hi0.max_vars.toNat :=
    Nat.le_trans hna_le (Nat.le_trans (hcv ▸ hp233_cv) hcv_le)
  let PostSort : Mem 64 → Prop := fun ms => ∃ tmps : List (BitVec 32),
    tmps.length = hi0.max_vars.toNat ∧
    (∀ k < na.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    XorListGateDef (cnfOfClauses F_cur) lhs1.toNat ((tmps.take na.toNat).map BitVec.toNat) ∧
    EvHeap hi0 hp (vsi.set .tmp_lits tmps) R ms
  refine wp_join0 PostSort ?_ ?_
  · rintro _ ms ⟨tmps, htl_s, hlt_s, hxor_s, hms⟩
    let vsi_s := vsi.set .tmp_lits tmps
    have hscr_s : vsi_s.scratch_buf = vsi.scratch_buf :=
      ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi (by decide) tmps
    have hok_s := evCoreOkGarb_tmp hok htl_s
    refine wp_loop_inv (ts := [i32, i32])
      (fun ps md => ps.2.1.toNat ≤ ps.1.toNat ∧ ps.1.toNat ≤ na.toNat ∧
        ∃ tmpd : List (BitVec 32), tmpd.length = hi0.max_vars.toNat ∧
          (∀ k, ps.1.toNat ≤ k → k < na.toNat → tmpd[k]? = tmps[k]?) ∧
          (∀ k < ps.2.1.toNat, (tmpd[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
          (∀ α, (cnfOfClauses F_cur).Sat α →
            xorEvalList α ((tmps.take na.toNat).map BitVec.toNat) =
              (xorEvalList α ((tmpd.take ps.2.1.toNat).map BitVec.toNat) !=
                xorEvalList α (((tmps.drop ps.1.toNat).take (na.toNat - ps.1.toNat)).map
                  BitVec.toNat))) ∧
          (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmpd ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_s ⋆ R)) md)
      (fun ps _ => na.toNat - ps.1.toNat)
      (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#32, (0#32, ())) ms <|
        ⟨Nat.le_refl _, Nat.zero_le _, tmps, htl_s, fun _ _ _ => rfl,
          fun _ h => absurd h (Nat.not_lt_zero _), fun α _ => by simp [xorEvalList_nil],
          ev_carve_single_heap (a := .tmp_lits) (by decide) hms⟩)
      (fun _ ps md hinv ihd => ?_)
    obtain ⟨tmpd, htd⟩ := hinv.2.2
    let si := ps.1; let ua := ps.2.1
    refine t1_jnz_ult32 (a := si) (fun hsi_lt => ?_) (fun hnsi => ?_)
    · have hsi_td : si.toNat < tmpd.length := htd.1.symm ▸ Nat.lt_of_lt_of_le hsi_lt hna_mv
      have hsi_ts : si.toNat < tmps.length := htl_s.symm ▸ Nat.lt_of_lt_of_le hsi_lt hna_mv
      have hua_td : ua.toNat < tmpd.length := Nat.lt_of_le_of_lt hinv.1 hsi_td
      have hget_si : tmpd[si.toNat]'hsi_td = tmps[si.toNat]'hsi_ts := by
        have h := htd.2.1 si.toNat (Nat.le_refl _) hsi_lt
        rw [List.getElem?_eq_getElem hsi_td, List.getElem?_eq_getElem hsi_ts] at h
        exact Option.some.inj h
      let P853 : Tup Val [i32, i32] → Mem 64 → Prop := fun qp m1 =>
        si.toNat < qp.1.toNat ∧ qp.2.1.toNat ≤ qp.1.toNat ∧ qp.1.toNat ≤ na.toNat ∧
        ∃ td' : List (BitVec 32), td'.length = hi0.max_vars.toNat ∧
          (∀ k, qp.1.toNat ≤ k → k < na.toNat → td'[k]? = tmps[k]?) ∧
          (∀ k < qp.2.1.toNat, (td'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
          (∀ α, (cnfOfClauses F_cur).Sat α →
            xorEvalList α ((tmps.take na.toNat).map BitVec.toNat) =
              (xorEvalList α ((td'.take qp.2.1.toNat).map BitVec.toNat) !=
                xorEvalList α (((tmps.drop qp.1.toNat).take (na.toNat - qp.1.toNat)).map
                  BitVec.toNat))) ∧
          (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits td' ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi_s ⋆ R)) m1
      refine wp_join_group (ts := [i32, i32]) P853
        (fun _ qp m1 hq => head_wp_jump rfl rfl <| ihd qp m1
          (Nat.sub_lt_sub_left hsi_lt hq.1) hq.2) ?_
      intro J853 hJ853
      have hsi1 := t1_bv32_succ hsi_lt hna_mv hmx
      refine wp_join0_same_unit (fun _ => ?_) (fun _ hJ854 => ?_)
      · have hua1 := t1_bv32_succ (Nat.lt_of_le_of_lt hinv.1 hsi_lt) hna_mv hmx
        refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          t1_evLd32_wp hsi_td htd.2.2.2.2 <|
          wp_store_array (t := i32) (by decide) (t1_addr_u32 hi0.tmp_lits ua) hua_td
            (t1_sep2_in htd.2.2.2.2) fun m_new hm_new =>
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJ853 (si + 1#32, (ua + 1#32, ())) m_new
            ⟨hsi1.symm ▸ Nat.lt_succ_self _, hsi1.symm ▸ hua1.symm ▸ Nat.succ_le_succ hinv.1,
              hsi1.symm ▸ Nat.succ_le_of_lt hsi_lt,
              tmpd.set ua.toNat (tmpd[si.toNat]'hsi_td), (List.length_set ..).trans htd.1,
              (fun k hk1 hk2 => by
                rw [hsi1] at hk1
                rw [List.getElem?_set_ne (Nat.ne_of_lt
                  (Nat.lt_of_le_of_lt hinv.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk1)))]
                exact htd.2.1 k (Nat.le_of_succ_le hk1) hk2),
              (fun k hk => by
                rw [hua1] at hk
                by_cases hku : k = ua.toNat
                · subst hku
                  rw [List.getElem?_set_self hua_td, Option.getD_some, hget_si]
                  have hlt_k := hlt_s si.toNat hsi_lt
                  rwa [List.getElem?_eq_getElem hsi_ts, Option.getD_some] at hlt_k
                · rw [List.getElem?_set_ne (Ne.symm hku)]
                  exact htd.2.2.1 k (t1_lt_of_lt_succ_ne hk hku)),
              (fun α hα => by
                rw [hua1, hsi1, hget_si]
                exact t1_xor_dedup_keep α hua_td hsi_lt (htl_s.symm ▸ hna_mv) (htd.2.2.2.1 α hα)),
              t1_sep2_out hm_new⟩
      · refine head_wp_add rfl rfl <| t1_jnz_ult32 (fun hsi1_lt_raw => ?_)
            (fun _ => head_wp_jump rfl rfl hJ854)
        have hsi1_lt : si.toNat + 1 < na.toNat := hsi1 ▸ hsi1_lt_raw
        have hsi1_td : si.toNat + 1 < tmpd.length := htd.1.symm ▸ Nat.lt_of_lt_of_le hsi1_lt hna_mv
        have hsi1_ts : si.toNat + 1 < tmps.length := htl_s.symm ▸ Nat.lt_of_lt_of_le hsi1_lt hna_mv
        refine t1_evLd32_wp hsi_td htd.2.2.2.2 <| head_wp_add rfl rfl <|
          t1_evLd32_wp (hsi1.symm ▸ hsi1_td) htd.2.2.2.2 <|
          t1_jnz_eq32_var (fun heq_d => ?_) (fun _ => head_wp_jump rfl rfl hJ854)
        have hget_si1 :
            tmpd[(si + 1#32).toNat]'(hsi1.symm ▸ hsi1_td) = tmps[si.toNat + 1]'hsi1_ts := by
          have h := htd.2.1 (si.toNat + 1) (Nat.le_succ _) hsi1_lt
          rw [List.getElem?_eq_getElem hsi1_td, List.getElem?_eq_getElem hsi1_ts] at h
          exact (by congr 1 : tmpd[(si + 1#32).toNat]'(hsi1.symm ▸ hsi1_td) =
            tmpd[si.toNat + 1]'hsi1_td).trans (Option.some.inj h)
        have heq_s : tmps[si.toNat]'hsi_ts = tmps[si.toNat + 1]'hsi1_ts := by
          rw [← hget_si, ← hget_si1]; exact heq_d
        have hsi2 := t1_bv32_add2 hsi1_lt hna_mv hmx
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJ853 (si + 2#32, (ua, ())) md
          ⟨hsi2.symm ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2),
            hsi2.symm ▸ Nat.le_trans hinv.1 (Nat.le_add_right _ _),
            hsi2.symm ▸ Nat.succ_le_of_lt hsi1_lt, tmpd, htd.1,
            (fun k hk1 hk2 => htd.2.1 k (Nat.le_trans (Nat.le_add_right _ 2) (hsi2 ▸ hk1)) hk2),
            htd.2.2.1,
            (fun α hα => by
              rw [hsi2]
              exact t1_xor_dedup_cancel α hsi1_lt (htl_s.symm ▸ hna_mv) heq_s (htd.2.2.2.1 α hα)),
            htd.2.2.2.2⟩
    · have hsi_eq : si.toNat = na.toNat := t1_eq_of_le_not_lt hinv.2.1 hnsi
      have hua_na : ua.toNat ≤ na.toNat := hsi_eq ▸ hinv.1
      have hua_p233 : ua.toNat ≤ p233_0.toNat := Nat.le_trans hua_na hna_le
      have hxor_d : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
          ((tmpd.take ua.toNat).map BitVec.toNat) := fun α hα => by
        have h1 := hxor_s α hα; have h2 := htd.2.2.2.1 α hα
        rw [hsi_eq, Nat.sub_self, List.take_zero, List.map_nil, xorEvalList_nil,
          Bool.bne_false] at h2
        exact h1.trans h2
      let vsi_d := vsi_s.set .tmp_lits tmpd
      have hscr_d : vsi_d.scratch_buf = vsi.scratch_buf :=
        (ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi_s (by decide) tmpd).trans
          hscr_s
      have hok_d := evCoreOkGarb_tmp hok_s htd.1
      have hm_d : EvHeap hi0 hp vsi_d R md := t1_set_single_heap (a := .tmp_lits) (by decide)
        htd.2.2.2.2
      let P853 : Tup Val [i32, .bool, .bool] → Mem 64 → Prop := fun qp m1 => ∃ h1 vs1,
        (qp.2.1 = true →
          EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz
            scr0 scr_in h0 h1 vs0 vs1 ∧
          EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype qp.1 lhs1 vs1.tmp_lits) ∧
        (qp.2.1 = false →
          EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz
            scr0 scr_in h0 h1 vs0 vs1) ∧
        EvHeap h1 hp vs1 R m1
      refine wp_join_group (ts := [i32, .bool, .bool]) P853
        (fun _ qp m1 hex => by
          obtain ⟨h1, vs1, ht1, hf1, hm1⟩ := hex
          exact head_wp_jump rfl rfl (hJ543 qp.1 qp.2.1 qp.2.2.1 h1 vs1 m1 ht1 hf1 hm1)) ?_
      intro J853 hJ853
      refine t1_jnz_eq32_imm (a := ua) (fun hua0_bv => ?_) (fun hua_ne0 => ?_)
      · have hua0 : ua.toNat = 0 := by rw [hua0_bv]; rfl
        have hlhs_neg_lt : (lhs1 ^^^ 1#32).toNat < 2 * h0.cur_vars.toNat :=
          mh_xorMatch_lit_xor_flip_lt hlhs1_lt (Or.inr rfl)
        have hlhs_neg_ent :
            (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs1 ^^^ 1#32).toNat]) :=
          cg_entails_of_eval_mem fun α hα => by
            have h1 := hxor_d α hα
            rw [hua0, List.take_zero, List.map_nil, xorEvalList_nil] at h1
            exact ⟨(lhs1 ^^^ 1#32).toNat, List.mem_cons_self .., by
              rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, h1]; rfl⟩
        exact head_wp_xor rfl rfl <| ev_unit_garb_wp Γ hUnit hok_d (hscr_d.symm ▸ hs1)
          htag har_lo har_hi (hscr_d.symm ▸ hns0) (hscr_d.symm ▸ hns1)
          ⟨hlhs_neg_lt, hlhs_neg_ent⟩ hm_d hQ2 fun ch' h1 vs1 m1 _ hok1 hm1 =>
          head_wp_jump rfl rfl <| hJ853 (p233_0, (false, (ch', ()))) m1
            ⟨h1, vs1, fun h => Bool.noConfusion h, fun _ => hok1, hm1⟩
      · refine wp_join_group (ts := [i32, .bool, .bool]) P853
          (fun _ qp m1 h1 => head_wp_jump rfl rfl (hJ853 qp m1 h1)) ?_
        intro J855 hJ855
        refine t1_jnz_eq32_imm (a := ua) (fun hua1_bv => ?_) (fun hua_ne1 => ?_)
        · have hua1 : ua.toNat = 1 := by rw [hua1_bv]; rfl
          have h0_lt : 0 < tmpd.length :=
            htd.1.symm ▸ Nat.lt_of_lt_of_le (hua1 ▸ Nat.zero_lt_one) (Nat.le_trans hua_na hna_mv)
          have hb0_lt : (tmpd[0]'h0_lt).toNat < 2 * h0.cur_vars.toNat := by
            have h1 := htd.2.2.1 0 (hua1 ▸ Nat.zero_lt_one)
            rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some] at h1
          have heqv1 : LitEquiv (cnfOfClauses F_cur) lhs1.toNat (tmpd[0]'h0_lt).toNat :=
            ev_litEquiv_of_eval fun α hα => by
              have h1 := hxor_d α hα
              rw [hua1, t1_take_one_eq tmpd h0_lt, List.map_cons, List.map_nil,
                xorEvalList_cons, xorEvalList_nil, Bool.bne_false] at h1
              exact h1
          exact t1_evLdK32_0_wp h0_lt htd.2.2.2.2 <| ev_equiv_garb_wp Γ hEquiv rfl hok_d
            (hscr_d.symm ▸ hs1) htag har_lo har_hi (hscr_d.symm ▸ hns0) (hscr_d.symm ▸ hns1)
            hlhs1_lt hb0_lt heqv1 hm_d hQ2 fun ch' h1 vs1 m1 _ hok1 hm1 =>
            head_wp_jump rfl rfl <| hJ855 (p233_0, (false, (ch', ()))) m1
              ⟨h1, vs1, fun h => Bool.noConfusion h, fun _ => hok1, hm1⟩
        · have hua_ge2 := t1_ge2_of_ne01 hua_ne0 hua_ne1
          refine t1_write_pad_scr_wp Γ rfl (hscr_d.symm ▸ hs0) (hscr_d.symm ▸ hs1)
            hp16 hua_ge2 (Nat.le_trans hua_p233 hp233_le) htag har_lo har_hi htd.2.2.1 hxor_d
            hok_d hm_d fun s' m' hok' hm' => ?_
          have htm_eq : (vsi_d.set .scratch_buf s').tmp_lits = tmpd :=
            (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vsi_d (by decide) s').trans
              (ArrVals.get_set_self vsi_s .tmp_lits tmpd)
          have hhg : EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype ua
              lhs1 (vsi_d.set .scratch_buf s').tmp_lits := by
            rw [htm_eq]
            refine ⟨hlhs1_lt, Nat.le_trans hua_p233 hp233_cv, Nat.le_trans hua_p233 hp233_max,
              hua_ge2, htd.2.2.1, Or.inl rfl, (fun h => absurd (hgtype.symm.trans h) (by decide)),
              (fun _ => ⟨Nat.le_trans hua_p233 hp233_le4, hxor_d⟩),
              (fun h => absurd (hgtype.symm.trans h) (by decide)), Or.inr (Or.inl hgtype)⟩
          exact hJ855 (ua, (true, (false, ()))) m'
            ⟨hi0, vsi_d.set .scratch_buf s', fun _ => ⟨hok', hhg⟩,
              fun h => Bool.noConfusion h, hm'⟩
  · intro J652 hJ652
    have hno_sort : PostSort m0 :=
      ⟨vsi.tmp_lits, htl_len, htmp_lt, hxor0, (t1_arrVals_set_get vsi .tmp_lits).symm ▸ hm0⟩
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ652 m0 hno_sort)) fun _ =>
      head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ652 m0 hno_sort))
    have hm_tl : (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 :=
      ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
    refine ⟨vsi.tmp_lits, _, htl_len.symm ▸ hna_mv, t1_sep2_in hm_tl, ?_⟩
    intro tmps m1 htl_s hperm _ hm1
    have hna_ts : na.toNat ≤ tmps.length := htl_s.symm ▸ htl_len.symm ▸ hna_mv
    have hlt_s : ∀ k < na.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
      intro k hk
      have hk_ts : k < tmps.length := Nat.lt_of_lt_of_le hk hna_ts
      have hmem : tmps[k]'hk_ts ∈ tmps.take na.toNat := by
        rw [List.mem_iff_getElem]
        exact ⟨k, (List.length_take_of_le hna_ts).symm ▸ hk, List.getElem_take⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hperm.subset hmem)
      have hj_lt : j < na.toNat := (List.length_take_of_le (htl_len.symm ▸ hna_mv)) ▸ hj
      have hj_tl : j < vsi.tmp_lits.length := htl_len.symm ▸ Nat.lt_of_lt_of_le hj_lt hna_mv
      rw [List.getElem_take] at hjeq
      have h1 := htmp_lt j hj_lt; rw [List.getElem?_eq_getElem hj_tl, Option.getD_some] at h1
      rw [List.getElem?_eq_getElem hk_ts, Option.getD_some, ← hjeq]; exact h1
    have hxor_s : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
        ((tmps.take na.toNat).map BitVec.toNat) := fun α hα =>
      (hxor0 α hα).trans (xorEvalList_perm α (hperm.symm.map BitVec.toNat))
    exact head_wp_jump rfl rfl <| hJ652 m1
      ⟨tmps, htl_s.trans htl_len, hlt_s, hxor_s,
        t1_set_single_heap (a := .tmp_lits) (by decide) (t1_sep2_out hm1)⟩

end DedupAndPad

/-! ## 6. Canonical XOR-Gate WP Theorem (`ev_tag1_wp`) -/

private def t1SubstLit (is_simp : Bool) (mode dst_lit x : BitVec 32) : BitVec 32 :=
  if is_simp = false ∧ x = mode then dst_lit
  else if is_simp = false ∧ x = (mode ^^^ 1#32) then (dst_lit ^^^ 1#32)
  else x

private theorem t1SubstLit_eval {F_cur : List (List Nat)} {is_simp : Bool}
    {mode dst_lit x : BitVec 32}
    (hmode_eqv : is_simp = false → LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    {α : Nat → Bool} (hα : (cnfOfClauses F_cur).Sat α) :
    evalLitVal α (t1SubstLit is_simp mode dst_lit x).toNat = evalLitVal α x.toNat := by
  unfold t1SubstLit
  by_cases h1 : is_simp = false ∧ x = mode
  · rw [ite_eq_left h1, h1.2]; exact (litEquiv_eval hα (hmode_eqv h1.1)).symm
  · rw [ite_eq_right h1]
    by_cases h2 : is_simp = false ∧ x = (mode ^^^ 1#32)
    · rw [ite_eq_left h2, h2.2]; exact (litEquiv_eval hα (ev_litEquiv_xor1 (hmode_eqv h2.1))).symm
    · rw [ite_eq_right h2]

private theorem t1SubstLit_lt {F_cur : List (List Nat)} {cv : Nat} {is_simp : Bool}
    {mode dst_lit x : BitVec 32}
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (hx : x.toNat < 2 * cv) : (t1SubstLit is_simp mode dst_lit x).toNat < 2 * cv := by
  unfold t1SubstLit
  by_cases h1 : is_simp = false ∧ x = mode
  · rw [ite_eq_left h1]; exact (hmode_eqv h1.1).1
  · rw [ite_eq_right h1]
    by_cases h2 : is_simp = false ∧ x = (mode ^^^ 1#32)
    · rw [ite_eq_left h2]; exact ev_bv32_xor1_lt_cv (hmode_eqv h2.1).1
    · rw [ite_eq_right h2]; exact hx

private theorem t1_rawS_xor {F_cur : List (List Nat)} {scr tmp : List (BitVec 32)}
    {g_n eff_n : Nat} {lhs mode dst_lit : BitVec 32} {is_simp : Bool}
    (hscr_ge : g_n + 2 + eff_n ≤ scr.length) (htmp_ge : eff_n ≤ tmp.length)
    (hxor0 : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat))
    (hmode_eqv : is_simp = false → LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_n, tmp[k]? = scr[g_n + 2 + k]?) :
    XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((tmp.take eff_n).map (t1SubstLit is_simp mode dst_lit)).map BitVec.toNat) := by
  have hraw_eq : (tmp.take eff_n).map BitVec.toNat =
      ((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat :=
    congrArg (List.map BitVec.toNat) (t1_take_eq_drop_take htmp_ge hscr_ge htmp_i)
  intro α hα
  have h0' : evalLitVal α lhs.toNat = xorEvalList α ((tmp.take eff_n).map BitVec.toNat) := by
    rw [hraw_eq]; exact hxor0 α hα
  have hmap_eq : ((tmp.take eff_n).map (t1SubstLit is_simp mode dst_lit)).map
      (fun x => evalLitVal α x.toNat) = (tmp.take eff_n).map (fun x => evalLitVal α x.toNat) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => t1SubstLit_eval hmode_eqv hα
  have hfold : ∀ xs : List (BitVec 32),
      xorEvalList α (xs.map BitVec.toNat) =
        (xs.map (fun x => evalLitVal α x.toNat)).foldr (fun b acc => b != acc) false := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, xorEvalList_cons, List.foldr_cons, ih]
  rw [hfold, hmap_eq, ← hfold]; exact h0'

private theorem t1_eval_loop_wp (Γ : Env)
    {F_cur : List (List Nat)} {cv : Nat} {hi0 : FullHdr}
    {tmp0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    {hp : BitVec 64} {m0 : Mem 64} {eff_a lhs mode dst_lit : BitVec 32} {is_simp : Bool}
    {K : Val i32 → Val i32 → Expr Val Cont [i64]}
    {R_loop : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmx : hi0.max_vars.toNat < 2 * 2 ^ 28)
    (hcv_eq : cv = hi0.cur_vars.toNat) (hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat)
    (htmpl0 : tmp0.length = hi0.max_vars.toNat) (hvlen0 : vals0.length = 2 * hi0.max_vars.toNat)
    (hvs0 : CongValsSound F_cur hi0.cur_vars.toNat vals0) (heff_cv : eff_a.toNat ≤ cv)
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_lt : ∀ k < eff_a.toNat, (tmp0[k]?.getD 0#32).toNat < 2 * cv)
    (hrawS_xor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((tmp0.take eff_a.toNat).map (t1SubstLit is_simp mode dst_lit)).map BitVec.toNat))
    (hm0 : (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp0 ⋆
      array (t := i8) hi0.values vals0 ⋆ R_loop) m0)
    (hK : ∀ fl na (tmp : List (BitVec 32)) mk,
      (fl = 0#32 ∨ fl = 1#32) → na.toNat ≤ eff_a.toNat → tmp.length = hi0.max_vars.toNat →
      (∀ k < na.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv) →
      (∀ α, (cnfOfClauses F_cur).Sat α →
        evalLitVal α lhs.toNat =
          (xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) != decide (fl = 1#32))) →
      (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp ⋆
        array (t := i8) hi0.values vals0 ⋆ R_loop) mk → wp Γ Q X (K fl na) mk) :
    wp Γ Q X (.group (sig := [[i32, i32, i32]]) (fun J548 =>
      .cons (fun p548 =>
      evCmp32 .ult (.var p548.2.2.1) (.var eff_a) fun v648 => .jnz (.var v648) (
      evLd32 hi0.tmp_lits p548.2.2.1 fun ld652 =>
      .group (sig := [[i32]]) (fun _ => .cons (fun p653 =>
      evLd8 hi0.values p653.1 fun ld755 =>
      .group (sig := [[i32, i32]]) (fun _ => .cons (fun p756 =>
      evL2 (.add i32) (.var p548.2.2.1) (.imm 1) fun v856 =>
      .jump J548.1 (.var p756.1, (.var p756.2.1, (.var v856, ()))) ) .nil) fun J756 =>
      evSgn0 .ne ld755 fun v760 => .jnz (.var v760) (
      .group (sig := [[i32]]) (fun _ => .cons (fun p761 =>
      .jump J756.1 (.var p761.1, (.var p548.2.1, ())) ) .nil) fun J761 =>
      evSgn0 .sgt ld755 fun v765 => .jnz (.var v765) (
      evL2 (.xor i32) (.var p548.1) (.imm 1) fun v766 => .jump J761.1 (.var v766, ()) )
        (.jump J761.1 (.var p548.1, ())) ) (
      evL2 (.and i32) (.var p653.1) (.imm 1) fun v761 =>
      evL2 (.xor i32) (.var p548.1) (.var v761) fun v762 =>
      .let_ ⟨.zext 32 64, (.var p548.2.1, ())⟩ fun v763 =>
      evL2 (.mul i64) (.var v763.1) (.imm 4) fun v764 =>
      evL2 (.add i64) (.var hi0.tmp_lits) (.var v764) fun v765 =>
      .let_ ⟨.not i32, (.imm 1, ())⟩ fun v766 =>
      evL2 (.and i32) (.var p653.1) (.var v766.1) fun v767 =>
      .store (t := i32) (.var v767) (.var v765) (
      evL2 (.add i32) (.var p548.2.1) (.imm 1) fun v768 =>
      .jump J756.1 (.var v762, (.var v768, ())) ) ) ) .nil) fun J653 =>
      evSubstIsSimpExpr is_simp ld652 mode dst_lit J653.1 ) (
      K p548.1 p548.2.1 ) ) .nil)
      fun J548 => .jump J548.1 (.imm 0, (.imm 0, (.imm 0, ())))) m0 := by
  have heff_mv : eff_a.toNat ≤ hi0.max_vars.toNat := Nat.le_trans (hcv_eq ▸ heff_cv) hcv_le
  let rawS := (tmp0.take eff_a.toNat).map (t1SubstLit is_simp mode dst_lit)
  have hrawS_len : rawS.length = eff_a.toNat := by
    rw [List.length_map, List.length_take_of_le (htmpl0.symm ▸ heff_mv)]
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun ps mk => (ps.1 = 0#32 ∨ ps.1 = 1#32) ∧
      ps.2.1.toNat ≤ ps.2.2.1.toNat ∧ ps.2.2.1.toNat ≤ eff_a.toNat ∧
      ∃ tmp : List (BitVec 32), tmp.length = hi0.max_vars.toNat ∧
        (∀ k, ps.2.2.1.toNat ≤ k → k < eff_a.toNat → tmp[k]? = tmp0[k]?) ∧
        (∀ k < ps.2.1.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv) ∧
        (∀ α, (cnfOfClauses F_cur).Sat α →
          evalLitVal α lhs.toNat =
            ((xorEvalList α ((tmp.take ps.2.1.toNat).map BitVec.toNat) !=
              xorEvalList α ((rawS.drop ps.2.2.1.toNat).map BitVec.toNat)) !=
              decide (ps.1 = 1#32))) ∧
        (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp ⋆
          array (t := i8) hi0.values vals0 ⋆ R_loop) mk)
    (fun ps _ => eff_a.toNat - ps.2.2.1.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#32, (0#32, (0#32, ()))) m0
      ⟨Or.inl rfl, Nat.le_refl _, Nat.zero_le _, tmp0, htmpl0, fun _ _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun α hα => by have h0 := hrawS_xor α hα; simpa [rawS, xorEvalList_nil] using h0, hm0⟩)
    (fun _ ps mk hinv ihk => ?_)
  rcases ps with ⟨fl, na, il, ⟨⟩⟩
  have hfl : fl = 0#32 ∨ fl = 1#32 := hinv.1
  obtain ⟨tmp, htm⟩ := hinv.2.2.2
  refine t1_jnz_ult32 (a := il) (fun hil_lt => ?_) (fun hnil => ?_)
  · have hil_t : il.toNat < tmp.length := htm.1.symm ▸ Nat.lt_of_lt_of_le hil_lt heff_mv
    have hil_t0 : il.toNat < tmp0.length := htmpl0.symm ▸ Nat.lt_of_lt_of_le hil_lt heff_mv
    have hget_il : tmp[il.toNat]'hil_t = tmp0[il.toNat]'hil_t0 := by
      have h := htm.2.1 il.toNat (Nat.le_refl _) hil_lt
      rw [List.getElem?_eq_getElem hil_t, List.getElem?_eq_getElem hil_t0] at h
      exact Option.some.inj h
    let r0 : BitVec 32 := t1SubstLit is_simp mode dst_lit (tmp0[il.toNat]'hil_t0)
    have hr0_eq : rawS[il.toNat]'(hrawS_len.symm ▸ hil_lt) = r0 := by
      simp only [rawS, List.getElem_map, List.getElem_take]; rfl
    have hr0_lt : r0.toNat < 2 * cv := t1SubstLit_lt hmode_eqv (by
      have h := htmp_lt il.toNat hil_lt
      rwa [List.getElem?_eq_getElem hil_t0, Option.getD_some] at h)
    have hr0_vlen : r0.toNat < vals0.length :=
      hvlen0.symm ▸ Nat.lt_of_lt_of_le (hcv_eq ▸ hr0_lt) (Nat.mul_le_mul_left 2 hcv_le)
    have hdrop_il : (rawS.drop il.toNat).map BitVec.toNat =
        r0.toNat :: (rawS.drop (il.toNat + 1)).map BitVec.toNat := by
      rw [List.drop_eq_getElem_cons (hrawS_len.symm ▸ hil_lt), hr0_eq, List.map_cons]
    refine t1_evLd32_mid_wp hil_t htm.2.2.2.2 <|
      wp_join_same (fun q => q.1 = r0) (fun _ q hq => ?_)
        (fun _ hJ653 => ev_subst_is_simp_wp Γ (hJ653 _ (by rw [hget_il]; rfl)))
    rcases q with ⟨p653, ⟨⟩⟩; subst hq
    let P756 : Tup Val [i32, i32] → Mem 64 → Prop := fun q m2 =>
      (q.1 = 0#32 ∨ q.1 = 1#32) ∧ q.2.1.toNat ≤ il.toNat + 1 ∧
      ∃ tmp' : List (BitVec 32), tmp'.length = hi0.max_vars.toNat ∧
        (∀ k, il.toNat + 1 ≤ k → k < eff_a.toNat → tmp'[k]? = tmp0[k]?) ∧
        (∀ k < q.2.1.toNat, (tmp'[k]?.getD 0#32).toNat < 2 * cv) ∧
        (∀ α, (cnfOfClauses F_cur).Sat α →
          evalLitVal α lhs.toNat =
            ((xorEvalList α ((tmp'.take q.2.1.toNat).map BitVec.toNat) !=
              xorEvalList α ((rawS.drop (il.toNat + 1)).map BitVec.toNat)) !=
              decide (q.1 = 1#32))) ∧
        (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits tmp' ⋆
          array (t := i8) hi0.values vals0 ⋆ R_loop) m2
    have hil1 := t1_bv32_succ hil_lt heff_mv hmx
    refine t1_evLd8_wp hr0_vlen htm.2.2.2.2 <|
      wp_join_group (ts := [i32, i32]) P756
        (fun _ q m2 hq => by
          obtain ⟨tmp', ht'⟩ := hq.2.2
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ihk (q.1, (q.2.1, (il + 1#32, ()))) m2
              (by dsimp only; rw [hil1]; exact t1_sub_succ_lt hil_lt)
              ⟨hq.1, hil1.symm ▸ hq.2.1, hil1.symm ▸ Nat.succ_le_of_lt hil_lt, tmp', ht'.1,
                (fun k hk1 hk2 => ht'.2.1 k (hil1 ▸ hk1) hk2), ht'.2.2.1,
                by rw [hil1]; exact ht'.2.2.2.1, ht'.2.2.2.2⟩) ?_
    intro J756 hJ756
    refine t1_sgn0_ne_jnz (fun hv_ne => ?_) (fun _ => ?_)
    · refine wp_join_same
        (fun q => (q.1 = 0#32 ∨ q.1 = 1#32) ∧
          (∀ α, (cnfOfClauses F_cur).Sat α →
            evalLitVal α lhs.toNat =
              ((xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) !=
                xorEvalList α ((rawS.drop (il.toNat + 1)).map BitVec.toNat)) !=
                decide (q.1 = 1#32))))
        (fun _ q hq => head_wp_jump rfl rfl <| hJ756 (q.1, (na, ())) mk
          ⟨hq.1, Nat.le_trans hinv.2.1 (Nat.le_succ _), tmp, htm.1,
            fun k hk1 hk2 => htm.2.1 k (Nat.le_of_succ_le hk1) hk2, htm.2.2.1, hq.2,
            htm.2.2.2.2⟩) ?_
      intro J761 hJ761
      have hvev := t1_vals_ne0_eval hvs0 (hcv_eq ▸ hr0_lt) hr0_vlen hv_ne
      refine t1_sgn0_sgt_jnz (fun hgt => ?_) (fun hle => ?_)
      · have htrue := hvev.1 hgt
        refine head_wp_xor rfl rfl <| head_wp_jump rfl rfl <| hJ761 (fl ^^^ 1#32, ())
          ⟨by rcases hfl with rfl | rfl <;> decide, fun α hα => ?_⟩
        have h1 := htm.2.2.2.1 α hα
        rw [hdrop_il, xorEvalList_cons, htrue α hα] at h1; rw [h1]
        rcases hfl with rfl | rfl <;>
          cases xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) <;>
          cases xorEvalList α ((rawS.drop (il.toNat + 1)).map BitVec.toNat) <;> rfl
      · have hfalse := hvev.2 hle
        refine head_wp_jump rfl rfl <| hJ761 (fl, ()) ⟨hfl, fun α hα => ?_⟩
        have h1 := htm.2.2.2.1 α hα; rw [hdrop_il, xorEvalList_cons, hfalse α hα] at h1
        simpa using h1
    · have hna_lt : na.toNat < eff_a.toNat := Nat.lt_of_le_of_lt hinv.2.1 hil_lt
      have hna_t : na.toNat < tmp.length := htm.1.symm ▸ Nat.lt_of_lt_of_le hna_lt heff_mv
      have hna1 := t1_bv32_succ hna_lt heff_mv hmx
      have hfl' : fl ^^^ (r0 &&& 1#32) = 0#32 ∨ fl ^^^ (r0 &&& 1#32) = 1#32 := by
        rcases hfl with rfl | rfl <;> rcases ev_bv32_and1_eq01 r0 with h | h <;> simp [h]
      refine head_wp_and rfl rfl <| head_wp_xor rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        wp_store_array (t := i32) (by decide) (t1_addr_u32 hi0.tmp_lits na) hna_t
          (t1_sep_mid2_in htm.2.2.2.2) fun m_new hm_new =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ756 (fl ^^^ (r0 &&& 1#32), (na + 1#32, ())) m_new
          ⟨hfl', hna1.symm ▸ Nat.succ_le_succ hinv.2.1, tmp.set na.toNat (r0 &&& ~~~1#32),
            (List.length_set ..).trans htm.1,
            (fun k hk1 hk2 => by
              rw [List.getElem?_set_ne (Nat.ne_of_lt
                (Nat.lt_of_le_of_lt hinv.2.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk1)))]
              exact htm.2.1 k (Nat.le_of_succ_le hk1) hk2),
            (fun k hk => by
              rw [hna1] at hk
              by_cases hkn : k = na.toNat
              · subst hkn
                rw [List.getElem?_set_self hna_t, Option.getD_some]
                exact Common.bv32_and_not1_lt hr0_lt
              · rw [List.getElem?_set_ne (Ne.symm hkn)]
                exact htm.2.2.1 k (t1_lt_of_lt_succ_ne hk hkn)),
            (fun α hα => by
              rw [hna1, t1_xor_take_set_append α hna_t]
              have h1 := htm.2.2.2.1 α hα; rw [hdrop_il, xorEvalList_cons] at h1
              exact t1_il_step_eval α hinv.1 h1),
            t1_sep_mid2_out hm_new⟩
  · have hil_eq : il.toNat = eff_a.toNat := t1_eq_of_le_not_lt hinv.2.2.1 hnil
    refine hK fl na tmp mk hinv.1 (Nat.le_trans hinv.2.1 hinv.2.2.1) htm.1 htm.2.2.1
      (fun α hα => ?_) htm.2.2.2.2
    have h1 := htm.2.2.2.1 α hα
    rwa [hil_eq, List.drop_of_length_le (Nat.le_of_eq hrawS_len), List.map_nil,
      xorEvalList_nil, Bool.bne_false] at h1

/-- FrameCalc V2 WP proof of `evTag1Expr` (XOR gate re-evaluation branch in
`kissat_congruence_eval_gate`). -/
public theorem ev_tag1_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep p16_0 gtype eff_a lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J543 : Cont [i32, i32, i32, .bool, .bool, .bool]} {J544 : Cont []}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 1#32)
    (hs0 : vsi0.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi0.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (htag : (mword >>> 28).toNat = 1)
    (har_lo : 2 ≤ congGateArity mword) (har_hi : congGateArity mword ≤ 4)
    (hns0 : vsi0.scratch_buf[g_n + 2]? ≠ some 0xFFFFFFFF#32)
    (hns1 : vsi0.scratch_buf[g_n + 3]? ≠ some 0xFFFFFFFF#32)
    (heff_le : eff_a.toNat ≤ p16_0.toNat)
    (heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat) (heff_max : eff_a.toNat ≤ maxA)
    (hscr_ge : g_n + 2 + eff_a.toNat ≤ vsi0.scratch_buf.length)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hxor0 : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((vsi0.scratch_buf.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_a.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi0.tmp_lits[k]? = vsi0.scratch_buf[g_n + 2 + k]?)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ543 : ∀ lhs' har' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs' vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J543 (lhs', gtype, har', nh', ch', false, ()) m')
    (hJ544 : J544 () m0) :
    wp Γ Q X (evTag1Expr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits hi0.values next_ep p16_0 gtype
      eff_a lhs mode dst_lit is_simp J543 J544) m0 := by
  subst hctrl hg_n
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  have heff_le4 : eff_a.toNat ≤ 4 := Nat.le_trans heff_le (hp16.symm ▸ har_hi)
  have hrawS_xor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((vsi0.tmp_lits.take eff_a.toNat).map (t1SubstLit is_simp mode dst_lit)).map
        BitVec.toNat) :=
    t1_rawS_xor hscr_ge (htmpl0.symm ▸ Nat.le_trans (hcv_nat ▸ heff_cv) hcv_le) hxor0
      (fun h => (hmode_eqv h).2) (fun k hk => (htmp_i k hk).2)
  unfold evTag1Expr
  refine head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun _ => head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl hJ544))
    (fun _ => head_wp_jump rfl rfl hJ544)
  refine t1_eval_loop_wp Γ
    (K := fun p548_0 p548_1 =>
      evL2 (.xor i32) (.var lhs) (.var p548_0) fun v649 =>
      evL2 (.mul i64) (.var g) (.imm 4) fun v650 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v650) fun v651 =>
      .store (t := i32) (.var v649) (.var v651) (
      evTag1DedupExpr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits next_ep p16_0 gtype eff_a
        v649 p548_1 is_simp J543))
    hmx hcv_nat hcv_le htmpl0 hvlen0 hvs0 heff_cv hmode_eqv
    (fun k hk => (htmp_i k hk).1) hrawS_xor
    (t1_carve_pair (a := .tmp_lits) (b := .values) (by decide) (by decide) (by decide) hm0) ?_
  intro fl na tmp mk hfl hna_eff htl hlt_t hev_t hmk
  let vsi1 := vsi0.set .tmp_lits tmp
  have hm1 : EvHeap hi0 hp vsi1 R mk :=
    t1_pack_pair (a := .tmp_lits) (b := .values) (by decide) (by decide) (by decide) hmk
  have hok1 := evCoreOk_tmp hok0 htl
  have hscr1 : vsi1.scratch_buf = vsi0.scratch_buf :=
    ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi0 (by decide) tmp
  have hgn_lt : g.toNat < vsi1.scratch_buf.length :=
    hscr1.symm ▸ (List.getElem?_eq_some_iff.mp hs0).1
  have hm_sc : (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf vsi1.scratch_buf ⋆
      (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsi1 ⋆ R)) mk :=
    ev_carve_single_heap (a := .scratch_buf) (by decide) hm1
  refine head_wp_xor rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (t1_addr_g hi0.scratch_buf g) hgn_lt (t1_sep2_in hm_sc)
      fun m_new hm_new => ?_
  let lhs1 := lhs ^^^ fl
  let scr_g := vsi1.scratch_buf.set g.toNat lhs1
  let vsi_g := vsi1.set .scratch_buf scr_g
  have hlhs1_lt : lhs1.toNat < 2 * h0.cur_vars.toNat := mh_xorMatch_lit_xor_flip_lt hlhs_lt hfl
  have htmp_g : vsi_g.tmp_lits = tmp :=
    (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vsi1 (by decide) scr_g).trans
      (ArrVals.get_set_self vsi0 .tmp_lits tmp)
  have hxor1 : XorListGateDef (cnfOfClauses F_cur) lhs1.toNat
      ((vsi_g.tmp_lits.take na.toNat).map BitVec.toNat) := by
    rw [htmp_g]; intro α hα
    rw [t1_xor_eval_flip_lhs α lhs fl hfl, hev_t α hα]
    cases xorEvalList α ((tmp.take na.toNat).map BitVec.toNat) <;> cases decide (fl = 1#32) <;> rfl
  have hok_g := evCoreOkGarb_of_set_lhs hok1 (by rw [hscr1]; exact hs1) hlhs1_lt
  have hm_g : EvHeap hi0 hp vsi_g R m_new :=
    t1_set_single_heap (a := .scratch_buf) (by decide) (t1_sep2_out hm_new)
  have hs0_g : vsi_g.scratch_buf[g.toNat]? = some lhs1 := List.getElem?_set_self hgn_lt
  have hs1_g : vsi_g.scratch_buf[g.toNat + 1]? = some mword := by
    change scr_g[g.toNat + 1]? = some mword
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_self g.toNat)), hscr1]; exact hs1
  have hns0_g : vsi_g.scratch_buf[g.toNat + 2]? ≠ some 0xFFFFFFFF#32 := by
    change scr_g[g.toNat + 2]? ≠ some 0xFFFFFFFF#32
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), hscr1]
    exact hns0
  have hns1_g : vsi_g.scratch_buf[g.toNat + 3]? ≠ some 0xFFFFFFFF#32 := by
    change scr_g[g.toNat + 3]? ≠ some 0xFFFFFFFF#32
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3))), hscr1]
    exact hns1
  exact ev_tag1_dedup_wp Γ hSort hUnit hEquiv rfl rfl hgtype hs0_g hs1_g hp16
    htag har_lo har_hi hns0_g hns1_g hna_eff heff_le heff_le4 heff_cv heff_max
    hlhs1_lt (by rw [htmp_g]; exact hlt_t) hxor1 hok_g hm_g hQ2
    (fun har' nh' ch' h' vs' m' ht hf hm' => hJ543 lhs1 har' nh' ch' h' vs' m' ht hf hm')

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
