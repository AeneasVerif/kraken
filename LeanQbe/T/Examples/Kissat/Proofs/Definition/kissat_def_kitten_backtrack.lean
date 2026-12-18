/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# FrameCalc WP Proof of `kissat_def_kitten_backtrack`
(`Proofs.Definition.kissat_def_kitten_backtrack`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC.Ext
open FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-! ## 1. Pure `Nat`/`BitVec` & C0 Step Micro-Kit -/

private theorem bt_xor1_ne (l : Nat) : l ≠ l ^^^ 1 := fun h => by
  have ht := congrArg (·.testBit 0) h
  rw [Nat.testBit_xor, show (1 : Nat).testBit 0 = true from rfl, Bool.xor_true] at ht
  cases hb : l.testBit 0 <;> rw [hb] at ht <;> cases ht

private theorem bt_lshr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bt_xor1_bv (l : BitVec 32) : (l ^^^ 1#32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]

private theorem bt_mul2_add1_div2 (v : Nat) : (2 * v + 1) / 2 = v := by
  have h := Nat.add_mul_div_left 1 v (by decide : 0 < 2)
  rwa [Nat.add_comm, show 1 / 2 = 0 from rfl, Nat.zero_add] at h

private theorem bt_lt_mul2_of_div2 {l n : Nat} (h : l / 2 < n) : l < 2 * n := by
  have h1 : 2 * (l / 2) + l % 2 < 2 * (l / 2) + 2 :=
    Nat.add_lt_add_left (Nat.mod_lt l (by decide : 0 < 2)) _
  rw [Nat.div_add_mod] at h1
  have hle : 2 * (l / 2 + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_add, Nat.mul_one] at hle; exact Nat.lt_of_lt_of_le h1 hle

private theorem bt_ge_of_ge_pred_ne {te i : Nat} (hpos : 0 < te) (hge : te - 1 ≤ i)
    (hne : i ≠ te - 1) : te ≤ i := by
  have hle : te - 1 + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge hne.symm)
  rwa [Nat.sub_add_cancel hpos] at hle

private theorem bt_u30_2mv {x mv : Nat} (hx : x < 2 * mv) (hmv : mv ≤ 8192) : x < 2 ^ 30 :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.mul_le_mul_left 2 hmv) (by decide))

private theorem bt_u30_mv {x mv : Nat} (hx : x ≤ mv) (hmv : mv ≤ 8192) : x < 2 ^ 30 :=
  Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt hmv (by decide : 8192 < 2 ^ 30))

private theorem bt_reg0_lt_reg1 {mv x y : Nat} (hx : x < mv) : 4224 + x < 4224 + mv + y :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx 4224) (Nat.le_add_right _ _)

private theorem bt_len_set {α : Type _} {xs : List α} {i j : Nat} {v : α}
    (h : i < xs.length) : i < (xs.set j v).length := by rw [List.length_set]; exact h

private theorem bt_getElem_getD {scr : List (BitVec 32)} {i : Nat} (hi : i < scr.length) :
    scr[i]'hi = scr[i]?.getD 0#32 := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem bt_off0_add {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (4224#32 + x).toNat = 4224 + x.toNat := by
  rw [BitVec.toNat_add, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hx 4224) (by decide))]

private theorem bt_off1_add {mv x : BitVec 32} (hmv : mv.toNat ≤ 8192) (hx : x.toNat < 2 ^ 30) :
    (4224#32 + mv + x).toNat = 4224 + mv.toNat + x.toNat := by
  have h1 := bt_off0_add (x := mv) (Nat.lt_of_le_of_lt hmv (by decide))
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_left hmv 4224) hx)
      (by decide))]

private theorem bt_addr_eq (pScr : BitVec 64) (idx : BitVec 32) :
    pScr + idx.setWidth 64 * 4#64 = pScr + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have h1 : idx.toNat < 2 ^ 64 := Nat.lt_trans idx.isLt (by decide)
  have h4 : 4 * idx.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left idx.isLt (by decide)) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm,
    Nat.mod_eq_of_lt h4]

private theorem bt_sep_front {P A R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ R) m) : (A ⋆ (P ⋆ R)) m := by
  rw [sep_comm (p := P) (q := A), sep_assoc] at h; exact h

private theorem bt_sep_back {P A R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (P ⋆ R)) m) : (P ⋆ A ⋆ R) m := by
  rw [← sep_assoc, sep_comm (p := A) (q := P)] at h; exact h

private noncomputable abbrev btIdxPtr {rs : List Ty} (pScr : BitVec 64) (idx : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (Op.mk (.zext 32 64) (idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p2.fst, ())) k

private noncomputable abbrev btOffPtr {rs : List Ty} (pScr : BitVec 64) (a b : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (Op.mk (.add i32) (a, b, ())) fun p0 => btIdxPtr pScr (Arg.var p0.fst) k

section StepComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem bt_jnz_ugt {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (a, b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem bt_jnz_uge {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hf : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (a, b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem bt_ptr_wp {pScr : BitVec 64} {idx : Arg Val i32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hk : wp Γ Q X (k (pScr + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (btIdxPtr pScr idx k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := pScr) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <| by
      rw [bt_addr_eq, hn]; exact hk

private theorem bt_load_at {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {k : BitVec 32 → Expr Val Cont rs}
    (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (.load i32 (Arg.var (pScr + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_load_array (t := i32) (by decide) rfl hlt (bt_sep_front hm) hk

private theorem bt_store_at {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (Arg.var (pScr + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_store_array (t := i32) (by decide) rfl hlt (bt_sep_front hm) fun m' hm' =>
    hk m' (bt_sep_back hm')

private theorem bt_idx_load {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {idx : Arg Val i32} {n : Nat} {k : BitVec 32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (btIdxPtr pScr idx fun p => .load i32 (Arg.var p.fst) k) m :=
  bt_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (bt_load_at hlt hm hk)

private theorem bt_off_load {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b : Arg Val i32} {n : Nat} {k : BitVec 32 → Expr Val Cont rs}
    (hn : (a.val + b.val).toNat = n) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m) (hk : wp Γ Q X (k (scr[n]'hlt)) m) :
    wp Γ Q X (btOffPtr pScr a b fun p => .load i32 (Arg.var p.fst) k) m :=
  head_wp_add (va := a.val) (vb := b.val) rfl rfl <|
    bt_ptr_wp (k := fun p => .load i32 (Arg.var p.fst) k) hn (bt_load_at hlt hm hk)

private theorem bt_idx_store {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {idx v : Arg Val i32} {n : Nat} {k : Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < scr.length) (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (btIdxPtr pScr idx fun p => .store (t := i32) v (Arg.var p.fst) k) m :=
  bt_ptr_wp (k := fun p => .store (t := i32) v (Arg.var p.fst) k) hn (bt_store_at hlt hm hk)

private theorem bt_off_store {P R : Mem 64 → Prop} {pScr : BitVec 64}
    {scr : List (BitVec 32)} {a b v : Arg Val i32} {n : Nat} {k : Expr Val Cont rs}
    (hn : (a.val + b.val).toNat = n) (hlt : n < scr.length)
    (hm : (P ⋆ array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ m', (P ⋆ array (t := i32) pScr (scr.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (btOffPtr pScr a b fun p => .store (t := i32) v (Arg.var p.fst) k) m :=
  head_wp_add (va := a.val) (vb := b.val) rfl rfl <|
    bt_ptr_wp (k := fun p => .store (t := i32) v (Arg.var p.fst) k) hn (bt_store_at hlt hm hk)

private theorem bt_load_scr_ptr {h : FullHdr} {hp : BitVec 64} {A R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ A ⋆ R) m) (hk : wp Γ Q X (k h.scratch_buf) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 920, ())) fun p =>
      .load i64 (Arg.var p.fst) k) m := by
  refine head_wp_add (va := hp) (vb := 920#64) rfl rfl ?_
  have hb := FullHdr.toBytes_length h
  have h1 : (h.toBytes.take 920).length = 920 := List.length_take_of_le (hb.symm ▸ by decide)
  have h2 : ((h.toBytes.drop 920).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, hb]; decide)
  have h3 : (h.toBytes.drop (920 + 8)).length = 224 := by rw [List.length_drop, hb]
  have hat : Eq (h.At hp) = (cell64 (hp + 920#64) h.scratch_buf ⋆
      (Eq ((h.toBytes.take 920).At hp) ⋆ Eq ((h.toBytes.drop (920 + 8)).At (hp + 928#64)))) := by
    change Eq (h.toBytes.At hp) = _
    conv => lhs; rw [show h.toBytes = h.toBytes.take 920 ++
      ((h.toBytes.drop 920).take 8 ++ h.toBytes.drop (920 + 8)) by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]]
    rw [Mem.At_append_sep _ _ hp (by simp only [List.length_append, h1, h2, h3]; decide),
      Mem.At_append_sep _ _ _ (by simp only [h2, h3]; decide),
      h1, h2, FullHdr.slice_scratch_buf h, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← sep_assoc, sep_comm (Eq ((h.toBytes.take 920).At hp)), sep_assoc]; rfl
  rw [sep_assoc, hat, sep_assoc] at hm; exact head_wp_load rfl (loadVal_cell64 hm) hk

end StepComb

/-! ## 2. Frame, Semantics & Stop Invariants -/

private def BtKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
      (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem btKeep_set_hdr {scr0 scra : List (BitVec 32)} {mv idx : Nat}
    (val : BitVec 32)
    (h1 : decide (4195 ≤ idx) = true) (h2 : decide (idx < 4199 ∨ idx = 4202) = true)
    (hk : BtKeep scr0 mv scra) :
    BtKeep scr0 mv (scra.set idx val) := by
  refine ⟨List.length_set.trans hk.1, fun i hi hor => ?_⟩
  have hlt4224 : idx < 4224 := (of_decide_eq_true h2).elim
    (fun h => Nat.lt_trans h (by decide)) (fun h => h ▸ by decide)
  have hne : idx ≠ i := by
    rcases hor with h | ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ha
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h (of_decide_eq_true h1))
    · exact (of_decide_eq_true h2).elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h ha))
        (fun h => h ▸ Nat.ne_of_gt (Nat.lt_of_lt_of_le hb (by decide)))
    · exact (of_decide_eq_true h2).elim
        (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans h (by decide)) ha))
        (fun h => h ▸ Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) ha))
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt4224 (Nat.le_trans (Nat.le_add_right _ _) ha))
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt4224 (Nat.le_trans (Nat.le_add_right _ _) ha))
  rw [List.getElem?_set_ne hne]; exact hk.2 i hi hor

private theorem btKeep_set_in {scr0 scra : List (BitVec 32)} {mv idx : Nat}
    (val : BitVec 32)
    (hreg : (4224 ≤ idx ∧ idx < 4224 + 2 * mv) ∨ (4224 + 9 * mv ≤ idx ∧ idx < 4224 + 11 * mv))
    (hk : BtKeep scr0 mv scra) :
    BtKeep scr0 mv (scra.set idx val) := by
  refine ⟨List.length_set.trans hk.1, fun i hi hor => ?_⟩
  have hge : 4224 ≤ idx := hreg.elim (·.1) (fun h => Nat.le_trans (Nat.le_add_right _ _) h.1)
  have hne : idx ≠ i := by
    rcases hor with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨ha, hb⟩ | ha
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans h (by decide)) hge)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans h (by decide)) hge)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h hge)
    · exact hreg.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h.2 ha))
        (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le hb h.1))
    · exact hreg.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le h.2 (k_base_le_base 2 11 rfl)) ha))
        (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h.2 ha))
  rw [List.getElem?_set_ne hne]; exact hk.2 i hi hor

private theorem bt_trl_pres {scr0 scrl : List (BitVec 32)} {mv j : Nat}
    (hfit : 4224 + 47 * mv ≤ scr0.length) (hj : j < mv) (hkl : BtKeep scr0 mv scrl) :
    scrl[4224 + 5 * mv + j]? = scr0[4224 + 5 * mv + j]? :=
  hkl.2 _ (k_reg_lt_len0 5 1 (k_mul1 hj) hfit rfl)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨k_reg_ge_base 2 5 rfl, k_reg_lt_base 5 1 9 (k_mul1 hj) rfl⟩))))

private def BtSem (scr0 : List (BitVec 32)) (mv target_lvl : BitVec 32)
    (te : Nat) (scr : List (BitVec 32)) : Prop :=
  DefK6ClausesOk scr0 → DefK6TrailOk scr0 →
    te ≤ (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧
    (∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      target_lvl.toNat <
        (scr0[4224 + (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) ∧
    (∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      let l := (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat
      scr[4224 + l / 2]?.getD 0#32 = 0#32 ∧
      scr[4224 + mv.toNat + l / 2]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr[4224 + 9 * mv.toNat + l]?.getD 0#32 = 0#32 ∧
      scr[4224 + 9 * mv.toNat + (l ^^^ 1)]?.getD 0#32 = 0#32) ∧
    (∀ v < (scr0[fkhNv]?.getD 0#32).toNat,
      (∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
        (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2 ≠ v) →
      scr[4224 + v]? = scr0[4224 + v]? ∧
      scr[4224 + mv.toNat + v]? = scr0[4224 + mv.toNat + v]? ∧
      scr[4224 + 9 * mv.toNat + 2 * v]? = scr0[4224 + 9 * mv.toNat + 2 * v]? ∧
      scr[4224 + 9 * mv.toNat + (2 * v + 1)]? = scr0[4224 + 9 * mv.toNat + (2 * v + 1)]?)

private def BtStop (scr0 : List (BitVec 32)) (mv target_lvl : BitVec 32) (te : Nat) : Prop :=
  DefK6ClausesOk scr0 → DefK6TrailOk scr0 → 0 < te →
    (scr0[4224 + (scr0[4224 + 5 * mv.toNat + (te - 1)]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      target_lvl.toNat

private theorem btSem_set_hdr {scr0 scra : List (BitVec 32)} {mv target_lvl : BitVec 32}
    {te idx : Nat} (val : BitVec 32) (hidx : idx < 4224) (hs : BtSem scr0 mv target_lvl te scra) :
    BtSem scr0 mv target_lvl te (scra.set idx val) := fun hcl htr => by
  obtain ⟨h1, h2, h3, h4⟩ := hs hcl htr
  have hne0 : ∀ a, idx ≠ 4224 + a := fun _ => Nat.ne_of_lt (k_hdr_lt_kbase hidx)
  have hne1 : ∀ a b, idx ≠ 4224 + a + b := fun _ _ => k_hdr_ne_reg hidx
  refine ⟨h1, h2, fun i hi1 hi2 => ?_, fun v hv hnp => ?_⟩
  · have hc := h3 i hi1 hi2; dsimp only at hc ⊢
    rw [List.getElem?_set_ne (hne0 _), List.getElem?_set_ne (hne1 _ _),
      List.getElem?_set_ne (hne1 _ _), List.getElem?_set_ne (hne1 _ _)]; exact hc
  · have hk := h4 v hv hnp
    rw [List.getElem?_set_ne (hne0 _), List.getElem?_set_ne (hne1 _ _),
      List.getElem?_set_ne (hne1 _ _), List.getElem?_set_ne (hne1 _ _)]; exact hk

private theorem bt_s4_pres_var {scrl : List (BitVec 32)} {mv lit w : Nat}
    (hv_mv : lit / 2 < mv) (hw_mv : w < mv) (hne : lit / 2 ≠ w) :
    let s4 := (((scrl.set (4224 + 9 * mv + lit) 0#32).set
      (4224 + 9 * mv + (lit ^^^ 1)) 0#32).set
      (4224 + lit / 2) 0#32).set
      (4224 + mv + lit / 2) 0xFFFFFFFF#32
    s4[4224 + w]? = scrl[4224 + w]? ∧
    s4[4224 + mv + w]? = scrl[4224 + mv + w]? ∧
    (∀ l, l / 2 = w → s4[4224 + 9 * mv + l]? = scrl[4224 + 9 * mv + l]?) := by
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (bt_reg0_lt_reg1 hw_mv)),
      List.getElem?_set_ne (k_reg_same_ne hne),
      List.getElem?_set_ne (Nat.ne_of_gt (k_reg0_lt_reg 9 hw_mv rfl)),
      List.getElem?_set_ne (Nat.ne_of_gt (k_reg0_lt_reg 9 hw_mv rfl))]
  · rw [List.getElem?_set_ne (k_reg_same_ne hne),
      List.getElem?_set_ne (Nat.ne_of_lt (bt_reg0_lt_reg1 hv_mv)),
      List.getElem?_set_ne (Nat.ne_of_gt (k_reg1_lt_reg 9 hw_mv rfl)),
      List.getElem?_set_ne (Nat.ne_of_gt (k_reg1_lt_reg 9 hw_mv rfl))]
  · have hne1 : lit ≠ l := fun h => hne (h ▸ hl)
    have hne2 : lit ^^^ 1 ≠ l := fun h => hne (by rw [← fa1_nat_xor1_div2, h, hl])
    rw [List.getElem?_set_ne (Nat.ne_of_lt (k_reg1_lt_reg 9 hv_mv rfl)),
      List.getElem?_set_ne (Nat.ne_of_lt (k_reg0_lt_reg 9 hv_mv rfl)),
      List.getElem?_set_ne (k_reg_same_ne hne2), List.getElem?_set_ne (k_reg_same_ne hne1)]

private theorem btSem_pop {scr0 scrl : List (BitVec 32)} {mv target_lvl lit : BitVec 32}
    {te : Nat} (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hfit : 4224 + 47 * mv.toNat ≤ scr0.length)
    (hkl : BtKeep scr0 mv.toNat scrl) (hs : BtSem scr0 mv target_lvl te scrl)
    (hte_pos : 0 < te) (hte_le_mv : te ≤ mv.toNat)
    (htr_lt : 4224 + 5 * mv.toNat + (te - 1) < scrl.length)
    (hlit : scrl[4224 + 5 * mv.toNat + (te - 1)]'htr_lt = lit)
    (hlv_lt : 4224 + (lit >>> (1 : Nat)).toNat < scrl.length)
    (hgt : target_lvl.toNat < (scrl[4224 + (lit >>> (1 : Nat)).toNat]'hlv_lt).toNat) :
    BtSem scr0 mv target_lvl (te - 1)
      ((((scrl.set (4224 + 9 * mv.toNat + lit.toNat) 0#32).set
        (4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)) 0#32).set
        (4224 + lit.toNat / 2) 0#32).set
        (4224 + mv.toNat + lit.toNat / 2) 0xFFFFFFFF#32) := fun hcl htr => by
  obtain ⟨hte_le, hpop, hclr, hkpt⟩ := hs hcl htr
  have hnv_mv := hcl.1; rw [hmv_eq] at hnv_mv
  have hfitl : 4224 + 47 * mv.toNat ≤ scrl.length := hkl.1.symm ▸ hfit
  have hte_m1 := Nat.sub_lt hte_pos Nat.zero_lt_one
  have hte_lt_t : te - 1 < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hte_m1 hte_le
  have hlit0 : lit = scr0[4224 + 5 * mv.toNat + (te - 1)]?.getD 0#32 := by
    rw [← hlit, bt_getElem_getD htr_lt, bt_trl_pres hfit (Nat.lt_of_lt_of_le hte_m1 hte_le_mv) hkl]
  have hlit_lt : lit.toNat < 2 * (scr0[fkhNv]?.getD 0#32).toNat := by
    rw [hlit0]; have h1 := (htr.2.2.2.2.2.1 (te - 1) hte_lt_t).1; rwa [hmv_eq] at h1
  have hv_nv : lit.toNat / 2 < (scr0[fkhNv]?.getD 0#32).toNat := n_div2_lt hlit_lt
  have hv_mv : lit.toNat / 2 < mv.toNat := Nat.lt_of_lt_of_le hv_nv hnv_mv
  have hlit_2mv : lit.toNat < 2 * mv.toNat := Nat.lt_of_lt_of_le hlit_lt (n_mul2_le hnv_mv)
  have hnot_pop : ∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := fun i hi1 hi2 heq =>
    by have hnd := (htr.2.2.2.2.2.2.1 (te - 1) i (Nat.lt_of_lt_of_le hte_m1 hi1) hi2).1
       rw [hmv_eq, ← hlit0] at hnd; exact hnd heq.symm
  have hgt0 : target_lvl.toNat < (scr0[4224 + lit.toNat / 2]?.getD 0#32).toNat := by
    rw [bt_getElem_getD hlv_lt, bt_lshr1, (hkpt (lit.toNat / 2) hv_nv hnot_pop).1] at hgt; exact hgt
  refine ⟨Nat.le_trans (Nat.sub_le _ _) hte_le, fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_,
    fun v hv hnp => ?_⟩
  · by_cases heq : i = te - 1
    · subst heq; rw [← hlit0]; exact hgt0
    · exact hpop i (bt_ge_of_ge_pred_ne hte_pos hi1 heq) hi2
  · by_cases heq : i = te - 1
    · subst heq; dsimp only; rw [← hlit0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getElem?_set_ne (Nat.ne_of_gt (bt_reg0_lt_reg1 hv_mv)),
          List.getElem?_set_self (bt_len_set (bt_len_set
            (Nat.lt_of_lt_of_le (k_reg0_lt_base 47 hv_mv rfl) hfitl))), Option.getD_some]
      · rw [List.getElem?_set_self (bt_len_set (bt_len_set (bt_len_set
            (Nat.lt_of_lt_of_le (k_reg1_lt_base 47 hv_mv rfl) hfitl)))), Option.getD_some]
      · rw [List.getElem?_set_ne (Nat.ne_of_lt (k_reg1_lt_reg 9 hv_mv rfl)),
          List.getElem?_set_ne (Nat.ne_of_lt (k_reg0_lt_reg 9 hv_mv rfl)),
          List.getElem?_set_ne (k_reg_same_ne (bt_xor1_ne lit.toNat).symm),
          List.getElem?_set_self (k_reg_lt_len0 9 2 hlit_2mv hfitl rfl), Option.getD_some]
      · rw [List.getElem?_set_ne (Nat.ne_of_lt (k_reg1_lt_reg 9 hv_mv rfl)),
          List.getElem?_set_ne (Nat.ne_of_lt (k_reg0_lt_reg 9 hv_mv rfl)),
          List.getElem?_set_self (bt_len_set
            (k_reg_lt_len0 9 2 (fa1_nat_xor1_lt hlit_2mv) hfitl rfl)), Option.getD_some]
    · have hi_ge := bt_ge_of_ge_pred_ne hte_pos hi1 heq
      have hli_lt : (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat <
          2 * (scr0[fkhNv]?.getD 0#32).toNat := by
        have h1 := (htr.2.2.2.2.2.1 i hi2).1; rwa [hmv_eq] at h1
      have ⟨hp0, hp1, hp9⟩ := bt_s4_pres_var (scrl := scrl) hv_mv
        (Nat.lt_of_lt_of_le (n_div2_lt hli_lt) hnv_mv) (hnot_pop i hi_ge hi2).symm
      have hc := hclr i hi_ge hi2; dsimp only at hc ⊢
      rw [hp0, hp1, hp9 _ rfl, hp9 _ (fa1_nat_xor1_div2 _)]; exact hc
  · have hne_v : lit.toNat / 2 ≠ v := by
      have h1 := hnp (te - 1) (Nat.le_refl _) hte_lt_t; rwa [← hlit0] at h1
    have ⟨hp0, hp1, hp9⟩ := bt_s4_pres_var (scrl := scrl) hv_mv (Nat.lt_of_lt_of_le hv hnv_mv) hne_v
    have hxk := hkpt v hv fun i hi1 hi2 => hnp i (Nat.le_trans (Nat.sub_le _ _) hi1) hi2
    rw [hp0, hp1, hp9 _ (Nat.mul_div_right v (by decide)), hp9 _ (bt_mul2_add1_div2 v)]; exact hxk

private theorem bt_mk_post {scr scrf : List (BitVec 32)} {mv target_lvl te : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr)
    (hbf : BtKeep scr mv.toNat scrf) (hsf : BtSem scr mv target_lvl te.toNat scrf)
    (hstop : BtStop scr mv target_lvl te.toNat)
    (hlvl : scrf[fkhLvl]?.getD 0#32 = target_lvl)
    (hte : (scrf[fkhTrlEnd]?.getD 0#32).toNat = te.toNat) :
    DefK6BtPost scr target_lvl scrf := fun hcl htr htgt => by
  obtain ⟨hle_t, hpop_t, hclr_t, hkpt_t⟩ := hsf hcl htr
  exact dk6_bt_finish_ok hok hcl htr htgt hle_t
    (by simpa only [hmv_eq] using hpop_t) (by simpa only [hmv_eq] using hstop hcl htr)
    hbf.1 (fun idx hi hor => by rw [hmv_eq] at hor; exact hbf.2 idx hi hor)
    hlvl hte (by simpa only [hmv_eq] using hclr_t) (by simpa only [hmv_eq] using hkpt_t)

private theorem bt_stop_of_ge_nv {scr scrl : List (BitVec 32)} {mv nv target_lvl lit : BitVec 32}
    {te : Nat} (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hnv_eq : scr[fkhNv]?.getD 0#32 = nv)
    (hfit : 4224 + 47 * mv.toNat ≤ scr.length) (hte_le : te ≤ mv.toNat)
    (hkl : BtKeep scr mv.toNat scrl) (hsl : BtSem scr mv target_lvl te scrl)
    (hlt : 4224 + 5 * mv.toNat + (te - 1) < scrl.length)
    (hlit : scrl[4224 + 5 * mv.toNat + (te - 1)]'hlt = lit)
    (hge : nv.toNat ≤ (lit >>> (1 : Nat)).toNat) :
    BtStop scr mv target_lvl te := fun hcl htr hpos => by
  have hm1 := Nat.sub_lt hpos Nat.zero_lt_one
  rw [← hlit, bt_getElem_getD hlt, bt_trl_pres hfit (Nat.lt_of_lt_of_le hm1 hte_le) hkl,
    bt_lshr1] at hge
  have hli := (htr.2.2.2.2.2.1 (te - 1) (Nat.lt_of_lt_of_le hm1 (hsl hcl htr).1)).1
  rw [hmv_eq, hnv_eq] at hli; exact absurd (n_div2_lt hli) (Nat.not_lt.mpr hge)

private theorem bt_stop_of_le_lvl {scr scrl : List (BitVec 32)} {mv target_lvl lit : BitVec 32}
    {te : Nat} (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hfit : 4224 + 47 * mv.toNat ≤ scr.length) (hte_le : te ≤ mv.toNat)
    (hkl : BtKeep scr mv.toNat scrl) (hsl : BtSem scr mv target_lvl te scrl)
    (hlt1 : 4224 + 5 * mv.toNat + (te - 1) < scrl.length)
    (hlit : scrl[4224 + 5 * mv.toNat + (te - 1)]'hlt1 = lit)
    (hlt2 : 4224 + (lit >>> (1 : Nat)).toNat < scrl.length)
    (hle : (scrl[4224 + (lit >>> (1 : Nat)).toNat]'hlt2).toNat ≤ target_lvl.toNat) :
    BtStop scr mv target_lvl te := fun hcl htr hpos => by
  have hm1 := Nat.sub_lt hpos Nat.zero_lt_one
  have hli : (scr[4224 + 5 * mv.toNat + (te - 1)]?.getD 0#32).toNat <
      2 * (scr[fkhNv]?.getD 0#32).toNat := by
    have h1 := (htr.2.2.2.2.2.1 (te - 1) (Nat.lt_of_lt_of_le hm1 (hsl hcl htr).1)).1
    rwa [hmv_eq] at h1
  have hlv_eq := ((hsl hcl htr).2.2.2 _ (n_div2_lt hli) fun i hi1 hi2 heq => by
    have hnd := (htr.2.2.2.2.2.2.1 (te - 1) i (Nat.lt_of_lt_of_le hm1 hi1) hi2).1
    rw [hmv_eq] at hnd; exact hnd heq.symm).1
  rw [bt_getElem_getD hlt2, ← hlit, bt_getElem_getD hlt1,
    bt_trl_pres hfit (Nat.lt_of_lt_of_le hm1 hte_le) hkl, bt_lshr1, hlv_eq] at hle
  exact hle

private def BtJoinInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr : List (BitVec 32)) (mv target_lvl : BitVec 32) (te_n : Nat) : Mem 64 → Prop :=
  fun m' =>
    ∃ scr' : List (BitVec 32), BtKeep scr mv.toNat scr' ∧ BtSem scr mv target_lvl te_n scr' ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m'

/-! ## 3. Main WP Proof -/

/-- FrameCalc WP soundness proof of `kissat_def_kitten_backtrack` against
`defKittenBacktrackSpec`. -/
public theorem kissat_def_kitten_backtrack_wp (Γ : Env) :
    ∀ a m Q X, defKittenBacktrackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_body a m Q X := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit0 : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ scr.length :=
    Nat.le_trans (Nat.le_add_right _ _) (fidK6BufOk_fit hok)
  have h4214 := k_hdr_lt0 (i := 4214) hfit0 rfl
  have h4192 := k_hdr_lt0 (i := 4192) hfit0 rfl
  have h4197 := k_hdr_lt0 (i := 4197) hfit0 rfl
  generalize hmv_def : scr[4214]'h4214 = mv
  generalize hnv_def : scr[4192]'h4192 = nv
  generalize hte_def : scr[4197]'h4197 = te_init
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [← bt_getElem_getD h4214, hmv_def]
  have hnv_eq : scr[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [← bt_getElem_getD h4192, hnv_def]
  have hte_eq : scr[fkhTrlEnd]?.getD 0#32 = te_init := by
    unfold fkhTrlEnd; rw [← bt_getElem_getD h4197, hte_def]
  rw [hmv_eq] at hmv_lo hmv_hi hfit0
  refine func_wp_eq rfl <| bt_load_scr_ptr hm <| bt_idx_load (n := 4214) rfl h4214 hm ?_
  rw [hmv_def]
  refine bt_idx_load (n := 4192) rfl h4192 hm ?_
  rw [hnv_def]
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun hlt => absurd (of_decide_eq_true hlt) (Nat.not_lt.mpr hmv_lo)) fun _ =>
    bt_jnz_ugt (fun hgt => absurd hgt (Nat.not_lt.mpr hmv_hi)) fun _ =>
    bt_jnz_ugt (fun hgt => head_wp_ret rfl <| hQ scr m rfl (fun _ _ _ => rfl)
      (fun hcl _ _ => absurd hgt (Nat.not_lt.mpr (by have h := hcl.1; rwa [hmv_eq, hnv_eq] at h)))
      hm) fun hnv_le =>
    head_wp_add (va := 4224#32) (vb := mv) rfl rfl <|
    head_wp_mul (va := 4#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 4#32 * mv) rfl rfl <|
    head_wp_mul (va := 5#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 5#32 * mv) rfl rfl <|
    head_wp_mul (va := 9#32) (vb := mv) rfl rfl <|
    head_wp_add (va := 4224#32) (vb := 9#32 * mv) rfl rfl <|
    bt_idx_load (n := 4197) rfl h4197 hm ?_
  rw [hte_def]
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun te => (te, ()))
    (fun te => te.toNat ≤ mv.toNat ∧ BtSem scr mv target_lvl te.toNat scr)
    (fun _ te0 ⟨hte0, hsem0⟩ => ?_) (fun _ hJ => ?_)
  · rw [Blocks.get_here]
    refine wp_while_break_state (brkTs := [i32]) (lpTs := [i32])
      (β := BitVec 32) (α := BitVec 32) (fun te => (te, ()))
      (fun te me => ∃ scre, BtKeep scr mv.toNat scre ∧ BtSem scr mv target_lvl te.toNat scre ∧
        BtStop scr mv target_lvl te.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me)
      (fun te => (te, ())) (fun te => te.toNat)
      (fun te ml => te.toNat ≤ mv.toNat ∧ ∃ scrl, BtKeep scr mv.toNat scrl ∧
        BtSem scr mv target_lvl te.toNat scrl ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
      ?_ ?_
      (fun _ _ _ hL => head_wp_jump rfl rfl <|
        hL te0 m ⟨hte0, scr, ⟨rfl, fun _ _ _ => rfl⟩, hsem0, hm⟩)
    · rintro _ te me ⟨scre, hke, hse, hstop, hme⟩
      rw [Blocks.get_here]
      have hfite : 4224 + 47 * mv.toNat ≤ scre.length := hke.1.symm ▸ hfit0
      have h4197e := k_hdr_lt0 (i := 4197) hfite rfl
      have h4195e := bt_len_set (j := 4197) (v := te) (k_hdr_lt0 (i := 4195) hfite rfl)
      have h4196e := bt_len_set (j := 4195) (v := target_lvl)
        (bt_len_set (j := 4197) (v := te) (k_hdr_lt0 (i := 4196) hfite rfl))
      refine bt_idx_store (n := 4197) rfl h4197e hme fun _ hm1 =>
        bt_idx_store (n := 4195) rfl h4195e hm1 fun m2 hm2 => ?_
      let scre2 := (scre.set 4197 te).set 4195 target_lvl
      have hke2 : BtKeep scr mv.toNat scre2 :=
        btKeep_set_hdr target_lvl rfl rfl (btKeep_set_hdr te rfl rfl hke)
      have hse2 : BtSem scr mv target_lvl te.toNat scre2 :=
        btSem_set_hdr target_lvl (by decide) (btSem_set_hdr te (by decide) hse)
      have hlvl2 : scre2[fkhLvl]?.getD 0#32 = target_lvl := by
        unfold fkhLvl; rw [List.getElem?_set_self h4195e, Option.getD_some]
      have hte2 : (scre2[fkhTrlEnd]?.getD 0#32).toNat = te.toNat := by
        unfold fkhTrlEnd; rw [List.getElem?_set_ne (by decide), List.getElem?_set_self h4197e,
          Option.getD_some]
      refine wp_join0
        (fun mf => ∃ scrf, BtKeep scr mv.toNat scrf ∧ DefK6BtPost scr target_lvl scrf ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf)
        (fun _ mf ⟨scrf, hbf, hbtp, hmf⟩ => by
          rw [Blocks.get_here]
          exact head_wp_ret rfl <| hQ scrf mf hbf.1
            (fun idx hi hor => by rw [hmv_eq] at hor; exact hbf.2 idx hi hor) hbtp hmf)
        fun _ hJ0 => bt_idx_load (n := 4196) rfl h4196e hm2 <| bt_jnz_ugt
          (fun _ => bt_idx_store (n := 4196) rfl h4196e hm2 fun mf hmf => head_wp_jump rfl rfl <|
            hJ0 mf ⟨_, btKeep_set_hdr te rfl rfl hke2,
              bt_mk_post hmv_eq hok (btKeep_set_hdr te rfl rfl hke2)
                (btSem_set_hdr te (by decide) hse2) hstop
                (by unfold fkhLvl at hlvl2 ⊢; rw [List.getElem?_set_ne (by decide)]; exact hlvl2)
                (by unfold fkhTrlEnd at hte2 ⊢; rw [List.getElem?_set_ne (by decide)]; exact hte2),
              hmf⟩)
          (fun _ => head_wp_jump rfl rfl <|
            hJ0 m2 ⟨_, hke2, bt_mk_post hmv_eq hok hke2 hse2 hstop hlvl2 hte2, hm2⟩)
    · rintro _ _ te ml hB hL ⟨hte_le, scrl, hkl, hsl, hml⟩
      rw [Blocks.get_here]
      have hfitl : 4224 + 47 * mv.toNat ≤ scrl.length := hkl.1.symm ▸ hfit0
      refine bt_jnz_ugt (fun hte_pos => ?_) fun hte0 => head_wp_jump rfl rfl <| hB te ml
        ⟨scrl, hkl, hsl, fun _ _ hpos => absurd hpos (Nat.not_lt.mpr hte0), hml⟩
      change 0 < te.toNat at hte_pos
      have htr_n : (4224#32 + 5#32 * mv + te - 1#32).toNat =
          4224 + 5 * mv.toNat + (te.toNat - 1) := by
        have htr0 := fa1_k6_off_add mv te (k := 5) hmv_hi (by decide) (bt_u30_mv hte_le hmv_hi)
        rw [fa1_bv32_sub1 (by rw [htr0]; exact Nat.lt_of_lt_of_le hte_pos (Nat.le_add_left _ _)),
          htr0, Nat.add_sub_assoc (Nat.succ_le_of_lt hte_pos)]
      have htr_lt : 4224 + 5 * mv.toNat + (te.toNat - 1) < scrl.length := k_reg_lt_len0 5 1
        (k_mul1 (Nat.lt_of_lt_of_le (Nat.sub_lt hte_pos Nat.zero_lt_one) hte_le)) hfitl rfl
      refine head_wp_add (va := 4224#32 + 5#32 * mv) (vb := te) rfl rfl <|
        head_wp_sub (va := 4224#32 + 5#32 * mv + te) (vb := 1#32) rfl rfl <|
        bt_ptr_wp htr_n <| bt_load_at htr_lt hml ?_
      generalize hlit_def : scrl[4224 + 5 * mv.toNat + (te.toNat - 1)]'htr_lt = lit
      refine head_wp_lshr_imm (va := lit) (c := 1) rfl rfl <| bt_jnz_uge
        (fun hge => head_wp_jump rfl rfl <| hB te ml ⟨scrl, hkl, hsl,
          bt_stop_of_ge_nv hmv_eq hnv_eq hfit0 hte_le hkl hsl htr_lt hlit_def hge, hml⟩)
        fun hv_lt => ?_
      have hv_n : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bt_lshr1 lit
      have hv_mv : (lit >>> (1 : Nat)).toNat < mv.toNat := Nat.lt_of_lt_of_le hv_lt hnv_le
      have hv_u30 := bt_u30_mv (Nat.le_of_lt hv_mv) hmv_hi
      have hlv_n := bt_off0_add hv_u30
      have hlv_lt : 4224 + (lit >>> (1 : Nat)).toNat < scrl.length :=
        Nat.lt_of_lt_of_le (k_reg0_lt_base 47 hv_mv rfl) hfitl
      refine bt_off_load hlv_n hlv_lt hml <| head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
        (fun hle => head_wp_jump rfl rfl <| hB te ml ⟨scrl, hkl, hsl,
          bt_stop_of_le_lvl hmv_eq hfit0 hte_le hkl hsl htr_lt hlit_def hlv_lt
            (of_decide_eq_true hle), hml⟩)
        fun hgt_b => ?_
      have hgt_lv := Nat.lt_of_not_le (of_decide_eq_false hgt_b)
      have hlit_lt : lit.toNat < 2 * mv.toNat := bt_lt_mul2_of_div2 (hv_n ▸ hv_mv)
      have hv1_n : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat =
          4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) := by
        rw [fa1_k6_off_add mv (lit ^^^ 1#32) (k := 9) hmv_hi (by decide)
          (bt_u30_2mv (fa1_bv32_xor1_lt lit hlit_lt) hmv_hi), bt_xor1_bv]
      let s4 := (((scrl.set (4224 + 9 * mv.toNat + lit.toNat) 0#32).set
        (4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)) 0#32).set
        (4224 + lit.toNat / 2) 0#32).set (4224 + mv.toNat + lit.toNat / 2) 0xFFFFFFFF#32
      have h4198_4 : 4198 < s4.length :=
        bt_len_set (bt_len_set (bt_len_set (bt_len_set (k_hdr_lt0 hfitl rfl))))
      refine head_wp_sub (va := te) (vb := 1#32) rfl rfl <|
        bt_off_store (fa1_k6_off_add mv lit (k := 9) hmv_hi (by decide) (bt_u30_2mv hlit_lt hmv_hi))
          (k_reg_lt_len0 9 2 hlit_lt hfitl rfl) hml fun _ hm1 =>
        head_wp_xor (va := lit) (vb := 1#32) rfl rfl <|
        bt_off_store hv1_n (bt_len_set (k_reg_lt_len0 9 2 (fa1_nat_xor1_lt hlit_lt) hfitl rfl))
          hm1 fun _ hm2 =>
        bt_off_store (hlv_n.trans (congrArg (4224 + ·) hv_n)) (bt_len_set (bt_len_set
          (hv_n ▸ hlv_lt))) hm2 fun _ hm3 =>
        bt_off_store ((bt_off1_add hmv_hi hv_u30).trans (congrArg (4224 + mv.toNat + ·) hv_n))
          (bt_len_set (bt_len_set (bt_len_set
            (Nat.lt_of_lt_of_le (k_reg1_lt_base 47 (hv_n ▸ hv_mv) rfl) hfitl)))) hm3 fun _ hm4 =>
        bt_ptr_wp (n := 4198) rfl <| bt_idx_load (n := 4198) rfl h4198_4 hm4 <|
        head_wp_add rfl rfl <| bt_store_at h4198_4 hm4 fun m5 hm5 => ?_
      let s5 := s4.set 4198 (s4[4198]'h4198_4 + 1#32)
      have hk5 : BtKeep scr mv.toNat s5 :=
        btKeep_set_hdr _ rfl rfl <|
        btKeep_set_in _ (Or.inl ⟨k_ge4224, k_reg1_lt_base 2 (hv_n ▸ hv_mv) rfl⟩) <|
        btKeep_set_in _ (Or.inl ⟨Nat.le_add_right _ _, k_reg0_lt_base 2 (hv_n ▸ hv_mv) rfl⟩) <|
        btKeep_set_in _ (Or.inr ⟨Nat.le_add_right _ _,
          k_reg_lt_base 9 2 11 (fa1_nat_xor1_lt hlit_lt) rfl⟩) <|
        btKeep_set_in _ (Or.inr ⟨Nat.le_add_right _ _, k_reg_lt_base 9 2 11 hlit_lt rfl⟩) hkl
      have hs5 : BtSem scr mv target_lvl (te.toNat - 1) s5 :=
        btSem_set_hdr _ (by decide) <|
        btSem_pop hmv_eq hfit0 hkl hsl hte_pos hte_le htr_lt hlit_def hlv_lt hgt_lv
      have hfit5 : 4224 + 47 * mv.toNat ≤ s5.length := hk5.1.symm ▸ hfit0
      have h4202_5 : 4202 < s5.length := k_hdr_lt0 hfit5 rfl
      refine bt_idx_load (n := 4202) rfl h4202_5 hm5 ?_
      let qs := s5[4202]'h4202_5
      have hte1 := fa1_bv32_sub1 hte_pos
      refine wp_join0 (BtJoinInv h hp R scr mv target_lvl (te.toNat - 1))
        (fun _ m' ⟨scr', hk', hs', hm'⟩ => by
          rw [Blocks.get_here]
          exact head_wp_jump rfl rfl <|
            hL (te - 1#32) m' (hte1 ▸ Nat.sub_lt hte_pos Nat.zero_lt_one)
            ⟨hte1 ▸ Nat.le_trans (Nat.sub_le _ _) hte_le, scr', hk', hte1 ▸ hs', hm'⟩)
        fun _ hJ1 => wp_join0 (BtJoinInv h hp R scr mv target_lvl (te.toNat - 1))
          (fun _ m' ⟨scr', hk', hs', hm'⟩ => by
            rw [Blocks.get_here]
            exact bt_idx_store (n := 4202) rfl (k_hdr_lt0 (hk'.1.symm ▸ hfit0) rfl) hm'
              fun m'' hm'' => head_wp_jump rfl rfl <| hJ1 m''
                ⟨_, btKeep_set_hdr _ rfl rfl hk', btSem_set_hdr _ (by decide) hs', hm''⟩)
          fun _ hJ2 => bt_jnz_uge
            (fun _ => head_wp_jump rfl rfl <| hJ2 m5 ⟨s5, hk5, hs5, hm5⟩) fun hqs_lt =>
            let hqs_mv := Nat.lt_of_lt_of_le hqs_lt hnv_le
            bt_off_load (fa1_k6_off_add mv (lit >>> (1 : Nat)) (k := 4) hmv_hi (by decide) hv_u30)
              (k_reg_lt_len0 4 1 (k_mul1 hv_mv) hfit5 rfl) hm5 <|
            bt_off_load (fa1_k6_off_add mv qs (k := 4) hmv_hi (by decide)
                (bt_u30_mv (Nat.le_of_lt hqs_mv) hmv_hi))
              (k_reg_lt_len0 4 1 (k_mul1 hqs_mv) hfit5 rfl) hm5 <|
            bt_jnz_ugt
              (fun _ => head_wp_jump rfl rfl <| hJ2 m5 ⟨s5, hk5, hs5, hm5⟩)
              (fun _ => head_wp_jump rfl rfl <| hJ1 m5 ⟨s5, hk5, hs5, hm5⟩)
  · refine bt_jnz_ugt
      (fun hgt => head_wp_jump rfl rfl <| hJ mv ⟨Nat.le_refl _, fun hcl htr => by
        have hte_nv := htr.1; have hnv_mv := hcl.1
        rw [hmv_eq] at hnv_mv; rw [hte_eq] at hte_nv
        exact absurd hgt (Nat.not_lt.mpr (Nat.le_trans hte_nv hnv_mv))⟩)
      (fun hle => head_wp_jump rfl rfl <| hJ te_init ⟨hle, fun _ _ => by
        rw [hte_eq]
        exact ⟨Nat.le_refl _, fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
          fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
          fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
