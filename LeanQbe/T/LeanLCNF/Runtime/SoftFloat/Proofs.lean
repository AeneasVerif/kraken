/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# FrameCalc WP Soundness Proofs for SoftFloat (`Runtime/SoftFloat/Proofs.lean`)

`Γ`-parametric FrameCalc V2.7 WP soundness (`framecalc.check true`, `<= std3`) for all `27`
functions of `softFloatMod` in `Runtime/SoftFloat/Program.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.SoftFloat

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open _root_.FC.Wnf
open scoped LeanQbe.T.FC

/-! ## 1. Pure Leaf & Sign-Extension Helpers -/

private theorem sext32_neg3 : BitVec.ofInt 32 (-3) = 4294967293#32 := rfl
private theorem sext_neg3 : (-3#32 : BitVec 32).signExtend 64 = BitVec.ofInt 64 (-3) := rfl
private theorem sext_neg1022 : (-1022#32 : BitVec 32).signExtend 64 = BitVec.ofInt 64 (-1022) := rfl
private theorem sext_neg1074 : (-1074#32 : BitVec 32).signExtend 64 = BitVec.ofInt 64 (-1074) := rfl
private theorem ofInt64_neg3 : BitVec.ofInt 64 (-3) = 18446744073709551613#64 := rfl
private theorem ofInt64_neg1022 : BitVec.ofInt 64 (-1022) = 18446744073709550594#64 := rfl
private theorem ofInt64_neg1074 : BitVec.ofInt 64 (-1074) = 18446744073709550542#64 := rfl

private theorem ite_false_eq {α : Type} {b : Bool} (hb : b = false) (t e : α) :
    (if b = true then t else e) = e := by rw [hb]; rfl

private theorem ite_pair_eq {c : Prop} [Decidable c] {α β : Type} (x₁ x₂ : α) (y₁ y₂ : β) :
    (if c then (x₁, y₁) else (x₂, y₂)) = (if c then x₁ else x₂, if c then y₁ else y₂) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]

private theorem ite_quad_eq {c : Prop} [Decidable c] {α β γ δ : Type}
    (a₁ a₂ : α) (b₁ b₂ : β) (d₁ d₂ : γ) (e₁ e₂ : δ) :
    (if c then (a₁, b₁, d₁, e₁) else (a₂, b₂, d₂, e₂)) =
      (if c then a₁ else a₂, if c then b₁ else b₂,
       if c then d₁ else d₂, if c then e₁ else e₂) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]

private theorem ite_pair_fst {c : Prop} [Decidable c] {α β : Type} (x₁ x₂ : α) (y₁ y₂ : β) :
    (if c then (x₁, y₁) else (x₂, y₂)).1 = if c then x₁ else x₂ :=
  congrArg Prod.fst (ite_pair_eq x₁ x₂ y₁ y₂)

private theorem ite_pair_snd {c : Prop} [Decidable c] {α β : Type} (x₁ x₂ : α) (y₁ y₂ : β) :
    (if c then (x₁, y₁) else (x₂, y₂)).2 = if c then y₁ else y₂ :=
  congrArg Prod.snd (ite_pair_eq x₁ x₂ y₁ y₂)

private theorem bv64_sle_2047_1 : (2047 : BitVec 64).sle 1 = false := rfl

private theorem ofNat_double (n : Nat) :
    @OfNat.ofNat Nat (no_index (@OfNat.ofNat Nat n (instOfNatNat n)))
      (instOfNatNat (no_index (@OfNat.ofNat Nat n (instOfNatNat n)))) =
    @OfNat.ofNat Nat n (instOfNatNat n) := rfl
private theorem bv64_zero_toNat : (0 : BitVec 64).toNat = 0 := rfl
private theorem bv64_one_toNat : (1 : BitVec 64).toNat = 1 := rfl
private theorem bv64_lit_to_ofNat (n : Nat) :
    BitVec.ofNat (no_index 64) (no_index (@OfNat.ofNat Nat n (instOfNatNat n))) =
      (OfNat.ofNat n : BitVec 64) := rfl
private theorem bv32_lit_to_ofNat (n : Nat) :
    BitVec.ofNat (no_index 32) (no_index (@OfNat.ofNat Nat n (instOfNatNat n))) =
      (OfNat.ofNat n : BitVec 32) := rfl
private theorem bv64_add_zero (x : BitVec 64) : x + 0 = x := BitVec.add_zero x
private theorem bv64_zero_add (x : BitVec 64) : 0 + x = x := BitVec.zero_add x

private theorem bool_false_toNat : false.toNat = 0 := rfl
private theorem nat_add_zero (x : Nat) : x + 0 = x := rfl
private theorem nat_lt_irrefl_eq (x : Nat) : (x < x) = False :=
  propext ⟨Nat.lt_irrefl x, False.elim⟩
private theorem nat_lt_zero_eq (x : Nat) : (x < 0) = False :=
  propext ⟨Nat.not_lt_zero x, False.elim⟩
private theorem nat_le_refl_eq (x : Nat) : (x ≤ x) = True :=
  propext ⟨fun _ => trivial, fun _ => Nat.le_refl x⟩
private theorem nat_zero_le_eq (x : Nat) : (0 ≤ x) = True :=
  propext ⟨fun _ => trivial, fun _ => Nat.zero_le x⟩
private theorem bv64_1075_le_1022 :
    ((1075 : BitVec 64).toNat ≤ (1022 : BitVec 64).toNat) = False := by decide
private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
private theorem bv64_ne_zero_of_pos {x : BitVec 64} (h : (0 : BitVec 64).toNat < x.toNat) :
    ¬(x = 0#64) := fun h0 => by subst h0; exact Nat.lt_irrefl 0 h
private theorem bv64_eq_zero_of_not_pos {x : BitVec 64}
    (h : ¬((0 : BitVec 64).toNat < x.toNat)) : x = 0#64 :=
  BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos h)

private theorem sf_or_false_eq (a b : Bool) : ((a || b) = false) = (a = false ∧ b = false) :=
  propext Bool.or_eq_false_iff
private theorem sf_and_false_eq (a b : Bool) : ((a && b) = false) = (a = false ∨ b = false) :=
  propext Bool.and_eq_false_iff
private theorem sf_beq_true_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = true) = (a = b) := propext beq_iff_eq
private theorem sf_beq_false_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = false) = (a ≠ b) := propext beq_eq_false_iff_ne
private theorem sf_bne_true_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = true) = (a ≠ b) := propext bne_iff_ne
private theorem sf_bne_false_bv_eq {w : Nat} (a b : BitVec w) :
    ((a != b) = false) = (a = b) := propext (LeanQbe.T.FC.Ext.bne_eq_false_iff_eq_bv a b)
private theorem sf_decide_false_eq (p : Prop) [Decidable p] :
    (decide p = false) = ¬p := propext decide_eq_false_iff_not
private theorem sf_bv_lt_eq {w : Nat} (a b : BitVec w) :
    (a < b) = (a.toNat < b.toNat) := propext BitVec.lt_def
private theorem sf_bv_le_eq {w : Nat} (a b : BitVec w) :
    (a ≤ b) = (a.toNat ≤ b.toNat) := propext BitVec.le_def
private theorem sf_not_or_eq (p q : Prop) : (¬(p ∨ q)) = (¬p ∧ ¬q) := propext not_or
private theorem sf_not_false_eq : (¬False) = True := propext not_false_iff

private meta partial def sfStripInfo : Lean.Syntax → Lean.Syntax
  | .node _ k args => .node .none k (args.map sfStripInfo)
  | .ident _ raw val pre => .ident .none raw val pre
  | .atom _ val => .atom .none val
  | .missing => .missing

private meta def sfRunTacticStr (code : String) : Lean.Elab.Tactic.TacticM Unit := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `tactic code with
  | .ok stx => Lean.Elab.Tactic.evalTactic (sfStripInfo stx)
  | .error err => Lean.throwError err

private meta def sfLeafCode (loc : String) : String :=
  "((try dsimp only [ofNat_double] at *); " ++
  "(try dsimp only [sext32_neg3, sext_neg3, sext_neg1022, sext_neg1074, " ++
  "ofInt64_neg3, ofInt64_neg1022, ofInt64_neg1074, bv64_lit_to_ofNat, bv32_lit_to_ofNat, " ++
  "bv64_zero_toNat, bv64_one_toNat, bool_false_toNat, nat_add_zero] at *); " ++
  "(simp (config := { decide := false, zeta := false, zetaDelta := false, " ++
  "failIfUnchanged := false, maxSteps := 12000 }) only [" ++
  "↓reduceIte, ↓BitVec.reduceLT, ↓BitVec.reduceLE, ite_pair_fst, ite_pair_snd, bv64_sle_2047_1, " ++
  "BitVec.reduceNeg, BitVec.reduceSignExtend, sext32_neg3, sext_neg3, sext_neg1022, " ++
  "sext_neg1074, ofInt64_neg3, ofInt64_neg1022, ofInt64_neg1074, bv64_lit_to_ofNat, " ++
  "bv32_lit_to_ofNat, BitVec.add_zero, BitVec.zero_add, bv64_add_zero, bv64_zero_add, " ++
  "bool_false_toNat, Nat.add_zero, nat_lt_irrefl_eq, nat_lt_zero_eq, nat_le_refl_eq, " ++
  "nat_zero_le_eq, bv64_1075_le_1022, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', " ++
  "sf_or_false_eq, sf_and_false_eq, Bool.false_eq_true, Bool.true_eq_false, " ++
  "Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, " ++
  "Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, sf_beq_true_eq, " ++
  "beq_self_eq_true, sf_beq_false_eq, sf_bne_true_eq, bne_self_eq_false, sf_bne_false_bv_eq, " ++
  "decide_eq_true_eq, sf_decide_false_eq, decide_true, decide_false, BitVec.reduceEq, " ++
  "sf_bv_lt_eq, sf_bv_le_eq, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, " ++
  "Nat.add_mod_mod, Nat.mod_add_mod, bv64_zero_toNat, bv64_one_toNat, Nat.reduceAdd, " ++
  "Nat.reduceSub, Nat.reduceMod, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, " ++
  "or_true, true_or, or_false, false_or, and_true, true_and, and_false, false_and, " ++
  "not_true_eq_false, not_false_eq_true, sf_not_or_eq, sf_not_false_eq, " ++
  "eq_self, ne_eq, iff_self, true_iff, iff_true, false_iff, iff_false, *]" ++ loc ++ "); " ++
  "(first | done | (with_reducible_and_instances assumption) " ++
  "| (with_reducible_and_instances rfl) " ++
  "| ((repeat' refine And.intro ?_ ?_); all_goals (with_reducible_and_instances rfl))))"

local elab "sf_leaf" : tactic => sfRunTacticStr (sfLeafCode "")
local elab "sf_leaf " hq:ident : tactic =>
  sfRunTacticStr (sfLeafCode (" at " ++ hq.getId.toString ++ " ⊢"))
local elab "sf_leaf_for " q:ident hq:ident s1:ident s2:ident : tactic =>
  let hqS := hq.getId.toString
  sfRunTacticStr ("try (guard_target = " ++ q.getId.toString ++ " _ _; " ++
    "dsimp only [sfPureSpec1, sfPureSpec2, sfPureSpec3, sfPureSpec4, " ++
    "sfAbsMask, sfPosInf, sfQNaN, sfFracMask, sfSignMask, " ++
    s1.getId.toString ++ ", " ++ s2.getId.toString ++ "] at " ++ hqS ++ "; " ++
    sfLeafCode (" at " ++ hqS ++ " ⊢") ++ ")")
local macro "sf_leaf" : grind => `(grind| tactic => sf_leaf)
local macro "sf_leaf " hq:ident : grind => `(grind| tactic => sf_leaf $hq:ident)
local macro "sf_leaves " q:ident hq:ident " [" s1:ident "," s2:ident "]" : grind =>
  `(grind| all_goals ftactic => sf_leaf_for $q $hq $s1 $s2)

/-! ## 2. Core Helpers (`sf_shr_sticky`, `sf_round_pack`, `sf_sub`) -/

public theorem sf_shr_sticky_wp (Γ : Env) :
    ∀ xs m Q X, sfShrStickySpec xs m Q X → Func.wp Γ sf_shr_sticky.body xs m Q X := by
  rintro ⟨x, sh, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_shr_sticky, sf_shr_sticky_body]
  sym =>
    fsteps
    sf_leaves Q hQ [sfShrStickySpec, sfShrSticky]

private theorem sfRoundPack_step1_underflow {sign exp sig56 : BitVec 64}
    (hsigNe : ¬(sig56 = 0#64)) (hle : exp.sle 0#64 = true)
    (h56 : (56#64).toNat < (1#64 - exp).toNat) :
    sfRoundPack sign exp sig56 = (sign &&& 1#64) <<< 63 := by
  unfold sfRoundPack
  have h56' : 56#64 < 1#64 - exp := BitVec.lt_def.mpr h56
  simp only [beq_false_of_ne hsigNe, hle, h56', Bool.false_eq_true, ↓reduceIte]

private theorem sfRoundPack_step1_ok {sign exp sig56 : BitVec 64}
    (hsigNe : ¬(sig56 = 0#64))
    (huf : (exp.sle 0#64 && decide (56#64 < 1#64 - exp)) = false) :
    let sbit := (sign &&& 1#64) <<< 63
    let exp1 := if exp.sle 0#64 then 1#64 else exp
    let sig1 := if exp.sle 0#64 then sfShrSticky sig56 (1#64 - exp) else sig56
    let grs := sig1 &&& 7#64
    let mant0 := sig1 >>> 3
    let mant1 :=
      if 4#64 < grs || (grs == 4#64 && (mant0 &&& 1#64) != 0#64) then mant0 + 1#64 else mant0
    let exp2 := if (1#64 <<< 53) ≤ mant1 then exp1 + 1#64 else exp1
    let mant2 := if (1#64 <<< 53) ≤ mant1 then mant1 >>> 1 else mant1
    sfRoundPack sign exp sig56 =
      if (2047#64).sle exp2 then sbit ||| sfPosInf
      else if exp2 == 1#64 && mant2 < (1#64 <<< 52) then sbit ||| mant2
      else sbit ||| (exp2 <<< 52) ||| (mant2 &&& sfFracMask) := by
  have htup :
      (if exp.sle 0#64 = true then
        let sh := 1#64 - exp
        if 56#64 < sh then (exp, sig56, true) else (1#64, sfShrSticky sig56 sh, false)
      else (exp, sig56, false)) =
      (if exp.sle 0#64 = true then 1#64 else exp,
       if exp.sle 0#64 = true then sfShrSticky sig56 (1#64 - exp) else sig56,
       false) := by
    cases hle : exp.sle 0#64
    · rfl
    · simp only [hle, Bool.true_and, decide_eq_false_iff_not] at huf
      simp only [huf, ↓reduceIte]
  unfold sfRoundPack
  dsimp only
  rw [ite_false_eq (beq_false_of_ne hsigNe), htup]
  dsimp only
  rw [ite_false_eq rfl, ite_pair_eq]

public theorem sf_round_pack_wp (Γ : Env) (hShr : Γ.Has "sf_shr_sticky" sfShrStickySpec) :
    ∀ xs m Q X, sfRoundPackSpec xs m Q X → Func.wp Γ sf_round_pack.body xs m Q X := by
  rintro ⟨sign, exp, sig56, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_round_pack, sf_round_pack_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        dsimp only [sfRoundPackSpec, sfPureSpec3, sfRoundPack] at hQ
        sf_leaf hQ
    · fjoin_same (fun (e1, s1, ()) =>
        (exp.sle 0#64 && decide (56#64 < 1#64 - exp)) = false ∧
        e1 = (if exp.sle 0#64 then 1#64 else exp) ∧
        s1 = (if exp.sle 0#64 then sfShrSticky sig56 (1#64 - exp) else sig56))
      · ftactic =>
          rename_i _ huf he1 hs1
          dsimp only [sfRoundPackSpec, sfPureSpec3] at hQ
          rw [sfRoundPack_step1_ok ‹_› huf] at hQ
          unfold sfPosInf sfFracMask at hQ
          with_reducible_and_instances rw [← he1, ← hs1] at hQ
          clear huf he1 hs1
        fsteps_nogrp
        fjoin_same (fun v : BitVec 64 =>
          v = if 4#64 < (s1 &&& 7#64) ||
                ((s1 &&& 7#64) == 4#64 && ((s1 >>> 3 &&& 1#64) != 0#64)) then
                (s1 >>> 3) + 1#64
              else s1 >>> 3)
        · ftactic =>
            rename_i _ hv
            with_reducible_and_instances rw [← hv] at hQ
            clear hv
          fsteps_nogrp
          fjoin_same (fun (e2, m2, ()) =>
            e2 = (if (1#64 <<< 53) ≤ v then e1 + 1#64 else e1) ∧
            m2 = (if (1#64 <<< 53) ≤ v then v >>> 1 else v))
          · ftactic =>
              rename_i _ he2 hm2
              with_reducible_and_instances rw [← he2, ← hm2] at hQ
              clear he2 hm2
            fsteps
            all_goals sf_leaf hQ
          · fsteps
            all_goals sf_leaf
        · fsteps
          all_goals sf_leaf
      · fsteps_nogrp
        · ftactic =>
            dsimp only [sfRoundPackSpec, sfPureSpec3] at hQ
            rwa [sfRoundPack_step1_underflow ‹_› ‹_› ‹_›] at hQ
        · fcall hShr
          fsteps
          sf_leaf
        · sf_leaf

public theorem sf_sub_wp (Γ : Env) (hAdd : Γ.Has "sf_add" sfAddSpec) :
    ∀ xs m Q X, sfSubSpec xs m Q X → Func.wp Γ sf_sub.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_sub, sf_sub_body, sfSubSpec, sfPureSpec2, sfSub, sfSignMask] at hQ ⊢
  sym =>
    fsteps
    fcall hAdd
    fsteps

/-! ## 3. Comparisons, Min/Max & Rounding -/

public theorem sf_beq_wp (Γ : Env) :
    ∀ xs m Q X, sfBeqSpec xs m Q X → Func.wp Γ sf_beq.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_beq, sf_beq_body]
  sym =>
    fsteps
    sf_leaves Q hQ [sfBeqSpec, sfBeq]

public theorem sf_lt_wp (Γ : Env) :
    ∀ xs m Q X, sfLtSpec xs m Q X → Func.wp Γ sf_lt.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_lt, sf_lt_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfLtSpec, sfLt]
    fjoin0_same (¬((a &&& 0x7FFFFFFFFFFFFFFF) = 0 ∧ (b &&& 0x7FFFFFFFFFFFFFFF) = 0))
    · fsteps
      all_goals ftactic => try (
        guard_target = Q _ _
        try dsimp only [ofNat_double] at *
        dsimp only [sfLtSpec, sfPureSpec2, sfLt, sfAbsMask, sfPosInf] at hQ
        try (rename_i hEq _; simp only [← hEq, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte] at hQ; clear hEq)
        try (rename_i hEq; simp only [← hEq, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte] at hQ; clear hEq)
        sf_leaf hQ)
    · fsteps
      sf_leaves Q hQ [sfLtSpec, sfLt]
      try all_goals sf_leaf

public theorem sf_le_wp (Γ : Env) (hLt : Γ.Has "sf_lt" sfLtSpec) :
    ∀ xs m Q X, sfLeSpec xs m Q X → Func.wp Γ sf_le.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_le, sf_le_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfLeSpec, sfLe]
    fjoin0_same (¬(a = b) ∧ ¬((a &&& 0x7FFFFFFFFFFFFFFF) = 0 ∧ (b &&& 0x7FFFFFFFFFFFFFFF) = 0))
    · fcall hLt
      fsteps
      sf_leaves Q hQ [sfLeSpec, sfLe]
    · fsteps
      sf_leaves Q hQ [sfLeSpec, sfLe]
      try all_goals sf_leaf

public theorem sf_fmin_wp (Γ : Env) (hLt : Γ.Has "sf_lt" sfLtSpec) :
    ∀ xs m Q X, sfFminSpec xs m Q X → Func.wp Γ sf_fmin.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_fmin, sf_fmin_body]
  sym =>
    fsteps_nogrp
    · fsteps
      sf_leaves Q hQ [sfFminSpec, sfFmin]
    · sf_leaves Q hQ [sfFminSpec, sfFmin]
    · fjoin0_same (¬((a &&& 0x7FFFFFFFFFFFFFFF) = 0 ∧ (b &&& 0x7FFFFFFFFFFFFFFF) = 0))
      · fjoin_same (fun v : BitVec 64 => v = if sfLt a b != 0#64 then a else b)
        · fsteps
          sf_leaves Q hQ [sfFminSpec, sfFmin]
        · fcall hLt
          fsteps
          all_goals sf_leaf
      · fsteps
        sf_leaves Q hQ [sfFminSpec, sfFmin]
        try all_goals sf_leaf

public theorem sf_fmax_wp (Γ : Env) (hLt : Γ.Has "sf_lt" sfLtSpec) :
    ∀ xs m Q X, sfFmaxSpec xs m Q X → Func.wp Γ sf_fmax.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_fmax, sf_fmax_body]
  sym =>
    fsteps_nogrp
    · fsteps
      sf_leaves Q hQ [sfFmaxSpec, sfFmax]
    · sf_leaves Q hQ [sfFmaxSpec, sfFmax]
    · fjoin0_same (¬((a &&& 0x7FFFFFFFFFFFFFFF) = 0 ∧ (b &&& 0x7FFFFFFFFFFFFFFF) = 0))
      · fjoin_same (fun v : BitVec 64 => v = if sfLt a b != 0#64 then b else a)
        · fsteps
          sf_leaves Q hQ [sfFmaxSpec, sfFmax]
        · fcall hLt
          fsteps
          all_goals sf_leaf
      · fsteps
        sf_leaves Q hQ [sfFmaxSpec, sfFmax]
        try all_goals sf_leaf

public theorem sf_floor_wp (Γ : Env) :
    ∀ xs m Q X, sfFloorSpec xs m Q X → Func.wp Γ sf_floor.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_floor, sf_floor_body]
  sym =>
    fsteps
    sf_leaves Q hQ [sfFloorSpec, sfFloor]

public theorem sf_ceil_wp (Γ : Env) (hFl : Γ.Has "sf_floor" sfFloorSpec) :
    ∀ xs m Q X, sfCeilSpec xs m Q X → Func.wp Γ sf_ceil.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_ceil, sf_ceil_body]
  sym =>
    fsteps
    · sf_leaves Q hQ [sfCeilSpec, sfCeil]
    · fcall hFl
      fsteps
      sf_leaves Q hQ [sfCeilSpec, sfCeil]

public theorem sf_round_wp (Γ : Env) :
    ∀ xs m Q X, sfRoundSpec xs m Q X → Func.wp Γ sf_round.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_round, sf_round_body]
  sym =>
    fsteps
    sf_leaves Q hQ [sfRoundSpec, sfRound]

/-! ## 4. Integer Conversions & 128-Bit Multiply Helpers -/

public theorem sf_to_u64_wp (Γ : Env) :
    ∀ xs m Q X, sfToU64Spec xs m Q X → Func.wp Γ sf_to_u64.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_to_u64, sf_to_u64_body]
  sym =>
    fsteps
    sf_leaves Q hQ [sfToU64Spec, sfToU64]

public theorem sf_to_i64_wp (Γ : Env) :
    ∀ xs m Q X, sfToI64Spec xs m Q X → Func.wp Γ sf_to_i64.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_to_i64, sf_to_i64_body]
  sym =>
    fsteps
    sf_leaves Q hQ [sfToI64Spec, sfToI64]

public theorem sf_of_u64_wp (Γ : Env)
    (hShr : Γ.Has "sf_shr_sticky" sfShrStickySpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfOfU64Spec xs m Q X → Func.wp Γ sf_of_u64.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_u64, sf_of_u64_body]
  let msb := 63#64 - a.clz
  let sig56 :=
    if msb ≤ 55#64 then a <<< ((55#64 - msb).toNat % 64) else sfShrSticky a (msb - 55#64)
  sym =>
    fsteps_nogrp
    · sf_leaves Q hQ [sfOfU64Spec, sfOfU64]
    · fjoin_same (fun v : BitVec 64 => v = sig56)
      · fsteps_nogrp
        fcall hRp
        fsteps
        tactic =>
          dsimp only [sfOfU64Spec, sfPureSpec1, sfOfU64] at hQ
          dsimp only [msb, sig56] at *
          sf_leaf hQ
      · fsteps_nogrp
        · tactic => dsimp only [msb, sig56]; sf_leaf
        · fcall hShr
          fsteps
          tactic => dsimp only [msb, sig56]; sf_leaf

public theorem sf_mul192x64_wp (Γ : Env) :
    ∀ xs m Q X, sfMul192x64Spec xs m Q X → Func.wp Γ sf_mul192x64.body xs m Q X := by
  rintro ⟨a2, a1, a0, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_mul192x64, sf_mul192x64_body, sfMul192x64Spec, sfPureSpec4_4,
    sfMul192x64, sfUmulHi64, sfAddc64] at hQ ⊢
  sym =>
    fsteps

public theorem sf_mul192_norm_wp (Γ : Env)
    (hMul64 : Γ.Has "sf_mul192x64" sfMul192x64Spec) :
    ∀ xs m Q X, sfMul192NormSpec xs m Q X → Func.wp Γ sf_mul192_norm.body xs m Q X := by
  rintro ⟨a2, a1, a0, b2, b1, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_mul192_norm, sf_mul192_norm_body]
  sym =>
    fsteps_nogrp
    fcall hMul64
    fsteps_nogrp
    fcall hMul64
    fsteps_nogrp
    fcall hMul64
    ftactic =>
      dsimp only [sfMul192NormSpec, sfPureSpec6_4] at hQ
      unfold sfMul192Norm at hQ
      generalize sfMul192x64 a2 a1 a0 b0 = h at hQ ⊢
      generalize sfMul192x64 a2 a1 a0 b1 = v at hQ ⊢
      generalize sfMul192x64 a2 a1 a0 b2 = w at hQ ⊢
      dsimp only [sfAddc64] at hQ
    fsteps
    all_goals sf_leaf hQ

/-! ## 5. Arithmetic (`sf_add`, `sf_mul`, `sf_div`) & Dispatchers (`lcnf_float_*`) -/

private theorem sfAdd_body_eq {a b : BitVec 64}
    (hfa : ¬((0x7FF0000000000000#64 : BitVec 64).toNat < (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat))
    (hfb : ¬((0x7FF0000000000000#64 : BitVec 64).toNat < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat))
    (hia : ¬((a &&& 0x7FFFFFFFFFFFFFFF#64) = 0x7FF0000000000000#64))
    (hib : ¬((b &&& 0x7FFFFFFFFFFFFFFF#64) = 0x7FF0000000000000#64))
    (hza : ¬((a &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64))
    (hzb : ¬((b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64)) :
    let absA := a &&& sfAbsMask
    let absB := b &&& sfAbsMask
    let sa0 := a >>> 63
    let sb0 := b >>> 63
    let a1 := if absA < absB then b else a
    let b1 := if absA < absB then a else b
    let sa := if absA < absB then sb0 else sa0
    let sb := if absA < absB then sa0 else sb0
    let ea := (a1 >>> 52) &&& 0x7FF#64
    let eb := (b1 >>> 52) &&& 0x7FF#64
    let fa := a1 &&& sfFracMask
    let fb := b1 &&& sfFracMask
    let ma := if ea == 0#64 then fa <<< 3 else ((1#64 <<< 52) ||| fa) <<< 3
    let mb0 := if eb == 0#64 then fb <<< 3 else ((1#64 <<< 52) ||| fb) <<< 3
    let effEa := if ea == 0#64 then 1#64 else ea
    let effEb := if eb == 0#64 then 1#64 else eb
    let mb := sfShrSticky mb0 (effEa - effEb)
    sfAdd a b =
      if sa == sb then
        let sum0 := ma + mb
        let exp1 := if (1#64 <<< 56) ≤ sum0 then effEa + 1#64 else effEa
        let sum1 := if (1#64 <<< 56) ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1#64) else sum0
        sfRoundPack sa exp1 sum1
      else
        let d := ma - mb
        if d == 0#64 then 0#64
        else
          let lz := d.clz
          if lz ≤ 8#64 then sfRoundPack sa effEa d
          else
            let sh := lz - 8#64
            if sh < effEa then sfRoundPack sa (effEa - sh) (d <<< (sh.toNat % 64))
            else sfRoundPack sa 1#64 (d <<< ((effEa - 1#64).toNat % 64)) := by
  have hfa' : ¬(sfPosInf < (a &&& sfAbsMask)) := mt BitVec.lt_def.mp hfa
  have hfb' : ¬(sfPosInf < (b &&& sfAbsMask)) := mt BitVec.lt_def.mp hfb
  have hia' : ((a &&& sfAbsMask) == sfPosInf) = false := beq_false_of_ne hia
  have hib' : ((b &&& sfAbsMask) == sfPosInf) = false := beq_false_of_ne hib
  have hza' : ((a &&& sfAbsMask) == 0#64) = false := beq_false_of_ne hza
  have hzb' : ((b &&& sfAbsMask) == 0#64) = false := beq_false_of_ne hzb
  unfold sfAdd
  dsimp only
  rw [ite_false_eq (Bool.or_eq_false_iff.mpr ⟨decide_eq_false hfa', decide_eq_false hfb'⟩),
      ite_false_eq hia', ite_false_eq hib',
      ite_false_eq (Bool.and_eq_false_iff.mpr (.inl hza')),
      ite_false_eq hza', ite_false_eq hzb', ite_quad_eq, ite_pair_eq]

public theorem sf_add_wp (Γ : Env)
    (hShr : Γ.Has "sf_shr_sticky" sfShrStickySpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfAddSpec xs m Q X → Func.wp Γ sf_add.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_add, sf_add_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfAddSpec, sfAdd]
    fjoin0_same (¬((a &&& 0x7FFFFFFFFFFFFFFF) = 0 ∧ (b &&& 0x7FFFFFFFFFFFFFFF) = 0))
    · fsteps_nogrp
      all_goals ftactic => try (
        have : ¬((b &&& 0x7FFFFFFFFFFFFFFF) = 0) := fun hb => ‹¬(_ ∧ _)› ⟨‹_›, hb⟩)
      sf_leaves Q hQ [sfAddSpec, sfAdd]
      fjoin_same (fun (a1, b1, sa, sb, ()) =>
        a1 = (if (a &&& 0x7FFFFFFFFFFFFFFF#64) < (b &&& 0x7FFFFFFFFFFFFFFF#64) then b else a) ∧
        b1 = (if (a &&& 0x7FFFFFFFFFFFFFFF#64) < (b &&& 0x7FFFFFFFFFFFFFFF#64) then a else b) ∧
        sa = (if (a &&& 0x7FFFFFFFFFFFFFFF#64) < (b &&& 0x7FFFFFFFFFFFFFFF#64) then b >>> 63
              else a >>> 63) ∧
        sb = (if (a &&& 0x7FFFFFFFFFFFFFFF#64) < (b &&& 0x7FFFFFFFFFFFFFFF#64) then a >>> 63
              else b >>> 63))
      · ftactic =>
          rename_i ha1 hb1 hsa hsb
          dsimp only [sfAddSpec, sfPureSpec2] at hQ
          rw [sfAdd_body_eq ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›] at hQ
          unfold sfAbsMask sfFracMask at hQ
          dsimp only at hQ
          with_reducible_and_instances rw [← ha1, ← hb1, ← hsa, ← hsb] at hQ
          clear ha1 hb1 hsa hsb
        fsteps_nogrp
        fjoin_same (fun ma : BitVec 64 =>
          ma = if ((a1 >>> 52) &&& 0x7FF#64) == 0#64 then (a1 &&& 0x000FFFFFFFFFFFFF#64) <<< 3
               else ((1#64 <<< 52) ||| (a1 &&& 0x000FFFFFFFFFFFFF#64)) <<< 3)
        · fjoin_same (fun mb0 : BitVec 64 =>
            mb0 = if ((b1 >>> 52) &&& 0x7FF#64) == 0#64 then (b1 &&& 0x000FFFFFFFFFFFFF#64) <<< 3
                  else ((1#64 <<< 52) ||| (b1 &&& 0x000FFFFFFFFFFFFF#64)) <<< 3)
          · fjoin_same (fun effEa : BitVec 64 =>
              effEa = if ((a1 >>> 52) &&& 0x7FF#64) == 0#64 then 1#64
                      else (a1 >>> 52) &&& 0x7FF#64)
            · fjoin_same (fun effEb : BitVec 64 =>
                effEb = if ((b1 >>> 52) &&& 0x7FF#64) == 0#64 then 1#64
                        else (b1 >>> 52) &&& 0x7FF#64)
              · ftactic =>
                  rename_i _ hma _ hmb0 _ heffEa _ heffEb
                  with_reducible_and_instances rw [← hma, ← hmb0, ← heffEa, ← heffEb] at hQ
                  clear hma hmb0 heffEa heffEb
                fsteps_nogrp
                fcall hShr
                fsteps_nogrp
                · fjoin_same (fun (sum1, exp1, ()) =>
                    sum1 = (if (1#64 <<< 56) ≤ ma + sfShrSticky mb0 (effEa - effEb) then
                              ((ma + sfShrSticky mb0 (effEa - effEb)) >>> 1) |||
                              ((ma + sfShrSticky mb0 (effEa - effEb)) &&& 1#64)
                            else ma + sfShrSticky mb0 (effEa - effEb)) ∧
                    exp1 = (if (1#64 <<< 56) ≤ ma + sfShrSticky mb0 (effEa - effEb) then
                              effEa + 1#64
                            else effEa))
                  · ftactic =>
                      rename_i _ hsum1 hexp1
                      with_reducible_and_instances rw [← hsum1, ← hexp1] at hQ
                      clear hsum1 hexp1
                    fcall hRp
                    fsteps
                    sf_leaf hQ
                  · fsteps
                    all_goals tactic => clear hQ; sf_leaf
                · sf_leaf hQ
                · fcall hRp
                  fsteps
                  sf_leaf hQ
                · fcall hRp
                  fsteps
                  sf_leaf hQ
                · fcall hRp
                  fsteps
                  sf_leaf hQ
              · fsteps
                all_goals sf_leaf
            · fsteps
              all_goals sf_leaf
          · fsteps
            all_goals sf_leaf
        · fsteps
          all_goals sf_leaf
      · fsteps
        try all_goals sf_leaf
    · fsteps
      sf_leaves Q hQ [sfAddSpec, sfAdd]
      all_goals sf_leaf

private theorem sfMul_body_eq {a b : BitVec 64}
    (hfa : ¬((0x7FF0000000000000#64 : BitVec 64).toNat < (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat))
    (hfb : ¬((0x7FF0000000000000#64 : BitVec 64).toNat < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat))
    (hia : ¬((a &&& 0x7FFFFFFFFFFFFFFF#64) = 0x7FF0000000000000#64))
    (hib : ¬((b &&& 0x7FFFFFFFFFFFFFFF#64) = 0x7FF0000000000000#64))
    (hza : ¬((a &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64))
    (hzb : ¬((b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64)) :
    let s := (a ^^^ b) >>> 63
    let eaRaw := (a >>> 52) &&& 0x7FF#64
    let ebRaw := (b >>> 52) &&& 0x7FF#64
    let fa := a &&& sfFracMask
    let fb := b &&& sfFracMask
    let ea := if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64
    let ma := if eaRaw == 0#64 then fa <<< (fa.clz.toNat % 64) else ((1#64 <<< 52) ||| fa) <<< 11
    let eb := if ebRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fb.clz - 11#64) else ebRaw - 1023#64
    let mb := if ebRaw == 0#64 then fb <<< (fb.clz.toNat % 64) else ((1#64 <<< 52) ||| fb) <<< 11
    let lo := ma * mb
    let hi := sfUmulHi64 ma mb
    let exp0 := ea + eb + 1023#64
    let exp1 := if (1#64 <<< 63) ≤ hi then exp0 + 1#64 else exp0
    let sig56 :=
      if (1#64 <<< 63) ≤ hi then
        (hi >>> 8) ||| (if (hi &&& 0xFF#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
      else
        (hi >>> 7) ||| (if (hi &&& 0x7F#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
    sfMul a b = sfRoundPack s exp1 sig56 := by
  have hfa' : ¬(sfPosInf < (a &&& sfAbsMask)) := mt BitVec.lt_def.mp hfa
  have hfb' : ¬(sfPosInf < (b &&& sfAbsMask)) := mt BitVec.lt_def.mp hfb
  have hia' : ((a &&& sfAbsMask) == sfPosInf) = false := beq_false_of_ne hia
  have hib' : ((b &&& sfAbsMask) == sfPosInf) = false := beq_false_of_ne hib
  have hza' : ((a &&& sfAbsMask) == 0#64) = false := beq_false_of_ne hza
  have hzb' : ((b &&& sfAbsMask) == 0#64) = false := beq_false_of_ne hzb
  unfold sfMul
  dsimp only
  rw [ite_false_eq (Bool.or_eq_false_iff.mpr ⟨decide_eq_false hfa', decide_eq_false hfb'⟩),
      ite_false_eq hia', ite_false_eq hib',
      ite_false_eq (Bool.or_eq_false_iff.mpr ⟨hza', hzb'⟩),
      ite_pair_eq, ite_pair_eq, ite_pair_eq]

public theorem sf_mul_wp (Γ : Env) (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfMulSpec xs m Q X → Func.wp Γ sf_mul.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_mul, sf_mul_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfMulSpec, sfMul]
    fjoin0_same ((a &&& 0x7FFFFFFFFFFFFFFF) = 0 ∨ (b &&& 0x7FFFFFFFFFFFFFFF) = 0)
    · fsteps
      sf_leaves Q hQ [sfMulSpec, sfMul]
    · fsteps_nogrp
      · sf_leaf
      · sf_leaf
      · fjoin_same (fun (ea, ma, ()) =>
          ea = (if ((a >>> 52) &&& 0x7FF#64) == 0#64 then
                  BitVec.ofInt 64 (-1022) - ((a &&& 0x000FFFFFFFFFFFFF#64).clz - 11#64)
                else ((a >>> 52) &&& 0x7FF#64) - 1023#64) ∧
          ma = (if ((a >>> 52) &&& 0x7FF#64) == 0#64 then
                  (a &&& 0x000FFFFFFFFFFFFF#64) <<<
                    ((a &&& 0x000FFFFFFFFFFFFF#64).clz.toNat % 64)
                else ((1#64 <<< 52) ||| (a &&& 0x000FFFFFFFFFFFFF#64)) <<< 11))
        · ftactic =>
            rename_i _ hea hma
            dsimp only [sfMulSpec, sfPureSpec2] at hQ
            rw [sfMul_body_eq ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›] at hQ
            unfold sfFracMask at hQ
            with_reducible_and_instances rw [← hea, ← hma] at hQ
            clear hea hma
          fsteps_nogrp
          fjoin_same (fun (eb, mb, ()) =>
            eb = (if ((b >>> 52) &&& 0x7FF#64) == 0#64 then
                    BitVec.ofInt 64 (-1022) - ((b &&& 0x000FFFFFFFFFFFFF#64).clz - 11#64)
                  else ((b >>> 52) &&& 0x7FF#64) - 1023#64) ∧
            mb = (if ((b >>> 52) &&& 0x7FF#64) == 0#64 then
                    (b &&& 0x000FFFFFFFFFFFFF#64) <<<
                      ((b &&& 0x000FFFFFFFFFFFFF#64).clz.toNat % 64)
                  else ((1#64 <<< 52) ||| (b &&& 0x000FFFFFFFFFFFFF#64)) <<< 11))
          · ftactic =>
              rename_i _ heb hmb
              with_reducible_and_instances rw [← heb, ← hmb] at hQ
              clear heb hmb
            fsteps_nogrp
            fjoin_same (fun (exp1, sig56, ()) =>
              exp1 = (if (1#64 <<< 63) ≤ BitVec.ofNat 64 (ma.toNat * mb.toNat / 2 ^ 64) then
                        ea + eb + 1023#64 + 1#64
                      else ea + eb + 1023#64) ∧
              sig56 =
                (if (1#64 <<< 63) ≤ BitVec.ofNat 64 (ma.toNat * mb.toNat / 2 ^ 64) then
                   (BitVec.ofNat 64 (ma.toNat * mb.toNat / 2 ^ 64) >>> 8) |||
                     (if (BitVec.ofNat 64 (ma.toNat * mb.toNat / 2 ^ 64) &&& 0xFF#64) != 0#64 ||
                         ma * mb != 0#64 then 1#64 else 0#64)
                 else
                   (BitVec.ofNat 64 (ma.toNat * mb.toNat / 2 ^ 64) >>> 7) |||
                     (if (BitVec.ofNat 64 (ma.toNat * mb.toNat / 2 ^ 64) &&& 0x7F#64) != 0#64 ||
                         ma * mb != 0#64 then 1#64 else 0#64)))
            · ftactic =>
                rename_i _ hexp1 hsig56
                unfold sfUmulHi64 at hQ
                with_reducible_and_instances rw [← hexp1, ← hsig56] at hQ
                clear hexp1 hsig56
              fcall hRp
              fsteps
            · fsteps
              all_goals sf_leaf
          · fsteps
            all_goals sf_leaf
        · fsteps
          all_goals sf_leaf

public theorem sf_div_wp (Γ : Env) (hDivEx : Γ.Has "sf_div_u64_exact" sfDivU64ExactSpec) :
    ∀ xs m Q X, sfDivSpec xs m Q X → Func.wp Γ sf_div.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_div, sf_div_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfDivSpec, sfDiv]
    fjoin_same (fun num : BitVec 64 =>
      num = if ((a >>> 52) &&& 0x7FF#64) == 0#64 then a &&& 0x000FFFFFFFFFFFFF#64
            else (1#64 <<< 52) ||| (a &&& 0x000FFFFFFFFFFFFF#64))
    · fjoin_same (fun ea : BitVec 64 =>
        ea = if ((a >>> 52) &&& 0x7FF#64) == 0#64 then BitVec.ofInt 64 (-1074)
             else ((a >>> 52) &&& 0x7FF#64) - 1075#64)
      · fjoin_same (fun den : BitVec 64 =>
          den = if ((b >>> 52) &&& 0x7FF#64) == 0#64 then b &&& 0x000FFFFFFFFFFFFF#64
                else (1#64 <<< 52) ||| (b &&& 0x000FFFFFFFFFFFFF#64))
        · fjoin_same (fun eb : BitVec 64 =>
            eb = if ((b >>> 52) &&& 0x7FF#64) == 0#64 then BitVec.ofInt 64 (-1074)
                 else ((b >>> 52) &&& 0x7FF#64) - 1075#64)
          · fsteps_nogrp
            fcall hDivEx
            fsteps
            sf_leaves Q hQ [sfDivSpec, sfDiv]
          · fsteps
            all_goals sf_leaf
        · fsteps
          all_goals sf_leaf
      · fsteps
        try all_goals sf_leaf
    · fsteps
      all_goals sf_leaf

public theorem sf_of_sci_u64_wp (Γ : Env)
    (hSm : Γ.Has "sf_of_sci_small" sfOfSciSmallSpec)
    (hLg : Γ.Has "sf_of_sci_large" sfOfSciLargeSpec) :
    ∀ xs m Q X, sfOfSciU64Spec xs m Q X → Func.wp Γ sf_of_sci_u64.body xs m Q X := by
  rintro ⟨mv, neg, ev, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_sci_u64, sf_of_sci_u64_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfOfSciU64Spec, sfOfSciU64]
    fjoin0_same (¬(neg = 0 ∧ (310 : BitVec 64).toNat < ev.toNat))
    · fjoin0_same (¬(¬(neg = 0) ∧ (345 : BitVec 64).toNat < ev.toNat))
      · fsteps_nogrp
        · ftactic =>
            have : ¬((310 : BitVec 64).toNat < ev.toNat) := by wnf_omega
            have : ¬((345 : BitVec 64).toNat < ev.toNat) := by wnf_omega
          fcall hSm
          fsteps
          sf_leaves Q hQ [sfOfSciU64Spec, sfOfSciU64]
        · fcall hLg
          fsteps
          sf_leaves Q hQ [sfOfSciU64Spec, sfOfSciU64]
      · fsteps
        sf_leaves Q hQ [sfOfSciU64Spec, sfOfSciU64]
        all_goals sf_leaf
    · fsteps
      sf_leaves Q hQ [sfOfSciU64Spec, sfOfSciU64]
      all_goals sf_leaf

public theorem lcnf_float_bin_wp (Γ : Env)
    (hAdd : Γ.Has "sf_add" sfAddSpec) (hSub : Γ.Has "sf_sub" sfSubSpec)
    (hMul : Γ.Has "sf_mul" sfMulSpec) (hDiv : Γ.Has "sf_div" sfDivSpec)
    (hBeq : Γ.Has "sf_beq" sfBeqSpec) (hLt : Γ.Has "sf_lt" sfLtSpec)
    (hLe : Γ.Has "sf_le" sfLeSpec) (hMin : Γ.Has "sf_fmin" sfFminSpec)
    (hMax : Γ.Has "sf_fmax" sfFmaxSpec) :
    ∀ xs m Q X, lcnfFloatBinSpec xs m Q X → Func.wp Γ lcnf_float_bin.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_float_bin, lcnf_float_bin_body]
  sym =>
    fsteps
    all_goals try (fcall; fsteps; ftactic => try (subst op; exact hPre))
    tactic =>
      dsimp only [lcnfFloatBinSpec, sfBinOpSupported, sfPanicCode] at hPre
      sf_leaf hPre

public theorem lcnf_float_un_wp (Γ : Env)
    (hSqrt : Γ.Has "sf_sqrt" sfSqrtSpec) (hFl : Γ.Has "sf_floor" sfFloorSpec)
    (hCe : Γ.Has "sf_ceil" sfCeilSpec) (hRd : Γ.Has "sf_round" sfRoundSpec)
    (hToU : Γ.Has "sf_to_u64" sfToU64Spec) (hOfU : Γ.Has "sf_of_u64" sfOfU64Spec)
    (hToI : Γ.Has "sf_to_i64" sfToI64Spec) :
    ∀ xs m Q X, lcnfFloatUnSpec xs m Q X → Func.wp Γ lcnf_float_un.body xs m Q X := by
  rintro ⟨rt, op, a, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_float_un, lcnf_float_un_body]
  sym =>
    fsteps
    all_goals try (fcall; fsteps; ftactic => try (subst op; exact hPre))
    all_goals ftactic => try (
      guard_target = Q _ _
      have hSup : sfUnOpSupported op = true := by subst op; rfl
      dsimp only [lcnfFloatUnSpec] at hPre
      simp only [hSup, ↓reduceIte] at hPre
      clear hSup
      subst op
      unfold sfFloatUn at hPre
      dsimp only [sfNeg, sfAbs, sfIsNaN, sfIsInf, sfIsFinite,
        sfAbsMask, sfPosInf, sfSignMask] at hPre
      sf_leaf hPre)
    tactic =>
      dsimp only [lcnfFloatUnSpec, sfUnOpSupported, sfPanicCode] at hPre
      sf_leaf hPre

public theorem lcnf_float_of_sci_wp (Γ : Env) (hSci : Γ.Has "sf_of_sci_u64" sfOfSciU64Spec) :
    ∀ xs m Q X, lcnfFloatOfSciSpec xs m Q X → Func.wp Γ lcnf_float_of_sci.body xs m Q X := by
  rintro ⟨rt, mv, neg, ev, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_float_of_sci, lcnf_float_of_sci_body]
  sym =>
    fsteps
    all_goals try (fcall hSci; fsteps)
    all_goals tactic =>
      dsimp only [lcnfFloatOfSciSpec, sfFloatOfSci, sfPanicCode] at hPre
      sf_leaf hPre

/-! ## 6. Loop Proofs (`sf_div_u64_exact`, `sf_sqrt`, `sf_of_sci_small`, `sf_of_sci_large`) -/

private theorem sfDivU64Exact_eq (sign num den extraExp : BitVec 64) :
    let lzn := num.clz
    let lzd := den.clz
    let n := num <<< (lzn.toNat % 64)
    let d := den <<< (lzd.toNat % 64)
    let exp0 := 1023#64 + extraExp + lzd - lzn
    let exp1 := if d ≤ n then exp0 else exp0 - 1#64
    let rem0 := if d ≤ n then n - d else (n <<< 1) - d
    let p := sfDivLoop d 54 rem0 1#64
    sfDivU64Exact sign num den extraExp =
      sfRoundPack sign exp1 ((p.2 <<< 1) ||| (if p.1 != 0#64 then 1#64 else 0#64)) := by
  dsimp only
  unfold sfDivU64Exact
  simp only [ite_pair_fst, ite_pair_snd]

public theorem sf_div_u64_exact_wp (Γ : Env) (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfDivU64ExactSpec xs m Q X → Func.wp Γ sf_div_u64_exact.body xs m Q X := by
  rintro ⟨sign, num, den, extraExp, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_div_u64_exact, sf_div_u64_exact_body]
  let lzn := num.clz
  let lzd := den.clz
  let n := num <<< (lzn.toNat % 64)
  let d := den <<< (lzd.toNat % 64)
  let exp0 := 1023#64 + extraExp + lzd - lzn
  let exp1 := if d ≤ n then exp0 else exp0 - 1#64
  let rem0 := if d ≤ n then n - d else (n <<< 1) - d
  sym =>
    fsteps_nogrp
    fjoin_same (fun (e1, r0, ()) => e1 = exp1 ∧ r0 = rem0)
    · ftactic =>
        rename_i _ he1 hr0
        dsimp only [exp1, rem0, exp0, n, d, lzn, lzd] at he1 hr0
        dsimp only [sfDivU64ExactSpec, sfPureSpec4] at hQ
        rw [sfDivU64Exact_eq, ← he1, ← hr0] at hQ
        clear he1 hr0
      floop_inv
        (fun (rem, q, i, ()) =>
          i.toNat ≤ 54 ∧ sfDivLoop d (54 - i.toNat) rem q = sfDivLoop d 54 r0 1#64)
        (fun (_, _, i, ()) => 54 - i.toNat)
      · fsteps
        tactic => rfl
      · fsteps_nogrp
        · fjoin_same (fun (r1, q1, ()) =>
            r1 = (sfDivStep d rem q).1 ∧ q1 = (sfDivStep d rem q).2)
          · fsteps
            all_goals tactic =>
              first
              | wnf_omega
              | (have hlt : i.toNat < 54 := by wnf_omega
                 have hadd : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                 rw [hadd]
                 try refine ⟨by omega, ?_⟩
                 try rw [‹r1 = _›, ‹q1 = _›]
                 have hsub : 54 - i.toNat = (54 - (i.toNat + 1)) + 1 := by omega
                 have hinv := ‹sfDivLoop d (54 - i.toNat) rem q = _›
                 rw [hsub] at hinv
                 exact hinv)
          · fsteps
            all_goals tactic => dsimp only [sfDivStep, d, lzd]; sf_leaf
        · ftactic =>
            have h0 : 54 - i.toNat = 0 := by wnf_omega
            have hinv := ‹sfDivLoop d (54 - i.toNat) rem q = _›
            rw [h0] at hinv
            change (rem, q) = _ at hinv
            rw [← hinv] at hQ
          fjoin_same (fun st : BitVec 64 => st = if rem != 0#64 then 1#64 else 0#64)
          · fsteps_nogrp
            fcall hRp
            fsteps
            sf_leaf hQ
          · fsteps
            all_goals sf_leaf
    · fsteps
      all_goals tactic => dsimp only [exp1, rem0, exp0, n, d, lzn, lzd]; sf_leaf

private theorem sfSqrt_body_eq {a : BitVec 64}
    (hfa : ¬((0x7FF0000000000000#64 : BitVec 64).toNat < (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat))
    (hza : ¬((a &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64))
    (hpos : (a >>> 63) = 0#64)
    (hia : ¬((a &&& 0x7FFFFFFFFFFFFFFF#64) = 0x7FF0000000000000#64)) :
    let eaRaw := (a >>> 52) &&& 0x7FF#64
    let fa := a &&& sfFracMask
    let ea :=
      if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64
    let ma0 :=
      if eaRaw == 0#64 then fa <<< ((fa.clz - 11#64).toNat % 64) else (1#64 <<< 52) ||| fa
    let eAdj0 := ea + 1074#64
    let eAdj1 := if (eAdj0 &&& 1#64) != 0#64 then eAdj0 - 1#64 else eAdj0
    let ma1 := if (eAdj0 &&& 1#64) != 0#64 then ma0 <<< 1 else ma0
    let exp := (eAdj1 >>> 1) + 486#64
    let p := sfSqrtLoop ma1 0 55 0#64 0#64
    sfSqrt a = sfRoundPack 0#64 exp ((p.1 <<< 1) ||| (if p.2 != 0#64 then 1#64 else 0#64)) := by
  have hfa' : ¬(sfPosInf < (a &&& sfAbsMask)) := mt BitVec.lt_def.mp hfa
  have hza' : (a &&& sfAbsMask) ≠ 0#64 := hza
  have hia' : (a &&& sfAbsMask) ≠ sfPosInf := hia
  have hposF : ((a >>> 63) != 0#64) = false := by simp [hpos]
  dsimp only
  unfold sfSqrt
  simp only [hfa', ↓reduceIte, beq_false_of_ne hza', hposF,
    beq_false_of_ne hia', Bool.false_eq_true, ite_pair_fst, ite_pair_snd]

public theorem sf_sqrt_wp (Γ : Env) (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfSqrtSpec xs m Q X → Func.wp Γ sf_sqrt.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_sqrt, sf_sqrt_body]
  sym =>
    fsteps_nogrp
    sf_leaves Q hQ [sfSqrtSpec, sfSqrt]
    fjoin_same (fun (ea, ma0, ()) =>
      ea = (if ((a >>> 52) &&& 0x7FF#64) == 0#64 then
              BitVec.ofInt 64 (-1022) - ((a &&& 0x000FFFFFFFFFFFFF#64).clz - 11#64)
            else ((a >>> 52) &&& 0x7FF#64) - 1023#64) ∧
      ma0 = (if ((a >>> 52) &&& 0x7FF#64) == 0#64 then
               (a &&& 0x000FFFFFFFFFFFFF#64) <<<
                 (((a &&& 0x000FFFFFFFFFFFFF#64).clz - 11#64).toNat % 64)
             else (1#64 <<< 52) ||| (a &&& 0x000FFFFFFFFFFFFF#64)))
    · ftactic =>
        rename_i _ hea hma0
        dsimp only [sfSqrtSpec, sfPureSpec1] at hQ
        rw [sfSqrt_body_eq ‹_› ‹_› ‹_› ‹_›] at hQ
        unfold sfFracMask at hQ
        with_reducible_and_instances rw [← hea, ← hma0] at hQ
        clear hea hma0
      fsteps_nogrp
      fjoin_same (fun (ma1, eAdj1, ()) =>
        ma1 = (if ((ea + 1074#64) &&& 1#64) != 0#64 then ma0 <<< 1 else ma0) ∧
        eAdj1 = (if ((ea + 1074#64) &&& 1#64) != 0#64 then (ea + 1074#64) - 1#64
                 else ea + 1074#64))
      · ftactic =>
          rename_i _ hma1 heAdj1
          with_reducible_and_instances rw [← heAdj1, ← hma1] at hQ
          clear heAdj1 hma1
          generalize hsqrtRes : sfSqrtLoop ma1 0 55 0#64 0#64 = sqrtRes at hQ
        fsteps_nogrp
        floop_inv
          (fun (q, rem, i, ()) =>
            i.toNat ≤ 55 ∧ sfSqrtLoop ma1 i.toNat (55 - i.toNat) q rem = sqrtRes)
          (fun (_, _, i, ()) => 55 - i.toNat)
        · fsteps
          all_goals tactic => first | wnf_omega | exact hsqrtRes
        · fsteps_nogrp
          · fjoin_same (fun b2 : BitVec 64 =>
              b2 = if i < 27#64 then (ma1 >>> ((52#64 - 2#64 * i).toNat % 64)) &&& 3#64
                   else 0#64)
            · fsteps_nogrp
              fjoin_same (fun (q1, r1, ()) =>
                q1 = (sfSqrtStep ma1 i.toNat q rem).1 ∧
                r1 = (sfSqrtStep ma1 i.toNat q rem).2)
              · fsteps
                all_goals tactic =>
                  first
                  | wnf_omega
                  | (have hlt : i.toNat < 55 := by wnf_omega
                     have hadd : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                     rw [hadd]
                     try refine ⟨by omega, ?_⟩
                     try rw [‹q1 = _›, ‹r1 = _›]
                     have hsub : 55 - i.toNat = (55 - (i.toNat + 1)) + 1 := by omega
                     have hinv := ‹sfSqrtLoop ma1 i.toNat (55 - i.toNat) q rem = _›
                     rw [hsub] at hinv
                     exact hinv)
              · fsteps
                all_goals tactic =>
                  rename_i hb2
                  dsimp only [sfSqrtStep]
                  rw [show (27 : Nat) = (27#64 : BitVec 64).toNat from rfl, bv64_ofNat_toNat i]
                  simp only [sf_bv_lt_eq] at hb2
                  rw [← hb2]
                  clear hb2
                  sf_leaf
            · fsteps
              all_goals sf_leaf
          · ftactic =>
              have h0 : 55 - i.toNat = 0 := by wnf_omega
              have hinv := ‹sfSqrtLoop ma1 i.toNat (55 - i.toNat) q rem = sqrtRes›
              rw [h0] at hinv
              change (q, rem) = sqrtRes at hinv
              rw [← hinv] at hQ
              clear hsqrtRes hinv h0
            fjoin_same (fun st : BitVec 64 => st = if rem != 0#64 then 1#64 else 0#64)
            · fsteps_nogrp
              fcall hRp
              tactic =>
                rw [wp_ret]
                dsimp only [vals, Arg.val]
                rw [‹st = _›]
                exact hQ
            · fsteps
              all_goals sf_leaf
      · fsteps
        all_goals sf_leaf
    · fsteps
      all_goals sf_leaf

private theorem sfOfSciSmall_pos_eq {mv neg ev : BitVec 64} (hpos : neg = 0#64) :
    let p5 := sfPow5Loop ev.toNat 1#64
    let lo0 := mv * p5
    let hi0 := sfUmulHi64 mv p5
    let hi1 := if hi0 != 0#64 then
        if hi0.clz != 0#64 then
          (hi0 <<< (hi0.clz.toNat % 64)) ||| (lo0 >>> ((64#64 - hi0.clz).toNat % 64))
        else hi0
      else lo0 <<< (lo0.clz.toNat % 64)
    let lo1 := if hi0 != 0#64 then
        if hi0.clz != 0#64 then lo0 <<< (hi0.clz.toNat % 64) else lo0
      else 0#64
    let exp1 := if hi0 != 0#64 then 1023#64 + ev + 127#64 - hi0.clz
      else 1023#64 + ev + 63#64 - lo0.clz
    sfOfSciSmall mv neg ev =
      sfRoundPack 0#64 exp1
        ((hi1 >>> 8) ||| (if (hi1 &&& 0xFF#64) != 0#64 || lo1 != 0#64 then 1#64 else 0#64)) := by
  have hposF : (neg != 0#64) = false := by simp [hpos]
  dsimp only
  unfold sfOfSciSmall
  simp only [hposF, Bool.false_eq_true, ↓reduceIte, ite_pair_fst, ite_pair_snd]

public theorem sf_of_sci_small_wp (Γ : Env)
    (hDivEx : Γ.Has "sf_div_u64_exact" sfDivU64ExactSpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfOfSciSmallSpec xs m Q X → Func.wp Γ sf_of_sci_small.body xs m Q X := by
  rintro ⟨mv, neg, ev, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_sci_small, sf_of_sci_small_body]
  sym =>
    fsteps_nogrp
    floop_inv
      (fun (p5, i, ()) =>
        i.toNat ≤ ev.toNat ∧ sfPow5Loop (ev.toNat - i.toNat) p5 = sfPow5Loop ev.toNat 1#64)
      (fun (_, i, ()) => ev.toNat - i.toNat)
    · fsteps
      tactic => exact ⟨Nat.zero_le _, rfl⟩
    · fsteps_nogrp
      · tactic => wnf_omega
      · tactic =>
          have hlt : i.toNat < ev.toNat := by wnf_omega
          have hadd : (i + 1).toNat = i.toNat + 1 := by wnf_omega
          rw [hadd]
          refine ⟨by omega, ?_⟩
          have hsub : ev.toNat - i.toNat = (ev.toNat - (i.toNat + 1)) + 1 := by omega
          have hinv := ‹sfPow5Loop (ev.toNat - i.toNat) p5 = _›
          rw [hsub] at hinv
          exact hinv
      · fcall hDivEx
        fsteps
        tactic =>
          have h0 : ev.toNat - i.toNat = 0 := by wnf_omega
          have hinv := ‹sfPow5Loop (ev.toNat - i.toNat) p5 = _›
          rw [h0] at hinv
          change p5 = _ at hinv
          dsimp only [sfOfSciSmallSpec, sfPureSpec3, sfOfSciSmall] at hQ
          rw [← hinv] at hQ
          clear hinv h0
          sf_leaf hQ
      · fjoin_same (fun (lo1, hi1, exp1, ()) =>
          lo1 = (if BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64) != 0#64 then
                   if (BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)).clz != 0#64 then
                     (mv * p5) <<<
                       ((BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)).clz.toNat % 64)
                   else mv * p5
                 else 0#64) ∧
          hi1 = (if BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64) != 0#64 then
                   if (BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)).clz != 0#64 then
                     (BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64) <<<
                       ((BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)).clz.toNat % 64)) |||
                     ((mv * p5) >>>
                       ((64#64 - (BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)).clz).toNat % 64))
                   else BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)
                 else (mv * p5) <<< ((mv * p5).clz.toNat % 64)) ∧
          exp1 = (if BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64) != 0#64 then
                    1023#64 + ev + 127#64 -
                      (BitVec.ofNat 64 (mv.toNat * p5.toNat / 2 ^ 64)).clz
                  else 1023#64 + ev + 63#64 - (mv * p5).clz))
        · ftactic =>
            rename_i _ hlo1 hhi1 hexp1
            have h0 : ev.toNat - i.toNat = 0 := by wnf_omega
            have hinv := ‹sfPow5Loop (ev.toNat - i.toNat) p5 = _›
            rw [h0] at hinv
            change p5 = _ at hinv
            dsimp only [sfOfSciSmallSpec, sfPureSpec3] at hQ
            rw [sfOfSciSmall_pos_eq ‹_›, ← hinv] at hQ
            unfold sfUmulHi64 at hQ
            with_reducible_and_instances rw [← hlo1, ← hhi1, ← hexp1] at hQ
            clear hlo1 hhi1 hexp1 hinv h0
          fsteps_nogrp
          fjoin_same (fun st : BitVec 64 =>
            st = if (hi1 &&& 0xFF#64) != 0#64 || lo1 != 0#64 then 1#64 else 0#64)
          · ftactic =>
              rename_i _ hst
              with_reducible_and_instances rw [← hst] at hQ
              clear hst
            fsteps_nogrp
            fcall hRp
            fsteps
          · fsteps
            all_goals sf_leaf
        · fsteps
          all_goals sf_leaf

private theorem sfOfSciLargeLoop_unfold {k : Nat}
    {remE a2 a1 a0 ea b2 b1 b0 eb : BitVec 64} (hne : ¬(remE = 0#64)) :
    sfOfSciLargeLoop (k + 1) remE a2 a1 a0 ea b2 b1 b0 eb =
      sfOfSciLargeLoop k (remE >>> 1)
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.2.1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.2.2
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.2.1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.2.2 := by
  dsimp only [sfOfSciLargeLoop]
  rw [beq_false_of_ne hne]
  rfl

private theorem sfOfSciLargeLoop_zero (k : Nat)
    (a2 a1 a0 ea b2 b1 b0 eb : BitVec 64) :
    sfOfSciLargeLoop k 0#64 a2 a1 a0 ea b2 b1 b0 eb = (a2, a1, a0, ea) := by
  cases k <;> rfl

private theorem sfOfSciLargeLoop_succ_idle :
    ∀ (k : Nat) {remE a2 a1 a0 ea b2 b1 b0 eb : BitVec 64},
      remE.toNat < 2 ^ k →
      sfOfSciLargeLoop (k + 1) remE a2 a1 a0 ea b2 b1 b0 eb =
        sfOfSciLargeLoop k remE a2 a1 a0 ea b2 b1 b0 eb
  | 0, remE, _, _, _, _, _, _, _, _, hlt => by
    have h0 : remE = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [Nat.pow_zero] at hlt
      exact Nat.lt_one_iff.mp hlt)
    subst h0; rfl
  | k + 1, remE, a2, a1, a0, ea, b2, b1, b0, eb, hlt => by
    by_cases h0 : remE = 0#64
    · subst h0; rfl
    · rw [sfOfSciLargeLoop_unfold h0, sfOfSciLargeLoop_unfold h0]
      refine sfOfSciLargeLoop_succ_idle k ?_
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [Nat.pow_succ] at hlt
      omega

private theorem sfOfSciLargeLoop_fuel_step {fuel : Nat} (hf : 64 = fuel)
    {remE a2 a1 a0 ea b2 b1 b0 eb : BitVec 64} (hne : ¬(remE = 0#64)) :
    sfOfSciLargeLoop fuel remE a2 a1 a0 ea b2 b1 b0 eb =
      sfOfSciLargeLoop fuel (remE >>> 1)
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.2.1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.2.2
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.2.1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.2.2 := by
  subst hf
  rw [sfOfSciLargeLoop_unfold (k := 63) hne]
  refine (sfOfSciLargeLoop_succ_idle 63 ?_).symm
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have := remE.isLt
  omega

private theorem sfOfSciLargeLoop_congr {k : Nat}
    {r r' a2 a2' a1 a1' a0 a0' ea ea' b2 b2' b1 b1' b0 b0' eb eb' : BitVec 64}
    {t : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64}
    (h : sfOfSciLargeLoop k r' a2' a1' a0' ea' b2' b1' b0' eb' = t)
    (hr : r = r') (ha2 : a2 = a2') (ha1 : a1 = a1') (ha0 : a0 = a0') (hea : ea = ea')
    (hb2 : b2 = b2') (hb1 : b1 = b1') (hb0 : b0 = b0') (heb : eb = eb') :
    sfOfSciLargeLoop k r a2 a1 a0 ea b2 b1 b0 eb = t := by
  subst hr ha2 ha1 ha0 hea hb2 hb1 hb0 heb; exact h

private theorem sext_eb_eq (neg : BitVec 64) :
    (if neg == 0#64 then (2#32 : BitVec 32) else BitVec.ofInt 32 (-3)).signExtend 64 =
      if neg == 0#64 then 2#64 else BitVec.ofInt 64 (-3) := by
  cases (neg == 0#64) <;> rfl

public theorem sf_of_sci_large_wp (Γ : Env)
    (hMulNorm : Γ.Has "sf_mul192_norm" sfMul192NormSpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfOfSciLargeSpec xs m Q X → Func.wp Γ sf_of_sci_large.body xs m Q X := by
  rintro ⟨mv, neg, ev, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_sci_large, sf_of_sci_large_body]
  let lz := mv.clz
  let a2_0 := mv <<< (lz.toNat % 64)
  let ea0 := 63#64 - lz
  let b2_0 := if neg == 0#64 then 0xA000000000000000#64 else 0xCCCCCCCCCCCCCCCC#64
  let b1_0 := if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCC#64
  let b0_0 := if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCD#64
  let eb32 : BitVec 32 := if neg == 0#64 then 2#32 else BitVec.ofInt 32 (-3)
  let eb0 := if neg == 0#64 then 2#64 else BitVec.ofInt 64 (-3)
  obtain ⟨fuel, hFuel⟩ : ∃ n : Nat, 64 = n := ⟨64, rfl⟩
  obtain ⟨target, hTarget⟩ :
    ∃ t, sfOfSciLargeLoop fuel ev a2_0 0#64 0#64 ea0 b2_0 b1_0 b0_0 eb0 = t := ⟨_, rfl⟩
  sym =>
    fsteps_nogrp
    fjoin_same (fun v : BitVec 64 => v = b2_0)
    · fjoin_same (fun v : BitVec 64 => v = b1_0)
      · fjoin_same (fun v : BitVec 64 => v = b0_0)
        · fjoin_same (fun v : BitVec 32 => v = eb32)
          · ftactic =>
              rename_i vb2 hb2 _ vb1 hb1 _ vb0 hb0 _ veb heb
              subst hb2 hb1 hb0 heb
            fsteps_nogrp
            ftactic =>
              rw [show eb32.signExtend 64 = eb0 from sext_eb_eq neg]
            floop_inv
              (fun (a2, a1, a0, ea, b2, b1, b0, eb, remE, ()) =>
                sfOfSciLargeLoop fuel remE a2 a1 a0 ea b2 b1 b0 eb = target)
              (fun (_, _, _, _, _, _, _, _, remE, ()) => remE.toNat)
            · fsteps
              tactic => exact hTarget
            · fsteps_nogrp
              · ftactic =>
                  have hne0 : ¬(remE = 0#64) := bv64_ne_zero_of_pos ‹_›
                  have hinv := ‹sfOfSciLargeLoop fuel remE _ _ _ _ _ _ _ _ = _›
                  rw [sfOfSciLargeLoop_fuel_step hFuel hne0] at hinv
                fjoin_same (fun (na2, na1, na0, nea, ()) =>
                  let acc :=
                    if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
                    else (a2, a1, a0, ea)
                  na2 = acc.1 ∧ na1 = acc.2.1 ∧ na0 = acc.2.2.1 ∧ nea = acc.2.2.2)
                · fsteps_nogrp
                  ftactic => dsimp only
                  fjoin_same (fun (nb2, nb1, nb0, neb, ()) =>
                    let bas :=
                      if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
                      else (b2, b1, b0, eb)
                    nb2 = bas.1 ∧ nb1 = bas.2.1 ∧ nb0 = bas.2.2.1 ∧ neb = bas.snd.snd.snd)
                  · tactic =>
                      have hpos : 0 < remE.toNat := ‹_›
                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                      omega
                  · tactic =>
                      exact sfOfSciLargeLoop_congr hinv rfl
                        ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
                  · ftactic => fbranch hpos1 hle1
                    · fcall hMulNorm
                      fsteps
                      tactic =>
                        try dsimp only [ofNat_double] at hpos1
                        have : ¬(remE >>> 1 = 0) := bv64_ne_zero_of_pos hpos1
                        dsimp only [sfFp192MulNorm]
                        sf_leaf
                    · fsteps
                      tactic =>
                        try dsimp only [ofNat_double] at hle1
                        have : remE >>> 1 = 0 :=
                          BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle1)
                        sf_leaf
                · fsteps_nogrp
                  · fcall hMulNorm
                    fsteps
                    tactic =>
                      dsimp only [sfFp192MulNorm]
                      sf_leaf
                  · sf_leaf
              · ftactic =>
                  have h0 : remE = 0#64 := bv64_eq_zero_of_not_pos ‹_›
                  subst h0
                  have hinv := ‹sfOfSciLargeLoop fuel 0#64 _ _ _ _ _ _ _ _ = target›
                  rw [sfOfSciLargeLoop_zero] at hinv
                fjoin_same (fun adj : BitVec 64 => adj = if neg == 0#64 then ev else 0#64 - ev)
                · fsteps_nogrp
                  fjoin_same (fun st : BitVec 64 =>
                    st = if (a2 &&& 0xFF#64) != 0#64 || a1 != 0#64 || a0 != 0#64 then 1#64
                         else 0#64)
                  · ftactic =>
                      rename_i _ hadj _ hst
                      dsimp only [sfOfSciLargeSpec, sfPureSpec3, sfOfSciLarge] at hQ
                      dsimp only [a2_0, lz, ea0, b2_0, b1_0, b0_0, eb0] at hTarget
                      rw [← hFuel] at hTarget
                      rw [hTarget, ← hinv] at hQ
                      clear hFuel hTarget hinv
                      with_reducible_and_instances rw [← hadj, ← hst] at hQ
                      clear hadj hst
                    fsteps_nogrp
                    fcall hRp
                    fsteps
                  · fsteps
                    all_goals sf_leaf
                · fsteps
                  all_goals sf_leaf
          · fsteps
            all_goals tactic => dsimp only [eb32]; sf_leaf
        · fsteps
          all_goals tactic => dsimp only [b0_0]; sf_leaf
      · fsteps
        all_goals tactic => dsimp only [b1_0]; sf_leaf
    · fsteps
      all_goals tactic => dsimp only [b2_0]; sf_leaf

end LeanQbe.T.LeanLCNF.Runtime.SoftFloat
