/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Shared Tactics, Combinators & Pure/WP Proof Kit (`Hare.Std.Kit`)

Consolidates the shared tactics (`hare_mem`, `hare_sim`), boolean builders (`hAnd`, `hOr`),
finite-domain / `BitVec` / `List` helpers, and generic `Expr.Wp` lemmas reused across all
`LeanQbe.T.Frontend.Hare.Std.*` packages (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

@[expose] public section

/-! ## 1. Shared Tactics & AST Builders -/

/-- Discharge `List.Mem` variable/label/function context obligations, simplifying `Tup.zip`. -/
macro "hare_mem" : tactic =>
  `(tactic| (
    (try dsimp only [Tup.zip])
    repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

/-- Tactic discharging `Expr.Sim ValEq LabelMono FnMono` obligations in loop-measure proofs. -/
macro "hare_sim" : tactic =>
  `(tactic| (
    (try dsimp only [Expr.seq, Expr.and_, Expr.or_, Expr.assert_, Expr.mkTagged,
      Expr.forWhile, Expr.forIter, Expr.forSlice, Expr.yield_, Expr.break_, Expr.continue_,
      Expr.voidLit, Expr.doneLit, Expr.nullLit])
    repeat
      first
      | intro _ _ _ _ _ _
      | intro _ _ _
      | intro _
      | exact ExprList.Sim.nil
      | refine ExprList.Sim.cons ?_ ?_
      | exact ExprFields.Sim.nil
      | refine ExprFields.Sim.cons ?_ ?_
      | exact MatchArms.Sim.nil
      | refine MatchArms.Sim.cons ?_ ?_
      | refine SwitchCases.Sim.default ?_
      | refine SwitchCases.Sim.case _ ?_ ?_
      | exact Expr.Sim.const _
      | exact Expr.Sim.abort _
      | refine Expr.Sim.unop _ ?_
      | refine Expr.Sim.binop _ ?_ ?_
      | refine Expr.Sim.cast _ ?_
      | refine Expr.Sim.isType _ ?_
      | refine Expr.Sim.isNull ?_
      | refine Expr.Sim.mkTuple ?_
      | refine Expr.Sim.projTuple _ ?_
      | refine Expr.Sim.mkStruct _ _ ?_
      | refine Expr.Sim.projStruct _ ?_
      | refine Expr.Sim.mkSlice ?_ ?_ ?_
      | refine Expr.Sim.sliceLen ?_
      | refine Expr.Sim.sliceCap ?_
      | refine Expr.Sim.sliceData ?_
      | refine Expr.Sim.deref ?_
      | refine Expr.Sim.store ?_ ?_
      | refine Expr.Sim.sliceIndex ?_ ?_
      | refine Expr.Sim.sliceStore ?_ ?_ ?_
      | refine Expr.Sim.subslice ?_ ?_ ?_
      | refine Expr.Sim.let_ ?_ ?_
      | refine Expr.Sim.if_ ?_ ?_ ?_
      | refine Expr.Sim.switch_ ?_ ?_
      | refine Expr.Sim.match_ ?_ ?_
      | refine Expr.Sim.matchNull ?_ ?_ ?_
      | refine Expr.Sim.block ?_
      | refine Expr.Sim.loop ?_ ?_
      | refine Expr.Sim.jump (by assumption) ?_
      | refine Expr.Sim.ret ?_
      | refine Expr.Sim.absurd ?_
      | refine Expr.Sim.defer_ ?_ ?_
      | refine Expr.Sim.call (by exact fun _ _ _ _ h => h) ?_
      | refine Expr.Sim.var (by first | assumption | rfl)))

/-- Boolean conjunction helper in Hare Core AST. -/
def hAnd {V L F retTy} (a b : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  ifₕ a thenₕ b elseₕ .const (t := .bool) false

/-- Boolean disjunction helper in Hare Core AST. -/
def hOr {V L F retTy} (a b : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  ifₕ a thenₕ .const (t := .bool) true elseₕ b

end

/-! ## 2. Shared Finite-Domain, `BitVec`, `List` & Separation-Logic Lemmas (`<= std3`) -/

public section

theorem hAnd_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ a₂ b₁ b₂ : _} (ha : Expr.Wf Gv Gl Gf a₁ a₂) (hb : Expr.Wf Gv Gl Gf b₁ b₂) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (hAnd a₁ b₁) (hAnd a₂ b₂) :=
  .if_ ha hb (.const _)

theorem hOr_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ a₂ b₁ b₂ : _} (ha : Expr.Wf Gv Gl Gf a₁ a₂) (hb : Expr.Wf Gv Gl Gf b₁ b₂) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (hOr a₁ b₁) (hOr a₂ b₂) :=
  .if_ ha (.const _) hb

theorem forall_fin256 (P : Fin 256 → Prop)
    (h : ∀ hi : Fin 16, ∀ lo : Fin 16, P ⟨hi.1 * 16 + lo.1, by omega⟩) :
    ∀ i : Fin 256, P i := by
  intro i
  have hdiv : i.1 / 16 < 16 := Nat.div_lt_of_lt_mul i.2
  have hmod : i.1 % 16 < 16 := Nat.mod_lt _ (by decide)
  have heq : (⟨i.1 / 16 * 16 + i.1 % 16, by omega⟩ : Fin 256) = i := by
    apply Fin.ext; dsimp only; omega
  rw [← heq]
  exact h ⟨i.1 / 16, hdiv⟩ ⟨i.1 % 16, hmod⟩

/-- Well-founded loop invariant induction using a strictly decreasing `Nat` measure `μ`. -/
theorem loop_inv_of_measure {st : HareTy}
    (I : Val st → _root_.Mem 64 → Prop)
    (μ : Val st → _root_.Mem 64 → Nat)
    (Inv : Post st)
    (hstep : ∀ s m', I s m' →
      (∀ s' m'', I s' m'' → μ s' m'' < μ s m' → Inv s' m'') → Inv s m')
    {s0 : Val st} {m0 : _root_.Mem 64} (hi : I s0 m0) : Inv s0 m0 := by
  suffices h : ∀ k s m', μ s m' = k → I s m' → Inv s m' from h (μ s0 m0) s0 m0 rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro s m' hk hi'
      exact hstep s m' hi' fun s' m'' hi'' hlt => ih (μ s' m'') (hk ▸ hlt) s' m'' rfl hi''

/-- `(i + 1#64).toNat = i.toNat + 1` whenever `i.toNat < bound < 2^64`. -/
theorem bv64_add_one_toNat (i : BitVec 64) {bound : Nat}
    (hlt : i.toNat < bound) (hb : bound < 2 ^ 64) :
    (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (i.toNat + 1 % 2 ^ 64) % 2 ^ 64 = i.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem bv64_add_toNat (a b : BitVec 64) {bound : Nat}
    (hlt : a.toNat + b.toNat < bound) (hb : bound ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem bv64_shl1_toNat (i : BitVec 64) {bound : Nat}
    (hlt : 2 * i.toNat < bound) (hb : bound ≤ 2 ^ 64) :
    (i <<< (1#32).toNat).toNat = 2 * i.toNat := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (i.toNat <<< 1) % 2 ^ 64 = 2 * i.toNat
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

theorem bv64_mul4_toNat (k : BitVec 64) (hk : 4 * k.toNat < 2 ^ 64) :
    (k <<< (2#32).toNat).toNat = 4 * k.toNat := by
  rw [BitVec.toNat_shiftLeft, show (2#32 : BitVec 32).toNat = 2 by decide]
  change (k.toNat <<< 2) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_mul3_toNat (k : BitVec 64) (hk : 3 * k.toNat < 2 ^ 64) :
    ((k <<< (1#32).toNat) + k).toNat = 3 * k.toNat := by
  have h1 := bv64_shl1_toNat k (by omega) (Nat.le_refl _)
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_mul5_toNat (k : BitVec 64) (hk : 5 * k.toNat < 2 ^ 64) :
    ((k <<< (2#32).toNat) + k).toNat = 5 * k.toNat := by
  have h1 := bv64_mul4_toNat k (by omega)
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_mul8_toNat (k : BitVec 64) (hk : 8 * k.toNat < 2 ^ 64) :
    (k <<< (3#32).toNat).toNat = 8 * k.toNat := by
  rw [BitVec.toNat_shiftLeft, show (3#32 : BitVec 32).toNat = 3 by decide]
  change (k.toNat <<< 3) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_and3_toNat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 2 : Nat) = 4 by decide]

theorem bv64_shr2_toNat (x : BitVec 64) : (x >>> (2#32).toNat).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, show (2#32 : BitVec 32).toNat = 2 by decide]
  change x.toNat >>> 2 = x.toNat / 4
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 2 : Nat) = 4 by decide]

theorem bv64_shr3_toNat (x : BitVec 64) : (x >>> (3#32).toNat).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, show (3#32 : BitVec 32).toNat = 3 by decide]
  change x.toNat >>> 3 = x.toNat / 8
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 3 : Nat) = 8 by decide]

theorem u8_toBV_beq (x y : UInt8) : (x.toBitVec == y.toBitVec) = (x == y) := by
  cases x; cases y; rfl

theorem bv8_beq_const (a : UInt8) (b : BitVec 8) :
    (a.toBitVec == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a.toNat = b.toNat
  · have heq : a.toBitVec = b := BitVec.eq_of_toNat_eq h
    simp [heq, h]
  · have hne : a.toBitVec ≠ b := fun he => h (congrArg BitVec.toNat he)
    simp [beq_false_of_ne hne, h]

theorem bv_signExtend_self {w : Nat} (x : BitVec w) : x.signExtend w = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend]
  simp

theorem evalIntCast_u64_i64 (x : BitVec 64) :
    evalIntCast .u64 .i64 x = x := BitVec.setWidth_eq x

theorem evalIntCast_u64_u32 (x : BitVec 64) :
    evalIntCast .u64 .u32 x = x.setWidth 32 := rfl

theorem evalIntCast_u32_i32 (x : BitVec 32) :
    evalIntCast .u32 .i32 x = x := BitVec.setWidth_eq x

private theorem nat_two_mul_or_two_mul_add (x y b : Nat) (hb : b < 2) :
    (2 * x) ||| (2 * y + b) = 2 * (x ||| y) + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero =>
      rw [Nat.testBit_or]
      simp only [Nat.testBit, Nat.shiftRight_zero]
      have hx0 : (2 * x) % 2 = 0 := Nat.mul_mod_right 2 x
      have hyb : (2 * y + b) % 2 = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hrb : (2 * (x ||| y) + b) % 2 = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      cases hb with
      | refl => simp [hx0, hyb, hrb]
      | step h =>
          have hb0 : b = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ h)
          subst hb0; simp [hx0]
  | succ j' =>
      rw [Nat.testBit_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm _ 2,
        ← Nat.div_div_eq_div_mul]
      rw [Nat.mul_div_right _ (Nat.zero_lt_succ _),
        show (2 * y + b) / 2 = y from by
          rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hb, Nat.add_zero],
        show (2 * (x ||| y) + b) / 2 = (x ||| y) from by
          rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hb, Nat.add_zero]]
      have h := (Nat.testBit_or x y j').symm
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
      exact h

theorem nat_mul_two_pow_or_eq_add : ∀ (u k r : Nat), r < 2 ^ k →
    (u * 2 ^ k) ||| r = u * 2 ^ k + r
  | _, 0, r, hr => by
      have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      subst hr0; simp
  | u, k + 1, r, hr => by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hr2 : r / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (h2 ▸ hr)
      have ihr := nat_mul_two_pow_or_eq_add u k (r / 2) hr2
      have hrEq : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
      have hPow : u * 2 ^ (k + 1) = 2 * (u * 2 ^ k) := by rw [h2, Nat.mul_left_comm]
      rw [show (u * 2 ^ (k + 1) ||| r) = ((2 * (u * 2 ^ k)) ||| (2 * (r / 2) + r % 2)) by
          rw [hPow, ← hrEq]]
      rw [nat_two_mul_or_two_mul_add _ _ _ (Nat.mod_lt r Nat.zero_lt_two), ihr]
      rw [Nat.mul_add, ← hPow, Nat.add_assoc, ← hrEq]

theorem bv8_shrAnd_toNat (x : UInt8) (sh mask : Nat) (hm : mask < 256) :
    ((x.toBitVec >>> sh) &&& BitVec.ofNat 8 mask).toNat = (x.toNat / 2 ^ sh) &&& mask := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hm]

theorem bv8_pack2_toNat (a b : UInt8) (mask shL shR : Nat)
    (hm : mask < 256) (hB : (a.toNat &&& mask) * 2 ^ shL < 256)
    (hD : b.toNat / 2 ^ shR < 2 ^ shL) :
    (((a.toBitVec &&& BitVec.ofNat 8 mask) <<< shL) ||| (b.toBitVec >>> shR)).toNat =
      (a.toNat &&& mask) * 2 ^ shL + b.toNat / 2 ^ shR := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
  change ((((a.toNat &&& mask) <<< shL) % 2 ^ 8) ||| (b.toNat >>> shR)) = _
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hB]
  exact nat_mul_two_pow_or_eq_add (a.toNat &&& mask) shL (b.toNat / 2 ^ shR) hD

theorem bv8_pack3_toNat (a b c : UInt8) (mask shA shB shC : Nat)
    (hm : mask < 256) (hshA : shA ≤ 8) (hshBA : shB ≤ shA)
    (hAB : (a.toNat &&& mask) * 2 ^ shA < 256)
    (hBC : b.toNat * 2 ^ shB < 2 ^ shA) (hCD : c.toNat / 2 ^ shC < 2 ^ shB) :
    ((((a.toBitVec &&& BitVec.ofNat 8 mask) <<< shA) ||| (b.toBitVec <<< shB)) |||
        (c.toBitVec >>> shC)).toNat =
      (a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB + c.toNat / 2 ^ shC := by
  have hp256 : 2 ^ shA ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hshA
  have hbLt : b.toNat * 2 ^ shB < 2 ^ 8 := Nat.lt_of_lt_of_le hBC hp256
  have h1 : (((a.toBitVec &&& BitVec.ofNat 8 mask) <<< shA) ||| (b.toBitVec <<< shB)).toNat =
      (a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_and,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
    change (((a.toNat &&& mask) <<< shA) % 2 ^ 8 ||| (b.toNat <<< shB) % 2 ^ 8) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hAB, Nat.mod_eq_of_lt hbLt]
    exact nat_mul_two_pow_or_eq_add (a.toNat &&& mask) shA (b.toNat * 2 ^ shB) hBC
  rw [BitVec.toNat_or, h1, BitVec.toNat_ushiftRight, UInt8.toNat_toBitVec,
    Nat.shiftRight_eq_div_pow]
  have h2 : (a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB =
      ((a.toNat &&& mask) * 2 ^ (shA - shB) + b.toNat) * 2 ^ shB := by
    have hpow : 2 ^ shA = 2 ^ (shA - shB) * 2 ^ shB := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hshBA]
    rw [hpow, Nat.add_mul, Nat.mul_assoc]
  rw [show ((a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB ||| c.toNat / 2 ^ shC) =
      (((a.toNat &&& mask) * 2 ^ (shA - shB) + b.toNat) * 2 ^ shB ||| c.toNat / 2 ^ shC) by
      rw [h2]]
  rw [nat_mul_two_pow_or_eq_add _ shB _ hCD, ← h2, Nat.add_assoc]

theorem list_drop_add {α : Type _} (a b : Nat) (xs : List α) :
    (xs.drop a).drop b = xs.drop (a + b) := by
  rw [List.drop_drop, Nat.add_comm]

theorem list_drop_eq_cons {α : Type _} :
    ∀ (k : Nat) (l : List α) (hk : k < l.length),
      l.drop k = l[k]'hk :: l.drop (k + 1)
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: xs, hk =>
      list_drop_eq_cons k xs (by simp only [List.length_cons] at hk; omega)

theorem list_replicate_append_single {α : Type _} (n : Nat) (a : α) :
    List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem list_take_succ {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          exact congrArg (x :: ·) (ih i' (by simpa using hi))

theorem list_take_3_succ {α : Type _} (k : Nat) (l : List α) (hk : 3 * k + 2 < l.length) :
    l.take (3 * (k + 1)) =
      l.take (3 * k) ++ [l[3 * k]'(by omega), l[3 * k + 1]'(by omega), l[3 * k + 2]'hk] := by
  rw [show 3 * (k + 1) = 3 * k + 3 by omega, List.take_add]
  congr 1
  rw [list_drop_eq_cons (3 * k) l (by omega),
    list_drop_eq_cons (3 * k + 1) l (by omega),
    list_drop_eq_cons (3 * k + 2) l hk]
  rfl

theorem list_take_5_succ {α : Type _} (k : Nat) (l : List α) (hk : 5 * k + 4 < l.length) :
    l.take (5 * (k + 1)) =
      l.take (5 * k) ++
        [l[5 * k]'(by omega), l[5 * k + 1]'(by omega), l[5 * k + 2]'(by omega),
         l[5 * k + 3]'(by omega), l[5 * k + 4]'hk] := by
  rw [show 5 * (k + 1) = 5 * k + 5 by omega, List.take_add]
  congr 1
  rw [list_drop_eq_cons (5 * k) l (by omega),
    list_drop_eq_cons (5 * k + 1) l (by omega),
    list_drop_eq_cons (5 * k + 2) l (by omega),
    list_drop_eq_cons (5 * k + 3) l (by omega),
    list_drop_eq_cons (5 * k + 4) l hk]
  rfl

theorem list_set_single_append {α : Type} (xs ys : List α)
    (hlen : 1 ≤ ys.length) (x : α) :
    (xs ++ ys).set xs.length x = (xs ++ [x]) ++ ys.drop 1 := by
  cases ys with
  | nil => simp at hlen
  | cons a rest =>
      simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [List.set_append_right (s := xs) (i := xs.length) (h := Nat.le_refl _),
        Nat.sub_self, List.set_cons_zero]

theorem list_set_pair_append {α : Type} (xs ys : List α)
    (hlen : 2 ≤ ys.length) (x1 x2 : α) :
    ((xs ++ ys).set xs.length x1).set (xs.length + 1) x2 =
      (xs ++ [x1, x2]) ++ ys.drop 2 := by
  cases ys with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
          simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc, List.cons_append,
            List.nil_append]
          rw [List.set_append_right (s := xs) (i := xs.length) (h := Nat.le_refl _),
            Nat.sub_self, List.set_cons_zero]
          rw [List.set_append_right (s := xs) (i := xs.length + 1) (h := by omega),
            show xs.length + 1 - xs.length = 1 by omega, List.set_cons_succ, List.set_cons_zero]

theorem list_set_mid_eq {α : Type} (l r : List α) (old x : α) :
    (l ++ [old] ++ r).set l.length x = l ++ [x] ++ r := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem list_set_mid_append {α : Type} (pfx mid suf : List α) (x : α)
    (hm : 0 < mid.length) :
    (pfx ++ mid ++ suf).set (pfx.length + (mid.length - 1)) x =
      pfx ++ mid.take (mid.length - 1) ++ [x] ++ suf := by
  have hmid : mid = mid.take (mid.length - 1) ++ [mid[mid.length - 1]'(by omega)] := by
    have hd : mid.drop (mid.length - 1) = [mid[mid.length - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [← hd, List.take_append_drop]
  have hlen : pfx.length + (mid.length - 1) = (pfx ++ mid.take (mid.length - 1)).length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  have hsplit : pfx ++ mid ++ suf =
      (pfx ++ mid.take (mid.length - 1)) ++ [mid[mid.length - 1]'(by omega)] ++ suf := by
    conv => lhs; rw [hmid]
    simp only [List.append_assoc]
  rw [hsplit, hlen]
  simpa only [List.append_assoc] using
    list_set_mid_eq (pfx ++ mid.take (mid.length - 1)) suf _ x

theorem list_getElem_eq {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

theorem sep_swap2 {key value : Type} [BEq key] [EquivBEq key] [Hashable key]
    [LawfulHashable key] [LawfulBEq key]
    (P Q R : Std.ExtHashMap key value → Prop) : (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

/-! ## 3. Generic Hare Core `Expr.Wp` Combinators (`<= std3`) -/

theorem unwindIfNever_nil (r : HareTy) (K : _root_.Mem 64 → Prop) (m : _root_.Mem 64) :
    unwindIfNever r [] K m ↔ K m := by
  cases r <;> rfl

theorem wp_let {retTy t₁ t₂ : HareTy} {ρ : _} {Q : Post t₂} {Qret : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy t₁}
    {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun v m' => Expr.Wp ρ Q Qret A (e₂ v) m') Qret A e₁ m) :
    Expr.Wp ρ Q Qret A (.let_ e₁ e₂) m := h

theorem wp_let_val {retTy t₁ t₂ : HareTy} {ρ : _}
    {e₁ : Expr Val Label FnSpec retTy t₁} {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂}
    {Q : Post t₂} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    {v₁ : Val t₁}
    (he : ∀ (Q' : Post t₁), Q' v₁ m → Expr.Wp ρ Q' Qret A e₁ m)
    (hk : Expr.Wp ρ Q Qret A (e₂ v₁) m) :
    Expr.Wp ρ Q Qret A (.let_ e₁ e₂) m :=
  he _ hk

theorem wp_let_if_const {retTy t₁ t₂ : HareTy} {ρ : _}
    {c : Expr Val Label FnSpec retTy .bool} {v₁ v₂ : Val t₁}
    {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂}
    {Q : Post t₂} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    {b0 : Bool}
    (hc : ∀ (Q' : Post .bool), Q' b0 m → Expr.Wp ρ Q' Qret A c m)
    (ht : b0 = true → Expr.Wp ρ Q Qret A (e₂ v₁) m)
    (he : b0 = false → Expr.Wp ρ Q Qret A (e₂ v₂) m) :
    Expr.Wp ρ Q Qret A (.let_ (.if_ c (.const v₁) (.const v₂)) e₂) m :=
  hc _ ⟨ht, he⟩

theorem wp_let_proj2_1 {retTy t₁ t₂ t : HareTy} {ρ : _}
    {a : Val t₁} {b : Val t₂} {e₂ : Val t₁ → Expr Val Label FnSpec retTy t}
    {Q : Post t} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (hk : Expr.Wp ρ Q Qret A (e₂ a) m) :
    Expr.Wp ρ Q Qret A
      (.let_ (.projTuple .here (.var (V := Val) (t := .tuple [t₁, t₂]) (a, (b, ())))) e₂) m :=
  hk

theorem wp_let_proj2_2 {retTy t₁ t₂ t : HareTy} {ρ : _}
    {a : Val t₁} {b : Val t₂} {e₂ : Val t₂ → Expr Val Label FnSpec retTy t}
    {Q : Post t} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (hk : Expr.Wp ρ Q Qret A (e₂ b) m) :
    Expr.Wp ρ Q Qret A
      (.let_ (.projTuple (.there .here)
        (.var (V := Val) (t := .tuple [t₁, t₂]) (a, (b, ())))) e₂) m :=
  hk

theorem wp_if {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Expr Val Label FnSpec retTy .bool}
    {bt bf : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun (b : Val .bool) m' =>
        (b = true → Expr.Wp ρ Q Qret A bt m') ∧ (b = false → Expr.Wp ρ Q Qret A bf m'))
        Qret A c m) :
    Expr.Wp ρ Q Qret A (.if_ c bt bf) m := h

theorem wp_if_eval {retTy resTy : HareTy} {ρ : _}
    {c : Expr Val Label FnSpec retTy .bool}
    {t e : Expr Val Label FnSpec retTy resTy}
    {Q : Post resTy} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    {b0 : Bool}
    (hc : ∀ (Q' : Post .bool), Q' b0 m → Expr.Wp ρ Q' Qret A c m)
    (ht : b0 = true → Expr.Wp ρ Q Qret A t m)
    (he : b0 = false → Expr.Wp ρ Q Qret A e m) :
    Expr.Wp ρ Q Qret A (.if_ c t e) m :=
  hc _ ⟨ht, he⟩

theorem wp_if_true {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Bool} {bt bf : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (hc : c = true) (h : Expr.Wp ρ Q Qret A bt m) :
    Expr.Wp ρ Q Qret A (ifₕ .var c thenₕ bt elseₕ bf) m :=
  ⟨fun _ => h, fun hf => by rw [hc] at hf; cases hf⟩

theorem wp_if_false {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Bool} {bt bf : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (hc : c = false) (h : Expr.Wp ρ Q Qret A bf m) :
    Expr.Wp ρ Q Qret A (ifₕ .var c thenₕ bt elseₕ bf) m :=
  ⟨(fun ht => by rw [hc] at ht; cases ht), fun _ => h⟩

theorem wp_const {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} (v : Val t) (m : _root_.Mem 64) (hQ : Q v m) :
    Expr.Wp ρ Q Qret A (.const v) m := hQ

theorem wp_var {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} (v : Val t) (m : _root_.Mem 64) (hQ : Q v m) :
    Expr.Wp ρ Q Qret A (.var v) m := hQ

theorem wp_cmpSize {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (op : HareCmp) (x k : Val .size) (m : _root_.Mem 64)
    (hQ : Q (HareCmp.evalBits false op x k) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.var x) (size k)) m := hQ

theorem wp_cmpSize_const_var {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (op : HareCmp) (k x : Val .size) (m : _root_.Mem 64)
    (hQ : Q (HareCmp.evalBits false op k x) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (size k) (.var x)) m := hQ

theorem wp_var_lt {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (x y : Val .size) (m : _root_.Mem 64)
    (hQ : Q (decide (x.toNat < y.toNat)) m) :
    Expr.Wp ρ Q Qret A (.var x <ₕ .var y) m := hQ

theorem wp_var_ltSize {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (a.ult b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .lt (.var (V := Val) (t := .size) a)
      (.var (V := Val) (t := .size) b)) m := h

theorem wp_var_leSize {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (a.ule b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .le (.var (V := Val) (t := .size) a)
      (.var (V := Val) (t := .size) b)) m := h

theorem wp_cmpU8 {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 8)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.var (V := Val) a) (.const (t := .u8) b)) m := h

theorem wp_cmpU32 {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 32)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.var (V := Val) a) (.const (t := .u32) b)) m := h

theorem wp_cmp_eq8 {retTy : HareTy} {ρ : _} (b k : BitVec 8) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (b == k) m) :
    Expr.Wp ρ Q Qret A (.var (V := Val) b ==ₕ u8 k) m := h

theorem wp_cmp_gt_u64 {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (b.ult a) m) :
    Expr.Wp ρ Q Qret A (.var (V := Val) (t := .u64) a >ₕ .var b) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, IntTy.isSigned]
  simpa using h

theorem wp_cmp_eq_u64 {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (a == b) m) :
    Expr.Wp ρ Q Qret A (.var (V := Val) (t := .u64) a ==ₕ .var b) m := h

theorem wp_andSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (m : _root_.Mem 64) (hQ : Q (x &&& k) m) :
    Expr.Wp ρ Q Qret A (Builders.bitAnd (.var x) (size k)) m := hQ

theorem wp_bitFlag {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (fl k : Val .u8) (m : _root_.Mem 64)
    (hQ : Q ((fl &&& k) != 0#8) m) :
    Expr.Wp ρ Q Qret A
      (Builders.cmp .ne (Builders.bitAnd (.var fl) (u8 k)) (u8 0#8)) m := hQ

theorem wp_subSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x y : Val .size) (m : _root_.Mem 64) (hQ : Q (x - y) m) :
    Expr.Wp ρ Q Qret A (.var x -ₕ .var y) m := hQ

theorem wp_subSize_vars {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost} (h : Q (a - b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.sub (.var (V := Val) (t := .size) a) (.var (V := Val) (t := .size) b)) m := h

theorem wp_addSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x y : Val .size) (m : _root_.Mem 64) (hQ : Q (x + y) m) :
    Expr.Wp ρ Q Qret A (.var x +ₕ .var y) m := hQ

theorem wp_divSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (hk : k ≠ 0#64) (m : _root_.Mem 64)
    (hQ : Q (x / k) m) :
    Expr.Wp ρ Q Qret A (Builders.div (.var x) (size k)) m := by
  dsimp only [Expr.Wp, BinOp.wp, divWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hk, hQ⟩

theorem wp_remSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (hk : k ≠ 0#64) (m : _root_.Mem 64)
    (hQ : Q (x % k) m) :
    Expr.Wp ρ Q Qret A (Builders.rem (.var x) (size k)) m := by
  dsimp only [Expr.Wp, BinOp.wp, remWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hk, hQ⟩

theorem wp_shlConst {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x : Val .size) (k : BitVec 32) (hk : k.toNat < 64) (m : _root_.Mem 64)
    (hQ : Q (x <<< k.toNat) m) :
    Expr.Wp ρ Q Qret A (.var x <<ₕ u32 k) m := by
  dsimp only [Expr.Wp, BinOp.wp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by dsimp only [IntTy.width]; exact hk)]
  unfold evalShlExact
  simp only [IntTy.width]
  exact hQ

theorem wp_shrConst {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x : Val .size) (k : BitVec 32) (hk : k.toNat < 64) (m : _root_.Mem 64)
    (hQ : Q (x >>> k.toNat) m) :
    Expr.Wp ρ Q Qret A (.var x >>ₕ u32 k) m := by
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by dsimp only [IntTy.width]; exact hk)]
  unfold evalShrExact
  simp only [IntTy.width]
  exact hQ

theorem wp_shlAdd {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (k : Val .size) (sh : BitVec 32) (hsh : sh.toNat < 64)
    (m : _root_.Mem 64) (hQ : Q ((k <<< sh.toNat) + k) m) :
    Expr.Wp ρ Q Qret A ((Expr.var k <<ₕ u32 sh) +ₕ Expr.var k) m := by
  dsimp only [Expr.Wp, BinOp.wp, shlWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]
  exact hQ

theorem wp_shlConst_cont (k : Val .size) (sh : BitVec 32) (hsh : sh.toNat < 64)
    {rest : Val .size → Prop} (hQ : rest (k <<< sh.toNat)) :
    (BinOp.shl IntTy.size IntTy.u32).wp k sh rest := by
  dsimp only [BinOp.wp, shlWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]
  exact hQ

theorem wp_boolNot {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (e : Expr Val Label FnSpec retTy .bool) (m : _root_.Mem 64)
    (hE : Expr.Wp ρ (fun b m' => Q (!b) m') Qret A e m) :
    Expr.Wp ρ Q Qret A (.unop .boolNot e) m := hE

theorem wp_lnot_or {retTy : HareTy} {ρ : _} {e : Expr Val Label FnSpec retTy .bool}
    {m : _root_.Mem 64} {b0 : Bool}
    (he : ∀ (Q' : Post .bool) R A, Q' b0 m → Expr.Wp ρ Q' R A e m)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) (h : Q (!b0) m) :
    Expr.Wp ρ Q R A (Builders.lnot e) m :=
  he _ R A h

theorem wp_or_bool {retTy : HareTy} {ρ : _} {R : Post retTy} {A : AbortPost}
    {e1 e2 : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {b1 b2 : Bool}
    (h1 : ∀ (Q' : Post .bool), Q' b1 m → Expr.Wp ρ Q' R A e1 m)
    (h2 : ∀ (Q' : Post .bool), Q' b2 m → Expr.Wp ρ Q' R A e2 m)
    {Q : Post .bool} (h : Q (b1 || b2) m) :
    Expr.Wp ρ Q R A (e1 ||ₕ e2) m := by
  refine h1 _ ⟨fun ht => ?_, fun hf => ?_⟩
  · subst ht; dsimp only [Expr.Wp]; simpa using h
  · rw [hf] at h; exact h2 Q (by simpa using h)

theorem wp_and_bool {retTy : HareTy} {ρ : _} {R : Post retTy} {A : AbortPost}
    {e1 e2 : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {b1 b2 : Bool}
    (h1 : ∀ (Q' : Post .bool), Q' b1 m → Expr.Wp ρ Q' R A e1 m)
    (h2 : ∀ (Q' : Post .bool), Q' b2 m → Expr.Wp ρ Q' R A e2 m)
    {Q : Post .bool} (h : Q (b1 && b2) m) :
    Expr.Wp ρ Q R A (e1 &&ₕ e2) m := by
  refine h1 _ ⟨fun ht => ?_, fun hf => ?_⟩
  · rw [ht] at h; exact h2 Q (by simpa using h)
  · subst hf; dsimp only [Expr.Wp]; simpa using h

theorem wp_and_pure {retTy : HareTy} {ρ : _}
    {ca cb : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {a b : Bool}
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (ha : ∀ (Q' : Post .bool), Q' a m → Expr.Wp ρ Q' Qret A ca m)
    (hb : ∀ (Q' : Post .bool), Q' b m → Expr.Wp ρ Q' Qret A cb m)
    (h : Q (a && b) m) :
    Expr.Wp ρ Q Qret A (Expr.and_ ca cb) m := by
  unfold Expr.and_
  dsimp only [Expr.Wp]
  refine ha _ ?_
  cases a with
  | true => exact ⟨fun _ => hb _ (by simpa using h), fun hf => by cases hf⟩
  | false => exact ⟨(fun ht => by cases ht), fun _ => h⟩

/-- Pure boolean evaluation helper for `Expr.and_`. -/
theorem wp_cmp_and {retTy : HareTy} {e1 e2 : Expr Val Label FnSpec retTy .bool}
    {b1 b2 : Bool} {Q : Post .bool} {R : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h1 : ∀ Q', Expr.Wp [] Q' R A e1 m ↔ Q' b1 m)
    (h2 : ∀ Q', Expr.Wp [] Q' R A e2 m ↔ Q' b2 m) :
    Expr.Wp [] Q R A (Expr.and_ e1 e2) m ↔ Q (b1 && b2) m := by
  unfold Expr.and_
  dsimp only [Expr.Wp]
  rw [h1]
  cases b1 <;> simp [h2]

/-- Pure boolean evaluation helper for `Expr.or_`. -/
theorem wp_cmp_or {retTy : HareTy} {e1 e2 : Expr Val Label FnSpec retTy .bool}
    {b1 b2 : Bool} {Q : Post .bool} {R : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h1 : ∀ Q', Expr.Wp [] Q' R A e1 m ↔ Q' b1 m)
    (h2 : ∀ Q', Expr.Wp [] Q' R A e2 m ↔ Q' b2 m) :
    Expr.Wp [] Q R A (Expr.or_ e1 e2) m ↔ Q (b1 || b2) m := by
  unfold Expr.or_
  dsimp only [Expr.Wp]
  rw [h1]
  cases b1 <;> simp [h2]

theorem wp_hAnd_cmpU8 {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b k₁ k₂ : Val .u8) (m : _root_.Mem 64)
    (hQ : Q ((a == k₁) && (b == k₂)) m) :
    Expr.Wp ρ Q Qret A
      (hAnd (V := Val) (retTy := retTy)
        (Builders.cmp .eq (.var a) (u8 k₁)) (Builders.cmp .eq (.var b) (u8 k₂))) m := by
  unfold hAnd
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro ha; simp only [ha, Bool.true_and] at hQ ⊢; exact hQ
  · intro hna; simp only [hna, Bool.false_and] at hQ ⊢; exact hQ

theorem wp_hAnd_vars {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b : Bool) (m : _root_.Mem 64) (hQ : Q (a && b) m) :
    Expr.Wp ρ Q Qret A (hAnd (V := Val) (retTy := retTy) (.var a) (.var b)) m := by
  unfold hAnd; constructor
  · intro ha; simp only [ha, Bool.true_and] at hQ ⊢; exact hQ
  · intro hna; simp only [hna, Bool.false_and] at hQ ⊢; exact hQ

theorem wp_hOr_vars {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b : Bool) (m : _root_.Mem 64) (hQ : Q (a || b) m) :
    Expr.Wp ρ Q Qret A (hOr (.var a) (.var b)) m := by
  dsimp only [hOr, Expr.Wp]
  cases a <;> cases b <;> simpa using hQ

theorem wp_hOr_cmpSize3 {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (x k₁ k₂ k₃ : Val .size) (m : _root_.Mem 64)
    (hQ : Q ((x == k₁) || ((x == k₂) || (x == k₃))) m) :
    Expr.Wp ρ Q Qret A
      (hOr (V := Val) (retTy := retTy) (Builders.cmp .eq (.var x) (size k₁))
        (hOr (Builders.cmp .eq (.var x) (size k₂))
          (Builders.cmp .eq (.var x) (size k₃)))) m := by
  unfold hOr
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro h1; simp only [h1, Bool.true_or] at hQ ⊢; exact hQ
  · intro hn1
    simp only [hn1, Bool.false_or] at hQ
    constructor
    · intro h2; simp only [h2, Bool.true_or] at hQ ⊢; exact hQ
    · intro hn2; simp only [hn2, Bool.false_or] at hQ; exact hQ

theorem wp_mkTagged_const {retTy errT : HareTy} {ts : List HareTy} {ρ : _}
    {Q : Post (.tagged ts)} {Qret : Post retTy} {A : AbortPost}
    (mem : Member errT ts) (v : Val errT) (m : _root_.Mem 64)
    (hQ : Q (ValTagged.inj mem v) m) :
    Expr.Wp ρ Q Qret A (Expr.mkTagged mem (.const v)) m := by
  dsimp only [Expr.mkTagged, Expr.Wp, CastOp.wp]
  exact hQ

theorem wp_mkTagged_var {retTy t : HareTy} {ts : List HareTy} {ρ : _}
    {Q : Post (.tagged ts)} {Qret : Post retTy} {A : AbortPost}
    (mem : Member t ts) (v : Val t) (m : _root_.Mem 64) (hQ : Q (ValTagged.inj mem v) m) :
    Expr.Wp ρ Q Qret A (Expr.mkTagged mem (.var v)) m := by
  dsimp only [Expr.mkTagged, Expr.Wp, CastOp.wp]
  exact hQ

theorem wp_sliceLen {retTy t : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (s : SliceVal) (m : _root_.Mem 64) (hQ : Q s.len m) :
    Expr.Wp ρ Q Qret A (.sliceLen (.var (t := .slice t) s)) m := hQ

theorem wp_sliceLen_ltSize {retTy : HareTy} (elem : HareTy) {ρ : _} (s : SliceVal)
    (b : BitVec 64) (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (s.len.ult b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.cmp .lt (Expr.sliceLen (.var (V := Val) (t := .slice elem) s))
        (.var (V := Val) (t := .size) b)) m := h

theorem wp_jump_break {retTy s t : HareTy} {e : Expr Val Label FnSpec retTy t}
    {Inv : Post s} {Q : Post t} {R : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Q R A e m) :
    Expr.Wp [] Inv R A (.jump (0, Q) e) m := by
  dsimp only [Expr.Wp, unwind]; exact h

theorem wp_jump_cont {retTy t₁ t₂ : HareTy}
    {e : Expr Val Label FnSpec retTy (.tuple [t₁, t₂])}
    {Inv : Post (.tuple [t₁, t₂])} {Q : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Inv Q A e m) :
    Expr.Wp [] Inv Q A (.jump (0, Inv) e) m := by
  dsimp only [Expr.Wp, unwind]; exact h

theorem wp_match_here {retTy r t : HareTy} {ts : List HareTy}
    {v : Val t} {br : Val t → Expr Val Label FnSpec retTy r}
    {rest : MatchArms Val Label FnSpec retTy r ts}
    {Q : Post r} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Q Qret A (br v) m) :
    MatchArms.Wp [] Q Qret A (ValTagged.inj .here v) (.cons br rest) m := h

theorem wp_loop_pair {retTy t₁ t₂ t : HareTy} {Q : Post t} {R : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy t₁} {e₂ : Expr Val Label FnSpec retTy t₂}
    {body : Label (.tuple [t₁, t₂]) → Label t → Val (.tuple [t₁, t₂]) →
      Expr Val Label FnSpec retTy (.tuple [t₁, t₂])} {m : _root_.Mem 64}
    {a : Val t₁} {b : Val t₂}
    (he₁ : ∀ Q' : Post t₁, Q' a m → Expr.Wp [] Q' R A e₁ m)
    (he₂ : ∀ Q' : Post t₂, Q' b m → Expr.Wp [] Q' R A e₂ m)
    (h : ∀ Inv : Post (.tuple [t₁, t₂]),
      (∀ s m', Expr.Wp [] Inv R A (body (0, Inv) (0, Q) s) m' → Inv s m') →
      Inv (a, (b, ())) m) :
    Expr.Wp [] Q R A (.loop (.mkTuple (.cons e₁ (.cons e₂ .nil))) body) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  exact he₁ _ (he₂ _ h)

theorem wp_call_fwd1 {a : HareTy} {ts : List HareTy} (S : FnSpec [a] (.tagged ts))
    (x : Val a) (m : _root_.Mem 64) (Q : Post (.tagged ts)) (A : AbortPost)
    (hS : S ⟨x, ()⟩ m Q A) :
    Expr.Wp [] Q Q A (.call S (.cons (.var x) .nil)) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  exact ⟨Q, A, hS, fun _ _ h => h, fun _ _ h => h⟩

theorem wp_call_fwd2 {a b : HareTy} {ts : List HareTy} (S : FnSpec [a, b] (.tagged ts))
    (x : Val a) (y : Val b) (m : _root_.Mem 64) (Q : Post (.tagged ts)) (A : AbortPost)
    (hS : S ⟨x, y, ()⟩ m Q A) :
    Expr.Wp [] Q Q A (.call S (.cons (.var x) (.cons (.var y) .nil))) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  exact ⟨Q, A, hS, fun _ _ h => h, fun _ _ h => h⟩

theorem wp_call2_vc {retTy r t₁ t₂ : HareTy}
    (f : FnSpec [t₁, t₂] r) (a : Val t₁) (b : Val t₂) (m : _root_.Mem 64)
    {Q : Post r} {Qret : Post retTy} {A : AbortPost}
    (h : f (a, (b, ())) m Q A) :
    Expr.Wp [] Q Qret A (.call f (.cons (.var a) (.cons (.var b) .nil))) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  rw [unwindIfNever_nil]
  exact ⟨Q, A, h, fun _ _ hp => hp, fun _ _ ha => ha⟩

theorem wp_call2_const2 {retTy a b r : HareTy} {ρ : _} (f : FnSpec [a, b] r)
    (x : Val a) (y : Val b) (m : _root_.Mem 64) {Q : Post r} {Qret : Post retTy}
    {A : AbortPost} (P : Post r)
    (hf : f (x, (y, ())) m P (fun _ _ => False)) (hQ : ∀ v m', P v m' → Q v m')
    (hr : r ≠ .never := by decide) :
    Expr.Wp ρ Q Qret A (Builders.call2 f (.var x) (.const y)) m := by
  dsimp only [Builders.call2, Expr.Wp, ExprList.Wp]
  cases r with
  | never => exact absurd rfl hr
  | _ => exact ⟨P, (fun _ _ => False), hf, hQ, fun _ _ hF => False.elim hF⟩

theorem wp_call4_eval {retTy r t₁ t₂ t₃ t₄ : HareTy}
    (f : FnSpec [t₁, t₂, t₃, t₄] r)
    {e₁ : Expr Val Label FnSpec retTy t₁} {e₂ : Expr Val Label FnSpec retTy t₂}
    {e₃ : Expr Val Label FnSpec retTy t₃} {e₄ : Expr Val Label FnSpec retTy t₄}
    {m : _root_.Mem 64} {Q : Post r} {Qret : Post retTy} {A : AbortPost}
    {v₁ : Val t₁} {v₂ : Val t₂} {v₃ : Val t₃} {v₄ : Val t₄}
    (h₁ : ∀ Q' : Post t₁, Q' v₁ m → Expr.Wp [] Q' Qret A e₁ m)
    (h₂ : ∀ Q' : Post t₂, Q' v₂ m → Expr.Wp [] Q' Qret A e₂ m)
    (h₃ : ∀ Q' : Post t₃, Q' v₃ m → Expr.Wp [] Q' Qret A e₃ m)
    (h₄ : ∀ Q' : Post t₄, Q' v₄ m → Expr.Wp [] Q' Qret A e₄ m)
    (hf : f (v₁, (v₂, (v₃, (v₄, ())))) m Q A) :
    Expr.Wp [] Q Qret A (.call f (.cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil))))) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  refine h₁ _ (h₂ _ (h₃ _ (h₄ _ ?_)))
  rw [unwindIfNever_nil]
  exact ⟨Q, A, hf, fun _ _ hp => hp, fun _ _ ha => ha⟩

end

end LeanQbe.T.Frontend.Hare.Std
