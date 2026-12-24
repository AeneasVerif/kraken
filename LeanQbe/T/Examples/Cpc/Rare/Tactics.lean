/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Sem
public meta import Lean.Elab.Tactic
meta import Lean
import Init.Omega
import Init.Data.BitVec.Lemmas

/-!
# Proof Automation for Verified RARE Rules (`Cpc.Rare.Tactics`)

Exports theorem-level unpacking lemmas and bounded `TacticM` proof automation
for `Rule.Sound` and `RewriteRule.Sound` goals (`<= std3`, `[M3]` firewall clean):

1. `rare_unpack` — decomposes `Rule.Sound` / `RewriteRule.Sound`, unfolds `SemGuardHolds`,
   `PatDenotes`, `PatListDenotes`, `AppvItemsDenotes`, and `evalPatPureOp?` / `AppvSemOp`,
   unifies shared `SemInst` registers (`terms`/`wilds`/`lists`/`nums`), and reduces to pure
   domain goals over `Prop`, `BitVec w`, `Int`, or generic `Value`.
2. `rare_bool` — closes Boolean, Equality, and ITE RARE rules (fixed-arity and variadic).
3. `rare_bv` — closes width-polymorphic, indexed, arithmetic, comparison, and variadic BV rules.
4. `rare_arith` — closes integer arithmetic and comparison RARE rules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Concrete Operator & Algebra Lemmas for Unpacking -/

public section

theorem patDenotes_app_op_iff {tm : TheoryModel} {si : SemInst tm}
    (op : NodeOp) (args : List Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.app op.toUInt16 args) v ↔
      isRarePureOp op = true ∧
      ∃ childDvs, PatListDenotes tm si args childDvs ∧ evalPatPureOp? tm op childDvs = some v := by
  constructor
  · rintro ⟨sop, childDvs, h1, h2, h3, h4⟩
    rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at h1
    subst h1; exact ⟨h2, childDvs, h3, h4⟩
  · rintro ⟨hp, childDvs, hlist, hev⟩
    exact ⟨op, childDvs, NodeOp.ofUInt16?_toUInt16 op, hp, hlist, hev⟩

theorem patDenotes_appv_op_iff {tm : TheoryModel} {si : SemInst tm}
    (op : NodeOp) (se : Bool) (items : List Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.appv op.toUInt16 se items) v ↔
      isVariadicOp op = true ∧
      ∃ childDvs, AppvItemsDenotes tm si items childDvs ∧ AppvSemOp tm op se childDvs v := by
  constructor
  · rintro ⟨sop, childDvs, h1, h2, h3, h4⟩
    rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at h1
    subst h1; exact ⟨h2, childDvs, h3, h4⟩
  · rintro ⟨hv, childDvs, hitems, hev⟩
    exact ⟨op, childDvs, NodeOp.ofUInt16?_toUInt16 op, hv, hitems, hev⟩

theorem patDenotes_const_op_iff {tm : TheoryModel} {si : SemInst tm}
    (op : NodeOp) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.const op.toUInt16) v ↔
      isRareConstOp op = true ∧ evalPatPureOp? tm op [] = some v := by
  constructor
  · rintro ⟨sop, h1, h2, h3⟩
    rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at h1
    subst h1; exact ⟨h2, h3⟩
  · rintro ⟨hc, hev⟩
    exact ⟨op, NodeOp.ofUInt16?_toUInt16 op, hc, hev⟩

private theorem append_eq_map_aux {α β : Type} {f : α → β} :
    ∀ {xs ys : List β} {zs : List α}, xs ++ ys = zs.map f →
      ∃ as bs : List α, zs = as ++ bs ∧ xs = as.map f ∧ ys = bs.map f
  | [], ys, zs, h => ⟨[], zs, rfl, rfl, h⟩
  | _ :: _, _, [], h => by cases h
  | x :: xs, ys, z :: zs, h => by
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
    rcases append_eq_map_aux h.2 with ⟨as, bs, rfl, rfl, rfl⟩
    exact ⟨z :: as, bs, rfl, by simp [h.1], rfl⟩

theorem append_eq_map {α β : Type} {f : α → β} {xs ys : List β} {zs : List α}
    (h : xs ++ ys = zs.map f) :
    ∃ as bs : List α, zs = as ++ bs ∧ xs = as.map f ∧ ys = bs.map f :=
  append_eq_map_aux h

theorem cons_eq_map {α β : Type} {f : α → β} {y : β} {ys : List β} {zs : List α}
    (h : y :: ys = zs.map f) :
    ∃ z zs', zs = z :: zs' ∧ y = f z ∧ ys = zs'.map f := by
  cases zs with
  | nil => cases h
  | cons z zs' =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨z, zs', rfl, h.1, h.2⟩

theorem nil_eq_map_iff {α β : Type} (f : α → β) (zs : List α) :
    [] = zs.map f ↔ zs = [] := by
  cases zs <;> simp

theorem appvSemOp_bool_false_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : sop = .and ∨ sop = .or ∨ sop = .xor)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm sop false dvs v ↔
      ∃ ps : List Prop, dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧
        v = ⟨.bool, boolVariadicFold sop ps⟩ := by
  rcases v with ⟨σv, valV⟩
  have hsort : AppvSemOp tm sop false dvs ⟨σv, valV⟩ → σv = .bool := by
    intro h
    rcases h with ⟨_, hnil⟩ | ⟨hf, _⟩ | ⟨_, hev⟩
    · rcases hsop with rfl | rfl | rfl <;>
        · dsimp only [IsVariadicNil] at hnil; exact (Sigma.mk.inj hnil).1
    · cases hf
    · have hp : isRarePureOp sop = true := by rcases hsop with rfl | rfl | rfl <;> rfl
      have hn : isIndexedBvOp sop = false := by rcases hsop with rfl | rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? hn .bool hp] at hev
      rcases (evalPatPureOp?_bool_nary_iff hsop).mp hev with ⟨_, _, hv⟩
      exact (Sigma.mk.inj hv).1
  constructor
  · intro h
    obtain rfl : σv = .bool := hsort h
    exact (appvSemOp_bool_iff hsop).mp h
  · rintro ⟨ps, h1, h2⟩
    have hvEq : σv = .bool := (Sigma.mk.inj h2).1
    subst hvEq
    exact (appvSemOp_bool_iff hsop).mpr ⟨ps, h1, h2⟩

end

public section

theorem appvSemOp_bv_false_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : isBvVariadicOp sop = true)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm sop false dvs v ↔
      ∃ (w : Nat) (xs : List (BitVec w)), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold sop xs⟩ := by
  rcases v with ⟨σv, valV⟩
  have hsort : AppvSemOp tm sop false dvs ⟨σv, valV⟩ → ∃ w, σv = .bv w := by
    intro h
    rcases h with ⟨_, hnil⟩ | ⟨hf, _⟩ | ⟨_, hev⟩
    · rcases isBvVariadicOp_cases hsop with rfl | rfl | rfl | rfl | rfl <;>
        · rcases hnil with ⟨w', _, hv⟩; exact ⟨w', (Sigma.mk.inj hv).1⟩
    · cases hf
    · have hvar : isVariadicOp sop = true := by
        rcases isBvVariadicOp_cases hsop with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_bv_nary_iff hsop] at hev
      rcases hev with ⟨w', _, _, _, hv⟩
      exact ⟨w', (Sigma.mk.inj hv).1⟩
  constructor
  · intro h
    rcases hsort h with ⟨w, rfl⟩
    rcases (appvSemOp_bv_iff hsop).mp h with ⟨xs, h1, h2, h3⟩
    exact ⟨w, xs, h1, h2, congrArg (Sigma.mk (SmtSort.bv w)) h3⟩
  · rintro ⟨w, xs, h1, h2, h3⟩
    rcases (Sigma.mk.inj h3).1 with rfl
    exact (appvSemOp_bv_iff hsop).mpr ⟨xs, h1, h2, dynVal_bv_inj h3⟩

theorem appvSemOp_int_false_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : isIntVariadicOp sop = true)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm sop false dvs v ↔
      ∃ ns : List Int, dvs = ns.map (fun z => ⟨.int, z⟩) ∧
        v = ⟨.int, intVariadicFold sop ns⟩ := by
  rcases v with ⟨σv, valV⟩
  have hsort : AppvSemOp tm sop false dvs ⟨σv, valV⟩ → σv = .int := by
    intro h
    rcases h with ⟨_, hnil⟩ | ⟨hf, _⟩ | ⟨_, hev⟩
    · rcases isIntVariadicOp_cases hsop with rfl | rfl <;>
        · dsimp only [IsVariadicNil] at hnil; exact (Sigma.mk.inj hnil).1
    · cases hf
    · have hvar : isVariadicOp sop = true := by
        rcases isIntVariadicOp_cases hsop with rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_int_nary_iff hsop] at hev
      rcases hev with ⟨_, _, hv⟩
      exact (Sigma.mk.inj hv).1
  constructor
  · intro h
    obtain rfl : σv = .int := hsort h
    exact (appvSemOp_int_iff hsop).mp h
  · rintro ⟨ns, h1, h2⟩
    have hvEq : σv = .int := (Sigma.mk.inj h2).1
    subst hvEq
    exact (appvSemOp_int_iff hsop).mpr ⟨ns, h1, h2⟩

theorem bvOfNat_ones_eq_allOnes {w : Nat} :
    BitVec.ofNat w (((2 : Int) ^ w - 1).toNat) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
  have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  have hpow : (((2 : Int) ^ w - 1 : Int).toNat) = 2 ^ w - 1 := by rw [hpowCast]; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, hpow, Nat.mod_eq_of_lt (by omega)]

theorem intAdd_assoc (a b c : Int) :
    Ops.Ints.intAdd (Ops.Ints.intAdd a b) c = Ops.Ints.intAdd a (Ops.Ints.intAdd b c) := by
  unfold Ops.Ints.intAdd; omega

theorem intAdd_zero_left (a : Int) : Ops.Ints.intAdd 0 a = a := by
  unfold Ops.Ints.intAdd; omega

theorem intAdd_zero_right (a : Int) : Ops.Ints.intAdd a 0 = a := by
  unfold Ops.Ints.intAdd; omega

theorem intMul_assoc (a b c : Int) :
    Ops.Ints.intMul (Ops.Ints.intMul a b) c = Ops.Ints.intMul a (Ops.Ints.intMul b c) :=
  Int.mul_assoc a b c

theorem intMul_one_left (a : Int) : Ops.Ints.intMul 1 a = a := Int.one_mul a

theorem intMul_one_right (a : Int) : Ops.Ints.intMul a 1 = a := Int.mul_one a

theorem boolVariadicFold_and_append (xs ys : List Prop) :
    boolVariadicFold .and (xs ++ ys) =
      Ops.Core.smtAnd (boolVariadicFold .and xs) (boolVariadicFold .and ys) :=
  foldLeft1_append Ops.Core.smtAnd True smtAnd_assoc smtAnd_true_left smtAnd_true_right xs ys

theorem boolVariadicFold_or_append (xs ys : List Prop) :
    boolVariadicFold .or (xs ++ ys) =
      Ops.Core.smtOr (boolVariadicFold .or xs) (boolVariadicFold .or ys) :=
  foldLeft1_append Ops.Core.smtOr False smtOr_assoc smtOr_false_left smtOr_false_right xs ys

theorem boolVariadicFold_xor_append (xs ys : List Prop) :
    boolVariadicFold .xor (xs ++ ys) =
      Ops.Core.smtXor (boolVariadicFold .xor xs) (boolVariadicFold .xor ys) :=
  foldLeft1_append Ops.Core.smtXor False smtXor_assoc smtXor_false_left smtXor_false_right xs ys

theorem bvudiv_self_of_ne_zero {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    Ops.Bv.bvudiv x x = BitVec.ofNat w 1 := by
  cases w with
  | zero => exact absurd (Subsingleton.elim x (0#0)) hx
  | succ k =>
    rw [Ops.Bv.bvudiv_of_ne_zero x hx]
    apply BitVec.eq_of_toNat_eq
    have hxPos : 0 < x.toNat := by
      have hne : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hlt : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero k)
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.div_self hxPos, Nat.mod_eq_of_lt hlt]

theorem bvurem_self {w : Nat} (x : BitVec w) : Ops.Bv.bvurem x x = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvurem]

theorem bvcomp_self {w : Nat} (x : BitVec w) : Ops.Bv.bvcomp x x = 1#1 := by
  simp [Ops.Bv.bvcomp]

theorem bvzeroExtend_zero {w : Nat} (x : BitVec w) :
    Ops.Bv.bvzeroExtend 0 x = (x.cast (Nat.add_zero w).symm) := by
  apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvzeroExtend]

theorem bvrotateLeft_zero {w : Nat} (x : BitVec w) : Ops.Bv.bvrotateLeft 0 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvrotateLeft]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.isLt, Nat.or_zero]

theorem bvrotateRight_zero {w : Nat} (x : BitVec w) : Ops.Bv.bvrotateRight 0 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvrotateRight]
  rw [Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.or_zero]

theorem bvcomp_eq_one_iff {w : Nat} (x y : BitVec w) :
    Ops.Bv.bvcomp x y = 1#1 ↔ x = y := by
  unfold Ops.Bv.bvcomp
  cases h : x == y <;> simp_all

theorem evalPatPureOp?_and_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .and dvs = some v ↔
      ∃ ps : List Prop, dvs = ps.map (fun P => ⟨.bool, P⟩) ∧
        v = ⟨.bool, boolVariadicFold .and ps⟩ := evalPatPureOp?_bool_nary_iff (.inl rfl)

theorem evalPatPureOp?_or_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .or dvs = some v ↔
      ∃ ps : List Prop, dvs = ps.map (fun P => ⟨.bool, P⟩) ∧
        v = ⟨.bool, boolVariadicFold .or ps⟩ := evalPatPureOp?_bool_nary_iff (.inr (.inl rfl))

theorem evalPatPureOp?_xor_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .xor dvs = some v ↔
      ∃ ps : List Prop, dvs = ps.map (fun P => ⟨.bool, P⟩) ∧
        v = ⟨.bool, boolVariadicFold .xor ps⟩ := evalPatPureOp?_bool_nary_iff (.inr (.inr rfl))

theorem evalPatPureOp?_bvnot_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvnot dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.bv w, Ops.Bv.bvnot x⟩ :=
  evalPatPureOp?_bv_un_iff (.inl rfl)

theorem evalPatPureOp?_bvneg_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvneg dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.bv w, Ops.Bv.bvneg x⟩ :=
  evalPatPureOp?_bv_un_iff (.inr rfl)

theorem appvSemOp_and_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {P : Prop} :
    AppvSemOp tm .and se dvs ⟨.bool, P⟩ ↔
      ∃ ps : List Prop, dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧
        (⟨.bool, P⟩ : DynVal tm.R tm.U tm.D) = ⟨.bool, boolVariadicFold .and ps⟩ :=
  appvSemOp_bool_iff (.inl rfl)

theorem appvSemOp_or_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {P : Prop} :
    AppvSemOp tm .or se dvs ⟨.bool, P⟩ ↔
      ∃ ps : List Prop, dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧
        (⟨.bool, P⟩ : DynVal tm.R tm.U tm.D) = ⟨.bool, boolVariadicFold .or ps⟩ :=
  appvSemOp_bool_iff (.inr (.inl rfl))

theorem appvSemOp_xor_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {P : Prop} :
    AppvSemOp tm .xor se dvs ⟨.bool, P⟩ ↔
      ∃ ps : List Prop, dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧
        (⟨.bool, P⟩ : DynVal tm.R tm.U tm.D) = ⟨.bool, boolVariadicFold .xor ps⟩ :=
  appvSemOp_bool_iff (.inr (.inr rfl))

theorem appvSemOp_and_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .and false dvs v ↔ ∃ ps : List Prop,
      dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧ v = ⟨.bool, boolVariadicFold .and ps⟩ :=
  appvSemOp_bool_false_iff (.inl rfl)

theorem appvSemOp_or_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .or false dvs v ↔ ∃ ps : List Prop,
      dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧ v = ⟨.bool, boolVariadicFold .or ps⟩ :=
  appvSemOp_bool_false_iff (.inr (.inl rfl))

theorem appvSemOp_xor_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .xor false dvs v ↔ ∃ ps : List Prop,
      dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧ v = ⟨.bool, boolVariadicFold .xor ps⟩ :=
  appvSemOp_bool_false_iff (.inr (.inr rfl))

theorem appvSemOp_bvand_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .bvand false dvs v ↔
      ∃ (w : Nat) (xs : List (BitVec w)), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold .bvand xs⟩ :=
  appvSemOp_bv_false_iff rfl

theorem appvSemOp_bvor_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .bvor false dvs v ↔
      ∃ (w : Nat) (xs : List (BitVec w)), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold .bvor xs⟩ :=
  appvSemOp_bv_false_iff rfl

theorem appvSemOp_bvxor_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .bvxor false dvs v ↔
      ∃ (w : Nat) (xs : List (BitVec w)), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold .bvxor xs⟩ :=
  appvSemOp_bv_false_iff rfl

theorem appvSemOp_bvadd_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .bvadd false dvs v ↔
      ∃ (w : Nat) (xs : List (BitVec w)), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold .bvadd xs⟩ :=
  appvSemOp_bv_false_iff rfl

theorem appvSemOp_bvmul_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .bvmul false dvs v ↔
      ∃ (w : Nat) (xs : List (BitVec w)), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold .bvmul xs⟩ :=
  appvSemOp_bv_false_iff rfl

theorem appvSemOp_intAdd_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .intAdd false dvs v ↔
      ∃ ns : List Int, dvs = ns.map (fun z => ⟨.int, z⟩) ∧
        v = ⟨.int, intVariadicFold .intAdd ns⟩ :=
  appvSemOp_int_false_iff rfl

theorem appvSemOp_intMul_false_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    AppvSemOp tm .intMul false dvs v ↔
      ∃ ns : List Int, dvs = ns.map (fun z => ⟨.int, z⟩) ∧
        v = ⟨.int, intVariadicFold .intMul ns⟩ :=
  appvSemOp_int_false_iff rfl

theorem evalPatPureOp?_bv_nary_simp {tm : TheoryModel} {op : NodeOp}
    (hop : isBvVariadicOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
        dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧ v = ⟨.bv w, bvVariadicFold op (x0 :: xs)⟩ :=
  evalPatPureOp?_bv_nary_iff hop

theorem evalPatPureOp?_bvZeroExtend_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvZeroExtend dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧ v = ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩ :=
  evalPatPureOp?_bv_indexed1_iff (.inl rfl)

theorem evalPatPureOp?_bvSignExtend_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvSignExtend dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧ v = ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩ :=
  evalPatPureOp?_bv_indexed1_iff (.inr (.inl rfl))

theorem evalPatPureOp?_bvRepeat_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvRepeat dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧ v = ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩ :=
  evalPatPureOp?_bv_indexed1_iff (.inr (.inr (.inl rfl)))

theorem evalPatPureOp?_bvRotateLeft_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvRotateLeft dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧ v = ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩ :=
  evalPatPureOp?_bv_indexed1_iff (.inr (.inr (.inr (.inl rfl))))

theorem evalPatPureOp?_bvRotateRight_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvRotateRight dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧ v = ⟨.bv w, Ops.Bv.bvrotateRight k x⟩ :=
  evalPatPureOp?_bv_indexed1_iff (.inr (.inr (.inr (.inr rfl))))

theorem evalPatPureOp?_bvand_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvand dvs = some v ↔ ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
      dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧ v = ⟨.bv w, bvVariadicFold .bvand (x0 :: xs)⟩ :=
  evalPatPureOp?_bv_nary_iff rfl

theorem evalPatPureOp?_bvor_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvor dvs = some v ↔ ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
      dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧ v = ⟨.bv w, bvVariadicFold .bvor (x0 :: xs)⟩ :=
  evalPatPureOp?_bv_nary_iff rfl

theorem evalPatPureOp?_bvxor_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvxor dvs = some v ↔ ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
      dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧ v = ⟨.bv w, bvVariadicFold .bvxor (x0 :: xs)⟩ :=
  evalPatPureOp?_bv_nary_iff rfl

theorem evalPatPureOp?_bvadd_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvadd dvs = some v ↔ ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
      dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧ v = ⟨.bv w, bvVariadicFold .bvadd (x0 :: xs)⟩ :=
  evalPatPureOp?_bv_nary_iff rfl

theorem evalPatPureOp?_bvmul_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvmul dvs = some v ↔ ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
      dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧ v = ⟨.bv w, bvVariadicFold .bvmul (x0 :: xs)⟩ :=
  evalPatPureOp?_bv_nary_iff rfl

theorem evalPatPureOp?_bvsub_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsub dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvsub x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvudiv_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvudiv dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvudiv x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvurem_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvurem dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvurem x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvult_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvult dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvult x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvule_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvule dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvule x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvslt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvslt dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvslt x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvugt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvugt dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvugt x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvuge_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvuge dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvuge x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvsgt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsgt dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvsgt x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvsge_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsge dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvsge x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_bvnand_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvnand dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvnand x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvnor_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvnor dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvnor x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvxnor_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvxnor dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvxnor x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvshl_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvshl dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvshl x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvlshr_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvlshr dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvlshr x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem evalPatPureOp?_bvashr_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvashr dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv w, Ops.Bv.bvashr x y⟩ :=
  evalPatPureOp?_bv_bin_iff rfl

theorem appvSemOp_bvand_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm .bvand se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold .bvand xs :=
  appvSemOp_bv_iff rfl

theorem appvSemOp_bvor_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm .bvor se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold .bvor xs :=
  appvSemOp_bv_iff rfl

theorem appvSemOp_bvxor_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm .bvxor se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold .bvxor xs :=
  appvSemOp_bv_iff rfl

theorem appvSemOp_bvadd_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm .bvadd se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold .bvadd xs :=
  appvSemOp_bv_iff rfl

theorem appvSemOp_bvmul_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm .bvmul se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold .bvmul xs :=
  appvSemOp_bv_iff rfl

theorem appvSemOp_intAdd_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {n : Int} :
    AppvSemOp tm .intAdd se dvs ⟨.int, n⟩ ↔
      ∃ ns : List Int, dvs = ns.map (fun z => ⟨.int, z⟩) ∧
        (⟨.int, n⟩ : DynVal tm.R tm.U tm.D) = ⟨.int, intVariadicFold .intAdd ns⟩ :=
  appvSemOp_int_iff rfl

theorem appvSemOp_intMul_iff {tm : TheoryModel} {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {n : Int} :
    AppvSemOp tm .intMul se dvs ⟨.int, n⟩ ↔
      ∃ ns : List Int, dvs = ns.map (fun z => ⟨.int, z⟩) ∧
        (⟨.int, n⟩ : DynVal tm.R tm.U tm.D) = ⟨.int, intVariadicFold .intMul ns⟩ :=
  appvSemOp_int_iff rfl

theorem evalPatPureOp?_bvsle_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvsle dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bool, Ops.Bv.bvsle x y⟩ :=
  evalPatPureOp?_bv_cmp_iff rfl

theorem evalPatPureOp?_intNeg_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intNegOp dvs = some v ↔
      ∃ a : Int, dvs = [⟨.int, a⟩] ∧ v = ⟨.int, Ops.Ints.intNeg a⟩ :=
  evalPatPureOp?_int_un_iff rfl

theorem evalPatPureOp?_intAbs_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intAbs dvs = some v ↔
      ∃ a : Int, dvs = [⟨.int, a⟩] ∧ v = ⟨.int, Ops.Ints.intAbs a⟩ :=
  evalPatPureOp?_int_un_iff rfl

theorem evalPatPureOp?_intSub_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intSub dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.int, Ops.Ints.intSub a b⟩ :=
  evalPatPureOp?_int_bin_iff rfl

theorem evalPatPureOp?_intLe_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intLe dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.bool, Ops.Ints.intLe a b⟩ :=
  evalPatPureOp?_int_cmp_iff rfl

theorem evalPatPureOp?_intLt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intLt dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.bool, Ops.Ints.intLt a b⟩ :=
  evalPatPureOp?_int_cmp_iff rfl

theorem evalPatPureOp?_intGe_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intGe dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.bool, Ops.Ints.intGe a b⟩ :=
  evalPatPureOp?_int_cmp_iff rfl

theorem evalPatPureOp?_intGt_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intGt dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.bool, Ops.Ints.intGt a b⟩ :=
  evalPatPureOp?_int_cmp_iff rfl

theorem evalPatPureOp?_intAdd_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intAdd dvs = some v ↔ ∃ ns : List Int,
      dvs = ns.map (fun z => ⟨.int, z⟩) ∧ v = ⟨.int, intVariadicFold .intAdd ns⟩ :=
  evalPatPureOp?_int_nary_iff rfl

theorem evalPatPureOp?_intMul_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intMul dvs = some v ↔ ∃ ns : List Int,
      dvs = ns.map (fun z => ⟨.int, z⟩) ∧ v = ⟨.int, intVariadicFold .intMul ns⟩ :=
  evalPatPureOp?_int_nary_iff rfl

theorem bvOfNat_zero_getLsbD (w i : Nat) : (BitVec.ofNat w 0).getLsbD i = false := by
  simp

theorem bvOfNat_zero_toNat (w : Nat) : (BitVec.ofNat w 0).toNat = 0 := by
  simp

theorem map_dyn_bool_eq_iff {R : Type} {U D : Nat → Type} {xs ys : List Prop} :
    xs.map (fun Q => (⟨.bool, Q⟩ : DynVal R U D)) = ys.map (fun Q => ⟨.bool, Q⟩) ↔ xs = ys := by
  refine ⟨fun h => ?_, congrArg _⟩
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congr (congrArg List.cons (eq_of_heq (Sigma.mk.inj h.1).2)) (ih h.2)

theorem map_dyn_bv_eq_iff {R : Type} {U D : Nat → Type} {w : Nat} {xs ys : List (BitVec w)} :
    xs.map (fun x => (⟨.bv w, x⟩ : DynVal R U D)) = ys.map (fun x => ⟨.bv w, x⟩) ↔ xs = ys := by
  refine ⟨fun h => ?_, congrArg _⟩
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congr (congrArg List.cons (dynVal_bv_inj h.1)) (ih h.2)

theorem map_dyn_int_eq_iff {R : Type} {U D : Nat → Type} {xs ys : List Int} :
    xs.map (fun z => (⟨.int, z⟩ : DynVal R U D)) = ys.map (fun z => ⟨.int, z⟩) ↔ xs = ys := by
  refine ⟨fun h => ?_, congrArg _⟩
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congr (congrArg List.cons (eq_of_heq (Sigma.mk.inj h.1).2)) (ih h.2)

theorem boolVariadicFold_and_nil : boolVariadicFold .and [] = True := by
  dsimp only [boolVariadicFold]; exact foldLeft1_nil _ _
theorem boolVariadicFold_or_nil : boolVariadicFold .or [] = False := by
  dsimp only [boolVariadicFold]; exact foldLeft1_nil _ _
theorem boolVariadicFold_xor_nil : boolVariadicFold .xor [] = False := by
  dsimp only [boolVariadicFold]; exact foldLeft1_nil _ _

theorem boolVariadicFold_and_cons (a : Prop) (xs : List Prop) :
    boolVariadicFold .and (a :: xs) = Ops.Core.smtAnd a (boolVariadicFold .and xs) :=
  foldLeft1_prepend _ _ smtAnd_assoc smtAnd_true_left smtAnd_true_right xs a

theorem boolVariadicFold_or_cons (a : Prop) (xs : List Prop) :
    boolVariadicFold .or (a :: xs) = Ops.Core.smtOr a (boolVariadicFold .or xs) :=
  foldLeft1_prepend _ _ smtOr_assoc smtOr_false_left smtOr_false_right xs a

theorem boolVariadicFold_xor_cons (a : Prop) (xs : List Prop) :
    boolVariadicFold .xor (a :: xs) = Ops.Core.smtXor a (boolVariadicFold .xor xs) :=
  foldLeft1_prepend _ _ smtXor_assoc smtXor_false_left smtXor_false_right xs a

theorem bvVariadicFold_bvand_nil {w : Nat} : bvVariadicFold .bvand [] = BitVec.allOnes w := by
  dsimp only [bvVariadicFold]; exact foldLeft1_nil _ _
theorem bvVariadicFold_bvor_nil {w : Nat} : bvVariadicFold .bvor [] = 0#w := by
  dsimp only [bvVariadicFold]; exact foldLeft1_nil _ _
theorem bvVariadicFold_bvxor_nil {w : Nat} : bvVariadicFold .bvxor [] = 0#w := by
  dsimp only [bvVariadicFold]; exact foldLeft1_nil _ _
theorem bvVariadicFold_bvadd_nil {w : Nat} : bvVariadicFold .bvadd [] = 0#w := by
  dsimp only [bvVariadicFold]; exact foldLeft1_nil _ _
theorem bvVariadicFold_bvmul_nil {w : Nat} : bvVariadicFold .bvmul [] = BitVec.ofNat w 1 := by
  dsimp only [bvVariadicFold]; exact foldLeft1_nil _ _

theorem bvVariadicFold_bvand_cons {w : Nat} (a : BitVec w) (xs : List (BitVec w)) :
    bvVariadicFold .bvand (a :: xs) = Ops.Bv.bvand a (bvVariadicFold .bvand xs) :=
  foldLeft1_prepend _ _ bvand_assoc bvand_allOnes_left bvand_allOnes_right xs a

theorem bvVariadicFold_bvor_cons {w : Nat} (a : BitVec w) (xs : List (BitVec w)) :
    bvVariadicFold .bvor (a :: xs) = Ops.Bv.bvor a (bvVariadicFold .bvor xs) :=
  foldLeft1_prepend _ _ bvor_assoc bvor_zero_left bvor_zero_right xs a

theorem bvVariadicFold_bvxor_cons {w : Nat} (a : BitVec w) (xs : List (BitVec w)) :
    bvVariadicFold .bvxor (a :: xs) = Ops.Bv.bvxor a (bvVariadicFold .bvxor xs) :=
  foldLeft1_prepend _ _ bvxor_assoc bvxor_zero_left bvxor_zero_right xs a

theorem bvVariadicFold_bvadd_cons {w : Nat} (a : BitVec w) (xs : List (BitVec w)) :
    bvVariadicFold .bvadd (a :: xs) = Ops.Bv.bvadd a (bvVariadicFold .bvadd xs) :=
  foldLeft1_prepend _ _ bvadd_assoc bvadd_zero_left bvadd_zero_right xs a

theorem bvVariadicFold_bvmul_cons {w : Nat} (a : BitVec w) (xs : List (BitVec w)) :
    bvVariadicFold .bvmul (a :: xs) = Ops.Bv.bvmul a (bvVariadicFold .bvmul xs) :=
  foldLeft1_prepend _ _ bvmul_assoc bvmul_one_left bvmul_one_right xs a

theorem bvVariadicFold_bvand_append {w : Nat} (xs ys : List (BitVec w)) :
    bvVariadicFold .bvand (xs ++ ys) =
      Ops.Bv.bvand (bvVariadicFold .bvand xs) (bvVariadicFold .bvand ys) :=
  foldLeft1_append _ _ bvand_assoc bvand_allOnes_left bvand_allOnes_right xs ys

theorem bvVariadicFold_bvor_append {w : Nat} (xs ys : List (BitVec w)) :
    bvVariadicFold .bvor (xs ++ ys) =
      Ops.Bv.bvor (bvVariadicFold .bvor xs) (bvVariadicFold .bvor ys) :=
  foldLeft1_append _ _ bvor_assoc bvor_zero_left bvor_zero_right xs ys

theorem bvVariadicFold_bvxor_append {w : Nat} (xs ys : List (BitVec w)) :
    bvVariadicFold .bvxor (xs ++ ys) =
      Ops.Bv.bvxor (bvVariadicFold .bvxor xs) (bvVariadicFold .bvxor ys) :=
  foldLeft1_append _ _ bvxor_assoc bvxor_zero_left bvxor_zero_right xs ys

theorem bvVariadicFold_bvadd_append {w : Nat} (xs ys : List (BitVec w)) :
    bvVariadicFold .bvadd (xs ++ ys) =
      Ops.Bv.bvadd (bvVariadicFold .bvadd xs) (bvVariadicFold .bvadd ys) :=
  foldLeft1_append _ _ bvadd_assoc bvadd_zero_left bvadd_zero_right xs ys

theorem bvVariadicFold_bvmul_append {w : Nat} (xs ys : List (BitVec w)) :
    bvVariadicFold .bvmul (xs ++ ys) =
      Ops.Bv.bvmul (bvVariadicFold .bvmul xs) (bvVariadicFold .bvmul ys) :=
  foldLeft1_append _ _ bvmul_assoc bvmul_one_left bvmul_one_right xs ys

theorem intVariadicFold_intAdd_nil : intVariadicFold .intAdd [] = 0 := by
  dsimp only [intVariadicFold]; exact foldLeft1_nil _ _
theorem intVariadicFold_intMul_nil : intVariadicFold .intMul [] = 1 := by
  dsimp only [intVariadicFold]; exact foldLeft1_nil _ _

theorem intVariadicFold_intAdd_cons (a : Int) (xs : List Int) :
    intVariadicFold .intAdd (a :: xs) = Ops.Ints.intAdd a (intVariadicFold .intAdd xs) :=
  foldLeft1_prepend _ _ intAdd_assoc intAdd_zero_left intAdd_zero_right xs a

theorem intVariadicFold_intMul_cons (a : Int) (xs : List Int) :
    intVariadicFold .intMul (a :: xs) = Ops.Ints.intMul a (intVariadicFold .intMul xs) :=
  foldLeft1_prepend _ _ intMul_assoc intMul_one_left intMul_one_right xs a

theorem intVariadicFold_intAdd_append (xs ys : List Int) :
    intVariadicFold .intAdd (xs ++ ys) =
      Ops.Ints.intAdd (intVariadicFold .intAdd xs) (intVariadicFold .intAdd ys) :=
  foldLeft1_append _ _ intAdd_assoc intAdd_zero_left intAdd_zero_right xs ys

theorem intVariadicFold_intMul_append (xs ys : List Int) :
    intVariadicFold .intMul (xs ++ ys) =
      Ops.Ints.intMul (intVariadicFold .intMul xs) (intVariadicFold .intMul ys) :=
  foldLeft1_append _ _ intMul_assoc intMul_one_left intMul_one_right xs ys

theorem patDenotes_var_iff {tm : TheoryModel} {si : SemInst tm} (r : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.var r) v ↔ si.terms r = some v := Iff.rfl

theorem patDenotes_wild_iff {tm : TheoryModel} {si : SemInst tm} (w : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.wild w) v ↔ si.wilds w = some v := Iff.rfl

theorem patDenotes_num_iff {tm : TheoryModel} {si : SemInst tm} (r : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.num r) v ↔ ∃ z : Int, v = ⟨.int, z⟩ ∧ si.terms r = some v := Iff.rfl

theorem patDenotes_numx_iff {tm : TheoryModel} {si : SemInst tm} (e : List ExprOp)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.numx e) v ↔
      ∃ n : Nat, evalExpr si.nums e = some n ∧ v = ⟨.int, Int.ofNat n⟩ := Iff.rfl

theorem patDenotes_bvlit_iff {tm : TheoryModel} {si : SemInst tm} (rv rw : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.bvlit rv rw) v ↔
      ∃ (w : Nat) (z : Int), 0 < w ∧ w < u64Limit ∧ 0 ≤ z ∧ z < 2 ^ w ∧
        v = ⟨.bv w, BitVec.ofNat w z.toNat⟩ ∧ si.terms rv = some v ∧ si.nums rw = some w := Iff.rfl

theorem patDenotes_bvx_iff {tm : TheoryModel} {si : SemInst tm} (k : BvxKind)
    (e1 e2 : List ExprOp) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.bvx k e1 e2) v ↔
      ∃ (w : Nat) (z : Int), evalBvx si.nums k e1 e2 = some (w, z) ∧
        v = ⟨.bv w, BitVec.ofNat w z.toNat⟩ := Iff.rfl

theorem patDenotes_withGuard_iff {tm : TheoryModel} {si : SemInst tm} (g : Guard)
    (body : Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.withGuard g body) v ↔
      SemGuardHolds tm si g ∧ PatDenotes tm si body v := Iff.rfl

theorem patDenotes_list_iff {tm : TheoryModel} {si : SemInst tm} (l : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.list l) v ↔ False := Iff.rfl

theorem semGuardHolds_sort_bool_iff {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    SemGuardHolds tm si (.sort r .bool) ↔
      ∃ v, si.terms r = some v ∧ v.1 = .bool := Iff.rfl

theorem semGuardHolds_sort_int_iff {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    SemGuardHolds tm si (.sort r .int) ↔
      ∃ v, si.terms r = some v ∧ v.1 = .int := Iff.rfl

theorem semGuardHolds_sort_real_iff {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    SemGuardHolds tm si (.sort r .real) ↔
      ∃ v, si.terms r = some v ∧ v.1 = .real := Iff.rfl

theorem semGuardHolds_sort_seq_iff {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    SemGuardHolds tm si (.sort r .seq) ↔
      ∃ v, si.terms r = some v ∧ ∃ elem, v.1 = .seq elem := Iff.rfl

theorem semGuardHolds_sort_bv_iff {tm : TheoryModel} {si : SemInst tm} (r rw : Nat) :
    SemGuardHolds tm si (.sort r (.bv rw)) ↔
      ∃ v, si.terms r = some v ∧
        ∃ w, si.nums rw = some w ∧ 0 < w ∧ w < u64Limit ∧ v.1 = .bv w := Iff.rfl

theorem semGuardHolds_sort_same_iff {tm : TheoryModel} {si : SemInst tm} (r1 r2 : Nat) :
    SemGuardHolds tm si (.sort r1 (.same r2)) ↔
      ∃ v, si.terms r1 = some v ∧ ∃ v2, si.terms r2 = some v2 ∧
        sortTagOfSmtSort v.1 = sortTagOfSmtSort v2.1 ∧
        smtBvWidth v.1 = smtBvWidth v2.1 := Iff.rfl

theorem semGuardHolds_numv_iff {tm : TheoryModel} {si : SemInst tm} (rn r : Nat) :
    SemGuardHolds tm si (.numv rn r) ↔
      ∃ dv n, si.terms r = some dv ∧ si.nums rn = some n ∧
        n < u64Limit ∧ SemNumVal n dv := Iff.rfl

theorem semGuardHolds_width_iff {tm : TheoryModel} {si : SemInst tm} (rn r : Nat) :
    SemGuardHolds tm si (.width rn r) ↔
      ∃ (w : Nat) (x : BitVec w), si.terms r = some ⟨.bv w, x⟩ ∧
        si.nums rn = some w ∧ 0 < w ∧ w < u64Limit := Iff.rfl

theorem semGuardHolds_gnum_iff {tm : TheoryModel} {si : SemInst tm} (rel : NumRel)
    (e1 e2 : List ExprOp) :
    SemGuardHolds tm si (.gnum rel e1 e2) ↔
      ∃ v1 v2, evalExpr si.nums e1 = some v1 ∧ evalExpr si.nums e2 = some v2 ∧
        evalNumRel rel v1 v2 = true := Iff.rfl

theorem semGuardHolds_glit_iff {tm : TheoryModel} {si : SemInst tm} (pred : LitPred)
    (r : Nat) (e : List ExprOp) :
    SemGuardHolds tm si (.glit pred r e) ↔
      ∃ dv w z, si.terms r = some dv ∧ SemLitVal w z dv ∧
        evalLitPred si.nums pred w z e = true := Iff.rfl

theorem bvzeroExtend_dyn_zero {R : Type} {U D : Nat → Type} {w : Nat} (x : BitVec w) :
    (⟨.bv (w + 0), Ops.Bv.bvzeroExtend 0 x⟩ : DynVal R U D) = ⟨.bv w, x⟩ := by
  rw [bvzeroExtend_zero]
  have h : ∀ {n : Nat} (heq : n = w),
      (⟨.bv n, x.cast heq.symm⟩ : DynVal R U D) = ⟨.bv w, x⟩ := by
    intro n heq; subst heq; rfl
  exact h (Nat.add_zero w)

theorem uInt64_ofNat_toNat_zero : (UInt64.ofNat 0).toNat = 0 := rfl

theorem uInt64_ofNat_toNat_one : (UInt64.ofNat 1).toNat = 1 := rfl

theorem int_ofNat_inj_iff {a b : Nat} : Int.ofNat a = Int.ofNat b ↔ a = b :=
  ⟨Int.ofNat.inj, congrArg Int.ofNat⟩

theorem int_ofNat_eq_zero_iff {a : Nat} : Int.ofNat a = (0 : Int) ↔ a = 0 :=
  ⟨Int.ofNat.inj, fun h => h ▸ rfl⟩

theorem zero_eq_int_ofNat_iff {a : Nat} : (0 : Int) = Int.ofNat a ↔ 0 = a :=
  ⟨Int.ofNat.inj, fun h => h ▸ rfl⟩

theorem uInt64_ofNat_toNat_of_lt {n : Nat} (h : n < u64Limit) : (UInt64.ofNat n).toNat = n := by
  have hMod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt h
  simpa [UInt64.toNat_ofNat'] using hMod

theorem evalExpr_pushi_singleton (nums : Nat → Option Nat) (imm : UInt64) :
    evalExpr nums [.pushi imm] = some imm.toNat := by
  dsimp only [evalExpr, evalExprGo, evalExprStep, maxRpnDepth]; rfl

theorem evalExpr_pushr_eq_some_iff (nums : Nat → Option Nat) (rn v : Nat) :
    evalExpr nums [.pushr rn] = some v ↔
      rn < maxNumRegs ∧ nums rn = some v ∧ v < u64Limit := by
  dsimp only [evalExpr, evalExprGo, evalExprStep, maxRpnDepth]
  simp only [List.length_nil]
  by_cases hlt : rn < maxNumRegs
  · simp only [hlt, decide_true, Nat.zero_lt_succ, Bool.true_and, ↓reduceIte, true_and]
    cases hnum : nums rn with
    | none =>
      dsimp only
      simp only [reduceCtorEq, false_iff, not_and]
      intro h; cases h
    | some x =>
      by_cases hx : x < u64Limit
      · dsimp only
        simp only [hx, ↓reduceIte]
        dsimp only [evalExprGo]
        simp only [Option.some.injEq]
        exact ⟨fun h => ⟨h, h ▸ hx⟩, fun ⟨h1, _⟩ => h1⟩
      · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        rintro h1 hv
        exact hx ((Option.some.inj h1).symm ▸ hv)
  · simp only [hlt, decide_false, Bool.false_and, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h; cases h

theorem evalBvx_zero_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .zero e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧ z = 0 := by
  unfold evalBvx
  cases he2 : evalExpr nums e2 with
  | none => simp
  | some w2 =>
    by_cases hw : 0 < w2
    · constructor
      · intro h
        simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hw, rfl⟩
      · rintro ⟨hwEq, _, rfl⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; simp [hw]
    · constructor
      · intro h; simp [hw] at h
      · rintro ⟨hwEq, hwPos, _⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; exact absurd hwPos hw

theorem evalBvx_ones_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .ones e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧ z = (2 : Int) ^ w - 1 := by
  unfold evalBvx
  cases he2 : evalExpr nums e2 with
  | none => simp
  | some w2 =>
    by_cases hw : 0 < w2
    · constructor
      · intro h
        simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hw, rfl⟩
      · rintro ⟨hwEq, _, rfl⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; simp [hw]
    · constructor
      · intro h; simp [hw] at h
      · rintro ⟨hwEq, hwPos, _⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; exact absurd hwPos hw

theorem evalBvx_val_iff (nums : Nat → Option Nat) (e1 e2 : List ExprOp)
    {w : Nat} {z : Int} :
    evalBvx nums .val e1 e2 = some (w, z) ↔
      evalExpr nums e2 = some w ∧ 0 < w ∧
      ∃ v, evalExpr nums e1 = some v ∧ Int.ofNat v < (2 : Int) ^ w ∧ z = Int.ofNat v := by
  unfold evalBvx
  cases he2 : evalExpr nums e2 with
  | none => simp
  | some w2 =>
    by_cases hw : 0 < w2
    · simp only [hw, ↓reduceIte]
      cases he1 : evalExpr nums e1 with
      | none => simp
      | some v =>
        by_cases hv : Int.ofNat v < (2 : Int) ^ w2
        · constructor
          · intro h
            simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hw, v, rfl, hv, rfl⟩
          · rintro ⟨hwEq, _, v', he1', _, rfl⟩
            simp only [Option.some.injEq] at hwEq he1'
            subst hwEq; subst he1'
            simp only [hv, ↓reduceIte]
        · constructor
          · intro h
            simp only [hv, ↓reduceIte, reduceCtorEq] at h
          · rintro ⟨hwEq, _, v', he1', hv', _⟩
            simp only [Option.some.injEq] at hwEq he1'
            subst hwEq; subst he1'; exact absurd hv' hv
    · constructor
      · intro h; simp [hw] at h
      · rintro ⟨hwEq, hwPos, _⟩
        simp only [Option.some.injEq] at hwEq
        subst hwEq; exact absurd hwPos hw

/-- Unpack a RARE `Rule.Sound` or `RewriteRule.Sound` obligation into pure theory equations. -/
syntax (name := rareUnpackTac) "rare_unpack" : tactic

/-- Discharge Bool, Equality, and ITE RARE soundness goals (`<= std3`). -/
syntax (name := rareBoolTac) "rare_bool" : tactic

/-- Discharge BitVector RARE soundness goals (width-polymorphic, indexed, and variadic). -/
syntax (name := rareBvTac) "rare_bv" : tactic

/-- Discharge Integer arithmetic RARE soundness goals (`<= std3`). -/
syntax (name := rareArithTac) "rare_arith" : tactic

/-- Internal `MetaM` cached `simp only` runner by tag for `ArithRingKit`. -/
syntax (name := rareKitSimpTac)
  "rare_kit_simp" ("dec")? ("at" ident)? ident ("with" "[" term,* "]")? : tactic

/-- Equality of `Sigma.mk` values with a shared first projection. -/
theorem sigma_mk_congr {α : Type _} {β : α → Type _} {a : α} {x y : β a}
    (h : x = y) : (⟨a, x⟩ : Sigma β) = ⟨a, y⟩ :=
  congrArg (Sigma.mk a) h

/-- First-projection width equality extracted from a bitvector `DynVal` equality. -/
theorem dyn_bv_eq_fst {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x : BitVec w1} {y : BitVec w2}
    (h : (⟨.bv w1, x⟩ : DynVal R U D) = ⟨.bv w2, y⟩) : w1 = w2 :=
  SmtSort.bv.inj (Sigma.mk.inj h).1

/-- First-projection sort equality extracted from a `DynVal` equality. -/
theorem dyn_sigma_eq_fst {R : Type} {U D : Nat → Type} {σ1 σ2 : SmtSort}
    {x : Value R U D σ1} {y : Value R U D σ2}
    (h : (⟨σ1, x⟩ : DynVal R U D) = ⟨σ2, y⟩) : σ1 = σ2 :=
  (Sigma.mk.inj h).1

/-- Second-projection value equality extracted from a same-sort `DynVal` equality. -/
theorem dyn_sigma_eq_snd {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {x y : Value R U D σ}
    (h : (⟨σ, x⟩ : DynVal R U D) = ⟨σ, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

end

/-! ## 2. Bounded `TacticM` Implementation (`[M3]` Allowlisted `"Tactics"` Stem) -/

meta section

namespace Detail

open Lean Elab Meta Tactic

private abbrev theoryCore : Nat := 0
private abbrev theoryBv : Nat := 1
private abbrev theoryArith : Nat := 2
private abbrev theoryAll : Nat := 3

private def introUnfoldNames : Array Name := #[``RewriteRule.Sound, ``Rule.Sound]

private def introMemNames : Array Name := #[
  ``List.mem_cons, ``List.not_mem_nil, ``or_false,
  ``forall_eq_or_imp, ``forall_eq, ``List.forall_mem_nil]

private def someInjNames : Array Name := #[``Option.some.injEq]
private def bvPostNames : Array Name := #[``bvOfNat_ones_eq_allOnes, ``Int.toNat_zero]
private def bvExtNames : Array Name := #[``bvzeroExtend_dyn_zero]

private def unpackCommonNames : Array Name := #[
  ``patDenotes_var_iff, ``patDenotes_wild_iff, ``patDenotes_num_iff,
  ``patDenotes_numx_iff, ``patDenotes_bvlit_iff, ``patDenotes_bvx_iff,
  ``patDenotes_withGuard_iff, ``patDenotes_list_iff, ``patDenotes_app_op_iff,
  ``patDenotes_appv_op_iff, ``patDenotes_const_op_iff,
  ``semGuardHolds_sort_bool_iff, ``semGuardHolds_sort_int_iff, ``semGuardHolds_sort_real_iff,
  ``semGuardHolds_sort_seq_iff, ``semGuardHolds_sort_bv_iff, ``semGuardHolds_sort_same_iff,
  ``semGuardHolds_numv_iff, ``semGuardHolds_width_iff, ``semGuardHolds_gnum_iff,
  ``semGuardHolds_glit_iff, ``NodeOp.ofUInt16?_toUInt16,
  ``evalPatPureOp?_boolTrue_iff, ``evalPatPureOp?_boolFalse_iff, ``evalPatPureOp?_not_iff,
  ``evalPatPureOp?_implies_iff, ``evalPatPureOp?_eq_pair_iff, ``evalPatPureOp?_distinct_pair_iff,
  ``evalPatPureOp?_ite_iff, ``evalPatPureOp?_and_iff, ``evalPatPureOp?_or_iff,
  ``evalPatPureOp?_xor_iff, ``appvSemOp_and_false_iff, ``appvSemOp_or_false_iff,
  ``appvSemOp_xor_false_iff, ``SemNumVal, ``SemLitVal, ``maxNumRegs, ``maxTermRegs,
  ``maxWildSlots, ``maxListRegs, ``u64Limit, ``Option.some.injEq, ``List.cons.injEq,
  ``List.map_cons, ``List.map_nil, ``nil_eq_map_iff, ``List.append_nil, ``map_dyn_bool_eq_iff,
  ``true_and, ``and_true, ``exists_eq_left', ``exists_and_left, ``eq_self_iff_true]

private def unpackBvNames : Array Name := #[
  ``evalPatPureOp?_bvnot_iff, ``evalPatPureOp?_bvneg_iff, ``evalPatPureOp?_bvand_iff,
  ``evalPatPureOp?_bvor_iff, ``evalPatPureOp?_bvxor_iff, ``evalPatPureOp?_bvadd_iff,
  ``evalPatPureOp?_bvmul_iff, ``evalPatPureOp?_bvsub_iff, ``evalPatPureOp?_bvudiv_iff,
  ``evalPatPureOp?_bvurem_iff, ``evalPatPureOp?_bvnand_iff, ``evalPatPureOp?_bvnor_iff,
  ``evalPatPureOp?_bvxnor_iff, ``evalPatPureOp?_bvshl_iff, ``evalPatPureOp?_bvlshr_iff,
  ``evalPatPureOp?_bvashr_iff, ``evalPatPureOp?_bvult_iff, ``evalPatPureOp?_bvule_iff,
  ``evalPatPureOp?_bvugt_iff, ``evalPatPureOp?_bvuge_iff, ``evalPatPureOp?_bvslt_iff,
  ``evalPatPureOp?_bvsle_iff, ``evalPatPureOp?_bvsgt_iff, ``evalPatPureOp?_bvsge_iff,
  ``evalPatPureOp?_bv_bin_iff, ``evalPatPureOp?_bv_cmp_iff, ``evalPatPureOp?_bv_nary_simp,
  ``evalPatPureOp?_bvcomp_iff, ``evalPatPureOp?_ubvToInt_iff, ``evalPatPureOp?_sbvToInt_iff,
  ``evalPatPureOp?_bvextract_iff, ``evalPatPureOp?_intToBv_iff, ``evalPatPureOp?_bvZeroExtend_iff,
  ``evalPatPureOp?_bvSignExtend_iff, ``evalPatPureOp?_bvRepeat_iff,
  ``evalPatPureOp?_bvRotateLeft_iff, ``evalPatPureOp?_bvRotateRight_iff,
  ``evalPatPureOp?_bvconcat_pair_iff, ``appvSemOp_bvand_false_iff,
  ``appvSemOp_bvor_false_iff, ``appvSemOp_bvxor_false_iff, ``appvSemOp_bvadd_false_iff,
  ``appvSemOp_bvmul_false_iff, ``appvSemOp_bv_false_iff, ``evalExpr_pushi_singleton,
  ``evalExpr_pushr_eq_some_iff, ``evalBvx_zero_iff, ``evalBvx_ones_iff, ``evalBvx_val_iff,
  ``uInt64_ofNat_toNat_zero, ``uInt64_ofNat_toNat_one, ``Int.toNat_zero, ``Int.ofNat_zero,
  ``int_ofNat_inj_iff, ``int_ofNat_eq_zero_iff, ``zero_eq_int_ofNat_iff,
  ``map_dyn_bv_eq_iff, ``map_dyn_int_eq_iff]

private def unpackArithNames : Array Name := #[
  ``evalPatPureOp?_intNeg_iff, ``evalPatPureOp?_intAbs_iff, ``evalPatPureOp?_intSub_iff,
  ``evalPatPureOp?_intLe_iff, ``evalPatPureOp?_intLt_iff, ``evalPatPureOp?_intGe_iff,
  ``evalPatPureOp?_intGt_iff, ``evalPatPureOp?_intAdd_iff, ``evalPatPureOp?_intMul_iff,
  ``evalPatPureOp?_int_un_iff, ``evalPatPureOp?_int_bin_iff, ``evalPatPureOp?_int_cmp_iff,
  ``evalPatPureOp?_int_nary_iff, ``appvSemOp_intAdd_false_iff, ``appvSemOp_intMul_false_iff,
  ``appvSemOp_int_false_iff, ``evalExpr_pushi_singleton, ``evalExpr_pushr_eq_some_iff,
  ``uInt64_ofNat_toNat_zero, ``uInt64_ofNat_toNat_one, ``Int.toNat_zero,
  ``Int.ofNat_zero, ``int_ofNat_inj_iff, ``int_ofNat_eq_zero_iff, ``zero_eq_int_ofNat_iff,
  ``map_dyn_int_eq_iff]

private def boolFoldNames : Array Name := #[
  ``boolVariadicFold_and_append, ``boolVariadicFold_or_append, ``boolVariadicFold_xor_append,
  ``boolVariadicFold_and_cons, ``boolVariadicFold_or_cons, ``boolVariadicFold_xor_cons,
  ``boolVariadicFold_and_nil, ``boolVariadicFold_or_nil, ``boolVariadicFold_xor_nil,
  ``smtAnd_assoc, ``smtAnd_true_left, ``smtAnd_true_right,
  ``smtOr_assoc, ``smtOr_false_left, ``smtOr_false_right,
  ``smtXor_assoc, ``smtXor_false_left, ``smtXor_false_right,
  ``appvSemOp_and_iff, ``appvSemOp_or_iff, ``appvSemOp_xor_iff]

private def commonPropSimpNames : Array Name := #[
  ``ite_self, ``ite_true, ``ite_false, ``ite_eq_left, ``ite_eq_right, ``dite_eq_ite,
  ``ite_self_left, ``ite_true_left, ``ite_self_right, ``ite_false_right,
  ``ite_eq_left_iff, ``ite_eq_right_iff, ``not_true, ``not_false_iff, ``Classical.not_not,
  ``not_and, ``not_or, ``not_false_eq_true, ``not_true_eq_false, ``true_and, ``and_true,
  ``false_and, ``and_false, ``and_self, ``not_and_self, ``and_not_self, ``true_or, ``or_true,
  ``false_or, ``or_false, ``or_self, ``true_implies, ``false_implies, ``implies_true, ``true_iff,
  ``iff_true, ``false_iff, ``iff_false, ``iff_self, ``eq_self_iff_true, ``eq_self, ``ne_eq,
  ``eq_true, ``eq_false, ``eq_iff_iff, ``Option.some.injEq, ``Sigma.mk.injEq, ``heq_eq_eq,
  ``Bool.true_eq_false, ``Bool.false_eq_true, ``decide_eq_true_eq,
  ``decide_eq_false_iff_not, ``exists_false]

private def boolSimpNames : Array Name := #[
  ``SmtLib2.Ops.Core.smtNot, ``SmtLib2.Ops.Core.smtAnd, ``SmtLib2.Ops.Core.smtOr,
  ``SmtLib2.Ops.Core.smtXor, ``SmtLib2.Ops.Core.smtImp, ``SmtLib2.Ops.Core.smtIte,
  ``SmtLib2.Ops.Core.smtEq, ``SmtLib2.Ops.Core.smtDistinct,
  ``List.pairwise_cons, ``List.Pairwise.nil] ++ commonPropSimpNames

private def bvFoldNames : Array Name := #[
  ``appvSemOp_bvand_iff, ``appvSemOp_bvor_iff, ``appvSemOp_bvxor_iff, ``appvSemOp_bvadd_iff,
  ``appvSemOp_bvmul_iff, ``bvVariadicFold_bvand_append, ``bvVariadicFold_bvor_append,
  ``bvVariadicFold_bvxor_append, ``bvVariadicFold_bvadd_append, ``bvVariadicFold_bvmul_append,
  ``bvVariadicFold_bvand_cons, ``bvVariadicFold_bvor_cons, ``bvVariadicFold_bvxor_cons,
  ``bvVariadicFold_bvadd_cons, ``bvVariadicFold_bvmul_cons, ``bvVariadicFold_bvand_nil,
  ``bvVariadicFold_bvor_nil, ``bvVariadicFold_bvxor_nil, ``bvVariadicFold_bvadd_nil,
  ``bvVariadicFold_bvmul_nil, ``bvand_assoc, ``bvand_allOnes_left, ``bvand_allOnes_right,
  ``bvor_assoc, ``bvor_zero_left, ``bvor_zero_right, ``bvxor_assoc, ``bvxor_zero_left,
  ``bvxor_zero_right, ``bvadd_assoc, ``bvadd_zero_left, ``bvadd_zero_right,
  ``bvmul_assoc, ``bvmul_one_left, ``bvmul_one_right,
  ``bvOfNat_ones_eq_allOnes, ``Int.toNat_zero]

private def commonBvBoolSimpNames : Array Name := #[
  ``Bool.true_and, ``Bool.and_true, ``Bool.false_and, ``Bool.and_false,
  ``Bool.true_or, ``Bool.or_true, ``Bool.false_or, ``Bool.or_false,
  ``Bool.true_xor, ``Bool.xor_true, ``Bool.false_xor, ``Bool.xor_false,
  ``Bool.not_true, ``Bool.not_false, ``Bool.not_not, ``Bool.xor_self,
  ``Bool.and_self, ``Bool.or_self, ``Bool.and_not_self, ``Bool.not_and_self,
  ``Bool.or_not_self, ``Bool.not_or_self, ``Bool.and_assoc, ``Bool.or_assoc, ``Bool.xor_assoc,
  ``BitVec.and_zero, ``BitVec.zero_and, ``BitVec.and_self, ``BitVec.and_allOnes,
  ``BitVec.allOnes_and, ``BitVec.and_not_self, ``BitVec.or_zero, ``BitVec.zero_or,
  ``BitVec.or_self, ``BitVec.or_allOnes, ``BitVec.allOnes_or, ``BitVec.xor_zero,
  ``BitVec.zero_xor, ``BitVec.xor_self, ``BitVec.add_zero, ``BitVec.zero_add,
  ``BitVec.sub_zero, ``BitVec.sub_self, ``BitVec.mul_one, ``BitVec.one_mul, ``BitVec.mul_zero,
  ``BitVec.zero_mul, ``BitVec.not_not, ``BitVec.neg_neg, ``BitVec.neg_zero,
  ``BitVec.umod_eq, ``BitVec.umod_self, ``BitVec.toNat_ofNat, ``BitVec.toNat_zero,
  ``BitVec.toNat_allOnes, ``BitVec.ofNat_toNat, ``BitVec.ofNat_eq_ofNat,
  ``Nat.zero_mod, ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_one, ``Nat.one_mul,
  ``Nat.mul_zero, ``Nat.zero_mul] ++ commonPropSimpNames

private def bvBranch1Names : Array Name := #[
  ``SmtLib2.Ops.Bv.bvnot, ``SmtLib2.Ops.Bv.bvand, ``SmtLib2.Ops.Bv.bvor,
  ``SmtLib2.Ops.Bv.bvxor, ``SmtLib2.Ops.Bv.bvnand, ``SmtLib2.Ops.Bv.bvnor,
  ``SmtLib2.Ops.Bv.bvxnor, ``SmtLib2.Ops.Bv.bvneg, ``SmtLib2.Ops.Bv.bvadd,
  ``SmtLib2.Ops.Bv.bvsub, ``SmtLib2.Ops.Bv.bvmul, ``SmtLib2.Ops.Bv.bvudiv,
  ``SmtLib2.Ops.Bv.bvurem, ``SmtLib2.Ops.Bv.bvcomp, ``SmtLib2.Ops.Bv.bvzeroExtend,
  ``SmtLib2.Ops.Bv.bvrotateLeft, ``SmtLib2.Ops.Bv.bvrotateRight,
  ``bvzeroExtend_zero, ``bvrotateLeft_zero, ``bvrotateRight_zero,
  ``bvcomp_self, ``bvurem_self] ++ commonBvBoolSimpNames

private def bvBranch2Names : Array Name := #[
  ``SmtLib2.Ops.Bv.bvnot, ``SmtLib2.Ops.Bv.bvand, ``SmtLib2.Ops.Bv.bvor,
  ``SmtLib2.Ops.Bv.bvxor, ``SmtLib2.Ops.Bv.bvnand, ``SmtLib2.Ops.Bv.bvnor,
  ``SmtLib2.Ops.Bv.bvxnor, ``BitVec.getLsbD_and, ``BitVec.getLsbD_or,
  ``BitVec.getLsbD_xor, ``BitVec.getLsbD_not, ``BitVec.getLsbD_zero,
  ``BitVec.getLsbD_allOnes, ``bvOfNat_zero_getLsbD] ++ commonBvBoolSimpNames

private def bvBranch3Names : Array Name := #[
  ``SmtLib2.Ops.Bv.bvadd, ``SmtLib2.Ops.Bv.bvsub, ``SmtLib2.Ops.Bv.bvmul,
  ``SmtLib2.Ops.Bv.bvneg, ``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul,
  ``BitVec.toNat_neg, ``BitVec.toNat_ofNat, ``bvOfNat_zero_toNat] ++ commonBvBoolSimpNames

private def bvBranch4Names : Array Name := #[
  ``SmtLib2.Ops.Bv.bvult, ``SmtLib2.Ops.Bv.bvule, ``SmtLib2.Ops.Bv.bvugt,
  ``SmtLib2.Ops.Bv.bvuge, ``SmtLib2.Ops.Bv.bvslt, ``SmtLib2.Ops.Bv.bvsle,
  ``SmtLib2.Ops.Bv.bvsgt, ``SmtLib2.Ops.Bv.bvsge, ``SmtLib2.Ops.Bv.bvcomp,
  ``BitVec.ult, ``BitVec.ule, ``BitVec.slt, ``BitVec.sle,
  ``bvcomp_eq_one_iff] ++ commonBvBoolSimpNames

private def arithFoldNames : Array Name := #[
  ``appvSemOp_intAdd_iff, ``appvSemOp_intMul_iff,
  ``intVariadicFold_intAdd_append, ``intVariadicFold_intMul_append,
  ``intVariadicFold_intAdd_cons, ``intVariadicFold_intMul_cons,
  ``intVariadicFold_intAdd_nil, ``intVariadicFold_intMul_nil,
  ``intAdd_assoc, ``intAdd_zero_left, ``intAdd_zero_right,
  ``intMul_assoc, ``intMul_one_left, ``intMul_one_right, ``Int.ofNat_zero]

private def arithSimpNames : Array Name := #[
  ``SmtLib2.Ops.Ints.intNeg, ``SmtLib2.Ops.Ints.intAbs, ``SmtLib2.Ops.Ints.intAdd,
  ``SmtLib2.Ops.Ints.intSub, ``SmtLib2.Ops.Ints.intMul, ``SmtLib2.Ops.Ints.intDivTotal,
  ``SmtLib2.Ops.Ints.intModTotal, ``SmtLib2.Ops.Ints.intLe, ``SmtLib2.Ops.Ints.intLt,
  ``SmtLib2.Ops.Ints.intGe, ``SmtLib2.Ops.Ints.intGt, ``SmtLib2.Ops.Ints.intPow2,
  ``SmtLib2.Ops.Ints.intLog2, ``SmtLib2.Ops.Ints.intAbs_eq_ite,
  ``Int.add_zero, ``Int.zero_add, ``Int.mul_one, ``Int.one_mul, ``Int.mul_zero, ``Int.zero_mul,
  ``Int.sub_zero, ``Int.sub_self, ``Int.neg_neg, ``Int.neg_zero,
  ``Int.ofNat_zero, ``Int.ofNat_eq_natCast, ``Int.cast_ofNat_Int,
  ``Int.toNat_zero, ``uInt64_ofNat_toNat_zero, ``uInt64_ofNat_toNat_one,
  ``Int.natAbs_neg, ``Int.lt_irrefl, ``Int.le_refl, ``Int.not_lt,
  ``Int.not_le] ++ commonPropSimpNames

private abbrev SimpKitKey := Name × Nat
private abbrev CachedThms := SimpKitKey × SimpTheorems × Array (Name × Array Name)
private abbrev CachedSimprocs := SimpKitKey × Simp.Simprocs

private initialize thmsCacheRef : IO.Ref (Std.HashMap Name CachedThms) ← IO.mkRef {}
private initialize unpackSpCacheRef : IO.Ref (Option CachedSimprocs) ← IO.mkRef none

private def getSimpKitKey : CoreM SimpKitKey := do
  let env ← getEnv
  return (env.header.mainModule, env.header.moduleNames.size)

private def isCtorName (c : Name) : MetaM Bool := do
  match (← getEnv).find? c with
  | some (.ctorInfo _) => return true
  | _ => return false

private def isCtorHeaded (e : Expr) : MetaM Bool := do
  let e' ← withTransparency .default <| whnf e
  match e'.getAppFn with
  | .const c _ => isCtorName c
  | _ => return false

private def evalWhnfCtorArg (fn : Name) (argIdx : Nat) (isDone : Bool)
    (extraCheck? : Option (Expr → MetaM Bool) := none) (e : Expr) : MetaM Simp.Step := do
  if e.hasLooseBVars then return .continue
  if argIdx >= e.getAppNumArgs then return .continue
  let arg ← withTransparency .default <| whnf (e.getArg! argIdx)
  let .const c _ := arg.getAppFn | return .continue
  unless (← isCtorName c) do return .continue
  if let some chk := extraCheck? then
    unless (← chk arg) do return .continue
  let rhs ← withTransparency .default <| whnf e
  if rhs == e || rhs.isAppOf fn then return .continue
  let res : Simp.Result := { expr := rhs, proof? := some (← mkEqRefl rhs) }
  return if isDone then .done res else .visit res

private def addFnSimproc (s : Simp.Simprocs) (fn : Name)
    (proc : Expr → MetaM Simp.Step) : MetaM Simp.Simprocs := do
  let info ← getConstInfo fn
  let keys ← withNewMCtxDepth do
    let (xs, _, _) ← forallMetaTelescope info.type
    let e := mkAppN (mkConst fn (info.levelParams.map Level.param)) xs
    DiscrTree.mkPath e (noIndexAtArgs := false)
  let sproc : Simp.Simproc := fun e => proc e
  return s.addCore keys fn true (.inl sproc)

private def unpackSimprocSpecs : Array (Name × Nat × Bool) := #[
  (``isRarePureOp, 0, true),
  (``isVariadicOp, 0, true),
  (``isRareConstOp, 0, true),
  (``sortTagOfSmtSort, 0, true),
  (``smtBvWidth, 0, false),
  (``isBvBinOp, 0, true),
  (``isBvCmpOp, 0, true),
  (``isBvVariadicOp, 0, true),
  (``isIntUnOp, 0, true),
  (``isIntBinTotalOp, 0, true),
  (``isIntCmpOp, 0, true),
  (``isIntVariadicOp, 0, true),
  (``evalNumRel, 0, false),
  (``evalLitPred, 1, false),
  (``PatListDenotes, 2, false)
]

private def getUnpackSimprocs : MetaM Simp.SimprocsArray := do
  let key ← getSimpKitKey
  if let some entry ← unpackSpCacheRef.get then
    if entry.1 == key then
      return #[entry.2]
  let mut s : Simp.Simprocs := {}
  for (fn, argIdx, isDone) in unpackSimprocSpecs do
    s ← addFnSimproc s fn (evalWhnfCtorArg fn argIdx isDone)
  s ← addFnSimproc s ``AppvItemsDenotes <|
    evalWhnfCtorArg ``AppvItemsDenotes 2 false (some fun items =>
      if items.isAppOfArity ``List.cons 3 then isCtorHeaded (items.getArg! 1) else return true)
  s ← addFnSimproc s ``Wire.dynHolds <|
    evalWhnfCtorArg ``Wire.dynHolds 3 false (some fun dv =>
      if dv.isAppOfArity ``Sigma.mk 4 then isCtorHeaded (dv.getArg! 2) else return false)
  let sp ← unpackSpCacheRef.modifyGet fun
    | some e => if e.1 == key then (e.2, some e) else (s, some (key, s))
    | none => (s, some (key, s))
  return #[sp]

private partial def isPermExpr : Expr → Expr → MetaM Bool
  | .app f₁ a₁, .app f₂ a₂ => isPermExpr f₁ f₂ <&&> isPermExpr a₁ a₂
  | .mdata _ s, t => isPermExpr s t
  | s, .mdata _ t => isPermExpr s t
  | s@(.mvar ..), t@(.mvar ..) => isDefEq s t
  | .forallE n₁ d₁ b₁ _, .forallE _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .lam n₁ d₁ b₁ _, .lam _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .letE n₁ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    isPermExpr t₁ t₂ <&&> isPermExpr v₁ v₂ <&&> withLetDecl n₁ t₁ v₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .proj _ i₁ b₁, .proj _ i₂ b₂ => pure (i₁ == i₂) <&&> isPermExpr b₁ b₂
  | s, t => return s == t

@[noinline] private def checkBadRewriteNoAux (lhs rhs : Expr) : MetaM Unit := do
  let lhs ← withSimpGlobalConfig <| DiscrTree.reduceDT lhs (root := true)
  if lhs == rhs && lhs.isFVar then
    throwError "Invalid simp theorem: Equation is equivalent to{indentExpr (← mkEq lhs rhs)}"

@[noinline] private def mkSimpTheoremKeysNoAux (type : Expr) :
    MetaM (Array SimpTheoremKey × Bool) :=
  withNewMCtxDepth do
    let (_, _, type) ← forallMetaTelescopeReducing type
    let type ← whnfR type
    match type.eq? with
    | some (_, lhs, rhs) =>
      let keys ← DiscrTree.mkPath lhs (noIndexAtArgs := false)
      return (keys, ← isPermExpr lhs rhs)
    | none => throwError "Unexpected kind of simp theorem{indentExpr type}"

private partial def preprocessNoAuxGo (e type : Expr) : MetaM (List (Expr × Expr)) := do
  let type ← whnf type
  if type.isForall then
    forallTelescopeReducing type fun xs body => do
      let ps ← preprocessNoAuxGo (mkAppN e xs) body
      ps.mapM fun (p, ty) => return (← mkLambdaFVars xs p, ← mkForallFVars xs ty)
  else if let some (_, lhs, rhs) := type.eq? then
    checkBadRewriteNoAux lhs rhs
    return [(e, type)]
  else if let some (lhs, rhs) := type.iff? then
    checkBadRewriteNoAux lhs rhs
    return [(← mkPropExt e, ← mkEq lhs rhs)]
  else if let some (_, lhs, rhs) := type.ne? then
    if rhs.isConstOf ``Bool.true then
      return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
    else if rhs.isConstOf ``Bool.false then
      return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq (← mkEq lhs rhs) (mkConst ``False))]
  else if let some p := type.not? then
    if let some (_, lhs, rhs) := p.eq? then
      if rhs.isConstOf ``Bool.true then
        return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
      else if rhs.isConstOf ``Bool.false then
        return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq p (mkConst ``False))]
  else if let some (type₁, type₂) := type.and? then
    let ps₁ ← preprocessNoAuxGo (mkProj ``And 0 e) type₁
    let ps₂ ← preprocessNoAuxGo (mkProj ``And 1 e) type₂
    return ps₁ ++ ps₂
  else
    return [(← mkEqTrue e, ← mkEq type (mkConst ``True))]

/-- Build `SimpTheorem` entries for global `declName` without calling `mkAuxLemma` (avoiding
cross-branch `<currDecl>._simp_1_N` leaks under `Elab.async` or `try` rollbacks). -/
@[noinline] private def mkSimpTheoremNoAux (declName : Name) (post := true)
    (prio : Nat := eval_prio default) : MetaM (Array SimpTheorem) := do
  let cinfo ← getConstVal declName
  let us := cinfo.levelParams.map mkLevelParam
  let origin := .decl declName post false
  let val := mkConst declName us
  withSimpGlobalConfig do
    let type ← inferType val
    unless ← isProp type do
      throwError "Invalid simp theorem: Expected a proposition, but found{indentExpr type}"
    let directEq? ← forallTelescopeReducing type fun _ result =>
      match result.eq? with
      | some (_, lhs, rhs) => do checkBadRewriteNoAux lhs rhs; return some ()
      | none => return none
    if directEq?.isSome then
      withoutExporting do
        let (keys, perm) ← mkSimpTheoremKeysNoAux type
        let proof := mkConst declName
        let rfl ← isRflProof proof
        let backwardRfl ← if rfl then pure true else isBackwardRflProof proof
        return #[{
          origin, keys, perm, post, levelParams := #[], proof, priority := prio, rfl, backwardRfl
        }]
    else
      let pairs ← withoutExporting do preprocessNoAuxGo val type
      let mut out : Array SimpTheorem := #[]
      for (pVal, pType) in pairs do
        let thm ← withoutExporting do
          let pVal ← instantiateMVars pVal
          let pType ← instantiateMVars pType
          let (keys, perm) ← mkSimpTheoremKeysNoAux pType
          let rfl ← isRflProof pVal
          let backwardRfl ← if rfl then pure true else isBackwardRflProof pVal
          return {
            origin, keys, perm, post, levelParams := cinfo.levelParams.toArray,
            proof := pVal, priority := prio, rfl, backwardRfl
          }
        out := out.push thm
      return out

@[noinline] private def mkSimpEntryOfDeclToUnfoldNoAux (declName : Name) :
    MetaM (Array SimpEntry × Array (Name × Array Name)) := do
  let env ← getEnv
  if !(← getConstInfo declName).isDefinition &&
      getOriginalConstKind? env declName == some .defn then
    throwError "Invalid simp theorem `{.ofConstName declName}`: \
      Expected a definition with an exposed body"
  if ← Simp.ignoreEquations declName then
    return (#[.toUnfold declName], #[])
  else if let some eqns ← getEqnsFor? declName then
    let mut entries : Array SimpEntry := #[]
    for h : i in *...eqns.size do
      let prio :=
        if eqns.size > 100 then
          if i + 1 == eqns.size then 0 else 1
        else
          100 - i
      let thms ← mkSimpTheoremNoAux eqns[i] (prio := prio)
      for t in thms do
        entries := entries.push (.thm t)
    if ← Simp.unfoldEvenWithEqns declName then
      entries := entries.push (.toUnfold declName)
    let env' ← getEnv
    let unimported := eqns.filter fun eq => !env'.isImportedConst eq
    let parents := if unimported.isEmpty then #[] else #[(declName, unimported)]
    return (entries, parents)
  else
    return (#[.toUnfold declName], #[])

@[noinline] private def appendUniqueEqnParents (acc src : Array (Name × Array Name)) :
    Array (Name × Array Name) :=
  src.foldl (init := acc) fun a p =>
    if a.any (fun x => x.1 == p.1) then a else a.push p

@[noinline] private def ensureEqnParentsOnBranch
    (eqnParents : Array (Name × Array Name)) : MetaM Unit := do
  for (parentDecl, eqns) in eqnParents do
    let env ← getEnv
    if eqns.any (fun eq => !env.containsOnBranch eq) then
      let _ ← getEqnsFor? parentDecl
      pure ()

private def addCacheableName (acc : SimpTheorems × Array (Name × Array Name)) (nm : Name) :
    MetaM (SimpTheorems × Array (Name × Array Name)) := do
  let (st, parents) := acc
  let env ← getEnv
  match env.find? nm with
  | some (.defnInfo _) =>
    let (entries, newParents) ← mkSimpEntryOfDeclToUnfoldNoAux nm
    let st' := entries.foldl (init := st) fun s e => s.addSimpEntry e
    return (st', appendUniqueEqnParents parents newParents)
  | some _ =>
    let entries ← mkSimpTheoremNoAux nm
    let st' := entries.foldl (init := st) fun s e => s.addSimpEntry (.thm e)
    return (st', parents)
  | none => throwError "rare tactic: unknown simp constant `{nm}`"

private def buildCachedThms (key : SimpKitKey) (names : Array Name) : MetaM CachedThms := do
  let mut acc : SimpTheorems × Array (Name × Array Name) := ({}, #[])
  for nm in names do
    acc ← addCacheableName acc nm
  return (key, acc.1, acc.2)

private def lookupCachedEntry? (cacheKey : Name) (key : SimpKitKey) :
    CoreM (Option CachedThms) := do
  return match (← thmsCacheRef.get)[cacheKey]? with
    | some e => if e.1 == key then some e else none
    | none => none

private def getCachedSimpThms (cacheKey : Name) (names : Array Name) :
    MetaM SimpTheorems := do
  let key ← getSimpKitKey
  if let some entry ← lookupCachedEntry? cacheKey key then
    ensureEqnParentsOnBranch entry.2.2
    return entry.2.1
  let newE ← buildCachedThms key names
  let entry ← thmsCacheRef.modifyGet fun m =>
    match m[cacheKey]? with
    | some cur => if cur.1 == key then (cur, m) else (newE, m.insert cacheKey newE)
    | none => (newE, m.insert cacheKey newE)
  ensureEqnParentsOnBranch entry.2.2
  return entry.2.1

private def mkCtxFromThms (thms : Array SimpTheorems) : MetaM Simp.Context := do
  Simp.mkContext (config := { failIfUnchanged := false, etaStruct := .none })
    (simpTheorems := thms) (congrTheorems := (← getSimpCongrTheorems))

private def getCachedSimpCtx (cacheKey : Name) (names : Array Name) :
    MetaM Simp.Context := do
  let thms ← getCachedSimpThms cacheKey names
  mkCtxFromThms #[thms]

private def getUnpackCtx (kind : Nat) : MetaM Simp.Context := do
  if kind == theoryCore then
    getCachedSimpCtx `_unpack_core unpackCommonNames
  else if kind == theoryBv then
    let t0 ← getCachedSimpThms `_unpack_core unpackCommonNames
    let t1 ← getCachedSimpThms `_unpack_bv unpackBvNames
    mkCtxFromThms #[t0, t1]
  else if kind == theoryArith then
    let t0 ← getCachedSimpThms `_unpack_core unpackCommonNames
    let t1 ← getCachedSimpThms `_unpack_arith unpackArithNames
    mkCtxFromThms #[t0, t1]
  else
    let t0 ← getCachedSimpThms `_unpack_core unpackCommonNames
    let t1 ← getCachedSimpThms `_unpack_bv unpackBvNames
    let t2 ← getCachedSimpThms `_unpack_arith unpackArithNames
    mkCtxFromThms #[t0, t1, t2]

private partial def tryOrReflProof (prop : Expr) (depth : Nat := 32) : MetaM (Option Expr) := do
  let prop ← whnf prop
  if prop.isAppOfArity ``Eq 3 then
    let lhs := prop.getArg! 1
    let rhs := prop.getArg! 2
    if (← withTransparency .default <| isDefEq lhs rhs) then
      return some (← mkEqRefl lhs)
    return none
  if depth > 0 && prop.isAppOfArity ``Or 2 then
    let p := prop.getArg! 0
    let q := prop.getArg! 1
    if let some pf ← tryOrReflProof p 0 then
      return some (← mkAppOptM ``Or.inl #[some p, some q, some pf])
    if let some pf ← tryOrReflProof q (depth - 1) then
      return some (← mkAppOptM ``Or.inr #[some p, some q, some pf])
  return none

private def mkUnpackDischarge (sp : Simp.SimprocsArray) : Simp.Discharge :=
  let defDisch := (Simp.mkDefaultMethodsCore sp).discharge?
  fun prop => do
    if let some pf ← tryOrReflProof prop then
      return some pf
    defDisch prop

private def tryDecideProof (prop : Expr) : MetaM (Option Expr) := do
  try
    let prop ← instantiateMVars prop
    if prop.isAppOfArity ``Eq 3 then
      let lhs := prop.getArg! 1
      let rhs := prop.getArg! 2
      if (← withTransparency .reducible <| isDefEq lhs rhs) then
        return some (← mkEqRefl lhs)
    withTransparency .default do
      let inst ← synthInstance (← mkAppM ``Decidable #[prop])
      let bEq ← mkAppOptM ``Decidable.decide #[some prop, some inst]
      if (← isDefEq bEq (mkConst ``Bool.true)) then
        let reflPf ← mkEqRefl (mkConst ``Bool.true)
        let pf ← mkAppOptM ``of_decide_eq_true #[some prop, some inst, some reflPf]
        return some pf
      return none
  catch _ =>
    return none

private def trySimpGoal (g : MVarId) (ctx : Simp.Context)
    (sp : Simp.SimprocsArray := #[]) (disch? : Option Simp.Discharge := none)
    (atHyps : Bool := true) : MetaM (Option MVarId) := do
  let fvs ← if atHyps then g.getNondepPropHyps else pure #[]
  let (res?, _) ← Meta.simpGoal g ctx (simprocs := sp) (discharge? := disch?)
    (fvarIdsToSimp := fvs)
  return match res? with | none => none | some (_, g') => some g'

private def trySimpAll (g : MVarId) (ctx : Simp.Context)
    (sp : Simp.SimprocsArray := #[]) : MetaM (Option MVarId) := do
  try
    let (res?, _) ← Meta.simpAll g ctx (simprocs := sp)
    return res?
  catch _ =>
    return some g

private def simpAllGoalsCtx (ctx : Simp.Context) (sp : Simp.SimprocsArray := #[])
    (disch? : Option Simp.Discharge := none) (atHyps : Bool := true) : TacticM Unit := do
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    if let some g' ← trySimpGoal g ctx sp disch? atHyps then
      out := out ++ [g']
  replaceMainGoal out

private def goalMentionsAny (g : MVarId) (nms : Array Name) : MetaM Bool := do
  g.withContext do
    let check (e : Expr) : Bool :=
      e.getUsedConstants.any fun c => nms.contains c
    if check (← instantiateMVars (← g.getType)) then
      return true
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if check (← instantiateMVars ldecl.type) then
        return true
    return false

private def isRareAstType (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const ``Rule _ | .const ``RewriteRule _ | .const ``Pat _ | .const ``Guard _
  | .const ``ExprOp _ | .const ``BvxKind _ | .const ``SortGuard _
  | .const ``NumRel _ | .const ``LitPred _ => true
  | .const ``List _ =>
    if ty.getAppNumArgs == 1 then
      match (ty.getArg! 0).getAppFn with
      | .const ``Pat _ | .const ``Guard _ | .const ``ExprOp _ => true
      | _ => false
    else false
  | _ => false

private def isCanonicalRareHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const ``Rule.mk _ | .const ``RewriteRule.mk _
  | .const ``Pat.var _ | .const ``Pat.wild _ | .const ``Pat.const _ | .const ``Pat.num _
  | .const ``Pat.numx _ | .const ``Pat.bvlit _ | .const ``Pat.bvx _ | .const ``Pat.withGuard _
  | .const ``Pat.list _ | .const ``Pat.app _ | .const ``Pat.appv _
  | .const ``Guard.sort _ | .const ``Guard.numv _ | .const ``Guard.width _
  | .const ``Guard.gnum _ | .const ``Guard.glit _
  | .const ``SortGuard.bool _ | .const ``SortGuard.int _ | .const ``SortGuard.real _
  | .const ``SortGuard.seq _ | .const ``SortGuard.bv _ | .const ``SortGuard.same _
  | .const ``BvxKind.val _ | .const ``BvxKind.zero _ | .const ``BvxKind.ones _
  | .const ``BvxKind.pow2 _ | .const ``BvxKind.negpow2 _
  | .const ``NumRel.eq _ | .const ``NumRel.ne _ | .const ``NumRel.lt _ | .const ``NumRel.le _
  | .const ``LitPred.zero _ | .const ``LitPred.one _ | .const ``LitPred.ones _
  | .const ``LitPred.pow2 _ | .const ``LitPred.pos _ | .const ``LitPred.neg _
  | .const ``LitPred.odd _ | .const ``LitPred.eqnum _
  | .const ``ExprOp.pushr _ | .const ``ExprOp.pushi _ | .const ``ExprOp.add _
  | .const ``ExprOp.sub _ | .const ``ExprOp.mul _ | .const ``ExprOp.pow2 _
  | .const ``ExprOp.div _ | .const ``ExprOp.mod _
  | .const ``List.nil _ | .const ``List.cons _ => true
  | _ => false

private partial def reduceRareAst (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    if sub.isFVar || sub.isMVar || sub.isSort || sub.isBVar || sub.isLit then
      return .done sub
    if isCanonicalRareHead sub then
      return .continue sub
    let ty ← inferType sub
    if isRareAstType ty then
      let sub' ← whnf sub
      return .continue sub'
    return .continue sub)

private def reduceRareAstGoal (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgt' ← reduceRareAst tgt
    let mut g := mvarId
    if tgt' != tgt then
      g ← g.replaceTargetDefEq tgt'
    let mut updates : Array (FVarId × Expr) := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      let ty' ← reduceRareAst ty
      if ty' != ty then
        updates := updates.push (ldecl.fvarId, ty')
    for (fv, ty') in updates do
      g ← g.replaceLocalDeclDefEq fv ty'
    return g

private partial def introAllNamed (mvarId : MVarId) (idx : Nat := 0) : MetaM MVarId :=
  mvarId.withContext do
    let ty ← whnf (← mvarId.getType)
    if ty.isForall then
      let nm := Name.mkSimple s!"_rareH{idx}"
      let (_, mvarId') ← mvarId.intro nm
      introAllNamed mvarId' (idx + 1)
    else
      return mvarId

private def tryTac (t : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    t
    return true
  catch _ =>
    restoreState s
    return false

private def introSoundGoal : TacticM Unit := do
  let unfoldCtx ← getCachedSimpCtx `_intro_unfold introUnfoldNames
  let memCtx ← getCachedSimpCtx `_intro_mem introMemNames
  liftMetaTactic fun m => do
    let ty ← instantiateMVars (← m.getType)
    let m0 ←
      if ty.isAppOfArity ``RewriteRule.Sound 1 || ty.isAppOfArity ``Rule.Sound 1 then
        let (res?, _) ← Meta.dsimpGoal m unfoldCtx (simprocs := #[])
          (simplifyTarget := true) (fvarIdsToSimp := #[])
        pure (res?.getD m)
      else
        pure m
    let m1 ← reduceRareAstGoal m0
    let m2 ← introAllNamed m1
    return match ← trySimpGoal m2 memCtx with | none => [] | some m3 => [m3]

private def isSemInstApp (e : Expr) : Bool :=
  e.isAppOfArity ``SemInst.terms 3 ||
  e.isAppOfArity ``SemInst.wilds 3 ||
  e.isAppOfArity ``SemInst.lists 3 ||
  e.isAppOfArity ``SemInst.nums 3

private def freshName (pfx : String) (step : Nat) (sub : Nat) : Name :=
  Name.mkSimple s!"_rare_{pfx}_{step}_{sub}"

private def isListAppendExpr (e : Expr) : Bool :=
  e.isAppOfArity ``List.append 3 || e.isAppOfArity ``HAppend.hAppend 6

private partial def destructAndExistsChain (mvarId : MVarId) (fv : FVarId)
    (names : Array Name) (idx : Nat := 0) : MetaM (List MVarId) := do
  let ty ← mvarId.withContext do instantiateMVars (← fv.getType)
  if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
    let n1 := names[idx]?.getD `_rareA
    let n2 := names[idx + 1]?.getD `_rareB
    let sgs ← mvarId.cases fv #[⟨true, [n1, n2]⟩]
    let mut out : List MVarId := []
    for sg in sgs do
      if sg.fields.size >= 2 then
        let fv2 := sg.fields[1]!.fvarId!
        out := out ++ (← destructAndExistsChain sg.mvarId fv2 names (idx + 1))
      else
        out := out ++ [sg.mvarId]
    return out
  return [mvarId]

private def stepDestructAndExists (step : Nat) : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  let mut k := 0
  for ldecl in lctx do
    k := k + 1
    if ldecl.isImplementationDetail then continue
    let ty := (← instantiateMVars ldecl.type).consumeMData
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let a := freshName "a" step k
      let b := freshName "b" step k
      let ok ← tryTac do
        liftMetaTactic fun g => do
          let sgs ← g.cases ldecl.fvarId #[⟨true, [a, b]⟩]
          return sgs.toList.map (·.mvarId)
      if ok then return true
    if ty.isAppOfArity ``Eq 3 then
      let lhs := (ty.getArg! 1).consumeMData
      let rhs := (ty.getArg! 2).consumeMData
      if (isListAppendExpr lhs && rhs.isAppOfArity ``List.map 4) ||
         (lhs.isAppOfArity ``List.map 4 && isListAppendExpr rhs) then
        let sym := lhs.isAppOfArity ``List.map 4
        let names := #[freshName "as" step k, freshName "bs" step k, freshName "hz" step k,
          freshName "hx" step k, freshName "hy" step k]
        let ok ← tryTac do
          liftMetaTactic fun g => g.withContext do
            let fvExpr := mkFVar ldecl.fvarId
            let proofArg ← if sym then mkEqSymm fvExpr else pure fvExpr
            let pf ← mkAppM ``append_eq_map #[proofArg]
            let (fvApp, g1) ← g.note (Name.mkSimple "_hApp") pf
            let g2 ← g1.tryClear ldecl.fvarId
            destructAndExistsChain g2 fvApp names
        if ok then return true
      if (lhs.isAppOfArity ``List.cons 3 && rhs.isAppOfArity ``List.map 4) ||
         (lhs.isAppOfArity ``List.map 4 && rhs.isAppOfArity ``List.cons 3) then
        let sym := lhs.isAppOfArity ``List.map 4
        let names := #[freshName "z" step k, freshName "zs" step k, freshName "hz" step k,
          freshName "hx" step k, freshName "hy" step k]
        let ok ← tryTac do
          liftMetaTactic fun g => g.withContext do
            let fvExpr := mkFVar ldecl.fvarId
            let proofArg ← if sym then mkEqSymm fvExpr else pure fvExpr
            let pf ← mkAppM ``cons_eq_map #[proofArg]
            let (fvCons, g1) ← g.note (Name.mkSimple "_hCons") pf
            let g2 ← g1.tryClear ldecl.fvarId
            destructAndExistsChain g2 fvCons names
        if ok then return true
  return false

private def stepPairSemInst (someInjCtx : Simp.Context)
    (sp : Simp.SimprocsArray := #[]) : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  let mut eqs : Array (FVarId × Expr × Bool) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty := (← instantiateMVars ldecl.type).consumeMData
    if ty.isAppOfArity ``Eq 3 then
      let lhs := (ty.getArg! 1).consumeMData
      let rhs := (ty.getArg! 2).consumeMData
      if isSemInstApp lhs && rhs.isAppOfArity ``Option.some 2 then
        eqs := eqs.push (ldecl.fvarId, lhs, true)
      else if isSemInstApp rhs && lhs.isAppOfArity ``Option.some 2 then
        eqs := eqs.push (ldecl.fvarId, rhs, false)
  for i in [:eqs.size] do
    for j in [i + 1 : eqs.size] do
      let (fv1, l1, isLhs1) := eqs[i]!
      let (fv2, l2, _) := eqs[j]!
      if (← isDefEq l1 l2) then
        let ok ← tryTac do
          liftMetaTactic fun g => g.withContext do
            let ty2 ← fv2.getType
            let res ← g.rewrite ty2 (mkFVar fv1) (symm := !isLhs1)
            let upd ← g.replaceLocalDecl fv2 res.eNew res.eqProof
            try
              let (sRes?, _) ← Meta.simpLocalDecl upd.mvarId upd.fvarId someInjCtx (simprocs := sp)
              return match sRes? with | none => [] | some (_, g2) => [g2]
            catch _ =>
              return [upd.mvarId]
        if ok then return true
  return false

private def rewriteLocalWithAny (g : MVarId) (fv : FVarId) (thmNames : Array Name) :
    MetaM (Option MVarId) := do
  for nm in thmNames do
    try
      let g' ← g.withContext do
        let pf ← mkConstWithFreshMVarLevels nm
        let res ← g.rewrite (← fv.getType) pf
        let upd ← g.replaceLocalDecl fv res.eNew res.eqProof
        return upd.mvarId
      return some g'
    catch _ => continue
  return none

private def stepElimEq : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty := (← instantiateMVars ldecl.type).consumeMData
    if ty.isAppOfArity ``Eq 3 then
      let lhs := (ty.getArg! 1).consumeMData
      let rhs := (ty.getArg! 2).consumeMData
      let fv := ldecl.fvarId
      if lhs.isAppOfArity ``Sigma.mk 4 && rhs.isAppOfArity ``Sigma.mk 4 then
        let s1 := (lhs.getArg! 2).consumeMData
        let s2 := (rhs.getArg! 2).consumeMData
        let ok ← tryTac do
          if s1.isAppOfArity ``SmtSort.bv 1 && s2.isAppOfArity ``SmtSort.bv 1 then
            liftMetaTactic fun g => g.withContext do
              let pfW ← mkAppM ``dyn_bv_eq_fst #[mkFVar fv]
              let (fvW, g1) ← g.note `_hwEq pfW
              let (subst1, g2) ←
                try Meta.substCore g1 fvW
                catch _ => pure ({}, ← g1.tryClear fvW)
              let fv' := match subst1.get fv with | .fvar f => f | _ => fv
              let g3 ←
                try g2.withContext do
                  let pfV ← mkAppM ``dynVal_bv_inj #[mkFVar fv']
                  let (_, g2a) ← g2.note `_hvEq pfV
                  return g2a
                catch _ => pure g2
              return [← g3.tryClear fv']
          else
            let closed ← tryTac do
              liftMetaTactic fun g => do
                let sgs ← g.cases fv
                if !sgs.isEmpty then throwError "cases did not close"
                return []
            if !closed then
              let didSubst ← tryTac do
                liftMetaTactic fun g => g.withContext do
                  let pfS ← mkAppM ``dyn_sigma_eq_fst #[mkFVar fv]
                  let (fvS, g1) ← g.note `_hs pfS
                  let (subst1, g2) ←
                    try Meta.substEq g1 fvS
                    catch _ => pure ({}, ← g1.tryClear fvS)
                  let fv' := match subst1.get fv with | .fvar f => f | _ => fv
                  let g3 ← g2.withContext do
                    let pfV ← mkAppM ``dyn_sigma_eq_snd #[mkFVar fv']
                    let (fvV, g2a) ← g2.note `_hv pfV
                    let g2b ← g2a.tryClear fv'
                    try return (← Meta.subst g2b fvV)
                    catch _ => return g2b
                  return [g3]
              if !didSubst then
                liftMetaTactic fun g => g.withContext do
                  if (← withTransparency .default <| isDefEq s1 s2) then
                    throwError "stepElimEq: sort already defeq"
                  let pfS ← mkAppM ``dyn_sigma_eq_fst #[mkFVar fv]
                  let (fvS, g1) ← g.note `_hs pfS
                  let sgs ← g1.cases fvS
                  return sgs.toList.map (·.mvarId)
        if ok then return true
      if lhs.getAppFn.isConstOf ``List.map && rhs.getAppFn.isConstOf ``List.map then
        let g ← getMainGoal
        let g' ← liftMetaM do
          rewriteLocalWithAny g fv
            #[``map_dyn_bool_eq_iff, ``map_dyn_bv_eq_iff, ``map_dyn_int_eq_iff]
        if let some gNext := g' then
          replaceMainGoal [gNext]
          return true
      if lhs.isFVar || rhs.isFVar then
        if !(← isDefEq lhs rhs) then
          let ok ← tryTac do liftMetaTactic fun g => return [← Meta.subst g fv]
          if ok then return true
  return false

private def elimMapDynEqs : TacticM Unit := do
  for _ in [:16] do
    if (← getGoals).isEmpty then return
    let did ← withMainContext do
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty := (← instantiateMVars ldecl.type).consumeMData
        if ty.isAppOfArity ``Eq 3 then
          let lhs := (ty.getArg! 1).consumeMData
          let rhs := (ty.getArg! 2).consumeMData
          if lhs.getAppFn.isConstOf ``List.map && rhs.getAppFn.isConstOf ``List.map then
            let g' ← rewriteLocalWithAny (← getMainGoal) ldecl.fvarId
              #[``map_dyn_bool_eq_iff, ``map_dyn_bv_eq_iff, ``map_dyn_int_eq_iff]
            if let some gNext := g' then
              replaceMainGoal [gNext]
              return true
      return false
    if !did then break

private def extractSigmaFstFVar? (e : Expr) : Option FVarId :=
  match e with
  | .proj _ 0 (.fvar fv) => some fv
  | _ =>
    if e.isAppOfArity ``Sigma.fst 3 then
      match e.getArg! 2 with
      | .fvar fv => some fv
      | _ => none
    else none

private def isConcreteSmtSort (e : Expr) : Bool :=
  match e.getAppFn with
  | .const ``SmtSort.bool _ | .const ``SmtSort.int _ | .const ``SmtSort.real _
  | .const ``SmtSort.seq _ | .const ``SmtSort.bv _ => true
  | _ => false

private def stepRewriteValEqs (step : Nat) : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  let mut k := 0
  for ldecl in lctx do
    k := k + 1
    if ldecl.isImplementationDetail then continue
    let ty := (← instantiateMVars ldecl.type).consumeMData
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if (ty.getArg! 0).isConstOf ``SmtSort then
        let fvOpt := extractSigmaFstFVar? lhs <|> extractSigmaFstFVar? rhs
        let other := if (extractSigmaFstFVar? lhs).isSome then rhs else lhs
        if isConcreteSmtSort other then
          if let some fv := fvOpt then
            let sId := freshName "sf" step k
            let vId := freshName "sv" step k
            let ok ← tryTac do
              liftMetaTactic fun g => do
                let sgs ← g.cases fv #[⟨true, [sId, vId]⟩]
                return sgs.toList.map (·.mvarId)
            if ok then return true
      if (lhs.isFVar && rhs.isAppOfArity ``Sigma.mk 4) ||
         (rhs.isFVar && lhs.isAppOfArity ``Sigma.mk 4) then
        let fvarExpr := if lhs.isFVar then lhs else rhs
        let sigmaExpr := if lhs.isFVar then rhs else lhs
        if sigmaExpr.containsFVar fvarExpr.fvarId! then
          let sId := freshName "sf" step k
          let vId := freshName "sv" step k
          let ok ← tryTac do
            liftMetaTactic fun g => do
              let sgs ← g.cases fvarExpr.fvarId! #[⟨true, [sId, vId]⟩]
              return sgs.toList.map (·.mvarId)
          if ok then return true
        let ok ← tryTac do liftMetaTactic fun g => return [← Meta.subst g ldecl.fvarId]
        if ok then return true
  return false

private def stepElimSortEqHyps : TacticM Unit := do
  let fvs ← withMainContext do
    let mut acc : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isConstOf ``SmtSort then
        acc := acc.push ldecl.fvarId
    return acc
  let emptyCtx ← getCachedSimpCtx `_empty #[]
  for fv in fvs do
    if (← getGoals).isEmpty then return
    let _ ← tryTac do
      let ok ← tryTac do
        liftMetaTactic fun g => g.withContext do
          let (res?, _) ← Meta.dsimpGoal g emptyCtx (simprocs := #[])
            (simplifyTarget := false) (fvarIdsToSimp := #[fv])
          let g1 ← match res? with | none => return [] | some m => pure m
          g1.withContext do
            let pf ← mkAppM ``SmtSort.bv.inj #[mkFVar fv]
            let (fvW, g2) ← g1.note `_hw pf
            let g3 ← g2.tryClear fv
            return [← Meta.subst g3 fvW]
      if !ok then
        liftMetaTactic fun g => do
          let sgs ← g.cases fv
          return sgs.toList.map (·.mvarId)

private def clearDeadUnpackHyps : TacticM Unit := do
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    let fvs ← g.withContext do
      let mut acc : Array FVarId := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty := (← instantiateMVars ldecl.type).consumeMData
        if ty.isConstOf ``True then
          acc := acc.push ldecl.fvarId
        else if ty.isAppOfArity ``Eq 3 then
          let lhs := (ty.getArg! 1).consumeMData
          let rhs := (ty.getArg! 2).consumeMData
          if isSemInstApp lhs || isSemInstApp rhs then
            acc := acc.push ldecl.fvarId
      return acc
    let mut cur := g
    for fv in fvs.reverse do
      cur ← cur.tryClear fv
    out := out ++ [cur]
  replaceMainGoal out

private def unpackLoop (kind : Nat) : TacticM Unit := do
  let unpackSp ← liftMetaM getUnpackSimprocs
  let unpackCtx ← getUnpackCtx kind
  let someInjCtx ← getCachedSimpCtx `_some_inj someInjNames
  let disch : Simp.Discharge := mkUnpackDischarge unpackSp
  for step in [:64] do
    if (← getGoals).isEmpty then return
    simpAllGoalsCtx unpackCtx unpackSp (disch? := some disch)
    if (← getGoals).isEmpty then return
    let mut didDestruct := false
    for inner in [:16] do
      if (← getGoals).isEmpty then return
      if (← stepDestructAndExists (step * 16 + inner)) then
        didDestruct := true
      else break
    if didDestruct then continue
    if (← stepRewriteValEqs step) then continue
    if (← stepPairSemInst someInjCtx #[]) then continue
    if (← stepElimEq) then continue
    break
  if !(← getGoals).isEmpty then
    stepElimSortEqHyps
  if (← getGoals).isEmpty then return
  if kind == theoryBv || kind == theoryAll then
    simpAllGoalsCtx (← getCachedSimpCtx `_bv_post bvPostNames)
  simpAllGoalsCtx (← getCachedSimpCtx `_empty #[]) unpackSp (atHyps := false)
  if kind == theoryBv || kind == theoryAll then
    simpAllGoalsCtx (← getCachedSimpCtx `_bv_ext bvExtNames) (atHyps := false)
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    let gs' ←
      try
        g.withContext do g.apply (← mkConstWithFreshMVarLevels ``sigma_mk_congr)
      catch _ => pure [g]
    out := out ++ gs'
  replaceMainGoal out

private partial def splitBoolGoal (ctx : Simp.Context) (sp : Simp.SimprocsArray)
    (g : MVarId) (fuel : Nat := 6) : MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  let picked? ← g.withContext do
    let gTy ← instantiateMVars (← g.getType)
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty == mkSort Level.zero && gTy.containsFVar ldecl.fvarId then
        return some ldecl.fvarId
    return none
  match picked? with
  | none => return [g]
  | some fv =>
    let (s1, s2) ← g.byCases (mkFVar fv) `_hc
    let mut out : List MVarId := []
    for sub in [s1.mvarId, s2.mvarId] do
      if let some sub' ← trySimpAll sub ctx sp then
        out := out ++ (← splitBoolGoal ctx sp sub' (fuel - 1))
    return out

private def finishBoolGoal (ctx : Simp.Context) (sp : Simp.SimprocsArray)
    (g : MVarId) : MetaM (List MVarId) := do
  let mut cur := g
  cur ←
    try
      let gs ← cur.withContext do cur.apply (← mkConstWithFreshMVarLevels ``sigma_mk_congr)
      if gs.length == 1 then pure gs.head! else pure cur
    catch _ => pure cur
  cur ←
    try
      let gs ← cur.withContext do cur.apply (← mkConstWithFreshMVarLevels ``propext)
      if gs.length == 1 then pure gs.head! else pure cur
    catch _ => pure cur
  for nm in [``eq_comm, ``ne_comm] do
    let closed ←
      try
        let gs ← cur.withContext do cur.apply (← mkConstWithFreshMVarLevels nm)
        pure gs.isEmpty
      catch _ => pure false
    if closed then return []
  match ← trySimpAll cur ctx sp with
  | none => return []
  | some g' => return [g']

private def runOmegaGoal (g : MVarId) : MetaM (List MVarId) := do
  match ← g.falseOrByContra with
  | none => return []
  | some g' =>
    g'.withContext do
      let mut facts : List Expr := []
      for ldecl in ← getLCtx do
        if !ldecl.isImplementationDetail && (← isProp ldecl.type) then
          facts := ldecl.toExpr :: facts
      Lean.Elab.Tactic.Omega.omega facts g'
    return []

private def tryCloseBvGoal (ctx1 ctx2 ctx3 ctx4 : Simp.Context)
    (sp : Simp.SimprocsArray) (g : MVarId) : TacticM (List MVarId) := do
  let s1 ← saveState
  try
    let (r?, _) ← Meta.simpAll g ctx1 (simprocs := sp)
    if r?.isNone then return []
  catch _ => pure ()
  restoreState s1
  let s2 ← saveState
  try
    let gs ← g.withContext do g.apply (← mkConstWithFreshMVarLevels ``BitVec.eq_of_getLsbD_eq)
    let mut ok := true
    for sub in gs do
      let (_, sub') ← sub.intros
      if (← trySimpAll sub' ctx2 sp).isSome then ok := false; break
    if ok then return []
  catch _ => pure ()
  restoreState s2
  let s3 ← saveState
  try
    let gs ← g.withContext do g.apply (← mkConstWithFreshMVarLevels ``BitVec.eq_of_toNat_eq)
    let mut ok := true
    for sub in gs do
      if let some sub' ← trySimpAll sub ctx3 sp then
        let gs' ← try runOmegaGoal sub' catch _ => pure [sub']
        if !gs'.isEmpty then ok := false; break
    if ok then return []
  catch _ => pure ()
  restoreState s3
  let cur ←
    try
      let gs ← g.withContext do g.apply (← mkConstWithFreshMVarLevels ``propext)
      if gs.length == 1 then pure gs.head! else pure g
    catch _ => pure g
  match ← trySimpAll cur ctx4 sp with
  | none => return []
  | some g' =>
    try runOmegaGoal g'
    catch _ => return [g']

private def runRareBool : TacticM Unit := do
  introSoundGoal
  unpackLoop theoryCore
  elimMapDynEqs
  if (← getGoals).isEmpty then return
  let boolMentions := #[``AppvSemOp, ``boolVariadicFold]
  let needsFold ← (← getGoals).anyM (goalMentionsAny · boolMentions)
  if needsFold then
    simpAllGoalsCtx (← getCachedSimpCtx `_bool_fold boolFoldNames)
    if (← getGoals).isEmpty then return
  let boolCtx ← getCachedSimpCtx `_bool_simp boolSimpNames
  clearDeadUnpackHyps
  let mut out : List MVarId := []
  for g in ← getGoals do
    out := out ++ (← finishBoolGoal boolCtx #[] g)
  if out.isEmpty then
    replaceMainGoal []
    return
  let mut splitOut : List MVarId := []
  for g in out do
    splitOut := splitOut ++ (← splitBoolGoal boolCtx #[] g 6)
  replaceMainGoal splitOut

private def runRareBv : TacticM Unit := do
  introSoundGoal
  unpackLoop theoryBv
  if (← getGoals).isEmpty then return
  elimMapDynEqs
  if (← getGoals).isEmpty then return
  let bvMentions := #[``AppvSemOp, ``bvVariadicFold, ``bvOfNat_ones_eq_allOnes]
  let needsFold ← (← getGoals).anyM (goalMentionsAny · bvMentions)
  if needsFold then
    simpAllGoalsCtx (← getCachedSimpCtx `_bv_fold bvFoldNames)
    if (← getGoals).isEmpty then return
  clearDeadUnpackHyps
  let ctx1 ← getCachedSimpCtx `_bv_b1 bvBranch1Names
  let ctx2 ← getCachedSimpCtx `_bv_b2 bvBranch2Names
  let ctx3 ← getCachedSimpCtx `_bv_b3 bvBranch3Names
  let ctx4 ← getCachedSimpCtx `_bv_b4 bvBranch4Names
  let mut out : List MVarId := []
  for g in ← getGoals do
    out := out ++ (← tryCloseBvGoal ctx1 ctx2 ctx3 ctx4 #[] g)
  replaceMainGoal out

private def runRareArith : TacticM Unit := do
  introSoundGoal
  unpackLoop theoryArith
  if (← getGoals).isEmpty then return
  elimMapDynEqs
  if (← getGoals).isEmpty then return
  let arithMentions := #[``AppvSemOp, ``intVariadicFold]
  let needsFold ← (← getGoals).anyM (goalMentionsAny · arithMentions)
  if needsFold then
    simpAllGoalsCtx (← getCachedSimpCtx `_arith_fold arithFoldNames)
    if (← getGoals).isEmpty then return
  clearDeadUnpackHyps
  let arithCtx ← getCachedSimpCtx `_arith_simp arithSimpNames
  let mut out : List MVarId := []
  for g in ← getGoals do
    let cur ←
      try
        let gs ← g.withContext do g.apply (← mkConstWithFreshMVarLevels ``propext)
        if gs.length == 1 then pure gs.head! else pure g
      catch _ => pure g
    if let some g' ← trySimpAll cur arithCtx #[] then
      let rem ← try runOmegaGoal g' catch _ => pure [g']
      out := out ++ rem
  replaceMainGoal out

private def arkNs : Name := `LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
private def dslNs : Name := `LeanQbe.T.Examples.Cpc.Rare.Dsl
private def addW (pfx : Name) (s : String) : Array Name :=
  ((s.splitOn " ").filter (!·.isEmpty)).toArray.map (pfx ++ Name.mkSimple ·)
private def ark (s : String) : Name := arkNs ++ Name.mkSimple s

private def kitTreeNames : Array Name := #[``iff_self, ``eq_self] ++ addW dslNs (
  "mkRule mkRewriteRule pNot pImp pAnd2 pOr2 pXor2 pEq pDistinct pIte pguard withBvWidth " ++
  "pIntNeg pIntAbs pIntPow2 pIntLog2 pIntIsPow2 pIntAdd2 pIntSub pIntMul2 pIntDivTotal " ++
  "pIntModTotal pIntLe pIntLt pIntGe pIntGt pBvNot pBvNeg pBvAnd2 pBvOr2 pBvXor2 pBvAdd2 " ++
  "pBvSub pBvMul2 pvar pnum pbvlit") ++ addW arkNs (
  "eval_var eval_num eval_bvlit eval_withGuard eval_pTrue eval_pFalse eval_numx0 eval_numx1 " ++
  "eval_papp1_of_pure eval_papp2_of_pure eval_papp3_of_pure")

private def kitOptNoneNames : Array Name := #[``iff_self, ``eq_self] ++ addW arkNs
  "optApp1_none optApp2_none1 optApp2_none2 optApp3_none1 optApp3_none2 optApp3_none3"

private def kitOptNames : Array Name := kitOptNoneNames ++ addW arkNs
  "optApp1_some optApp2_some optApp3_some asIntDyn?_none"

private def kitCollapseNames : Array Name := #[``Option.some.injEq] ++ kitOptNames ++ addW arkNs
  ("asIntDyn?_int castDynVal?_same Option_bind_some Option_bind_none Option_bind_const_none " ++
  "Option_bind_assoc")

private def kitPureNames : Array Name := kitCollapseNames ++
  #[``Value, ``RealField.ofInt_zero, ``RealField.ofInt_one] ++ addW arkNs (
  "optApp1_bind optApp2_bind1 optApp2_bind2 optApp3_bind1 optApp3_bind2 optApp3_bind3 " ++
  "bvUnApp_bv bvBinApp_bv dynHolds_bool evalPatPureOp?_boolTrue evalPatPureOp?_boolFalse " ++
  "evalPatPureOp?_not evalPatPureOp?_and_pair evalPatPureOp?_or_pair evalPatPureOp?_xor_pair " ++
  "evalPatPureOp?_implies evalPatPureOp?_eq_pair evalPatPureOp?_distinct_pair " ++
  "evalPatPureOp?_ite evalPatPureOp?_purify evalPatPureOp?_intNegOp " ++
  "evalPatPureOp?_intAbs evalPatPureOp?_intPow2 " ++
  "evalPatPureOp?_intLog2 evalPatPureOp?_intIsPow2 evalPatPureOp?_intDivByZero " ++
  "evalPatPureOp?_modByZero evalPatPureOp?_intAdd_pair evalPatPureOp?_intMul_pair " ++
  "evalPatPureOp?_intSub evalPatPureOp?_intDiv evalPatPureOp?_intMod evalPatPureOp?_intDivTotal " ++
  "evalPatPureOp?_intModTotal evalPatPureOp?_intLe evalPatPureOp?_intLt evalPatPureOp?_intGe " ++
  "evalPatPureOp?_intGt evalPatPureOp?_toReal evalPatPureOp?_toInt evalPatPureOp?_isInt " ++
  "evalPatPureOp?_realNegOp evalPatPureOp?_realAbs evalPatPureOp?_realDivByZero " ++
  "evalPatPureOp?_realAdd_pair evalPatPureOp?_realMul_pair evalPatPureOp?_realSub " ++
  "evalPatPureOp?_realDiv evalPatPureOp?_realDivTotal evalPatPureOp?_realLe " ++
  "evalPatPureOp?_realLt evalPatPureOp?_realGe evalPatPureOp?_realGt " ++
  "evalPatPureOp?_bvneg evalPatPureOp?_bvnot " ++
  "evalPatPureOp?_bvand_pair evalPatPureOp?_bvor_pair evalPatPureOp?_bvxor_pair " ++
  "evalPatPureOp?_bvadd_pair evalPatPureOp?_bvmul_pair evalPatPureOp?_bvsub")

private def kitBvUnfoldNames : Array Name :=
  kitPureNames ++ #[ark "castDynVal?_diff", ark "bvUnApp_of_isBv_false",
    ark "bvBinApp_of_isBv_false"]

private def kitCoreNames : Array Name := #[
  ark "optApp1", ark "optApp2", ark "optApp3", ark "asIntDyn?",
  ark "castDynList?", ark "foldLeft1", ``Bind.bind]

private def kitNamesByTag (tag : Name) : MetaM (Array Name) := do
  if tag == `tree then return kitTreeNames
  else if tag == `opt_none then return kitOptNoneNames
  else if tag == `opt then return kitOptNames
  else if tag == `collapse then return kitCollapseNames
  else if tag == `pure then return kitPureNames
  else if tag == `bvunfold then return kitBvUnfoldNames
  else if tag == `core then return kitCoreNames
  else throwError "rare_kit_simp: unknown tag `{tag}`"

private def mkKitCtx (g? : Option MVarId) (tag : Name) (extraExprs : Array Expr) :
    MetaM Simp.Context := do
  let names ← kitNamesByTag tag
  let baseSt ← getCachedSimpThms (`_kit ++ tag) names
  if extraExprs.isEmpty then
    mkCtxFromThms #[baseSt]
  else
    let run : MetaM Simp.Context := do
      let mut acc : SimpTheorems := {}
      for i in [:extraExprs.size] do
        let r ← abstractMVars (← instantiateMVars extraExprs[i]!)
        acc ← acc.add (.other (Name.mkSimple s!"_kit_{i}")) r.paramNames r.expr
      mkCtxFromThms #[baseSt, acc]
    match g? with
    | some g => g.withContext run
    | none => run

private def runRareKitSimp (useDecide : Bool) (hyp? : Option Name) (tag : Name)
    (extraTerms : Array (TSyntax `term)) : TacticM Unit := do
  let disch? : Option Simp.Discharge :=
    if useDecide then some (fun p => liftM <| tryDecideProof p) else none
  let gs ← getGoals
  if gs.isEmpty then return
  let extraExprs ← if extraTerms.isEmpty then pure #[] else
    withMainContext <| extraTerms.mapM (fun t => Term.elabTerm t none)
  match hyp? with
  | some hNm =>
    let g :: rest := gs | return
    let ctx ← liftMetaM <| mkKitCtx (some g) tag extraExprs
    let fv ← liftMetaM <| g.withContext do
      match (← getLCtx).findFromUserName? hNm with
      | some d => return d.fvarId
      | none => throwError "unknown hypothesis `{hNm}`"
    let next? ← liftMetaM <| try
      let (res?, _) ← Meta.simpLocalDecl g fv ctx (simprocs := #[]) (discharge? := disch?)
      return match res? with | none => some rest | some (_, g') => some (g' :: rest)
    catch _ => return none
    if let some gs' := next? then setGoals gs'
  | none =>
    let ctx ← liftMetaM <| mkKitCtx gs.head? tag extraExprs
    simpAllGoalsCtx ctx #[] disch?
end Detail
end

public meta section
open Lean Elab Tactic
@[tactic rareUnpackTac]
def elabRareUnpack : Tactic := fun _ => do Detail.introSoundGoal; Detail.unpackLoop Detail.theoryAll
@[tactic rareBoolTac] def elabRareBool : Tactic := fun _ => Detail.runRareBool
@[tactic rareBvTac] def elabRareBv : Tactic := fun _ => Detail.runRareBv
@[tactic rareArithTac] def elabRareArith : Tactic := fun _ => Detail.runRareArith
@[tactic rareKitSimpTac]
def elabRareKitSimp : Tactic := fun stx => do
  let useDecide := !stx[1].isNone
  let hyp? := if stx[2].isNone then none else some stx[2][1].getId
  let tag := stx[3].getId.eraseMacroScopes
  let extra : Array (TSyntax `term) :=
    if stx[4].isNone then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  Detail.runRareKitSimp useDecide hyp? tag extra
end

end LeanQbe.T.Examples.Cpc.Rare