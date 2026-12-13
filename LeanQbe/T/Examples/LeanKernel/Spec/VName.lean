/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Core Theory Names (`LeanKernel/Spec/VName`)

Layer 1A pure hierarchical identifier type `VName`, isomorphic to `Core.Spec.LkName` while keeping
Layer 1A completely independent of C0, ISA, `Lean`, and `batteries` (`0` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-- Pure hierarchical name matching `Core.Spec.LkName` (`anonymous | str | num`). -/
inductive VName where
  | anonymous
  | str (pre : VName) (s : List UInt8)
  | num (pre : VName) (n : Nat)
  deriving Repr

/-- Exposed decidable equality for `VName` (reducible across Lean 4.37 module boundaries). -/
@[expose] def VName.decEq : (a b : VName) → Decidable (a = b)
  | .anonymous, .anonymous => isTrue rfl
  | .str p1 s1, .str p2 s2 =>
    match VName.decEq p1 p2, _root_.decEq s1 s2 with
    | isTrue hp, isTrue hs => isTrue (by subst hp; subst hs; rfl)
    | isFalse h, _ => isFalse (fun he => h (by injection he))
    | _, isFalse h => isFalse (fun he => h (by injection he))
  | .num p1 n1, .num p2 n2 =>
    match VName.decEq p1 p2, _root_.decEq n1 n2 with
    | isTrue hp, isTrue hn => isTrue (by subst hp; subst hn; rfl)
    | isFalse h, _ => isFalse (fun he => h (by injection he))
    | _, isFalse h => isFalse (fun he => h (by injection he))
  | .anonymous, .str _ _ | .anonymous, .num _ _
  | .str _ _, .anonymous | .str _ _, .num _ _
  | .num _ _, .anonymous | .num _ _, .str _ _ =>
    isFalse (fun h => by cases h)

instance : DecidableEq VName := VName.decEq

/-- Construct a single-component string name from UTF-8 bytes of `s`. -/
@[expose] def VName.mkStr1 (s : String) : VName :=
  .str .anonymous s.toUTF8.toList

/-- Construct a two-component string name `s1.s2`. -/
@[expose] def VName.mkStr2 (s1 s2 : String) : VName :=
  .str (VName.mkStr1 s1) s2.toUTF8.toList

/-- Append a string component to an existing `VName`. -/
@[expose] def VName.appendStr (p : VName) (s : String) : VName :=
  .str p s.toUTF8.toList

/-- Append a numeric component to an existing `VName`. -/
@[expose] def VName.appendNum (p : VName) (n : Nat) : VName :=
  .num p n

/-- Canonical recursor name `I.rec` matching `src/kernel/inductive.cpp:mk_rec_name`. -/
@[expose] def VName.mkRec (I : VName) : VName :=
  I.appendStr "rec"

/-- Reserved kernel names used by `Quot`, `Eq`, `Nat`, `Bool`, `Char`, `List`, `String`. -/
@[expose] def vNameEq : VName := VName.mkStr1 "Eq"
@[expose] def vNameEqRefl : VName := VName.mkStr2 "Eq" "refl"
@[expose] def vNameQuot : VName := VName.mkStr1 "Quot"
@[expose] def vNameQuotMk : VName := VName.mkStr2 "Quot" "mk"
@[expose] def vNameQuotLift : VName := VName.mkStr2 "Quot" "lift"
@[expose] def vNameQuotInd : VName := VName.mkStr2 "Quot" "ind"
@[expose] def vNameNat : VName := VName.mkStr1 "Nat"
@[expose] def vNameNatZero : VName := VName.mkStr2 "Nat" "zero"
@[expose] def vNameNatSucc : VName := VName.mkStr2 "Nat" "succ"
@[expose] def vNameBool : VName := VName.mkStr1 "Bool"
@[expose] def vNameBoolFalse : VName := VName.mkStr2 "Bool" "false"
@[expose] def vNameBoolTrue : VName := VName.mkStr2 "Bool" "true"
@[expose] def vNameChar : VName := VName.mkStr1 "Char"
@[expose] def vNameCharOfNat : VName := VName.mkStr2 "Char" "ofNat"
@[expose] def vNameList : VName := VName.mkStr1 "List"
@[expose] def vNameListNil : VName := VName.mkStr2 "List" "nil"
@[expose] def vNameListCons : VName := VName.mkStr2 "List" "cons"
@[expose] def vNameString : VName := VName.mkStr1 "String"
@[expose] def vNameStringOfList : VName := VName.mkStr2 "String" "ofList"
@[expose] def vNamePropext : VName := VName.mkStr1 "propext"
@[expose] def vNameQuotSound : VName := VName.mkStr2 "Quot" "sound"
@[expose] def vNameClassicalChoice : VName := VName.mkStr2 "Classical" "choice"
@[expose] def vNameIff : VName := VName.mkStr1 "Iff"
@[expose] def vNameNonempty : VName := VName.mkStr1 "Nonempty"

/-- Standard Lean 4 three-axiom predicate (`<= std3`). -/
@[expose] def VName.isStd3Axiom (nm : VName) : Prop :=
  nm = vNamePropext ∨ nm = vNameQuotSound ∨ nm = vNameClassicalChoice

/-! ## String-Name Disjointness Helpers -/

private theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ k i r, bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, hk => by
    have hge : ¬ (i < bs.size) := by omega
    have hge' : bs.data.toList.length ≤ i := by
      simp only [Array.length_toList]; exact Nat.le_of_not_lt hge
    rw [ByteArray.toList.loop]
    simp [hge, List.drop_eq_nil_of_le hge']
  | k + 1, i, r, hk => by
    have hlt : i < bs.size := by omega
    have hlt' : i < bs.data.toList.length := by
      simpa [Array.length_toList] using hlt
    rw [ByteArray.toList.loop]
    simp only [hlt, ↓reduceIte]
    rw [byteArray_toList_loop bs k (i + 1) (bs.get! i :: r) (by omega)]
    have hget : bs.get! i = bs.data.toList[i]'hlt' := by
      change bs.data[i]! = bs.data[i]
      exact getElem!_pos bs.data i hlt
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
      ← List.drop_eq_getElem_cons hlt']

theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  have h := byteArray_toList_loop bs bs.size 0 [] (Nat.sub_zero _)
  simpa [ByteArray.toList] using h

theorem String.toUTF8_toList_inj {s1 s2 : String} (h : s1.toUTF8.toList = s2.toUTF8.toList) :
    s1 = s2 := by
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h
  have hba : s1.toByteArray = s2.toByteArray := by
    apply ByteArray.ext
    exact Array.ext' h
  exact String.toByteArray_inj.mp hba

theorem VName.appendStr_ne_of_ne {p1 p2 : VName} {s1 s2 : String} (h : s1 ≠ s2) :
    p1.appendStr s1 ≠ p2.appendStr s2 := by
  intro heq
  injection heq with _ hs
  exact h (String.toUTF8_toList_inj hs)

theorem VName.mkStr1_ne_of_ne {s1 s2 : String} (h : s1 ≠ s2) :
    VName.mkStr1 s1 ≠ VName.mkStr1 s2 :=
  VName.appendStr_ne_of_ne h

theorem VName.mkStr2_ne_mkStr1 (a b c : String) :
    VName.mkStr2 a b ≠ VName.mkStr1 c := by
  intro h
  injection h with hp _
  cases hp

theorem VName.mkStr1_ne_mkStr2 (a b c : String) :
    VName.mkStr1 a ≠ VName.mkStr2 b c :=
  Ne.symm (VName.mkStr2_ne_mkStr1 b c a)

theorem VName.mkStr2_ne_of_fst_ne {a1 a2 b1 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 := by
  intro heq
  injection heq with hp _
  exact VName.mkStr1_ne_of_ne h hp

theorem VName.mkStr2_ne_of_snd_ne {a1 a2 b1 b2 : String} (h : b1 ≠ b2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 :=
  VName.appendStr_ne_of_ne h

end

end LeanQbe.T.Examples.LeanKernel.Spec
