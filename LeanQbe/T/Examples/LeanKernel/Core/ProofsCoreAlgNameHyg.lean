/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: Lean `4.38.0` Macro-Scope Name Ops & `replacePrefix`

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`, `C191`-clean FrameCalc WP soundness
proofs for all macro-scope and prefix-replacement functions in `Core/Name.lean`:
1. Pure algebraic equivalence between the iterative `_@`-split/reattach algorithm and exact
   upstream Lean `4.38.0` `extractMacroScopes` / `MacroScopesView.review` / `Name.modifyBase` /
   `Name.append` / `Name.appendAfter` / `Name.eraseMacroScopes`.
2. Read-only primitives: `lk_str_is_hyg`, `lk_str_is_macro_at`, `lk_name_has_macro_scopes`,
   `lk_name_find_macro_at`, `lk_name_erase_macro_scopes`.
3. `LkNameHygOps` capability bundle over `LkNameWorldOps` + concrete finite-`Mem 64` witness
   `lkPersistNameHygOps`.
4. Allocating macro-scope and prefix operations: `lk_name_reattach_macro_scopes`,
   `lk_name_finish_hyg`, `lk_name_append`, `lk_name_append_after`, `lk_name_append_index_after`,
   and `lk_name_replace_prefix`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Upstream `4.38.0` Macro-Scope Algebraic Equivalence Theorems -/

theorem lkName_appendCore_assoc (a b c : LkName) :
    (a.appendCore b).appendCore c = a.appendCore (b.appendCore c) := by
  induction c with
  | anonymous => rfl
  | str p s ih => simp only [LkName.appendCore, ih]
  | num p k ih => simp only [LkName.appendCore, ih]

private theorem lkAssembleParts_shift (ps : List LkName) (acc : LkName)
    (hne : ∀ x ∈ ps, x ≠ .anonymous) :
    lkAssembleParts ps acc = acc.appendCore (lkAssembleParts ps .anonymous) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons x ps ih =>
    have hx : x ≠ .anonymous := hne x (List.mem_cons_self)
    have hps : ∀ y ∈ ps, y ≠ .anonymous := fun y hy => hne y (List.mem_cons_of_mem x hy)
    cases x with
    | anonymous => exact absurd rfl hx
    | str _ s =>
      simp only [lkAssembleParts]
      rw [ih (.str acc s) hps, ih (.str .anonymous s) hps, ← lkName_appendCore_assoc]
      rfl
    | num _ k =>
      simp only [lkAssembleParts]
      rw [ih (.num acc k) hps, ih (.num .anonymous k) hps, ← lkName_appendCore_assoc]
      rfl

theorem lkNameFindMacroAt_some_str {n m : LkName} (h : lkNameFindMacroAt n = some m) :
    ∃ base, m = .str base lkMacroAtBytes := by
  induction n with
  | anonymous => simp [lkNameFindMacroAt] at h
  | str pre s ih =>
    unfold lkNameFindMacroAt at h
    by_cases hs : s == lkMacroAtBytes
    · rw [ite_eq_left hs] at h
      have hsEq : s = lkMacroAtBytes := by simpa using hs
      injection h with hEq; subst hEq; subst hsEq; exact ⟨pre, rfl⟩
    · rw [ite_eq_right hs] at h; exact ih h
  | num pre _ ih => unfold lkNameFindMacroAt at h; exact ih h

private theorem lkExtractImported_none (scps : List Nat) (mainMod : LkName) :
    ∀ (cur : LkName) (parts : List LkName),
      lkNameFindMacroAt cur = none →
      lkExtractImported scps mainMod cur parts = LkMacroScopesView.default
  | .anonymous, _, _ => rfl
  | .str p s, parts, h => by
    unfold lkNameFindMacroAt at h
    by_cases hs : s == lkMacroAtBytes
    · rw [ite_eq_left hs] at h; cases h
    · rw [ite_eq_right hs] at h
      unfold lkExtractImported; rw [ite_eq_right hs]
      exact lkExtractImported_none scps mainMod p (.str p s :: parts) h
  | .num p k, parts, h => by
    unfold lkNameFindMacroAt at h; unfold lkExtractImported
    exact lkExtractImported_none scps mainMod p (.num p k :: parts) h

private theorem lkExtractImported_some (scps : List Nat) (mainMod : LkName) :
    ∀ (cur : LkName) (parts : List LkName) (base : LkName),
      (∀ x ∈ parts, x ≠ .anonymous) →
      lkNameFindMacroAt cur = some (.str base lkMacroAtBytes) →
      let v := lkExtractImported scps mainMod cur parts
      v.name = base ∧ v.ctx = mainMod ∧ v.scopes = scps ∧
      ∀ newBase, (LkName.str newBase lkMacroAtBytes).appendCore v.imported =
        (newBase.appendCore (lkNameMacroSuffix cur)).appendCore (lkAssembleParts parts .anonymous)
  | .anonymous, _, _, _, h => by simp [lkNameFindMacroAt] at h
  | .str p s, parts, base, hne, h => by
    unfold lkNameFindMacroAt at h
    by_cases hs : s == lkMacroAtBytes
    · rw [ite_eq_left hs] at h
      have hsEq : s = lkMacroAtBytes := by simpa using hs
      injection h with hEq; injection hEq with hp _; subst hp; subst hsEq
      unfold lkExtractImported lkNameMacroSuffix
      rw [ite_eq_left hs, ite_eq_left hs]
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · rw [ite_eq_right hs] at h
      have hne' : ∀ x ∈ (LkName.str p s :: parts), x ≠ .anonymous := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; · intro hc; cases hc
        · exact hne x hx'
      have ih := lkExtractImported_some scps mainMod p (.str p s :: parts) base hne' h
      unfold lkExtractImported; rw [ite_eq_right hs]
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun newBase => ?_⟩
      rw [ih.2.2.2 newBase]
      conv => rhs; unfold lkNameMacroSuffix
      rw [ite_eq_right hs]
      simp only [lkAssembleParts]
      rw [lkAssembleParts_shift parts (.str .anonymous s) hne, ← lkName_appendCore_assoc]
      rfl
  | .num p k, parts, base, hne, h => by
    unfold lkNameFindMacroAt at h
    have hne' : ∀ x ∈ (LkName.num p k :: parts), x ≠ .anonymous := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; · intro hc; cases hc
      · exact hne x hx'
    have ih := lkExtractImported_some scps mainMod p (.num p k :: parts) base hne' h
    unfold lkExtractImported
    refine ⟨ih.1, ih.2.1, ih.2.2.1, fun newBase => ?_⟩
    rw [ih.2.2.2 newBase]
    conv => rhs; unfold lkNameMacroSuffix
    simp only [lkAssembleParts]
    rw [lkAssembleParts_shift parts (.num .anonymous k) hne, ← lkName_appendCore_assoc]
    rfl

private theorem lkExtractMainModule_none (scps : List Nat) :
    ∀ (cur : LkName) (parts : List LkName),
      lkNameFindMacroAt cur = none →
      lkExtractMainModule scps cur parts = LkMacroScopesView.default
  | .anonymous, _, _ => rfl
  | .str p s, parts, h => by
    unfold lkNameFindMacroAt at h
    by_cases hs : s == lkMacroAtBytes
    · rw [ite_eq_left hs] at h; cases h
    · rw [ite_eq_right hs] at h
      unfold lkExtractMainModule; rw [ite_eq_right hs]
      exact lkExtractMainModule_none scps p (.str p s :: parts) h
  | .num p k, parts, h => by
    unfold lkExtractMainModule
    exact lkExtractImported_none scps (lkAssembleParts parts .anonymous) (.num p k) [] h

private theorem lkExtractMainModule_some (scps : List Nat) :
    ∀ (cur : LkName) (parts : List LkName) (base : LkName),
      (∀ x ∈ parts, x ≠ .anonymous) →
      lkNameFindMacroAt cur = some (.str base lkMacroAtBytes) →
      let v := lkExtractMainModule scps cur parts
      v.name = base ∧ v.scopes = scps ∧
      ∀ newBase,
        ((LkName.str newBase lkMacroAtBytes).appendCore v.imported).appendCore v.ctx =
          (newBase.appendCore (lkNameMacroSuffix cur)).appendCore
            (lkAssembleParts parts .anonymous)
  | .anonymous, _, _, _, h => by simp [lkNameFindMacroAt] at h
  | .str p s, parts, base, hne, h => by
    unfold lkNameFindMacroAt at h
    by_cases hs : s == lkMacroAtBytes
    · rw [ite_eq_left hs] at h
      have hsEq : s = lkMacroAtBytes := by simpa using hs
      injection h with hEq; injection hEq with hp _; subst hp; subst hsEq
      unfold lkExtractMainModule lkNameMacroSuffix
      rw [ite_eq_left hs, ite_eq_left hs]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    · rw [ite_eq_right hs] at h
      have hne' : ∀ x ∈ (LkName.str p s :: parts), x ≠ .anonymous := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; · intro hc; cases hc
        · exact hne x hx'
      have ih := lkExtractMainModule_some scps p (.str p s :: parts) base hne' h
      unfold lkExtractMainModule; rw [ite_eq_right hs]
      refine ⟨ih.1, ih.2.1, fun newBase => ?_⟩
      rw [ih.2.2 newBase]
      conv => rhs; unfold lkNameMacroSuffix
      rw [ite_eq_right hs]
      simp only [lkAssembleParts]
      rw [lkAssembleParts_shift parts (.str .anonymous s) hne, ← lkName_appendCore_assoc]
      rfl
  | .num p k, parts, base, _, h => by
    unfold lkExtractMainModule
    have himp := lkExtractImported_some scps (lkAssembleParts parts .anonymous)
      (.num p k) [] base (fun _ hx => by cases hx) h
    refine ⟨himp.1, himp.2.2.1, fun newBase => ?_⟩
    rw [himp.2.1, himp.2.2.2 newBase]; rfl

private theorem lkHyg_ne_macroAt : (lkHygBytes == lkMacroAtBytes) = false := by decide

private theorem lkExtractMacroScopesAux_none :
    ∀ (n : LkName) (acc : List Nat),
      n.hasMacroScopes = true → lkNameFindMacroAt n = none →
      lkExtractMacroScopesAux n acc = LkMacroScopesView.default
  | .anonymous, _, hh, _ => by simp [LkName.hasMacroScopes] at hh
  | .str p s, acc, hh, hf => by
    unfold LkName.hasMacroScopes at hh
    have hsEq : s = lkHygBytes := by simpa using hh
    subst hsEq; unfold lkNameFindMacroAt at hf; rw [lkHyg_ne_macroAt] at hf
    unfold lkExtractMacroScopesAux
    exact lkExtractMainModule_none acc p [] hf
  | .num p k, acc, hh, hf => by
    unfold LkName.hasMacroScopes at hh; unfold lkNameFindMacroAt at hf
    unfold lkExtractMacroScopesAux
    exact lkExtractMacroScopesAux_none p (k :: acc) hh hf

private theorem lkExtractMacroScopesAux_some :
    ∀ (n : LkName) (acc : List Nat) (base : LkName),
      n.hasMacroScopes = true →
      lkNameFindMacroAt n = some (.str base lkMacroAtBytes) →
      let v := lkExtractMacroScopesAux n acc
      v.name = base ∧
      (v.scopes = [] ↔ acc = [] ∧ ∀ p k, n ≠ .num p k) ∧
      ∀ newBase,
        v.scopes.foldl LkName.num
          (LkName.str (((LkName.str newBase lkMacroAtBytes).appendCore v.imported).appendCore v.ctx)
            lkHygBytes) =
          acc.foldl LkName.num (newBase.appendCore (lkNameMacroSuffix n))
  | .anonymous, _, _, hh, _ => by simp [LkName.hasMacroScopes] at hh
  | .str p s, acc, base, hh, hf => by
    unfold LkName.hasMacroScopes at hh
    have hsEq : s = lkHygBytes := by simpa using hh
    subst hsEq; unfold lkNameFindMacroAt at hf; rw [lkHyg_ne_macroAt] at hf
    have hm := lkExtractMainModule_some acc p [] base (fun _ hx => by cases hx) hf
    unfold lkExtractMacroScopesAux
    refine ⟨hm.1, ⟨fun hnil => ⟨hm.2.1.symm.trans hnil, fun _ _ hc => by cases hc⟩,
      fun ⟨ha, _⟩ => hm.2.1.trans ha⟩, fun newBase => ?_⟩
    rw [hm.2.1, hm.2.2 newBase]
    conv => rhs; unfold lkNameMacroSuffix
    rw [lkHyg_ne_macroAt]; simp [lkAssembleParts, LkName.appendCore]
  | .num p k, acc, base, hh, hf => by
    unfold LkName.hasMacroScopes at hh; unfold lkNameFindMacroAt at hf
    have ih := lkExtractMacroScopesAux_some p (k :: acc) base hh hf
    unfold lkExtractMacroScopesAux
    refine ⟨ih.1, ⟨fun hnil => absurd (ih.2.1.mp hnil).1 (by simp),
      fun ⟨_, hno⟩ => absurd rfl (hno p k)⟩, fun newBase => ?_⟩
    rw [ih.2.2 newBase]; rfl

theorem lkName_modifyBase_char (n : LkName) (f : LkName → LkName) :
    n.modifyBase f =
      if !n.hasMacroScopes then f n
      else
        match lkNameFindMacroAt n with
        | none => f .anonymous
        | some (.str base _) =>
          match n with
          | .num _ _ => (f base).appendCore (lkNameMacroSuffix n)
          | _ => f base
        | some _ => f .anonymous := by
  unfold LkName.modifyBase
  by_cases hh : n.hasMacroScopes = true
  · simp only [hh, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    unfold LkName.extractMacroScopes; rw [ite_eq_left hh]
    cases hf : lkNameFindMacroAt n with
    | none =>
      rw [lkExtractMacroScopesAux_none n [] hh hf]
      rfl
    | some m =>
      obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
      have haux := lkExtractMacroScopesAux_some n [] base hh hf
      dsimp only at haux
      unfold LkMacroScopesView.review
      cases n with
      | anonymous => simp [LkName.hasMacroScopes] at hh
      | str p s =>
        have hnil : (lkExtractMacroScopesAux (.str p s) []).scopes = [] :=
          haux.2.1.mpr ⟨rfl, fun _ _ hc => by cases hc⟩
        simp [hnil, haux.1]
      | num p k =>
        cases hsc : (lkExtractMacroScopesAux (.num p k) []).scopes with
        | nil => exact absurd (haux.2.1.mp hsc).2 (fun h => h p k rfl)
        | cons s0 ss =>
          have hrev := haux.2.2 (f base)
          rw [hsc] at hrev
          simpa [LkMacroScopesView.review, haux.1] using hrev
  · have hhf : n.hasMacroScopes = false := Bool.eq_false_iff.mpr hh
    simp [hhf]

theorem lkName_append_char (a b : LkName) :
    a.append b =
      if a.hasMacroScopes then
        if b.hasMacroScopes then .anonymous
        else a.modifyBase (fun base => base.appendCore b)
      else if b.hasMacroScopes then
        b.modifyBase (fun base => a.appendCore base)
      else a.appendCore b := by
  unfold LkName.append LkName.modifyBase
  cases ha : a.hasMacroScopes <;> cases hb : b.hasMacroScopes <;> rfl

theorem lkName_eraseMacroScopesAux_char (n : LkName) :
    n.eraseMacroScopesAux =
      match lkNameFindMacroAt n with
      | none => .anonymous
      | some (.str base _) => base
      | some _ => .anonymous := by
  induction n with
  | anonymous => rfl
  | str p s ih =>
    unfold LkName.eraseMacroScopesAux lkNameFindMacroAt
    by_cases hs : s == lkMacroAtBytes <;> simp [hs, ih]
  | num p _ ih => unfold LkName.eraseMacroScopesAux lkNameFindMacroAt; exact ih

/-! ## 2. Read-Only String & Macro-Scope Specs (`lk_str_is_hyg`, `lk_str_is_macro_at`,
`lk_name_has_macro_scopes`, `lk_name_find_macro_at`, `lk_name_erase_macro_scopes`) -/

private abbrev mkOp2 {a b c : Ty} (code : OpCode [a, b] [c]) (x : Arg Val a) (y : Arg Val b) :
    Op Val [c] := { sig := [a, b], code := code, args := (x, y, ()) }

private abbrev mkCmp (op : CmpOp) (t : Ty) (x y : Arg Val t) (hm : Ty.bool = t.mask := by rfl) :
    Op Val [Ty.bool] := mkOp2 (OpCode.cmp op t Ty.bool hm) x y

private theorem region_byte_split {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ bOld : BitVec 8, (cell (t := i8) p bOld ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m := by
  rw [region_split_at (a := 1) hpos hfit] at hm
  exact sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by fperm hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))

private theorem bv64_ult_true {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true := by
  unfold BitVec.ult; simp [h]

private theorem bv64_ult_false {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by
  unfold BitVec.ult; simp [h]

private theorem bv64_eq_ofNat_iff {a : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) :
    a = BitVec.ofNat 64 k ↔ a.toNat = k :=
  ⟨fun h => by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk],
   fun h => BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk])⟩

private theorem u8_setWidth32_eq_iff (b : UInt8) (c : Nat) (hc : c < 256) :
    b.toBitVec.setWidth 32 = BitVec.ofNat 32 c ↔ b = UInt8.ofNat c := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    have hb := b.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)] at ht
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      simpa [UInt8.toBitVec_ofNat, Nat.mod_eq_of_lt hc] using ht))
  · intro h; subst h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]

private theorem list_eq_hyg_iff (bs : List UInt8) :
    (bs == lkHygBytes) = true ↔
      bs.length = 4 ∧ ∀ (h0 : 0 < bs.length) (h1 : 1 < bs.length) (h2 : 2 < bs.length)
        (h3 : 3 < bs.length), bs[0]'h0 = 95 ∧ bs[1]'h1 = 104 ∧ bs[2]'h2 = 121 ∧ bs[3]'h3 = 103 := by
  constructor
  · intro h
    have heq : bs = [95, 104, 121, 103] := by simpa [lkHygBytes] using h
    subst heq; refine ⟨rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨hlen, hget⟩
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hget (by simp) (by simp) (by simp) (by simp)
    rfl

private theorem list_eq_macroAt_iff (bs : List UInt8) :
    (bs == lkMacroAtBytes) = true ↔
      bs.length = 2 ∧ ∀ (h0 : 0 < bs.length) (h1 : 1 < bs.length),
        bs[0]'h0 = 95 ∧ bs[1]'h1 = 64 := by
  constructor
  · intro h
    have heq : bs = [95, 64] := by simpa [lkMacroAtBytes] using h
    subst heq; refine ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨hlen, hget⟩
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨rfl, rfl⟩ := hget (by simp) (by simp)
    rfl

@[expose] def lkStrIsHygSpec : Spec [i64] [i32] :=
  fun (s, ()) m Q _ =>
    ∃ bs : List UInt8, lkStringMemAt s bs m ∧
      Q (if bs == lkHygBytes then 1#32 else 0#32, ()) m

theorem lk_str_is_hyg_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkStrIsHygSpec xs m Q X → Func.wp Γ lk_str_is_hyg.body xs m Q X := by
  dsimp [lk_str_is_hyg]; rintro ⟨s, ⟨⟩⟩ m Q X ⟨bs, ⟨hl, Fs, hm⟩, hQ⟩
  unfold Func.wp lk_str_is_hyg_body
  apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), bytes (s + 32#64) bs ⋆ Fs, by fperm hm, ?_⟩
  by_cases hlen4 : bs.length = 4
  · have hsz5 : BitVec.ofNat 64 (bs.length + 1) = 5#64 := by rw [hlen4]
    rw [hsz5]
    have h0 : 0 < bs.length := by omega
    have h1 : 1 < bs.length := by omega
    have h2 : 2 < bs.length := by omega
    have h3 : 3 < bs.length := by omega
    obtain ⟨R0, hc0⟩ := bytes_get_cell h0 (by omega)
      (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ Fs) (by fperm hm)
    obtain ⟨R1, hc1⟩ := bytes_get_cell h1 (by omega)
      (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ Fs) (by fperm hm)
    obtain ⟨R2, hc2⟩ := bytes_get_cell h2 (by omega)
      (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ Fs) (by fperm hm)
    obtain ⟨R3, hc3⟩ := bytes_get_cell h3 (by omega)
      (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ Fs) (by fperm hm)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
      refine ⟨bs[0].toBitVec, R0, hc0, ?_⟩
      by_cases hb0 : bs[0] = 95
      · have he0 : bs[0].toBitVec.setWidth 32 = 95#32 :=
          (u8_setWidth32_eq_iff _ 95 (by decide)).mpr hb0
        rw [he0]; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
          refine ⟨bs[1].toBitVec, R1, hc1, ?_⟩
          by_cases hb1 : bs[1] = 104
          · have he1 : bs[1].toBitVec.setWidth 32 = 104#32 :=
              (u8_setWidth32_eq_iff _ 104 (by decide)).mpr hb1
            rw [he1]; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
              refine ⟨bs[2].toBitVec, R2, hc2, ?_⟩
              by_cases hb2 : bs[2] = 121
              · have he2 : bs[2].toBitVec.setWidth 32 = 121#32 :=
                  (u8_setWidth32_eq_iff _ 121 (by decide)).mpr hb2
                rw [he2]; sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state1 (α := BitVec 32) (t := i32) id
                    (fun r m' => m = m' ∧ r = (if bs == lkHygBytes then 1#32 else 0#32))
                    (fun _ r _ ⟨rfl, hr⟩ => FC.Head.head_wp_ret rfl
                      (by dsimp only [vals, Arg.val, id]; rw [hr]; exact hQ)) fun _ hJ => ?_
                  apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                  refine ⟨bs[3].toBitVec, R3, hc3, ?_⟩
                  by_cases hb3 : bs[3] = 103
                  · have he3 : bs[3].toBitVec.setWidth 32 = 103#32 :=
                      (u8_setWidth32_eq_iff _ 103 (by decide)).mpr hb3
                    have hT : (bs == lkHygBytes) = true :=
                      (list_eq_hyg_iff bs).mpr ⟨hlen4, fun _ _ _ _ => ⟨hb0, hb1, hb2, hb3⟩⟩
                    have hJ1 := hJ 1#32 m ⟨rfl, by simp [hT]⟩
                    rw [he3]; sym => fsteps; tactic => exact hJ1
                  · have hne3 : bs[3].toBitVec.setWidth 32 ≠ 103#32 := fun h =>
                      hb3 ((u8_setWidth32_eq_iff _ 103 (by decide)).mp h)
                    have hF : (bs == lkHygBytes) = false := Bool.eq_false_iff.mpr fun h =>
                      hb3 (((list_eq_hyg_iff bs).mp h).2 h0 h1 h2 h3).2.2.2
                    have hJ0 := hJ 0#32 m ⟨rfl, by simp [hF]⟩
                    sym => fsteps; tactic => exact hJ0
              · have hne2 : bs[2].toBitVec.setWidth 32 ≠ 121#32 := fun h =>
                  hb2 ((u8_setWidth32_eq_iff _ 121 (by decide)).mp h)
                have hF : (bs == lkHygBytes) = false := Bool.eq_false_iff.mpr fun h =>
                  hb2 (((list_eq_hyg_iff bs).mp h).2 h0 h1 h2 h3).2.2.1
                rw [hF] at hQ; sym => fsteps
          · have hne1 : bs[1].toBitVec.setWidth 32 ≠ 104#32 := fun h =>
              hb1 ((u8_setWidth32_eq_iff _ 104 (by decide)).mp h)
            have hF : (bs == lkHygBytes) = false := Bool.eq_false_iff.mpr fun h =>
              hb1 (((list_eq_hyg_iff bs).mp h).2 h0 h1 h2 h3).2.1
            rw [hF] at hQ; sym => fsteps
      · have hne0 : bs[0].toBitVec.setWidth 32 ≠ 95#32 := fun h =>
          hb0 ((u8_setWidth32_eq_iff _ 95 (by decide)).mp h)
        have hF : (bs == lkHygBytes) = false := Bool.eq_false_iff.mpr fun h =>
          hb0 (((list_eq_hyg_iff bs).mp h).2 h0 h1 h2 h3).1
        rw [hF] at hQ; sym => fsteps
  · have hszNe : BitVec.ofNat 64 (bs.length + 1) ≠ 5#64 := fun h => by
      have ht := (bv64_eq_ofNat_iff (k := 5) (by decide)).mp h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at ht; omega
    have hF : (bs == lkHygBytes) = false := Bool.eq_false_iff.mpr fun h =>
      hlen4 ((list_eq_hyg_iff bs).mp h).1
    rw [hF] at hQ; sym => fsteps

@[expose] def lkStrIsMacroAtSpec : Spec [i64] [i32] :=
  fun (s, ()) m Q _ =>
    ∃ bs : List UInt8, lkStringMemAt s bs m ∧
      Q (if bs == lkMacroAtBytes then 1#32 else 0#32, ()) m

theorem lk_str_is_macro_at_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkStrIsMacroAtSpec xs m Q X → Func.wp Γ lk_str_is_macro_at.body xs m Q X := by
  dsimp [lk_str_is_macro_at]; rintro ⟨s, ⟨⟩⟩ m Q X ⟨bs, ⟨hl, Fs, hm⟩, hQ⟩
  unfold Func.wp lk_str_is_macro_at_body
  apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), bytes (s + 32#64) bs ⋆ Fs, by fperm hm, ?_⟩
  by_cases hlen2 : bs.length = 2
  · have hsz3 : BitVec.ofNat 64 (bs.length + 1) = 3#64 := by rw [hlen2]
    rw [hsz3]
    have h0 : 0 < bs.length := by omega
    have h1 : 1 < bs.length := by omega
    obtain ⟨R0, hc0⟩ := bytes_get_cell h0 (by omega)
      (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ Fs) (by fperm hm)
    obtain ⟨R1, hc1⟩ := bytes_get_cell h1 (by omega)
      (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ Fs) (by fperm hm)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
      refine ⟨bs[0].toBitVec, R0, hc0, ?_⟩
      by_cases hb0 : bs[0] = 95
      · have he0 : bs[0].toBitVec.setWidth 32 = 95#32 :=
          (u8_setWidth32_eq_iff _ 95 (by decide)).mpr hb0
        rw [he0]; sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 32) (t := i32) id
            (fun r m' => m = m' ∧ r = (if bs == lkMacroAtBytes then 1#32 else 0#32))
            (fun _ r _ ⟨rfl, hr⟩ => FC.Head.head_wp_ret rfl
              (by dsimp only [vals, Arg.val, id]; rw [hr]; exact hQ)) fun _ hJ => ?_
          apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
          refine ⟨bs[1].toBitVec, R1, hc1, ?_⟩
          by_cases hb1 : bs[1] = 64
          · have he1 : bs[1].toBitVec.setWidth 32 = 64#32 :=
              (u8_setWidth32_eq_iff _ 64 (by decide)).mpr hb1
            have hT : (bs == lkMacroAtBytes) = true :=
              (list_eq_macroAt_iff bs).mpr ⟨hlen2, fun _ _ => ⟨hb0, hb1⟩⟩
            have hJ1 := hJ 1#32 m ⟨rfl, by simp [hT]⟩
            rw [he1]; sym => fsteps; tactic => exact hJ1
          · have hne1 : bs[1].toBitVec.setWidth 32 ≠ 64#32 := fun h =>
              hb1 ((u8_setWidth32_eq_iff _ 64 (by decide)).mp h)
            have hF : (bs == lkMacroAtBytes) = false := Bool.eq_false_iff.mpr fun h =>
              hb1 (((list_eq_macroAt_iff bs).mp h).2 h0 h1).2
            have hJ0 := hJ 0#32 m ⟨rfl, by simp [hF]⟩
            sym => fsteps; tactic => exact hJ0
      · have hne0 : bs[0].toBitVec.setWidth 32 ≠ 95#32 := fun h =>
          hb0 ((u8_setWidth32_eq_iff _ 95 (by decide)).mp h)
        have hF : (bs == lkMacroAtBytes) = false := Bool.eq_false_iff.mpr fun h =>
          hb0 (((list_eq_macroAt_iff bs).mp h).2 h0 h1).1
        rw [hF] at hQ; sym => fsteps
  · have hszNe : BitVec.ofNat 64 (bs.length + 1) ≠ 3#64 := fun h => by
      have ht := (bv64_eq_ofNat_iff (k := 3) (by decide)).mp h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at ht; omega
    have hF : (bs == lkMacroAtBytes) = false := Bool.eq_false_iff.mpr fun h =>
      hlen2 ((list_eq_macroAt_iff bs).mp h).1
    rw [hF] at hQ; sym => fsteps

/-- Read-only `LkName` capability bundle on a fixed memory `m` for `has_macro_scopes`,
`find_macro_at`, and `erase_macro_scopes`. -/
structure LkNameReadOps (m : Mem 64) where
  RealN : LkName → BitVec 64 → Prop
  RealS : List UInt8 → BitVec 64 → Prop
  name_anon_ok : RealN .anonymous 1#64
  name_anon_iff : ∀ {nm p}, RealN nm p →
    (p = 1#64 ↔ nm = .anonymous) ∧ (isTaggedScalar p = true ↔ nm = .anonymous)
  name_ne_zero : ∀ {nm p}, RealN nm p → p ≠ 0#64
  name_tag_ok : ∀ {nm p Q X}, RealN nm p → Q (lkNameTag nm, ()) m → lkObjTagSpec (p, ()) m Q X
  name_str_pre_ok : ∀ {pre bs p Q X}, RealN (.str pre bs) p →
    (∀ pp, RealN pre pp → Q (pp, ()) m) → lkCtorGetSpec (p, 0#32, ()) m Q X
  name_str_val_ok : ∀ {pre bs p Q X}, RealN (.str pre bs) p →
    (∀ sp, RealS bs sp → Q (sp, ()) m) → lkCtorGetSpec (p, 1#32, ()) m Q X
  name_num_pre_ok : ∀ {pre k p Q X}, RealN (.num pre k) p →
    (∀ pp, RealN pre pp → Q (pp, ()) m) → lkCtorGetSpec (p, 0#32, ()) m Q X
  str_is_hyg_ok : ∀ {bs p Q X}, RealS bs p →
    Q (if bs == lkHygBytes then 1#32 else 0#32, ()) m → lkStrIsHygSpec (p, ()) m Q X
  str_is_macro_at_ok : ∀ {bs p Q X}, RealS bs p →
    Q (if bs == lkMacroAtBytes then 1#32 else 0#32, ()) m → lkStrIsMacroAtSpec (p, ()) m Q X

@[expose] def lkNameHasMacroScopesSpec : Spec [i64] [i32] :=
  fun (n, ()) m Q _ =>
    ∃ (R : LkNameReadOps m) (nm : LkName),
      R.RealN nm n ∧ Q (if nm.hasMacroScopes then 1#32 else 0#32, ()) m

theorem lk_name_has_macro_scopes_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHyg : Γ.Has "lk_str_is_hyg" lkStrIsHygSpec) :
    ∀ xs m Q X, lkNameHasMacroScopesSpec xs m Q X →
      Func.wp Γ lk_name_has_macro_scopes.body xs m Q X := by
  dsimp [lk_name_has_macro_scopes]; rintro ⟨n0, ⟨⟩⟩ m Q X ⟨R, nm0, hnm0, hQ⟩
  unfold Func.wp lk_name_has_macro_scopes_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkName)
    (fun s => (s.1, ())) (fun s => lkNameDepth s.2)
    (fun s => R.RealN s.2 s.1 ∧ s.2.hasMacroScopes = nm0.hasMacroScopes)
    (fun _ => Eq m) emp
    (fun _ hL => hL (n0, nm0) m ⟨hnm0, rfl⟩ (by rw [sep_emp]))
    fun _ ⟨cur, nm⟩ m1 ⟨hnm, hhyg⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hnm hhyg ⊢
  cases nm with
  | anonymous =>
    rcases (R.name_anon_iff hnm).1.mpr rfl with rfl
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hF : nm0.hasMacroScopes = false := hhyg.symm
    rw [hF] at hQ; clear ih; sym => fsteps
  | str pre s =>
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp
      (Bool.eq_false_iff.mpr fun h => by cases (R.name_anon_iff hnm).2.mp h)
    clear ih; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine R.name_tag_ok hnm ?_; dsimp only [lkNameTag]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine R.name_str_val_ok hnm fun sp hsp => ?_
        apply wp_call_of_spec; apply hHyg; dsimp only [vals, Arg.val]
        exact R.str_is_hyg_ok hsp (FC.Head.head_wp_ret rfl
          (by dsimp only [vals, Arg.val]; rw [← hhyg] at hQ; exact hQ))
  | num pre k =>
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp
      (Bool.eq_false_iff.mpr fun h => by cases (R.name_anon_iff hnm).2.mp h)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine R.name_tag_ok hnm ?_; dsimp only [lkNameTag]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine R.name_num_pre_ok hnm fun pp hpp => ?_
        exact ih (pp, pre) m (by simp [lkNameDepth]) ⟨hpp, hhyg⟩ (by rw [sep_emp])

@[expose] def lkNameFindMacroAtSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    ∃ (R : LkNameReadOps m) (nm : LkName),
      R.RealN nm n ∧
      ∀ r,
        (match lkNameFindMacroAt nm with
         | none => r = 0#64
         | some atNm => r ≠ 0#64 ∧ R.RealN atNm r) →
        Q (r, ()) m

theorem lk_name_find_macro_at_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAt : Γ.Has "lk_str_is_macro_at" lkStrIsMacroAtSpec) :
    ∀ xs m Q X, lkNameFindMacroAtSpec xs m Q X → Func.wp Γ lk_name_find_macro_at.body xs m Q X := by
  dsimp [lk_name_find_macro_at]; rintro ⟨n0, ⟨⟩⟩ m Q X ⟨R, nm0, hnm0, hQ⟩
  unfold Func.wp lk_name_find_macro_at_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkName)
    (fun s => (s.1, ())) (fun s => lkNameDepth s.2)
    (fun s => R.RealN s.2 s.1 ∧ lkNameFindMacroAt s.2 = lkNameFindMacroAt nm0)
    (fun _ => Eq m) emp
    (fun _ hL => hL (n0, nm0) m ⟨hnm0, rfl⟩ (by rw [sep_emp]))
    fun _ ⟨cur, nm⟩ m1 ⟨hnm, hfind⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hnm hfind ⊢
  cases nm with
  | anonymous =>
    rcases (R.name_anon_iff hnm).1.mpr rfl with rfl
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hQ0 : Q (0#64, ()) m := hQ 0#64 (by rw [← hfind]; rfl)
    clear ih; sym => fsteps; tactic => exact hQ0
  | str pre s =>
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp
      (Bool.eq_false_iff.mpr fun h => by cases (R.name_anon_iff hnm).2.mp h)
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state0 (α := Unit) (fun _ m' => m = m' ∧ (s == lkMacroAtBytes) = false) ?_ ?_
      · rintro _J _ _ ⟨rfl, hsF⟩; dsimp only [Blocks.get]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine R.name_str_pre_ok hnm fun pp hpp => ?_
        have hfPre : lkNameFindMacroAt pre = lkNameFindMacroAt nm0 := by
          rw [← hfind]; conv => rhs; unfold lkNameFindMacroAt
          simp [hsF]
        exact ih (pp, pre) m (by simp [lkNameDepth]) ⟨hpp, hfPre⟩ (by rw [sep_emp])
      · intro _ hJ
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine R.name_tag_ok hnm ?_; dsimp only [lkNameTag]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine R.name_str_val_ok hnm fun sp hsp => ?_
          apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val]
          refine R.str_is_macro_at_ok hsp ?_
          by_cases hs : (s == lkMacroAtBytes) = true
          · rw [ite_eq_left hs]
            have hfEq : lkNameFindMacroAt nm0 = some (.str pre s) := by
              rw [← hfind]; unfold lkNameFindMacroAt; simp [hs]
            have hQc : Q (cur, ()) m := hQ cur (by rw [hfEq]; exact ⟨R.name_ne_zero hnm, hnm⟩)
            clear ih hJ; sym => fsteps; tactic => exact hQc
          · have hsF : (s == lkMacroAtBytes) = false := Bool.eq_false_iff.mpr hs
            rw [ite_eq_right hs]
            have hJ' := hJ () m ⟨rfl, hsF⟩
            clear ih; sym => fsteps; tactic => exact hJ'
  | num pre k =>
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp
      (Bool.eq_false_iff.mpr fun h => by cases (R.name_anon_iff hnm).2.mp h)
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state0 (α := Unit) (fun _ m' => m = m') ?_ ?_
      · rintro _J _ _ rfl; dsimp only [Blocks.get]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine R.name_num_pre_ok hnm fun pp hpp => ?_
        exact ih (pp, pre) m (by simp [lkNameDepth]) ⟨hpp, hfind⟩ (by rw [sep_emp])
      · intro _ hJ
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine R.name_tag_ok hnm ?_; dsimp only [lkNameTag]
        have hJ' := hJ () m rfl; clear ih; sym => fsteps; tactic => exact hJ'

@[expose] def lkNameEraseMacroScopesSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    ∃ (R : LkNameReadOps m) (nm : LkName),
      R.RealN nm n ∧ ∀ r, R.RealN nm.eraseMacroScopes r → Q (r, ()) m

theorem lk_name_erase_macro_scopes_wp (Γ : Env)
    (hHyg : Γ.Has "lk_name_has_macro_scopes" lkNameHasMacroScopesSpec)
    (hFind : Γ.Has "lk_name_find_macro_at" lkNameFindMacroAtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkNameEraseMacroScopesSpec xs m Q X →
      Func.wp Γ lk_name_erase_macro_scopes.body xs m Q X := by
  dsimp [lk_name_erase_macro_scopes]; rintro ⟨n, ⟨⟩⟩ m Q X ⟨R, nm, hnm, hQ⟩
  unfold Func.wp lk_name_erase_macro_scopes_body
  apply wp_call_of_spec; apply hHyg; dsimp only [vals, Arg.val, lkNameHasMacroScopesSpec]
  refine ⟨R, nm, hnm, ?_⟩
  by_cases hh : nm.hasMacroScopes = true
  · rw [ite_eq_left hh]; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val, lkNameFindMacroAtSpec]
      refine ⟨R, nm, hnm, fun atNode hat => ?_⟩
      cases hf : lkNameFindMacroAt nm with
      | none =>
        rw [hf] at hat; subst hat
        have her : nm.eraseMacroScopes = .anonymous := by
          unfold LkName.eraseMacroScopes; rw [ite_eq_left hh, lkName_eraseMacroScopesAux_char, hf]
        have hQ1 : Q (1#64, ()) m := hQ 1#64 (her ▸ R.name_anon_ok)
        sym => fsteps; tactic => exact hQ1
      | some atNm =>
        rw [hf] at hat; obtain ⟨hat0, hatR⟩ := hat
        obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
        have her : nm.eraseMacroScopes = base := by
          unfold LkName.eraseMacroScopes; rw [ite_eq_left hh, lkName_eraseMacroScopesAux_char, hf]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          exact R.name_str_pre_ok hatR fun pp hpp => hQ pp (her ▸ hpp)
  · have hhf : nm.hasMacroScopes = false := Bool.eq_false_iff.mpr hh
    rw [ite_eq_right hh]
    have her : nm.eraseMacroScopes = nm := by unfold LkName.eraseMacroScopes; simp [hhf]
    have hQn : Q (n, ()) m := hQ n (by rw [her]; exact hnm)
    sym => fsteps; tactic => exact hQn

/-! ## 3. `LkNameHygOps` Capability Bundle & Concrete Persistent Witness -/

/-- Macro-scope & equality capability extension over `LkNameWorldOps`. -/
structure LkNameHygOps {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    (ops : LkNameWorldOps W) where
  name_anon_ok : ∀ s, W.RealN s .anonymous 1#64
  str_is_hyg_ok : ∀ {s ext bs p F m Q X},
    ops.RealS s bs p → (W.Inv s ext ⋆ F) m →
    Q (if bs == lkHygBytes then 1#32 else 0#32, ()) m →
    lkStrIsHygSpec (p, ()) m Q X
  str_is_macro_at_ok : ∀ {s ext bs p F m Q X},
    ops.RealS s bs p → (W.Inv s ext ⋆ F) m →
    Q (if bs == lkMacroAtBytes then 1#32 else 0#32, ()) m →
    lkStrIsMacroAtSpec (p, ()) m Q X
  name_eq_ok : ∀ {s ext na nb pa pb F m Q X},
    W.RealN s na pa → W.RealN s nb pb → (W.Inv s ext ⋆ F) m →
    Q (if na == nb then 1#32 else 0#32, ()) m →
    lkNameEqSpec (pool, pa, pb, ()) m Q X

/-- Derive a read-only `LkNameReadOps m` snapshot from any `LkBaseWorld` state. -/
@[expose] def LkNameHygOps.readOps {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {ops : LkNameWorldOps W} (hyg : LkNameHygOps ops)
    {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (W.Inv s ext ⋆ F) m) : LkNameReadOps m where
  RealN := W.RealN s
  RealS := ops.RealS s
  name_anon_ok := hyg.name_anon_ok s
  name_anon_iff h := ops.name_anon_iff h
  name_ne_zero h := ops.name_ne_zero h
  name_tag_ok h hQ := ops.name_tag_ok h hm hQ
  name_str_pre_ok h hQ := ops.name_str_pre_ok h hm hQ
  name_str_val_ok h hQ := ops.name_str_val_ok h hm hQ
  name_num_pre_ok h hQ := ops.name_num_pre_ok h hm hQ
  str_is_hyg_ok h hQ := hyg.str_is_hyg_ok h hm hQ
  str_is_macro_at_ok h hQ := hyg.str_is_macro_at_ok h hm hQ

/-- Concrete finite-`Mem 64` inhabitant of `LkNameHygOps` over `lkPersistNameWorldOps`. -/
theorem lkPersistNameHygOps (rt pool : BitVec 64)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (mP : Mem 64)
    (hNatCompat : LkNatPairCompat NatAt mP) (hExprDet : LkExprMemDet NatAt IntAt mP) :
    LkNameHygOps (lkPersistNameWorldOps rt pool NatAt IntAt mP hExprDet) :=
  { name_anon_ok := fun _ => rfl
    str_is_hyg_ok := by
      intro _ ext bs p F m Q X hs hm hQ
      obtain ⟨_, _, hF⟩ := inv_unpack_eq hm
      rcases hs.1 with ⟨ulen, hl, Fs, hmS⟩
      have hm1 : ((cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
          bytes (p + 32#64) bs) ⋆ (cell64 (p + 24#64) ulen ⋆ Fs)) mP := by fperm hmS
      have hm2 := sep_eq_lift hm1 hF
      exact ⟨bs, ⟨hl, _, by fperm hm2⟩, hQ⟩
    str_is_macro_at_ok := by
      intro _ ext bs p F m Q X hs hm hQ
      obtain ⟨_, _, hF⟩ := inv_unpack_eq hm
      rcases hs.1 with ⟨ulen, hl, Fs, hmS⟩
      have hm1 : ((cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
          bytes (p + 32#64) bs) ⋆ (cell64 (p + 24#64) ulen ⋆ Fs)) mP := by fperm hmS
      have hm2 := sep_eq_lift hm1 hF
      exact ⟨bs, ⟨hl, _, by fperm hm2⟩, hQ⟩
    name_eq_ok := by
      intro _ ext na nb pa pb F m Q X ha hb hm hQ
      obtain ⟨_, _, hF⟩ := inv_unpack_eq hm
      have hNC := lkNatPairCompat_lift_m hF hNatCompat
      refine ⟨NatAt, na, nb, hNC, lkNameMemDet_of_nat_det hNC.2,
        lkNameMemAt_lift_m hF (lkPersNameAt_to_memAt ha),
        lkNameMemAt_lift_m hF (lkPersNameAt_to_memAt hb), hQ⟩ }

/-! ## 4. `lk_name_reattach_macro_scopes` & `lk_name_finish_hyg` -/

@[expose] def lkNameReattachMacroScopesSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, newBase, orig, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W)
      (_ : LkNameHygOps ops) (s : σ) (ext : AllocMap) (nbN origN : LkName) (F : Mem 64 → Prop),
      W.RealN s nbN newBase ∧ W.RealN s origN orig ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (nbN.appendCore (lkNameMacroSuffix origN)) r)) →
        Q (r, ()) m'

theorem lk_name_reattach_macro_scopes_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAt : Γ.Has "lk_str_is_macro_at" lkStrIsMacroAtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec)
    (hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumSpec) :
    ∀ xs m Q X, lkNameReattachMacroScopesSpec xs m Q X →
      Func.wp Γ lk_name_reattach_macro_scopes.body xs m Q X := by
  dsimp [lk_name_reattach_macro_scopes]
  rintro ⟨rt, newBase, orig, ⟨⟩⟩ m0 Q X ⟨pool, σ, W, ops, hyg, s0, ext, nbN, origN, F,
    hnb, horig, hm0, hQ0⟩
  unfold Func.wp lk_name_reattach_macro_scopes_body
  let target := nbN.appendCore (lkNameMacroSuffix origN)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
    refine W.malloc_ok hm0 fun raw m1 hres => ?_
    rcases hres with ⟨rfl, hm1⟩ | ⟨ac1, hraw0, hac1, _, hfit1, hext1, hm1⟩
    · have hQ1 := hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl)
      sym => fsteps; tactic => exact hQ1
    · have hcap1_le : 128 ≤ ac1 := by
        simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide] using hac1
      obtain ⟨bs1, hbs1L, hm1r⟩ := region_sep_unpack (by fperm hm1 :
        (region raw ac1 ⋆ (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆ F)) m1)
      have hm1' : (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆
          bytes raw (bytes64 [] ++ bs1) ⋆ F) m1 := by fperm hm1r
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state (ts := [i64, i64, i64, i64, i32])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
            List (BitVec 64 × LkName) × Nat × List UInt8)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
          (fun s m2 => let (_, stk, top, _, oom, st, rawCap, tail) := s
            stk ≠ 0#64 ∧ ext stk = none ∧ st.length = top.toNat ∧ top.toNat < 2 ^ 61 ∧
            8 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
            (W.Inv s0 (AllocMap.insert ext stk rawCap) ⋆
              bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m2 ∧
            (oom = 1#32 ∨ (oom = 0#32 ∧ (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1) ∧
              lkNameFoldRev nbN st = target))) ?_ ?_
        · rintro _J ⟨_, stk, top0, _, oom, st0, rawCap, tail0⟩ m2
            ⟨hstk0, hext, hstlen0, htopLt0, htotLen0, hfit0, hm2, hoomOr⟩
          dsimp only [Blocks.get]
          rcases hoomOr with rfl | ⟨rfl, hstMem0, hfold0⟩
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
              refine lkWorldStackFreeSpec W (s := s0) (F := F) hstk0 hext
                (by rw [List.length_append, bytes64_length, List.length_map]; omega) hm2
                fun m3 hm3 => ?_
              have hQ3 := hQ0 0#64 s0 m3 (W.step_refl s0) hm3 (Or.inl rfl)
              sym => fsteps; tactic => exact hQ3
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine W.inc_ok (F := bytes stk (bytes64 (st0.map Prod.fst) ++ tail0) ⋆ F)
                (W.valid_of_realN hnb) (by fperm hm2) fun s1 m3 hst1 hm3 => ?_
              refine wp_while_record (ts := [i64, i64])
                (α := BitVec 64 × BitVec 64 × σ × LkName × List (BitVec 64 × LkName) ×
                  List UInt8) (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                (fun s => let (top, acc, sw, accN, st, tail) := s
                  W.Step s0 sw ∧ st.length = top.toNat ∧ top.toNat < 2 ^ 61 ∧
                  8 * st.length + tail.length = rawCap ∧ W.RealN sw accN acc ∧
                  (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN sw e.2 e.1) ∧
                  lkNameFoldRev accN st = target)
                (fun s => let (_, _, sw, _, st, tail) := s
                  W.Inv sw (AllocMap.insert ext stk rawCap) ⋆
                    bytes stk (bytes64 (st.map Prod.fst) ++ tail)) F
                (fun _ hL2 => hL2 (top0, newBase, s1, nbN, st0, tail0) m3
                  ⟨hst1, hstlen0, htopLt0, htotLen0, W.realN_mono hst1 hnb,
                    fun e he => ⟨(hstMem0 e he).1, W.realN_mono hst1 (hstMem0 e he).2⟩, hfold0⟩
                  (by fperm hm3))
                fun _L2 ⟨top, acc, sw, accN, st, tail⟩ m4
                  ⟨hsw, hstlen, htopLt, htotLen, haccR, hstMem, hfold⟩ hm4 ih2 => ?_
              dsimp only [Blocks.get] at hsw hstlen htopLt htotLen haccR hstMem hfold hm4 ⊢
              by_cases htopPos : 0 < top.toNat
              · have hult := bv64_ult_true (a := 0#64) (b := top) htopPos
                obtain ⟨stInit, nodeP, nodeN, hstEq, htopSub, hld, htailLen', hlenBs',
                  hpopMem⟩ := lkWorldStackPopPrep W (s := sw) (F := F) htopPos hstlen htopLt
                    htotLen hfit0 (by fperm hm4)
                subst hstEq
                have ⟨hnodeNe, hnodeR⟩ := hstMem (nodeP, nodeN) (by simp)
                let Fpop : Mem 64 → Prop := bytes stk
                  (bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 nodeP.toInt ++ tail)) ⋆ F
                let nextN : LkName := match nodeN with
                  | .str _ sN => .str accN sN | .num _ kN => .num accN kN | .anonymous => accN
                have hfold' : lkNameFoldRev nextN stInit = target := by
                  cases nodeN with
                  | anonymous => exact absurd rfl hnodeNe
                  | str _ _ => simpa [nextN, lkNameFoldRev_append_str] using hfold
                  | num _ _ => simpa [nextN, lkNameFoldRev_append_num] using hfold
                apply FC.Head.head_wp_cmp_ugt rfl rfl
                refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_mul rfl rfl
                apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_load rfl hld
                let Pnxt : BitVec 64 → Mem 64 → Prop := fun nxt m6 =>
                  ∃ s3, W.Step sw s3 ∧ (W.Inv s3 (AllocMap.insert ext stk rawCap) ⋆ Fpop) m6 ∧
                    (nxt = 0#64 ∨ (nxt ≠ 0#64 ∧ W.RealN s3 nextN nxt))
                have hJnCont : ∀ (_ : Cont [i64]) nxt m6, Pnxt nxt m6 →
                    wp Γ Q X (Expr.let_ (mkCmp CmpOp.eq i64 (Arg.var nxt) (Arg.imm 0)) fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                          (Arg.var rt, Arg.var stk, ()) fun _ =>
                            Expr.ret (rs := [i64]) (Arg.imm 0, ()))
                        (Expr.jump _L2 (Arg.var (top - 1#64), Arg.var nxt, ()))) m6 := by
                  rintro _ nxt m6 ⟨s3, hst3, hm6, hnxt⟩; have h03 := W.step_trans hsw hst3
                  apply FC.Head.head_wp_cmp_eq rfl rfl
                  rcases hnxt with rfl | ⟨hnxt0, hnxtR⟩
                  · refine ⟨fun _ => ?_, fun h => by simp [Arg.val] at h⟩
                    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                    refine lkWorldStackFreeSpec W (s := s3) (F := F) hstk0 hext hlenBs'
                      (by dsimp only [Fpop] at hm6; fperm hm6) fun m7 hm7 =>
                      FC.Head.head_wp_ret rfl (hQ0 0#64 s3 m7 h03 hm7 (Or.inl rfl))
                  · refine ⟨fun h => by simp [Arg.val] at h; exact absurd h hnxt0, fun _ => ?_⟩
                    exact ih2 (top - 1#64, nxt, s3, nextN, stInit,
                        Int.toBytes 8 nodeP.toInt ++ tail) m6
                      (by dsimp only; rw [htopSub]; simp at hstlen; omega)
                      ⟨h03, htopSub.symm, by rw [htopSub]; omega, htailLen', hnxtR,
                        fun e he => ⟨(hstMem e (List.mem_append_left _ he)).1,
                          W.realN_mono hst3 (hstMem e (List.mem_append_left _ he)).2⟩,
                        hfold'⟩ (by dsimp only [Fpop] at hm6; fperm hm6)
                cases nodeN with
                | anonymous => exact absurd rfl hnodeNe
                | str _ _ =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ops.name_str_val_ok (F := Fpop) hnodeR hpopMem fun _ hpartR => ?_
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine W.inc_ok (F := Fpop) (ops.valid_of_realS hpartR) hpopMem
                    fun s2 m5 hst2 hm5 =>
                    wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v) Pnxt hJnCont
                      fun _ hJn => by
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                        refine ops.name_tag_ok (F := Fpop) (W.realN_mono hst2 hnodeR) hm5 ?_
                        dsimp only [lkNameTag]; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
                          exact ops.name_mk_str_ok (F := Fpop) (W.realN_mono hst2 haccR)
                            (ops.realS_mono hst2 hpartR) hm5 fun nxt s3 m6 hst3 hm6 hr =>
                            hJn nxt m6 ⟨s3, W.step_trans hst2 hst3, hm6, hr⟩
                | num _ _ =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ops.name_num_val_ok (F := Fpop) hnodeR hpopMem fun _ hpartR => ?_
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine W.inc_ok (F := Fpop) (ops.valid_of_realNat hpartR) hpopMem
                    fun s2 m5 hst2 hm5 =>
                    wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v) Pnxt hJnCont
                      fun _ hJn => by
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                        refine ops.name_tag_ok (F := Fpop) (W.realN_mono hst2 hnodeR) hm5 ?_
                        dsimp only [lkNameTag]; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                          exact ops.name_mk_num_ok (F := Fpop) (W.realN_mono hst2 haccR)
                            (ops.realNat_mono hst2 hpartR) hm5 fun nxt s3 m6 hst3 hm6 hr =>
                            hJn nxt m6 ⟨s3, W.step_trans hst2 hst3, hm6, hr⟩
              · have hult := bv64_ult_false (a := 0#64) (b := top) htopPos
                rcases (List.eq_nil_of_length_eq_zero (by omega) : st = []) with rfl
                rcases (by simpa [lkNameFoldRev] using hfold : accN = target) with rfl
                clear ih2; sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                  refine lkWorldStackFreeSpec W (s := sw) (F := F) hstk0 hext
                    (by simpa using htotLen) (by fperm hm4) fun m5 hm5 => ?_
                  have hQ5 := hQ0 acc sw m5 hsw hm5 (Or.inr ⟨ops.name_ne_zero haccR, haccR⟩)
                  sym => fsteps; tactic => exact hQ5
        · intro _ hJ
          refine wp_while_record (ts := [i64, i64, i64, i64])
            (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
              LkName × List (BitVec 64 × LkName) × Nat × List UInt8)
            (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
            (fun s => lkNameDepth s.2.2.2.2.1)
            (fun s => let (cap, stk, top, cur, cn, st, rawCap, tail) := s
              stk ≠ 0#64 ∧ ext stk = none ∧ st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧
              0 < cap.toNat ∧ cap.toNat ≤ 0x02000000 ∧ 8 * cap.toNat ≤ rawCap ∧
              8 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
              W.RealN s0 cn cur ∧ (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1) ∧
              lkNameFoldRev (nbN.appendCore (lkNameMacroSuffix cn)) st = target)
            (fun s => let (_, stk, _, _, _, st, rawCap, tail) := s
              W.Inv s0 (AllocMap.insert ext stk rawCap) ⋆
                bytes stk (bytes64 (st.map Prod.fst) ++ tail)) F
            (fun _ hL1 => hL1 (16#64, raw, 0#64, orig, origN, [], ac1, bs1) m1
              ⟨hraw0, hext1, rfl, by decide, by decide, by decide, hcap1_le,
                by simp [hbs1L], hfit1, horig, fun _ h => by simp at h, rfl⟩ (by fperm hm1'))
            fun _L1 ⟨cap, stk, top, cur, cn, st, rawCap, tail⟩ m2
              ⟨hstk0, hext, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen, hfit, hcn,
               hstMem, hfold⟩ hm2 ih1 => ?_
          dsimp only [Blocks.get] at hm2 ⊢
          have hlenBs : (bytes64 (st.map Prod.fst) ++ tail).length = rawCap := by
            rw [List.length_append, bytes64_length, List.length_map]; omega
          by_cases hcur1 : cur = 1#64
          · rcases (ops.name_anon_iff hcn).1.mp hcur1 with rfl; subst hcur1
            have hJ' := hJ (cap, stk, top, 1#64, 0#32, st, rawCap, tail) m2
              ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2,
                Or.inr ⟨rfl, hstMem, by simpa [lkNameMacroSuffix, LkName.appendCore] using hfold⟩⟩
            clear ih1; sym => fsteps; tactic => exact hJ'
          · have hcnNe : cn ≠ .anonymous := fun h => hcur1 ((ops.name_anon_iff hcn).1.mpr h)
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state (ts := [i64, i64, i32])
                (α := BitVec 64 × BitVec 64 × BitVec 32 × Nat × List UInt8)
                (fun s => (s.1, s.2.1, s.2.2.1, ()))
                (fun s m3 => let (cap', stk', oom', rawCap', tail') := s
                  oom' = 0#32 ∧ stk' ≠ 0#64 ∧ ext stk' = none ∧ top.toNat < cap'.toNat ∧
                  0 < cap'.toNat ∧ cap'.toNat ≤ 0x02000000 ∧ 8 * cap'.toNat ≤ rawCap' ∧
                  8 * st.length + tail'.length = rawCap' ∧ stk'.toNat + rawCap' < 2 ^ 64 ∧
                  (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                    bytes stk' (bytes64 (st.map Prod.fst) ++ tail') ⋆ F) m3) ?_ ?_
              · rintro _Jg ⟨cap', stk', oom', rawCap', tail'⟩ m3
                  ⟨rfl, hstk0', hext', htopLt', hcapPos', hcapLe', hrawCap', htotLen', hfit', hm3⟩
                dsimp only [Blocks.get]
                obtain ⟨_, hm3_sp⟩ := bytes_u64_push_split (stk := stk') (xs := st.map Prod.fst)
                  (tail := tail') (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                  (by omega) (by rw [List.length_map]; omega) (by fperm hm3)
                have haddr : stk' + (top * (8 : BitVec 64)) =
                    stk' + BitVec.ofNat 64 (8 * (st.map Prod.fst).length) := by
                  rw [bv64_mul8_eq top (by omega), ← hstlen, List.length_map]
                apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
                apply FC.Head.head_wp_store rfl rfl (store_cell64 cur (haddr ▸ hm3_sp))
                intro m4 hm4
                have hm4' : (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                    (bytes stk' (bytes64 ((st ++ [(cur, cn)]).map Prod.fst) ++
                      tail'.drop 8) ⋆ F)) m4 := by
                  dsimp only [Arg.val] at hm4; rw [haddr] at hm4
                  have h1 := bytes_u64_push_merge (stk := stk') (x := cur)
                    (xs := st.map Prod.fst) (tail' := tail'.drop 8)
                    (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                    (by rw [List.length_map, List.length_drop]; omega) hm4
                  simpa [List.map_append] using (by fperm h1 :
                    (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                      (bytes stk' (bytes64 (st.map Prod.fst ++ [cur]) ++ tail'.drop 8) ⋆ F)) m4)
                have htop1 : (top + 1#64).toNat = top.toNat + 1 := bv64_add1_toNat (by omega)
                have hstMem' : ∀ e ∈ st ++ [(cur, cn)], e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1 := by
                  intro e he; rcases List.mem_append.mp he with h1 | h2
                  · exact hstMem e h1
                  · simp at h2; subst h2; exact ⟨hcnNe, hcn⟩
                have htot' : 8 * (st ++ [(cur, cn)]).length + (tail'.drop 8).length = rawCap' := by
                  simp [List.length_drop]; omega
                apply FC.Head.head_wp_add rfl rfl
                refine wp_join_state0 (α := Unit)
                  (fun _ m5 => m4 = m5 ∧ ∀ pre s, cn = .str pre s → (s == lkMacroAtBytes) = false)
                  ?_ ?_
                · rintro _Jc _ _ ⟨rfl, hnotAt⟩; dsimp only [Blocks.get]
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  cases cn with
                  | anonymous => exact absurd rfl hcnNe
                  | str pre s =>
                    refine ops.name_str_pre_ok hcn hm4' fun pp hpp => ?_
                    have hsF := hnotAt pre s rfl
                    have hfl : lkNameFoldRev (nbN.appendCore (lkNameMacroSuffix pre))
                        (st ++ [(cur, .str pre s)]) = target := by
                      rw [lkNameFoldRev_append_str]
                      simpa [lkNameMacroSuffix, hsF, LkName.appendCore] using hfold
                    exact ih1 (cap', stk', top + 1#64, pp, pre, st ++ [(cur, .str pre s)], rawCap',
                        tail'.drop 8) m4 (by simp [lkNameDepth])
                      ⟨hstk0', hext', by simp [htop1, hstlen], by rw [htop1]; omega,
                       hcapPos', hcapLe', hrawCap', htot', hfit', hpp, hstMem', hfl⟩ (by fperm hm4')
                  | num pre k =>
                    refine ops.name_num_pre_ok hcn hm4' fun pp hpp => ?_
                    have hfl : lkNameFoldRev (nbN.appendCore (lkNameMacroSuffix pre))
                        (st ++ [(cur, .num pre k)]) = target := by
                      rw [lkNameFoldRev_append_num]
                      simpa [lkNameMacroSuffix, LkName.appendCore] using hfold
                    exact ih1 (cap', stk', top + 1#64, pp, pre, st ++ [(cur, .num pre k)], rawCap',
                        tail'.drop 8) m4 (by simp [lkNameDepth])
                      ⟨hstk0', hext', by simp [htop1, hstlen], by rw [htop1]; omega,
                       hcapPos', hcapLe', hrawCap', htot', hfit', hpp, hstMem', hfl⟩ (by fperm hm4')
                · intro _ hJc
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                  refine ops.name_tag_ok hcn hm4' ?_; dsimp only [lkNameTag]
                  cases cn with
                  | anonymous => exact absurd rfl hcnNe
                  | num pre k =>
                    have hJc' := hJc () m4 ⟨rfl, fun _ _ hc => by cases hc⟩
                    sym => fsteps; tactic => exact hJc'
                  | str pre s =>
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ops.name_str_val_ok hcn hm4' fun sp hsp => ?_
                      apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val]
                      refine hyg.str_is_macro_at_ok hsp hm4' ?_
                      by_cases hs : (s == lkMacroAtBytes) = true
                      · rw [ite_eq_left hs]
                        have hfl : lkNameFoldRev nbN (st ++ [(cur, .str pre s)]) = target := by
                          rw [lkNameFoldRev_append_str]
                          simpa [lkNameMacroSuffix, hs, LkName.appendCore] using hfold
                        have hJ' := hJ (cap', stk', top + 1#64, cur, 0#32,
                            st ++ [(cur, .str pre s)], rawCap', tail'.drop 8) m4
                          ⟨hstk0', hext', by simp [htop1, hstlen], by rw [htop1]; omega,
                           htot', hfit', by fperm hm4', Or.inr ⟨rfl, hstMem', hfl⟩⟩
                        clear ih1 hJc; sym => fsteps; tactic => exact hJ'
                      · have hsF : (s == lkMacroAtBytes) = false := Bool.eq_false_iff.mpr hs
                        rw [ite_eq_right hs]
                        have hJc' := hJc () m4
                          ⟨rfl, fun _ s' hc => by injection hc with _ hs'; subst hs'; exact hsF⟩
                        sym => fsteps; tactic => exact hJc'
              · intro _ hJg
                by_cases hfull : top = cap
                · subst hfull
                  obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                    lkStackReallocArith hcapPos hcapLe
                  by_cases htooBig : 0x01000000 < (top <<< (1 : BitVec 64)).toNat
                  · have hbig := bv64_ult_true (a := 0x01000000#64)
                      (b := top <<< (1 : BitVec 64)) htooBig
                    have hJ' := hJ (top, stk, top, cur, 1#32, st, rawCap, tail) m2
                      ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2, Or.inl rfl⟩
                    clear ih1; sym => fsteps; tactic => exact hJ'
                  · have hbig := bv64_ult_false (a := 0x01000000#64)
                      (b := top <<< (1 : BitVec 64)) htooBig
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                      refine W.realloc_ok (s := s0) (ext := AllocMap.insert ext stk rawCap)
                        (F := F) (by simp [AllocMap.insert]) hlenBs hnewSzNe
                        (by fperm hm2) fun np m3 hres => ?_
                      rcases hres with ⟨rfl, hm3⟩ |
                        ⟨newCap, bs', hnp0, hnewLe, _, hfit', hext', hbsLen', hpre', hm3⟩
                      · have hJ' := hJ (top, stk, top, cur, 1#32, st, rawCap, tail) m3
                          ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, hm3, Or.inl rfl⟩
                        clear ih1; sym => fsteps; tactic => exact hJ'
                      · rw [allocMap_insert_erase_self hext] at hext' hm3
                        have hnewLe' : 8 * (2 * top.toNat) ≤ newCap := by
                          change ((top <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
                            newCap at hnewLe; rwa [hnewSz] at hnewLe
                        rw [bytes_u64_realloc_eq hpre' (by rw [List.length_map]; omega) (by
                          change _ ≤ ((top <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat
                          rw [hnewSz, List.length_map]; omega)] at hm3
                        have hJg' := hJg (top <<< (1 : BitVec 64), np, 0#32, newCap,
                            bs'.drop (8 * (st.map Prod.fst).length)) m3
                          ⟨rfl, hnp0, hext', by rw [hncap]; omega, by rw [hncap]; omega,
                           by rw [hncap]; omega, by rw [hncap]; omega,
                           by simp [List.length_drop, hbsLen']; omega, hfit', hm3⟩
                        sym => fsteps; tactic => exact hJg'
                · have htopLt : top.toNat < cap.toNat := by
                    have : top.toNat ≠ cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h)
                    omega
                  have hJg' := hJg (cap, stk, 0#32, rawCap, tail) m2
                    ⟨rfl, hstk0, hext, htopLt, hcapPos, hcapLe, hrawCap, htotLen, hfit,
                      by fperm hm2⟩
                  sym => fsteps; tactic => exact hJg'

/-- Pure target of `lk_name_finish_hyg`: re-attach `origN`'s macro-scope suffix onto `nbN` iff
`origN` has a `_@` delimiter and ends in a `.num` scope, else keep `nbN`. -/
@[expose] def lkHygFinishPure (origN nbN : LkName) : LkName :=
  match lkNameFindMacroAt origN, origN with
  | some _, .num _ _ => nbN.appendCore (lkNameMacroSuffix origN)
  | _, _ => nbN

@[expose] def lkNameFinishHygSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, orig, atNode, nb, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W)
      (_ : LkNameHygOps ops) (s : σ) (ext : AllocMap) (origN nbN : LkName) (F : Mem 64 → Prop),
      W.RealN s origN orig ∧
      (nb = 0#64 ∨ W.RealN s nbN nb) ∧
      (atNode = 0#64 ↔ lkNameFindMacroAt origN = none) ∧
      (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (lkHygFinishPure origN nbN) r)) →
        Q (r, ()) m'

theorem lk_name_finish_hyg_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hReatt : Γ.Has "lk_name_reattach_macro_scopes" lkNameReattachMacroScopesSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkNameFinishHygSpec xs m Q X → Func.wp Γ lk_name_finish_hyg.body xs m Q X := by
  dsimp [lk_name_finish_hyg]
  rintro ⟨rt, orig, atNode, nb, ⟨⟩⟩ m Q X ⟨pool, σ, W, ops, hyg, s0, ext, origN, nbN, F,
    horig, hnb, hatIff, hm, hQ⟩
  unfold Func.wp lk_name_finish_hyg_body
  by_cases hnb0 : nb = 0#64
  · subst hnb0
    have hQ0 := hQ 0#64 s0 m (W.step_refl s0) hm (Or.inl rfl)
    sym => fsteps; tactic => exact hQ0
  · rcases hnb with h0 | hnbR
    · exact absurd h0 hnb0
    · by_cases hat0 : atNode = 0#64
      · subst hat0
        have hfNone : lkNameFindMacroAt origN = none := hatIff.mp rfl
        have hQn := hQ nb s0 m (W.step_refl s0) hm
          (Or.inr ⟨hnb0, by simpa [lkHygFinishPure, hfNone] using hnbR⟩)
        sym => fsteps; tactic => exact hQn
      · have hfSome : ∃ mAt, lkNameFindMacroAt origN = some mAt := by
          cases h : lkNameFindMacroAt origN with
          | none => exact absurd (hatIff.mpr h) hat0
          | some mAt => exact ⟨mAt, rfl⟩
        obtain ⟨mAt, hfSome⟩ := hfSome
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine ops.name_tag_ok horig hm ?_; dsimp only [lkNameTag]
          cases origN with
          | anonymous | str _ _ =>
            have hQn := hQ nb s0 m (W.step_refl s0) hm
              (Or.inr ⟨hnb0, by simpa [lkHygFinishPure, hfSome] using hnbR⟩)
            sym => fsteps; tactic => exact hQn
          | num p k =>
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hReatt
              dsimp only [vals, Arg.val, lkNameReattachMacroScopesSpec]
              refine ⟨pool, σ, W, ops, hyg, s0, ext, nbN, .num p k, F, hnbR, horig, hm,
                fun res s1 m1 hst1 hm1 hres => ?_⟩
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine W.dec_ok (W.valid_of_realN (W.realN_mono hst1 hnbR)) hm1
                fun _ s2 m2 hst2 hm2 => FC.Head.head_wp_ret rfl
                  (hQ res s2 m2 (W.step_trans hst1 hst2) hm2
                    (hres.elim Or.inl fun ⟨hr0, hrR⟩ =>
                      Or.inr ⟨hr0, by
                        simpa [lkHygFinishPure, hfSome] using W.realN_mono hst2 hrR⟩))

/-! ## 5. Macro-Scope-Aware `lk_name_append`, `append_after`, & `append_index_after` -/

@[expose] def lkNameAppendSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W)
      (_ : LkNameHygOps ops) (s : σ) (ext : AllocMap) (na nb : LkName) (F : Mem 64 → Prop),
      W.RealN s na a ∧ W.RealN s nb b ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (na.append nb) r)) → Q (r, ()) m'

theorem lk_name_append_wp (Γ : Env)
    (hHyg : Γ.Has "lk_name_has_macro_scopes" lkNameHasMacroScopesSpec)
    (hFind : Γ.Has "lk_name_find_macro_at" lkNameFindMacroAtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCore : Γ.Has "lk_name_append_core" lkNameAppendCoreSpec)
    (hFin : Γ.Has "lk_name_finish_hyg" lkNameFinishHygSpec) :
    ∀ xs m Q X, lkNameAppendSpec xs m Q X → Func.wp Γ lk_name_append.body xs m Q X := by
  dsimp [lk_name_append]
  rintro ⟨rt, a, b, ⟨⟩⟩ m Q X ⟨pool, σ, W, ops, hyg, s0, ext, na, nb, F, ha, hb, hm, hQ⟩
  unfold Func.wp lk_name_append_body
  apply wp_call_of_spec; apply hHyg; dsimp only [vals, Arg.val, lkNameHasMacroScopesSpec]
  refine ⟨hyg.readOps hm, na, ha, ?_⟩
  apply wp_call_of_spec; apply hHyg; dsimp only [vals, Arg.val, lkNameHasMacroScopesSpec]
  refine ⟨hyg.readOps hm, nb, hb, ?_⟩
  by_cases hha : na.hasMacroScopes = true
  · rw [ite_eq_left hha]
    by_cases hhb : nb.hasMacroScopes = true
    · rw [ite_eq_left hhb]
      have happ : na.append nb = .anonymous := by rw [lkName_append_char]; simp [hha, hhb]
      have hQ1 := hQ 1#64 s0 m (W.step_refl s0) hm
        (Or.inr ⟨by decide, happ ▸ hyg.name_anon_ok s0⟩)
      sym => fsteps; tactic => exact hQ1
    · have hhbf : nb.hasMacroScopes = false := Bool.eq_false_iff.mpr hhb
      rw [ite_eq_right hhb]; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val, lkNameFindMacroAtSpec]
        refine ⟨hyg.readOps hm, na, ha, fun atNode hat => ?_⟩
        refine wp_join_state1 (α := BitVec 64 × LkName) (t := i64) Prod.fst
          (fun s m1 => m = m1 ∧ W.RealN s0 s.2 s.1 ∧
            (atNode = 0#64 ↔ lkNameFindMacroAt na = none) ∧
            (match lkNameFindMacroAt na with
             | none => s.2 = .anonymous
             | some (.str base _) => s.2 = base
             | some _ => False)) ?_ ?_
        · rintro _J ⟨baseP, baseN⟩ _ ⟨rfl, hbaseR, hatIff, hbaseEq⟩
          dsimp only [Blocks.get]
          apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkNameAppendCoreSpec]
          refine ⟨pool, σ, W, ops, s0, ext, baseN, nb, F, hbaseR, hb, hm,
            fun nbP s1 m1 hst1 hm1 hnbRes => ?_⟩
          apply wp_call_of_spec; apply hFin; dsimp only [vals, Arg.val, lkNameFinishHygSpec]
          refine ⟨pool, σ, W, ops, hyg, s1, ext, na, baseN.appendCore nb, F,
            W.realN_mono hst1 ha, hnbRes.imp id And.right, hatIff, hm1,
            fun r s2 m2 hst2 hm2 hr => ?_⟩
          have happEq : na.append nb = lkHygFinishPure na (baseN.appendCore nb) := by
            rw [lkName_append_char, ite_eq_left hha, ite_eq_right hhb, lkName_modifyBase_char]
            simp only [hha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            unfold lkHygFinishPure
            cases hf : lkNameFindMacroAt na with
            | none => rw [hf] at hbaseEq; subst hbaseEq; rfl
            | some mAt =>
              obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
              rw [hf] at hbaseEq; subst hbaseEq; cases na <;> rfl
          exact hQ r s2 m2 (W.step_trans hst1 hst2) hm2
            (hr.imp id fun ⟨h0, hR⟩ => ⟨h0, by rwa [happEq]⟩)
        · intro _ hJ
          cases hf : lkNameFindMacroAt na with
          | none =>
            rw [hf] at hat; subst hat
            have hJ' := hJ (1#64, .anonymous) m
              ⟨rfl, hyg.name_anon_ok s0, by simp [hf], by simp [hf]⟩
            sym => fsteps; tactic => exact hJ'
          | some mAt =>
            rw [hf] at hat; obtain ⟨hat0, hatR⟩ := hat
            obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ops.name_str_pre_ok hatR hm fun baseP hbaseR => ?_
              exact hJ (baseP, base) m
                ⟨rfl, hbaseR, ⟨fun h => absurd h hat0, fun h => by rw [hf] at h; cases h⟩,
                  by simp [hf]⟩
  · have hhaf : na.hasMacroScopes = false := Bool.eq_false_iff.mpr hha
    rw [ite_eq_right hha]
    by_cases hhb : nb.hasMacroScopes = true
    · rw [ite_eq_left hhb]; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val, lkNameFindMacroAtSpec]
        refine ⟨hyg.readOps hm, nb, hb, fun atNode hat => ?_⟩
        refine wp_join_state1 (α := BitVec 64 × LkName) (t := i64) Prod.fst
          (fun s m1 => m = m1 ∧ W.RealN s0 s.2 s.1 ∧
            (atNode = 0#64 ↔ lkNameFindMacroAt nb = none) ∧
            (match lkNameFindMacroAt nb with
             | none => s.2 = .anonymous
             | some (.str base _) => s.2 = base
             | some _ => False)) ?_ ?_
        · rintro _J ⟨baseP, baseN⟩ _ ⟨rfl, hbaseR, hatIff, hbaseEq⟩
          dsimp only [Blocks.get]
          apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkNameAppendCoreSpec]
          refine ⟨pool, σ, W, ops, s0, ext, na, baseN, F, ha, hbaseR, hm,
            fun nbP s1 m1 hst1 hm1 hnbRes => ?_⟩
          apply wp_call_of_spec; apply hFin; dsimp only [vals, Arg.val, lkNameFinishHygSpec]
          refine ⟨pool, σ, W, ops, hyg, s1, ext, nb, na.appendCore baseN, F,
            W.realN_mono hst1 hb, hnbRes.imp id And.right, hatIff, hm1,
            fun r s2 m2 hst2 hm2 hr => ?_⟩
          have happEq : na.append nb = lkHygFinishPure nb (na.appendCore baseN) := by
            rw [lkName_append_char, ite_eq_right hha, ite_eq_left hhb, lkName_modifyBase_char]
            simp only [hhb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            unfold lkHygFinishPure
            cases hf : lkNameFindMacroAt nb with
            | none => rw [hf] at hbaseEq; subst hbaseEq; rfl
            | some mAt =>
              obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
              rw [hf] at hbaseEq; subst hbaseEq; cases nb <;> rfl
          exact hQ r s2 m2 (W.step_trans hst1 hst2) hm2
            (hr.imp id fun ⟨h0, hR⟩ => ⟨h0, by rwa [happEq]⟩)
        · intro _ hJ
          cases hf : lkNameFindMacroAt nb with
          | none =>
            rw [hf] at hat; subst hat
            have hJ' := hJ (1#64, .anonymous) m
              ⟨rfl, hyg.name_anon_ok s0, by simp [hf], by simp [hf]⟩
            sym => fsteps; tactic => exact hJ'
          | some mAt =>
            rw [hf] at hat; obtain ⟨hat0, hatR⟩ := hat
            obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ops.name_str_pre_ok hatR hm fun baseP hbaseR => ?_
              exact hJ (baseP, base) m
                ⟨rfl, hbaseR, ⟨fun h => absurd h hat0, fun h => by rw [hf] at h; cases h⟩,
                  by simp [hf]⟩
    · rw [ite_eq_right hhb]
      have happEq : na.append nb = na.appendCore nb := by
        rw [lkName_append_char, ite_eq_right hha, ite_eq_right hhb]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkNameAppendCoreSpec]
        exact ⟨pool, σ, W, ops, s0, ext, na, nb, F, ha, hb, hm,
          fun r s1 m1 hst1 hm1 hr => hQ r s1 m1 hst1 hm1
            (hr.imp id fun ⟨h0, hR⟩ => ⟨h0, by rwa [happEq]⟩)⟩

@[expose] def lkNameAppendAfterSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, suf, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W)
      (_ : LkNameHygOps ops) (s : σ) (ext : AllocMap) (nm : LkName) (bs : List UInt8)
      (F : Mem 64 → Prop),
      W.RealN s nm n ∧ ops.RealS s bs suf ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (nm.appendAfter bs) r)) → Q (r, ()) m'

theorem lk_name_append_after_wp (Γ : Env)
    (hHyg : Γ.Has "lk_name_has_macro_scopes" lkNameHasMacroScopesSpec)
    (hFind : Γ.Has "lk_name_find_macro_at" lkNameFindMacroAtSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCore : Γ.Has "lk_name_append_after_core" lkNameAppendAfterCoreSpec)
    (hFin : Γ.Has "lk_name_finish_hyg" lkNameFinishHygSpec) :
    ∀ xs m Q X, lkNameAppendAfterSpec xs m Q X → Func.wp Γ lk_name_append_after.body xs m Q X := by
  dsimp [lk_name_append_after]
  rintro ⟨rt, n, suf, ⟨⟩⟩ m Q X ⟨pool, σ, W, ops, hyg, s0, ext, nm, bs, F, hnm, hbs, hm, hQ⟩
  unfold Func.wp lk_name_append_after_body
  apply wp_call_of_spec; apply hHyg; dsimp only [vals, Arg.val, lkNameHasMacroScopesSpec]
  refine ⟨hyg.readOps hm, nm, hnm, ?_⟩
  by_cases hh : nm.hasMacroScopes = true
  · rw [ite_eq_left hh]; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val, lkNameFindMacroAtSpec]
      refine ⟨hyg.readOps hm, nm, hnm, fun atNode hat => ?_⟩
      refine wp_join_state1 (α := BitVec 64 × LkName) (t := i64) Prod.fst
        (fun s m1 => m = m1 ∧ W.RealN s0 s.2 s.1 ∧
          (atNode = 0#64 ↔ lkNameFindMacroAt nm = none) ∧
          (match lkNameFindMacroAt nm with
           | none => s.2 = .anonymous
           | some (.str base _) => s.2 = base
           | some _ => False)) ?_ ?_
      · rintro _J ⟨baseP, baseN⟩ _ ⟨rfl, hbaseR, hatIff, hbaseEq⟩
        dsimp only [Blocks.get]
        apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkNameAppendAfterCoreSpec]
        refine ⟨pool, σ, W, ops, s0, ext, baseN, bs, F, hbaseR, hbs, hm,
          fun nbP s1 m1 hst1 hm1 hnbRes => ?_⟩
        apply wp_call_of_spec; apply hFin; dsimp only [vals, Arg.val, lkNameFinishHygSpec]
        refine ⟨pool, σ, W, ops, hyg, s1, ext, nm, baseN.appendAfterCore bs, F,
          W.realN_mono hst1 hnm, hnbRes.imp id And.right, hatIff, hm1,
          fun r s2 m2 hst2 hm2 hr => ?_⟩
        have happEq : nm.appendAfter bs = lkHygFinishPure nm (baseN.appendAfterCore bs) := by
          unfold LkName.appendAfter; rw [lkName_modifyBase_char]
          simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold lkHygFinishPure
          cases hf : lkNameFindMacroAt nm with
          | none => rw [hf] at hbaseEq; subst hbaseEq; rfl
          | some mAt =>
            obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
            rw [hf] at hbaseEq; subst hbaseEq; cases nm <;> rfl
        exact hQ r s2 m2 (W.step_trans hst1 hst2) hm2
          (hr.imp id fun ⟨h0, hR⟩ => ⟨h0, by rwa [happEq]⟩)
      · intro _ hJ
        cases hf : lkNameFindMacroAt nm with
        | none =>
          rw [hf] at hat; subst hat
          have hJ' := hJ (1#64, .anonymous) m
            ⟨rfl, hyg.name_anon_ok s0, by simp [hf], by simp [hf]⟩
          sym => fsteps; tactic => exact hJ'
        | some mAt =>
          rw [hf] at hat; obtain ⟨hat0, hatR⟩ := hat
          obtain ⟨base, rfl⟩ := lkNameFindMacroAt_some_str hf
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ops.name_str_pre_ok hatR hm fun baseP hbaseR => ?_
            exact hJ (baseP, base) m
              ⟨rfl, hbaseR, ⟨fun h => absurd h hat0, fun h => by rw [hf] at h; cases h⟩,
                by simp [hf]⟩
  · have hhf : nm.hasMacroScopes = false := Bool.eq_false_iff.mpr hh
    rw [ite_eq_right hh]
    have happEq : nm.appendAfter bs = nm.appendAfterCore bs := by
      unfold LkName.appendAfter LkName.modifyBase; simp [hhf]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkNameAppendAfterCoreSpec]
      exact ⟨pool, σ, W, ops, s0, ext, nm, bs, F, hnm, hbs, hm,
        fun r s1 m1 hst1 hm1 hr => hQ r s1 m1 hst1 hm1 (happEq ▸ hr)⟩

@[expose] def lkNameAppendIndexAfterSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, idx, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W)
      (_ : LkNameHygOps ops) (s : σ) (ext : AllocMap) (nm : LkName) (F : Mem 64 → Prop),
      W.RealN s nm n ∧ (W.Inv s ext ⋆ F) m ∧ ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧
          W.RealN s' (nm.appendAfter ((95 : UInt8) :: lkNatDecBytes idx.toNat)) r)) → Q (r, ()) m'

theorem lk_name_append_index_after_wp (Γ : Env)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAppAfter : Γ.Has "lk_name_append_after" lkNameAppendAfterSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkNameAppendIndexAfterSpec xs m Q X →
      Func.wp Γ lk_name_append_index_after.body xs m Q X := by
  dsimp [lk_name_append_index_after]
  rintro ⟨rt, n, idx, ⟨⟩⟩ m Q X ⟨pool, σ, W, ops, hyg, s0, ext, nm, F, hnm, hm, hQ⟩
  unfold Func.wp lk_name_append_index_after_body
  let dNat := (lkNatDecBytes idx.toNat).length
  have hdPos := lkNatDecBytes_pos idx.toNat; have hdLe := lkNatDecBytes_le20 idx.isLt
  have hdiv0 : (idx / 10#64).toNat = idx.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
      (fun s => (s.2.toNat = 0 → s.1.toNat = dNat) ∧
        (0 < s.2.toNat → s.1.toNat + (lkNatDecBytes s.2.toNat).length = dNat)) (fun _ => Eq m) emp
      (fun _ hL1 => hL1 (1#64, idx / 10#64) m
        ⟨fun h0 => by
           rw [hdiv0] at h0; dsimp [dNat]; unfold lkNatDecBytes
           rw [ite_eq_left (by omega : idx.toNat < 10)]; rfl,
         fun hp => by
           rw [hdiv0] at hp ⊢; have := lkNatDecBytes_div10 hp; dsimp [dNat]; change 1 + _ = _
           omega⟩ (by rw [sep_emp]))
      fun _ ⟨d, t⟩ m1 ⟨ht0, htp⟩ hm1 ih1 => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ht0 htp ⊢
    by_cases htpos : 0 < t.toNat
    · have hult := bv64_ult_true (a := 0#64) (b := t) htpos
      have hdt := htp htpos; have hd1 : (d + 1#64).toNat = d.toNat + 1 := bv64_add1_toNat (by omega)
      have htdiv : (t / 10#64).toNat = t.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
      have hih := ih1 (d + 1#64, t / 10#64) m (by dsimp only; rw [htdiv]; omega)
        ⟨fun h0 => by
           rw [htdiv] at h0; have hlen1 : (lkNatDecBytes t.toNat).length = 1 := by
             unfold lkNatDecBytes; rw [ite_eq_left (by omega)]; rfl
           rw [hd1]; omega,
         fun hp => by rw [htdiv] at hp ⊢; have := lkNatDecBytes_div10 hp; rw [hd1]; omega⟩
        (by rw [sep_emp])
      clear ih1; sym => fsteps
    · have hult := bv64_ult_false (a := 0#64) (b := t) htpos
      have hdEq : d = BitVec.ofNat 64 dNat := BitVec.eq_of_toNat_eq
        (by rw [bv64_ofNat_toNat_of_lt (by omega), ht0 (by omega)])
      clear ih1; subst hdEq
      have hdTn := bv64_ofNat_toNat_of_lt (k := dNat) (by omega)
      have hszTn : (BitVec.ofNat 64 dNat + (2 : BitVec 64)).toNat = dNat + 2 := by
        rw [bv64_add_toNat (by rw [hdTn]; change _ + 2 < _; omega), hdTn]; rfl
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val]
        refine ops.alloc_string_ok (by rw [hszTn]; omega) (by rw [hszTn]; omega) hm
          fun suf m1 hres => ?_
        rcases hres with ⟨rfl, hm1⟩ | ⟨_, Staged, hm1, hCommit⟩
        · have hQ0 := hQ 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl)
          sym => fsteps; tactic => exact hQ0
        · rw [hszTn, show dNat + 2 - 1 = dNat + 1 by omega] at hm1
          obtain ⟨_, hm1'⟩ := region_byte_split (by omega) (by omega)
            (by fperm hm1 : (region (suf + 32#64) (dNat + 1) ⋆ (Staged ⋆ F)) m1)
          rw [show dNat + 1 - 1 = dNat by omega, show suf + 32#64 + 1#64 = suf + 33#64 by bv_omega]
            at hm1'
          sym => fsteps_nogrp; ftactic =>
            rename_i _ _ m2 _ _ _ _ hm2
            let Fdig : Mem 64 → Prop := cell (t := i8) (suf + 32#64) 95#8 ⋆ Staged ⋆ F
            have hm2_d : (region (suf + 33#64) dNat ⋆ Fdig) m2 := by dsimp only [Fdig]; fperm hm2
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List UInt8)
              (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
              (fun s => s.2.1.toNat ≤ dNat ∧ s.2.2.length = dNat - s.2.1.toNat ∧
                lkNatDecSuffix s.1.toNat s.2.1.toNat ++ s.2.2 = lkNatDecBytes idx.toNat)
              (fun s => region (suf + 33#64) s.2.1.toNat ⋆ bytes (suf + 33#64 + s.2.1) s.2.2) Fdig
              (fun _ hL2 => hL2 (idx, BitVec.ofNat 64 dNat, []) m2
                ⟨by rw [hdTn]; exact Nat.le_refl _, by rw [hdTn]; simp,
                  by rw [hdTn]; simp [dNat, lkNatDecSuffix_eq_bytes]⟩
                (by rw [hdTn, bytes_nil, sep_emp]; exact hm2_d))
              fun _ ⟨v, pos, written⟩ m3 ⟨hposLe, hwLen, hsufEq⟩ hm3 ih2 => ?_
            dsimp only [Blocks.get] at hposLe hwLen hsufEq hm3 ⊢
            by_cases hposP : 0 < pos.toNat
            · have hultP := bv64_ult_true (a := 0#64) (b := pos) hposP
              have hposSub : (pos - 1#64).toNat = pos.toNat - 1 :=
                bv64_sub_toNat (by change 1 ≤ _; omega)
              have hvdiv : (v / 10#64).toNat = v.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
              obtain ⟨bOld, hm3'⟩ := region_byte_split_last hposP (by omega)
                (by fperm hm3 : (region (suf + 33#64) pos.toNat ⋆
                  (bytes (suf + 33#64 + pos) written ⋆ Fdig)) m3)
              have haddr : suf + 32#64 + pos = suf + 33#64 + BitVec.ofNat 64 (pos.toNat - 1) := by
                rw [show BitVec.ofNat 64 (pos.toNat - 1) = pos - 1#64 from BitVec.eq_of_toNat_eq
                  (by rw [bv64_ofNat_toNat_of_lt (by omega), hposSub])]; bv_omega
              have hcellM : (cell (t := i8) (suf + 32#64 + pos) bOld ⋆
                  (region (suf + 33#64) (pos.toNat - 1) ⋆
                   bytes (suf + 33#64 + pos) written ⋆ Fdig)) m3 := by rw [haddr]; fperm hm3'
              let dig : UInt8 := UInt8.ofNat (48 + v.toNat % 10)
              apply FC.Head.head_wp_cmp_ugt rfl rfl
              refine ⟨fun _ => ?_, fun hf => absurd (hultP.symm.trans hf) (by decide)⟩
              apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_urem rfl rfl (by decide)
              apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_trunc rfl (by decide)
              apply FC.Head.head_wp_store rfl rfl
                (store_cell (t := i8) ((48#64 + v % 10#64).setWidth 8) (by decide) hcellM)
              intro m4 hm4
              apply FC.Head.head_wp_udiv rfl rfl (by decide); apply FC.Head.head_wp_sub rfl rfl
              refine ih2 (v / 10#64, pos - 1#64, dig :: written) m4
                (by dsimp only; rw [hposSub]; omega)
                ⟨by rw [hposSub]; omega, by simp [hwLen, hposSub]; omega, ?_⟩ ?_
              · rw [hvdiv, hposSub]
                rw [show pos.toNat = (pos.toNat - 1) + 1 by omega] at hsufEq
                simpa [lkNatDecSuffix, dig, List.append_assoc] using hsufEq
              · dsimp only; rw [bv64_digit_trunc] at hm4; rw [hposSub]
                rw [show suf + 33#64 + (pos - 1#64) = suf + 32#64 + pos by bv_omega,
                  ← byte_step_prepend (by omega),
                  show suf + 32#64 + pos + 1#64 = suf + 33#64 + pos by bv_omega]; fperm hm4
            · have hultP := bv64_ult_false (a := 0#64) (b := pos) hposP
              have hpos0 : pos.toNat = 0 := by omega
              rcases (BitVec.eq_of_toNat_eq hpos0 : pos = 0#64) with rfl
              rcases (by rw [hpos0] at hsufEq; simpa [lkNatDecSuffix] using hsufEq :
                written = lkNatDecBytes idx.toNat) with rfl
              clear ih2
              rw [show (0#64 : BitVec 64).toNat = 0 from rfl, region_zero, BitVec.add_zero,
                emp_sep] at hm3
              have hfullBytes : (bytes (suf + 32#64) ((95 : UInt8) :: lkNatDecBytes idx.toNat) ⋆
                  Staged ⋆ F) m3 := by
                rw [← byte_step_prepend (b := 95) (by omega),
                  show suf + 32#64 + 1#64 = suf + 33#64 by bv_omega]
                dsimp only [Fdig] at hm3; fperm hm3
              obtain ⟨s1, hst1, hsufR, hm3'⟩ :=
                hCommit ((95 : UInt8) :: lkNatDecBytes idx.toNat) m3
                  (by rw [hszTn]; simp [dNat]) hfullBytes
              apply FC.Head.head_wp_cmp_ugt rfl rfl
              refine ⟨fun ht => absurd (ht.symm.trans hultP) (by decide), fun _ => ?_⟩
              apply wp_call_of_spec; apply hAppAfter
              dsimp only [vals, Arg.val, lkNameAppendAfterSpec]
              refine ⟨pool, σ, W, ops, hyg, s1, ext, nm, (95 : UInt8) :: lkNatDecBytes idx.toNat, F,
                W.realN_mono hst1 hnm, hsufR, hm3', fun r s2 m4 hst2 hm4 hr => ?_⟩
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine W.dec_ok (ops.valid_of_realS (ops.realS_mono hst2 hsufR)) hm4
                fun _ s3 m5 hst3 hm5 => FC.Head.head_wp_ret rfl
                  (hQ r s3 m5 (W.step_trans (W.step_trans hst1 hst2) hst3) hm5
                    (hr.elim Or.inl fun ⟨h0, hN⟩ => Or.inr ⟨h0, W.realN_mono hst3 hN⟩))

/-! ## 6. `lk_name_replace_prefix` (`lkNameReplacePrefixSpec`, `lk_name_replace_prefix_wp`) -/

@[expose] def lkNameReplacePrefixSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, n, pfx, newPfx, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W) (_ : LkNameHygOps ops)
      (s : σ) (ext : AllocMap) (nm qn newN : LkName) (F : Mem 64 → Prop),
      W.RealN s nm n ∧ W.RealN s qn pfx ∧ W.RealN s newN newPfx ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (nm.replacePrefix qn newN) r)) → Q (r, ()) m'

theorem lk_name_replace_prefix_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec)
    (hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumSpec) :
    ∀ xs m Q X, lkNameReplacePrefixSpec xs m Q X →
      Func.wp Γ lk_name_replace_prefix.body xs m Q X := by
  dsimp [lk_name_replace_prefix]
  rintro ⟨rt, pool, n, pfx, newPfx, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hyg, s0, ext, nm, qn, newN, F, hn, hq, hnew, hm0, hQ0⟩
  unfold Func.wp lk_name_replace_prefix_body
  let target := nm.replacePrefix qn newN
  apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
  refine hyg.name_eq_ok hn hq hm0 ?_
  by_cases heq0 : (nm == qn) = true
  · rw [ite_eq_left heq0]
    have htar : target = newN := by dsimp [target]; unfold LkName.replacePrefix; simp [heq0]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine W.inc_ok (W.valid_of_realN hnew) hm0 fun s1 m1 hst1 hm1 => ?_
      have hnew1 := W.realN_mono hst1 hnew
      have hQ1 := hQ0 newPfx s1 m1 hst1 hm1
        (Or.inr ⟨ops.name_ne_zero hnew1,
          by change W.RealN s1 target newPfx; rw [htar]; exact hnew1⟩)
      sym => fsteps; tactic => exact hQ1
  · rw [ite_eq_right heq0]
    by_cases hn1 : n = 1#64
    · rcases (ops.name_anon_iff hn).1.mp hn1 with rfl; subst hn1
      have htar : target = .anonymous := by dsimp [target]; unfold LkName.replacePrefix; simp [heq0]
      have hQ1 := hQ0 1#64 s0 m0 (W.step_refl s0) hm0
        (Or.inr ⟨by decide,
          by change W.RealN s0 target 1#64; rw [htar]; exact hyg.name_anon_ok s0⟩)
      sym => fsteps; tactic => exact hQ1
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine W.malloc_ok hm0 fun raw m1 hres => ?_
        rcases hres with ⟨rfl, hm1⟩ | ⟨ac1, hraw0, hac1, _, hfit1, hext1, hm1⟩
        · have hQ1 := hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl)
          sym => fsteps; tactic => exact hQ1
        · have hcap1_le : 128 ≤ ac1 := by
            simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide] using hac1
          obtain ⟨bs1, hbs1L, hm1r⟩ := region_sep_unpack (by fperm hm1 :
            (region raw ac1 ⋆ (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆ F)) m1)
          have hm1' : (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆
              bytes raw (bytes64 [] ++ bs1) ⋆ F) m1 := by fperm hm1r
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i64, i64, i64, i64, i32, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
                List (BitVec 64 × LkName) × Nat × List UInt8)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
              (fun s m2 => let (_, stk, top, _, found, oom, st, rawCap, tail) := s
                stk ≠ 0#64 ∧ ext stk = none ∧ st.length = top.toNat ∧ top.toNat < 2 ^ 61 ∧
                8 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
                (W.Inv s0 (AllocMap.insert ext stk rawCap) ⋆
                  bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m2 ∧
                (oom = 1#32 ∨
                  (oom = 0#32 ∧ found = 0#32 ∧ target = nm) ∨
                  (oom = 0#32 ∧ found = 1#32 ∧
                    (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1) ∧
                    lkNameFoldRev newN st = target))) ?_ ?_
            · rintro _J ⟨_, stk, top0, _, found, oom, st0, rawCap, tail0⟩ m2
                ⟨hstk0, hext, hstlen0, htopLt0, htotLen0, hfit0, hm2, hstate⟩
              dsimp only [Blocks.get]
              rcases hstate with rfl | ⟨rfl, rfl, htarNm⟩ | ⟨rfl, rfl, hstMem0, hfold0⟩
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                  refine lkWorldStackFreeSpec W (s := s0) (F := F) hstk0 hext
                    (by rw [List.length_append, bytes64_length, List.length_map]; omega) hm2
                    fun m3 hm3 => ?_
                  have hQ3 := hQ0 0#64 s0 m3 (W.step_refl s0) hm3 (Or.inl rfl)
                  sym => fsteps; tactic => exact hQ3
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                  refine lkWorldStackFreeSpec W (s := s0) (F := F) hstk0 hext
                    (by rw [List.length_append, bytes64_length, List.length_map]; omega) hm2
                    fun m3 hm3 => ?_
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine W.inc_ok (W.valid_of_realN hn) hm3 fun s1 m4 hst1 hm4 => ?_
                  have hn1' := W.realN_mono hst1 hn
                  have hQ4 := hQ0 n s1 m4 hst1 hm4
                    (Or.inr ⟨ops.name_ne_zero hn1',
                      by change W.RealN s1 target n; rw [htarNm]; exact hn1'⟩)
                  sym => fsteps; tactic => exact hQ4
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine W.inc_ok (F := bytes stk (bytes64 (st0.map Prod.fst) ++ tail0) ⋆ F)
                    (W.valid_of_realN hnew) (by fperm hm2) fun s1 m3 hst1 hm3 => ?_
                  refine wp_while_record (ts := [i64, i64])
                    (α := BitVec 64 × BitVec 64 × σ × LkName × List (BitVec 64 × LkName) ×
                      List UInt8) (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                    (fun s => let (top, acc, sw, accN, st, tail) := s
                      W.Step s0 sw ∧ st.length = top.toNat ∧ top.toNat < 2 ^ 61 ∧
                      8 * st.length + tail.length = rawCap ∧ W.RealN sw accN acc ∧
                      (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN sw e.2 e.1) ∧
                      lkNameFoldRev accN st = target)
                    (fun s => let (_, _, sw, _, st, tail) := s
                      W.Inv sw (AllocMap.insert ext stk rawCap) ⋆
                        bytes stk (bytes64 (st.map Prod.fst) ++ tail)) F
                    (fun _ hL2 => hL2 (top0, newPfx, s1, newN, st0, tail0) m3
                      ⟨hst1, hstlen0, htopLt0, htotLen0, W.realN_mono hst1 hnew,
                        fun e he => ⟨(hstMem0 e he).1, W.realN_mono hst1 (hstMem0 e he).2⟩, hfold0⟩
                      (by fperm hm3))
                    fun _L2 ⟨top, acc, sw, accN, st, tail⟩ m4
                      ⟨hsw, hstlen, htopLt, htotLen, haccR, hstMem, hfold⟩ hm4 ih2 => ?_
                  dsimp only [Blocks.get] at hsw hstlen htopLt htotLen haccR hstMem hfold hm4 ⊢
                  by_cases htopPos : 0 < top.toNat
                  · have hult := bv64_ult_true (a := 0#64) (b := top) htopPos
                    obtain ⟨stInit, nodeP, nodeN, hstEq, htopSub, hld, htailLen', hlenBs',
                      hpopMem⟩ := lkWorldStackPopPrep W (s := sw) (F := F) htopPos hstlen htopLt
                        htotLen hfit0 (by fperm hm4)
                    subst hstEq
                    have ⟨hnodeNe, hnodeR⟩ := hstMem (nodeP, nodeN) (by simp)
                    let Fpop : Mem 64 → Prop := bytes stk
                      (bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 nodeP.toInt ++ tail)) ⋆ F
                    let nextN : LkName := match nodeN with
                      | .str _ sN => .str accN sN | .num _ kN => .num accN kN | .anonymous => accN
                    have hfold' : lkNameFoldRev nextN stInit = target := by
                      cases nodeN with
                      | anonymous => exact absurd rfl hnodeNe
                      | str _ _ => simpa [nextN, lkNameFoldRev_append_str] using hfold
                      | num _ _ => simpa [nextN, lkNameFoldRev_append_num] using hfold
                    apply FC.Head.head_wp_cmp_ugt rfl rfl
                    refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                    apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_mul rfl rfl
                    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_load rfl hld
                    let Pnxt : BitVec 64 → Mem 64 → Prop := fun nxt m6 =>
                      ∃ s3, W.Step sw s3 ∧ (W.Inv s3 (AllocMap.insert ext stk rawCap) ⋆ Fpop) m6 ∧
                        (nxt = 0#64 ∨ (nxt ≠ 0#64 ∧ W.RealN s3 nextN nxt))
                    have hJnCont : ∀ (_ : Cont [i64]) nxt m6, Pnxt nxt m6 →
                        wp Γ Q X (Expr.let_ (mkCmp CmpOp.eq i64 (Arg.var nxt) (Arg.imm 0)) fun p =>
                          Expr.jnz (Arg.var p.fst)
                            (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                              (Arg.var rt, Arg.var stk, ()) fun _ =>
                                Expr.ret (rs := [i64]) (Arg.imm 0, ()))
                            (Expr.jump _L2 (Arg.var (top - 1#64), Arg.var nxt, ()))) m6 := by
                      rintro _ nxt m6 ⟨s3, hst3, hm6, hnxt⟩; have h03 := W.step_trans hsw hst3
                      apply FC.Head.head_wp_cmp_eq rfl rfl
                      rcases hnxt with rfl | ⟨hnxt0, hnxtR⟩
                      · refine ⟨fun _ => ?_, fun h => by simp [Arg.val] at h⟩
                        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                        refine lkWorldStackFreeSpec W (s := s3) (F := F) hstk0 hext hlenBs'
                          (by dsimp only [Fpop] at hm6; fperm hm6) fun m7 hm7 =>
                          FC.Head.head_wp_ret rfl (hQ0 0#64 s3 m7 h03 hm7 (Or.inl rfl))
                      · refine ⟨fun h => by simp [Arg.val] at h; exact absurd h hnxt0, fun _ => ?_⟩
                        exact ih2 (top - 1#64, nxt, s3, nextN, stInit,
                            Int.toBytes 8 nodeP.toInt ++ tail) m6
                          (by dsimp only; rw [htopSub]; simp at hstlen; omega)
                          ⟨h03, htopSub.symm, by rw [htopSub]; omega, htailLen', hnxtR,
                            fun e he => ⟨(hstMem e (List.mem_append_left _ he)).1,
                              W.realN_mono hst3 (hstMem e (List.mem_append_left _ he)).2⟩,
                            hfold'⟩ (by dsimp only [Fpop] at hm6; fperm hm6)
                    cases nodeN with
                    | anonymous => exact absurd rfl hnodeNe
                    | str _ _ =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ops.name_str_val_ok (F := Fpop) hnodeR hpopMem fun _ hpartR => ?_
                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                      refine W.inc_ok (F := Fpop) (ops.valid_of_realS hpartR) hpopMem
                        fun s2 m5 hst2 hm5 =>
                        wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v) Pnxt hJnCont
                          fun _ hJn => by
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine ops.name_tag_ok (F := Fpop) (W.realN_mono hst2 hnodeR) hm5 ?_
                            dsimp only [lkNameTag]; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
                              exact ops.name_mk_str_ok (F := Fpop) (W.realN_mono hst2 haccR)
                                (ops.realS_mono hst2 hpartR) hm5 fun nxt s3 m6 hst3 hm6 hr =>
                                hJn nxt m6 ⟨s3, W.step_trans hst2 hst3, hm6, hr⟩
                    | num _ _ =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ops.name_num_val_ok (F := Fpop) hnodeR hpopMem fun _ hpartR => ?_
                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                      refine W.inc_ok (F := Fpop) (ops.valid_of_realNat hpartR) hpopMem
                        fun s2 m5 hst2 hm5 =>
                        wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v) Pnxt hJnCont
                          fun _ hJn => by
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine ops.name_tag_ok (F := Fpop) (W.realN_mono hst2 hnodeR) hm5 ?_
                            dsimp only [lkNameTag]; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                              exact ops.name_mk_num_ok (F := Fpop) (W.realN_mono hst2 haccR)
                                (ops.realNat_mono hst2 hpartR) hm5 fun nxt s3 m6 hst3 hm6 hr =>
                                hJn nxt m6 ⟨s3, W.step_trans hst2 hst3, hm6, hr⟩
                  · have hult := bv64_ult_false (a := 0#64) (b := top) htopPos
                    rcases (List.eq_nil_of_length_eq_zero (by omega) : st = []) with rfl
                    rcases (by simpa [lkNameFoldRev] using hfold : accN = target) with rfl
                    clear ih2; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                      refine lkWorldStackFreeSpec W (s := sw) (F := F) hstk0 hext
                        (by simpa using htotLen) (by fperm hm4) fun m5 hm5 => ?_
                      have hQ5 := hQ0 acc sw m5 hsw hm5 (Or.inr ⟨ops.name_ne_zero haccR, haccR⟩)
                      sym => fsteps; tactic => exact hQ5
            · intro _ hJ
              refine wp_while_record (ts := [i64, i64, i64, i64])
                (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                  LkName × List (BitVec 64 × LkName) × Nat × List UInt8)
                (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
                (fun s => lkNameDepth s.2.2.2.2.1)
                (fun s => let (cap, stk, top, cur, cn, st, rawCap, tail) := s
                  stk ≠ 0#64 ∧ ext stk = none ∧ st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧
                  0 < cap.toNat ∧ cap.toNat ≤ 0x02000000 ∧ 8 * cap.toNat ≤ rawCap ∧
                  8 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
                  W.RealN s0 cn cur ∧ (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1) ∧
                  lkNameFoldRev (cn.replacePrefix qn newN) st = target ∧
                  lkNameFoldRev cn st = nm)
                (fun s => let (_, stk, _, _, _, st, rawCap, tail) := s
                  W.Inv s0 (AllocMap.insert ext stk rawCap) ⋆
                    bytes stk (bytes64 (st.map Prod.fst) ++ tail)) F
                (fun _ hL1 => hL1 (16#64, raw, 0#64, n, nm, [], ac1, bs1) m1
                  ⟨hraw0, hext1, rfl, by decide, by decide, by decide, hcap1_le,
                    by simp [hbs1L], hfit1, hn, fun _ h => by simp at h, rfl, rfl⟩ (by fperm hm1'))
                fun _L1 ⟨cap, stk, top, cur, cn, st, rawCap, tail⟩ m2
                  ⟨hstk0, hext, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen, hfit, hcn,
                   hstMem, hfold, horigF⟩ hm2 ih1 => ?_
              dsimp only [Blocks.get] at hm2 ⊢
              have hlenBs : (bytes64 (st.map Prod.fst) ++ tail).length = rawCap := by
                rw [List.length_append, bytes64_length, List.length_map]; omega
              apply FC.Head.head_wp_cmp_ne rfl rfl
              refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
              refine hyg.name_eq_ok (F := bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F)
                hcn hq (by fperm hm2) ?_
              by_cases heqc : (cn == qn) = true
              · rw [ite_eq_left heqc]
                have hfl : lkNameFoldRev newN st = target := by
                  have hrep : cn.replacePrefix qn newN = newN := by
                    unfold LkName.replacePrefix; rw [ite_eq_left heqc]
                  rwa [hrep] at hfold
                have hJ' := hJ (cap, stk, top, cur, 1#32, 0#32, st, rawCap, tail) m2
                  ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2,
                    Or.inr (Or.inr ⟨rfl, rfl, hstMem, hfl⟩)⟩
                clear ih1; sym => fsteps; tactic => exact hJ'
              · rw [ite_eq_right heqc]
                by_cases hcur1 : cur = 1#64
                · rcases (ops.name_anon_iff hcn).1.mp hcur1 with rfl; subst hcur1
                  have htarNm : target = nm := by
                    rw [← hfold, ← horigF]; unfold LkName.replacePrefix; simp [heqc]
                  have hJ' := hJ (cap, stk, top, 1#64, 0#32, 0#32, st, rawCap, tail) m2
                    ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2,
                      Or.inr (Or.inl ⟨rfl, rfl, htarNm⟩)⟩
                  clear ih1; sym => fsteps; tactic => exact hJ'
                · have hcnNe : cn ≠ .anonymous := fun h => hcur1 ((ops.name_anon_iff hcn).1.mpr h)
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state (ts := [i64, i64, i32])
                      (α := BitVec 64 × BitVec 64 × BitVec 32 × Nat × List UInt8)
                      (fun s => (s.1, s.2.1, s.2.2.1, ()))
                      (fun s m3 => let (cap', stk', _, rawCap', tail') := s
                        stk' ≠ 0#64 ∧ ext stk' = none ∧ top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
                        cap'.toNat ≤ 0x02000000 ∧ 8 * cap'.toNat ≤ rawCap' ∧
                        8 * st.length + tail'.length = rawCap' ∧ stk'.toNat + rawCap' < 2 ^ 64 ∧
                        (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                          bytes stk' (bytes64 (st.map Prod.fst) ++ tail') ⋆ F) m3) ?_ ?_
                    · rintro _Jg ⟨cap', stk', _, rawCap', tail'⟩ m3
                        ⟨hstk0', hext', htopLt', hcapPos', hcapLe', hrawCap', htotLen', hfit', hm3⟩
                      dsimp only [Blocks.get]
                      obtain ⟨_, hm3_sp⟩ := bytes_u64_push_split (stk := stk')
                        (xs := st.map Prod.fst) (tail := tail')
                        (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                        (by omega) (by rw [List.length_map]; omega) (by fperm hm3)
                      have haddr : stk' + (top * (8 : BitVec 64)) =
                          stk' + BitVec.ofNat 64 (8 * (st.map Prod.fst).length) := by
                        rw [bv64_mul8_eq top (by omega), ← hstlen, List.length_map]
                      apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
                      apply FC.Head.head_wp_store rfl rfl (store_cell64 cur (haddr ▸ hm3_sp))
                      intro m4 hm4
                      have hm4' : (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                          (bytes stk' (bytes64 ((st ++ [(cur, cn)]).map Prod.fst) ++
                            tail'.drop 8) ⋆ F)) m4 := by
                        dsimp only [Arg.val] at hm4; rw [haddr] at hm4
                        have h1 := bytes_u64_push_merge (stk := stk') (x := cur)
                          (xs := st.map Prod.fst) (tail' := tail'.drop 8)
                          (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                          (by rw [List.length_map, List.length_drop]; omega) hm4
                        simpa [List.map_append] using (by fperm h1 :
                          (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                            (bytes stk' (bytes64 (st.map Prod.fst ++ [cur]) ++
                              tail'.drop 8) ⋆ F)) m4)
                      have htop1 : (top + 1#64).toNat = top.toNat + 1 := bv64_add1_toNat (by omega)
                      have hstMem' : ∀ e ∈ st ++ [(cur, cn)],
                          e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1 := by
                        intro e he; rcases List.mem_append.mp he with h1 | h2
                        · exact hstMem e h1
                        · simp at h2; subst h2; exact ⟨hcnNe, hcn⟩
                      have htot' : 8 * (st ++ [(cur, cn)]).length + (tail'.drop 8).length =
                          rawCap' := by simp [List.length_drop]; omega
                      apply FC.Head.head_wp_add rfl rfl
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      cases cn with
                      | anonymous => exact absurd rfl hcnNe
                      | str pre s =>
                        refine ops.name_str_pre_ok hcn hm4' fun pp hpp => ?_
                        exact ih1 (cap', stk', top + 1#64, pp, pre, st ++ [(cur, .str pre s)],
                            rawCap', tail'.drop 8) m4 (by simp [lkNameDepth])
                          ⟨hstk0', hext', by simp [htop1, hstlen], by rw [htop1]; omega,
                           hcapPos', hcapLe', hrawCap', htot', hfit', hpp, hstMem',
                           by rw [lkNameFoldRev_append_str]
                              simpa [LkName.replacePrefix, heqc] using hfold,
                           by rw [lkNameFoldRev_append_str]; exact horigF⟩ (by fperm hm4')
                      | num pre k =>
                        refine ops.name_num_pre_ok hcn hm4' fun pp hpp => ?_
                        exact ih1 (cap', stk', top + 1#64, pp, pre, st ++ [(cur, .num pre k)],
                            rawCap', tail'.drop 8) m4 (by simp [lkNameDepth])
                          ⟨hstk0', hext', by simp [htop1, hstlen], by rw [htop1]; omega,
                           hcapPos', hcapLe', hrawCap', htot', hfit', hpp, hstMem',
                           by rw [lkNameFoldRev_append_num]
                              simpa [LkName.replacePrefix, heqc] using hfold,
                           by rw [lkNameFoldRev_append_num]; exact horigF⟩ (by fperm hm4')
                    · intro _ hJg
                      by_cases hfull : top = cap
                      · subst hfull
                        obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                          lkStackReallocArith hcapPos hcapLe
                        by_cases htooBig : 0x01000000 < (top <<< (1 : BitVec 64)).toNat
                        · have hbig := bv64_ult_true (a := 0x01000000#64)
                            (b := top <<< (1 : BitVec 64)) htooBig
                          have hJ' := hJ (top, stk, top, cur, 0#32, 1#32, st, rawCap, tail) m2
                            ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2, Or.inl rfl⟩
                          clear ih1; sym => fsteps; tactic => exact hJ'
                        · have hbig := bv64_ult_false (a := 0x01000000#64)
                            (b := top <<< (1 : BitVec 64)) htooBig
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                            refine W.realloc_ok (s := s0) (ext := AllocMap.insert ext stk rawCap)
                              (F := F) (by simp [AllocMap.insert]) hlenBs hnewSzNe
                              (by fperm hm2) fun np m3 hres => ?_
                            rcases hres with ⟨rfl, hm3⟩ |
                              ⟨newCap, bs', hnp0, hnewLe, _, hfit', hext', hbsLen', hpre', hm3⟩
                            · have hJ' := hJ (top, stk, top, cur, 0#32, 1#32, st, rawCap, tail) m3
                                ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, hm3, Or.inl rfl⟩
                              clear ih1; sym => fsteps; tactic => exact hJ'
                            · rw [allocMap_insert_erase_self hext] at hext' hm3
                              have hnewLe' : 8 * (2 * top.toNat) ≤ newCap := by
                                change ((top <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
                                  newCap at hnewLe; rwa [hnewSz] at hnewLe
                              rw [bytes_u64_realloc_eq hpre' (by rw [List.length_map]; omega) (by
                                change _ ≤ ((top <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat
                                rw [hnewSz, List.length_map]; omega)] at hm3
                              have hJg' := hJg (top <<< (1 : BitVec 64), np, 0#32, newCap,
                                  bs'.drop (8 * (st.map Prod.fst).length)) m3
                                ⟨hnp0, hext', by rw [hncap]; omega, by rw [hncap]; omega,
                                 by rw [hncap]; omega, by rw [hncap]; omega,
                                 by simp [List.length_drop, hbsLen']; omega, hfit', hm3⟩
                              sym => fsteps; tactic => exact hJg'
                      · have htopLt : top.toNat < cap.toNat := by
                          have : top.toNat ≠ cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h)
                          omega
                        have hJg' := hJg (cap, stk, 0#32, rawCap, tail) m2
                          ⟨hstk0, hext, htopLt, hcapPos, hcapLe, hrawCap, htotLen, hfit,
                            by fperm hm2⟩
                        sym => fsteps; tactic => exact hJg'

/-! ## 7. `XFree` Proofs -/

theorem lkStrIsHygSpec_xfree : lkStrIsHygSpec.XFree := by xfree
theorem lkStrIsMacroAtSpec_xfree : lkStrIsMacroAtSpec.XFree := by xfree
theorem lkNameHasMacroScopesSpec_xfree : lkNameHasMacroScopesSpec.XFree := by xfree
theorem lkNameFindMacroAtSpec_xfree : lkNameFindMacroAtSpec.XFree := by xfree
theorem lkNameEraseMacroScopesSpec_xfree : lkNameEraseMacroScopesSpec.XFree := by xfree
theorem lkNameReattachMacroScopesSpec_xfree : lkNameReattachMacroScopesSpec.XFree := by xfree
theorem lkNameFinishHygSpec_xfree : lkNameFinishHygSpec.XFree := by xfree
theorem lkNameAppendSpec_xfree : lkNameAppendSpec.XFree := by xfree
theorem lkNameAppendAfterSpec_xfree : lkNameAppendAfterSpec.XFree := by xfree
theorem lkNameAppendIndexAfterSpec_xfree : lkNameAppendIndexAfterSpec.XFree := by xfree
theorem lkNameReplacePrefixSpec_xfree : lkNameReplacePrefixSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
