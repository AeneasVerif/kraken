/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free `callTable` Fixtures & Infix Lemmas (`CallTableDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken imports, `<= std3`) `arith_tbl` fixtures
(`arithTbl`, `incFlat`, `decFlat`, `emptyExt`, `arithExt`), `Env` bridge lemmas, and generic
`List.IsInfixAt` prefix/suffix lemmas shared by `CallTableX64Test` and `CallTableArm64Test`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.CallTableDualCommon

open LeanQbe.T

@[expose] def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩

@[expose] def incFlat : TFlatFn :=
  { name := "fn_inc"
    as := [i64]
    rs := [i64]
    body := .let_ ⟨.add i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

@[expose] def decFlat : TFlatFn :=
  { name := "fn_dec"
    as := [i64]
    rs := [i64]
    body := .let_ ⟨.sub i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

abbrev incFn : Fn := incFlat.toFn
abbrev decFn : Fn := decFlat.toFn

theorem incFlat_wf : incFlat.wfCheck = true := rfl
theorem decFlat_wf : decFlat.wfCheck = true := rfl

theorem incFlat_body_wf : incFlat.body.wfCheck (pushTypes incFlat.as []) [] = true := rfl
theorem decFlat_body_wf : decFlat.body.wfCheck (pushTypes decFlat.as []) [] = true := rfl

theorem incFn_wf : incFn.Wf := by t_wf_reify
theorem decFn_wf : decFn.Wf := by t_wf_reify

@[expose] def emptyExt : Rega.Ext := { callees := [], exits := [] }
@[expose] def arithExt : Rega.Ext :=
  { callees := [("fn_inc", [i64], [i64]), ("fn_dec", [i64], [i64])], exits := [] }

theorem inc_spec_eq (Γ : Env)
    (h : ∀ x m Q X, Γ "fn_inc" [i64] [i64] (x, ()) m Q X → Q (x + 1#64, ()) m)
    (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hpre : Γ "fn_inc" [i64] [i64] xs m Q X) :
    Func.spec Γ incFlat.toFn.body xs m Q X := by
  rcases xs with ⟨x, ⟨⟩⟩
  exact h x m Q X hpre

theorem dec_spec_eq (Γ : Env)
    (h : ∀ x m Q X, Γ "fn_dec" [i64] [i64] (x, ()) m Q X → Q (x - 1#64, ()) m)
    (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hpre : Γ "fn_dec" [i64] [i64] xs m Q X) :
    Func.spec Γ decFlat.toFn.body xs m Q X := by
  rcases xs with ⟨x, ⟨⟩⟩
  exact h x m Q X hpre

theorem list_isInfixAt_append_left {α : Type} (xs ys : List α) :
    xs.IsInfixAt (xs ++ ys) 0 := ⟨ys, by simp⟩

theorem list_isInfixAt_append_right {α : Type} {xs ys zs : List α} {k : Nat}
    (h : xs.IsInfixAt zs k) : xs.IsInfixAt (ys ++ zs) (ys.length + k) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left]
  exact ht

theorem infix_of_sub_prefix {α : Type} {a b c : List α} {j k : Nat}
    (h1 : a.IsInfixAt b j) (h2 : b.IsInfixAt c k) (hj : j ≤ b.length := by decide) :
    a.IsInfixAt c (k + j) := by
  rcases h1 with ⟨r1, hr1⟩; rcases h2 with ⟨r2, hr2⟩
  refine ⟨r1 ++ r2, ?_⟩
  rw [← List.drop_drop, ← hr2, List.drop_append_of_le_length hj, ← hr1, List.append_assoc]

end LeanQbeTest.T.CallTableDualCommon
