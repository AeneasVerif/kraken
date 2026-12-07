module

import LeanQbe.T.LeanLCNF.Basic
meta import LeanQbe.T.LeanLCNF.Basic
import LeanQbe.T.LeanLCNF.Passes.PassKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.LeanLCNF.Passes.PassKit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `Basic` `DecidableEq`/`LawfulBEq` & `Passes.PassKit` Test Suite (`LcnfPassKitTest`)

Exercises:
1. Computable `DecidableEq` and `LawfulBEq` across all `Basic.lean` AST types (`LcTy`..`LcModule`),
   including nested recursive `LcCode.cases`.
2. `PassKit` §1 syntax/freshness/max-ID predicates and `*_false_of_gt` bounds.
3. `PassKit` §2–§3 `PWp`/`HWp` agreement, `PVal.wp_elim`, and `PWp_substCode`.
4. `PassKit` §4 `PEvalFuel`, `PModuleOkIdx_PEvalFuel`, `PModuleOkIdx_peval_sound`, and
   `PModuleOkIdx_peval_eq` on a concrete recursive `LcModule`.
5. `PassKit` §5 `primNatP` / `primUintP` / `primIntP` / `primInt64P` / `primFloatP` /
   `primStringP` / `primByteArrayP` / `primP` algebraic simplification lemmas.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfPassKitTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ## 1. `Basic.lean` `DecidableEq` & `LawfulBEq` Checks -/

private def sampleCtor : LcCtor :=
  { name := "Pair.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }

private def sampleCodeA : LcCode :=
  .let_ 2 .tobject (.ctor sampleCtor [.var 0, .var 1])
    (.jp 5 [{ id := 3, ty := .tobject }]
      (.cases 3
        [ (.ctor 0 "Pair.mk", .let_ 4 .tobject (.oproj 0 3) (.ret (.var 4)))
        , (.dflt, .unreach) ])
      (.jmp 5 [.var 2]))

private def sampleCodeB : LcCode :=
  .let_ 2 .tobject (.ctor sampleCtor [.var 0, .var 1])
    (.jp 5 [{ id := 3, ty := .tobject }]
      (.cases 3
        [ (.ctor 0 "Pair.mk", .let_ 4 .tobject (.oproj 1 3) (.ret (.var 4)))
        , (.dflt, .unreach) ])
      (.jmp 5 [.var 2]))

private def sampleDeclA : LcDecl :=
  { name := "demo.f", params := [{ id := 0, ty := .tobject }, { id := 1, ty := .tobject }],
    retTy := .tobject, body := sampleCodeA }

private def sampleModA : LcModule :=
  { name := "demo", roots := ["demo.f"], decls := [sampleDeclA],
    externs := [{ name := "ext.g", params := [.uint64], retTy := .uint64 }],
    snaps := [{ name := "demo.f", mono := "m", impure := "i" }] }

example : LawfulBEq LcTy := inferInstance
example : LawfulBEq LcArg := inferInstance
example : LawfulBEq LcLit := inferInstance
example : LawfulBEq LcCtor := inferInstance
example : LawfulBEq LcVal := inferInstance
example : LawfulBEq LcParam := inferInstance
example : LawfulBEq LcPat := inferInstance
example : LawfulBEq LcCode := inferInstance
example : LawfulBEq LcDecl := inferInstance
example : LawfulBEq LcExtern := inferInstance
example : LawfulBEq LcSnap := inferInstance
example : LawfulBEq LcModule := inferInstance

example : DecidableEq LcVal := inferInstance
example : DecidableEq LcCode := inferInstance
example : DecidableEq LcDecl := inferInstance
example : DecidableEq LcExtern := inferInstance
example : DecidableEq LcSnap := inferInstance
example : DecidableEq LcModule := inferInstance

#guard (sampleCodeA == sampleCodeA) = true
#guard (sampleCodeA == sampleCodeB) = false
#guard decide (sampleCodeA = sampleCodeA) = true
#guard decide (sampleCodeA = sampleCodeB) = false
#guard decide (sampleDeclA = sampleDeclA) = true
#guard decide (sampleModA = sampleModA) = true
#guard decide (sampleModA = { sampleModA with name := "other" }) = false

theorem code_beq_iff_eq_test (c₁ c₂ : LcCode) : (c₁ == c₂) = true ↔ c₁ = c₂ :=
  beq_iff_eq

/-! ## 2. `PassKit` §1 Syntax, Freshness & Max-IDs -/

#guard (do let a ← freshId; let b ← freshId; pure (a, b)).run 10 = ((10, 11), 12)
#guard codeUsesVar 0 sampleCodeA = true
#guard codeUsesVar 2 sampleCodeA = false
#guard codeUsesVar 3 sampleCodeA = false
#guard codeUsesJp 5 sampleCodeA = false
#guard codeUsesJp 5 (.jmp 5 [.var 0]) = true
#guard codeUsesExactTy 3 (.cases 3 [(.dflt, .ret (.var 3))]) = true
#guard codeUsesExactTy 4 (.cases 3 [(.dflt, .ret (.var 4))]) = false
#guard codeMutatesVar 7 (.oset 7 0 (.var 1) (.ret (.var 7))) = true
#guard codeBindsOrMutates 2 sampleCodeA = true
#guard codeBindsJp 5 sampleCodeA = true
#guard valIsEliminable (.fap "Nat.add" [.var 0, .var 1]) = true
#guard valIsEliminable (.fap "outOfBounds._redArg" [.var 0]) = false
#guard valIsEliminable (.ap 0 [.var 1]) = false
#guard codeMaxId sampleCodeA = 5
#guard declMaxId sampleDeclA = 5

theorem sampleCodeA_fresh_var_unused : codeUsesVar 6 sampleCodeA = false :=
  codeUsesVar_false_of_gt sampleCodeA (by decide)

theorem sampleCodeA_fresh_jp_unused : codeUsesJp 6 sampleCodeA = false :=
  codeUsesJp_false_of_gt sampleCodeA (by decide)

/-! ## 3. `PassKit` §2–§3 Agreement & Substitution -/

theorem ret_env_agree_test {ar : PArity} {Δ : PEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
    {Q : PPost} {X : PXPost} (h : ρ₁ 0 = ρ₂ 0)
    (hwp : PWp ar Δ J₁ ρ₁ Q X (.ret (.var 0))) :
    PWp ar Δ J₂ ρ₂ Q X (.ret (.var 0)) :=
  PWp_env_agree (.ret (.var 0))
    (fun x hx => by
      simp only [codeUsesVar, argUsesVar, beq_iff_eq] at hx
      subst hx; exact h)
    (fun _ hj => by simp [codeUsesJp] at hj) hwp

theorem hwp_ret_env_agree_test {Δ : HEnv} {rt : BitVec 64} {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv}
    {Q : HPost} {X : HXPost} {σ : HState} (h : ρ₁ 0 = ρ₂ 0)
    (hwp : HWp Δ rt .tobject J₁ ρ₁ Q X (.ret (.var 0)) σ) :
    HWp Δ rt .tobject J₂ ρ₂ Q X (.ret (.var 0)) σ :=
  HWp_env_agree (.ret (.var 0))
    (fun x hx => by
      simp only [codeUsesVar, argUsesVar, beq_iff_eq] at hx
      subst hx; exact h)
    (fun _ hj => by simp [codeUsesJp] at hj) hwp

theorem dead_let_elim_test {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost}
    (hwp : PWp ar Δ J ρ Q X (.let_ 1 .tobject (.lit (.nat 42)) (.ret (.var 0)))) :
    PWp ar Δ J ρ Q X (.ret (.var 0)) := by
  dsimp only [PWp] at hwp
  obtain ⟨r, hk⟩ := PVal.wp_elim (by decide : valIsEliminable (.lit (.nat 42)) = true) hwp
  exact PWp_agree_var (.ret (.var 0)) (fun y hy => by
    simp only [codeUsesVar, argUsesVar, beq_iff_eq] at hy
    subst hy; simp [PValEnv.set]) hk

theorem subst_rename_test {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
    {Q : PPost} {X : PXPost} (h : ρ₁ 0 = ρ₂ 7)
    (hwp : PWp ar Δ J ρ₁ Q X (.let_ 2 .tobject (.fap "Nat.add" [.var 0, .var 0]) (.ret (.var 2)))) :
    PWp ar Δ J ρ₂ Q X (.let_ 2 .tobject (.fap "Nat.add" [.var 7, .var 7]) (.ret (.var 2))) := by
  have hs := PWp_substCode
    (.let_ 2 .tobject (.fap "Nat.add" [.var 0, .var 0]) (.ret (.var 2)))
    [(0, 7)]
    (fun v hv => by
      simp only [codeUsesVar, valUsesVar, argsUseVar, argUsesVar, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hv
      rcases hv with (rfl | rfl) | ⟨hne, rfl⟩
      · exact h
      · exact h
      · exact absurd rfl hne)
    (fun p hp => by rcases List.mem_singleton.mp hp; rfl)
    (fun p hp => by rcases List.mem_singleton.mp hp; rfl)
    hwp
  simpa [substCode, substVal, substArg, substVar] using hs

/-! ## 4. `PassKit` §4 Generic `PEval` Pass Adequacy -/

private def deadConstBody : LcCode :=
  .let_ 99 .tobject (.lit (.nat 7)) (.ret (.var 0))

private def cleanBody : LcCode :=
  .ret (.var 0)

private def idModSrc : LcModule :=
  { name := "idSrc", roots := ["id"],
    decls := [{ name := "id", params := [{ id := 0, ty := .tobject }],
                retTy := .tobject, body := deadConstBody }],
    externs := [], snaps := [] }

private def idModDst : LcModule :=
  { name := "idDst", roots := ["id"],
    decls := [{ name := "id", params := [{ id := 0, ty := .tobject }],
                retTy := .tobject, body := cleanBody }],
    externs := [], snaps := [] }

#guard (PEval 4 idModSrc "id" [.nat 123] false == some (.ret (.nat 123))) = true
#guard (PEval 4 idModDst "id" [.nat 123] false == some (.ret (.nat 123))) = true

theorem idMod_peval_adequacy_test {fuel : Nat} {args : List PVal} {out : POutcome}
    (hev : PEval fuel idModSrc "id" args false = some out) :
    ∃ fuel', PEval fuel' idModDst "id" args false = some out := by
  refine PModuleOkIdx_peval_eq (by decide) (by decide) (by decide) ?_ hev
  intro hm
  refine ⟨hm.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rcases List.mem_singleton.mp hd' with rfl
  have hwp := hm.2 k
    { name := "id", params := [{ id := 0, ty := .tobject }],
      retTy := .tobject, body := deadConstBody }
    (by simp [idModSrc]) as Q X hlen hΔ
  dsimp only [deadConstBody, PWp, PVal.wp] at hwp
  exact PWp_agree_var cleanBody (fun y hy => by
    simp only [cleanBody, codeUsesVar, argUsesVar, beq_iff_eq] at hy
    subst hy; simp [PValEnv.set]) hwp

/-! ## 5. `PassKit` §5 Primitive Algebra Smoke Tests -/

theorem nat_add_zero_test {va r : PVal} (h : primNatP "add" [va, .nat 0] = some r) : r = va :=
  primNatP_right_id (Or.inl ⟨rfl, Or.inl rfl⟩) h

theorem nat_mul_zero_test {va r : PVal} (h : primNatP "mul" [va, .nat 0] = some r) : r = .nat 0 :=
  primNatP_absorb (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) h

theorem nat_diag_eq_test {va r : PVal} (h : primNatP "beq" [va, va] = some r) :
    r = PVal.bool true :=
  (primNatP_diag h).2.2.1 (Or.inr (Or.inl rfl))

theorem uint_xor_zero_test {w : Nat} {va r : PVal}
    (h : primUintP w "xor" [va, .bits w (BitVec.ofNat w 0)] = some r) : r = va :=
  primUintP_right_id (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩) h

theorem uint_diag_sub_test {w : Nat} {va r : PVal}
    (h : primUintP w "sub" [va, va] = some r) : r = .bits w (BitVec.ofNat w 0) :=
  (primUintP_diag h).2.1 (Or.inl rfl)

theorem int64_diag_lt_test {va r : PVal} (h : primInt64P "decLt" [va, va] = some r) :
    r = PVal.bool false :=
  (primInt64P_diag h).2 rfl

theorem float_toBits_test {va r : PVal} (h : primFloatP "toBits" [va] = some r) : r = va :=
  primFloatP_unary_id (Or.inl rfl) h

theorem str_append_empty_test {va r : PVal} (h : primStringP ["append"] [va, .str ""] = some r) :
    r = va :=
  (primStringP_append_id (Or.inl rfl) h).1 rfl

theorem prop_mark_test {a y r : PVal} (h : primP "String.propagateMark" [a, y] = some r) : r = y :=
  primP_propagateMark_id h (Or.inl ⟨rfl, a, rfl⟩)


#assert_std3 code_beq_iff_eq_test
#assert_std3 sampleCodeA_fresh_var_unused
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``sampleCodeA_fresh_jp_unused, ``ret_env_agree_test, ``hwp_ret_env_agree_test,
  ``dead_let_elim_test, ``subst_rename_test, ``idMod_peval_adequacy_test, ``nat_add_zero_test,
  ``nat_mul_zero_test, ``nat_diag_eq_test, ``uint_xor_zero_test, ``uint_diag_sub_test,
  ``int64_diag_lt_test, ``float_toBits_test, ``str_append_empty_test, ``prop_mark_test]

end LeanQbeTest.T.LcnfPassKitTest

end
