/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.RegaFlat
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free `callTable` Fixtures, `ModuleOk`, & Target-Generic Lowering
(`CallTableDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` string-matcher split-bombs,
`<= std3`):
1. Dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. `emptyTbl`, `arithTbl`, `incFlat`, `decFlat`, `dispatchI32Flat`, `dispatchLiveFlat`, and
   `dispatchFlat` (`TFlatFn` + `Fn.Wf` proofs).
3. Matcher-free existential `∨` environments (`arithEnv`, `dispatchEnv`), closed `dispatchMod` /
   `dispatchUnit`, and `QbeCallSpec`s (`dispatch0_qbeCallSpec`, `dispatch1_qbeCallSpec`).
4. Target-generic `[PostPairOkTables T]` lowering & `Target.FnSpec` theorems (`prog4_fnSpecs`,
   `prog5_fnSpecs`, `dispatch_nativeFnSpec_of`) shared by `CallTableX64Test` and
   `CallTableArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CallTableDualCommon

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "CallTableDualCommon"
  checkEnvNoX64OrVll "CallTableDualCommon"
end

/-! ## 2. Shared `CallTable`s, `TFlatFn` Fixtures, & Matcher-Free `Env`s -/

@[expose] public section

def emptyTbl : CallTable := ⟨"empty_tbl", []⟩
def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩

def incFlat : TFlatFn :=
  { name := "fn_inc", as := [i64], rs := [i64]
    body := .let_ ⟨.add i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

def decFlat : TFlatFn :=
  { name := "fn_dec", as := [i64], rs := [i64]
    body := .let_ ⟨.sub i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ())) }

def dispatchI32Flat : TFlatFn :=
  { name := "dispatch", as := [i32, i64], rs := [i64]
    body := .callTable arithTbl (as := [i64]) [i64] (.var 1) (.var 0, ()) (.ret (.var 0, ())) }

def dispatchLiveFlat : TFlatFn :=
  { name := "dispatch_live", as := [i32, i64, i64], rs := [i64]
    body :=
      .callTable arithTbl (as := [i64]) [i64] (.var 2) (.var 1, ())
        (.let_ ⟨.add i64, (.var 0, .var 1, ())⟩ (.ret (.var 0, ()))) }

def dispatchFlat : TFlatFn :=
  { name := "dispatch", as := [i64, i64], rs := [i64]
    body := .let_ ⟨.trunc 64 32, (.var 1, ())⟩
      (.callTable arithTbl (as := [i64]) [i64] (.var 0) (.var 1, ()) (.ret (.var 0, ()))) }

abbrev incFn : Fn := incFlat.toFn
abbrev decFn : Fn := decFlat.toFn
abbrev dispatchFn : Fn := dispatchFlat.toFn

def emptyExt : Rega.Ext := { callees := [], exits := [] }
def arithExt : Rega.Ext :=
  { callees := [("fn_inc", [i64], [i64]), ("fn_dec", [i64], [i64])], exits := [] }

def incSpec : Spec [i64] [i64] := fun (x, ()) m Q _ => Q (x + 1#64, ()) m
def decSpec : Spec [i64] [i64] := fun (x, ()) m Q _ => Q (x - 1#64, ()) m

def dispatchSpec : Spec [i64, i64] [i64] := fun (tag, x, ()) m Q _ =>
  (tag.setWidth 32 = 0#32 ∧ Q (x + 1#64, ()) m) ∨
  (tag.setWidth 32 = 1#32 ∧ Q (x - 1#64, ()) m)

/-- Matcher-free (`0` `String.decEq` split-bombs) environment for `fn_inc` and `fn_dec`. -/
def arithEnv : Env := fun f as bs xs m Q X =>
  (∃ h : f = "fn_inc" ∧ as = [i64] ∧ bs = [i64], incSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X) ∨
  (∃ h : f = "fn_dec" ∧ as = [i64] ∧ bs = [i64], decSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X)

/-- Matcher-free (`0` `String.decEq` split-bombs) environment extending `arithEnv` with
`"dispatch"`. -/
def dispatchEnv : Env := fun f as bs xs m Q X =>
  arithEnv f as bs xs m Q X ∨
  (∃ h : f = "dispatch" ∧ as = [i64, i64] ∧ bs = [i64],
    dispatchSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X)

def dispatchMod : Module :=
  { fns := [incFn, decFn, dispatchFn], externs := [], exits := [] }

def dispatch0Abi : NativeAbi := NativeAbi.ofArgs #[.imm 0, .imm 41]
def dispatch1Abi : NativeAbi := NativeAbi.ofArgs #[.imm 1, .imm 41]

def unwrapDirs {α : Type} : Except String (List α) → List α
  | .ok ds => ds
  | .error _ => []

def lowerFlatRaw (I : Isa) (hints : I.Hints) (E : Rega.Ext) (f : TFlatFn)
    (tbls : List CallTable) : List I.Directive :=
  unwrapDirs (Rega.lowerFlatFnTables I hints E f tbls)

def lowerFlatPost (I : Isa) (hints : I.Hints) (E : Rega.Ext) (f : TFlatFn)
    (tbls : List CallTable) : List I.Directive :=
  I.postPair (lowerFlatRaw I hints E f tbls)

end

/-! ## 3. Well-Formedness, `ModuleOk`, `QbeUnit`, & `QbeCallSpec`s -/

public section

theorem incFlat_wf : incFlat.wfCheck = true := rfl
theorem decFlat_wf : decFlat.wfCheck = true := rfl
theorem dispatchI32Flat_wf : dispatchI32Flat.wfCheck = true := rfl
theorem dispatchLiveFlat_wf : dispatchLiveFlat.wfCheck = true := rfl
theorem dispatchFlat_wf : dispatchFlat.wfCheck = true := rfl

theorem incFn_wf : incFn.Wf := by t_wf_reify
theorem decFn_wf : decFn.Wf := by t_wf_reify
theorem dispatchFn_wf : dispatchFn.Wf := by t_wf_reify

theorem arithEnv_inc {x : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : arithEnv "fn_inc" [i64] [i64] (x, ()) m Q X) : Q (x + 1#64, ()) m := by
  rcases h with ⟨⟨_, _, _⟩, hs⟩ | ⟨⟨hne, _, _⟩, _⟩
  · exact hs
  · exact absurd hne (by decide)

theorem arithEnv_dec {x : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : arithEnv "fn_dec" [i64] [i64] (x, ()) m Q X) : Q (x - 1#64, ()) m := by
  rcases h with ⟨⟨hne, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, hs⟩
  · exact absurd hne (by decide)
  · exact hs

theorem dispatchEnv_inc {x : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : dispatchEnv "fn_inc" [i64] [i64] (x, ()) m Q X) : Q (x + 1#64, ()) m := by
  rcases h with ha | ⟨⟨hne, _, _⟩, _⟩
  · exact arithEnv_inc ha
  · exact absurd hne (by decide)

theorem dispatchEnv_dec {x : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : dispatchEnv "fn_dec" [i64] [i64] (x, ()) m Q X) : Q (x - 1#64, ()) m := by
  rcases h with ha | ⟨⟨hne, _, _⟩, _⟩
  · exact arithEnv_dec ha
  · exact absurd hne (by decide)

theorem inc_spec_eq (Γ : Env)
    (h : ∀ x m Q X, Γ "fn_inc" [i64] [i64] (x, ()) m Q X → Q (x + 1#64, ()) m)
    (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hpre : Γ "fn_inc" [i64] [i64] xs m Q X) :
    Func.spec Γ incFn.body xs m Q X := by
  rcases xs with ⟨x, ⟨⟩⟩
  exact h x m Q X hpre

theorem dec_spec_eq (Γ : Env)
    (h : ∀ x m Q X, Γ "fn_dec" [i64] [i64] (x, ()) m Q X → Q (x - 1#64, ()) m)
    (xs : Tup Val [i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hpre : Γ "fn_dec" [i64] [i64] xs m Q X) :
    Func.spec Γ decFn.body xs m Q X := by
  rcases xs with ⟨x, ⟨⟩⟩
  exact h x m Q X hpre

theorem dispatch_spec_tag0_tag1 (x : BitVec 64) (m : Mem 64) :
    Func.spec arithEnv dispatchI32Flat.toFn.body (0#32, x, ()) m
      (fun r m' => r = (x + 1#64, ()) ∧ m' = m) (fun _ _ _ _ => False) ∧
    Func.spec arithEnv dispatchI32Flat.toFn.body (1#32, x, ()) m
      (fun r m' => r = (x - 1#64, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  ⟨⟨"fn_inc", rfl, fun r m' => r = (x + 1#64, ()) ∧ m' = m, fun _ _ _ _ => False,
      Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩,
   ⟨"fn_dec", rfl, fun r m' => r = (x - 1#64, ()) ∧ m' = m, fun _ _ _ _ => False,
      Or.inr ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ _ h => h, fun _ _ _ _ h => h.elim⟩⟩

theorem dispatchFn_wp : ∀ xs m Q X,
    dispatchEnv "dispatch" [i64, i64] [i64] xs m Q X →
      Func.wp dispatchEnv dispatchFn.body xs m Q X := by
  rintro ⟨tag, x, ⟨⟩⟩ m Q X (ha | ⟨⟨_, _, _⟩, ⟨ht0, hQ⟩ | ⟨ht1, hQ⟩⟩)
  · rcases ha with ⟨⟨hne, _, _⟩, _⟩ | ⟨⟨hne, _, _⟩, _⟩ <;> exact absurd hne (by decide)
  · refine ⟨"fn_inc",
      by change ["fn_inc", "fn_dec"][(tag.setWidth 32).toNat]? = some "fn_inc"; rw [ht0]; rfl,
      (fun r m' => r = (x + 1#64, ()) ∧ m' = m), (fun _ _ _ _ => False),
      Or.inl (Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩), ?_, fun _ _ _ _ hf => hf.elim⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨heq, rfl⟩
    injection heq with hr; subst hr; exact hQ
  · refine ⟨"fn_dec",
      by change ["fn_inc", "fn_dec"][(tag.setWidth 32).toNat]? = some "fn_dec"; rw [ht1]; rfl,
      (fun r m' => r = (x - 1#64, ()) ∧ m' = m), (fun _ _ _ _ => False),
      Or.inl (Or.inr ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩), ?_, fun _ _ _ _ hf => hf.elim⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨heq, rfl⟩
    injection heq with hr; subst hr; exact hQ

theorem dispatchMod_acyclic : dispatchMod.checkAcyclic = true := by decide

theorem dispatchModOk : ModuleOk dispatchEnv dispatchMod :=
  Module.moduleOk_of_checkAcyclic dispatchMod_acyclic
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact incFn_wf
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact decFn_wf
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact dispatchFn_wf
          · nomatch hf)
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · rintro ⟨x, ⟨⟩⟩ m Q X h; exact dispatchEnv_inc h
      · rcases List.mem_cons.mp hf with rfl | hf
        · rintro ⟨x, ⟨⟩⟩ m Q X h; exact dispatchEnv_dec h
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact dispatchFn_wp
          · nomatch hf)

end

@[expose] public def dispatchUnit : QbeUnit := ⟨dispatchMod, dispatchEnv, dispatchModOk⟩

/-! ## 4. Infix Helpers & Target-Generic `[PostPairOkTables T]` Lowering -/

public section

theorem dispatch0_qbeCallSpec :
    QbeCallSpec dispatchUnit "dispatch" dispatch0Abi (nativeArenaDom dispatch0Abi)
      (fun _ obs => obs.rc = 42#64) := by
  refine ⟨dispatchFn.body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, fun _ h => h, fun _ _ _ scrBufs _ _ _ _ m _ => ?_⟩
  exact dispatchFn_wp (0#64, 41#64, ()) m _ _
    (Or.inr ⟨⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, #[], ArenaReadsOuts.empty, rfl⟩⟩)

theorem dispatch1_qbeCallSpec :
    QbeCallSpec dispatchUnit "dispatch" dispatch1Abi (nativeArenaDom dispatch1Abi)
      (fun _ obs => obs.rc = 40#64) := by
  refine ⟨dispatchFn.body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, fun _ h => h, fun _ _ _ scrBufs _ _ _ _ m _ => ?_⟩
  exact dispatchFn_wp (1#64, 41#64, ()) m _ _
    (Or.inr ⟨⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, #[], ArenaReadsOuts.empty, rfl⟩⟩)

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
    (h1 : a.IsInfixAt b j) (h2 : b.IsInfixAt c k) (hj : j ≤ b.length) :
    a.IsInfixAt c (k + j) := by
  rcases h1 with ⟨r1, hr1⟩; rcases h2 with ⟨r2, hr2⟩
  refine ⟨r1 ++ r2, ?_⟩
  rw [← List.drop_drop, ← hr2, List.drop_append_of_le_length hj, ← hr1, List.append_assoc]

theorem infix_tail4 {α : Type} (a b c d : List α) :
    d.IsInfixAt (a ++ b ++ c ++ d) (a.length + b.length + c.length) :=
  ⟨[], by
    rw [List.append_nil,
      show a.length + b.length + c.length = (a ++ b ++ c).length by simp [Nat.add_assoc],
      List.drop_left]⟩

theorem infix_tail5 {α : Type} (a b c d e : List α) :
    e.IsInfixAt (a ++ b ++ c ++ d ++ e) (a.length + b.length + c.length + d.length) :=
  ⟨[], by
    rw [List.append_nil,
      show a.length + b.length + c.length + d.length = (a ++ b ++ c ++ d).length by
        simp [Nat.add_assoc],
      List.drop_left]⟩

theorem lowerFn_of_flat_ok {I : Isa} {hints : I.Hints} {E : Rega.Ext} {f : TFlatFn}
    {tbls : List CallTable} (hwf : f.wfCheck = true)
    (hok : (Rega.lowerFlatFnTables I hints E f tbls).isOk = true) :
    Rega.lowerFn I hints E f.toFn tbls = .ok (lowerFlatRaw I hints E f tbls) := by
  rw [← Rega.lowerFlatFnTables_eq_lowerFn I hints E f tbls hwf]
  unfold lowerFlatRaw unwrapDirs
  cases hr : Rega.lowerFlatFnTables I hints E f tbls with
  | ok ds => rfl
  | error _ => rw [hr] at hok; cases hok

private theorem arith_callees_and_caller {T : Target} [PostPairOkTables T]
    (incH decH : T.toIsa.Hints) (Γ : Env)
    (hIncEnv : ∀ x m Q X, Γ "fn_inc" [i64] [i64] (x, ()) m Q X → Q (x + 1#64, ()) m)
    (hDecEnv : ∀ x m Q X, Γ "fn_dec" [i64] [i64] (x, ()) m Q X → Q (x - 1#64, ()) m)
    (hIncOk : (Rega.lowerFlatFnTables T.toIsa incH emptyExt incFlat []).isOk = true)
    (hDecOk : (Rega.lowerFlatFnTables T.toIsa decH emptyExt decFlat []).isOk = true)
    (hIncFr : Rega.effFrame T.toIsa incH emptyExt [] ≤ 0)
    (hDecFr : Rega.effFrame T.toIsa decH emptyExt [] ≤ 0)
    (hRaFit : T.frame.raBytes ≤ 2 ^ 64) (h : T.mach.Host) (kInc kDec : Nat)
    (hinfInc : (lowerFlatPost T.toIsa incH emptyExt incFlat []).IsInfixAt (T.mach.prog h) kInc)
    (hinfDec : (lowerFlatPost T.toIsa decH emptyExt decFlat []).IsInfixAt (T.mach.prog h) kDec)
    (hu : T.LabelsUnique h) :
    T.FnSpec h "fn_inc" (Func.spec Γ incFn.body) 0 0 ∧
    T.FnSpec h "fn_dec" (Func.spec Γ decFn.body) 0 0 ∧
    ∀ (dispH : T.toIsa.Hints) (dispF : TFlatFn) (kDisp : Nat),
      dispF.wfCheck = true →
      (Rega.lowerFlatFnTables T.toIsa dispH arithExt dispF [arithTbl]).isOk = true →
      Rega.effFrame T.toIsa dispH arithExt [arithTbl] + T.frame.raBytes + T.frame.raBytes ≤
        2 ^ 64 →
      (lowerFlatPost T.toIsa dispH arithExt dispF [arithTbl]).IsInfixAt (T.mach.prog h) kDisp →
      T.TablesOk h [arithTbl] →
      T.FnSpec h dispF.name (Func.spec Γ dispF.toFn.body)
        (Rega.effFrame T.toIsa dispH arithExt [arithTbl] + T.frame.raBytes) 0 := by
  have hinc : T.FnSpec h "fn_inc" (Func.spec Γ incFn.body) 0 0 :=
    PostPairOkTables.lowerFn_tables_correct h incH emptyExt [] incFn Γ 0 0 (fun _ => 0)
      incFn_wf (lowerFn_of_flat_ok incFlat_wf hIncOk) hinfInc hu hIncFr (by omega)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm) (T.TablesOk_nil h)
  have hdec : T.FnSpec h "fn_dec" (Func.spec Γ decFn.body) 0 0 :=
    PostPairOkTables.lowerFn_tables_correct h decH emptyExt [] decFn Γ 0 0 (fun _ => 0)
      decFn_wf (lowerFn_of_flat_ok decFlat_wf hDecOk) hinfDec hu hDecFr (by omega)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm) (T.TablesOk_nil h)
  refine ⟨hinc, hdec, fun dispH dispF kDisp hWf hOk hFit hinfD htables =>
    PostPairOkTables.lowerFn_tables_correct h dispH arithExt [arithTbl] dispF.toFn Γ _ 0
      (fun _ => 0) (Func.wf_of_denote dispF.body rfl) (lowerFn_of_flat_ok hWf hOk)
      hinfD hu (Nat.le_add_right _ _) hFit (fun g as bs hm => ?_)
      (fun _ hm => nomatch hm) htables⟩
  simp only [arithExt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨fun xs m Q X hs => hinc xs m Q X (inc_spec_eq Γ hIncEnv xs m Q X hs), by omega⟩
  · exact ⟨fun xs m Q X hs => hdec xs m Q X (dec_spec_eq Γ hDecEnv xs m Q X hs), by omega⟩

/-- Target-generic 4-segment `FnSpec` derivation (`inc ++ dec ++ disp ++ tbl`). -/
theorem prog4_fnSpecs {T : Target} [PostPairOkTables T]
    (incH decH dispH : T.toIsa.Hints) (dispF : TFlatFn) (Γ : Env)
    (hIncEnv : ∀ x m Q X, Γ "fn_inc" [i64] [i64] (x, ()) m Q X → Q (x + 1#64, ()) m)
    (hDecEnv : ∀ x m Q X, Γ "fn_dec" [i64] [i64] (x, ()) m Q X → Q (x - 1#64, ()) m)
    (hDispWf : dispF.wfCheck = true)
    (hIncOk : (Rega.lowerFlatFnTables T.toIsa incH emptyExt incFlat []).isOk = true)
    (hDecOk : (Rega.lowerFlatFnTables T.toIsa decH emptyExt decFlat []).isOk = true)
    (hDispOk : (Rega.lowerFlatFnTables T.toIsa dispH arithExt dispF [arithTbl]).isOk = true)
    (hIncFr : Rega.effFrame T.toIsa incH emptyExt [] ≤ 0)
    (hDecFr : Rega.effFrame T.toIsa decH emptyExt [] ≤ 0)
    (hRaFit : T.frame.raBytes ≤ 2 ^ 64)
    (hDispFit : Rega.effFrame T.toIsa dispH arithExt [arithTbl] + T.frame.raBytes +
      T.frame.raBytes ≤ 2 ^ 64)
    (h : T.mach.Host)
    (hprog : (lowerFlatPost T.toIsa incH emptyExt incFlat [] ++
        lowerFlatPost T.toIsa decH emptyExt decFlat [] ++
        lowerFlatPost T.toIsa dispH arithExt dispF [arithTbl] ++
        T.frame.emitTable arithTbl).IsInfixAt (T.mach.prog h) 0)
    (hu : T.LabelsUnique h) (htables : T.TablesOk h [arithTbl]) :
    T.FnSpec h "fn_inc" (Func.spec Γ incFn.body) 0 0 ∧
    T.FnSpec h "fn_dec" (Func.spec Γ decFn.body) 0 0 ∧
    T.FnSpec h dispF.name (Func.spec Γ dispF.toFn.body)
      (Rega.effFrame T.toIsa dispH arithExt [arithTbl] + T.frame.raBytes) 0 := by
  let incD := lowerFlatPost T.toIsa incH emptyExt incFlat []
  let decD := lowerFlatPost T.toIsa decH emptyExt decFlat []
  let dispD := lowerFlatPost T.toIsa dispH arithExt dispF [arithTbl]
  let tblD := T.frame.emitTable arithTbl
  let P := incD ++ decD ++ dispD ++ tblD
  have hlenP : P.length = incD.length + decD.length + dispD.length + tblD.length := by
    simp [P, List.length_append, Nat.add_assoc]
  have hinfInc : incD.IsInfixAt P 0 := ⟨decD ++ dispD ++ tblD, by simp [P, List.append_assoc]⟩
  have hinfDec : decD.IsInfixAt P incD.length :=
    ⟨dispD ++ tblD, by simp [P, List.append_assoc]⟩
  have hinfDisp : dispD.IsInfixAt P (incD.length + decD.length) :=
    ⟨tblD, by
      dsimp only [P]
      rw [List.append_assoc (incD ++ decD) dispD tblD, ← List.length_append, List.drop_left]⟩
  have ⟨hinc, hdec, hcal⟩ := arith_callees_and_caller incH decH Γ hIncEnv hDecEnv hIncOk hDecOk
    hIncFr hDecFr hRaFit h (0 + 0) (0 + incD.length)
    (infix_of_sub_prefix hinfInc hprog (by omega))
    (infix_of_sub_prefix hinfDec hprog (by omega)) hu
  exact ⟨hinc, hdec, hcal dispH dispF (0 + (incD.length + decD.length)) hDispWf hDispOk hDispFit
    (infix_of_sub_prefix hinfDisp hprog (by omega)) htables⟩

/-- Target-generic 5-segment `FnSpec` derivation (`inc ++ dec ++ disp1 ++ disp2 ++ tbl`). -/
theorem prog5_fnSpecs {T : Target} [PostPairOkTables T]
    (incH decH disp1H disp2H : T.toIsa.Hints) (disp1F disp2F : TFlatFn) (Γ : Env)
    (hIncEnv : ∀ x m Q X, Γ "fn_inc" [i64] [i64] (x, ()) m Q X → Q (x + 1#64, ()) m)
    (hDecEnv : ∀ x m Q X, Γ "fn_dec" [i64] [i64] (x, ()) m Q X → Q (x - 1#64, ()) m)
    (hDisp1Wf : disp1F.wfCheck = true) (hDisp2Wf : disp2F.wfCheck = true)
    (hIncOk : (Rega.lowerFlatFnTables T.toIsa incH emptyExt incFlat []).isOk = true)
    (hDecOk : (Rega.lowerFlatFnTables T.toIsa decH emptyExt decFlat []).isOk = true)
    (hDisp1Ok : (Rega.lowerFlatFnTables T.toIsa disp1H arithExt disp1F [arithTbl]).isOk = true)
    (hDisp2Ok : (Rega.lowerFlatFnTables T.toIsa disp2H arithExt disp2F [arithTbl]).isOk = true)
    (hIncFr : Rega.effFrame T.toIsa incH emptyExt [] ≤ 0)
    (hDecFr : Rega.effFrame T.toIsa decH emptyExt [] ≤ 0)
    (hRaFit : T.frame.raBytes ≤ 2 ^ 64)
    (hDisp1Fit : Rega.effFrame T.toIsa disp1H arithExt [arithTbl] + T.frame.raBytes +
      T.frame.raBytes ≤ 2 ^ 64)
    (hDisp2Fit : Rega.effFrame T.toIsa disp2H arithExt [arithTbl] + T.frame.raBytes +
      T.frame.raBytes ≤ 2 ^ 64)
    (h : T.mach.Host)
    (hprog : T.mach.prog h =
      lowerFlatPost T.toIsa incH emptyExt incFlat [] ++
      lowerFlatPost T.toIsa decH emptyExt decFlat [] ++
      lowerFlatPost T.toIsa disp1H arithExt disp1F [arithTbl] ++
      lowerFlatPost T.toIsa disp2H arithExt disp2F [arithTbl] ++
      T.frame.emitTable arithTbl)
    (hu : T.LabelsUnique h) (htables : T.TablesOk h [arithTbl]) :
    T.FnSpec h disp1F.name (Func.spec Γ disp1F.toFn.body)
      (Rega.effFrame T.toIsa disp1H arithExt [arithTbl] + T.frame.raBytes) 0 ∧
    T.FnSpec h disp2F.name (Func.spec Γ disp2F.toFn.body)
      (Rega.effFrame T.toIsa disp2H arithExt [arithTbl] + T.frame.raBytes) 0 := by
  let incD := lowerFlatPost T.toIsa incH emptyExt incFlat []
  let decD := lowerFlatPost T.toIsa decH emptyExt decFlat []
  let d1D := lowerFlatPost T.toIsa disp1H arithExt disp1F [arithTbl]
  let d2D := lowerFlatPost T.toIsa disp2H arithExt disp2F [arithTbl]
  let tblD := T.frame.emitTable arithTbl
  have hinfInc : incD.IsInfixAt (T.mach.prog h) 0 :=
    ⟨decD ++ d1D ++ d2D ++ tblD, by
      dsimp only [incD, decD, d1D, d2D, tblD]
      rw [List.drop_zero, hprog]; simp only [List.append_assoc]⟩
  have hinfDec : decD.IsInfixAt (T.mach.prog h) incD.length :=
    ⟨d1D ++ d2D ++ tblD, by
      dsimp only [incD, decD, d1D, d2D, tblD]
      rw [hprog]; simp only [List.append_assoc, List.drop_left]⟩
  have hinf1 : d1D.IsInfixAt (T.mach.prog h) (incD.length + decD.length) :=
    ⟨d2D ++ tblD, by
      rw [hprog, List.append_assoc (incD ++ decD) d1D d2D,
        List.append_assoc (incD ++ decD) (d1D ++ d2D) tblD, ← List.length_append,
        List.drop_left, List.append_assoc]⟩
  have hinf2 : d2D.IsInfixAt (T.mach.prog h) (incD.length + decD.length + d1D.length) :=
    ⟨tblD, by
      rw [hprog, show incD.length + decD.length + d1D.length = (incD ++ decD ++ d1D).length by
        simp [Nat.add_assoc], List.append_assoc (incD ++ decD ++ d1D) d2D tblD, List.drop_left]⟩
  have ⟨_, _, hcal⟩ := arith_callees_and_caller incH decH Γ hIncEnv hDecEnv hIncOk hDecOk
    hIncFr hDecFr hRaFit h 0 incD.length hinfInc hinfDec hu
  exact ⟨hcal disp1H disp1F (incD.length + decD.length) hDisp1Wf hDisp1Ok hDisp1Fit hinf1 htables,
    hcal disp2H disp2F (incD.length + decD.length + d1D.length) hDisp2Wf hDisp2Ok hDisp2Fit
      hinf2 htables⟩

theorem dispatch_nativeFnSpec_of {T : Target} {h : T.mach.Host} {bound : Nat}
    (hdisp : T.FnSpec h "dispatch" (Func.spec dispatchEnv dispatchFn.body) bound 0)
    (a₀ a₁ : NativeArg) :
    T.FnSpec h "dispatch" (dispatchUnit.nativeSpec "dispatch" [a₀, a₁]) bound 0 := by
  refine Target.FnSpec.of_spec T hdisp fun xs m Q X ⟨body, hmem, hwp⟩ => ?_
  have hb : body = dispatchFn.body := by
    rcases List.mem_cons.mp hmem with h1 | hmem
    · exact nomatch (Fn.mk.inj h1).1
    · rcases List.mem_cons.mp hmem with h2 | hmem
      · exact nomatch (Fn.mk.inj h2).1
      · rcases List.mem_cons.mp hmem with h3 | hmem
        · exact eq_of_heq (Fn.mk.inj h3).2.2.2
        · nomatch hmem
  subst hb
  exact wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => hx.elim) _ m hwp

end

#assert_std3 dispatchModOk
#assert_std3 dispatch0_qbeCallSpec
#assert_std3 dispatch1_qbeCallSpec
#assert_std3 prog4_fnSpecs
#assert_std3 prog5_fnSpecs

end LeanQbeTest.T.CallTableDualCommon
