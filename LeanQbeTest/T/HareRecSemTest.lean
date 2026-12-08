/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.Hare.CompileSoundRec
import LeanQbe.T.Frontend.Hare.Notation
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard

/-!
# Self & Mutual Recursion Unit Tests for Hare Core (`HareRecSemTest`)

M6 private-import unit test covering `HARE-REC-1`:
1. Self-recursive `fact` via `Module.letRec` / `letrecₕ` (`hare_wf`, `WpRec`, `toT_callsOkRec`,
   `toT_rec_ok`, `toT_semScc`, `toT_semScc_closed`, `toT_budgetSemScc`, `moduleRecOk_stripExits`,
   `moduleEnvSound_of_moduleRecOk`).
2. Mutually recursive `even`/`odd` via `Builders.letRec2` inside a mixed `letFn` + `letRec2`
   telescope (`hare_wf`, `letRec2_intro`, `toT_rec_ok`, `toT_semScc`).
3. Fuel-indexed metatheory (`Expr.WpAt.mono`, `Expr.WpAt.mono_fuel`, `Expr.WpAt.frame`,
   `ClosedModule.Wp.toWpRec`, `Module.WpRec.not_diverge`).
4. Kernel `#assert_std3` audit on all new recursive compiler & metatheory theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecSemTest

open LeanQbe.T (Tup TRel BudgetFn BudgetModule)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

/-! ## 1. Pure Mathematical Reference Functions -/

private def factBV : Nat → BitVec 64
  | 0 => 1#64
  | n + 1 => BitVec.ofNat 64 (n + 1) * factBV n

private def evenNat : Nat → Bool
  | 0 => true
  | n + 1 => !evenNat n

private def oddNat (n : Nat) : Bool := !evenNat n

/-! ## 2. Self-Recursive `fact` via `letrecₕ` / `Module.letRec` -/

/-- Self-recursive `u64` factorial using scoped `letrecₕ` syntax. -/
private def factMod : ClosedModule [([.u64], .u64)] := fun _ _ _ =>
  letrecₕ fact ("fact") (xs : Tup _ [HareTy.u64]) =>
    ifₕ (.var xs.1 ==ₕ u64 0#64) thenₕ u64 1#64
    elseₕ (.var xs.1 *ₕ call1 fact (.var xs.1 -ₕ u64 1#64));
  .export_ (fact, ())

private theorem factMod_wf : factMod.Wf := by
  hare_wf <;> (dsimp only; first | exact .nil | simp [Tup.zip])

/-- Fuel-indexed specification of `fact`: succeeds whenever `n.toNat ≤ k`. -/
private def factSpec : RecFnSpec [.u64] .u64 :=
  fun k (n, ()) m Q _ => n.toNat ≤ k ∧ Q (factBV n.toNat) m

private theorem factMod_wpRec : factMod.WpRec (factSpec, ()) := by
  unfold ClosedModule.WpRec factMod
  refine Module.WpRec.letRec_intro factSpec ?_ ?_
  · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
    dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
      BinOp.wp, HareCmp.evalBits, unwindIfNever, RecFnSpec.below]
    constructor
    · intro heq
      have hn0 : n = 0#64 := of_decide_eq_true heq
      subst hn0
      exact hQ
    · intro hne
      have hpos : 0 < n.toNat := by
        have : n ≠ 0#64 := of_decide_eq_false hne
        have hne0 : n.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have hsub : (n - 1#64).toNat = n.toNat - 1 := by
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
      refine ⟨fun v m' => v = factBV (n.toNat - 1) ∧ m' = m, fun _ _ => False,
        ⟨n.toNat - 1, by omega, by omega, congrArg factBV hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
      rintro v m' ⟨rfl, rfl⟩
      have hstep : n * factBV (n.toNat - 1) = factBV n.toNat := by
        cases hn : n.toNat with
        | zero => omega
        | succ k' =>
            have hbv : n = BitVec.ofNat 64 (k' + 1) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hn ▸ n.isLt), hn]
            simp only [factBV, Nat.add_sub_cancel, hbv]
      rw [hstep]
      exact hQ
  · exact Module.WpRec.export_refl _

private theorem factMod_callsOkRec : LeanQbe.T.LinkRec.CallsOkRec factMod.toT :=
  factMod.toT_callsOkRec factMod_wf

private theorem factMod_toT_rec_ok :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) factMod.toT ∧
      TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
        ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym)
        (factSpec, ()) factMod.exportSyms :=
  factMod.toT_rec_ok factMod_wf factMod_wpRec

private theorem factMod_toT_semScc :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k, FnOk (LeanQbe.T.Env.semScc factMod.toT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 (spec k) sym)
      (factSpec, ()) factMod.exportSyms :=
  factMod.toT_semScc factMod_wf factMod_wpRec

private theorem factMod_toT_semScc_closed :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      FnOk (LeanQbe.T.Env.semScc factMod.toT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 spec.closed sym)
      (factSpec, ()) factMod.exportSyms :=
  factMod.toT_semScc_closed factMod_wf factMod_wpRec

private def factBudgetMod : BudgetModule :=
  { fns := factMod.toT.fns.map (fun fn => { toFn := fn, maxFrame := 64, minEntry := 64 })
    externs := []
    exits := [] }

private theorem factMod_stripExits_and_budget :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k sb, max 64 64 + k * 64 ≤ sb →
        FnOk (LeanQbe.T.BudgetEnv.semScc factBudgetMod (fun _ _ _ _ _ _ _ => False) sb)
          sig.1 sig.2 (spec k) sym)
      (factSpec, ()) factMod.exportSyms := by
  refine factMod.toT_budgetSemScc factBudgetMod (base := 64) (step := 64)
    factMod_wf factMod_wpRec ?_ rfl ?_
  · simp [factBudgetMod, BudgetModule.toModule, List.map_map, Function.comp_def]
  · intro bfn hmem
    simp only [factBudgetMod, List.mem_map] at hmem
    obtain ⟨_, _, rfl⟩ := hmem
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem factMod_stripExits_ok :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False)
        { factMod.toT with exits := [] } := by
  obtain ⟨Γrec, hM, _⟩ := factMod_toT_rec_ok
  exact ⟨Γrec, moduleRecOk_stripExits hM (by decide)⟩

private theorem factMod_moduleEnvSound :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.ModuleEnvSound
        (LeanQbe.T.LinkRec.Env.ofModuleRec factMod.toT Γrec (fun _ _ _ _ _ _ _ => False))
        factMod.toT := by
  obtain ⟨Γrec, hM, _⟩ := factMod_toT_rec_ok
  exact ⟨Γrec, moduleEnvSound_of_moduleRecOk hM rfl⟩

/-! ## 3. Mutually Recursive `even`/`odd` in Mixed `letFn` + `letRec2` Telescope -/

/-- Mixed telescope: acyclic `letFn` helper (`dec1`) + mutually recursive `letRec2`
(`even`, `odd`). -/
private def evenOddMod : ClosedModule [([.u64], .bool), ([.u64], .bool)] := fun _ _ _ =>
  .letFn (as := [.u64]) (r := .u64) "dec1" (fun xs => .var xs.1 -ₕ u64 1#64) fun dec1 =>
    letRec2 (as₁ := [.u64]) (as₂ := [.u64]) (r₁ := .bool) (r₂ := .bool) "even" "odd"
      (fun _ odd xs =>
        ifₕ (.var xs.1 ==ₕ u64 0#64) thenₕ bool_ true
        elseₕ call1 odd (call1 dec1 (.var xs.1)))
      (fun even _ xs =>
        ifₕ (.var xs.1 ==ₕ u64 0#64) thenₕ bool_ false
        elseₕ call1 even (call1 dec1 (.var xs.1)))
      (fun even odd => .export_ (even, odd, ()))

private theorem evenOddMod_wf : evenOddMod.Wf := by
  hare_wf
  all_goals dsimp only; first | exact .nil | exact .cons (by simp [Tup.zip]) .nil | simp [Tup.zip]

private def dec1Spec : RecFnSpec [.u64] .u64 :=
  fun _ (n, ()) m Q _ => Q (n - 1#64) m

private def evenSpec : RecFnSpec [.u64] .bool :=
  fun k (n, ()) m Q _ => n.toNat ≤ k ∧ Q (evenNat n.toNat) m

private def oddSpec : RecFnSpec [.u64] .bool :=
  fun k (n, ()) m Q _ => n.toNat ≤ k ∧ Q (oddNat n.toNat) m

private theorem evenOddMod_wpRec : evenOddMod.WpRec (evenSpec, oddSpec, ()) := by
  unfold ClosedModule.WpRec evenOddMod
  refine ⟨dec1Spec, ?_, ?_⟩
  · intro k ⟨n, ()⟩ m Q A hQ
    exact hQ
  · refine Module.WpRec.letRec2_intro evenSpec oddSpec ?_ ?_ ?_
    · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
      dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
        BinOp.wp, HareCmp.evalBits, unwindIfNever, RecFnSpec.below]
      constructor
      · intro heq
        have hn0 : n = 0#64 := of_decide_eq_true heq
        subst hn0
        exact hQ
      · intro hne
        have hpos : 0 < n.toNat := by
          have : n ≠ 0#64 := of_decide_eq_false hne
          have hne0 : n.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have hsub : (n - 1#64).toNat = n.toNat - 1 := by
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
        refine ⟨fun v m' => v = n - 1#64 ∧ m' = m, fun _ _ => False,
          ⟨0, by omega, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro v m' ⟨rfl, rfl⟩
        refine ⟨fun b m'' => b = oddNat (n.toNat - 1) ∧ m'' = m', fun _ _ => False,
          ⟨n.toNat - 1, by omega, by omega, congrArg oddNat hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro b m'' ⟨rfl, rfl⟩
        have hstep : oddNat (n.toNat - 1) = evenNat n.toNat := by
          cases hn : n.toNat with
          | zero => omega
          | succ k' => simp [oddNat, evenNat]
        rw [hstep]
        exact hQ
    · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
      dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
        BinOp.wp, HareCmp.evalBits, unwindIfNever, RecFnSpec.below]
      constructor
      · intro heq
        have hn0 : n = 0#64 := of_decide_eq_true heq
        subst hn0
        exact hQ
      · intro hne
        have hpos : 0 < n.toNat := by
          have : n ≠ 0#64 := of_decide_eq_false hne
          have hne0 : n.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have hsub : (n - 1#64).toNat = n.toNat - 1 := by
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
        refine ⟨fun v m' => v = n - 1#64 ∧ m' = m, fun _ _ => False,
          ⟨0, by omega, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro v m' ⟨rfl, rfl⟩
        refine ⟨fun b m'' => b = evenNat (n.toNat - 1) ∧ m'' = m', fun _ _ => False,
          ⟨n.toNat - 1, by omega, by omega, congrArg evenNat hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro b m'' ⟨rfl, rfl⟩
        have hstep : evenNat (n.toNat - 1) = oddNat n.toNat := by
          cases hn : n.toNat with
          | zero => omega
          | succ k' => simp [oddNat, evenNat]
        rw [hstep]
        exact hQ
    · exact Module.WpRec.export_refl _

private theorem evenOddMod_toT_rec_ok :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) evenOddMod.toT ∧
      TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
        ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym)
        (evenSpec, oddSpec, ()) evenOddMod.exportSyms :=
  evenOddMod.toT_rec_ok evenOddMod_wf evenOddMod_wpRec

private theorem evenOddMod_toT_semScc :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k, FnOk (LeanQbe.T.Env.semScc evenOddMod.toT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 (spec k) sym)
      (evenSpec, oddSpec, ()) evenOddMod.exportSyms :=
  evenOddMod.toT_semScc evenOddMod_wf evenOddMod_wpRec

/-! ## 4. Metatheory Checks (`WpAt.{mono,mono_fuel,frame}`, `toWpRec`, `not_diverge`) -/

private theorem wpAt_mono_and_frame_check (S : RecFnSpec [.u64] .u64)
    {F : Mem 64 → Prop} (hSf : RecFnFrame F [.u64] .u64 S S)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {Q₁ Q₂ : Post .u64}
    (hQ : ∀ v m, Q₁ v m → Q₂ v m) {m M : Mem 64}
    (hw : Expr.WpAt k₁ [] Q₁ Q₁ (fun _ _ => False) (call1 (retTy := .u64) S (u64 3#64)) m)
    (hm : (Eq m ⋆ F) M) :
    Expr.WpAt k₂ [] (fun v M' => (Q₂ v ⋆ F) M') (fun v M' => (Q₂ v ⋆ F) M')
      (fun _ _ => False) (call1 (retTy := .u64) S (u64 3#64)) M := by
  have hsimMono : Expr.Sim ValEq LabelMono RecFnMono
      (call1 (retTy := .u64) S (u64 3#64)) (call1 (retTy := .u64) S (u64 3#64)) :=
    .call (fun _ _ _ _ _ h => h) (.cons (.const _) .nil)
  have hsimFrame : Expr.Sim ValEq (LabelFrame F) (RecFnFrame F)
      (call1 (retTy := .u64) S (u64 3#64)) (call1 (retTy := .u64) S (u64 3#64)) :=
    .call hSf (.cons (.const _) .nil)
  have h1 := Expr.WpAt.mono hsimMono hk hQ hQ (fun _ _ h => h) hw
  have h2 := Expr.WpAt.mono_fuel hsimMono (Nat.le_refl k₂) .nil h1
  have h3 := Expr.WpAt.frame hsimFrame k₂ h2 hm
  exact Expr.WpAt.mono hsimMono (Nat.le_refl k₂) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => by
      rw [LeanQbe.T.sep_iff] at h
      obtain ⟨_, _, _, _, hF, _⟩ := h
      exact hF) h3

/-- Acyclic module embedding `ClosedModule.Wp.toWpRec`. -/
private def addOneMod : ClosedModule [([.u64], .u64)] := fun _ _ _ =>
  .letFn (as := [.u64]) (r := .u64) "inc" (fun xs => .var xs.1 +ₕ u64 1#64) fun inc =>
  .letFn (as := [.u64]) (r := .u64) "inc2" (fun xs => call1 inc (call1 inc (.var xs.1))) fun inc2 =>
  .export_ (inc2, ())

private theorem addOneMod_wf : addOneMod.Wf := by
  hare_wf <;> (dsimp only; first | exact .nil | simp)

private def inc2Spec : FnSpec [.u64] .u64 :=
  fun (n, ()) m Q _ => Q (n + 1#64 + 1#64) m

private theorem addOneMod_toWpRec :
    ∃ d : Nat, addOneMod.WpRec (FnTup.liftAt d (inc2Spec, ())) := by
  apply ClosedModule.Wp.toWpRec addOneMod_wf
  unfold ClosedModule.Wp addOneMod Module.Wp
  refine ⟨fun (n, ()) m Q _ => Q (n + 1#64) m, fun _ _ _ _ h => h, ?_⟩
  refine ⟨inc2Spec, ?_, ?_⟩
  · intro ⟨n, ()⟩ m Q A hQ
    dsimp only [Func.wpBody, Expr.Wp, ExprList.Wp, unwindIfNever]
    exact ⟨fun v m' => v = n + 1#64 ∧ m' = m, fun _ _ => False, ⟨rfl, rfl⟩,
      fun v m' ⟨hv, hm⟩ => ⟨fun v' m'' => v' = n + 1#64 + 1#64 ∧ m'' = m, fun _ _ => False,
        by subst hv; subst hm; exact ⟨rfl, rfl⟩, fun _ _ ⟨hv', hm'⟩ => hv' ▸ hm' ▸ hQ,
        fun _ _ h => h.elim⟩,
      fun _ _ h => h.elim⟩
  · exact Module.Wp.export_refl _

/-- Divergence impossibility via `Module.WpRec.not_diverge`. -/
private theorem diverge_impossible (S : RecFnSpec [] .u64)
    (h : Module.WpRec
      (Module.letRec (V := Val) (L := Label) (F := RecFnSpec) (exports := [([], .u64)])
        "loop" (fun f _ => .call f .nil) (fun f => .export_ (f, ()))) (S, ())) :
    ∀ k m Q A, ¬ S k () m Q A :=
  fun k m Q A => Module.WpRec.not_diverge "loop" h k () m Q A

/-! ## 5. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_callsOkRec
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_rec_ok_with
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_rec_ok
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_semScc
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_semScc_closed
#assert_std3 LeanQbe.T.Frontend.Hare.moduleRecOk_stripExits
#assert_std3 LeanQbe.T.Frontend.Hare.moduleRecOk_le_budgetSemScc
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.toT_budgetSemScc
#assert_std3 LeanQbe.T.Frontend.Hare.moduleEnvSound_of_moduleRecOk
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.WpAt.mono
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.WpAt.mono_fuel
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.WpAt.frame
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.Wp.toWpRec
#assert_std3 LeanQbe.T.Frontend.Hare.Module.WpRec.not_diverge
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_callsOkRec
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_toT_rec_ok
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_toT_semScc
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_toT_semScc_closed
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_stripExits_and_budget
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_stripExits_ok
#assert_std3 LeanQbeTest.T.HareRecSemTest.factMod_moduleEnvSound
#assert_std3 LeanQbeTest.T.HareRecSemTest.evenOddMod_toT_rec_ok
#assert_std3 LeanQbeTest.T.HareRecSemTest.evenOddMod_toT_semScc
#assert_std3 LeanQbeTest.T.HareRecSemTest.wpAt_mono_and_frame_check
#assert_std3 LeanQbeTest.T.HareRecSemTest.addOneMod_toWpRec
#assert_std3 LeanQbeTest.T.HareRecSemTest.diverge_impossible

end LeanQbeTest.T.HareRecSemTest
