/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKit
import LeanQbe.T.Module
import LeanQbe.T.Notation
import LeanQbe.T.Target
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard

/-!
# Core IR, `WP`, `Wf`, `Module`, `TFlat`, `Target.TablesOk`, & `fcall_tbl` Tests (`IC-1`)

Verifies the upward-closed `IC-1` core foundation for verified indirect jump-table calls
(`Expr.callTable` / `TFlat.callTable`, `<= std3`):
1. `CallTable` structural equality (`CallTable.beq_iff_eq`).
2. `tqbe` `call_table ⟨tbl⟩[%idx](args)` notation (value-returning and void forms),
   `Func.wf_of_reify` (`t_wf_reify`), `t_wf_tac`, `Func.checkTFlat`, and `Func.renorm_spec`.
3. Acyclic `Module.checkAcyclic`, `Module.moduleOk_of_checkAcyclic`, `ModuleOk.ofModule`,
   `wp_env_agree_of_callsOk`, and negative rejection of cyclic `callTable` modules.
4. `TFlatShiftKit.shiftTFlat` / `shiftLabelsTFlat` on `.callTable`.
5. Behavioral `Target.TablesOk` (`Target.TablesOk_nil`) and `FrameIsa` default fields.
6. `Env.HasUniformTable` / `Env.HasTable.of_sat` and 1-step `FrameCalc` `fcall_tbl` framing
   (auto-resolved and explicit hypothesis forms) across memory cells (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

namespace LeanQbeTest.T.CallTableCoreTest

/-! ## 1. `CallTable` & `tqbe` `call_table` syntax + `Wf` / `TFlat` reification -/

def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩

example : CallTable.beq arithTbl arithTbl = true := rfl
example : CallTable.beq arithTbl ⟨"arith_tbl", ["fn_inc"]⟩ = false := rfl

tqbe_def fnInc : Func [i64] [i64] := tqbe(%x:l) {
  %y =l add %x, 1:l
  ret %y
}

tqbe_def fnDec : Func [i64] [i64] := tqbe(%x:l) {
  %y =l sub %x, 1:l
  ret %y
}

tqbe_def dispatchArith : Func [i32, i64] [i64] := tqbe(%tag:w, %x:l) {
  %r =l call_table ⟨arithTbl⟩[%tag](%x)
  ret %r
}

noncomputable def fnIncFn : Fn := ⟨"fn_inc", [i64], [i64], fnInc⟩
noncomputable def fnDecFn : Fn := ⟨"fn_dec", [i64], [i64], fnDec⟩
noncomputable def dispatchArithFn : Fn := ⟨"dispatch_arith", [i32, i64], [i64], dispatchArith⟩

theorem fnInc_wf : fnInc.Wf := by t_wf_reify
theorem fnDec_wf : fnDec.Wf := by t_wf_reify
theorem dispatchArith_wf : dispatchArith.Wf := by t_wf_reify

theorem dispatchArith_wf_tac : dispatchArith.Wf := by t_wf_tac

example : dispatchArith.checkTFlat = true := rfl

theorem dispatchArith_renorm_spec (Γ : Env) (tag : BitVec 32) (x : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : Func.wp Γ dispatchArith (tag, x, ()) m Q X) :
    Func.wp Γ (Func.renorm dispatchArith) (tag, x, ()) m Q X :=
  Func.renorm_spec dispatchArith_wf h

/-! ## 2. Acyclic `ModuleOk` + negative cyclic `callTable` rejection -/

noncomputable def arithMod : Module :=
  { fns := [fnIncFn, fnDecFn, dispatchArithFn] }

example : arithMod.checkAcyclic = true := rfl

def arithEnv : Env :=
  Env.ofTable
    [ SpecEntry.ofFn fnIncFn (fun (x, ()) m Q _ => Q (x + 1#64, ()) m)
    , SpecEntry.ofFn fnDecFn (fun (x, ()) m Q _ => Q (x - 1#64, ()) m)
    , SpecEntry.ofFn dispatchArithFn (fun (tag, x, ()) m Q _ =>
        (tag = 0#32 ∧ Q (x + 1#64, ()) m) ∨ (tag = 1#32 ∧ Q (x - 1#64, ()) m))
    ]

theorem arithMod_ok : ModuleOk arithEnv arithMod := by
  refine Module.moduleOk_of_checkAcyclic rfl ?_ ?_
  · intro fn hfn
    simp only [arithMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · exact fnInc_wf
    · exact fnDec_wf
    · exact dispatchArith_wf
  · intro fn hfn xs m Q X hspec
    simp only [arithMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · rcases xs with ⟨x, ⟨⟩⟩
      simp only [arithEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        fnIncFn] at hspec
      rcases hspec with ⟨_, hq⟩ | ⟨hne, _⟩
      · exact hq
      · exact absurd ⟨trivial, trivial, trivial⟩ hne
    · rcases xs with ⟨x, ⟨⟩⟩
      simp only [arithEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        fnIncFn, fnDecFn] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨_, hq⟩ | ⟨hne, _⟩⟩
      · exact absurd h1.1 (by decide)
      · exact hq
      · exact absurd ⟨trivial, trivial, trivial⟩ hne
    · rcases xs with ⟨tag, x, ⟨⟩⟩
      simp only [arithEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        fnIncFn, fnDecFn, dispatchArithFn] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, ⟨_, hq⟩ | ⟨hne, _⟩⟩⟩
      · exact absurd h1.1 (by decide)
      · exact absurd h2.1 (by decide)
      · rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · refine ⟨"fn_inc", rfl, fun (r, ()) m' => r = x + 1#64 ∧ m' = m, X, ?_, ?_, ?_⟩
          · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          · rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hq
          · intro _ _ _ _ hx; exact hx
        · refine ⟨"fn_dec", rfl, fun (r, ()) m' => r = x - 1#64 ∧ m' = m, X, ?_, ?_, ?_⟩
          · refine Or.inr ⟨fun h => absurd h.1 (by decide),
              Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
          · rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hq
          · intro _ _ _ _ hx; exact hx
      · exact absurd ⟨trivial, trivial, trivial⟩ hne

theorem arithMod_ofModule_ok : ModuleOk (Env.ofModule arithMod arithEnv) arithMod :=
  arithMod_ok.ofModule

def selfTbl : CallTable := ⟨"self_tbl", ["self_tbl_fn"]⟩

def selfTblFn : Fn :=
  ⟨"self_tbl_fn", [i32], [],
    fun _ _ (i, ()) => .callTable selfTbl (as := [i32]) (bs := []) (.var i) (.var i, ())
      fun _ => .ret ()⟩

example : ({ fns := [selfTblFn] } : Module).checkAcyclic = false := rfl

theorem selfTbl_not_moduleOk (Γ : Env) :
    ¬ ModuleOk Γ { fns := [selfTblFn] } := fun hM => by
  have ⟨_, hcalls, _⟩ := hM.fnsOk [] selfTblFn [] rfl
  simp [Fn.callsOk, selfTblFn, selfTbl, Expr.callsOk] at hcalls

/-! ## 3. `TFlatShiftKit` on `.callTable` -/

example :
    TFlatShiftKit.shiftTFlat 0 2
      (TFlat.callTable (rs := [i64]) arithTbl (as := [i64]) [i64]
        (.var 0) (.var 1, ()) (.ret (.var 0, ()))) =
    TFlat.callTable (rs := [i64]) arithTbl (as := [i64]) [i64]
      (.var 2) (.var 3, ()) (.ret (.var 0, ())) := by
  rw [TFlatShiftKit.shiftTFlat.eq_def]; dsimp only
  rw [TFlatShiftKit.shiftTFlat.eq_def]; rfl

example :
    TFlatShiftKit.shiftLabelsTFlat 0 3
      (TFlat.callTable (rs := []) arithTbl (as := [i64]) [i64] (.var 0) (.var 1, ())
        (.jump (ts := []) 0 ())) =
    TFlat.callTable (rs := []) arithTbl (as := [i64]) [i64] (.var 0) (.var 1, ())
      (.jump (ts := []) 3 ()) := by
  rw [TFlatShiftKit.shiftLabelsTFlat.eq_def]; dsimp only
  rw [TFlatShiftKit.shiftLabelsTFlat.eq_def]; rfl

/-! ## 4. `Target.TablesOk_nil` -/

theorem tablesOk_nil_demo (T : Target) (h : T.mach.Host) : T.TablesOk h [] :=
  T.TablesOk_nil h

/-! ## 5. `Env.HasUniformTable` & 1-step `FrameCalc` `fcall_tbl` demo -/

def bumpTbl : CallTable := ⟨"bump_tbl", ["bump_v0", "bump_v1"]⟩

/-- Uniform contract for polymorphic `bump_tbl`: reads/updates a 64-bit cell at `p` by `+ delta`. -/
def bumpSpec (delta : BitVec 64) : Spec [i64] [i64] :=
  fun (p, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 p v ⋆ R) m ∧
      ∀ m', (cell64 p (v + delta) ⋆ R) m' → Q (v + delta, ()) m'

tqbe_def callBumpClient : Func [i32, i64, i64] [i64] := tqbe(%tag:w, %p:l, %q:l) {
  %r =l call_table ⟨bumpTbl⟩[%tag](%p)
  %s =l load %q
  %out =l add %r, %s
  ret %out
}

theorem callBumpClient_wf : callBumpClient.Wf := by t_wf_reify

theorem callBumpClient_spec_explicit (Γ : Env) (delta : BitVec 64)
    (hTbl : Γ.HasUniformTable bumpTbl (bumpSpec delta))
    (tag : BitVec 32) (p q v w : BitVec 64) (m : Mem 64) (R : Mem 64 → Prop)
    (htag : tag.toNat < 2)
    (hm : (cell64 p v ⋆ cell64 q w ⋆ R) m) :
    Func.wp Γ callBumpClient (tag, p, q, ()) m
      (fun (res, ()) m' => res = (v + delta) + w ∧ (cell64 p (v + delta) ⋆ cell64 q w ⋆ R) m')
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, callBumpClient]
  sym =>
    fcall_tbl hTbl
    · fsteps
      framecalc
    · exact htag

theorem callBumpClient_spec_auto (Γ : Env) (delta : BitVec 64)
    (hTbl : Γ.HasUniformTable bumpTbl (bumpSpec delta))
    (tag : BitVec 32) (p q v w : BitVec 64) (m : Mem 64) (R : Mem 64 → Prop)
    (htag : tag.toNat < 2)
    (hm : (cell64 p v ⋆ cell64 q w ⋆ R) m) :
    Func.wp Γ callBumpClient (tag, p, q, ()) m
      (fun (res, ()) m' => res = (v + delta) + w ∧ (cell64 p (v + delta) ⋆ cell64 q w ⋆ R) m')
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, callBumpClient]
  sym =>
    fcall_tbl
    · fsteps
      framecalc
    · exact htag

/-! ## 6. `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.CallTableCoreTest.dispatchArith_wf
#assert_std3 LeanQbeTest.T.CallTableCoreTest.dispatchArith_wf_tac
#assert_std3 LeanQbeTest.T.CallTableCoreTest.dispatchArith_renorm_spec
#assert_std3 LeanQbeTest.T.CallTableCoreTest.arithMod_ok
#assert_std3 LeanQbeTest.T.CallTableCoreTest.arithMod_ofModule_ok
#assert_std3 LeanQbeTest.T.CallTableCoreTest.selfTbl_not_moduleOk
#assert_std3 LeanQbeTest.T.CallTableCoreTest.tablesOk_nil_demo
#assert_std3 LeanQbeTest.T.CallTableCoreTest.callBumpClient_wf
#assert_std3 LeanQbeTest.T.CallTableCoreTest.callBumpClient_spec_explicit
#assert_std3 LeanQbeTest.T.CallTableCoreTest.callBumpClient_spec_auto

end LeanQbeTest.T.CallTableCoreTest
