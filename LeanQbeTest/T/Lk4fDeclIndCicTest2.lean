/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.Cert
import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
import LeanQbeTest.T.Lk4fDeclIndCicTestBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
meta import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
meta import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave 4f Track 4f-B Companion Non-Vacuity Witnesses (`InductiveCicBridge` & Phase 2 Nested)

Arch-free (`0` X64/Arm64 imports, `<= std3`, `0` `sorry`, `0` custom axioms) concrete
finite-`Mem 64` non-vacuity witnesses complementing `Lk4fDeclIndCicTest.lean`:
1. **Direct `InductiveCicBridge` witnesses (`Γext := False`, `Ψ := False`, ZERO mocks!)**:
   - `nv_ind_add_core_cic_sound_bounded` & `nv_ind_add_core_cic_sound_unbounded` directly
     instantiating `lk_ind_add_core_cic_sound_{bounded,unbounded}` inside `600`-fn
     `lkAddDeclIndFullMod` (executing compiled `lk_ind_add_core` → `lean__add_inductive_core` →
     `lk_is_scalar` → `lk_decl_kind` on a concrete non-inductive header, returning `rc = 2#32`).
   - `nv_env_add_inductive_cic_sound_bounded` & `nv_env_add_inductive_cic_sound_unbounded`
     directly instantiating `lk_env_add_inductive_cic_sound_{bounded,unbounded}` inside `600`-fn
     `lkAddDeclIndFullMod` (executing compiled `lk_env_add_inductive` → `lean__env_add_inductive`,
     returning `rc = 2#32`).
2. **Direct `DeclCicBridge` zero-mock `mutualDefnDecl` witness (`Γext := False`, `Ψ := False`)**:
   - `nv_mutual_rejects_safe_cic_sound_bounded` directly instantiating
     `lk_env_add_decl_cic_sound_bounded` on `mutualDefnDecl [nvLkIdBoolDefn]` (`safety = .safeDef`)
     genuinely walking `lkLeanAddMutualSpec_rejects_safe` (`rc = 13#32`, `m' = m0`).
3. **Direct Phase 2 Nested-Inductive `rc = 0#32` witnesses (`RoseTree (List RoseTree)`)**:
   - `nv_nested_rosetree_cic_sound_bounded` (`0` extra hyps beyond `std3`!) &
     `nv_nested_rosetree_cic_sound_unbounded` (parametric only in `OmegaInaccessible`), starting
     from `env1 := vFalseDecl.addInduct cicEmpty` (with `False` declared!), directly instantiating
     `lk_env_add_decl_nested_sound_{bounded,unbounded}` with `rc = 0#32` and proving
     `WFStd3B (≤ 8)` / `WFStd3StdHooks`, `auxEnv.Closed`, AND **`¬ HasType ... auxEnv ... False`**
     on the eliminated auxiliary environment `auxEnv` WITHOUT demanding `TrEnv' lkenv' auxEnv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fDeclIndCicTest2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbeTest.T.Lk4fDeclIndCicTest
open scoped LeanQbe.T.FC

/-! ## 1. Compile-Time Arch-Isolation Gate (`0` X64 / Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "Lk4fDeclIndCicTest2"
  checkEnvNoX64 "Lk4fDeclIndCicTest2"
end

/-! ## 2. Shared Closed-Module Helpers (`Γ0 := False`, `Ψ0 := False`) -/

private abbrev Γ0 : Env := fun _ _ _ _ _ _ _ => False
private abbrev Ψ0 : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False

private theorem hΨ0m : ∀ ro, CodeSpecMono (Ψ0 ro) := fun _ _ _ _ _ _ _ _ h _ => False.elim h

private theorem hcs0 :
    CodeSpec.Conforms RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty) :=
  fun _ _ hp => nomatch hp

private def emptyHeapDen : LkHeapDen :=
  { denName := fun _ _ _ => False
  , denLps := fun _ p lps => lps = [] ∧ p = 1#64
  , denExpr := fun _ _ _ => False
  , denVExpr := fun _ _ _ => False
  , denLctx := fun _ p Δ => Δ = .empty ∧ p = 1#64
  , denEnv := fun m envP lkenv =>
      envP = 0x3000#64 ∧ lkenv = {} ∧
      ∃ R, (LeanObjHdr.bytesRep.atPtr 0x4000#64 ⟨0#32, 16#16, 1#8, 0#8⟩ ⋆ R) m }

private def emptyAddrs : LkTcCallbackAddrs :=
  { checkFn := 0xA000#64, ensureSortFn := 0xA008#64, isPropFn := 0xA010#64
  , isDefEqFn := 0xA018#64, addIndFn := 0xA020#64, tcCtx := 0x8000#64
  , indWhnfFn := 0xA028#64, indInferFn := 0xA030#64, indCheckFn := 0xA038#64
  , indEnsSortFn := 0xA040#64, indEnsTypeFn := 0xA048#64, indIsDefEqFn := 0xA050#64
  , indTcCtx := 0x8000#64 }

private theorem emptyTcSoundB (bud : VBudget) (den : LkHeapDen) (env : CicEnv) (lkenv : LkEnv) :
    TcSoundOpsB (fun k => k ≤ 8) bud (fun _ => True) den emptyAddrs (Ψ0 RoState.empty)
      env lkenv 0x3000#64 :=
  { toTcSoundOps :=
      { codeSpec_mono := hΨ0m RoState.empty
      , check_sound := fun _ _ _ _ _ _ _ h => False.elim h
      , ensure_sort_sound := fun _ _ _ _ _ _ h => False.elim h
      , is_prop_sound := fun _ _ _ h => False.elim h
      , is_def_eq_sound := fun _ _ _ _ _ _ h => False.elim h
      , whnf_sound := fun _ _ _ _ h => False.elim h
      , ind_check_sound := fun _ _ _ _ h => False.elim h
      , ind_is_def_eq_sound := fun _ _ _ _ _ h => False.elim h }
  , check_bounded := fun _ _ _ _ _ _ _ h => False.elim h
  , is_def_eq_bounded := fun _ _ _ _ _ _ h => False.elim h }

private theorem hdr_eq_of_mem {a : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr a h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr a h2 ⋆ R2) m) : h1 = h2 := by
  rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm1 hm2
  have hw : h1.toWord = h2.toWord :=
    Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))
  have hEq := congrArg LeanObjHdr.fromWord hw
  simpa only [LeanObjHdr.fromWord_toWord] using hEq

private theorem cell64_eq_of_mem {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (cell64 a v1 ⋆ R1) m) (hm2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem cell32_eq_of_mem {a : BitVec 64} {v1 v2 : BitVec 32} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (cell (t := i32) a v1 ⋆ R1) m)
    (hm2 : (cell (t := i32) a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) hm1).symm.trans (loadVal_cell (by decide) hm2))

private theorem cell8_eq_of_mem {a : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (cell (t := i8) a v1 ⋆ R1) m)
    (hm2 : (cell (t := i8) a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) hm1).symm.trans (loadVal_cell (by decide) hm2))

private theorem mk_noninduct_mem :
    ∃ m0 : Mem 64, (LeanObjHdr.bytesRep.atPtr 0x4000#64 ⟨0#32, 16#16, 1#8, 0#8⟩ ⋆ emp) m0 := by
  have hReg : (region 0x4000#64 8 ⋆ emp) ((List.replicate 8 0).At 0x4000#64) := by
    rw [sep_emp]; exact ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  exact putHdr ⟨0#32, 16#16, 1#8, 0#8⟩ hReg

private theorem ofTable_notin {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost}
    (hni : f ∉ tbl.map (·.name)) (h0 : Env.ofTable tbl f as bs xs m0 Q0 X0) : False := by
  induction tbl with
  | nil => exact h0
  | cons e es ih =>
    rcases h0 with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact hni (by simp [h1])
    · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

private theorem indWp5_envFold_last (Γ₀ : Env)
    (pre : List LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.EnvStep)
    (s : LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.EnvStep) :
    LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envFold Γ₀ (pre ++ [s]) =
      LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envBind
        (LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envFold Γ₀ pre)
        s.fn.name s.fn.as s.fn.rs
        (s.mkSpec (LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envFold Γ₀ pre)) := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-! ## 3. Direct Zero-Mock Witnesses for `lk_ind_add_core_cic_sound_{bounded,unbounded}` -/

private theorem ind_add_core_enter_noninduct {m : Mem 64} {Q : Post [i32]}
    (hHdr : ∃ R, (LeanObjHdr.bytesRep.atPtr 0x4000#64 ⟨0#32, 16#16, 1#8, 0#8⟩ ⋆ R) m)
    (hQ : Q (2#32, ()) m) :
    lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#64, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False) := by
  refine lkFullLayer3Base_sub_fullEnv Γ0 Ψ0 hΨ0m RoState.empty _ _ _ _ _ _ _ ?_
  refine ⟨Q, fun _ _ _ _ => False, Or.inl (Or.inr ?_), fun _ _ h => h, fun _ _ _ _ h => h⟩
  dsimp only [lkIndFullEnv]
  have hSpLast : lkIndSteps (Ψ0 RoState.empty) =
      (lkIndSteps (Ψ0 RoState.empty)).take 42 ++
        [⟨lk_ind_add_core, fun Γ =>
          lkIndAddCoreSpec (cSpec Γ "lean__add_inductive_core" t6 tExpV)⟩] := rfl
  rw [hSpLast, indWp5_envFold_last]
  dsimp only [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envBind, lk_ind_add_core]
  simp only [and_self, ↓reduceDIte]
  refine ⟨Q, ?_, fun _ _ h => h⟩
  dsimp only [lkIndAddCoreSpec, lkCps, cSpec, cCall]
  rw [ite_eq_right (by decide : ¬ (0x1000#64 : BitVec 64) = 0#64)]
  have hSpPrev : (lkIndSteps (Ψ0 RoState.empty)).take 42 =
      (lkIndSteps (Ψ0 RoState.empty)).take 41 ++
        [⟨lean__add_inductive_core, fun Γ =>
          lkAddInductiveCoreSpec (cSpec Γ "lk_ind_state_new" t6 t1)
            (cSpec Γ "lean__add_inductive_fn__run" t2 tExpV)⟩] := rfl
  refine ⟨_, ?_, fun _ _ h => h⟩
  rw [hSpPrev, indWp5_envFold_last]
  dsimp only [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envBind, lean__add_inductive_core]
  simp only [and_self, ↓reduceDIte]
  refine ⟨_, ?_, fun _ _ h => h⟩
  dsimp only [lkAddInductiveCoreSpec, lkCps, lkIsScalarSpec, lkObjTagSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  rcases hHdr with ⟨R, hR⟩
  refine ⟨⟨0#32, 16#16, 1#8, 0#8⟩, R, hR, ?_⟩
  rw [ite_eq_left (by decide : (0#8 : BitVec 8).setWidth 32 ≠ 6#32)]
  exact hQ

private theorem ind_add_core_noninduct_extract {m : Mem 64} {Q : Post [i32]}
    (hHdr : ∃ R, (LeanObjHdr.bytesRep.atPtr 0x4000#64 ⟨0#32, 16#16, 1#8, 0#8⟩ ⋆ R) m)
    (hPre : lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#64, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False)) : Q (2#32, ()) m := by
  dsimp only [lkAddDeclIndFullEnv] at hPre
  have hniTail : "lk_ind_add_core" ∉
      (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)).map
        (·.fn.name) := by
    have hEq : (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γ0 Ψ0 RoState.empty)
        (Ψ0 RoState.empty)).map (·.fn.name) = lkQuotAddDeclTailFns.map Fn.name := by
      change (lkQuotAddDeclCoreSteps _ _).map (Fn.name ∘ EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [envFold_notin _ _ "lk_ind_add_core" _ _ hniTail] at hPre
  rcases hPre with ⟨Q1, X1, hL2, hQ1, _⟩
  have hL1 : ∃ Q2 X2, lkFullLayer1Env Γ0 Ψ0 RoState.empty "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#64, 0x7000#64, ()) m Q2 X2 ∧
      ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL2 with h1 | hN
    · exact ⟨Q1, X1, h1, fun _ _ h => h⟩
    · dsimp only [lkIndNestedAllEnv] at hN
      have hniN : "lk_ind_add_core" ∉ (lkIndNestedAllSteps (Ψ0 RoState.empty)).map (·.fn.name) := by
        have hEq : (lkIndNestedAllSteps (Ψ0 RoState.empty)).map (·.fn.name) =
            lkIndNested_fns.map Fn.name := by
          change (lkIndNestedAllSteps _).map (Fn.name ∘ EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [envFold_notin _ _ "lk_ind_add_core" _ _ hniN] at hN
      rcases hN with ⟨Q2, ⟨_, h1⟩, hQ2⟩; exact ⟨Q2, _, h1, hQ2⟩
  rcases hL1 with ⟨Q2, X2, hL1e, hQ2⟩
  have hInd : lkIndFullEnv (lkFullBase0Env Γ0) Ψ0 RoState.empty "lk_ind_add_core"
      [i64, i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#64, 0x7000#64, ()) m Q2 X2 := by
    rcases hL1e with hB0 | hI
    · rcases hB0 with h1 | h2 | h3 | h4 | h5 | h6 | ⟨_, hF⟩
      · exact False.elim (ofTable_notin (by decide +kernel) h1)
      · exact False.elim (ofTable_notin (by decide +kernel) h2)
      · exact False.elim (ofTable_notin (by decide +kernel) h3)
      · exact False.elim (ofTable_notin (by decide +kernel) h4)
      · exact False.elim (ofTable_notin (by decide +kernel) h5)
      · exact False.elim (ofTable_notin (by decide +kernel) h6)
      · exact False.elim hF
    · exact hI
  dsimp only [lkIndFullEnv] at hInd
  have hSpLast : lkIndSteps (Ψ0 RoState.empty) =
      (lkIndSteps (Ψ0 RoState.empty)).take 42 ++
        [⟨lk_ind_add_core, fun Γ =>
          lkIndAddCoreSpec (cSpec Γ "lean__add_inductive_core" t6 tExpV)⟩] := rfl
  rw [hSpLast, indWp5_envFold_last] at hInd
  dsimp only [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envBind, lk_ind_add_core] at hInd
  simp only [and_self, ↓reduceDIte] at hInd
  rcases hInd with ⟨Q3, hCore, hQ3⟩
  dsimp only [lkIndAddCoreSpec, lkCps, cSpec, cCall] at hCore
  rw [ite_eq_right (by decide : ¬ (0x1000#64 : BitVec 64) = 0#64)] at hCore
  rcases hCore with ⟨Q4, hCore2, hQ4⟩
  have hSpPrev : (lkIndSteps (Ψ0 RoState.empty)).take 42 =
      (lkIndSteps (Ψ0 RoState.empty)).take 41 ++
        [⟨lean__add_inductive_core, fun Γ =>
          lkAddInductiveCoreSpec (cSpec Γ "lk_ind_state_new" t6 t1)
            (cSpec Γ "lean__add_inductive_fn__run" t2 tExpV)⟩] := rfl
  rw [hSpPrev, indWp5_envFold_last] at hCore2
  dsimp only [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envBind,
    lean__add_inductive_core] at hCore2
  simp only [and_self, ↓reduceDIte] at hCore2
  rcases hCore2 with ⟨Q5, hBody, hQ5⟩
  dsimp only [lkAddInductiveCoreSpec, lkCps, lkIsScalarSpec, lkObjTagSpec] at hBody
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at hBody
  rcases hBody with ⟨hdr', R', hR', hTag⟩
  rcases hHdr with ⟨R0, hR0⟩
  have rflH := hdr_eq_of_mem hR' hR0; subst rflH
  rw [ite_eq_left (by decide : (0#8 : BitVec 8).setWidth 32 ≠ 6#32)] at hTag
  have hRes := hQ4 (false, 2#32, ()) m (hQ5 (false, 2#32, ()) m hTag)
  exact hQ1 (2#32, ()) m (hQ2 (2#32, ()) m (hQ3 (2#32, ()) m hRes))

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness for `lk_ind_add_core_cic_sound_bounded`**
(`Γext := False`, `Ψ := False`, ZERO mocks, `0` extra hyps beyond `std3`!). -/
theorem nv_ind_add_core_cic_sound_bounded :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_ind_add_core.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#64, 0x7000#64, ()) m0
        (fun (rc, ()) m' =>
          (rc = 2#32 ∧ m' = m0) ∧
          (rc = 0#32 →
            ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : CicEnv) (vd : VInductDecl),
              emptyHeapDen.denEnv m' 0x3000#64 lkenv' ∧
              AddInduct {} cicEmpty [] 0 [nvLkFalseType] false lkenv' env' ∧
              AddDeclB (fun k => k ≤ 8) VBudget.empty cicEmpty (.induct vd) bud' env' ∧
              WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' lkenv' env' ∧ cicEmpty.LE env'))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := mk_noninduct_mem
  have href : IndCoreSpecRefinesB VBudget.empty Γ0 Ψ0 RoState.empty emptyHeapDen cicEmpty {}
      0x1000#64 0x2000#64 0x3000#64 0x4000#64 0#64 0x7000#64 [] 0 [nvLkFalseType] :=
    ⟨fun hDen hPre => ind_add_core_enter_noninduct hDen.2.2
      ⟨ind_add_core_noninduct_extract hDen.2.2 hPre, fun h => absurd h (by decide)⟩⟩
  exact ⟨m0, lk_ind_add_core_cic_sound_bounded hΨ0m hcs0 trEnv'_empty .empty href
    ⟨rfl, rfl, emp, hm0⟩
    (ind_add_core_enter_noninduct (Q := fun (rc, ()) m' => rc = 2#32 ∧ m' = m0)
      ⟨emp, hm0⟩ ⟨rfl, rfl⟩)⟩

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness for `lk_ind_add_core_cic_sound_unbounded`**
(`Γext := False`, `Ψ := False`, ZERO mocks!). -/
theorem nv_ind_add_core_cic_sound_unbounded :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_ind_add_core.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#64, 0x7000#64, ()) m0
        (fun (rc, ()) m' =>
          (rc = 2#32 ∧ m' = m0) ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (env' : CicEnv) (vd : VInductDecl),
              emptyHeapDen.denEnv m' 0x3000#64 lkenv' ∧
              AddInduct {} cicEmpty [] 0 [nvLkFalseType] false lkenv' env' ∧
              LeanQbe.T.Examples.LeanKernel.Spec.VEnv.AddDecl cicEmpty (.induct vd) env' ∧
              WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 lkenv' env' ∧ cicEmpty.LE env'))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := mk_noninduct_mem
  have href : IndCoreSpecRefines Γ0 Ψ0 RoState.empty emptyHeapDen cicEmpty {}
      0x1000#64 0x2000#64 0x3000#64 0x4000#64 0#64 0x7000#64 [] 0 [nvLkFalseType] :=
    ⟨fun hDen hPre => ind_add_core_enter_noninduct hDen.2.2
      ⟨ind_add_core_noninduct_extract hDen.2.2 hPre, fun h => absurd h (by decide)⟩⟩
  exact ⟨m0, lk_ind_add_core_cic_sound_unbounded hΨ0m hcs0 trEnvStd3_empty .empty href
    ⟨rfl, rfl, emp, hm0⟩
    (ind_add_core_enter_noninduct (Q := fun (rc, ()) m' => rc = 2#32 ∧ m' = m0)
      ⟨emp, hm0⟩ ⟨rfl, rfl⟩)⟩

/-! ## 4. Direct Zero-Mock Witnesses for `lk_env_add_inductive_cic_sound_{bounded,unbounded}` -/

private theorem env_add_inductive_enter_null {m : Mem 64} {Q : Post [i32]}
    (hQ : Q (2#32, ()) m) :
    lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x7000#64, ()) m Q (fun _ _ _ _ => False) := by
  refine lkFullLayer3Base_sub_fullEnv Γ0 Ψ0 hΨ0m RoState.empty _ _ _ _ _ _ _ ?_
  refine ⟨Q, fun _ _ _ _ => False, Or.inr ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  dsimp only [lkIndNestedAllEnv]
  have hSpLast : lkIndNestedAllSteps (Ψ0 RoState.empty) =
      (lkIndNestedAllSteps (Ψ0 RoState.empty)).take 24 ++
        [⟨lk_env_add_inductive, fun Γc =>
          lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
  rw [hSpLast]; refine envFold_bind_at (by decide) ?_
  dsimp only [lkEnvAddInductiveSpec, lkCps, cSpec, cCall]
  rw [ite_eq_right (by decide : ¬ (0x1000#64 : BitVec 64) = 0#64)]
  have hSpPrev : (lkIndNestedAllSteps (Ψ0 RoState.empty)).take 24 =
      (lkIndNestedAllSteps (Ψ0 RoState.empty)).take 23 ++
        [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
  refine ⟨_, ?_, fun _ _ h => h⟩
  rw [hSpPrev]; refine envFold_bind_at (by decide) ?_
  dsimp only [lkLeanEnvAddInductiveSpec]
  rw [ite_eq_left (by decide)]
  exact hQ

private theorem env_add_inductive_null_extract {m : Mem 64} {Q : Post [i32]}
    (hPre : lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x7000#64, ()) m Q (fun _ _ _ _ => False)) :
    Q (2#32, ()) m := by
  dsimp only [lkAddDeclIndFullEnv] at hPre
  have hniTail : "lk_env_add_inductive" ∉
      (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)).map
        (·.fn.name) := by
    have hEq : (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γ0 Ψ0 RoState.empty)
        (Ψ0 RoState.empty)).map (·.fn.name) = lkQuotAddDeclTailFns.map Fn.name := by
      change (lkQuotAddDeclCoreSteps _ _).map (Fn.name ∘ EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [envFold_notin _ _ "lk_env_add_inductive" _ _ hniTail] at hPre
  rcases hPre with ⟨Q1, X1, hL2, hQ1, _⟩
  have hNest : lkIndNestedAllEnv (lkFullLayer1Env Γ0 Ψ0 RoState.empty) Ψ0 RoState.empty
      "lk_env_add_inductive" [i64, i64, i64, i64, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x7000#64, ()) m Q1 X1 := by
    rcases hL2 with hL1 | hN
    · rcases hL1 with hB0 | hInd
      · rcases hB0 with h1 | h2 | h3 | h4 | h5 | h6 | ⟨_, hF⟩
        · exact False.elim (ofTable_notin (by decide +kernel) h1)
        · exact False.elim (ofTable_notin (by decide +kernel) h2)
        · exact False.elim (ofTable_notin (by decide +kernel) h3)
        · exact False.elim (ofTable_notin (by decide +kernel) h4)
        · exact False.elim (ofTable_notin (by decide +kernel) h5)
        · exact False.elim (ofTable_notin (by decide +kernel) h6)
        · exact False.elim hF
      · dsimp only [lkIndFullEnv] at hInd
        have hniI : "lk_env_add_inductive" ∉ (lkIndSteps (Ψ0 RoState.empty)).map (·.fn.name) := by
          have hEq : (lkIndSteps (Ψ0 RoState.empty)).map (·.fn.name) = lkIndOwnNames := by
            change (lkIndSteps _).map
              (Fn.name ∘ LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.EnvStep.fn) = _
            rw [← List.map_map]; rfl
          rw [hEq]; decide
        rw [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envFold_notin _ _
          "lk_env_add_inductive" _ _ hniI] at hInd
        dsimp only [lkIndBaseEnv] at hInd
        rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hInd
        rcases hInd with ⟨_, hB0, _⟩
        rcases hB0 with h1 | h2 | h3 | h4 | h5 | h6 | ⟨_, hF⟩
        · exact False.elim (ofTable_notin (by decide +kernel) h1)
        · exact False.elim (ofTable_notin (by decide +kernel) h2)
        · exact False.elim (ofTable_notin (by decide +kernel) h3)
        · exact False.elim (ofTable_notin (by decide +kernel) h4)
        · exact False.elim (ofTable_notin (by decide +kernel) h5)
        · exact False.elim (ofTable_notin (by decide +kernel) h6)
        · exact False.elim hF
    · exact hN
  dsimp only [lkIndNestedAllEnv] at hNest
  have hSpLast : lkIndNestedAllSteps (Ψ0 RoState.empty) =
      (lkIndNestedAllSteps (Ψ0 RoState.empty)).take 24 ++
        [⟨lk_env_add_inductive, fun Γc =>
          lkEnvAddInductiveSpec (cSpec Γc "lean__env_add_inductive" t5 tExpV)⟩] := rfl
  rw [hSpLast] at hNest
  obtain ⟨Q2, hBody1, hQ2⟩ := envFold_extract_at (by decide) hNest
  dsimp only [lkEnvAddInductiveSpec, lkCps, cSpec, cCall] at hBody1
  rw [ite_eq_right (by decide : ¬ (0x1000#64 : BitVec 64) = 0#64)] at hBody1
  rcases hBody1 with ⟨Q3, hBody2, hQ3⟩
  have hSpPrev : (lkIndNestedAllSteps (Ψ0 RoState.empty)).take 24 =
      (lkIndNestedAllSteps (Ψ0 RoState.empty)).take 23 ++
        [⟨lean__env_add_inductive, lkLeanEnvAddInductiveSpec⟩] := rfl
  rw [hSpPrev] at hBody2
  obtain ⟨Q4, hBody3, hQ4⟩ := envFold_extract_at (by decide) hBody2
  dsimp only [lkLeanEnvAddInductiveSpec] at hBody3
  rw [ite_eq_left (by decide)] at hBody3
  exact hQ1 (2#32, ()) m
    (hQ2 (2#32, ()) m (hQ3 (false, 2#32, ()) m (hQ4 (false, 2#32, ()) m hBody3)))

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness for `lk_env_add_inductive_cic_sound_bounded`**
(`Γext := False`, `Ψ := False`, ZERO mocks, `0` extra hyps beyond `std3`!). -/
theorem nv_env_add_inductive_cic_sound_bounded :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_env_add_inductive.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x7000#64, ()) m0
        (fun (rc, ()) m' =>
          (rc = 2#32 ∧ m' = m0) ∧
          (rc = 0#32 → IndAddOutcomeBounded VBudget.empty {} cicEmpty [] 0 [nvLkFalseType]))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := mk_noninduct_mem
  have href : IndNestedSpecRefinesB VBudget.empty Γ0 Ψ0 RoState.empty emptyHeapDen cicEmpty {}
      0x1000#64 0x2000#64 0x3000#64 0#64 0x7000#64 [] 0 [nvLkFalseType] :=
    ⟨fun _ hPre => env_add_inductive_enter_null
      ⟨env_add_inductive_null_extract hPre, fun h => absurd h (by decide)⟩⟩
  exact ⟨m0, lk_env_add_inductive_cic_sound_bounded hΨ0m hcs0 trEnv'_empty .empty href
    ⟨rfl, rfl, emp, hm0⟩
    (env_add_inductive_enter_null (Q := fun (rc, ()) m' => rc = 2#32 ∧ m' = m0) ⟨rfl, rfl⟩)⟩

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness for `lk_env_add_inductive_cic_sound_unbounded`**
(`Γext := False`, `Ψ := False`, ZERO mocks!). -/
theorem nv_env_add_inductive_cic_sound_unbounded :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_env_add_inductive.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x7000#64, ()) m0
        (fun (rc, ()) m' =>
          (rc = 2#32 ∧ m' = m0) ∧
          (rc = 0#32 → IndAddOutcomeUnbounded {} cicEmpty [] 0 [nvLkFalseType]))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := mk_noninduct_mem
  have href : IndNestedSpecRefines Γ0 Ψ0 RoState.empty emptyHeapDen cicEmpty {}
      0x1000#64 0x2000#64 0x3000#64 0#64 0x7000#64 [] 0 [nvLkFalseType] :=
    ⟨fun _ hPre => env_add_inductive_enter_null
      ⟨env_add_inductive_null_extract hPre, fun h => absurd h (by decide)⟩⟩
  exact ⟨m0, lk_env_add_inductive_cic_sound_unbounded hΨ0m hcs0 trEnvStd3_empty .empty href
    ⟨rfl, rfl, emp, hm0⟩
    (env_add_inductive_enter_null (Q := fun (rc, ()) m' => rc = 2#32 ∧ m' = m0) ⟨rfl, rfl⟩)⟩

/-! ## 5. Direct Zero-Mock `mutualDefnDecl` Witness via `lk_env_add_decl_cic_sound_bounded` -/

/-- **Concrete Finite-`Mem 64` Zero-Mock Witness for `lk_env_add_decl_cic_sound_bounded` on Safe
`mutualDefnDecl`** (`Γext := False`, `Ψ := False`): genuinely walks
`lkLeanAddMutualSpec_rejects_safe` inside `lk_env_add_decl_cic_sound_bounded` (`600`-fn
`lkAddDeclIndFullMod`), proving `rc = 13#32` (`m' = m0`) with ZERO assumed `False`! -/
theorem nv_mutual_rejects_safe_cic_sound_bounded :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_env_add_decl.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 1#32, 0x7000#64, ()) m0
        (fun (rc, ()) m' =>
          (rc = 13#32 ∧ m' = m0) ∧
          (rc = 0#32 →
            DeclAddFullOutcomeBounded false emptyHeapDen 0x3000#64 VBudget.empty {} cicEmpty
              (.mutualDefnDecl [nvLkIdBoolDefn]) m'))
        (fun _ _ _ _ => False) := by
  have hReg : region 0x4000#64 (8 + (8 + (0x0FF8 + (8 + (0x0FF0 + (40 + (1 + 0x00D7)))))))
      ((List.replicate 0x2100 0).At 0x4000#64) :=
    ⟨List.replicate 0x2100 0, List.length_replicate, rfl⟩
  repeat rw [region_split (by decide)] at hReg
  rw [show 0x4000#64 + 8#64 + 8#64 + BitVec.ofNat 64 0x0FF8 = 0x5000#64 + 8#64 by decide,
      show 0x5000#64 + 8#64 + 8#64 + BitVec.ofNat 64 0x0FF0 + 40#64 = 0x6000#64 + 40#64 by decide]
    at hReg
  let hdrMut : LeanObjHdr := ⟨0#32, 16#16, 1#8, 5#8⟩
  obtain ⟨m1, hm1⟩ := putHdr hdrMut
    (show (region 0x4000#64 8 ⋆ _) ((List.replicate 0x2100 0).At 0x4000#64) by framecalc using hReg)
  obtain ⟨m2, hm2⟩ := put64 0x5000#64
    (show (region (0x4000#64 + 8#64) 8 ⋆ _) m1 by framecalc using hm1)
  obtain ⟨m3, hm3⟩ := put64 0x6000#64
    (show (region (0x5000#64 + 8#64) 8 ⋆ _) m2 by framecalc using hm2)
  obtain ⟨m0, hm0⟩ := put8 1#8 (show (region (0x6000#64 + 40#64) 1 ⋆ _) m3 by framecalc using hm3)
  let mutDen : LkHeapDen :=
    { denName := fun _ _ _ => False, denLps := fun _ p lps => lps = [] ∧ p = 1#64
    , denExpr := fun _ _ _ => False, denVExpr := fun _ _ _ => False
    , denLctx := fun _ p Δ => Δ = .empty ∧ p = 1#64
    , denEnv := fun m envP lkenv => envP = 0x3000#64 ∧ lkenv = {} ∧
        ∃ R, (LeanObjHdr.bytesRep.atPtr 0x4000#64 hdrMut ⋆ cell64 (0x4000#64 + 8#64) 0x5000#64 ⋆
              cell64 (0x5000#64 + 8#64) 0x6000#64 ⋆ cell (t := i8) (0x6000#64 + 40#64) 1#8 ⋆ R) m }
  have hStep : AddDeclStepFaithfulB false VBudget.empty Γ0 Ψ0 RoState.empty mutDen emptyAddrs
      cicEmpty {} 0x1000#64 0x2000#64 0x3000#64 0x4000#64 0x7000#64
      (.mutualDefnDecl [nvLkIdBoolDefn]) m0 :=
    { tc_sound_b := ⟨fun _ => True, emptyTcSoundB VBudget.empty mutDen cicEmpty {}⟩
    , payload_b :=
        ⟨by decide, fun hdr R hm => by
            have hE := hdr_eq_of_mem hm (show (LeanObjHdr.bytesRep.atPtr 0x4000#64 hdrMut ⋆ _) m0 by
              framecalc using hm0)
            rw [hE],
          fun vsP R0 hd R1 saf R2 h0 h1 h2 _ => by
            have e0 : vsP = 0x5000#64 := cell64_eq_of_mem h0 (by framecalc using hm0); subst e0
            have e1 : hd = 0x6000#64 := cell64_eq_of_mem h1 (by framecalc using hm0); subst e1
            have e2 : saf = 1#8 := cell8_eq_of_mem h2 (by framecalc using hm0); subst e2
            decide⟩ }
  have hPre : lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 1#32, 0x7000#64, ()) m0
      (fun (rc, ()) m' => rc = 13#32 ∧ m' = m0) (fun _ _ _ _ => False) := by
    refine lkAddDeclIndFullEnv_enter_add_decl ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨hdrMut, _, by framecalc using hm0, ?_⟩; dsimp only [hdrMut]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)]
    dsimp only [cSpec, cCall]
    refine ⟨_, ?_, fun _ _ hx => hx⟩
    rw [lkQuotAddDeclCoreSteps_take22_21]; refine envFold_bind_at (by decide) ?_
    dsimp only [lkLeanAddMutualSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkListHeadSpec,
      lkScalarU8GetSpec]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨hdrMut, _, by framecalc using hm0, ?_⟩
    dsimp only [hdrMut]; rw [ite_eq_right (by decide)]
    refine ⟨0x5000#64, _, by framecalc using hm0, ?_⟩; rw [ite_eq_right (by decide)]
    refine ⟨0x6000#64, _, by framecalc using hm0, 1#8, _, by framecalc using hm0, ?_⟩
    rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
  have hWp := lk_env_add_decl_cic_sound_bounded hΨ0m hcs0 trEnv'_empty .empty
    envFreshAligned_empty
    (show Std3DeclPolicy cicEmpty {} (.mutualDefnDecl [nvLkIdBoolDefn]) from rfl)
    hStep ⟨rfl, rfl, _, by framecalc using hm0⟩ hPre
  refine ⟨m0, wpRoInd_conseq (RoState.CodeExtends.refl _) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ _ hWp⟩
  rintro ⟨rc, ⟨⟩⟩ m' ⟨⟨hrc, hm'⟩, _⟩
  exact ⟨⟨hrc, hm'⟩, fun h0 => absurd (hrc.symm.trans h0) (by decide)⟩

/-! ## 6. Direct Phase 2 Nested-Inductive `rc = 0#32` Witnesses (`RoseTree (List RoseTree)`) -/

private abbrev nvEnv1 : CicEnv := vFalseDecl.addInduct cicEmpty
private abbrev nvBud1 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True)

private theorem nvEnv1_state :
    TrEnvStd3 nvLkEnv1 nvEnv1 ∧ WFStd3StdHooks nvEnv1 ∧
    WFStd3B (fun k => k ≤ 8) nvBud1 nvEnv1 ∧ EnvFreshAligned nvLkEnv1 nvEnv1 ∧
    nvEnv1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  obtain ⟨hAdd1, hDom1⟩ := nv_addInduct_step1
  obtain ⟨hsh1, _, htr1, _⟩ :=
    addInduct_wfStd3StdHooks trEnvStd3_empty .empty hAdd1 hDom1 (.induct nv_false_wf) nv_false_hooks
  obtain ⟨_, hwfB1, _, _⟩ :=
    addInduct_wfStd3B8 trEnv'_empty .empty hAdd1 hDom1 rfl nv_false_wfb nv_false_hooks
  have hal1 : EnvFreshAligned nvLkEnv1 nvEnv1 :=
    envFreshAligned_addInduct envFreshAligned_empty hAdd1
  have hF : nvEnv1.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
    (addInduct_const_lookup nv_false_wf).1 0 (by decide)
  exact ⟨htr1, hsh1, hwfB1, hal1, hF⟩

private theorem nvRoseTree_root_disj {nm : VName} (h : nm ∈ vRoseTreeAuxDecl.allDeclaredNames) :
    vNameRoot nm = some "Rose".toUTF8.toList ∨ vNameRoot nm = some "_n".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vRoseTreeAuxDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)

private theorem nvRoseTreeAuxDecl_hooks : RespectsStdHooks (.induct vRoseTreeAuxDecl) := by
  have hNe : ∀ (s : String), s ≠ "Rose" → s ≠ "_n" →
      ∀ nm ∈ vRoseTreeAuxDecl.allDeclaredNames, vNameRoot nm ≠ some s.toUTF8.toList := by
    intro s h1 h2 nm hnm heq
    rcases nvRoseTree_root_disj hnm with hr | hr
    · exact h1 (String.toUTF8_toList_inj (Option.some.inj (heq.symm.trans hr)))
    · exact h2 (String.toUTF8_toList_inj (Option.some.inj (heq.symm.trans hr)))
  dsimp only [RespectsStdHooks, declDeclaredNames]
  refine ⟨fun hm => False.elim (hNe "Eq" (by decide) (by decide) _ hm (by decide +kernel)),
    fun hm => False.elim (hNe "Iff" (by decide) (by decide) _ hm (by decide +kernel)),
    fun hm => False.elim (hNe "Nonempty" (by decide) (by decide) _ hm (by decide +kernel)),
    fun hm => False.elim (hNe "Quot" (by decide) (by decide) _ hm (by decide +kernel)),
    fun hm => False.elim (hNe "Quot" (by decide) (by decide) _ hm (by decide +kernel)),
    fun hm => False.elim (hNe "False" (by decide) (by decide) _ hm (by decide +kernel))⟩

private theorem nvRoseTreeAuxDecl_wf_env1 : vRoseTreeAuxDecl.WF nvEnv1 := by
  have hFr : ∀ nm ∈ vRoseTreeAuxDecl.allDeclaredNames, nvEnv1.constants nm = none := by
    intro nm hnm
    have hal1 := nvEnv1_state.2.2.2.1
    have hV : lkNameToVName (vNameToLkName nm) = nm := lkNameToVName_vNameToLkName nm
    have hNe : ∀ a : LkName, vNameRoot (lkNameToVName a) = some "False".toUTF8.toList →
        (a == vNameToLkName nm) = false := fun a ha => by
      rcases nvRoseTree_root_disj hnm with hr | hr
      · exact lk_ne_root ha (hV ▸ hr) (by decide)
      · exact lk_ne_root ha (hV ▸ hr) (by decide)
    have hNone : nvLkEnv1.find? (vNameToLkName nm) = none := by
      simp [nvLkEnv1, LkEnv.find?, hNe nvNmFalse rfl, hNe nvNmFalseRec rfl]
    exact hV ▸ hal1 (vNameToLkName nm) hNone
  have hFindL : (vRoseTreeAuxDecl.addIndTypes nvEnv1).constants vNmNestedList1 =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw,
      VInductDecl.indTypeExpr, VExpr.foralls, vRoseTreeAuxDecl]
  have hFindR : (vRoseTreeAuxDecl.addIndTypes nvEnv1).constants vNmRose =
      some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : vNmRose ≠ vNmNestedList1 := by decide
    simp [VInductDecl.addIndTypes, LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw,
      VInductDecl.indTypeExpr, VExpr.foralls, vRoseTreeAuxDecl, hne]
  have hTyL : ∀ Γ, (vRoseTreeAuxDecl.addIndTypes nvEnv1).HasType 0 Γ
      (.const vNmNestedList1 []) (.sort (.succ .zero)) := fun Γ => nv_ht_const hFindL 0 Γ
  have hTyR : ∀ Γ, (vRoseTreeAuxDecl.addIndTypes nvEnv1).HasType 0 Γ
      (.const vNmRose []) (.sort (.succ .zero)) := fun Γ => nv_ht_const hFindR 0 Γ
  refine
    { nonempty := vRoseTreeAuxDecl_wf.nonempty
    , level_wf := vRoseTreeAuxDecl_wf.level_wf
    , names_nodup := vRoseTreeAuxDecl_wf.names_nodup
    , names_fresh := hFr
    , params_wf := .nil
    , indices_wf := fun it hit => by
        simp only [vRoseTreeAuxDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl <;> exact .nil
    , ctors_wf := fun it hit c hc => by
        simp only [vRoseTreeAuxDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          refine ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (hTyL [])
            nv_rosetree_aux_pos_field .nil, (fun _ hm => by cases hm), .nil⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨.nil, (fun _ hm => by cases hm), .nil⟩
          · have hpos0 : vRoseTreeAuxDecl.IsPosField 0 (.const vNmRose []) :=
              lkIndCheckPositivityPure_sound (by decide)
            have hpos1 : vRoseTreeAuxDecl.IsPosField 1 (.const vNmNestedList1 []) :=
              lkIndCheckPositivityPure_sound (by decide)
            refine ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (hTyR []) hpos0
              (.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (hTyL _) hpos1 .nil),
              (fun _ hm => by cases hm), .nil⟩
    , largeElim_iff := vRoseTreeAuxDecl_wf.largeElim_iff
    , isK_iff := vRoseTreeAuxDecl_wf.isK_iff
    , synth_closed := vRoseTreeAuxDecl_wf.synth_closed }

private theorem nvRoseTreeAuxDecl_wfb_env1 :
    InductWFB (fun k => k ≤ 8) nvBud1 nvEnv1 vRoseTreeAuxDecl (fun _ => True) := by
  have hFindL : (vRoseTreeAuxDecl.addIndTypes nvEnv1).constants vNmNestedList1 =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw,
      VInductDecl.indTypeExpr, VExpr.foralls, vRoseTreeAuxDecl]
  have hFindR : (vRoseTreeAuxDecl.addIndTypes nvEnv1).constants vNmRose =
      some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : vNmRose ≠ vNmNestedList1 := by decide
    simp [VInductDecl.addIndTypes, LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw,
      VInductDecl.indTypeExpr, VExpr.foralls, vRoseTreeAuxDecl, hne]
  have hBudR : (addIndTypesBudget nvBud1 vRoseTreeAuxDecl
      (fun _ => True)).okConst vNmRose [] := by
    simp [addIndTypesBudget, VInductDecl.indNames, vRoseTreeAuxDecl]
  have hBudL : (addIndTypesBudget nvBud1 vRoseTreeAuxDecl
      (fun _ => True)).okConst vNmNestedList1 [] := by
    have hne : vNmNestedList1 ≠ vNmRose := by decide
    simp [addIndTypesBudget, VInductDecl.indNames, vRoseTreeAuxDecl, hne]
  refine ⟨nvRoseTreeAuxDecl_wf_env1, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  refine ⟨by simp [vRoseTreeAuxDecl, VLevel.eval], .nil, fun it hit => by
      simp only [vRoseTreeAuxDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> exact .nil,
    fun it hit c hc => by
      simp only [vRoseTreeAuxDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (by simp [VLevel.eval])
          (.constDF hFindL rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil hBudL)
          nv_rosetree_aux_pos_field .nil, .nil⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, .nil⟩
        · have hpos0 : vRoseTreeAuxDecl.IsPosField 0 (.const vNmRose []) :=
            lkIndCheckPositivityPure_sound (by decide)
          have hpos1 : vRoseTreeAuxDecl.IsPosField 1 (.const vNmNestedList1 []) :=
            lkIndCheckPositivityPure_sound (by decide)
          exact ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (by simp [VLevel.eval])
            (.constDF hFindR rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil hBudR)
            hpos0
            (.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (by simp [VLevel.eval])
              (.constDF hFindL rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil hBudL)
              hpos1 .nil), .nil⟩⟩

private def nvRoseTreeNestedReduction_env1 : NestedInductReduction nvEnv1 :=
  { origNames := vRoseTreeNestedReduction.origNames
  , auxBindings := vRoseTreeNestedReduction.auxBindings
  , auxDecl := vRoseTreeAuxDecl
  , aux_wf := nvRoseTreeAuxDecl_wf_env1
  , orig_pos := vRoseTreeNestedReduction.orig_pos
  , nested_pos := vRoseTreeNestedReduction.nested_pos
  , types_match := vRoseTreeNestedReduction.types_match
  , aux_nodup := vRoseTreeNestedReduction.aux_nodup
  , rec_nodup := vRoseTreeNestedReduction.rec_nodup }

private def nvRoseLkType : LkInductiveType :=
  { name := lkStrName1 "Rose", type := .sort (.succ .zero), ctors := [], hasLargeElim := true }

private def nvNestedPsi : RoState → CodeSpecEnv := fun _ fn as bs _ m Q _ =>
  fn = 0xA020#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧
  ∃ (hbs : bs = [i32]),
    (∃ R, (cell (t := i32) (0x7000#64 + 48#64) 0#32 ⋆ R) m) ∧
    Q (hbs ▸ (0#32, ())) m

private theorem nvNestedPsi_mono (ro : RoState) : CodeSpecMono (nvNestedPsi ro) := by
  rintro fn as bs xs m Q1 Q2 ⟨h1, h2, h3, h4, hq⟩ hi
  exact ⟨h1, h2, h3, h4, hi _ _ hq⟩

private def nvNestedDen : LkHeapDen :=
  { denName := fun _ _ _ => False, denLps := fun _ p lps => lps = [] ∧ p = 1#64
  , denExpr := fun _ _ _ => False, denVExpr := fun _ _ _ => False
  , denLctx := fun _ p Δ => Δ = .empty ∧ p = 1#64
  , denEnv := fun m envP lkenv => envP = 0x3000#64 ∧ lkenv = nvLkEnv1 ∧
      ∃ (errB : BitVec 32) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
         cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ cell64 (0x7000#64 + 40#64) 0x8000#64 ⋆
         cell (t := i32) (0x7000#64 + 48#64) errB ⋆ R) m }

private theorem mk_nested_mem :
    ∃ m0 : Mem 64,
      (LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
       cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ cell64 (0x7000#64 + 40#64) 0x8000#64 ⋆
       cell (t := i32) (0x7000#64 + 48#64) 0#32 ⋆ emp) m0 := by
  have hReg : region 0x4100#64 (8 + (0x2F18 + (8 + (8 + (4 + 4)))))
      ((List.replicate 0x2F38 0).At 0x4100#64) :=
    ⟨List.replicate 0x2F38 0, List.length_replicate, rfl⟩
  repeat rw [region_split (by decide)] at hReg
  rw [show 0x4100#64 + 8#64 + BitVec.ofNat 64 0x2F18 = 0x7000#64 + 32#64 by decide,
      show 0x7000#64 + 32#64 + 8#64 = 0x7000#64 + 40#64 by decide,
      show 0x7000#64 + 40#64 + 8#64 = 0x7000#64 + 48#64 by decide] at hReg
  obtain ⟨m1, hm1⟩ := putHdr ⟨0#32, 24#16, 3#8, 6#8⟩
    (show (region 0x4100#64 8 ⋆ _) ((List.replicate 0x2F38 0).At 0x4100#64) by framecalc using hReg)
  obtain ⟨m2, hm2⟩ := put64 0xA020#64
    (show (region (0x7000#64 + 32#64) 8 ⋆ _) m1 by framecalc using hm1)
  obtain ⟨m3, hm3⟩ := put64 0x8000#64
    (show (region (0x7000#64 + 40#64) 8 ⋆ _) m2 by framecalc using hm2)
  obtain ⟨m4, hm4⟩ := put32 0#32
    (show (region (0x7000#64 + 48#64) 4 ⋆ _) m3 by framecalc using hm3)
  obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp
    (show ((LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
      cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ cell64 (0x7000#64 + 40#64) 0x8000#64 ⋆
      cell (t := i32) (0x7000#64 + 48#64) 0#32) ⋆ _) m4 by framecalc using hm4)
  exact ⟨mA, by rw [sep_emp]; exact hA⟩

private theorem nvNested_err_zero_stable {m mw mR : Mem 64} {oldE : BitVec 32}
    (hEnv : nvNestedDen.denEnv m 0x3000#64 nvLkEnv1)
    (hm1 : (cell (t := i32) (0x7000#64 + 48#64) oldE ⋆ Eq mR) m)
    (hm2 : (cell (t := i32) (0x7000#64 + 48#64) 0#32 ⋆ Eq mR) mw) :
    nvNestedDen.denEnv mw 0x3000#64 nvLkEnv1 := by
  obtain ⟨_, _, errB, R, hmf⟩ := hEnv
  have rflE : errB = oldE := cell32_eq_of_mem (by framecalc using hmf) hm1; subst errB
  obtain ⟨mC1, mRest, hu1, hd1, hC1, hRest⟩ := sep_iff.mp
    (show (cell (t := i32) (0x7000#64 + 48#64) oldE ⋆
      (LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
       cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ cell64 (0x7000#64 + 40#64) 0x8000#64 ⋆ R)) m by
      framecalc using hmf)
  obtain ⟨mC2, _, hu2, hd2, hC2, rfl⟩ := sep_iff.mp hm1
  have rflC : mC1 = mC2 := hC1.symm.trans hC2; subst rflC
  have rflR : mRest = mR := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ mC1
    · have h1 : k ∉ mRest := fun h => (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
      have h2 : k ∉ mR := fun h => (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
      rw [Std.ExtHashMap.getElem?_eq_none h1, Std.ExtHashMap.getElem?_eq_none h2]
    · have hU := congrArg (fun mp : Mem 64 => mp[k]?) (hu1.trans hu2.symm)
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hk, Option.or_none] at hU
      exact hU
  subst rflR
  obtain ⟨mC3, _, hu3, hd3, hC3, rfl⟩ := sep_iff.mp hm2
  refine ⟨rfl, rfl, 0#32, R, ?_⟩
  have h0 := sep_iff.mpr ⟨mC3, mRest, hu3, hd3, hC3, hRest⟩
  framecalc using h0

private theorem nvNested_add_decl_pre {m0 : Mem 64}
    (hm0 : (LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
      cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ cell64 (0x7000#64 + 40#64) 0x8000#64 ⋆
      cell (t := i32) (0x7000#64 + 48#64) 0#32 ⋆ emp) m0) :
    lkAddDeclIndFullEnv Γ0 nvNestedPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4100#64, 1#32, 0x7000#64, ()) m0
      (fun (rc, ()) _ => rc = 0#32) (fun _ _ _ _ => False) := by
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec,
    lkTcAddInductiveSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨⟨0#32, 24#16, 3#8, 6#8⟩, _, by framecalc using hm0, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  refine ⟨0xA020#64, _, by framecalc using hm0, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨0x8000#64, 0#32, _, by framecalc using hm0, fun mw hmw => ?_⟩
  refine ⟨rfl, rfl, rfl, ⟨_, by framecalc using hmw⟩, ?_⟩
  exact ⟨0#32, _, by framecalc using hmw, by rw [ite_eq_right (by decide)]; rfl⟩

private theorem nvNested_tcSoundB :
    TcSoundOpsB (fun k => k ≤ 8) nvBud1 (fun _ => True) nvNestedDen emptyAddrs
      (nvNestedPsi RoState.empty) nvEnv1 nvLkEnv1 0x3000#64 :=
  { toTcSoundOps :=
      { codeSpec_mono := nvNestedPsi_mono RoState.empty
      , check_sound := fun _ _ _ _ _ _ _ h => False.elim (by cases h.1)
      , ensure_sort_sound := fun _ _ _ _ _ _ h => False.elim (by cases h.1)
      , is_prop_sound := fun _ _ _ h => False.elim (by cases h.1)
      , is_def_eq_sound := fun _ _ _ _ _ _ h => False.elim (by cases h.1)
      , whnf_sound := fun _ _ _ _ h => False.elim (by cases h.1)
      , ind_check_sound := fun _ _ _ _ h => False.elim (by cases h.1)
      , ind_is_def_eq_sound := fun _ _ _ _ _ h => False.elim (by cases h.1) }
  , check_bounded := fun _ _ _ _ _ _ _ h => False.elim (by cases h.1)
  , is_def_eq_bounded := fun _ _ _ _ _ _ h => False.elim (by cases h.1) }

/-- **Concrete Finite-`Mem 64` Phase 2 Nested-Inductive `rc = 0#32` Witness (Bounded `Sort 0 .. 8`,
`0` extra hyps beyond `std3`!)**:
directly instantiates `lk_env_add_decl_nested_sound_bounded` on `RoseTree (List RoseTree)` over
`nvEnv1` (where `False` is declared!), returning `rc = 0#32` and proving `WFStd3B (≤ 8)`,
`auxEnv.Closed`, AND **`¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' auxEnv 0 (fun _ => 0) [] p
(.const stdFalseName [])`** on the equiconsistent auxiliary environment `auxEnv` WITHOUT demanding
unsatisfiable `TrEnv' lkenv' auxEnv`! -/
theorem nv_nested_rosetree_cic_sound_bounded :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 nvNestedPsi RoState.empty)
        (nvNestedPsi RoState.empty) lk_env_add_decl.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0x4100#64, 1#32, 0x7000#64, ()) m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
          ∃ (bud' : VBudget) (auxEnv : CicEnv),
            WFStd3B (fun k => k ≤ 8) bud' auxEnv ∧ auxEnv.Closed ∧ nvEnv1.LE auxEnv ∧
            ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' auxEnv 0 (fun _ => 0) [] p
              (.const stdFalseName []))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := mk_nested_mem
  obtain ⟨htr1, _, hwfB1, hal1, hF1⟩ := nvEnv1_state
  have hcs : CodeSpec.Conforms RoState.empty (lkAddDeclIndFullEnv Γ0 nvNestedPsi RoState.empty)
      (nvNestedPsi RoState.empty) := fun _ _ hp => nomatch hp
  have hDen0 : nvNestedDen.denEnv m0 0x3000#64 nvLkEnv1 := ⟨rfl, rfl, 0#32, emp, hm0⟩
  have hStep : AddDeclStepFaithfulB true nvBud1 Γ0 nvNestedPsi RoState.empty nvNestedDen emptyAddrs
      nvEnv1 nvLkEnv1 0x1000#64 0x2000#64 0x3000#64 0x4100#64 0x7000#64
      (.inductDecl [] 0 [nvRoseLkType] false) m0 :=
    { tc_sound_b := ⟨fun _ => True, nvNested_tcSoundB⟩
    , payload_b :=
        ⟨by decide,
          fun hdr R hm => by
            have hE := hdr_eq_of_mem hm (show (LeanObjHdr.bytesRep.atPtr 0x4100#64
              ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆ _) m0 by framecalc using hm0)
            rw [hE],
          fun indFn Ri hmi => by
            dsimp only [emptyAddrs]; exact cell64_eq_of_mem hmi (by framecalc using hm0),
          fun tcCtx _ _ hm1 => by
            dsimp only [emptyAddrs]; rw [sep_assoc] at hm1
            exact cell64_eq_of_mem (a := 0x7000#64 + 40#64) (m := m0) hm1 (by framecalc using hm0),
          fun _ _ _ hm1 hm2 => nvNested_err_zero_stable hDen0 hm1 hm2,
          fun _ _ hCall => nvNestedPsi_mono RoState.empty _ _ _ _ _ _ _ hCall
            fun ⟨rc, ⟨⟩⟩ _ hq => ⟨hq, fun _ _ =>
              Or.inr ⟨rfl, nvRoseTreeNestedReduction_env1, fun _ => True,
                nvRoseTreeAuxDecl_wfb_env1, nvRoseTreeAuxDecl_hooks⟩⟩⟩ }
  have hWp := lk_env_add_decl_nested_sound_bounded nvNestedPsi_mono hcs htr1.toTrEnv' hwfB1 hal1
    hStep hDen0 (nvNested_add_decl_pre hm0)
  refine ⟨m0, wpRoInd_conseq (RoState.CodeExtends.refl _) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ _ hWp⟩
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hrc, hOut⟩
  obtain ⟨bud', auxEnv, hwfB', hcl', hle', hCons⟩ := hOut hrc
  exact ⟨hrc, bud', auxEnv, hwfB', hcl', hle',
    hCons (hle'.1 stdFalseName ⟨0, .sort .zero⟩ hF1)⟩

/-- **Concrete Finite-`Mem 64` Phase 2 Nested-Inductive `rc = 0#32` Witness (Unbounded,
parametric ONLY in `H : OmegaInaccessible`, `<= std3`)**:
directly instantiates `lk_env_add_decl_nested_sound_unbounded` on `RoseTree (List RoseTree)` over
`nvEnv1` (where `False` is declared!), returning `rc = 0#32` and proving `WFStd3StdHooks`,
`auxEnv.WFStd3`, `auxEnv.Closed`, AND **`¬ ∃ p, auxEnv.HasType 0 [] p (.const stdFalseName [])`**!
-/
theorem nv_nested_rosetree_cic_sound_unbounded (H : OmegaInaccessible) :
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 nvNestedPsi RoState.empty)
        (nvNestedPsi RoState.empty) lk_env_add_decl.body
        (0x1000#64, 0x2000#64, 0x3000#64, 0x4100#64, 1#32, 0x7000#64, ()) m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
          ∃ auxEnv : CicEnv,
            WFStd3StdHooks auxEnv ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ nvEnv1.LE auxEnv ∧
            ¬ ∃ p, auxEnv.HasType 0 [] p (.const stdFalseName []))
        (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := mk_nested_mem
  obtain ⟨htr1, hsh1, _, hal1, hF1⟩ := nvEnv1_state
  have hcs : CodeSpec.Conforms RoState.empty (lkAddDeclIndFullEnv Γ0 nvNestedPsi RoState.empty)
      (nvNestedPsi RoState.empty) := fun _ _ hp => nomatch hp
  have hDen0 : nvNestedDen.denEnv m0 0x3000#64 nvLkEnv1 := ⟨rfl, rfl, 0#32, emp, hm0⟩
  have hStep : AddDeclStepFaithful true Γ0 nvNestedPsi RoState.empty nvNestedDen emptyAddrs
      nvEnv1 nvLkEnv1 0x1000#64 0x2000#64 0x3000#64 0x4100#64 0x7000#64
      (.inductDecl [] 0 [nvRoseLkType] false) m0 :=
    { tc_sound := nvNested_tcSoundB.toTcSoundOps
    , payload :=
        ⟨by decide,
          fun hdr R hm => by
            have hE := hdr_eq_of_mem hm (show (LeanObjHdr.bytesRep.atPtr 0x4100#64
              ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆ _) m0 by framecalc using hm0)
            rw [hE],
          fun indFn Ri hmi => by
            dsimp only [emptyAddrs]; exact cell64_eq_of_mem hmi (by framecalc using hm0),
          fun tcCtx _ _ hm1 => by
            dsimp only [emptyAddrs]; rw [sep_assoc] at hm1
            exact cell64_eq_of_mem (a := 0x7000#64 + 40#64) (m := m0) hm1 (by framecalc using hm0),
          fun _ _ _ hm1 hm2 => nvNested_err_zero_stable hDen0 hm1 hm2,
          fun _ _ hCall => nvNestedPsi_mono RoState.empty _ _ _ _ _ _ _ hCall
            fun ⟨rc, ⟨⟩⟩ _ hq => ⟨hq, fun _ _ =>
              Or.inr ⟨rfl, nvRoseTreeNestedReduction_env1, nvRoseTreeAuxDecl_hooks⟩⟩⟩ }
  have hWp := lk_env_add_decl_nested_sound_unbounded H nvNestedPsi_mono hcs htr1 hsh1 hal1
    hStep hDen0 (nvNested_add_decl_pre hm0)
  refine ⟨m0, wpRoInd_conseq (RoState.CodeExtends.refl _) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ _ hWp⟩
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hrc, hOut⟩
  obtain ⟨auxEnv, hsh', hwf3', hcl', hle', hCons⟩ := hOut hrc
  exact ⟨hrc, auxEnv, hsh', hwf3', hcl', hle',
    hCons (hle'.1 stdFalseName ⟨0, .sort .zero⟩ hF1)⟩

private theorem lk4fTest2_std3_bundle : True := by
  let _ := @nv_ind_add_core_cic_sound_bounded
  let _ := @nv_ind_add_core_cic_sound_unbounded
  let _ := @nv_env_add_inductive_cic_sound_bounded
  let _ := @nv_env_add_inductive_cic_sound_unbounded
  let _ := @nv_mutual_rejects_safe_cic_sound_bounded
  let _ := @nv_nested_rosetree_cic_sound_bounded
  let _ := @nv_nested_rosetree_cic_sound_unbounded.{0}
  trivial

#assert_std3 lk4fTest2_std3_bundle

#eval IO.println ("[Lk4fDeclIndCicTest2] PASS: direct InductiveCicBridge + zero-mock " ++
  "mutualDefnDecl + Phase 2 RoseTree nested-inductive consistency witnesses (<= std3, 0 ISA)")

end LeanQbeTest.T.Lk4fDeclIndCicTest2
