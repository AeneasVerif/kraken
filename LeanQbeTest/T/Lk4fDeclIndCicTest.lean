/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.Cert
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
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
# Wave 4f Track 4f-B `AddDecl` / `Quot` / `Inductive` / `InductiveNested` CIC Bridge Test

Arch-free (`0` X64/Arm64 imports, `<= std3`, `0` `sorry`, `0` custom axioms) verification and
non-vacuity test suite for `Env/AddDeclFullCert`, `Env/InductiveCicBridge`, and `Env/DeclCicBridge`:
1. Compile-time arch-isolation guards (`checkEnvNoArm` + `checkEnvNoX64`) & `#assert_std3` audit.
2. Structural checks on `609`-fn `lkAddDeclIndFullMod` (`100%` of `Inductive`/`Nested`/`Quot`/
   `AddDecl`, `checkAcyclicTrie = true`, `roOk = true`, `7` externs, `LkIndNestedAllExtOk`).
3. Concrete finite-`Mem 64` closed-module witnesses (`Γext := False`, `Ψ := False`, ZERO mocks!):
   `nv_full_mod_add_decl_quot_idempotent` (`rc = 0#32`) &
   `nv_full_mod_add_decl_mutual_rejects_safe` (`rc = 13#32`).
4. Concrete finite-`Mem 64` 5-declaration sequence from empty `LkEnv` / `Spec.VEnv.empty`
   (`False`, `True`, `Bool`, `def idBool`, `thm true_ok : True := True.intro`) directly
   instantiating BOTH `lk_env_add_decl_seq_cic_sound_bounded` (`0` extra hyps beyond `std3`!)
   AND `lk_env_add_decl_seq_cic_sound_unbounded` (parametric only in `OmegaInaccessible`), proving
   `WFStd3B (≤ 8)`, `WFStd3StdHooks`, `TrEnvStd3`, AND **`¬ HasType ... False`**!
   Candid scope of the 5-decl sequence:
   - Steps 1–3 (`False`, `True`, `Bool`) execute compiled `lk_env_add_decl` → `lkTcAddInductiveSpec`
     exercising the `addIndFn` callback spec in `Ψ` (modular inductive staging boundary),
   - Steps 4–5 (`idBool`, `true_ok`) execute compiled `lk_env_add_decl` → `lean__add_{defn,thm}`,
     `lean__check_constant_val`, `lk_check_name`, `lk_check_dup_univ_params`,
     `lk_check_no_mvar_no_fvar`, `lk_check_no_loose_bvars`, `lean__check_val_has_type`, and
     `lk_env_add_const`, genuinely driving `lkLeanCheckConstantValSpec_cic_sound[_bounded]`,
     `TcSoundOps[B].is_prop_sound`, `lkLeanCheckValHasTypeSpec_cic_sound[_bounded]`, and
     `nvSeq_tcSound_step` with ZERO hand-injected typing bypasses!
   Additional witnesses directly instantiating `lk_ind_add_core_cic_sound_*`,
   `lk_env_add_inductive_cic_sound_*`, `quotDecl` / `mutualDefnDecl` bridge theorems, and Phase 2
   `RoseTree` `lk_env_add_decl_nested_sound_*` live in `LeanQbeTest/T/Lk4fDeclIndCicTest2.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fDeclIndCicTest

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open scoped LeanQbe.T.FC

/-! ## 1. Compile-Time Arch-Isolation Gate (`0` X64 / Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "Lk4fDeclIndCicTest"
  checkEnvNoX64 "Lk4fDeclIndCicTest"
end

/-! ## 2. `#assert_std3` Audit on All Exported Bridge & Cert Theorems -/
private theorem test_exported_bridges_std3 : True := by
  let _ := @lkAddDeclIndFullMod_checkAcyclicTrie; let _ := @lkAddDeclIndFullMod_roOk
  let _ := @lkAddDeclIndFullMod_fns_length; let _ := @lkFullLayer1_nestedExtOk
  let _ := @lkInd_fns_sub_lkAddDeclIndFullMod; let _ := @lkIndNested_fns_sub_lkAddDeclIndFullMod
  let _ := @lkQuot_fns_sub_lkAddDeclIndFullMod; let _ := @lkAddDecl_fns_sub_lkAddDeclIndFullMod
  let _ := @lkAddDeclIndFullMod_fns_wf; let _ := @lkAddDeclIndFullMod_moduleOkRoInd
  let _ := @lk_env_add_decl_full_wpRoInd; let _ := @lk_env_add_quot_full_wpRoInd
  let _ := @lk_env_add_inductive_full_wpRoInd; let _ := @lk_ind_add_core_full_wpRoInd
  let _ := @lkAddDeclIndFullCert; let _ := @TcSoundOps.toBoundedTop; let _ := @wfStd3B_closed
  let _ := @trEnv'_addInduct_pres; let _ := @addInduct_wfStd3StdHooks; let _ := @addInduct_wfStd3B8
  let _ := @nestedInductReduction_wfStd3StdHooks; let _ := @nestedInductReduction_wfStd3B8
  let _ := @lk_ind_add_core_cic_sound_unbounded; let _ := @lk_ind_add_core_cic_sound_bounded
  let _ := @lk_env_add_inductive_cic_sound_unbounded
  let _ := @lk_env_add_inductive_cic_sound_bounded; let _ := @envFreshAligned_empty
  let _ := @envFreshAligned_addConstRaw; let _ := @envFreshAligned_addDefn
  let _ := @envFreshAligned_addQuot; let _ := @envFreshAligned_addInduct
  let _ := @isStd3Safe_ax_respectsStdHooks; let _ := @quot_respectsStdHooks
  let _ := @singleName_respectsStdHooks; let _ := @addDeclB_quot8; let _ := @addDeclB_ax8
  let _ := @trEnv'_addConst_cic; let _ := @lkLeanCheckConstantValSpec_cic_sound
  let _ := @lkLeanCheckConstantValSpec_cic_sound_bounded
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound_bounded
  let _ := @lkLeanAddMutualSpec_rejects_safe; let _ := @lkEnvAddQuotSpec_cic_sound
  let _ := @lk_env_add_decl_cic_sound_unbounded; let _ := @lk_env_add_decl_cic_sound_bounded
  let _ := @lk_env_add_decl_tr_cic_sound_unbounded; let _ := @lk_env_add_decl_tr_cic_sound_bounded
  let _ := @lk_env_add_decl_nested_sound_unbounded.{0}
  let _ := @lk_env_add_decl_nested_sound_bounded
  let _ := @lk_env_add_decl_seq_cic_sound_unbounded.{0}
  let _ := @lk_env_add_decl_seq_cic_sound_bounded
  trivial

#assert_std3 test_exported_bridges_std3

/-! ## 3. Structural Module & Coverage Checks (`609`-Fn `lkAddDeclIndFullMod`) -/

theorem test_full_mod_structure :
    lkAddDeclIndFullMod.checkAcyclicTrie = true ∧
    lkAddDeclIndFullMod.fns.all (fun fn => fn.checkRoOk []) = true ∧
    lkAddDeclIndFullMod.fns.length = 609 ∧ lkAddDeclIndFullMod.externs.length = 7 ∧
    lk_env_add_decl ∈ lkAddDeclIndFullMod.fns ∧ lk_env_add_quot ∈ lkAddDeclIndFullMod.fns ∧
    lk_env_add_inductive ∈ lkAddDeclIndFullMod.fns ∧
    lk_ind_add_core ∈ lkAddDeclIndFullMod.fns :=
  ⟨lkAddDeclIndFullCert.acyclicTrie, lkAddDeclIndFullCert.roOk, lkAddDeclIndFullCert.fnCount,
   lkAddDeclIndFullCert.extCount,
   lkAddDeclIndFullCert.declCovered lk_env_add_decl (by simp [lkAddDecl_fns, lkAddDeclCore_fns]),
   lkAddDeclIndFullCert.quotCovered lk_env_add_quot (by simp [lkQuot_fns, lkQuotCore_fns]),
   lkAddDeclIndFullCert.nestCovered lk_env_add_inductive
     (by simp [lkIndNested_fns, lkIndNestedEntrySrc_fns]),
   lkAddDeclIndFullCert.indCovered lk_ind_add_core (by simp [lkInd_fns, lkIndRecCheckSrc_fns])⟩

theorem test_full_moduleOkRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv)
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) :
    ModuleOkRoInd (lkAddDeclIndFullEnv Γext Ψ) Ψ lkAddDeclIndFullMod :=
  lkAddDeclIndFullCert.moduleOk Γext Ψ hΨm

/-! ## 4. Concrete Finite-`Mem 64` Closed-Module Witnesses (`Γext := False`, `Ψ := False`) -/

/-- **Concrete Finite-`Mem 64` Witness 1 (`lk_env_add_decl` on `quotDecl` idempotent path)**:
executes compiled `lk_env_add_decl.body` inside `609`-fn `lkAddDeclIndFullMod_moduleOkRoInd`
(`Γext := False`, `Ψ := False`) on `decl = 9#64` (`quotDecl`) with concrete `LkEnv` (`quot_init=1`,
`upstream_env = NULL`), returning `rc = 0#32` with `m' = m0`! -/
theorem nv_full_mod_add_decl_quot_idempotent :
    let Γ0 : Env := fun _ _ _ _ _ _ _ => False
    let Ψ0 : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_env_add_decl.body (0x1000#64, 0x2000#64, 0x3000#64, 9#64, 1#32, 0x7000#64, ()) m0
        (fun (rc, ()) m' => rc = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro Γ0 Ψ0
  have hReg : region 0x3000#64 (32 + (4 + (12 + (8 + 8)))) ((List.replicate 64 0).At 0x3000#64) :=
    ⟨List.replicate 64 0, List.length_replicate, rfl⟩
  repeat rw [region_split (by decide)] at hReg
  rw [show 0x3000#64 + 32#64 + 4#64 + 12#64 = 0x3000#64 + 48#64 by decide] at hReg
  obtain ⟨m1, hm1⟩ := put32 1#32
    (show (region (0x3000#64 + 32#64) 4 ⋆ _) ((List.replicate 64 0).At 0x3000#64) by
      framecalc using hReg)
  obtain ⟨m0, hm0⟩ := put64 0#64 (show (region (0x3000#64 + 48#64) 8 ⋆ _) m1 by framecalc using hm1)
  have hEnvCells : ∃ R, (cell (t := i32) (0x3000#64 + 32#64) 1#32 ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ R) m0 := ⟨_, by framecalc using hm0⟩
  have hPsiM : ∀ ro, CodeSpecMono (Ψ0 ro) := fun _ _ _ _ _ _ _ _ h _ => False.elim h
  have hcs : CodeSpec.Conforms RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty)
      (Ψ0 RoState.empty) := fun _ _ hp => nomatch hp
  refine ⟨m0, lk_env_add_decl_full_wpRoInd Γ0 Ψ0 hPsiM RoState.empty hcs
    (lkAddDeclIndFullEnv_enter_add_decl ?_)⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec]
  rw [ite_eq_right (by decide : ¬ (0x1000#64 = 0#64 ∨ 0x3000#64 = 0#64 ∨ 9#64 = 0#64)),
      ite_eq_left (by decide : isTaggedScalar 9#64 = true),
      ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32),
      ite_eq_right (by decide : ¬ ((9#64 : BitVec 64) ≠ 9#64))]
  dsimp only [cSpec, cCall]
  let Γb := lkFullLayer3Base Γ0 Ψ0 RoState.empty
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ0 RoState.empty)
  have hsp7 : ss.take 22 = ss.take 7 ++
      ⟨lk_env_add_quot, fun _ => lkEnvAddQuotSpec
        (cSpec Γb "lk_expr_eqv" t4 [i32]) (cSpec Γb "lk_env_add_const" t4 [i32])
        (cSpec Γb "lk_env_find_rt" t4 t1)⟩ :: (ss.take 22).drop 8 := rfl
  refine ⟨_, ?_, fun _ _ hx => hx⟩; rw [hsp7]; refine envFold_bind_at (by decide) ?_
  dsimp only [lkEnvAddQuotSpec, lkLeanEnvAddQuotSpec, lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  rw [ite_eq_right (by decide : ¬ (0x1000#64 = 0#64 ∨ 0x3000#64 = 0#64))]
  rcases hEnvCells with ⟨R, hmc⟩; refine ⟨1#32, 0#64, R, hmc, ?_⟩
  simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, not_true_eq_false,
    ↓reduceIte]; exact ⟨trivial, trivial⟩

/-- **Concrete Finite-`Mem 64` Witness 2 (`lk_env_add_decl` rejects safe `mutualDefnDecl` even when
`check = 0`)**: executes compiled `lk_env_add_decl.body` inside `609`-fn
`lkAddDeclIndFullMod_moduleOkRoInd` (`Γext := False`, `Ψ := False`) on a concrete `mutualDefnDecl`
(`safety = 1#8`), returning `rc = 13#32` (`LK_ERR_OTHER`) with `m' = m0`! -/
theorem nv_full_mod_add_decl_mutual_rejects_safe :
    let Γ0 : Env := fun _ _ _ _ _ _ _ => False
    let Ψ0 : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty) (Ψ0 RoState.empty)
        lk_env_add_decl.body (0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0#32, 0x7000#64, ()) m0
        (fun (rc, ()) m' => rc = 13#32 ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro Γ0 Ψ0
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
  have hPsiM : ∀ ro, CodeSpecMono (Ψ0 ro) := fun _ _ _ _ _ _ _ _ h _ => False.elim h
  have hcs : CodeSpec.Conforms RoState.empty (lkAddDeclIndFullEnv Γ0 Ψ0 RoState.empty)
      (Ψ0 RoState.empty) := fun _ _ hp => nomatch hp
  refine ⟨m0, lk_env_add_decl_full_wpRoInd Γ0 Ψ0 hPsiM RoState.empty hcs
    (lkAddDeclIndFullEnv_enter_add_decl ?_)⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨hdrMut, _, by framecalc using hm0, ?_⟩; dsimp only [hdrMut]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
  dsimp only [cSpec, cCall]
  let Γb := lkFullLayer3Base Γ0 Ψ0 RoState.empty
  let ss := lkQuotAddDeclCoreSteps Γb (Ψ0 RoState.empty)
  have hsp21 : ss.take 22 = ss.take 21 ++
      [⟨lean__add_mutual, fun Γc =>
        lkLeanAddMutualSpec
          (cSpec Γc "lean__check_constant_val" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__check_val_has_type" [i64, i64, i64, i64, i32, i64] [.bool, i32])
          (cSpec Γc "lean__env_store_const" [i64, i64, i64, i64, i32] [.bool, i32])⟩] := rfl
  refine ⟨_, ?_, fun _ _ hx => hx⟩; rw [hsp21]; refine envFold_bind_at (by decide) ?_
  dsimp only [lkLeanAddMutualSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkListHeadSpec,
    lkScalarU8GetSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨hdrMut, _, by framecalc using hm0, ?_⟩; dsimp only [hdrMut]; rw [ite_eq_right (by decide)]
  refine ⟨0x5000#64, _, by framecalc using hm0, ?_⟩; rw [ite_eq_right (by decide)]
  refine ⟨0x6000#64, _, by framecalc using hm0, 1#8, _, by framecalc using hm0, ?_⟩
  rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩

/-! ## 5. Concrete 5-Declaration Sequence from Empty `LkEnv` (`False`, `True`, `Bool`, `idBool`,
`true_ok`) Instantiating `lk_env_add_decl_seq_cic_sound_bounded` & `_unbounded` -/
-- Concrete `Mem 64` realization (`[0x3000, 0x7100)`): `LkEnv` (`0x3000`), `4` slots (`0x3100`),
-- `d1..d3` (`0x4100..0x4300`), `d4` (`0x4400` + `"idBool"` at `0x4800`), `d5` (`0x4500` +
-- `"true_ok"` at `0x4900`), and `LkAddDeclTcOps` (`0x7000`, `56` B).
private def nvSeqAddrs : LkTcCallbackAddrs :=
  { checkFn := 0xA000#64, ensureSortFn := 0xA008#64, isPropFn := 0xA010#64
  , isDefEqFn := 0xA018#64, addIndFn := 0xA020#64, tcCtx := 0x8000#64
  , indWhnfFn := 0xA028#64, indInferFn := 0xA030#64, indCheckFn := 0xA038#64
  , indEnsSortFn := 0xA040#64, indEnsTypeFn := 0xA048#64, indIsDefEqFn := 0xA050#64
  , indTcCtx := 0x8000#64 }

/-- Read-only heap objects for the 5-declaration concrete witness (function-pointer slots of
`LkAddDeclTcOps`, decl headers/fields for `d1..d5`, name/string objects `"idBool"`/`"true_ok"`,
and expression headers paired with their REAL cached `LkExpr.data` words!). Excludes only the
mutable 4B `ops->err_buf` cell at `0x7000 + 48` (and 4B pad at `0x7000 + 52`). -/
private def nvSeqRoStaticMem : Mem 64 → Prop :=
  cell64 0x7000#64 0xA000#64 ⋆ cell64 (0x7000#64 + 8#64) 0xA008#64 ⋆
  cell64 (0x7000#64 + 16#64) 0xA010#64 ⋆ cell64 (0x7000#64 + 24#64) 0xA018#64 ⋆
  cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ cell64 (0x7000#64 + 40#64) 0x8000#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
  LeanObjHdr.bytesRep.atPtr 0x4200#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
  LeanObjHdr.bytesRep.atPtr 0x4300#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
  LeanObjHdr.bytesRep.atPtr 0x4400#64 ⟨0#32, 16#16, 1#8, 1#8⟩ ⋆
  cell64 (0x4400#64 + 8#64) 0x4440#64 ⋆ cell64 (0x4440#64 + 8#64) 0x4480#64 ⋆
  cell64 (0x4440#64 + 16#64) 0x44C0#64 ⋆ cell (t := i8) (0x4440#64 + 40#64) 1#8 ⋆
  cell64 (0x4480#64 + 8#64) 0x4800#64 ⋆ cell64 (0x4480#64 + 16#64) 1#64 ⋆
  cell64 (0x4480#64 + 24#64) 0x44E0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x44C0#64 ⟨0#32, 32#16, 0#8, 6#8⟩ ⋆
  cell64 (0x44C0#64 + 8#64) nvLkIdBoolValExpr.data ⋆
  LeanObjHdr.bytesRep.atPtr 0x44E0#64 ⟨0#32, 32#16, 0#8, 7#8⟩ ⋆
  cell64 (0x44E0#64 + 8#64) nvLkIdBoolTy.data ⋆
  LeanObjHdr.bytesRep.atPtr 0x4800#64 ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆ cell64 (0x4800#64 + 8#64) 1#64 ⋆
  cell64 (0x4800#64 + 16#64) 0x4840#64 ⋆ cell64 (0x4800#64 + 24#64) nvNmIdBool.hash ⋆
  cell64 (0x4840#64 + 8#64) 7#64 ⋆ bytes (0x4840#64 + 32#64) "idBool".toUTF8.toList ⋆
  LeanObjHdr.bytesRep.atPtr 0x4500#64 ⟨0#32, 16#16, 1#8, 2#8⟩ ⋆
  cell64 (0x4500#64 + 8#64) 0x4540#64 ⋆ cell64 (0x4540#64 + 8#64) 0x4580#64 ⋆
  cell64 (0x4540#64 + 16#64) 0x45C0#64 ⋆ cell64 (0x4580#64 + 8#64) 0x4900#64 ⋆
  cell64 (0x4580#64 + 16#64) 1#64 ⋆ cell64 (0x4580#64 + 24#64) 0x45E0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x45C0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆
  cell64 (0x45C0#64 + 8#64) (LkExpr.const nvNmTrueIntro []).data ⋆
  LeanObjHdr.bytesRep.atPtr 0x45E0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆
  cell64 (0x45E0#64 + 8#64) (LkExpr.const nvNmTrue []).data ⋆
  LeanObjHdr.bytesRep.atPtr 0x4900#64 ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆ cell64 (0x4900#64 + 8#64) 1#64 ⋆
  cell64 (0x4900#64 + 16#64) 0x4940#64 ⋆ cell64 (0x4900#64 + 24#64) nvNmTrueOk.hash ⋆
  cell64 (0x4940#64 + 8#64) 8#64 ⋆ bytes (0x4940#64 + 32#64) "true_ok".toUTF8.toList

private def nvSeqStaticMem : Mem 64 → Prop :=
  nvSeqRoStaticMem ⋆ cell (t := i32) (0x7000#64 + 48#64) 0#32 ⋆
  cell (t := i32) (0x7000#64 + 52#64) 0#32

private def nvSeqEnvFrame (len ver : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (errB qi tl : BitVec 32) (upGen : BitVec 64) (slots : List LkEnvSlot) (R : Mem 64 → Prop),
    slots.length = 4 ∧ (∀ s ∈ slots, (s.state &&& 3#64) ≠ 2#64) ∧
    (cell (t := i32) (0x7000#64 + 48#64) errB ⋆ nvSeqRoStaticMem ⋆
     lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi tl ver 0#64 upGen ⋆
     lkEnvSlots 0x3100#64 slots ⋆ R) m

/-- Concrete, memory-grounded `LkHeapDen` realization for the 5-declaration witness:
- `denName`: concrete `UpNameAt m p nm`,
- `denLps`: concrete nil `lkUpNameListAt m [] p`,
- `denExpr`: grounded in BOTH concrete `LeanObjHdr` tag (`4`/`6`/`7`) AND real `LkExpr.data` cell
  in `m`,
- `denVExpr`: grounded in concrete `LeanObjHdr` tag in `m` for heap pointers (and tagged scalars
  `1`/`3`/`5` for TC-returned types),
- `denLctx`: non-tautological empty-lctx predicate checking nil scalar `1#64` or concrete empty
  `LkLocalCtx` header cells `(head = 1#64, size = 0#64)` in `m`,
- `denEnv`: concrete `LkEnv` struct (`cap = 4`, `len`, `tombs = 0`, `ver`, `upstream = NULL`, 4
  non-tombstone slots) + `nvSeqRoStaticMem` + `ops->err_buf` cell! -/
private def nvSeqDenVExpr (m : Mem 64) (p : BitVec 64) (v : VExpr) : Prop :=
  (((p = 0x44E0#64 ∧ ∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 7#8⟩ ⋆ R) m) ∨
    p = 3#64) ∧ v = nvVIdBoolTy) ∨
  (p = 0x44C0#64 ∧ (∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 6#8⟩ ⋆ R) m) ∧
    v = nvVIdBoolVal) ∨
  (((p = 0x45E0#64 ∧ ∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆ R) m) ∨
    p = 5#64) ∧ v = .const vNameTrue []) ∨
  (p = 0x45C0#64 ∧ (∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆ R) m) ∧
    v = .const vNameTrueIntro []) ∨
  (p = 1#64 ∧ (v = .sort (.succ .zero) ∨ v = .sort .zero))

private def nvSeqDen : LkHeapDen :=
  { denName := fun m p nm => UpNameAt m p nm
  , denLps := fun m p lps => lps = [] ∧ lkUpNameListAt m [] p
  , denExpr := fun m p e =>
      (p = 0x44E0#64 ∧ e = nvLkIdBoolTy ∧
        ∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 7#8⟩ ⋆
              cell64 (p + 8#64) nvLkIdBoolTy.data ⋆ R) m) ∨
      (p = 0x44C0#64 ∧ e = nvLkIdBoolValExpr ∧
        ∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 6#8⟩ ⋆
              cell64 (p + 8#64) nvLkIdBoolValExpr.data ⋆ R) m) ∨
      (p = 0x45E0#64 ∧ e = .const nvNmTrue [] ∧
        ∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆
              cell64 (p + 8#64) (LkExpr.const nvNmTrue []).data ⋆ R) m) ∨
      (p = 0x45C0#64 ∧ e = .const nvNmTrueIntro [] ∧
        ∃ R, (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆
              cell64 (p + 8#64) (LkExpr.const nvNmTrueIntro []).data ⋆ R) m)
  , denVExpr := nvSeqDenVExpr
  , denLctx := fun m p Δ =>
      Δ = .empty ∧ (p = 1#64 ∨ ∃ R, (cell64 p 1#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ R) m)
  , denEnv := fun m envP lkenv =>
      envP = 0x3000#64 ∧
      ((lkenv = {} ∧ nvSeqEnvFrame 0#64 0#64 m) ∨
       (lkenv = nvLkEnv1 ∧ nvSeqEnvFrame 0#64 1#64 m) ∨
       (lkenv = nvLkEnv2 ∧ nvSeqEnvFrame 0#64 2#64 m) ∨
       (lkenv = nvLkEnv3 ∧ nvSeqEnvFrame 0#64 3#64 m) ∨
       (lkenv = nvLkEnv4 ∧ nvSeqEnvFrame 1#64 4#64 m) ∨
       (lkenv = nvLkEnv5 ∧ nvSeqEnvFrame 2#64 5#64 m))
  , denOwn := fun m _ _ os => ∀ p ∈ os, ∃ v, nvSeqDenVExpr m p v }

/-- Concrete `Γext` providing `lk_expr_check_structural` returning `0#32` on our 4 well-formed
concrete `Expr` pointers and `lk_env_update_clean_single` preserving heap memory. -/
private def nvSeqGammaExt : Env :=
  fun f as bs xs m Q _ =>
    (f = "lk_expr_check_structural" ∧ ∃ (ha : as = [i64, i64]) (hb : bs = [i32]),
      (ha ▸ xs : Tup Val [i64, i64]).1 = 0x1000#64 ∧
      ((ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x44E0#64 ∨
       (ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x44C0#64 ∨
       (ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x45E0#64 ∨
       (ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x45C0#64) ∧
      Q (hb ▸ (0#32, ())) m) ∨
    (f = "lk_env_update_clean_single" ∧ ∃ (ha : as = [i64, i64, i64, i64]) (hb : bs = [i32]),
      (ha ▸ xs : Tup Val [i64, i64, i64, i64]).1 = 0x1000#64 ∧
      Q (hb ▸ (0#32, ())) m)

/-- Concrete monotonic `CodeSpecEnv` `Ψ` for the 5-declaration witness:
- `addIndFn = 0xA020`: advances `LkEnv.ver` (`0 → 1 → 2 → 3`) at `0x3028` and returns `0#32`
  on `0x4100` (`False`), `0x4200` (`True`), `0x4300` (`Bool`),
- `checkFn = 0xA000`: checks `LkEnv.ver` (`3` for `idBool`, `4` for `true_ok`) and returns the
  inferred type pointer with `errBuf = 0#32`,
- `ensureSortFn = 0xA008`: returns `1#64` with `errBuf = 0#32` for `idBool`/`true_ok` types,
- `isPropFn = 0xA010`: returns `1#32` on `0x45E0` (`True`) at `ver = 4` with `errBuf = 0#32`,
- `isDefEqFn = 0xA018`: returns `1#32` on reflexive type equality at `ver = 3` / `ver = 4`. -/
private def nvSeqPsi : RoState → CodeSpecEnv := fun _ fn as bs xs m Q _ =>
  (fn = 0xA020#64 ∧ ∃ (ha : as = [i64, i64, i64, i64, i64, i64]) (hb : bs = [i32]),
    let args := ha ▸ xs
    args.1 = 0x8000#64 ∧ args.2.1 = 0x1000#64 ∧ args.2.2.2.1 = 0x3000#64 ∧
    ∃ (ver : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (0x3000#64 + 40#64) ver ⋆ cell64 (0x3000#64 + 48#64) 0#64 ⋆ R) m ∧
      ((args.2.2.2.2.1 = 0x4100#64 ∧ ver = 0#64) ∨
       (args.2.2.2.2.1 = 0x4200#64 ∧ ver = 1#64) ∨
       (args.2.2.2.2.1 = 0x4300#64 ∧ ver = 2#64)) ∧
      ∀ m', (cell64 (0x3000#64 + 40#64) (ver + 1#64) ⋆ cell64 (0x3000#64 + 48#64) 0#64 ⋆ R) m' →
        Q (hb ▸ (0#32, ())) m') ∨
  (fn = 0xA000#64 ∧ ∃ (ha : as = [i64, i64, i32, i64, i64, i64]) (hb : bs = [i64]),
    let args := ha ▸ xs
    args.1 = 0x8000#64 ∧ args.2.1 = 0x3000#64 ∧ args.2.2.1 = 1#32 ∧ args.2.2.2.2.1 = 1#64 ∧
    args.2.2.2.2.2.1 = 0x7000#64 + 48#64 ∧
    (((∃ R, (cell64 (0x3000#64 + 40#64) 3#64 ⋆ R) m) ∧
      ((args.2.2.2.1 = 0x44E0#64 ∧ Q (hb ▸ (1#64, ())) m) ∨
       (args.2.2.2.1 = 0x44C0#64 ∧ Q (hb ▸ (3#64, ())) m))) ∨
     ((∃ R, (cell64 (0x3000#64 + 40#64) 4#64 ⋆ R) m) ∧
      ((args.2.2.2.1 = 0x45E0#64 ∧ Q (hb ▸ (1#64, ())) m) ∨
       (args.2.2.2.1 = 0x45C0#64 ∧ Q (hb ▸ (5#64, ())) m))))) ∨
  (fn = 0xA008#64 ∧ ∃ (ha : as = [i64, i64, i32, i64, i64, i64]) (hb : bs = [i64]),
    let args := ha ▸ xs
    args.1 = 0x8000#64 ∧ args.2.1 = 0x3000#64 ∧ args.2.2.1 = 1#32 ∧
    args.2.2.2.1 = 1#64 ∧ args.2.2.2.2.2.1 = 0x7000#64 + 48#64 ∧
    (((∃ R, (cell64 (0x3000#64 + 40#64) 3#64 ⋆ R) m) ∧ args.2.2.2.2.1 = 0x44E0#64) ∨
     ((∃ R, (cell64 (0x3000#64 + 40#64) 4#64 ⋆ R) m) ∧ args.2.2.2.2.1 = 0x45E0#64)) ∧
    Q (hb ▸ (1#64, ())) m) ∨
  (fn = 0xA010#64 ∧ ∃ (ha : as = [i64, i64, i32, i64, i64]) (hb : bs = [i32]),
    let args := ha ▸ xs
    args.1 = 0x8000#64 ∧ args.2.1 = 0x3000#64 ∧ args.2.2.1 = 1#32 ∧
    args.2.2.2.1 = 0x45E0#64 ∧ args.2.2.2.2.1 = 0x7000#64 + 48#64 ∧
    (∃ R, (cell64 (0x3000#64 + 40#64) 4#64 ⋆ R) m) ∧
    Q (hb ▸ (1#32, ())) m) ∨
  (fn = 0xA018#64 ∧ ∃ (ha : as = [i64, i64, i32, i64, i64, i64]) (hb : bs = [i32]),
    let args := ha ▸ xs
    args.1 = 0x8000#64 ∧ args.2.1 = 0x3000#64 ∧ args.2.2.1 = 1#32 ∧
    args.2.2.2.2.2.1 = 0x7000#64 + 48#64 ∧
    (((∃ R, (cell64 (0x3000#64 + 8#64) 4#64 ⋆ cell64 (0x3000#64 + 16#64) 0#64 ⋆
        cell64 (0x3000#64 + 24#64) 0#64 ⋆ cell64 (0x3000#64 + 40#64) 3#64 ⋆
        cell64 (0x3000#64 + 48#64) 0#64 ⋆ R) m) ∧
      args.2.2.2.1 = 3#64 ∧ args.2.2.2.2.1 = 0x44E0#64) ∨
     ((∃ R, (cell64 (0x3000#64 + 8#64) 4#64 ⋆ cell64 (0x3000#64 + 16#64) 1#64 ⋆
        cell64 (0x3000#64 + 24#64) 0#64 ⋆ cell64 (0x3000#64 + 40#64) 4#64 ⋆
        cell64 (0x3000#64 + 48#64) 0#64 ⋆ R) m) ∧
      args.2.2.2.1 = 5#64 ∧ args.2.2.2.2.1 = 0x45E0#64)) ∧
    Q (hb ▸ (1#32, ())) m)
private theorem nvSeqPsi_mono (ro : RoState) : CodeSpecMono (nvSeqPsi ro) := by
  intro fn as bs xs m Q1 Q2 h hi
  rcases h with ⟨rfl, ha, hb, h1, h2, h3, ver, R, hm, hbr, hk⟩ |
    ⟨rfl, ha, hb, h1, h2, h3, h4, h5, hbr⟩ |
    ⟨rfl, ha, hb, h1, h2, h3, h4, h5, h6, hq⟩ |
    ⟨rfl, ha, hb, h1, h2, h3, h4, h5, h6, hq⟩ |
    ⟨rfl, ha, hb, h1, h2, h3, h4, h5, hq⟩
  · exact Or.inl ⟨rfl, ha, hb, h1, h2, h3, ver, R, hm, hbr, fun m' hm' => hi _ _ (hk m' hm')⟩
  · refine Or.inr (Or.inl ⟨rfl, ha, hb, h1, h2, h3, h4, h5, ?_⟩)
    rcases hbr with ⟨hv, ⟨he, hq⟩ | ⟨he, hq⟩⟩ | ⟨hv, ⟨he, hq⟩ | ⟨he, hq⟩⟩
    · exact Or.inl ⟨hv, Or.inl ⟨he, hi _ _ hq⟩⟩
    · exact Or.inl ⟨hv, Or.inr ⟨he, hi _ _ hq⟩⟩
    · exact Or.inr ⟨hv, Or.inl ⟨he, hi _ _ hq⟩⟩
    · exact Or.inr ⟨hv, Or.inr ⟨he, hi _ _ hq⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, ha, hb, h1, h2, h3, h4, h5, h6, hi _ _ hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, hb, h1, h2, h3, h4, h5, h6, hi _ _ hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, hb, h1, h2, h3, h4, h5, hi _ _ hq⟩)))
private theorem cell64_val_eq {m : Mem 64} {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
private theorem nvDenEnv_ver_eq {m : Mem 64} {lkenv : LkEnv} {v : BitVec 64} {R : Mem 64 → Prop}
    (hDen : nvSeqDen.denEnv m 0x3000#64 lkenv) (hv : (cell64 (0x3000#64 + 40#64) v ⋆ R) m) :
    (v = 0#64 → lkenv = {}) ∧ (v = 1#64 → lkenv = nvLkEnv1) ∧ (v = 2#64 → lkenv = nvLkEnv2) ∧
    (v = 3#64 → lkenv = nvLkEnv3) ∧ (v = 4#64 → lkenv = nvLkEnv4) ∧
    (v = 5#64 → lkenv = nvLkEnv5) := by
  have hVer : ∀ {len ver}, nvSeqEnvFrame len ver m → ver = v := by
    rintro len ver ⟨_, _, _, _, _, _, _, _, hmf⟩
    unfold lkEnvFullMem at hmf
    exact cell64_val_eq (by framecalc using hmf) hv
  rcases hDen with ⟨_, ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ |
    ⟨rfl, hf⟩ | ⟨rfl, hf⟩⟩ <;>
  · have hEq := hVer hf; subst hEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; first | rfl | cases h)
private theorem nv_htB_const {bud : VBudget} {env : CicEnv} {U : Nat} {v : Nat → Nat}
    {nm : VName} {ty : VExpr} (hf : env.constants nm = some ⟨0, ty⟩) (hb : bud.okConst nm [])
    (Γ : List VExpr) (hI : ty.instL [] = ty := by rfl) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (.const nm []) ty :=
  hI ▸ IsDefEqB.constDF (ls1 := []) (ls2 := []) hf rfl rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hb
private theorem nvSeq_tcSound_step {bud : VBudget} {env : CicEnv} {lkenv : LkEnv}
    (htr : TrEnv' lkenv env) :
    ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal nvSeqDen nvSeqAddrs (nvSeqPsi RoState.empty)
      env lkenv 0x3000#64 := by
  let okV : List Nat → Prop := fun _ =>
    bud.okConst vNameBool [] ∧ bud.okConst vNameTrue [] ∧ bud.okConst vNameTrueIntro []
  have hLpsNil : ∀ {m : Mem 64} {lps : List LkName}, lkUpNameListAt m lps 1#64 → lps = [] := by
    intro m lps h; cases lps with
    | nil => rfl
    | cons _ _ => dsimp only [lkUpNameListAt] at h; exact absurd h.1 (by decide)
  have hChkB : ∀ {lps : List LkName} {eE : LkExpr}
      {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
      nvSeqDen.denEnv m 0x3000#64 lkenv → nvSeqDen.denOwn m 0x3000#64 lkenv os →
      nvSeqDen.denLps m lpsPtr lps → nvSeqDen.denExpr m ePtr eE →
      nvSeqPsi RoState.empty 0xA000#64 [i64, i64, i32, i64, i64, i64] [i64]
        (0x8000#64, 0x3000#64, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      nvSeqPsi RoState.empty 0xA000#64 [i64, i64, i32, i64, i64, i64] [i64]
        (0x8000#64, 0x3000#64, 1#32, ePtr, lpsPtr, errPtr, ()) m
        (fun (raw, ()) m1 => Q (raw, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
            ∃ e' ty', TrExprS env lkenv lps .empty eE e' ∧ nvSeqDen.denVExpr m1 raw ty' ∧
              env.HasType lps.length [] e' ty' ∧ e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
              e'.hasConst (fun n => (env.constants n).isNone) = false ∧
              ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
              (∀ us, us.length = lps.length → okV us →
                HasTypeB (fun k => k ≤ 8) bud env lps.length (fun i => us.getD i 0) [] e' ty') ∧
              nvSeqDen.denEnv m1 0x3000#64 lkenv ∧
              nvSeqDen.denOwn m1 0x3000#64 lkenv (raw :: os) ∧
              (∀ p e, nvSeqDen.denExpr m p e → nvSeqDen.denExpr m1 p e) ∧
              (∀ p v, nvSeqDen.denVExpr m p v → nvSeqDen.denVExpr m1 p v)))
        (fun _ _ _ _ => False) := by
    intro lps eE ePtr lpsPtr errPtr m os Q hEnv hOwn hLps hExpr hCall
    rcases hCall with ⟨h0, _⟩ | ⟨_, _, _, h1, h2, h3', h4', h5', hbr⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨h0, _⟩ <;> try (cases h0; done)
    dsimp only at h1 h2 h3' h4' h5' hbr; subst h4'; have rflLps := hLps.1; subst rflLps
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', rfl, h5', ?_⟩)
    rcases hbr with ⟨⟨R3, hm3⟩, ⟨rfl, hq⟩ | ⟨rfl, hq⟩⟩ | ⟨⟨R4, hm4⟩, ⟨rfl, hq⟩ | ⟨rfl, hq⟩⟩
    · have hLk3 := (nvDenEnv_ver_eq hEnv hm3).2.2.2.1 rfl; subst hLk3
      rcases hExpr with ⟨_, rfl, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try (cases h'; done)
      obtain ⟨_, htrT, _, hTyT, _, hWfT, _, hUT, _, _⟩ := nv_idBool_typing (bud := bud) htr
      have hFB := nv_find_bool_of_tr3 htr
      have hDv : nvSeqDen.denVExpr m 1#64 (.sort (.succ .zero)) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
      refine Or.inl ⟨⟨R3, hm3⟩, Or.inl ⟨rfl, hq, fun _ _ =>
        ⟨nvVIdBoolTy, .sort (.succ .zero), htrT, hDv,
          hTyT, hWfT, VExpr.wf_of_wfBool (by decide), hUT, rfl, fun us hl hok => by
            have hn := List.eq_nil_of_length_eq_zero hl; subst hn
            exact .defeq (by simp [VLevel.eval])
              (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero)
                ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval]) (by simp [VLevel.eval]))
              (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval])
                (nv_htB_const hFB hok.1 []) (nv_htB_const hFB hok.1 _)),
          hEnv, fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, hDv⟩) (hOwn p),
          fun _ _ h => h, fun _ _ h => h⟩⟩⟩
    · have hLk3 := (nvDenEnv_ver_eq hEnv hm3).2.2.2.1 rfl; subst hLk3
      rcases hExpr with ⟨h', _⟩ | ⟨_, rfl, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try (cases h'; done)
      obtain ⟨_, _, htrV, _, hTyV, hWfT, hWfV, hUT, hUV, hBV⟩ := nv_idBool_typing (bud := bud) htr
      have hDv : nvSeqDen.denVExpr m 3#64 nvVIdBoolTy := Or.inl ⟨Or.inr rfl, rfl⟩
      exact Or.inl ⟨⟨R3, hm3⟩, Or.inr ⟨rfl, hq, fun _ _ =>
        ⟨nvVIdBoolVal, nvVIdBoolTy, htrV, hDv, hTyV, hWfV, hWfT, hUV, hUT,
          fun us hl hok => hBV us hl hok.1, hEnv,
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, hDv⟩) (hOwn p),
          fun _ _ h => h, fun _ _ h => h⟩⟩⟩
    · have hLk4 := (nvDenEnv_ver_eq hEnv hm4).2.2.2.2.1 rfl; subst hLk4
      rcases hExpr with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl, _⟩ | ⟨h', _⟩ <;> try (cases h'; done)
      obtain ⟨_, htrT, _, hTyT, _, hWfT, _, hUT, _, _⟩ := nv_trueOk_typing (bud := bud) htr
      have hDv : nvSeqDen.denVExpr m 1#64 (.sort .zero) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
      refine Or.inr ⟨⟨R4, hm4⟩, Or.inl ⟨rfl, hq, fun _ _ =>
        ⟨.const vNameTrue [], .sort .zero, htrT, hDv,
          hTyT, hWfT, VExpr.wf_of_wfBool (by decide), hUT, rfl, fun us hl hok => by
            have hn := List.eq_nil_of_length_eq_zero hl; subst hn
            exact nv_htB_const (nv_find_true_of_tr4 htr).1 hok.2.1 [],
          hEnv, fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, hDv⟩) (hOwn p),
          fun _ _ h => h, fun _ _ h => h⟩⟩⟩
    · have hLk4 := (nvDenEnv_ver_eq hEnv hm4).2.2.2.2.1 rfl; subst hLk4
      rcases hExpr with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl, _⟩ <;> try (cases h'; done)
      obtain ⟨_, _, htrV, _, hTyV, hWfT, hWfV, hUT, hUV, hBV⟩ := nv_trueOk_typing (bud := bud) htr
      have hDv : nvSeqDen.denVExpr m 5#64 (.const vNameTrue []) :=
        Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))
      exact Or.inr ⟨⟨R4, hm4⟩, Or.inr ⟨rfl, hq, fun _ _ =>
        ⟨.const vNameTrueIntro [], .const vNameTrue [], htrV, hDv, hTyV, hWfV, hWfT, hUV, hUT,
          fun us hl hok => hBV us hl hok.2.2, hEnv,
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, hDv⟩) (hOwn p),
          fun _ _ h => h, fun _ _ h => h⟩⟩⟩
  refine ⟨okV,
    { toTcSoundOps :=
        { codeSpec_mono := nvSeqPsi_mono RoState.empty
        , check_sound := fun hE hO hL hX _ _ _ hC =>
            nvSeqPsi_mono RoState.empty _ _ _ _ _ _ _ (hChkB hE hO hL hX hC)
              fun _ _ ⟨hq, hs⟩ => ⟨hq, fun he hr =>
                let ⟨e', ty', h1, h2, h3', h4', h5', _, _, _, h6', hO', h7', h8'⟩ := hs he hr
                ⟨e', ty', h1, h2, h3', h4', h5', h6', hO', h7', h8'⟩⟩
        , ensure_sort_sound := fun hE hO hS _ _ hHas hC => by
            rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, h1, h2, h3', h4', h5', hbr, hq⟩ |
              ⟨h0, _⟩ | ⟨h0, _⟩ <;> try (cases h0; done)
            dsimp only at h1 h2 h3' h4' h5' hbr
            refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', h4', h5', hbr, hq,
              fun _ _ => ?_⟩))
            rcases hS with ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ |
                ⟨_, rfl | rfl⟩ <;> try (rw [h4'] at h'; cases h')
            · have hDv : ∀ m0, nvSeqDen.denVExpr m0 1#64 (.sort (.succ .zero)) := fun _ =>
                Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
              exact ⟨.succ .zero, trivial, hHas, hDv _, hE,
                fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, hDv _⟩) (hO p),
                fun _ _ h => h, fun _ _ h => h⟩
            · have hDv : ∀ m0, nvSeqDen.denVExpr m0 1#64 (.sort .zero) := fun _ =>
                Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
              exact ⟨.zero, trivial, hHas, hDv _, hE,
                fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, hDv _⟩) (hO p),
                fun _ _ h => h, fun _ _ h => h⟩
        , is_prop_sound := fun hE hX hTr hC => by
            rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
              ⟨_, _, _, h1, h2, h3', h4', h5', ⟨R4, hm4⟩, hq⟩ | ⟨h0, _⟩ <;> try (cases h0; done)
            dsimp only at h1 h2 h3' h4' h5'
            have hLk4 := (nvDenEnv_ver_eq hE hm4).2.2.2.2.1 rfl; subst hLk4; rw [h4'] at hX
            rcases hX with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl, _⟩ | ⟨h', _⟩ <;> try (cases h'; done)
            cases hTr with
            | const hls =>
              simp only [lkLevelsToVLevels, Option.some.injEq] at hls; cases hls
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', h4', h5',
                ⟨R4, hm4⟩, hq, fun _ _ => ⟨nv_ht_const (nv_find_true_of_tr4 htr).1 _ [], hE,
                  fun _ _ h => h⟩⟩)))
        , is_def_eq_sound := fun hE hO hT hS _ hSU hC => by
            rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
              ⟨_, _, _, h1, h2, h3', h4', hbr, hq⟩ <;> try (cases h0; done)
            dsimp only at h1 h2 h3' h4' hbr
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h1, h2, h3', h4', hbr, hq,
              fun _ _ => ?_⟩)))
            rcases hbr with ⟨_, htE, hsE⟩ | ⟨_, htE, hsE⟩ <;> (rw [htE] at hT; rw [hsE] at hS)
            · rcases hT with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
                try cases h'
              rcases hS with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
                try cases h'
              exact ⟨hSU, hE, hO, fun _ _ h => h⟩
            · rcases hT with ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
                try cases h'
              rcases hS with ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
                try cases h'
              exact ⟨hSU, hE, hO, fun _ _ h => h⟩
        , whnf_sound := fun _ _ _ _ hC =>
            (by rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
        , ind_check_sound := fun _ _ _ _ hC =>
            (by rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
        , ind_is_def_eq_sound := fun _ _ _ _ _ hC =>
            (by rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0) }
    , check_bounded := fun hE hO hL hX _ _ _ hC => hChkB hE hO hL hX hC
    , is_def_eq_bounded := fun hE hO hT hS _ hSU hC => by
        rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨_, _, _, h1, h2, h3', h4', hbr, hq⟩ <;> try (cases h0; done)
        dsimp only at h1 h2 h3' h4' hbr
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h1, h2, h3', h4', hbr, hq,
          fun _ _ => ?_⟩)))
        rcases hbr with ⟨⟨R3, hm3⟩, htE, hsE⟩ | ⟨⟨R4, hm4⟩, htE, hsE⟩
        · have hLk3 := (nvDenEnv_ver_eq hE (show (cell64 (0x3000#64 + 40#64) 3#64 ⋆ _) _ by
            framecalc using hm3)).2.2.2.1 rfl; subst hLk3; rw [htE] at hT; rw [hsE] at hS
          rcases hT with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          rcases hS with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          have hFB := nv_find_bool_of_tr3 htr
          exact ⟨hSU, fun _ _ hok => ⟨.imax (.succ .zero) (.succ .zero), by simp [VLevel.eval],
            .forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval])
              (nv_htB_const hFB hok.1 []) (nv_htB_const hFB hok.1 _)⟩, hE, hO, fun _ _ h => h⟩
        · have hLk4 := (nvDenEnv_ver_eq hE (show (cell64 (0x3000#64 + 40#64) 4#64 ⋆ _) _ by
            framecalc using hm4)).2.2.2.2.1 rfl; subst hLk4; rw [htE] at hT; rw [hsE] at hS
          rcases hT with ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          rcases hS with ⟨⟨h', _⟩ | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          exact ⟨hSU, fun _ _ hok => ⟨.zero, by simp [VLevel.eval],
            nv_htB_const (nv_find_true_of_tr4 htr).1 hok.2.1 []⟩, hE, hO, fun _ _ h => h⟩ }⟩
private def nvSeqStateMem (len ver : BitVec 64) (slots : List LkEnvSlot) : Mem 64 → Prop :=
  lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
  lkEnvSlots 0x3100#64 slots ⋆ nvSeqStaticMem
private def nvSlots0 : List LkEnvSlot := List.replicate 4 ⟨0#64, 0#64, 0#64, 0#64⟩
private def nvIdx4 : BitVec 64 := nvNmIdBool.hash &&& 3#64
private def nvSlots4 : List LkEnvSlot :=
  nvSlots0.set nvIdx4.toNat ⟨0x4800#64, nvNmIdBool.hash, 0x4400#64, 1#64⟩
private theorem put64_4 {a : BitVec 64} (v0 v1 v2 v3 : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 32 ⋆ F) m) :
    ∃ m', (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆
      cell64 (a + 24#64) v3 ⋆ F) m' := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl] at h; repeat rw [region_split (by decide)] at h
  obtain ⟨m1, h1⟩ := put64 v0 (show (region a 8 ⋆ _) m by framecalc using h)
  obtain ⟨m2, h2⟩ := put64 v1 (show (region (a + 8#64) 8 ⋆ _) m1 by framecalc using h1)
  obtain ⟨m3, h3⟩ := put64 v2 (show (region (a + 8#64 + 8#64) 8 ⋆ _) m2 by framecalc using h2)
  obtain ⟨m4, h4⟩ := put64 v3 (show (region (_ + 8#64) 8 ⋆ _) m3 by framecalc using h3)
  rw [show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl,
      show a + 16#64 + 8#64 = a + 24#64 by rw [BitVec.add_assoc]; rfl] at h4
  exact ⟨m4, by framecalc using h4⟩
private theorem nv_build_mem0 : ∃ m0 R, (nvSeqStateMem 0#64 0#64 nvSlots0 ⋆ R) m0 := by
  have hReg : region 0x3000#64
      (64 + (192 + (128 + (3968 + (8 + (248 + (8 + (248 + (8 + (248 + (16 + (48 + (48 + (16 +
      (32 + (32 + (16 + (16 + (16 + (16 + (16 + (48 + (48 + (16 + (32 + (32 + (16 + (16 + (16 +
      (528 + (32 + (32 + (40 + (152 + (32 + (32 + (40 +
        (9880 + (56 + 200)))))))))))))))))))))))))))))))))))))))
      ((List.replicate 0x4100 0).At 0x3000#64) :=
    ⟨List.replicate 0x4100 0, List.length_replicate, rfl⟩
  repeat rw [region_split (by decide)] at hReg
  have ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :
      0x3000#64 + 64#64 + 192#64 = 0x3100#64 ∧
      0x3100#64 + 128#64 + BitVec.ofNat 64 3968 = 0x4100#64 ∧
      0x4100#64 + 8#64 + 248#64 = 0x4200#64 ∧ 0x4200#64 + 8#64 + 248#64 = 0x4300#64 ∧
      0x4300#64 + 8#64 + 248#64 = 0x4400#64 ∧ 0x4400#64 + 16#64 + 48#64 = 0x4440#64 ∧
      0x4440#64 + 48#64 + 16#64 = 0x4480#64 ∧ 0x4480#64 + 32#64 + 32#64 = 0x44C0#64 ∧
      0x44C0#64 + 16#64 + 16#64 = 0x44E0#64 ∧ 0x44E0#64 + 16#64 + 16#64 = 0x4500#64 ∧
      0x4500#64 + 16#64 + 48#64 = 0x4540#64 ∧ 0x4540#64 + 48#64 + 16#64 = 0x4580#64 ∧
      0x4580#64 + 32#64 + 32#64 = 0x45C0#64 ∧ 0x45C0#64 + 16#64 + 16#64 = 0x45E0#64 ∧
      0x45E0#64 + 16#64 + BitVec.ofNat 64 528 = 0x4800#64 ∧
      0x4800#64 + 32#64 + 32#64 = 0x4840#64 ∧ 0x4840#64 + 40#64 + 152#64 = 0x4900#64 ∧
      0x4900#64 + 32#64 + 32#64 = 0x4940#64 ∧
      0x4940#64 + 40#64 + BitVec.ofNat 64 9880 = 0x7000#64 := by decide
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] at hReg
  have mkEnv : ∀ {F m}, (region 0x3000#64 64 ⋆ F) m →
      ∃ m', (lkEnvFullMem 0x3000#64 0x3100#64 4#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ F) m' := by
    intro F m h; change (region 0x3000#64 (32 + (4 + (4 + (8 + (8 + 8))))) ⋆ F) m at h
    repeat rw [region_split (by decide)] at h
    obtain ⟨m1, h1⟩ := put64_4 0x3100#64 4#64 0#64 0#64 (show (region _ 32 ⋆ _) m by framecalc)
    obtain ⟨m2, h2⟩ := put32 0#32 (show (region (0x3000#64 + 32#64) 4 ⋆ _) m1 by framecalc)
    obtain ⟨m3, h3⟩ := put32 0#32 (show (region (_ + 4#64) 4 ⋆ _) m2 by framecalc)
    obtain ⟨m4, h4⟩ := put64 0#64 (show (region (_ + 4#64) 8 ⋆ _) m3 by framecalc)
    obtain ⟨m5, h5⟩ := put64 0#64 (show (region (_ + 8#64) 8 ⋆ _) m4 by framecalc)
    obtain ⟨m6, h6⟩ := put64 0#64 (show (region (_ + 8#64) 8 ⋆ _) m5 by framecalc)
    have ⟨e1, e2, e3, e4⟩ : 0x3000#64 + 32#64 + 4#64 = 0x3000#64 + 36#64 ∧
        0x3000#64 + 32#64 + 4#64 + 4#64 = 0x3000#64 + 40#64 ∧
        0x3000#64 + 32#64 + 4#64 + 4#64 + 8#64 = 0x3000#64 + 48#64 ∧
        0x3000#64 + 32#64 + 4#64 + 4#64 + 8#64 + 8#64 = 0x3000#64 + 56#64 := by decide
    rw [e4, e3, e2, e1] at h6; exact ⟨m6, by unfold lkEnvFullMem lkEnvStructMem; framecalc using h6⟩
  have mkSlots : ∀ {F m}, (region 0x3100#64 128 ⋆ F) m →
      ∃ m', (lkEnvSlots 0x3100#64 nvSlots0 ⋆ F) m' := by
    intro F m h; rw [show (128 : Nat) = 32 + (32 + (32 + 32)) from rfl] at h
    repeat rw [region_split (by decide)] at h
    let pz {a F m} (h0 : (region a 32 ⋆ F) m) := put64_4 0#64 0#64 0#64 0#64 h0
    obtain ⟨m1, h1⟩ := pz (show (region 0x3100#64 32 ⋆ _) m by framecalc using h)
    obtain ⟨m2, h2⟩ := pz (show (region (_ + 32#64) 32 ⋆ _) m1 by framecalc using h1)
    obtain ⟨m3, h3⟩ := pz (show (region (_ + 32#64) 32 ⋆ _) m2 by framecalc using h2)
    obtain ⟨m4, h4⟩ := pz (show (region (_ + 32#64) 32 ⋆ _) m3 by framecalc using h3)
    exact ⟨m4, by simp only [nvSlots0, List.replicate, lkEnvSlots, LkEnvSlot.atPtr, sep_emp]
                  framecalc using h4⟩
  have mkOps : ∀ {F m}, (region 0x7000#64 56 ⋆ F) m →
      ∃ m', (lkAddDeclTcOpsMem 0x7000#64 0xA000#64 0xA008#64 0xA010#64 0xA018#64 0xA020#64
        0x8000#64 0#32 0#32 ⋆ F) m' := by
    intro F m h; rw [show (56 : Nat) = 32 + (8 + (8 + (4 + 4))) from rfl] at h
    repeat rw [region_split (by decide)] at h
    obtain ⟨m1, h1⟩ := put64_4 0xA000#64 0xA008#64 0xA010#64 0xA018#64
      (show (region _ 32 ⋆ _) m by framecalc)
    obtain ⟨m2, h2⟩ := put64 0xA020#64 (show (region (0x7000#64 + 32#64) 8 ⋆ _) m1 by framecalc)
    obtain ⟨m3, h3⟩ := put64 0x8000#64 (show (region (_ + 8#64) 8 ⋆ _) m2 by framecalc)
    obtain ⟨m4, h4⟩ := put32 0#32 (show (region (_ + 8#64) 4 ⋆ _) m3 by framecalc)
    obtain ⟨m5, h5⟩ := put32 0#32 (show (region (_ + 4#64) 4 ⋆ _) m4 by framecalc)
    have ⟨o1, o2, o3⟩ : 0x7000#64 + 32#64 + 8#64 = 0x7000#64 + 40#64 ∧
        0x7000#64 + 32#64 + 8#64 + 8#64 = 0x7000#64 + 48#64 ∧
        0x7000#64 + 32#64 + 8#64 + 8#64 + 4#64 = 0x7000#64 + 52#64 := by decide
    rw [o3, o2, o1] at h5; exact ⟨m5, by unfold lkAddDeclTcOpsMem; framecalc using h5⟩
  have mkHdrW : ∀ (p : BitVec 64) (hdr : LeanObjHdr) (w : BitVec 64) {F m}, (region p 16 ⋆ F) m →
      ∃ m', (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) w ⋆ F) m' := by
    intro p hdr w F m h; rw [show (16 : Nat) = 8 + 8 from rfl, region_split (by decide)] at h
    obtain ⟨m1, h1⟩ := putHdr hdr (show (region p 8 ⋆ _) m by framecalc using h)
    obtain ⟨m2, h2⟩ := put64 w (show (region (p + 8#64) 8 ⋆ _) m1 by framecalc using h1)
    exact ⟨m2, by framecalc using h2⟩
  have mkName : ∀ (p sp hsh : BitVec 64) {F m}, (region p 32 ⋆ F) m →
      ∃ m', (LeanObjHdr.bytesRep.atPtr p ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆
        cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) sp ⋆ cell64 (p + 24#64) hsh ⋆ F) m' := by
    intro p sp hsh F m h
    obtain ⟨m1, h1⟩ := put64_4 (⟨0#32, 32#16, 2#8, 1#8⟩ : LeanObjHdr).toWord 1#64 sp hsh h
    rw [← LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1; exact ⟨m1, h1⟩
  have mkStr : ∀ (p : BitVec 64) (bs : List UInt8) (_ : bs.length ≤ 8) {F m}, (region p 40 ⋆ F) m →
      ∃ m' R', (cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
        bytes (p + 32#64) bs ⋆ R' ⋆ F) m' := by
    intro p bs hlen F m h
    rw [show (40 : Nat) = 8 + (8 + (16 + (bs.length + (8 - bs.length)))) by omega] at h
    repeat rw [region_split (by omega)] at h
    rw [show p + 8#64 + 8#64 + 16#64 = p + 32#64 by simp only [BitVec.add_assoc]; rfl] at h
    obtain ⟨m1, h1⟩ := put64 (BitVec.ofNat 64 (bs.length + 1))
      (show (region (p + 8#64) 8 ⋆ _) m by framecalc using h)
    obtain ⟨m2, h2⟩ := putBytes bs (by omega)
      (show (region (p + 32#64) bs.length ⋆ _) m1 by framecalc using h1)
    exact ⟨m2, _, by framecalc using h2⟩
  have mkVal48 : ∀ (p a b : BitVec 64) {F m}, (region p 48 ⋆ F) m →
      ∃ m' R', (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆
        cell (t := i8) (p + 40#64) 1#8 ⋆ R' ⋆ F) m' := by
    intro p a b F m h; change (region p (32 + (8 + (1 + 7))) ⋆ F) m at h
    repeat rw [region_split (by decide)] at h
    rw [show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h
    obtain ⟨m1, h1⟩ := put64_4 0#64 a b 0#64 (show (region p 32 ⋆ _) m by framecalc using h)
    obtain ⟨m2, h2⟩ := put8 1#8 (show (region (p + 40#64) 1 ⋆ _) m1 by framecalc using h1)
    exact ⟨m2, _, by framecalc using h2⟩
  obtain ⟨m1, h1⟩ := mkEnv (m := (List.replicate 0x4100 0).At 0x3000#64) (by framecalc using hReg)
  obtain ⟨m2, h2⟩ := mkSlots (m := m1) (by framecalc using h1)
  obtain ⟨m3, h3⟩ := putHdr (a := 0x4100#64) ⟨0#32, 24#16, 3#8, 6#8⟩ (m := m2) (by framecalc)
  obtain ⟨m4, h4⟩ := putHdr (a := 0x4200#64) ⟨0#32, 24#16, 3#8, 6#8⟩ (m := m3) (by framecalc)
  obtain ⟨m5, h5⟩ := putHdr (a := 0x4300#64) ⟨0#32, 24#16, 3#8, 6#8⟩ (m := m4) (by framecalc)
  obtain ⟨m6, h6⟩ := mkHdrW 0x4400#64 ⟨0#32, 16#16, 1#8, 1#8⟩ 0x4440#64 (m := m5) (by framecalc)
  obtain ⟨m7, _, h7⟩ := mkVal48 0x4440#64 0x4480#64 0x44C0#64 (m := m6) (by framecalc)
  obtain ⟨m8, h8⟩ := put64_4 (a := 0x4480#64) 0#64 0x4800#64 1#64 0x44E0#64 (m := m7) (by framecalc)
  obtain ⟨m9, h9⟩ := mkHdrW 0x44C0#64 ⟨0#32, 32#16, 0#8, 6#8⟩ nvLkIdBoolValExpr.data (m := m8)
    (by framecalc)
  obtain ⟨m10, h10⟩ := mkHdrW 0x44E0#64 ⟨0#32, 32#16, 0#8, 7#8⟩ nvLkIdBoolTy.data (m := m9)
    (by framecalc)
  obtain ⟨m11, h11⟩ := mkHdrW 0x4500#64 ⟨0#32, 16#16, 1#8, 2#8⟩ 0x4540#64 (m := m10) (by framecalc)
  obtain ⟨m12, _, h12⟩ := mkVal48 0x4540#64 0x4580#64 0x45C0#64 (m := m11) (by framecalc)
  obtain ⟨m13, h13⟩ := put64_4 (a := 0x4580#64) 0#64 0x4900#64 1#64 0x45E0#64 (m := m12)
    (by framecalc)
  obtain ⟨m14, h14⟩ := mkHdrW 0x45C0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ (LkExpr.const nvNmTrueIntro []).data
    (m := m13) (by framecalc)
  obtain ⟨m15, h15⟩ := mkHdrW 0x45E0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ (LkExpr.const nvNmTrue []).data
    (m := m14) (by framecalc)
  obtain ⟨m16, h16⟩ := mkName 0x4800#64 0x4840#64 nvNmIdBool.hash (m := m15) (by framecalc)
  obtain ⟨m17, _, h17⟩ := mkStr 0x4840#64 [105, 100, 66, 111, 111, 108] (by decide) (m := m16)
    (by framecalc)
  obtain ⟨m18, h18⟩ := mkName 0x4900#64 0x4940#64 nvNmTrueOk.hash (m := m17) (by framecalc)
  obtain ⟨m19, _, h19⟩ := mkStr 0x4940#64 [116, 114, 117, 101, 95, 111, 107] (by decide) (m := m18)
    (by framecalc)
  obtain ⟨m20, h20⟩ := mkOps (m := m19) (by framecalc)
  refine ⟨m20, _, show (nvSeqStateMem 0#64 0#64 nvSlots0 ⋆ _) m20 by
    unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem; unfold lkAddDeclTcOpsMem at h20
    rw [idBool_utf8, trueOk_utf8]; dsimp only [List.length] at h20 ⊢; framecalc using h20⟩
-- Helper extracting `lkAddDeclIndFullEnv` for `inductDecl` step (`0x4100`/`0x4200`/`0x4300`):
private theorem nv_ind_add_decl_step {ver : BitVec 64} {declPtr : BitVec 64}
    {len : BitVec 64} {slots : List LkEnvSlot} {m : Mem 64} {R : Mem 64 → Prop} {Q : Post [i32]}
    (hMem : (nvSeqStateMem len ver slots ⋆ R) m)
    (hCase : (declPtr = 0x4100#64 ∧ ver = 0#64) ∨
             (declPtr = 0x4200#64 ∧ ver = 1#64) ∨
             (declPtr = 0x4300#64 ∧ ver = 2#64))
    (hCont : ∀ m', (nvSeqStateMem len (ver + 1#64) slots ⋆ R) m' → Q (0#32, ()) m') :
    lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, declPtr, 1#32, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False) := by
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  have hNe0 : declPtr ≠ 0#64 ∧ isTaggedScalar declPtr = false := by
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (by intro h; rcases h with h | h | h; cases h; cases h; exact hNe0.1 h)]
  dsimp only [lkCps, lkObjTagSpec]
  rw [ite_eq_right (by rw [hNe0.2]; decide)]
  have hHdr : ∃ Rh, (LeanObjHdr.bytesRep.atPtr declPtr ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆ Rh) m := by
    unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem at hMem
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, by framecalc using hMem⟩
  rcases hHdr with ⟨Rh, hmH⟩
  refine ⟨⟨0#32, 24#16, 3#8, 6#8⟩, Rh, hmH, ?_⟩
  rw [ite_eq_right (by decide : ¬ (6#8 : BitVec 8).setWidth 32 = 4#32),
      ite_eq_right (by rw [hNe0.2]; decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  dsimp only [lkTcAddInductiveSpec]; rw [ite_eq_right (by decide)]
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem at hMem
  refine ⟨0xA020#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
  refine ⟨0x8000#64, 0#32, _, by framecalc using hMem, fun mw hmw => ?_⟩
  refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, ver, _, by framecalc using hmw, hCase,
    fun m' hm' => ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  refine ⟨0#32, _, by framecalc using hm', ?_⟩; rw [ite_eq_right (by decide)]
  apply hCont m'; unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem
  framecalc using hm'
-- Helper for `defnDecl` (`d4` = `idBool`) and `thmDecl` (`d5` = `true_ok`):
private theorem nv_upName_idBool {len ver : BitVec 64} {slots : List LkEnvSlot} {m : Mem 64}
    {R : Mem 64 → Prop} (hMem : (nvSeqStateMem len ver slots ⋆ R) m) :
    UpNameAt m 0x4800#64 nvNmIdBool := by
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem at hMem
  dsimp only [nvNmIdBool, lkStrName1, UpNameAt, UpHdrAt, UpCell64, lkStringMemAt]
  rw [idBool_utf8] at hMem ⊢
  refine ⟨by decide, by decide, ⟨⟨0#32, 32#16, 2#8, 1#8⟩, rfl, _, by framecalc⟩, 1#64, 0x4840#64,
    ⟨_, by framecalc⟩, ⟨_, by framecalc⟩,
    ⟨_, by dsimp only [nvNmIdBool, lkStrName1] at hMem; rw [idBool_utf8] at hMem; framecalc⟩,
    rfl, by decide, _, by framecalc⟩
private theorem nv_upName_trueOk {len ver : BitVec 64} {slots : List LkEnvSlot} {m : Mem 64}
    {R : Mem 64 → Prop} (hMem : (nvSeqStateMem len ver slots ⋆ R) m) :
    UpNameAt m 0x4900#64 nvNmTrueOk := by
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem at hMem
  dsimp only [nvNmTrueOk, lkStrName1, UpNameAt, UpHdrAt, UpCell64, lkStringMemAt]
  rw [trueOk_utf8] at hMem ⊢
  refine ⟨by decide, by decide, ⟨⟨0#32, 32#16, 2#8, 1#8⟩, rfl, _, by framecalc⟩, 1#64, 0x4940#64,
    ⟨_, by framecalc⟩, ⟨_, by framecalc⟩,
    ⟨_, by dsimp only [nvNmTrueOk, lkStrName1] at hMem; rw [trueOk_utf8] at hMem; framecalc⟩,
    rfl, by decide, _, by framecalc⟩
private theorem nv_expr_data_clean {e : LkExpr} (hb : e.BVarRangeBounded)
    (hL : e.structLooseBVarRange = 0) (hF : e.structHasFVar = false)
    (hE : e.structHasExprMVar = false) (hM : e.structHasLevelMVar = false) :
    lkDataHasExprMVar e.data = false ∧ lkDataHasLevelMVar e.data = false ∧
    lkDataHasFVar e.data = false ∧ lkDataLooseBVarRange e.data = 0 := by
  have hi := lkExpr_data_invariant e hb
  exact ⟨hi.2.2.1.trans hE, hi.2.2.2.1.trans hM, hi.2.1.trans hF, hi.1.trans hL⟩
private theorem nv_expr_flags_fwd {ePtr d : BitVec 64} {hdr : LeanObjHdr} {m : Mem 64}
    {R : Mem 64 → Prop} {errQ : BitVec 32 → Mem 64 → Prop} {okK : Mem 64 → Prop}
    (hMem : (LeanObjHdr.bytesRep.atPtr ePtr hdr ⋆ cell64 (ePtr + 8#64) d ⋆ R) m)
    (hFlags : lkDataHasExprMVar d = false ∧ lkDataHasLevelMVar d = false ∧
              lkDataHasFVar d = false ∧ lkDataLooseBVarRange d = 0)
    (hTag : hdr.tag = 4#8 ∨ hdr.tag = 6#8 ∨ hdr.tag = 7#8)
    (hCs : hdr.csSz = 32#16 ∧ hdr.other = 0#8)
    (hPtr : ePtr = 0x44E0#64 ∨ ePtr = 0x44C0#64 ∨ ePtr = 0x45E0#64 ∨ ePtr = 0x45C0#64)
    (hCont : okK m) :
    let Γb := lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty
    let S_st := cSpec Γb "lk_expr_check_structural" t2 [i32]
    lkCps S_st (0x1000#64, ePtr, ()) (fun (rc, ()) m1 =>
      lkExpVoidCps lkExpectOkRcSpec (0x1000#64, rc, ()) errQ (fun m2 =>
        lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (rc2, ()) m3 =>
          lkExpVoidCps lkExpectOkRcSpec (0x1000#64, rc2, ()) errQ (fun m4 =>
            lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (rc3, ()) m5 =>
              lkExpVoidCps lkExpectOkRcSpec (0x1000#64, rc3, ()) errQ okK m5)
            m4) m3) m2) m1) m := by
  have hNe : ePtr ≠ 0#64 ∧ isTaggedScalar ePtr = false := by
    rcases hPtr with rfl | rfl | rfl | rfl <;> decide
  have hStMem : "lk_expr_check_structural" ∉ lkAddDeclIndFullFns.map Fn.name := by decide +kernel
  dsimp only [lkExpVoidCps, lkCps, cSpec, cCall]
  refine ⟨_, ⟨_, _, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hStMem, Or.inl ⟨rfl, rfl, rfl, rfl, hPtr, ?_⟩⟩))))))), fun _ _ h => h, fun _ _ _ _ h => h⟩,
    fun _ _ h => h⟩
  dsimp only [lkExpectOkRcSpec]; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  have hT : ¬ hdr.tag.setWidth 32 = 2#32 ∧ ¬ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true ∧
      ¬ hdr.tag.setWidth 32 = 0#32 ∧ ¬ hdr.tag.setWidth 32 = 1#32 ∧
      ¬ hdr.csSz.toNat < 16 + hdr.other.toNat * 8 := by
    rcases hCs with ⟨h1, h2⟩; rcases hTag with h3 | h3 | h3 <;> simp [h1, h2, h3] <;> decide
  dsimp only [lkCheckNoMVarNoFVarSpec]
  simp only [hNe.1, hNe.2, or_self, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hdr, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right hT.1, ite_eq_right hT.2.1, ite_eq_right hT.2.2.2.2]
  have hOff : ePtr + 8#64 + (hdr.other.setWidth 64 <<< 3) = ePtr + 8#64 := by
    rw [hCs.2]; simp
  refine ⟨d, _, by rw [hOff]; framecalc using hMem, ?_⟩
  simp only [hFlags.1, hFlags.2.1, hFlags.2.2.1, hT.2.2.2.1, Bool.or_false, Bool.false_eq_true,
    decide_false, ↓reduceIte]
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  dsimp only [lkCheckNoLooseBVarsSpec]
  simp only [hNe.1, hNe.2, or_self, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hdr, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hT.2.2.1 h; exact hT.2.1 h),
      ite_eq_right hT.2.2.2.2]
  refine ⟨d, _, by rw [hOff]; framecalc using hMem, ?_⟩
  rw [ite_eq_right (by simp [hFlags.2.2.2])]
  simp only [Bool.true_eq_false, ↓reduceIte]
  exact hCont
private theorem nv_mod4 (x : BitVec 64) : (x &&& 3#64).toNat < 4 :=
  bv64_and_mask_lt (n := 4#64) (by decide) (by decide)
private theorem nv_slot0 {j : Nat} (hj : j < 4) :
    nvSlots0[j]? = some ⟨0#64, 0#64, 0#64, 0#64⟩ := by
  rcases j with _ | _ | _ | _ | j <;> simp [nvSlots0] at hj ⊢ <;> omega
private theorem nv_cval_fwd {len ver cvPtr nmPtr tyPtr : BitVec 64} {nm : LkName}
    {slots : List LkEnvSlot} {kns : Nat → Option LkName} {m : Mem 64} {R : Mem 64 → Prop}
    {errQ : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hMem : (nvSeqStateMem len ver slots ⋆ R) m)
    (hCase : (cvPtr = 0x4480#64 ∧ nmPtr = 0x4800#64 ∧ tyPtr = 0x44E0#64 ∧ nm = nvNmIdBool ∧
              ver = 3#64) ∨
             (cvPtr = 0x4580#64 ∧ nmPtr = 0x4900#64 ∧ tyPtr = 0x45E0#64 ∧ nm = nvNmTrueOk ∧
              ver = 4#64))
    (hLen : slots.length = 4) (hUp : UpNameAt m nmPtr nm) (hMeta : LkEnvSlotsMeta m slots kns)
    (hFind : lkEnvFindSlot slots kns nm.hash nm 3#64 (nm.hash &&& 3#64) 4 = none)
    (hCont : ∀ m', (nvSeqStateMem len ver slots ⋆ R) m' → onOk m') :
    let Γb := lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty
    lkExpVoidCps (lkLeanCheckConstantValSpec (nvSeqPsi RoState.empty)
      (cSpec Γb "lk_expr_check_structural" t2 [i32]))
      (0x1000#64, 0x2000#64, 0x3000#64, cvPtr, 1#32, 0x7000#64, ()) errQ onOk m := by
  have hNeCv : cvPtr ≠ 0#64 ∧ isTaggedScalar cvPtr = false ∧ nmPtr ≠ 0#64 := by
    rcases hCase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkLeanCheckConstantValSpec, lkCps]
  rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                       · cases h
                       · cases h
                       · exact hNeCv.1 h
                       · rw [hNeCv.2.1] at h; cases h),
      ite_eq_right (by decide)]
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem at hMem
  refine ⟨0xA000#64, 0xA008#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
  have hFields : ∃ r1 r2 r3, (cell64 (cvPtr + 8#64) nmPtr ⋆ r1) m ∧
      (cell64 (cvPtr + 16#64) 1#64 ⋆ r2) m ∧ (cell64 (cvPtr + 24#64) tyPtr ⋆ r3) m := by
    rcases hCase with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
      exact ⟨_, _, _, by framecalc using hMem, by framecalc using hMem, by framecalc using hMem⟩
  rcases hFields with ⟨r1, r2, r3, hf1, hf2, hf3⟩
  refine ⟨nmPtr, r1, hf1, 1#64, r2, hf2, tyPtr, r3, hf3, ?_⟩
  dsimp only [lkCheckNameSpec, lkEnvContainsSpec, lkEnvFindRawSpec, lkCps]
  rw [ite_eq_right (by intro h; rcases h with h | h; cases h; exact hNeCv.2.2 h),
      ite_eq_right (by intro h; rcases h with h | h; cases h; exact hNeCv.2.2 h)]
  refine ⟨0x3100#64, 4#64, 0#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_left (by decide)]
  refine ⟨slots, kns, nm, _, by decide, by decide, hLen, by framecalc using hMem, hUp, hMeta, ?_⟩
  rw [show (4#64 : BitVec 64) - 1#64 = 3#64 by decide, show (4#64 : BitVec 64).toNat = 4 from rfl,
      hFind]
  dsimp only; rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
    ite_eq_left (by decide : (0#64 : BitVec 64) = 0#64)]
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps]
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  simp only [Bool.true_eq_false, ↓reduceIte]
  dsimp only [lkCheckDupUnivParamsSpec]; rw [ite_eq_right (by decide)]
  refine ⟨[], by dsimp only [lkUpNameListAt]; decide, ?_⟩; rw [ite_eq_left List.nodup_nil]
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps]
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  simp only [Bool.true_eq_false, ↓reduceIte]
  rcases hCase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine nv_expr_flags_fwd (ePtr := 0x44E0#64) (d := nvLkIdBoolTy.data) (m := m)
      (hdr := ⟨0#32, 32#16, 0#8, 7#8⟩) (by framecalc using hMem)
      (nv_expr_data_clean (e := nvLkIdBoolTy)
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ rfl rfl rfl rfl)
      (Or.inr (Or.inr rfl)) ⟨rfl, rfl⟩ (Or.inl rfl) ?_
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps]
    refine ⟨0xA000#64, 0x8000#64, 0#32, _,
      by rw [BitVec.add_zero]; framecalc using hMem, fun mw1 hmw1 => ?_⟩
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨⟨_, by framecalc using hmw1⟩, Or.inl ⟨rfl, ?_⟩⟩⟩)
    dsimp only; refine ⟨0#32, _, by framecalc using hmw1, ?_⟩; rw [ite_eq_right (by decide)]
    refine ⟨0xA008#64, 0x8000#64, 0#32, _, by framecalc using hmw1, fun mw2 hmw2 => ?_⟩
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨⟨_, by framecalc using hmw2⟩, rfl⟩, ?_⟩))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw2, ?_⟩; rw [ite_eq_right (by decide)]
    refine Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]; refine Or.inr ?_
                      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                      exact hCont mw2 (by unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem
                                            lkEnvFullMem lkEnvStructMem; framecalc using hmw2))
  · refine nv_expr_flags_fwd (ePtr := 0x45E0#64) (d := (LkExpr.const nvNmTrue []).data) (m := m)
      (hdr := ⟨0#32, 32#16, 0#8, 4#8⟩) (by framecalc using hMem)
      (nv_expr_data_clean (fun _ h => nomatch h) rfl rfl rfl rfl)
      (Or.inl rfl) ⟨rfl, rfl⟩ (Or.inr (Or.inr (Or.inl rfl))) ?_
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps]
    refine ⟨0xA000#64, 0x8000#64, 0#32, _,
      by rw [BitVec.add_zero]; framecalc using hMem, fun mw1 hmw1 => ?_⟩
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨⟨_, by framecalc using hmw1⟩, Or.inl ⟨rfl, ?_⟩⟩⟩)
    dsimp only; refine ⟨0#32, _, by framecalc using hmw1, ?_⟩; rw [ite_eq_right (by decide)]
    refine ⟨0xA008#64, 0x8000#64, 0#32, _, by framecalc using hmw1, fun mw2 hmw2 => ?_⟩
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨⟨_, by framecalc using hmw2⟩, rfl⟩, ?_⟩))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw2, ?_⟩; rw [ite_eq_right (by decide)]
    refine Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]; refine Or.inr ?_
                      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                      exact hCont mw2 (by unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem
                                            lkEnvFullMem lkEnvStructMem; framecalc using hmw2))
private theorem nv_val_fwd {len ver cvPtr valPtr : BitVec 64} {slots : List LkEnvSlot}
    {m : Mem 64} {R : Mem 64 → Prop} {errQ : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hMem : (nvSeqStateMem len ver slots ⋆ R) m)
    (hCase : (cvPtr = 0x4480#64 ∧ valPtr = 0x44C0#64 ∧ len = 0#64 ∧ ver = 3#64) ∨
             (cvPtr = 0x4580#64 ∧ valPtr = 0x45C0#64 ∧ len = 1#64 ∧ ver = 4#64))
    (hCont : ∀ m', (nvSeqStateMem len ver slots ⋆ R) m' → onOk m') :
    let Γb := lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty
    lkExpVoidCps (lkLeanCheckValHasTypeSpec (nvSeqPsi RoState.empty)
      (cSpec Γb "lk_expr_check_structural" t2 [i32]))
      (0x1000#64, 0x3000#64, cvPtr, valPtr, 1#32, 0x7000#64, ()) errQ onOk m := by
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem at hMem
  dsimp only [lkExpVoidCps, lkLeanCheckValHasTypeSpec, lkCps]
  rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨0xA000#64, 0xA018#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
    refine nv_expr_flags_fwd (ePtr := 0x44C0#64) (d := nvLkIdBoolValExpr.data) (m := m)
      (hdr := ⟨0#32, 32#16, 0#8, 6#8⟩) (by framecalc using hMem)
      (nv_expr_data_clean (e := nvLkIdBoolValExpr)
        ⟨(fun _ h => nomatch h), by unfold LkExpr.BVarRangeBounded lkExprMaxBvr; decide⟩
        rfl rfl rfl rfl)
      (Or.inr (Or.inl rfl)) ⟨rfl, rfl⟩ (Or.inr (Or.inl rfl)) ?_
    refine ⟨1#64, _, by framecalc using hMem, 0x44E0#64, _, by framecalc using hMem, ?_⟩
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps]
    refine ⟨0xA000#64, 0x8000#64, 0#32, _,
      by rw [BitVec.add_zero]; framecalc using hMem, fun mw3 hmw3 => ?_⟩
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨⟨_, by framecalc using hmw3⟩, Or.inr ⟨rfl, ?_⟩⟩⟩)
    dsimp only; refine ⟨0#32, _, by framecalc using hmw3, ?_⟩; rw [ite_eq_right (by decide)]
    dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps]
    refine ⟨0xA018#64, 0x8000#64, 0#32, _, by framecalc using hmw3, fun mw4 hmw4 => ?_⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨⟨_, by framecalc using hmw4⟩, rfl, rfl⟩, ?_⟩)))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw4, ?_⟩; rw [ite_eq_right (by decide)]
    simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, decide_true,
      Bool.true_eq_false, ↓reduceIte]
    refine Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                      exact hCont mw4 (by unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem
                                            lkEnvFullMem lkEnvStructMem; framecalc using hmw4))
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨0xA000#64, 0xA018#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
    refine nv_expr_flags_fwd (ePtr := 0x45C0#64) (d := (LkExpr.const nvNmTrueIntro []).data)
      (m := m) (hdr := ⟨0#32, 32#16, 0#8, 4#8⟩) (by framecalc using hMem)
      (nv_expr_data_clean (e := .const nvNmTrueIntro []) (fun _ h => nomatch h) rfl rfl rfl rfl)
      (Or.inl rfl) ⟨rfl, rfl⟩ (Or.inr (Or.inr (Or.inr rfl))) ?_
    refine ⟨1#64, _, by framecalc using hMem, 0x45E0#64, _, by framecalc using hMem, ?_⟩
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps]
    refine ⟨0xA000#64, 0x8000#64, 0#32, _,
      by rw [BitVec.add_zero]; framecalc using hMem, fun mw3 hmw3 => ?_⟩
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨⟨_, by framecalc using hmw3⟩, Or.inr ⟨rfl, ?_⟩⟩⟩)
    dsimp only; refine ⟨0#32, _, by framecalc using hmw3, ?_⟩; rw [ite_eq_right (by decide)]
    dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps]
    refine ⟨0xA018#64, 0x8000#64, 0#32, _, by framecalc using hmw3, fun mw4 hmw4 => ?_⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨⟨_, by framecalc using hmw4⟩, rfl, rfl⟩, ?_⟩)))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw4, ?_⟩; rw [ite_eq_right (by decide)]
    simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, decide_true,
      Bool.true_eq_false, ↓reduceIte]
    refine Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                      exact hCont mw4 (by unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem
                                            lkEnvFullMem lkEnvStructMem; framecalc using hmw4))
private theorem nv_store_fwd {len ver ciPtr nmPtr dst : BitVec 64} {nm : LkName}
    {slots : List LkEnvSlot} {kns : Nat → Option LkName} {m : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i32]}
    (hMem : (nvSeqStateMem len ver slots ⋆ R) m)
    (hCase : (ciPtr = 0x4400#64 ∧ nmPtr = 0x4800#64 ∧ nm = nvNmIdBool ∧ len = 0#64 ∧ ver = 3#64) ∨
             (ciPtr = 0x4500#64 ∧ nmPtr = 0x4900#64 ∧ nm = nvNmTrueOk ∧ len = 1#64 ∧ ver = 4#64))
    (hLen : slots.length = 4) (hUp : UpNameAt m nmPtr nm) (hMeta : LkEnvSlotsMeta m slots kns)
    (hFind : lkEnvFindSlot slots kns nm.hash nm 3#64 (nm.hash &&& 3#64) 4 = none)
    (hIns : lkEnvFindInsertSlot slots 3#64 (nm.hash &&& 3#64) 4#64 4#64 4 = some (dst, false))
    (hCont : ∀ m', (nvSeqStateMem (len + 1#64) (ver + 1#64)
        (slots.set dst.toNat ⟨nmPtr, nm.hash, ciPtr, 1#64⟩) ⋆ R) m' → Q (0#32, ()) m') :
    let Γb := lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty
    lkEnvStoreConstSpec (cSpec Γb "lk_env_add_const" t4 [i32])
      (cSpec Γb "lk_env_set_const" t4 [i32])
      (cSpec Γb "lk_env_update_clean_single" t4 [i32])
      (0x1000#64, 0x2000#64, 0x3000#64, ciPtr, 1#32, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False) := by
  dsimp only [lkEnvStoreConstSpec, cSpec, cCall]; rw [ite_eq_left (by decide)]
  refine ⟨_, lkFullLayer3Base_enter_add_const ?_, fun _ _ h => h⟩
  dsimp only [lkEnvInsertCoreSpec, lkCinfoKindSpec, lkObjTagSpec, lkCinfoCValFieldSpec]
  have hS := hMem
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem at hMem
  rcases hCase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    first
    | (refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, _, by framecalc using hMem, ?_⟩
       rw [ite_eq_right (by decide)]
       refine ⟨0x4440#64, 0x4480#64, 0x4800#64, _, _, _, by framecalc using hMem,
         by framecalc using hMem, by framecalc using hMem, ?_⟩)
    | (refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, _, by framecalc using hMem, ?_⟩
       rw [ite_eq_right (by decide)]
       refine ⟨0x4540#64, 0x4580#64, 0x4900#64, _, _, _, by framecalc using hMem,
         by framecalc using hMem, by framecalc using hMem, ?_⟩)
    rw [ite_eq_right (by decide)]
    refine ⟨_, 0x3100#64, 4#64, _, 0#64, 0#32, 0#32, _, 0#64, 0#64, slots,
      nvSeqStaticMem ⋆ R, hUp,
      by rw [ite_eq_left (by decide)]; unfold nvSeqStateMem at hS; framecalc using hS, ?_⟩
    rw [ite_eq_left (by decide)]; refine ⟨kns, by decide, by decide, hLen, hMeta, ?_⟩
    rw [show (4#64 : BitVec 64) - 1#64 = 3#64 by decide, show (4#64 : BitVec 64).toNat = 4 from rfl,
        hFind]
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [lkEnvInsertSlotWrap, lkEnvInsertPhase2Spec]; rw [ite_eq_left rfl]
    refine ⟨by decide, by decide, by decide, hLen,
      by unfold nvSeqStateMem at hS; framecalc using hS, ?_⟩
    rw [show (4#64 : BitVec 64) - 1#64 = 3#64 by decide, show (4#64 : BitVec 64).toNat = 4 from rfl,
        hIns]
    intro m5 hm5; unfold nvSeqStaticMem nvSeqRoStaticMem at hm5; dsimp only [lkIncSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨⟨0#32, 32#16, 2#8, 1#8⟩, _, by framecalc using hm5, fun m6 hm6 => ?_⟩
    rw [ite_eq_right (by decide),
      show lkIncRcN ⟨0#32, 32#16, 2#8, 1#8⟩ 1 = ⟨0#32, 32#16, 2#8, 1#8⟩ from rfl] at hm6
    first
    | (refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, _, by framecalc using hm6, fun m7 hm7 => ?_⟩
       rw [show lkIncRcN ⟨0#32, 16#16, 1#8, 1#8⟩ 1 = ⟨0#32, 16#16, 1#8, 1#8⟩ from rfl] at hm7)
    | (refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, _, by framecalc using hm6, fun m7 hm7 => ?_⟩
       rw [show lkIncRcN ⟨0#32, 16#16, 1#8, 2#8⟩ 1 = ⟨0#32, 16#16, 1#8, 2#8⟩ from rfl] at hm7)
    refine ⟨nvSeqStaticMem ⋆ R, by unfold nvSeqStaticMem nvSeqRoStaticMem; framecalc using hm7,
      fun m8 hm8 => ?_⟩
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [↓reduceIte]
    have hUpdMem : "lk_env_update_clean_single" ∉ lkAddDeclIndFullFns.map Fn.name := by
      decide +kernel
    exact ⟨fun _ m'' => Q (0#32, ()) m'', ⟨fun _ m'' => Q (0#32, ()) m'', _,
      Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hUpdMem, Or.inr ⟨rfl, rfl, rfl, rfl,
          hCont m8 (by unfold nvSeqStateMem; framecalc using hm8)⟩⟩))))))),
      fun _ _ h => h, fun _ _ _ _ h => h⟩, fun _ _ h => h⟩
private theorem nv_defn_add_decl_step {m : Mem 64} {R : Mem 64 → Prop} {Q : Post [i32]}
    (hMem : (nvSeqStateMem 0#64 3#64 nvSlots0 ⋆ R) m)
    (hCont : ∀ m', (nvSeqStateMem 1#64 4#64 nvSlots4 ⋆ R) m' → Q (0#32, ()) m') :
    lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4400#64, 1#32, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False) := by
  have hS := hMem
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem at hMem
  refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
  dsimp only [cSpec, cCall]; refine ⟨_, ?_, fun _ _ hx => hx⟩
  rw [lkQuotAddDeclCoreSteps_take22_18]
  refine envFold_bind_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _) ?_
  dsimp only [lkLeanAddDefnSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
  refine ⟨0x4440#64, _, by framecalc using hMem, 0x4480#64, _, by framecalc using hMem,
    0x44C0#64, _, by framecalc using hMem, 1#8, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  have hMeta0 : ∀ mf, LkEnvSlotsMeta mf nvSlots0 (fun _ => none) := fun _ i hi hst => by
    rcases i with _ | _ | _ | _ | i <;> simp [nvSlots0] at hi hst <;> omega
  have hFind0 : lkEnvFindSlot nvSlots0 (fun _ => none) nvNmIdBool.hash nvNmIdBool 3#64
      (nvNmIdBool.hash &&& 3#64) 4 = none := by
    dsimp only [lkEnvFindSlot]; rw [nv_slot0 (nv_mod4 nvNmIdBool.hash)]; rfl
  have hIns0 : lkEnvFindInsertSlot nvSlots0 3#64 (nvNmIdBool.hash &&& 3#64) 4#64 4#64 4 =
      some (nvIdx4, false) := by
    dsimp only [lkEnvFindInsertSlot]; rw [nv_slot0 (nv_mod4 nvNmIdBool.hash)]; rfl
  refine nv_cval_fwd hS (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (nv_upName_idBool hS) (hMeta0 m)
    hFind0 fun m2 hm2 => nv_val_fwd hm2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) fun m4 hm4 =>
      nv_store_fwd hm4 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (nv_upName_idBool hm4) (hMeta0 m4)
        hFind0 hIns0 fun m8 hm8 => hCont m8 (by
          rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide,
              show (3#64 : BitVec 64) + 1#64 = 4#64 by decide] at hm8; exact hm8)
private theorem nv_thm_add_decl_step {m : Mem 64} {R : Mem 64 → Prop} {Q : Post [i32]}
    (hMem : (nvSeqStateMem 1#64 4#64 nvSlots4 ⋆ R) m)
    (hCont : ∀ m' slots5, (nvSeqStateMem 2#64 5#64 slots5 ⋆ R) m' → Q (0#32, ()) m') :
    lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4500#64, 1#32, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False) := by
  have hS := hMem
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem at hMem
  refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)]
  dsimp only [cSpec, cCall]; refine ⟨_, ?_, fun _ _ hx => hx⟩
  rw [lkQuotAddDeclCoreSteps_take22_19]
  refine envFold_bind_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _) ?_
  dsimp only [lkLeanAddThmSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
  refine ⟨0x4540#64, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_left (by decide), ite_eq_right (by decide)]
  refine ⟨0xA010#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
  refine ⟨0x4580#64, _, by framecalc using hMem, 0x45E0#64, _, by framecalc using hMem,
    0x45C0#64, _, by framecalc using hMem, ?_⟩
  let kns4 : Nat → Option LkName := fun i => if i = nvIdx4.toNat then some nvNmIdBool else none
  have hLen4 : nvSlots4.length = 4 := by
    simp only [nvSlots4, List.length_set, nvSlots0, List.length_replicate]
  have hMeta4 : ∀ mf, UpNameAt mf 0x4800#64 nvNmIdBool → LkEnvSlotsMeta mf nvSlots4 kns4 := by
    intro mf hId; have hlt4 := nv_mod4 nvNmIdBool.hash
    change LkEnvSlotsMeta mf
      (nvSlots0.set nvIdx4.toNat ⟨0x4800#64, nvNmIdBool.hash, 0x4400#64, 1#64⟩)
      (fun i => if i = nvIdx4.toNat then some nvNmIdBool else none)
    generalize nvIdx4.toNat = idx4 at hlt4 ⊢; intro i hi hst
    have hi0 : i < nvSlots0.length := by simpa [List.length_set] using hi
    by_cases hEqI : i = idx4
    · subst hEqI
      have hAt : (nvSlots0.set i ⟨0x4800#64, nvNmIdBool.hash, 0x4400#64, 1#64⟩)[i]'hi =
          ⟨0x4800#64, nvNmIdBool.hash, 0x4400#64, 1#64⟩ := List.getElem_set_self hi
      refine ⟨nvNmIdBool, ite_eq_left rfl, ?_, ?_⟩ <;> (rw [hAt]; first | decide | exact hId)
    · have hGet : (nvSlots0.set idx4 ⟨0x4800#64, nvNmIdBool.hash, 0x4400#64, 1#64⟩)[i]'hi =
          nvSlots0[i]'hi0 := List.getElem_set_ne (Ne.symm hEqI) hi
      have h0 : (nvSlots0[i]'hi0).state = 0#64 := by
        rcases i with _ | _ | _ | _ | i <;> simp [nvSlots0] at hi0 ⊢ <;> omega
      rw [hGet, h0] at hst; exact absurd hst (by decide)
  have hProbe4 : lkEnvFindSlot nvSlots4 kns4 nvNmTrueOk.hash nvNmTrueOk 3#64
        (nvNmTrueOk.hash &&& 3#64) 4 = none ∧
      ∃ dst : BitVec 64,
        lkEnvFindInsertSlot nvSlots4 3#64 (nvNmTrueOk.hash &&& 3#64) 4#64 4#64 4 =
          some (dst, false) := by
    have hneNm : nvNmIdBool ≠ nvNmTrueOk := fun h => by
      have hne := lk_ne_root (a := nvNmIdBool) (b := nvNmTrueOk) rfl rfl (by decide)
      simp [h] at hne
    have hltOk : (nvNmTrueOk.hash &&& 3#64).toNat < 4 := nv_mod4 nvNmTrueOk.hash
    have hlt4' : nvIdx4.toNat < 4 := nv_mod4 nvNmIdBool.hash
    let sl4 : LkEnvSlot := ⟨0x4800#64, nvNmIdBool.hash, 0x4400#64, 1#64⟩
    change lkEnvFindSlot (nvSlots0.set nvIdx4.toNat sl4)
        (fun i => if i = nvIdx4.toNat then some nvNmIdBool else none)
        nvNmTrueOk.hash nvNmTrueOk 3#64 (nvNmTrueOk.hash &&& 3#64) 4 = none ∧
      ∃ dst : BitVec 64,
        lkEnvFindInsertSlot (nvSlots0.set nvIdx4.toNat sl4) 3#64
          (nvNmTrueOk.hash &&& 3#64) 4#64 4#64 4 = some (dst, false)
    generalize nvIdx4 = i4 at hlt4' ⊢; generalize (nvNmTrueOk.hash &&& 3#64) = iOk at hltOk ⊢
    by_cases hEq : iOk.toNat = i4.toNat
    · have hG1 : (nvSlots0.set i4.toNat sl4)[iOk.toNat]? = some sl4 := by
        rw [hEq, List.getElem?_set_self (by simpa [nvSlots0] using hlt4')]
      have hNLt := nv_mod4 (iOk + 1#64)
      have hNEq : ((iOk + 1#64) &&& 3#64).toNat = (iOk.toNat + 1) % 4 :=
        bv64_next_mod_eq (n := 4#64) (by decide) (by decide) hltOk (by decide)
      have hG2 : (nvSlots0.set i4.toNat sl4)[((iOk + 1#64) &&& 3#64).toNat]? =
          some ⟨0#64, 0#64, 0#64, 0#64⟩ := by
        rw [List.getElem?_set_ne (by omega), nv_slot0 hNLt]
      refine ⟨?_, (iOk + 1#64) &&& 3#64, ?_⟩
      · dsimp only [lkEnvFindSlot]; rw [hG1]; dsimp only [sl4]
        rw [ite_eq_right (by decide : ¬ (1#64 &&& 3#64 : BitVec 64) = 0#64),
          ite_eq_right (by intro h; rw [hEq, ite_eq_left rfl] at h
                           exact hneNm (Option.some.inj h.2.2)), hG2]; rfl
      · dsimp only [lkEnvFindInsertSlot]; rw [hG1]; dsimp only [sl4]
        rw [ite_eq_right (by decide : ¬ (1#64 &&& 3#64 : BitVec 64) = 0#64),
          ite_eq_right (by decide :
            ¬ ((1#64 &&& 3#64 : BitVec 64) = 2#64 ∧ (4#64 : BitVec 64) = 4#64)),
          hG2]; rfl
    · have hG1 : (nvSlots0.set i4.toNat sl4)[iOk.toNat]? = some ⟨0#64, 0#64, 0#64, 0#64⟩ := by
        rw [List.getElem?_set_ne (Ne.symm hEq), nv_slot0 hltOk]
      exact ⟨by dsimp only [lkEnvFindSlot]; rw [hG1]; rfl,
             iOk, by dsimp only [lkEnvFindInsertSlot]; rw [hG1]; rfl⟩
  obtain ⟨hFindOk, dst5, hIns5⟩ := hProbe4
  refine nv_cval_fwd hS (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hLen4 (nv_upName_trueOk hS)
    (hMeta4 m (nv_upName_idBool hS)) hFindOk fun m2 hm2 => ?_
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps]
  unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem at hm2
  refine ⟨0xA010#64, 0x8000#64, 0#32, _, by framecalc using hm2, fun mw2b hmw2b => ?_⟩
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨_, by framecalc using hmw2b⟩, ?_⟩)))
  dsimp only; refine ⟨0#32, _, by framecalc using hmw2b, ?_⟩; rw [ite_eq_right (by decide)]
  simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, decide_true,
    Bool.true_eq_false, ↓reduceIte]
  have hm2b : (nvSeqStateMem 1#64 4#64 nvSlots4 ⋆ R) mw2b := by
    unfold nvSeqStateMem nvSeqStaticMem nvSeqRoStaticMem lkEnvFullMem lkEnvStructMem
    framecalc using hmw2b
  exact nv_val_fwd hm2b (Or.inr ⟨rfl, rfl, rfl, rfl⟩) fun m4 hm4 =>
    nv_store_fwd hm4 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hLen4 (nv_upName_trueOk hm4)
      (hMeta4 m4 (nv_upName_idBool hm4)) hFindOk hIns5 fun m8 hm8 =>
      hCont m8 _ (by rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide,
                         show (4#64 : BitVec 64) + 1#64 = 5#64 by decide] at hm8; exact hm8)
private def nv5Decls : List (BitVec 64 × LkDecl) :=
  [ (0x4100#64, nvDecl1), (0x4200#64, nvDecl2), (0x4300#64, nvDecl3)
  , (0x4400#64, nvDecl4), (0x4500#64, nvDecl5) ]
private theorem sep_cancel_eq {a b m : Mem 64} {P : Mem 64 → Prop}
    (h1 : (Eq a ⋆ P) m) (h2 : (Eq a ⋆ Eq b) m) : P b := by
  obtain ⟨_, p, hu1, hd1, rfl, hp⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp h2
  have hEq : p = b := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ a
    · have hnp : k ∉ p := fun h => (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
      have hnb : k ∉ b := fun h => (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnp, Std.ExtHashMap.getElem?_eq_none hnb]
    · have hU := congrArg (fun mp : Mem 64 => mp[k]?) (hu1.trans hu2.symm)
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hk, Option.or_none] at hU
      exact hU
  exact hEq ▸ hp
private theorem sep_sing_cancel_eq {S P : Mem 64 → Prop}
    (hSing : ∀ m1 m2, S m1 → S m2 → m1 = m2) {b m : Mem 64}
    (h1 : (S ⋆ P) m) (h2 : (S ⋆ Eq b) m) : P b := by
  obtain ⟨s1, p1, hu1, hd1, hs1, hp1⟩ := sep_iff.mp h1
  obtain ⟨s2, _, hu2, hd2, hs2, rfl⟩ := sep_iff.mp h2
  have rflS : s1 = s2 := hSing s1 s2 hs1 hs2; subst rflS
  exact sep_cancel_eq (sep_iff.mpr ⟨s1, p1, hu1, hd1, rfl, hp1⟩)
    (sep_iff.mpr ⟨s1, b, hu2, hd2, rfl, rfl⟩)
private theorem nv_hdr_eq_of_mem {a : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr a h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr a h2 ⋆ R2) m) : h1 = h2 := by
  rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm1 hm2
  have hw := cell64_val_eq hm1 hm2
  have hEq := congrArg LeanObjHdr.fromWord hw
  simpa only [LeanObjHdr.fromWord_toWord] using hEq
private theorem nv_cell32_eq {m : Mem 64} {a : BitVec 64} {v1 v2 : BitVec 32}
    {R1 R2 : Mem 64 → Prop} (h1 : (cell (t := i32) a v1 ⋆ R1) m)
    (h2 : (cell (t := i32) a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))
private theorem nv_cell8_eq {m : Mem 64} {a : BitVec 64} {v1 v2 : BitVec 8}
    {R1 R2 : Mem 64 → Prop} (h1 : (cell (t := i8) a v1 ⋆ R1) m)
    (h2 : (cell (t := i8) a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))
private theorem nv_slots0_no_tomb : ∀ s ∈ nvSlots0, (s.state &&& 3#64) ≠ 2#64 := by
  intro s hs; simp [nvSlots0] at hs; subst hs; decide
private theorem nv_list_set_all {α : Type} {P : α → Prop} {x : α} (hx : P x) :
    ∀ {l : List α} {i : Nat}, (∀ y ∈ l, P y) → ∀ y ∈ l.set i x, P y
  | [], _, _, _, hy => nomatch hy
  | _ :: rest, 0, hl, _, hy => by
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hx
    · exact hl _ (List.mem_cons_of_mem _ h')
  | a :: rest, i + 1, hl, _, hy => by
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hl _ List.mem_cons_self
    · exact nv_list_set_all hx (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ h'
private theorem nv_slots4_no_tomb : ∀ s ∈ nvSlots4, (s.state &&& 3#64) ≠ 2#64 :=
  nv_list_set_all (by decide) nv_slots0_no_tomb
private theorem nv_denEnv_of_state {len ver : BitVec 64} {slots : List LkEnvSlot}
    {m : Mem 64} {R : Mem 64 → Prop} (hMem : (nvSeqStateMem len ver slots ⋆ R) m)
    (hLenS : slots.length = 4) (hNoT : ∀ s ∈ slots, (s.state &&& 3#64) ≠ 2#64) :
    (len = 0#64 ∧ ver = 0#64 → nvSeqDen.denEnv m 0x3000#64 {}) ∧
    (len = 0#64 ∧ ver = 1#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv1) ∧
    (len = 0#64 ∧ ver = 2#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv2) ∧
    (len = 0#64 ∧ ver = 3#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv3) ∧
    (len = 1#64 ∧ ver = 4#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv4) ∧
    (len = 2#64 ∧ ver = 5#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv5) := by
  have hF : nvSeqEnvFrame len ver m :=
    ⟨0#32, 0#32, 0#32, 0#64, slots, cell (t := i32) (0x7000#64 + 52#64) 0#32 ⋆ R, hLenS, hNoT,
      by unfold nvSeqStateMem nvSeqStaticMem at hMem; framecalc using hMem⟩
  exact ⟨fun ⟨h1, h2⟩ => by subst h1 h2; exact ⟨rfl, Or.inl ⟨rfl, hF⟩⟩,
    fun ⟨h1, h2⟩ => by subst h1 h2; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hF⟩)⟩,
    fun ⟨h1, h2⟩ => by subst h1 h2; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hF⟩))⟩,
    fun ⟨h1, h2⟩ => by subst h1 h2; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hF⟩)))⟩,
    fun ⟨h1, h2⟩ => by
      subst h1 h2; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hF⟩))))⟩,
    fun ⟨h1, h2⟩ => by
      subst h1 h2; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hF⟩))))⟩⟩
private theorem nv_roStatic_of_denEnv {m : Mem 64} {lkenv : LkEnv}
    (hEnv : nvSeqDen.denEnv m 0x3000#64 lkenv) :
    ∃ R, (nvSeqRoStaticMem ⋆ R) m := by
  have hF : ∀ {len ver}, nvSeqEnvFrame len ver m → ∃ R, (nvSeqRoStaticMem ⋆ R) m := by
    rintro len ver ⟨_, _, _, _, _, _, _, _, hm⟩; exact ⟨_, by framecalc using hm⟩
  rcases hEnv with ⟨_, ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩⟩ <;> exact hF hf
private theorem nv_denExpr_of_roStatic {m m' : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo' : ∃ R, (nvSeqRoStaticMem ⋆ R) m') (hX : nvSeqDen.denExpr m p e) :
    nvSeqDen.denExpr m' p e := by
  rcases hRo' with ⟨R, hR⟩; unfold nvSeqRoStaticMem at hR
  rcases hX with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact Or.inl ⟨rfl, rfl, _, by framecalc using hR⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, _, by framecalc using hR⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, _, by framecalc using hR⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, _, by framecalc using hR⟩))
private theorem nv_denVExpr_of_roStatic {m m' : Mem 64} {p : BitVec 64} {v : VExpr}
    (hRo' : ∃ R, (nvSeqRoStaticMem ⋆ R) m') (hV : nvSeqDen.denVExpr m p v) :
    nvSeqDen.denVExpr m' p v := by
  rcases hRo' with ⟨R, hR⟩; unfold nvSeqRoStaticMem at hR
  rcases hV with ⟨⟨rfl, _⟩ | rfl, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨⟨rfl, _⟩ | rfl, rfl⟩ |
      ⟨rfl, _, rfl⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨Or.inl ⟨rfl, _, by framecalc using hR⟩, rfl⟩
  · exact Or.inl ⟨Or.inr rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, ⟨_, by framecalc using hR⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, _, by framecalc using hR⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨_, by framecalc using hR⟩, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
private theorem nv_err_zero_stable {m mw mR : Mem 64} {lkenv : LkEnv} {oldE : BitVec 32}
    (hEnv : nvSeqDen.denEnv m 0x3000#64 lkenv)
    (hm1 : (cell (t := i32) (0x7000#64 + 48#64) oldE ⋆ Eq mR) m)
    (hm2 : (cell (t := i32) (0x7000#64 + 48#64) 0#32 ⋆ Eq mR) mw) :
    nvSeqDen.denEnv mw 0x3000#64 lkenv ∧
    (∀ p e, nvSeqDen.denExpr m p e → nvSeqDen.denExpr mw p e) ∧
    (∀ p v, nvSeqDen.denVExpr m p v → nvSeqDen.denVExpr mw p v) ∧
    (∀ p l, nvSeqDen.denLps m p l → nvSeqDen.denLps mw p l) := by
  have hF : ∀ {len ver}, nvSeqEnvFrame len ver m → nvSeqEnvFrame len ver mw := by
    rintro len ver ⟨errB, qi, tl, upGen, slots, R, hLen, hNoT, hmf⟩
    have hEqE : errB = oldE := nv_cell32_eq (by framecalc using hmf) hm1; subst hEqE
    have hmR : (nvSeqRoStaticMem ⋆
        lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi tl ver 0#64 upGen ⋆
        lkEnvSlots 0x3100#64 slots ⋆ R) mR :=
      sep_sing_cancel_eq (fun _ _ h1 h2 => h1.symm.trans h2) (by framecalc using hmf) hm1
    obtain ⟨mC, _, hu, hd, hC, rfl⟩ := sep_iff.mp hm2
    exact ⟨0#32, qi, tl, upGen, slots, R, hLen, hNoT, by
      have h0 := sep_iff.mpr ⟨mC, mR, hu, hd, hC, hmR⟩; framecalc using h0⟩
  have hEnv' : nvSeqDen.denEnv mw 0x3000#64 lkenv := by
    rcases hEnv with ⟨_, ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, hF hf⟩⟩
    · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hF hf⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hF hf⟩))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hF hf⟩)))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hF hf⟩))))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hF hf⟩))))⟩
  have hRo' := nv_roStatic_of_denEnv hEnv'
  exact ⟨hEnv', fun _ _ hx => nv_denExpr_of_roStatic hRo' hx,
    fun _ _ hv => nv_denVExpr_of_roStatic hRo' hv, fun _ _ hl => hl⟩
private theorem nv_dec_persistent_elim {rt o : BitVec 64} {hdr : LeanObjHdr} {R0 : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} (hne0 : o ≠ 0#64) (hns : isTaggedScalar o = false)
    (hrc0 : hdr.rc = 0#32) (hmH : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R0) m)
    (h : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, o, ()) m (fun r m1 => Q r m1 ∧ m1 = m) (fun _ _ _ _ => False) := by
  have hnone : ∀ {Hh Hp F}, (LkTwoZoneInv rt Hh Hp ⋆ F) m → Hh o = none := by
    intro Hh Hp F hm
    cases hho : Hh o with
    | none => rfl
    | some eo =>
      have hTwo : ((LkHeapZoneInv rt Hh [] LkHeapMap.empty ⋆ LkPersistMem Hp) ⋆ F) m :=
        sep_mono (fun _ hx => hx.2) hm
      rw [sep_assoc] at hTwo
      have hRcNe : eo.hdr.rc ≠ 0#32 := by
        obtain ⟨_, _, _, _, hz, _⟩ := sep_iff.mp hTwo
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _, _⟩ := hz
        exact (hwf o eo (Or.inl hho)).2.2.2.1
      have hHdrM : (LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆
          ((fun _ => True) ⋆ (LkPersistMem Hp ⋆ F))) m := by
        rw [← sep_assoc]
        refine sep_mono (fun mz hz => ?_) hTwo
        obtain ⟨_, _, _, addrs, _, _, hnd, _, _, hdom, _, _, _, _, _, _, _, _, hM⟩ := hz
        have hSub : (lkHeapObjsMem Hh addrs ⋆ fun _ => True) mz := by
          obtain ⟨R1, h0⟩ : ∃ R1, (lkHeapObjsMem Hh addrs ⋆ R1) mz := ⟨_, by framecalc using hM⟩
          rw [sep_comm] at h0 ⊢; exact sep_mono (fun _ _ => trivial) h0
        rw [lkHeapObjsMem_split_mem Hh hnd ((hdom o).mp ⟨eo, hho⟩) hho] at hSub
        unfold LkHeapObj.atPtr at hSub
        obtain ⟨R2, h1⟩ : ∃ R2, (LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ R2) mz :=
          ⟨_, by framecalc using hSub⟩
        rw [sep_comm] at h1 ⊢; exact sep_mono (fun _ _ => trivial) h1
      exact False.elim (hRcNe (by rw [nv_hdr_eq_of_mem hHdrM hmH]; exact hrc0))
  have hQ0 : Q (0#32, ()) m := by
    rcases h with (⟨Hh, Hp, F, hm, hbr⟩ | ⟨Hh, Hp, F, hm, hbr⟩) | hnf
    · have hn := hnone hm
      rcases hbr with ⟨_, _, hq⟩ | ⟨hbad, _⟩ | ⟨_, _, _, hs, _⟩
      · exact hq
      · rcases hbad with h0 | hsc | ⟨_, hs, _⟩
        · exact absurd h0 hne0
        · rw [hns] at hsc; cases hsc
        · rw [hn] at hs; cases hs
      · rw [hn] at hs; cases hs
    · have hn := hnone hm
      rcases hbr with ⟨_, _, hq⟩ | ⟨hbad, _⟩ | ⟨_, _, _, hs, _⟩
      · exact hq
      · rcases hbad with h0 | hsc | ⟨_, hs, _⟩
        · exact absurd h0 hne0
        · rw [hns] at hsc; cases hsc
        · rw [hn] at hs; cases hs
      · rw [hn] at hs; cases hs
    · dsimp only [lkDecNonFreeSpec] at hnf
      rw [ite_eq_right (by intro hx; rcases hx with h0 | hsc
                           · exact hne0 h0
                           · rw [hns] at hsc; cases hsc)]
        at hnf
      rcases hnf with ⟨hdr', R', _, hmH', hk'⟩
      have hEq := nv_hdr_eq_of_mem hmH' hmH; subst hdr'
      have hDecId : lkDecRc1 hdr = hdr := by unfold lkDecRc1; simp [hrc0]
      rw [hDecId] at hk'; exact hk' m hmH'
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_right (by intro hx; rcases hx with h0 | hsc
                       · exact hne0 h0
                       · rw [hns] at hsc; cases hsc)]
  obtain ⟨mH, mRest, hu, hd, hH, _⟩ := sep_iff.mp hmH
  refine ⟨hdr, Eq mRest, by unfold lkRcIsLastRef; simp [hrc0]; decide,
    sep_iff.mpr ⟨mH, mRest, hu, hd, hH, rfl⟩, fun m' hm' => ?_⟩
  have hDecId : lkDecRc1 hdr = hdr := by unfold lkDecRc1; simp [hrc0]
  rw [hDecId] at hm'
  obtain ⟨mH', _, hu', _, hH', rfl⟩ := sep_iff.mp hm'
  have rflH : mH' = mH := hH'.symm.trans hH
  have rflM : m' = m := hu'.symm.trans (rflH ▸ hu)
  subst rflM; exact ⟨hQ0, rfl⟩
private theorem nv_inc_persistent_elim {o : BitVec 64} {hdr : LeanObjHdr} {R0 : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} (hne0 : o ≠ 0#64) (hns : isTaggedScalar o = false)
    (hrc0 : hdr.rc = 0#32) (hmH : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R0) m)
    (h : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m (fun () m1 => Q () m1 ∧ m1 = m) (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at h ⊢
  rw [ite_eq_right (by intro hx; rcases hx with h0 | hsc
                       · exact hne0 h0
                       · rw [hns] at hsc; cases hsc)]
    at h ⊢
  rcases h with ⟨hdr', R', hmH', hk'⟩
  have hEq := nv_hdr_eq_of_mem hmH' hmH; subst hdr'
  have hIncId : lkIncRcN hdr 1 = hdr := by unfold lkIncRcN; simp [hrc0]
  rw [hIncId] at hk'
  have hQ0 : Q () m := hk' m hmH'
  obtain ⟨mH, mRest, hu, hd, hH, _⟩ := sep_iff.mp hmH
  refine ⟨hdr, Eq mRest, sep_iff.mpr ⟨mH, mRest, hu, hd, hH, rfl⟩, fun m' hm' => ?_⟩
  rw [hIncId] at hm'
  obtain ⟨mH', _, hu', _, hH', rfl⟩ := sep_iff.mp hm'
  have rflH : mH' = mH := hH'.symm.trans hH
  have rflM : m' = m := hu'.symm.trans (rflH ▸ hu)
  subst rflM; exact ⟨hQ0, rfl⟩
private theorem nv_checkName_preserves_mem {pool envP nmP : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkCheckNameSpec (pool, envP, nmP, ()) m Q (fun _ _ _ _ => False)) :
    lkCheckNameSpec (pool, envP, nmP, ()) m (fun r m1 => Q r m1 ∧ m1 = m)
      (fun _ _ _ _ => False) := by
  dsimp only [lkCheckNameSpec] at h ⊢
  by_cases hb : envP = 0#64 ∨ nmP = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact ⟨h, rfl⟩
  rw [ite_eq_right hb] at h ⊢
  dsimp only [lkCps, lkEnvContainsSpec, lkEnvFindRawSpec] at h ⊢
  rw [ite_eq_right hb] at h ⊢
  rcases h with ⟨es, cap, up, R, hm, hbr⟩; refine ⟨es, cap, up, R, hm, ?_⟩
  by_cases hcap : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hcap] at hbr ⊢
    rcases hbr with ⟨slots, kns, qnm, R1, h1, h2, h3, h4, h5, h6, hres⟩
    refine ⟨slots, kns, qnm, R1, h1, h2, h3, h4, h5, h6, ?_⟩
    cases hf : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | some j => rw [hf] at hres; dsimp only at hres ⊢; exact ⟨hres, rfl⟩
    | none =>
      rw [hf] at hres; dsimp only at hres ⊢
      by_cases hup : up = 0#64
      · rw [ite_eq_left hup] at hres ⊢; exact ⟨hres, rfl⟩
      · rw [ite_eq_right hup] at hres ⊢
        dsimp only [LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream.lkUpEnvFindSpec] at hres ⊢
        by_cases hu : up = 0#64 ∨ isTaggedScalar up = true ∨ nmP = 0#64
        · rw [ite_eq_left hu] at hres ⊢; exact ⟨hres, rfl⟩
        rw [ite_eq_right hu] at hres ⊢; rcases hres with ⟨u, n, a1, a2, a3, a4, hq⟩
        exact ⟨u, n, a1, a2, a3, a4, hq, rfl⟩
  · rw [ite_eq_right hcap] at hbr ⊢
    by_cases hup : up = 0#64
    · rw [ite_eq_left hup] at hbr ⊢; exact ⟨hbr, rfl⟩
    · rw [ite_eq_right hup] at hbr ⊢
      dsimp only [LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream.lkUpEnvFindSpec] at hbr ⊢
      by_cases hu : up = 0#64 ∨ isTaggedScalar up = true ∨ nmP = 0#64
      · rw [ite_eq_left hu] at hbr ⊢; exact ⟨hbr, rfl⟩
      rw [ite_eq_right hu] at hbr ⊢; rcases hbr with ⟨u, n, a1, a2, a3, a4, hq⟩
      exact ⟨u, n, a1, a2, a3, a4, hq, rfl⟩
private theorem nv_unwrap_struct {eP : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty) "lk_expr_check_structural"
      t2 [i32] (0x1000#64, eP, ()) m Q (fun _ _ _ _ => False)) :
    Q (0#32, ()) m ∧
    (eP = 0x44E0#64 ∨ eP = 0x44C0#64 ∨ eP = 0x45E0#64 ∨ eP = 0x45C0#64) := by
  have hNotin : ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ tbl.map (·.name) → Env.ofTable tbl f as bs xs m0 Q0 X0 → False := by
    intro tbl; induction tbl with
    | nil => intro _ _ _ _ _ _ _ _ h0; exact h0
    | cons e es ih =>
      intro f as bs xs m0 Q0 X0 hni h0
      rcases h0 with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact hni (by simp [h1])
      · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2
  rcases h with ⟨Q0, ⟨Q1, X1, hL2, hQ1, _⟩, hQ0⟩
  have hL1 : ∃ Q2 X2, lkFullLayer1Env nvSeqGammaExt nvSeqPsi RoState.empty
      "lk_expr_check_structural" t2 [i32] (0x1000#64, eP, ()) m Q2 X2 ∧
      ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL2 with h1 | hN
    · exact ⟨Q1, X1, h1, fun _ _ hx => hx⟩
    · dsimp only [lkIndNestedAllEnv] at hN
      have hniN : "lk_expr_check_structural" ∉
          (lkIndNestedAllSteps (nvSeqPsi RoState.empty)).map (·.fn.name) := by
        have hEq : (lkIndNestedAllSteps (nvSeqPsi RoState.empty)).map (·.fn.name) =
            lkIndNested_fns.map Fn.name := by
          change (lkIndNestedAllSteps (nvSeqPsi RoState.empty)).map (Fn.name ∘ EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [envFold_notin _ _ "lk_expr_check_structural" t2 [i32] hniN] at hN
      rcases hN with ⟨Q2, ⟨_, h1⟩, hQ2⟩; exact ⟨Q2, _, h1, hQ2⟩
  rcases hL1 with ⟨Q2, X2, h1, hQ2⟩
  have hB0 : ∃ Q3 X3, lkFullBase0Env nvSeqGammaExt "lk_expr_check_structural" t2 [i32]
      (0x1000#64, eP, ()) m Q3 X3 ∧ ∀ r m', Q3 r m' → Q2 r m' := by
    rcases h1 with hb0 | hI
    · exact ⟨Q2, X2, hb0, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hI
      have hniI : "lk_expr_check_structural" ∉
          (lkIndSteps (nvSeqPsi RoState.empty)).map (·.fn.name) := by
        have hEq : (lkIndSteps (nvSeqPsi RoState.empty)).map (·.fn.name) =
            lkIndOwnNames := by
          change (lkIndSteps (nvSeqPsi RoState.empty)).map
            (Fn.name ∘ LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envFold_notin _ _
        "lk_expr_check_structural" t2 [i32] hniI] at hI
      dsimp only [lkIndBaseEnv] at hI
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hI
      rcases hI with ⟨Q3, hb0, hQ3⟩; exact ⟨Q3, _, hb0, hQ3⟩
  rcases hB0 with ⟨Q3, _, hb0, hQ3⟩
  rcases hb0 with h1 | h2 | h3 | h4 | h5 | h6 | ⟨_, hExt⟩
  · exact False.elim (hNotin (by decide +kernel) h1)
  · exact False.elim (hNotin (by decide +kernel) h2)
  · exact False.elim (hNotin (by decide +kernel) h3)
  · exact False.elim (hNotin (by decide +kernel) h4)
  · exact False.elim (hNotin (by decide +kernel) h5)
  · exact False.elim (hNotin (by decide +kernel) h6)
  · rcases hExt with ⟨_, _, _, _, hPtr, hq3⟩ | ⟨hNe, _⟩
    · exact ⟨hQ0 _ _ (hQ1 _ _ (hQ2 _ _ (hQ3 _ _ hq3))), hPtr⟩
    · cases hNe
private theorem nv_cleanUpd_faithful {declPtr : BitVec 64} :
    CleanUpdFaithful nvSeqDen
      (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty)
        "lk_env_update_clean_single" t4 [i32])
      0x1000#64 0x2000#64 0x3000#64 declPtr := by
  intro lkenv' m Q hEnv h
  have hNotin : ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ tbl.map (·.name) → Env.ofTable tbl f as bs xs m0 Q0 X0 → False := by
    intro tbl; induction tbl with
    | nil => intro _ _ _ _ _ _ _ _ h0; exact h0
    | cons e es ih =>
      intro f as bs xs m0 Q0 X0 hni h0
      rcases h0 with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact hni (by simp [h1])
      · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2
  rcases h with ⟨Q0, ⟨Q1, X1, hL2, hQ1, _⟩, hQ0⟩
  have hL1 : ∃ Q2 X2, lkFullLayer1Env nvSeqGammaExt nvSeqPsi RoState.empty
      "lk_env_update_clean_single" t4 [i32] (0x1000#64, 0x2000#64, 0x3000#64, declPtr, ())
      m Q2 X2 ∧ ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL2 with h1 | hN
    · exact ⟨Q1, X1, h1, fun _ _ hx => hx⟩
    · dsimp only [lkIndNestedAllEnv] at hN
      have hniN : "lk_env_update_clean_single" ∉
          (lkIndNestedAllSteps (nvSeqPsi RoState.empty)).map (·.fn.name) := by
        have hEq : (lkIndNestedAllSteps (nvSeqPsi RoState.empty)).map (·.fn.name) =
            lkIndNested_fns.map Fn.name := by
          change (lkIndNestedAllSteps (nvSeqPsi RoState.empty)).map (Fn.name ∘ EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [envFold_notin _ _ "lk_env_update_clean_single" t4 [i32] hniN] at hN
      rcases hN with ⟨Q2, ⟨_, h1⟩, hQ2⟩; exact ⟨Q2, _, h1, hQ2⟩
  rcases hL1 with ⟨Q2, X2, h1, hQ2⟩
  have hB0 : ∃ Q3 X3, lkFullBase0Env nvSeqGammaExt "lk_env_update_clean_single" t4 [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, declPtr, ()) m Q3 X3 ∧ ∀ r m', Q3 r m' → Q2 r m' := by
    rcases h1 with hb0 | hI
    · exact ⟨Q2, X2, hb0, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hI
      have hniI : "lk_env_update_clean_single" ∉
          (lkIndSteps (nvSeqPsi RoState.empty)).map (·.fn.name) := by
        have hEq : (lkIndSteps (nvSeqPsi RoState.empty)).map (·.fn.name) = lkIndOwnNames := by
          change (lkIndSteps (nvSeqPsi RoState.empty)).map
            (Fn.name ∘ LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5.envFold_notin _ _
        "lk_env_update_clean_single" t4 [i32] hniI] at hI
      dsimp only [lkIndBaseEnv] at hI
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hI
      rcases hI with ⟨Q3, hb0, hQ3⟩; exact ⟨Q3, _, hb0, hQ3⟩
  rcases hB0 with ⟨Q3, _, hb0, hQ3⟩
  have hq : Q (0#32, ()) m := by
    rcases hb0 with h1 | h2 | h3 | h4 | h5 | h6 | ⟨_, hExt⟩
    · exact False.elim (hNotin (by decide +kernel) h1)
    · exact False.elim (hNotin (by decide +kernel) h2)
    · exact False.elim (hNotin (by decide +kernel) h3)
    · exact False.elim (hNotin (by decide +kernel) h4)
    · exact False.elim (hNotin (by decide +kernel) h5)
    · exact False.elim (hNotin (by decide +kernel) h6)
    · rcases hExt with ⟨hNe, _⟩ | ⟨_, _, _, _, hq3⟩
      · cases hNe
      · exact hQ0 _ _ (hQ1 _ _ (hQ2 _ _ (hQ3 _ _ hq3)))
  have hUpdMem : "lk_env_update_clean_single" ∉ lkAddDeclIndFullFns.map Fn.name := by decide +kernel
  exact ⟨_, ⟨_, _, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hUpdMem, Or.inr ⟨rfl, rfl, rfl, rfl, ⟨hq, hEnv⟩⟩⟩))))))),
    fun _ _ hx => hx, fun _ _ _ _ hx => hx⟩, fun _ _ hx => hx⟩
private theorem nv_cval_faithful {env : CicEnv} {lkenv : LkEnv} {cvalPtr : BitVec 64}
    {cv : LkConstantVal}
    (hCase : (lkenv = nvLkEnv3 ∧ cvalPtr = 0x4480#64 ∧ cv = nvLkIdBoolDefn.toConstantVal) ∨
             (lkenv = nvLkEnv4 ∧ cvalPtr = 0x4580#64 ∧ cv = nvLkTrueOkThm.toConstantVal)) :
    CValHeapFaithful nvSeqDen nvSeqAddrs
      (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty)
        "lk_expr_check_structural" t2 [i32])
      0x1000#64 0x2000#64 0x3000#64 cvalPtr 0x7000#64 env lkenv cv := by
  have hStMem : "lk_expr_check_structural" ∉ lkAddDeclIndFullFns.map Fn.name := by decide +kernel
  refine
    { ops_slot := fun hEnv hm => by
        obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          (subst h; try rw [BitVec.add_zero] at hm) <;>
          exact cell64_val_eq hm (by framecalc using hRo)
    , own_nil := fun _ _ h => (nomatch h)
    , err_zero_stable := fun hEnv hm1 hm2 =>
        let ⟨hE', hEx', hV', hL'⟩ := nv_err_zero_stable hEnv hm1 hm2
        ⟨hE', fun _ ho p hp => let ⟨v, hv⟩ := ho p hp; ⟨v, hV' p v hv⟩, hEx', hV', hL'⟩
    , cval_fields := @fun m _ _ _ _ _ _ hEnv h0 h1 h2 => by
        obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
        rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have rflN : _ = 0x4800#64 := cell64_val_eq h0 (by framecalc using hRo); subst rflN
          have rflL : _ = 1#64 := cell64_val_eq h1 (by framecalc using hRo); subst rflL
          have rflT : _ = 0x44E0#64 := cell64_val_eq h2 (by framecalc using hRo); subst rflT
          refine ⟨?_, ⟨rfl, by dsimp [lkUpNameListAt]; decide⟩,
            Or.inl ⟨rfl, rfl, _, by framecalc using hRo⟩⟩
          have hHash : ∃ R, (cell64 (0x4800#64 + 24#64) nvNmIdBool.hash ⋆ R) m :=
            ⟨_, by framecalc using hRo⟩
          dsimp only [nvSeqDen, nvLkIdBoolDefn, nvNmIdBool, lkStrName1, UpNameAt, UpHdrAt,
            UpCell64, lkStringMemAt] at hHash ⊢
          have hStr : ∃ R, (cell64 (0x4840#64 + 8#64) 7#64 ⋆
              bytes (0x4840#64 + 32#64) [105, 100, 66, 111, 111, 108] ⋆ R) m := by
            rw [idBool_utf8] at hRo; exact ⟨_, by framecalc using hRo⟩
          exact ⟨by decide, by decide, ⟨⟨0#32, 32#16, 2#8, 1#8⟩, rfl, _, by framecalc using hRo⟩,
            1#64, 0x4840#64, ⟨_, by framecalc using hRo⟩, ⟨_, by framecalc using hRo⟩,
            hHash, rfl, by rw [idBool_utf8]; decide, by rw [idBool_utf8]; exact hStr⟩
        · have rflN : _ = 0x4900#64 := cell64_val_eq h0 (by framecalc using hRo); subst rflN
          have rflL : _ = 1#64 := cell64_val_eq h1 (by framecalc using hRo); subst rflL
          have rflT : _ = 0x45E0#64 := cell64_val_eq h2 (by framecalc using hRo); subst rflT
          refine ⟨?_, ⟨rfl, by dsimp [lkUpNameListAt]; decide⟩,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, _, by framecalc using hRo⟩))⟩
          have hHash : ∃ R, (cell64 (0x4900#64 + 24#64) nvNmTrueOk.hash ⋆ R) m :=
            ⟨_, by framecalc using hRo⟩
          dsimp only [nvSeqDen, nvLkTrueOkThm, nvNmTrueOk, lkStrName1, UpNameAt, UpHdrAt,
            UpCell64, lkStringMemAt] at hHash ⊢
          have hStr : ∃ R, (cell64 (0x4940#64 + 8#64) 8#64 ⋆
              bytes (0x4940#64 + 32#64) [116, 114, 117, 101, 95, 111, 107] ⋆ R) m := by
            rw [trueOk_utf8] at hRo; exact ⟨_, by framecalc using hRo⟩
          exact ⟨by decide, by decide, ⟨⟨0#32, 32#16, 2#8, 1#8⟩, rfl, _, by framecalc using hRo⟩,
            1#64, 0x4940#64, ⟨_, by framecalc using hRo⟩, ⟨_, by framecalc using hRo⟩,
            hHash, rfl, by rw [trueOk_utf8]; decide, by rw [trueOk_utf8]; exact hStr⟩
    , cval_lps_ty := fun hEnv h1 h2 => by
        obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
        rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have rflL : _ = 1#64 := cell64_val_eq h1 (by framecalc using hRo); subst rflL
          have rflT : _ = 0x44E0#64 := cell64_val_eq h2 (by framecalc using hRo); subst rflT
          exact ⟨⟨rfl, by dsimp [lkUpNameListAt]; decide⟩,
            Or.inl ⟨rfl, rfl, _, by framecalc using hRo⟩⟩
        · have rflL : _ = 1#64 := cell64_val_eq h1 (by framecalc using hRo); subst rflL
          have rflT : _ = 0x45E0#64 := cell64_val_eq h2 (by framecalc using hRo); subst rflT
          exact ⟨⟨rfl, by dsimp [lkUpNameListAt]; decide⟩,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, _, by framecalc using hRo⟩))⟩
    , check_name_faithful := fun hEnv _ hChk => by
        have hFresh : lkenv.find? cv.name = none := by
          rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · unfold LkEnv.find?; dsimp only [nvLkIdBoolDefn, nvLkEnv3, nvLkEnv2, nvLkEnv1]
            simp [lk_ne_root (a := nvNmBool) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmBoolFalse) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmBoolTrue) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmBoolRec) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmTrue) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmTrueIntro) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmTrueRec) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmFalse) (b := nvNmIdBool) rfl rfl (by decide),
              lk_ne_root (a := nvNmFalseRec) (b := nvNmIdBool) rfl rfl (by decide)]
          · unfold LkEnv.find?; dsimp only [nvLkTrueOkThm, nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1]
            simp [lk_ne_root (a := nvNmIdBool) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmBool) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmBoolFalse) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmBoolTrue) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmBoolRec) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmTrue) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmTrueIntro) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmTrueRec) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmFalse) (b := nvNmTrueOk) rfl rfl (by decide),
              lk_ne_root (a := nvNmFalseRec) (b := nvNmTrueOk) rfl rfl (by decide)]
        exact lkCheckNameSpec_mono_cic _ _ _ _ _ _ (nv_checkName_preserves_mem hChk)
          fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hm1⟩ => by
            subst hm1; exact ⟨hq, fun _ => ⟨hFresh, hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩
    , check_dup_faithful := fun ⟨hNil, hList⟩ hxs => by
        rw [hNil]; exact lkUpNameListAt_det hxs hList
    , struct_faithful := @fun eP eE m Q hEnv hExpr hSt => by
        obtain ⟨hq, hPtr⟩ := nv_unwrap_struct hSt
        have hBnd : eE.BVarRangeBounded := by
          rcases hExpr with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
          · exact ⟨(fun _ h => nomatch h), by unfold LkExpr.BVarRangeBounded lkExprMaxBvr; decide⟩
          · exact fun _ h => nomatch h
          · exact fun _ h => nomatch h
        exact ⟨_, ⟨_, _, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hStMem, Or.inl ⟨rfl, rfl, rfl, rfl, hPtr, hq,
            fun _ => ⟨hBnd, hEnv, hExpr, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩⟩⟩))))))),
          fun _ _ h => h, fun _ _ _ _ h => h⟩, fun _ _ h => h⟩
    , expr_data_faithful := @fun eP eE hdr d R m hExpr hmD => by
        rcases hExpr with ⟨rfl, rfl, R1, hm1⟩ | ⟨rfl, rfl, R1, hm1⟩ | ⟨rfl, rfl, R1, hm1⟩ |
            ⟨rfl, rfl, R1, hm1⟩ <;>
        · have rflH := nv_hdr_eq_of_mem (m := m) (by framecalc using hmD) (by framecalc using hm1)
          subst rflH
          rw [show (0#8 : BitVec 8).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero] at hmD
          exact cell64_val_eq (m := m) (by framecalc using hmD) (by framecalc using hm1)
    , dec_preserves_env := fun hEnv hOwn hDec => by
        obtain ⟨v, hv⟩ := hOwn _ List.mem_cons_self
        have hRest : nvSeqDen.denOwn _ 0x3000#64 lkenv _ :=
          fun p hp => hOwn p (List.mem_cons_of_mem _ hp)
        rcases hv with ⟨⟨rfl, ⟨R0, hmH⟩⟩ | rfl, rfl⟩ | ⟨rfl, ⟨R0, hmH⟩, rfl⟩ |
            ⟨⟨rfl, ⟨R0, hmH⟩⟩ | rfl, rfl⟩ | ⟨rfl, ⟨R0, hmH⟩, rfl⟩ | ⟨rfl, _⟩
        · exact lkDecCoreSpec_mono _ _ _ _ _ _
            (nv_dec_persistent_elim (by decide) (by decide) rfl hmH hDec)
            fun r m1 ⟨hq, hm1⟩ => by subst hm1; exact ⟨hq, hEnv, hRest⟩
        · exact Or.inr (by
            dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
            exact ⟨lkDecCoreSpec_tagged_elim (by decide) hDec, hEnv, hRest⟩)
        · exact lkDecCoreSpec_mono _ _ _ _ _ _
            (nv_dec_persistent_elim (by decide) (by decide) rfl hmH hDec)
            fun r m1 ⟨hq, hm1⟩ => by subst hm1; exact ⟨hq, hEnv, hRest⟩
        · exact lkDecCoreSpec_mono _ _ _ _ _ _
            (nv_dec_persistent_elim (by decide) (by decide) rfl hmH hDec)
            fun r m1 ⟨hq, hm1⟩ => by subst hm1; exact ⟨hq, hEnv, hRest⟩
        · exact Or.inr (by
            dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
            exact ⟨lkDecCoreSpec_tagged_elim (by decide) hDec, hEnv, hRest⟩)
        · exact lkDecCoreSpec_mono _ _ _ _ _ _
            (nv_dec_persistent_elim (by decide) (by decide) rfl hmH hDec)
            fun r m1 ⟨hq, hm1⟩ => by subst hm1; exact ⟨hq, hEnv, hRest⟩
        · exact Or.inr (by
            dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
            exact ⟨lkDecCoreSpec_tagged_elim (by decide) hDec, hEnv, hRest⟩)
    , ty_denV := fun _ hTy hTr => by
        rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rcases hTy with ⟨rfl, _, R0, hm0⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ <;>
            try (cases hne; done)
          cases hTr with
          | forallE h1 h2 =>
            cases h1 with
            | const hl1 =>
              simp only [lkLevelsToVLevels, Option.some.injEq] at hl1; cases hl1
              cases h2 with
              | const hl2 =>
                simp only [lkLevelsToVLevels, Option.some.injEq] at hl2; cases hl2
                exact Or.inl ⟨Or.inl ⟨rfl, _, by framecalc using hm0⟩, rfl⟩
        · rcases hTy with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨rfl, _, R0, hm0⟩ | ⟨_, hne, _⟩ <;>
            try (cases hne; done)
          cases hTr with
          | const hl =>
            simp only [lkLevelsToVLevels, Option.some.injEq] at hl; cases hl
            exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, _, by framecalc using hm0⟩, rfl⟩)) }
private theorem nv_slots_eq_of_mem {a : BitVec 64} :
    ∀ {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length →
      (lkEnvSlots a s1 ⋆ R1) m → (lkEnvSlots a s2 ⋆ R2) m → s1 = s2
  | [], [], _, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, R1, R2, m, hlen, h1, h2 => by
    unfold lkEnvSlots LkEnvSlot.atPtr at h1 h2
    have e1 := cell64_val_eq (m := m) (a := a) (by framecalc using h1) (by framecalc using h2)
    have e2 := cell64_val_eq (m := m) (a := a + 8#64)
      (by framecalc using h1) (by framecalc using h2)
    have e3 := cell64_val_eq (m := m) (a := a + 16#64)
      (by framecalc using h1) (by framecalc using h2)
    have e4 := cell64_val_eq (m := m) (a := a + 24#64)
      (by framecalc using h1) (by framecalc using h2)
    cases x; cases y; simp only at e1 e2 e3 e4; subst e1 e2 e3 e4
    have htl := nv_slots_eq_of_mem (a := a + 32#64) (m := m) (Nat.succ.inj hlen)
      (by framecalc using h1) (by framecalc using h2)
    rw [htl]
private theorem nv_findInsert_not_reused {slots : List LkEnvSlot} {mask cap : BitVec 64}
    (hNoT : ∀ s ∈ slots, (s.state &&& 3#64) ≠ 2#64) :
    ∀ (fuel : Nat) (idx : BitVec 64) {dst : BitVec 64} {reused : Bool},
      lkEnvFindInsertSlot slots mask idx cap cap fuel = some (dst, reused) → reused = false
  | 0, _, _, _, h => by
    simp only [lkEnvFindInsertSlot, Nat.lt_irrefl, ↓reduceIte] at h; cases h
  | fuel + 1, idx, dst, reused, h => by
    unfold lkEnvFindInsertSlot at h
    cases hg : slots[idx.toNat]? with
    | none => rw [hg] at h; cases h
    | some s =>
      rw [hg] at h; dsimp only at h
      by_cases hs0 : (s.state &&& 3#64) = 0#64
      · rw [ite_eq_left hs0, ite_eq_right (Nat.lt_irrefl _)] at h
        injection h with hEq; exact (Prod.mk.inj hEq).2.symm
      · rw [ite_eq_right hs0] at h
        have hsNe2 : (s.state &&& 3#64) ≠ 2#64 := hNoT s (List.mem_of_getElem? hg)
        rw [ite_eq_right (fun hx => hsNe2 hx.1)] at h
        exact nv_findInsert_not_reused hNoT fuel _ h
private theorem nv_envFull_slots_sing {es cap len tombs ver upEnv upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} :
    ∀ m1 m2,
      (lkEnvFullMem 0x3000#64 es cap len tombs qi tl ver upEnv upGen ⋆ lkEnvSlots es slots) m1 →
      (lkEnvFullMem 0x3000#64 es cap len tombs qi tl ver upEnv upGen ⋆ lkEnvSlots es slots) m2 →
      m1 = m2 := by
  have hPair : ∀ {P Q : Mem 64 → Prop},
      (∀ a b, P a → P b → a = b) → (∀ a b, Q a → Q b → a = b) →
      ∀ a b, (P ⋆ Q) a → (P ⋆ Q) b → a = b := fun hP hQ a b ha hb => by
    obtain ⟨a1, a2, hua, _, h1a, h2a⟩ := sep_iff.mp ha
    obtain ⟨b1, b2, hub, _, h1b, h2b⟩ := sep_iff.mp hb
    rw [← hua, ← hub, hP a1 b1 h1a h1b, hQ a2 b2 h2a h2b]
  have hSlots : ∀ (a : BitVec 64) (ss : List LkEnvSlot),
      ∀ m1 m2, lkEnvSlots a ss m1 → lkEnvSlots a ss m2 → m1 = m2 := by
    intro a ss; induction ss generalizing a with
    | nil =>
      intro m1 m2 h1 h2; dsimp only [lkEnvSlots] at h1 h2
      rw [← eq_empty_eq_emp] at h1 h2; exact h1.symm.trans h2
    | cons s rest ih =>
      exact hPair (hPair (hPair (hPair (fun _ _ h1 h2 => h1.symm.trans h2)
        (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
        (fun _ _ h1 h2 => h1.symm.trans h2)) (ih (a + 32#64))
  unfold lkEnvFullMem lkEnvStructMem
  refine hPair (hPair (hPair (hPair (hPair (hPair (hPair (hPair (hPair
    (fun _ _ h1 h2 => h1.symm.trans h2) (fun _ _ h1 h2 => h1.symm.trans h2))
    (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
    (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
    (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
    (fun _ _ h1 h2 => h1.symm.trans h2)) (hSlots es slots)
private theorem nv_addConst_faithful {lkenv lkenv' : LkEnv} {declPtr : BitVec 64} {ci : LkConstInfo}
    (hCase : (lkenv = nvLkEnv3 ∧ lkenv' = nvLkEnv4 ∧ declPtr = 0x4400#64 ∧
              ci = .defnInfo nvLkIdBoolDefn) ∨
             (lkenv = nvLkEnv4 ∧ lkenv' = nvLkEnv5 ∧ declPtr = 0x4500#64 ∧
              ci = .thmInfo nvLkTrueOkThm))
    (hAddPure : lkenv.addConst ci = some lkenv') :
    AddConstFaithful nvSeqDen 0x1000#64 0x2000#64 0x3000#64 declPtr lkenv ci := by
  intro m Q hEnv _ hSpec
  have hNe0 : ∀ {rc : BitVec 32}, rc ≠ 0#32 → ∀ m', Q (rc, ()) m' →
      Q (rc, ()) m' ∧ (rc = 0#32 → ∃ lk', nvSeqDen.denEnv m' 0x3000#64 lk' ∧
        lkenv.addConst ci = some lk') := fun hne _ hq => ⟨hq, fun h => absurd h hne⟩
  have hFrame : ∃ (len ver : BitVec 64),
      ((len = 0#64 ∧ ver = 3#64 ∧ lkenv = nvLkEnv3 ∧ lkenv' = nvLkEnv4 ∧ declPtr = 0x4400#64) ∨
       (len = 1#64 ∧ ver = 4#64 ∧ lkenv = nvLkEnv4 ∧ lkenv' = nvLkEnv5 ∧ declPtr = 0x4500#64)) ∧
      nvSeqEnvFrame len ver m := by
    rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases hEnv with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hf⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exact ⟨0#64, 3#64, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hf⟩
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv5, nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
    · rcases hEnv with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hf⟩ | ⟨h, _⟩⟩
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
      · exact ⟨1#64, 4#64, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩, hf⟩
      · exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
        simp [nvLkEnv5, nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl
  rcases hFrame with ⟨len, ver, hLV, errB, qi0, tl0, upGen0, slots0, R0, hLenS0, hNoT0, hmf0⟩
  dsimp only [lkEnvInsertCoreSpec] at hSpec ⊢
  have hCiNe : declPtr ≠ 0#64 ∧ isTaggedScalar declPtr = false := by
    rcases hLV with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> decide
  rw [ite_eq_right (by intro hx; rcases hx with h0 | hsc
                       · exact hCiNe.1 h0
                       · rw [hCiNe.2] at hsc; cases hsc)]
    at hSpec ⊢
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hSpec ⊢
  rw [hCiNe.2] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rk, hmk, h1⟩; refine ⟨hdr, Rk, hmk, ?_⟩
  by_cases h7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left h7] at h1 ⊢; exact hNe0 (by decide) m h1
  rw [ite_eq_right h7] at h1 ⊢; dsimp only [lkCinfoCValFieldSpec] at h1 ⊢
  rcases h1 with ⟨v0, cv0, nm0, r1, r2, r3, hm1, hm2, hm3, h2⟩
  refine ⟨v0, cv0, nm0, r1, r2, r3, hm1, hm2, hm3, ?_⟩
  obtain ⟨Ro0, hRo0⟩ : ∃ Ro0, (nvSeqRoStaticMem ⋆ Ro0) m := ⟨_, by framecalc using hmf0⟩
  unfold nvSeqRoStaticMem at hRo0
  have hNmEq :
      (declPtr = 0x4400#64 ∧ nm0 = 0x4800#64) ∨ (declPtr = 0x4500#64 ∧ nm0 = 0x4900#64) := by
    rcases hLV with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · have e1 : v0 = 0x4440#64 := cell64_val_eq hm1 (by framecalc using hRo0); subst e1
      have e2 : cv0 = 0x4480#64 := cell64_val_eq hm2 (by framecalc using hRo0); subst e2
      exact Or.inl ⟨rfl, cell64_val_eq hm3 (by framecalc using hRo0)⟩
    · have e1 : v0 = 0x4540#64 := cell64_val_eq hm1 (by framecalc using hRo0); subst e1
      have e2 : cv0 = 0x4580#64 := cell64_val_eq hm2 (by framecalc using hRo0); subst e2
      exact Or.inr ⟨rfl, cell64_val_eq hm3 (by framecalc using hRo0)⟩
  by_cases hnm : nm0 = 0#64
  · rw [ite_eq_left hnm] at h2 ⊢; exact hNe0 (by decide) m h2
  rw [ite_eq_right hnm] at h2 ⊢
  rcases h2 with ⟨qnm, es, cap, len', tombs, qi, tl, ver', upEnv, upGen, slots, R2, hUp, hmEnv, h3⟩
  have hmE : (lkEnvFullMem 0x3000#64 es cap len' tombs qi tl ver' upEnv upGen ⋆
      ((if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R2)) m := by
    framecalc using hmEnv
  obtain ⟨Rf0, hmF⟩ : ∃ Rf0, (lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64
      upGen0 ⋆ Rf0) m := ⟨_, by framecalc using hmf0⟩
  unfold lkEnvFullMem lkEnvStructMem at hmE hmF
  have rflEs : es = 0x3100#64 :=
    cell64_val_eq (m := m) (a := 0x3000#64) (by framecalc using hmE) (by framecalc using hmF)
  have rflCap : cap = 4#64 :=
    cell64_val_eq (m := m) (a := 0x3000#64 + 8#64) (by framecalc using hmE) (by framecalc using hmF)
  have rflLen : len' = len := cell64_val_eq (m := m) (a := 0x3000#64 + 16#64)
    (by framecalc using hmE) (by framecalc using hmF)
  have rflTmb : tombs = 0#64 := cell64_val_eq (m := m) (a := 0x3000#64 + 24#64)
    (by framecalc using hmE) (by framecalc using hmF)
  have rflQi : qi = qi0 :=
    nv_cell32_eq (m := m) (a := 0x3000#64 + 32#64) (by framecalc using hmE) (by framecalc using hmF)
  have rflTl : tl = tl0 :=
    nv_cell32_eq (m := m) (a := 0x3000#64 + 36#64) (by framecalc using hmE) (by framecalc using hmF)
  have rflVer : ver' = ver := cell64_val_eq (m := m) (a := 0x3000#64 + 40#64)
    (by framecalc using hmE) (by framecalc using hmF)
  have rflUp : upEnv = 0#64 := cell64_val_eq (m := m) (a := 0x3000#64 + 48#64)
    (by framecalc using hmE) (by framecalc using hmF)
  have rflUg : upGen = upGen0 := cell64_val_eq (m := m) (a := 0x3000#64 + 56#64)
    (by framecalc using hmE) (by framecalc using hmF)
  subst es cap len' tombs qi tl ver' upEnv upGen
  rw [ite_eq_left (by decide : (4#64 : BitVec 64) ≠ 0#64 ∧ (0x3100#64 : BitVec 64) ≠ 0#64)] at hmEnv
  have hmEnvS : ((lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 ⋆
      lkEnvSlots 0x3100#64 slots) ⋆ R2) m := by framecalc using hmEnv
  have hNoReh : ((4#64 : BitVec 64) * 3#64).ult ((len + 0#64 + 1#64) * 4#64) = false := by
    rcases hLV with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hAfter : ∀ (hLenS : slots.length = 4)
      (hA : lkEnvInsertAfterLocalSpec 0x1000#64 0x3000#64 declPtr nm0 qnm.hash 0#32
        0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 slots R2 m Q),
      ∃ mR2 : Mem 64, R2 mR2 ∧
        ((lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 ⋆
          lkEnvSlots 0x3100#64 slots) ⋆ Eq mR2) m ∧
        lkEnvInsertAfterLocalSpec 0x1000#64 0x3000#64 declPtr nm0 qnm.hash 0#32
          0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 slots (Eq mR2) m
          (fun (rc, ()) m' => Q (rc, ()) m' ∧
            (rc = 0#32 →
              ∃ lk', nvSeqDen.denEnv m' 0x3000#64 lk' ∧ lkenv.addConst ci = some lk')) := by
    intro hLenS hA
    have rflSlots : slots = slots0 := nv_slots_eq_of_mem (m := m) (hLenS.trans hLenS0.symm)
      (by framecalc using hmEnv) (by framecalc using hmf0)
    subst rflSlots
    obtain ⟨mF0, mR2, huR2, hdR2, hF0, hR2⟩ := sep_iff.mp hmEnvS
    have hmTight : ((lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 ⋆
        lkEnvSlots 0x3100#64 slots) ⋆ Eq mR2) m := sep_iff.mpr ⟨mF0, mR2, huR2, hdR2, hF0, rfl⟩
    have hmR2 : (cell (t := i32) (0x7000#64 + 48#64) errB ⋆ nvSeqRoStaticMem ⋆ R0) mR2 :=
      sep_sing_cancel_eq nv_envFull_slots_sing (by framecalc using hmf0) hmTight
    refine ⟨mR2, hR2, hmTight, ?_⟩
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec] at hA ⊢
    rw [ite_eq_right (by decide : ¬ (0#32 = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64)),
        ite_eq_right (by decide : ¬ (4#64 : BitVec 64) = 0#64),
        ite_eq_right (by rw [hNoReh]; decide)] at hA ⊢
    dsimp only [lkEnvInsertSlotWrap, lkEnvInsertPhase2Spec] at hA ⊢
    rw [ite_eq_left rfl] at hA ⊢
    rcases hA with ⟨h1', h2', h3', h4', _, hbr'⟩
    refine ⟨h1', h2', h3', h4', by framecalc using hmTight, ?_⟩
    cases hIns : lkEnvFindInsertSlot slots (4#64 - 1#64) (qnm.hash &&& (4#64 - 1#64)) 4#64 4#64
        (4#64 : BitVec 64).toNat with
    | none => rw [hIns] at hbr'; exact hNe0 (by decide) m hbr'
    | some p =>
      rw [hIns] at hbr'; rcases p with ⟨dst, reused⟩
      have hReF : reused = false := nv_findInsert_not_reused hNoT0 _ _ hIns; subst hReF
      dsimp only at hbr' ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hbr' ⊢
      intro m0 hm0
      have hm0R2 : (lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 ⋆
          lkEnvSlots 0x3100#64 slots ⋆ R2) m0 := by
        obtain ⟨mA, _, hu, hd, hA', rfl⟩ := sep_iff.mp hm0
        exact sep_iff.mpr ⟨mA, mR2, hu, hd, hA', hR2⟩
      obtain ⟨RoM0, hRoM0⟩ : ∃ RoM0, (nvSeqRoStaticMem ⋆ RoM0) m0 := by
        obtain ⟨mA, _, hu, hd, hA', rfl⟩ := sep_iff.mp hm0
        have h0 := sep_iff.mpr ⟨mA, mR2, hu, hd, hA', hmR2⟩
        exact ⟨_, by framecalc using h0⟩
      unfold nvSeqRoStaticMem at hRoM0
      have hInc1 : lkIncSpec (nm0, ()) m0
          (fun () m1 => lkIncSpec (declPtr, ()) m1
            (fun () m2 =>
              ∃ R2' : Mem 64 → Prop,
                (lkEnvFullMem 0x3000#64 0x3100#64 4#64 len 0#64 qi0 tl0 ver 0#64 upGen0 ⋆
                 lkEnvSlots 0x3100#64 slots ⋆ R2') m2 ∧
                ∀ m3,
                  (lkEnvFullMem 0x3000#64 0x3100#64 4#64 (len + 1#64) 0#64 qi0 tl0 (ver + 1#64)
                    0#64 upGen0 ⋆
                   lkEnvSlots 0x3100#64 (slots.set dst.toNat ⟨nm0, qnm.hash, declPtr, 1#64⟩) ⋆
                    R2') m3 →
                  Q (0#32, ()) m3)
            (fun _ _ _ _ => False) ∧ m1 = m0)
          (fun _ _ _ _ => False) := by
        rcases hNmEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · obtain ⟨Rh, hRh⟩ : ∃ Rh,
              (LeanObjHdr.bytesRep.atPtr 0x4800#64 ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆ Rh) m0 :=
            ⟨_, by framecalc using hRoM0⟩
          exact nv_inc_persistent_elim (by decide) (by decide) rfl hRh (hbr' m0 hm0R2)
        · obtain ⟨Rh, hRh⟩ : ∃ Rh,
              (LeanObjHdr.bytesRep.atPtr 0x4900#64 ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆ Rh) m0 :=
            ⟨_, by framecalc using hRoM0⟩
          exact nv_inc_persistent_elim (by decide) (by decide) rfl hRh (hbr' m0 hm0R2)
      refine lkIncSpec_mono _ _ _ _ _ _ hInc1 fun () m1 ⟨hInc2Raw, hm1Eq⟩ => ?_
      subst m1
      have hDeclH : ∃ hdr Rh, hdr.rc = 0#32 ∧ (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m0 := by
        rcases hNmEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨⟨0#32, 16#16, 1#8, 1#8⟩, _, rfl, by framecalc using hRoM0⟩
        · exact ⟨⟨0#32, 16#16, 1#8, 2#8⟩, _, rfl, by framecalc using hRoM0⟩
      obtain ⟨hdrD, RhD, hrcD, hRhD⟩ := hDeclH
      refine lkIncSpec_mono _ _ _ _ _ _ (nv_inc_persistent_elim hCiNe.1 hCiNe.2 hrcD hRhD hInc2Raw)
        fun () m2 ⟨⟨R2', hm2', hk2⟩, hm2Eq⟩ => ?_
      subst m2
      have hR2'mR2 : R2' mR2 := sep_sing_cancel_eq nv_envFull_slots_sing
        (by framecalc using hm2') hm0
      refine ⟨Eq mR2, by framecalc using hm0, fun m3 hm3 => ?_⟩
      obtain ⟨mA3, _, hu3, hd3, hA3, rfl⟩ := sep_iff.mp hm3
      have hm3R2 : (lkEnvFullMem 0x3000#64 0x3100#64 4#64 (len + 1#64) 0#64 qi0 tl0 (ver + 1#64)
          0#64 upGen0 ⋆ lkEnvSlots 0x3100#64 (slots.set dst.toNat ⟨nm0, qnm.hash, declPtr, 1#64⟩) ⋆
          R2') m3 := sep_iff.mpr ⟨mA3, mR2, hu3, hd3, hA3, hR2'mR2⟩
      refine ⟨hk2 m3 hm3R2, fun _ => ⟨lkenv', ?_, hAddPure⟩⟩
      have hNoT' : ∀ s ∈ slots.set dst.toNat ⟨nm0, qnm.hash, declPtr, 1#64⟩,
          (s.state &&& 3#64) ≠ 2#64 :=
        nv_list_set_all (by dsimp only; decide) hNoT0
      have hFr3 : nvSeqEnvFrame (len + 1#64) (ver + 1#64) m3 :=
        ⟨errB, qi0, tl0, upGen0, slots.set dst.toNat ⟨nm0, qnm.hash, declPtr, 1#64⟩, R0,
          by simpa [List.length_set] using hLenS, hNoT',
          by have h0 := sep_iff.mpr ⟨mA3, mR2, hu3, hd3, hA3, hmR2⟩; framecalc using h0⟩
      rcases hLV with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hFr3⟩))))⟩
      · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hFr3⟩))))⟩
  rw [ite_eq_left (by decide : (4#64 : BitVec 64) ≠ 0#64 ∧ (0x3100#64 : BitVec 64) ≠ 0#64)] at h3
  rcases h3 with ⟨kns, hc1, hc2, hc3, hMeta, hFind⟩
  cases hf : lkEnvFindSlot slots kns qnm.hash qnm (4#64 - 1#64) (qnm.hash &&& (4#64 - 1#64))
      (4#64 : BitVec 64).toNat with
  | some j =>
    rw [hf] at hFind
    refine ⟨qnm, 0x3100#64, 4#64, len, 0#64, qi0, tl0, ver, 0#64, upGen0, slots, R2, hUp,
      by rw [ite_eq_left (by decide : (4#64 : BitVec 64) ≠ 0#64 ∧ (0x3100#64 : BitVec 64) ≠ 0#64)]
         exact hmEnv, ?_⟩
    rw [ite_eq_left (by decide : (4#64 : BitVec 64) ≠ 0#64 ∧ (0x3100#64 : BitVec 64) ≠ 0#64)]
    refine ⟨kns, hc1, hc2, hc3, hMeta, ?_⟩; rw [hf]; exact hNe0 (by decide) m hFind
  | none =>
    rw [hf] at hFind
    obtain ⟨mR2, _, hmTight, hAfter'⟩ := hAfter hc3 hFind
    refine ⟨qnm, 0x3100#64, 4#64, len, 0#64, qi0, tl0, ver, 0#64, upGen0, slots, Eq mR2, hUp,
      by rw [ite_eq_left (by decide : (4#64 : BitVec 64) ≠ 0#64 ∧ (0x3100#64 : BitVec 64) ≠ 0#64)]
         framecalc using hmTight, ?_⟩
    rw [ite_eq_left (by decide : (4#64 : BitVec 64) ≠ 0#64 ∧ (0x3100#64 : BitVec 64) ≠ 0#64)]
    refine ⟨kns, hc1, hc2, hc3, hMeta, ?_⟩; rw [hf]; exact hAfter'
private theorem nv_ind_psi_advance {ver declPtr : BitVec 64} {lkenv lkenv' : LkEnv}
    {mw : Mem 64} {Q : Post [i32]}
    (hCase : (declPtr = 0x4100#64 ∧ ver = 0#64 ∧ lkenv = {} ∧ lkenv' = nvLkEnv1) ∨
             (declPtr = 0x4200#64 ∧ ver = 1#64 ∧ lkenv = nvLkEnv1 ∧ lkenv' = nvLkEnv2) ∨
             (declPtr = 0x4300#64 ∧ ver = 2#64 ∧ lkenv = nvLkEnv2 ∧ lkenv' = nvLkEnv3))
    (hEnv : nvSeqDen.denEnv mw 0x3000#64 lkenv)
    (hCall : nvSeqPsi RoState.empty 0xA020#64 [i64, i64, i64, i64, i64, i64] [i32]
      (0x8000#64, 0x1000#64, 0x2000#64, 0x3000#64, declPtr, 0x7000#64 + 48#64, ()) mw Q
      (fun _ _ _ _ => False)) :
    nvSeqPsi RoState.empty 0xA020#64 [i64, i64, i64, i64, i64, i64] [i32]
      (0x8000#64, 0x1000#64, 0x2000#64, 0x3000#64, declPtr, 0x7000#64 + 48#64, ()) mw
      (fun (rc, ()) m1 => Q (rc, ()) m1 ∧ (rc = 0#32 → nvSeqDen.denEnv m1 0x3000#64 lkenv'))
      (fun _ _ _ _ => False) := by
  rcases hCall with ⟨_, _, _, h1, h2, h3, ver', Rf, hmV, hCase', hkV⟩ |
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> try (cases h0; done)
  have rflVer : ver' = ver := by
    rcases hCase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
    · rcases hCase' with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> first | rfl | cases h'
  subst ver'
  have hFr : nvSeqEnvFrame 0#64 ver mw := by
    rcases hCase with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;>
    · rcases hEnv with ⟨_, ⟨h, hf⟩ | ⟨h, hf⟩ | ⟨h, hf⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;>
        first
        | exact hf
        | (exfalso; have hl := congrArg (fun e : LkEnv => e.constants.length) h
           simp [nvLkEnv5, nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1] at hl)
  obtain ⟨errB, qi0, tl0, upGen0, slots0, R0, hLenS0, hNoT0, hmf0⟩ := hFr
  obtain ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp hmV
  have hmT : ((cell64 (0x3000#64 + 40#64) ver ⋆ cell64 (0x3000#64 + 48#64) 0#64) ⋆ Eq mR) mw :=
    sep_iff.mpr ⟨mP, mR, hu, hd, hP, rfl⟩
  have hmRest : (cell (t := i32) (0x7000#64 + 48#64) errB ⋆ nvSeqRoStaticMem ⋆
      lkEnvStructMem 0x3000#64 0x3100#64 4#64 0#64 0#64 qi0 tl0 ⋆
      cell64 (0x3000#64 + 56#64) upGen0 ⋆ lkEnvSlots 0x3100#64 slots0 ⋆ R0) mR :=
    sep_sing_cancel_eq (sep_cell64_pair_sing _ _ _ _)
      (by unfold lkEnvFullMem at hmf0; framecalc using hmf0) hmT
  refine Or.inl ⟨rfl, rfl, rfl, h1, h2, h3, ver, Eq mR, hmT, hCase', fun m1 hm1 => ?_⟩
  obtain ⟨mP', _, hu', hd', hP', rfl⟩ := sep_iff.mp hm1
  have hm1R : (cell64 (0x3000#64 + 40#64) (ver + 1#64) ⋆ cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m1 :=
    sep_iff.mpr ⟨mP', mR, hu', hd', hP', hR⟩
  refine ⟨hkV m1 hm1R, fun _ => ?_⟩
  have hFr1 : nvSeqEnvFrame 0#64 (ver + 1#64) m1 :=
    ⟨errB, qi0, tl0, upGen0, slots0, R0, hLenS0, hNoT0, by
      have h0 := sep_iff.mpr ⟨mP', mR, hu', hd', hP', hmRest⟩
      unfold lkEnvFullMem; framecalc using h0⟩
  rcases hCase with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
  · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hFr1⟩)⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hFr1⟩))⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hFr1⟩)))⟩
private theorem nv_ind_payload_u {ver declPtr : BitVec 64} {env : CicEnv} {lkenv lkenv' : LkEnv}
    {it : LkInductiveType} {vd : VInductDecl} {m : Mem 64}
    (hCase : (declPtr = 0x4100#64 ∧ ver = 0#64 ∧ lkenv = {} ∧ lkenv' = nvLkEnv1) ∨
             (declPtr = 0x4200#64 ∧ ver = 1#64 ∧ lkenv = nvLkEnv1 ∧ lkenv' = nvLkEnv2) ∨
             (declPtr = 0x4300#64 ∧ ver = 2#64 ∧ lkenv = nvLkEnv2 ∧ lkenv' = nvLkEnv3))
    (hEnv : nvSeqDen.denEnv m 0x3000#64 lkenv)
    (hAdd : AddInduct lkenv env [] 0 [it] false lkenv' (vd.addInduct env))
    (hDom : AddInductDomainClosed lkenv lkenv' [it])
    (hVd : LeanQbe.T.Examples.LeanKernel.Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env))
    (hHooks : RespectsStdHooks (.induct vd)) :
    AddDeclPayloadU false nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs env lkenv
      0x1000#64 0x2000#64 0x3000#64 declPtr 0x7000#64 (.inductDecl [] 0 [it] false) m := by
  obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
  refine ⟨by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide,
    fun hdr R hm => by
      obtain ⟨Rh, hH⟩ :
          ∃ Rh, (LeanObjHdr.bytesRep.atPtr declPtr ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆ Rh) m := by
        rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, by framecalc using hRo⟩
      rw [nv_hdr_eq_of_mem hm hH],
    fun indFn Ri hmi => by
      dsimp only [nvSeqAddrs]; exact cell64_val_eq hmi (by framecalc using hRo),
    fun tcCtx _ _ hm1 => by
      dsimp only [nvSeqAddrs]
      exact cell64_val_eq (m := m) (by framecalc using hm1) (by framecalc using hRo),
    fun _ _ _ hm1 hm2 => (nv_err_zero_stable hEnv hm1 hm2).1,
    fun hEnvW _ hCall => nvSeqPsi_mono RoState.empty _ _ _ _ _ _ _
      (nv_ind_psi_advance hCase hEnvW hCall) fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hD1⟩ =>
        ⟨hq, fun hrc _ => Or.inl ⟨lkenv', vd, hD1 hrc, hAdd, hDom, hVd, hHooks⟩⟩⟩
private theorem nv_ind_payload_b {bud : VBudget} {ver declPtr : BitVec 64} {env : CicEnv}
    {lkenv lkenv' : LkEnv} {it : LkInductiveType} {vd : VInductDecl} {m : Mem 64}
    (hCase : (declPtr = 0x4100#64 ∧ ver = 0#64 ∧ lkenv = {} ∧ lkenv' = nvLkEnv1) ∨
             (declPtr = 0x4200#64 ∧ ver = 1#64 ∧ lkenv = nvLkEnv1 ∧ lkenv' = nvLkEnv2) ∨
             (declPtr = 0x4300#64 ∧ ver = 2#64 ∧ lkenv = nvLkEnv2 ∧ lkenv' = nvLkEnv3))
    (hEnv : nvSeqDen.denEnv m 0x3000#64 lkenv)
    (hAdd : AddInduct lkenv env [] 0 [it] false lkenv' (vd.addInduct env))
    (hDom : AddInductDomainClosed lkenv lkenv' [it])
    (hWfb : InductWFB (fun k => k ≤ 8) bud env vd (fun _ => True))
    (hHooks : RespectsStdHooks (.induct vd)) :
    AddDeclPayloadB false bud nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs env lkenv
      0x1000#64 0x2000#64 0x3000#64 declPtr 0x7000#64 (.inductDecl [] 0 [it] false) m := by
  obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
  refine ⟨by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide,
    fun hdr R hm => by
      obtain ⟨Rh, hH⟩ :
          ∃ Rh, (LeanObjHdr.bytesRep.atPtr declPtr ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆ Rh) m := by
        rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, by framecalc using hRo⟩
      rw [nv_hdr_eq_of_mem hm hH],
    fun indFn Ri hmi => by
      dsimp only [nvSeqAddrs]; exact cell64_val_eq hmi (by framecalc using hRo),
    fun tcCtx _ _ hm1 => by
      dsimp only [nvSeqAddrs]
      exact cell64_val_eq (m := m) (by framecalc using hm1) (by framecalc using hRo),
    fun _ _ _ hm1 hm2 => (nv_err_zero_stable hEnv hm1 hm2).1,
    fun hEnvW _ hCall => nvSeqPsi_mono RoState.empty _ _ _ _ _ _ _
      (nv_ind_psi_advance hCase hEnvW hCall) fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hD1⟩ =>
        ⟨hq, fun hrc _ => Or.inl ⟨lkenv', vd, fun _ => True, hD1 hrc, hAdd, hDom, hWfb, hHooks⟩⟩⟩
private theorem nv_defn_payload_u {env : CicEnv} {m : Mem 64}
    (hEnv : nvSeqDen.denEnv m 0x3000#64 nvLkEnv3)
    (hAdd4 : nvLkEnv3.addConst (.defnInfo nvLkIdBoolDefn) = some nvLkEnv4) :
    AddDeclPayloadU false nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs env nvLkEnv3
      0x1000#64 0x2000#64 0x3000#64 0x4400#64 0x7000#64 nvDecl4 m := by
  obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
  refine ⟨by decide, fun hdr R hm => by
      rw [nv_hdr_eq_of_mem hm (show (LeanObjHdr.bytesRep.atPtr 0x4400#64
        ⟨0#32, 16#16, 1#8, 1#8⟩ ⋆ _) m by framecalc using hRo)],
    fun v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf => by
      have e1 : v = 0x4440#64 := cell64_val_eq hmv (by framecalc using hRo); subst e1
      simp only [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
        BitVec.add_zero] at hmcv
      have e2 : cv = 0x4480#64 := cell64_val_eq hmcv (by framecalc using hRo); subst e2
      have e3 : val = 0x44C0#64 := cell64_val_eq hmval (by framecalc using hRo); subst e3
      have e4 : saf = 1#8 := nv_cell8_eq hmsaf (by framecalc using hRo); subst e4
      exact ⟨fun _ => rfl, fun m' hEnv' => by
          obtain ⟨Ro', hRo'⟩ := nv_roStatic_of_denEnv hEnv'; unfold nvSeqRoStaticMem at hRo'
          exact Or.inr (Or.inl ⟨rfl, rfl, _, by framecalc using hRo'⟩),
        nv_cval_faithful (Or.inl ⟨rfl, rfl, rfl⟩)⟩,
    nv_addConst_faithful (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hAdd4, nv_cleanUpd_faithful⟩
private theorem nv_thm_payload_u {env : CicEnv} {m : Mem 64}
    (hEnv : nvSeqDen.denEnv m 0x3000#64 nvLkEnv4)
    (hAdd5 : nvLkEnv4.addConst (.thmInfo nvLkTrueOkThm) = some nvLkEnv5) :
    AddDeclPayloadU false nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs env nvLkEnv4
      0x1000#64 0x2000#64 0x3000#64 0x4500#64 0x7000#64 nvDecl5 m := by
  obtain ⟨Ro, hRo⟩ := nv_roStatic_of_denEnv hEnv; unfold nvSeqRoStaticMem at hRo
  refine ⟨by decide, fun hdr R hm => by
      rw [nv_hdr_eq_of_mem hm (show (LeanObjHdr.bytesRep.atPtr 0x4500#64
        ⟨0#32, 16#16, 1#8, 2#8⟩ ⋆ _) m by framecalc using hRo)],
    fun v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval => by
      have e1 : v = 0x4540#64 := cell64_val_eq hmv (by framecalc using hRo); subst e1
      simp only [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
        BitVec.add_zero] at hmcv
      have e2 : cv = 0x4580#64 := cell64_val_eq hmcv (by framecalc using hRo); subst e2
      have e3 : ty = 0x45E0#64 := cell64_val_eq hmty (by framecalc using hRo); subst e3
      have e4 : val = 0x45C0#64 := cell64_val_eq hmval (by framecalc using hRo); subst e4
      exact ⟨fun m' hEnv' => by
          obtain ⟨Ro', hRo'⟩ := nv_roStatic_of_denEnv hEnv'; unfold nvSeqRoStaticMem at hRo'
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, _, by framecalc using hRo'⟩)),
        fun m' hEnv' => by
          obtain ⟨Ro', hRo'⟩ := nv_roStatic_of_denEnv hEnv'; unfold nvSeqRoStaticMem at hRo'
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, _, by framecalc using hRo'⟩)),
        nv_cval_faithful (Or.inr ⟨rfl, rfl, rfl⟩)⟩,
    nv_addConst_faithful (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hAdd5, nv_cleanUpd_faithful⟩
private theorem nv_idBool_hooks :
    ∀ ty' val',
      RespectsStdHooks (.defn (lkNameToVName nvLkIdBoolDefn.toConstantVal.name) 0 ty' val') :=
  fun _ _ => hooks_of_nonstd_root (fun _ hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem nv_trueOk_hooks :
    ∀ ty' val',
      RespectsStdHooks (.thm (lkNameToVName nvLkTrueOkThm.toConstantVal.name) 0 ty' val') :=
  fun _ _ => hooks_of_nonstd_root (fun _ hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Concrete Finite-`Mem 64` 5-Declaration Sequence Witness (Bounded `Sort 0..8`, `0` extra hyps
beyond `std3`)**: instantiates `lk_env_add_decl_seq_cic_sound_bounded` on `False`, `True`, `Bool`,
`def idBool`, `thm true_ok : True := True.intro` from empty `LkEnv`/`CicEnv.empty`, proving
`WFStd3B (≤ 8)`, `TrEnv'`, and `¬ ∃ p, HasTypeB ... (.const stdFalseName [])`!
- Steps 1–3 (`False`, `True`, `Bool`) exercise the `addIndFn` callback spec in `Ψ` (modular
  inductive staging boundary).
- Steps 4–5 (`idBool`, `true_ok`) execute compiled `lean__add_{defn,thm}`,
  `lean__check_constant_val`, `lk_check_name`, `lean__check_val_has_type`, and `lk_env_add_const`,
  genuinely deriving all typing/defeq/prop obligations through
  `lkLeanCheckConstantValSpec_cic_sound_bounded` + `lkLeanCheckValHasTypeSpec_cic_sound_bounded` +
  `nvSeq_tcSound_step` (ZERO out-of-band typing bypasses!). -/
theorem nv_seq_5decl_cic_sound_bounded :
    ∃ m0 : Mem 64,
      lkAddDeclSeqWpRoInd RoState.empty
        (lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty) (nvSeqPsi RoState.empty)
        0x1000#64 0x2000#64 0x3000#64 0x7000#64
        (fun _ (rc, ()) _ => rc = 0#32)
        (fun mEnd =>
          ∃ (bud' : VBudget) (env' : CicEnv),
            nvSeqDen.denEnv mEnd 0x3000#64 nvLkEnv5 ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧ TrEnv' nvLkEnv5 env' ∧
            env'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
            ¬ ∃ p, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] p
              (.const stdFalseName []))
        (nv5Decls.map Prod.fst) m0 := by
  obtain ⟨m0, R, hMem0⟩ := nv_build_mem0
  have hcs : CodeSpec.Conforms RoState.empty
      (lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty) (nvSeqPsi RoState.empty) :=
    fun _ _ hp => nomatch hp
  have hDen0 : nvSeqDen.denEnv m0 0x3000#64 {} :=
    (nv_denEnv_of_state hMem0 rfl nv_slots0_no_tomb).1 ⟨rfl, rfl⟩
  have hPre : LkAddDeclSeqPreB nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs
      0x1000#64 0x2000#64 0x3000#64 0x7000#64
      (fun _ (rc, ()) _ => rc = 0#32)
      (fun mEnd => ∃ slots5, (nvSeqStateMem 2#64 5#64 slots5 ⋆ R) mEnd)
      nv5Decls VBudget.empty {} cicEmpty m0 := by
    refine ⟨rfl, ⟨nvSeq_tcSound_step trEnv'_empty, nv_ind_payload_b (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      hDen0 nv_addInduct_step1.1 nv_addInduct_step1.2 nv_false_wfb nv_false_hooks⟩, ?_⟩
    refine nv_ind_add_decl_step hMem0 (Or.inl ⟨rfl, rfl⟩) fun m1 hm1 =>
      ⟨rfl, fun _ bud1 lk1 env1 hD1 ho1 => ?_⟩
    rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide] at hm1
    have rflLk1 := (nvDenEnv_ver_eq hD1
      (by unfold nvSeqStateMem lkEnvFullMem at hm1; framecalc using hm1)).2.1 rfl
    subst rflLk1
    refine ⟨rfl, ⟨nvSeq_tcSound_step ho1.2.1, nv_ind_payload_b
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hD1 (nv_addInduct_step2 ho1.2.2.1).1
      (nv_addInduct_step2 ho1.2.2.1).2 (nv_true_wfb ho1.2.2.1) nv_true_hooks⟩, ?_⟩
    refine nv_ind_add_decl_step hm1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun m2 hm2 =>
      ⟨rfl, fun _ bud2 lk2 env2 hD2 ho2 => ?_⟩
    rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at hm2
    have rflLk2 := (nvDenEnv_ver_eq hD2
      (by unfold nvSeqStateMem lkEnvFullMem at hm2; framecalc using hm2)).2.2.1 rfl
    subst rflLk2
    refine ⟨rfl, ⟨nvSeq_tcSound_step ho2.2.1, nv_ind_payload_b
      (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) hD2 (nv_addInduct_step3 ho2.2.2.1).1
      (nv_addInduct_step3 ho2.2.2.1).2 (nv_bool_wfb ho2.2.2.1) nv_bool_hooks⟩, ?_⟩
    refine nv_ind_add_decl_step hm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) fun m3 hm3 =>
      ⟨rfl, fun _ bud3 lk3 env3 hD3 ho3 => ?_⟩
    rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide] at hm3
    have rflLk3 := (nvDenEnv_ver_eq hD3
      (by unfold nvSeqStateMem lkEnvFullMem at hm3; framecalc using hm3)).2.2.2.1 rfl
    subst rflLk3
    refine ⟨⟨rfl, nv_idBool_hooks⟩, ⟨nvSeq_tcSound_step ho3.2.1,
      nv_defn_payload_u hD3 (nv_idBool_typing (bud := bud3) ho3.2.1).1⟩, ?_⟩
    refine nv_defn_add_decl_step hm3 fun m4 hm4 => ⟨rfl, fun _ bud4 lk4 env4 hD4 ho4 => ?_⟩
    have rflLk4 := (nvDenEnv_ver_eq hD4
      (by unfold nvSeqStateMem lkEnvFullMem at hm4; framecalc using hm4)).2.2.2.2.1 rfl
    subst rflLk4
    refine ⟨nv_trueOk_hooks, ⟨nvSeq_tcSound_step ho4.2.1,
      nv_thm_payload_u hD4 (nv_trueOk_typing (bud := bud4) ho4.2.1).1⟩, ?_⟩
    exact nv_thm_add_decl_step hm4 fun m5 slots5 hm5 => ⟨rfl, fun _ _ _ _ _ _ => ⟨slots5, hm5⟩⟩
  refine ⟨m0, lkAddDeclSeqWpRoInd_mono
    (fun mEnd ⟨⟨slots5, hm5⟩, bud', lk', env', hD5, hwfB5, htr5, _, _, hCons⟩ => ?_)
    (lk_env_add_decl_seq_cic_sound_bounded nvSeqPsi_mono hcs hDen0 hPre)⟩
  have rflLk5 := (nvDenEnv_ver_eq hD5
    (by unfold nvSeqStateMem lkEnvFullMem at hm5; framecalc using hm5)).2.2.2.2.2 rfl
  subst rflLk5; have hF5 := nv_find_false_of_tr5 htr5
  exact ⟨bud', env', hD5, hwfB5, htr5, hF5, hCons hF5⟩

/-- **Concrete Finite-`Mem 64` 5-Declaration Sequence Witness (Unbounded, parametric ONLY in
`H : OmegaInaccessible`, `<= std3`)**: instantiates `lk_env_add_decl_seq_cic_sound_unbounded` on
the same 5-declaration sequence from empty `LkEnv`/`CicEnv.empty`, genuinely driving `TcSoundOps`
through `lkLeanCheckConstantValSpec_cic_sound` + `TcSoundOps.is_prop_sound` +
`lkLeanCheckValHasTypeSpec_cic_sound` on Steps 4–5 and proving `WFStd3StdHooks`, `WFStd3`,
`TrEnvStd3`, and `¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])`! -/
theorem nv_seq_5decl_cic_sound_unbounded (H : OmegaInaccessible) :
    ∃ m0 : Mem 64,
      lkAddDeclSeqWpRoInd RoState.empty
        (lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty) (nvSeqPsi RoState.empty)
        0x1000#64 0x2000#64 0x3000#64 0x7000#64
        (fun _ (rc, ()) _ => rc = 0#32)
        (fun mEnd =>
          ∃ env' : CicEnv,
            nvSeqDen.denEnv mEnd 0x3000#64 nvLkEnv5 ∧
            WFStd3StdHooks env' ∧ env'.WFStd3 ∧ TrEnvStd3 nvLkEnv5 env' ∧
            env'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
            ¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName []))
        (nv5Decls.map Prod.fst) m0 := by
  obtain ⟨m0, R, hMem0⟩ := nv_build_mem0
  have hcs : CodeSpec.Conforms RoState.empty
      (lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty) (nvSeqPsi RoState.empty) :=
    fun _ _ hp => nomatch hp
  have hDen0 : nvSeqDen.denEnv m0 0x3000#64 {} :=
    (nv_denEnv_of_state hMem0 rfl nv_slots0_no_tomb).1 ⟨rfl, rfl⟩
  have hTcU : ∀ {env : CicEnv} {lkenv : LkEnv}, TrEnv' lkenv env →
      TcSoundOps nvSeqDen nvSeqAddrs (nvSeqPsi RoState.empty) env lkenv 0x3000#64 := fun htr =>
    let ⟨_, h⟩ := nvSeq_tcSound_step (bud := VBudget.empty) htr; h.toTcSoundOps
  have hPre : LkAddDeclSeqPreU nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs
      0x1000#64 0x2000#64 0x3000#64 0x7000#64
      (fun _ (rc, ()) _ => rc = 0#32)
      (fun mEnd => ∃ slots5, (nvSeqStateMem 2#64 5#64 slots5 ⋆ R) mEnd)
      nv5Decls {} cicEmpty m0 := by
    refine ⟨rfl, ⟨hTcU trEnv'_empty, nv_ind_payload_u (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      hDen0 nv_addInduct_step1.1 nv_addInduct_step1.2 (.induct nv_false_wf) nv_false_hooks⟩, ?_⟩
    refine nv_ind_add_decl_step hMem0 (Or.inl ⟨rfl, rfl⟩) fun m1 hm1 =>
      ⟨rfl, fun _ lk1 env1 hD1 ho1 => ?_⟩
    rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide] at hm1
    have rflLk1 := (nvDenEnv_ver_eq hD1
      (by unfold nvSeqStateMem lkEnvFullMem at hm1; framecalc using hm1)).2.1 rfl
    subst rflLk1
    refine ⟨rfl, ⟨hTcU ho1.2.2.1.toTrEnv', nv_ind_payload_u
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hD1 (nv_addInduct_step2 ho1.2.2.2.1).1
      (nv_addInduct_step2 ho1.2.2.2.1).2 (.induct (nv_true_wf ho1.2.2.2.1)) nv_true_hooks⟩, ?_⟩
    refine nv_ind_add_decl_step hm1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun m2 hm2 =>
      ⟨rfl, fun _ lk2 env2 hD2 ho2 => ?_⟩
    rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at hm2
    have rflLk2 := (nvDenEnv_ver_eq hD2
      (by unfold nvSeqStateMem lkEnvFullMem at hm2; framecalc using hm2)).2.2.1 rfl
    subst rflLk2
    refine ⟨rfl, ⟨hTcU ho2.2.2.1.toTrEnv', nv_ind_payload_u
      (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) hD2 (nv_addInduct_step3 ho2.2.2.2.1).1
      (nv_addInduct_step3 ho2.2.2.2.1).2 (.induct (nv_bool_wf ho2.2.2.2.1)) nv_bool_hooks⟩, ?_⟩
    refine nv_ind_add_decl_step hm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) fun m3 hm3 =>
      ⟨rfl, fun _ lk3 env3 hD3 ho3 => ?_⟩
    rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide] at hm3
    have rflLk3 := (nvDenEnv_ver_eq hD3
      (by unfold nvSeqStateMem lkEnvFullMem at hm3; framecalc using hm3)).2.2.2.1 rfl
    subst rflLk3
    refine ⟨⟨rfl, nv_idBool_hooks⟩, ⟨hTcU ho3.2.2.1.toTrEnv',
      nv_defn_payload_u hD3 (nv_idBool_typing (bud := VBudget.empty) ho3.2.2.1.toTrEnv').1⟩, ?_⟩
    refine nv_defn_add_decl_step hm3 fun m4 hm4 => ⟨rfl, fun _ lk4 env4 hD4 ho4 => ?_⟩
    have rflLk4 := (nvDenEnv_ver_eq hD4
      (by unfold nvSeqStateMem lkEnvFullMem at hm4; framecalc using hm4)).2.2.2.2.1 rfl
    subst rflLk4
    refine ⟨nv_trueOk_hooks, ⟨hTcU ho4.2.2.1.toTrEnv',
      nv_thm_payload_u hD4 (nv_trueOk_typing (bud := VBudget.empty) ho4.2.2.1.toTrEnv').1⟩, ?_⟩
    exact nv_thm_add_decl_step hm4 fun m5 slots5 hm5 => ⟨rfl, fun _ _ _ _ _ => ⟨slots5, hm5⟩⟩
  refine ⟨m0, lkAddDeclSeqWpRoInd_mono
    (fun mEnd ⟨⟨slots5, hm5⟩, lk', env', hD5, hsh5, hwf5, htr5, _, _, hCons⟩ => ?_)
    (lk_env_add_decl_seq_cic_sound_unbounded H nvSeqPsi_mono hcs hDen0 hPre)⟩
  have rflLk5 := (nvDenEnv_ver_eq hD5
    (by unfold nvSeqStateMem lkEnvFullMem at hm5; framecalc using hm5)).2.2.2.2.2 rfl
  subst rflLk5; have hF5 := nv_find_false_of_tr5 htr5.toTrEnv'
  exact ⟨env', hD5, hsh5, hwf5, htr5, hF5, hCons hF5⟩

/-! ## 7. `#assert_std3` Audit on All Concrete Non-Vacuity Witnesses -/
private theorem nv_seq_5decl_unbounded_std3_check : True := by
  let _ := @nv_seq_5decl_cic_sound_unbounded.{0}
  trivial

#assert_std3 test_full_mod_structure
#assert_std3 test_full_moduleOkRoInd
#assert_std3 nv_full_mod_add_decl_quot_idempotent
#assert_std3 nv_full_mod_add_decl_mutual_rejects_safe
#assert_std3 nv_seq_5decl_cic_sound_bounded
#assert_std3 nv_seq_5decl_unbounded_std3_check

#eval IO.println ("[Lk4fDeclIndCicTest] PASS: 609-fn lkAddDeclIndFullMod + " ++
  "AddDecl/Quot/Inductive/Nested CIC bridges + 5-decl non-vacuity witnesses (<= std3, 0 ISA)")

end LeanQbeTest.T.Lk4fDeclIndCicTest
