/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.Cert
import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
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
2. Structural checks on `600`-fn `lkAddDeclIndFullMod` (`100%` of `Inductive`/`Nested`/`Quot`/
   `AddDecl`, `checkAcyclicTrie = true`, `roOk = true`, `5` externs, `LkIndNestedAllExtOk`).
3. Concrete finite-`Mem 64` closed-module witnesses (`Γext := False`, `Ψ := False`, ZERO mocks!):
   `nv_full_mod_add_decl_quot_idempotent` (`rc = 0#32`) &
   `nv_full_mod_add_decl_mutual_rejects_safe` (`rc = 13#32`).
4. Concrete finite-`Mem 64` 5-declaration sequence from empty `LkEnv` / `Spec.VEnv.empty`
   (`False`, `True`, `Bool`, `def idBool`, `thm true_ok : True := True.intro`) directly
   instantiating BOTH `lk_env_add_decl_seq_cic_sound_bounded` (`0` extra hyps beyond `std3`!)
   AND `lk_env_add_decl_seq_cic_sound_unbounded` (parametric only in `OmegaInaccessible`), proving
   `WFStd3B (≤ 8)`, `WFStd3StdHooks`, `TrEnvStd3`, AND **`¬ HasType ... False`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fDeclIndCicTest

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open scoped LeanQbe.T.FC
private abbrev CicEnv := LeanQbe.T.Examples.LeanKernel.Spec.VEnv
private abbrev cicEmpty : CicEnv := LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty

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
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound
  let _ := @lkLeanCheckValHasTypeSpec_cic_sound_bounded
  let _ := @lkLeanAddMutualSpec_rejects_safe; let _ := @lk_env_add_decl_cic_sound_unbounded
  let _ := @lk_env_add_decl_cic_sound_bounded; let _ := @lk_env_add_decl_seq_cic_sound_unbounded.{0}
  let _ := @lk_env_add_decl_seq_cic_sound_bounded
  trivial

#assert_std3 test_exported_bridges_std3

/-! ## 3. Structural Module & Coverage Checks (`600`-Fn `lkAddDeclIndFullMod`) -/

theorem test_full_mod_structure :
    lkAddDeclIndFullMod.checkAcyclicTrie = true ∧
    lkAddDeclIndFullMod.fns.all (fun fn => fn.checkRoOk []) = true ∧
    lkAddDeclIndFullMod.fns.length = 600 ∧ lkAddDeclIndFullMod.externs.length = 5 ∧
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

/-! ## 4. Shared Helpers for Concrete `Mem 64` & `lkAddDeclIndFullEnv` Lifting -/
private theorem put64 {a : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ m', (cell64 a v ⋆ R) m' :=
  let ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h)
  ⟨_, (store_cell64 v h0).2⟩
private theorem put32 {a : BitVec 64} (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 4 ⋆ R) m) : ∃ m', (cell (t := i32) a v ⋆ R) m' :=
  let ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx) h)
  ⟨_, (store_cell (t := i32) v (by decide) h0).2⟩
private theorem put8 {a : BitVec 64} (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 1 ⋆ R) m) : ∃ m', (cell (t := i8) a v ⋆ R) m' :=
  let ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) h)
  ⟨_, (store_cell (t := i8) v (by decide) h0).2⟩
private theorem putHdr {a : BitVec 64} (hdr : LeanObjHdr) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ m', (LeanObjHdr.bytesRep.atPtr a hdr ⋆ R) m' :=
  let ⟨m', hm'⟩ := put64 hdr.toWord h; ⟨m', by rwa [LeanObjHdr.bytesRep_atPtr_eq_cell64]⟩
private theorem putBytes {a : BitVec 64} (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (region a bs.length ⋆ R) m) :
    ∃ m', (bytes a bs ⋆ R) m' := by
  induction bs generalizing a R m with
  | nil =>
    rw [List.length_nil, region_zero, eq_nil_At a] at h
    exact ⟨m, by simpa [bytes] using h⟩
  | cons b rest ih =>
    simp only [List.length_cons] at hfit h
    rw [show rest.length + 1 = 1 + rest.length by omega,
      region_split (a := a) (n1 := 1) (n2 := rest.length) (by omega)] at h
    obtain ⟨m1, hm1⟩ := put8 b.toBitVec
      (show (region a 1 ⋆ (region (a + 1#64) rest.length ⋆ R)) m by framecalc using h)
    obtain ⟨m2, hm2⟩ := ih (a := a + 1#64) (by omega)
      (show (region (a + 1#64) rest.length ⋆ (cell (t := i8) a b.toBitVec ⋆ R)) m1 by
        framecalc using hm1)
    refine ⟨m2, ?_⟩
    have hb1 : bytes a [b] = cell (t := i8) a b.toBitVec := by
      funext mf; unfold bytes cell; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
      have hto : ∀ n : Fin 256,
          Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofFin (w := 8) n)).toInt =
            [UInt8.ofBitVec (BitVec.ofFin (w := 8) n)] := by decide +kernel
      cases b with | ofBitVec bv => cases bv with | ofFin n =>
        exact (congrArg (fun l => l.At a = mf) (hto n)).symm
    have hsp : bytes a (b :: rest) = (bytes a [b] ⋆ bytes (a + 1#64) rest) := by
      simpa [bytes] using Mem.At_append_sep [b] rest a (by simp; omega)
    rw [hsp, hb1]; framecalc using hm2

/-! ## 5. Concrete Finite-`Mem 64` Closed-Module Witnesses (`Γext := False`, `Ψ := False`) -/

/-- **Concrete Finite-`Mem 64` Witness 1 (`lk_env_add_decl` on `quotDecl` idempotent path)**:
executes compiled `lk_env_add_decl.body` inside `600`-fn `lkAddDeclIndFullMod_moduleOkRoInd`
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
`check = 0`)**: executes compiled `lk_env_add_decl.body` inside `600`-fn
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

/-! ## 6. Concrete 5-Declaration Sequence from Empty `LkEnv` (`False`, `True`, `Bool`, `idBool`,
`true_ok`) Instantiating `lk_env_add_decl_seq_cic_sound_bounded` & `_unbounded` -/
-- Pure names, expressions, declarations, and environments for the 5-step sequence:
private def nvNmFalse : LkName := lkStrName1 "False"
private def nvNmFalseRec : LkName := vNameToLkName vNameFalse.mkRec
private def nvNmTrue : LkName := lkStrName1 "True"
private def nvNmTrueIntro : LkName := lkStrName2 "True" "intro"
private def nvNmTrueRec : LkName := vNameToLkName vNameTrue.mkRec
private def nvNmBool : LkName := lkStrName1 "Bool"
private def nvNmBoolFalse : LkName := lkStrName2 "Bool" "false"
private def nvNmBoolTrue : LkName := lkStrName2 "Bool" "true"
private def nvNmBoolRec : LkName := vNameToLkName vNameBool.mkRec
private def nvNmIdBool : LkName := lkStrName1 "idBool"
private def nvNmTrueOk : LkName := lkStrName1 "true_ok"
private def nvNmU : LkName := lkStrName1 "u"
private def nvNmM : LkName := lkStrName1 "m"
private def nvNmT : LkName := lkStrName1 "t"
private def nvNmB : LkName := lkStrName1 "b"
private def vNameIdBool : VName := VName.mkStr1 "idBool"
private def vNameTrueOk : VName := VName.mkStr1 "true_ok"
-- 1. `inductive False : Prop`
private def nvLkFalseType : LkInductiveType :=
  { name := nvNmFalse, type := .sort .zero, ctors := [], hasLargeElim := true }
private def nvLkFalseRecExpr : LkExpr :=
  .forallE nvNmM (.forallE nvNmT (.const nvNmFalse []) (.sort (.param nvNmU)) .default)
    (.forallE nvNmT (.const nvNmFalse []) (.app (.bvar 1) (.bvar 0)) .default) .implicit
private def nvLkFalseIndVal : LkInductiveVal :=
  { toConstantVal := ⟨nvNmFalse, [], .sort .zero⟩, numParams := 0, numIndices := 0
  , all := [nvNmFalse], ctors := [], numNested := 0, isRec := false, isUnsafe := false
  , hasLargeElim := true, isReflexive := false }
private def nvLkFalseRecVal : LkRecursorVal :=
  { toConstantVal := ⟨nvNmFalseRec, [nvNmU], nvLkFalseRecExpr⟩, all := [nvNmFalse]
  , numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0, rules := []
  , k := false, isUnsafe := false }
-- 2. `inductive True : Prop | intro`
private def nvLkTrueCtor : LkConstructor := { name := nvNmTrueIntro, type := .const nvNmTrue [] }
private def nvLkTrueType : LkInductiveType :=
  { name := nvNmTrue, type := .sort .zero, ctors := [nvLkTrueCtor], isK := true
  , hasLargeElim := true }
private def nvLkTrueRecExpr : LkExpr :=
  .forallE nvNmM (.forallE nvNmT (.const nvNmTrue []) (.sort (.param nvNmU)) .default)
    (.forallE nvNmT (.app (.bvar 0) (.const nvNmTrueIntro []))
      (.forallE nvNmT (.const nvNmTrue []) (.app (.bvar 2) (.bvar 0)) .default) .default) .implicit
private def nvLkTrueRecRhs : LkExpr :=
  .lam nvNmM (.forallE nvNmT (.const nvNmTrue []) (.sort (.param nvNmU)) .default)
    (.lam nvNmT (.app (.bvar 0) (.const nvNmTrueIntro [])) (.bvar 0) .default) .implicit
private def nvLkTrueIndVal : LkInductiveVal :=
  { toConstantVal := ⟨nvNmTrue, [], .sort .zero⟩, numParams := 0, numIndices := 0
  , all := [nvNmTrue], ctors := [nvNmTrueIntro], numNested := 0, isRec := false, isUnsafe := false
  , isK := true, hasLargeElim := true, isReflexive := false }
private def nvLkTrueCtorVal : LkConstructorVal :=
  { toConstantVal := ⟨nvNmTrueIntro, [], .const nvNmTrue []⟩, induct := nvNmTrue, cidx := 0
  , numParams := 0, numFields := 0, isUnsafe := false }
private def nvLkTrueRecVal : LkRecursorVal :=
  { toConstantVal := ⟨nvNmTrueRec, [nvNmU], nvLkTrueRecExpr⟩, all := [nvNmTrue]
  , numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1
  , rules := [⟨nvNmTrueIntro, 0, nvLkTrueRecRhs⟩], k := true, isUnsafe := false }
-- 3. `inductive Bool : Type | false | true`
private def nvLkBoolFalseCtor : LkConstructor :=
  { name := nvNmBoolFalse, type := .const nvNmBool [] }
private def nvLkBoolTrueCtor : LkConstructor :=
  { name := nvNmBoolTrue, type := .const nvNmBool [] }
private def nvLkBoolType : LkInductiveType :=
  { name := nvNmBool, type := .sort (.succ .zero), ctors := [nvLkBoolFalseCtor, nvLkBoolTrueCtor]
  , hasLargeElim := true }
private def nvLkBoolRecExpr : LkExpr :=
  .forallE nvNmM (.forallE nvNmT (.const nvNmBool []) (.sort (.param nvNmU)) .default)
    (.forallE nvNmT (.app (.bvar 0) (.const nvNmBoolFalse []))
      (.forallE nvNmT (.app (.bvar 1) (.const nvNmBoolTrue []))
        (.forallE nvNmT (.const nvNmBool []) (.app (.bvar 3) (.bvar 0)) .default) .default)
      .default) .implicit
private def nvLkBoolRuleRhs (bv : Nat) : LkExpr :=
  .lam nvNmM (.forallE nvNmT (.const nvNmBool []) (.sort (.param nvNmU)) .default)
    (.lam nvNmT (.app (.bvar 0) (.const nvNmBoolFalse []))
      (.lam nvNmT (.app (.bvar 1) (.const nvNmBoolTrue [])) (.bvar bv) .default) .default) .implicit
private def nvLkBoolIndVal : LkInductiveVal :=
  { toConstantVal := ⟨nvNmBool, [], .sort (.succ .zero)⟩, numParams := 0, numIndices := 0
  , all := [nvNmBool], ctors := [nvNmBoolFalse, nvNmBoolTrue], numNested := 0, isRec := false
  , isUnsafe := false, hasLargeElim := true, isReflexive := false }
private def nvLkBoolFalseVal : LkConstructorVal :=
  { toConstantVal := ⟨nvNmBoolFalse, [], .const nvNmBool []⟩, induct := nvNmBool, cidx := 0
  , numParams := 0, numFields := 0, isUnsafe := false }
private def nvLkBoolTrueVal : LkConstructorVal :=
  { toConstantVal := ⟨nvNmBoolTrue, [], .const nvNmBool []⟩, induct := nvNmBool, cidx := 1
  , numParams := 0, numFields := 0, isUnsafe := false }
private def nvLkBoolRecVal : LkRecursorVal :=
  { toConstantVal := ⟨nvNmBoolRec, [nvNmU], nvLkBoolRecExpr⟩, all := [nvNmBool]
  , numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
  , rules := [⟨nvNmBoolFalse, 0, nvLkBoolRuleRhs 1⟩, ⟨nvNmBoolTrue, 0, nvLkBoolRuleRhs 0⟩]
  , k := false, isUnsafe := false }
-- 4. `def idBool : Bool → Bool := fun (b : Bool) => b` & 5. `thm true_ok : True := True.intro`
private def nvLkIdBoolTy : LkExpr :=
  .forallE nvNmB (.const nvNmBool []) (.const nvNmBool []) .default
private def nvLkIdBoolValExpr : LkExpr := .lam nvNmB (.const nvNmBool []) (.bvar 0) .default
private def nvLkIdBoolDefn : LkDefinitionVal :=
  { toConstantVal := ⟨nvNmIdBool, [], nvLkIdBoolTy⟩, value := nvLkIdBoolValExpr
  , hints := .regularHint 1#32, safety := .safeDef, all := [nvNmIdBool] }
private def nvVIdBoolTy : VExpr := .forallE (.const vNameBool []) (.const vNameBool [])
private def nvVIdBoolVal : VExpr := .lam (.const vNameBool []) (.bvar 0)
private def nvLkTrueOkThm : LkTheoremVal :=
  { toConstantVal := ⟨nvNmTrueOk, [], .const nvNmTrue []⟩, value := .const nvNmTrueIntro []
  , all := [nvNmTrueOk] }
-- Concrete 5-step `LkEnv` chain from empty `{}`:
private def nvLkEnv1 : LkEnv :=
  { constants := [(nvNmFalse, .inductInfo nvLkFalseIndVal),
                  (nvNmFalseRec, .recInfo nvLkFalseRecVal)]
  , quotInit := false, trustLevel := 0 }
private def nvLkEnv2 : LkEnv :=
  { constants := (nvNmTrue, .inductInfo nvLkTrueIndVal) ::
      (nvNmTrueIntro, .ctorInfo nvLkTrueCtorVal) ::
      (nvNmTrueRec, .recInfo nvLkTrueRecVal) :: nvLkEnv1.constants
  , quotInit := false, trustLevel := 0 }
private def nvLkEnv3 : LkEnv :=
  { constants := (nvNmBool, .inductInfo nvLkBoolIndVal) ::
      (nvNmBoolFalse, .ctorInfo nvLkBoolFalseVal) ::
      (nvNmBoolTrue, .ctorInfo nvLkBoolTrueVal) ::
      (nvNmBoolRec, .recInfo nvLkBoolRecVal) :: nvLkEnv2.constants
  , quotInit := false, trustLevel := 0 }
private def nvLkEnv4 : LkEnv :=
  { constants := (nvNmIdBool, .defnInfo nvLkIdBoolDefn) :: nvLkEnv3.constants
  , quotInit := false, trustLevel := 0 }
private def nvLkEnv5 : LkEnv :=
  { constants := (nvNmTrueOk, .thmInfo nvLkTrueOkThm) :: nvLkEnv4.constants
  , quotInit := false, trustLevel := 0 }
private def nvDecl1 : LkDecl := .inductDecl [] 0 [nvLkFalseType] false
private def nvDecl2 : LkDecl := .inductDecl [] 0 [nvLkTrueType] false
private def nvDecl3 : LkDecl := .inductDecl [] 0 [nvLkBoolType] false
private def nvDecl4 : LkDecl := .defnDecl nvLkIdBoolDefn
private def nvDecl5 : LkDecl := .thmDecl nvLkTrueOkThm
private theorem idBool_utf8 : "idBool".toUTF8.toList = [105, 100, 66, 111, 111, 108] := by
  decide +kernel
private theorem trueOk_utf8 : "true_ok".toUTF8.toList = [116, 114, 117, 101, 95, 111, 107] := by
  decide +kernel
-- Root-disjointness & `RespectsStdHooks` helpers for our 5 concrete declarations:
private theorem root_ne {a b : VName} {sa sb : String}
    (ha : vNameRoot a = some sa.toUTF8.toList) (hb : vNameRoot b = some sb.toUTF8.toList)
    (hne : sa ≠ sb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with hs; exact hne (String.toUTF8_toList_inj hs)
private theorem lk_ne_root {a b : LkName} {sa sb : String}
    (ha : vNameRoot (lkNameToVName a) = some sa.toUTF8.toList)
    (hb : vNameRoot (lkNameToVName b) = some sb.toUTF8.toList) (hne : sa ≠ sb) :
    (a == b) = false :=
  beq_eq_false_iff_ne.mpr fun h => root_ne ha hb hne (congrArg lkNameToVName h)
private theorem root_of_mem_false {nm : VName} (h : nm ∈ vFalseDecl.allDeclaredNames) :
    vNameRoot nm = some "False".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
private theorem root_of_mem_true {nm : VName} (h : nm ∈ vTrueDecl.allDeclaredNames) :
    vNameRoot nm = some "True".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vTrueDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> rfl
private theorem root_of_mem_bool {nm : VName} (h : nm ∈ vBoolDecl.allDeclaredNames) :
    vNameRoot nm = some "Bool".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> rfl
private theorem hooks_of_nonstd_root {d : VDecl} {s : String}
    (hrt : ∀ nm ∈ declDeclaredNames d, vNameRoot nm = some s.toUTF8.toList)
    (h1 : s ≠ "Eq") (h2 : s ≠ "Iff") (h3 : s ≠ "Nonempty") (h4 : s ≠ "Quot") (h5 : s ≠ "False") :
    RespectsStdHooks d :=
  ⟨fun hm => False.elim (root_ne (hrt _ hm) rfl h1 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h2 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h3 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h4 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h4 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h5 rfl)⟩
private theorem nv_false_wf : vFalseDecl.WF cicEmpty := by
  refine ⟨by decide, trivial, ?_, fun _ _ => rfl, .nil, ?_, ?_, ?_, ?_,
    VInductDecl.synthClosed_of_bool (by decide)⟩
  · simp [VInductDecl.allDeclaredNames, vFalseDecl]
    exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
  · intro it hit; simp [vFalseDecl] at hit; subst hit; exact .nil
  · intro it hit _ hc; simp [vFalseDecl] at hit; subst hit; cases hc
  · exact ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun ⟨_, hc⟩ => nomatch hc⟩
private theorem nv_false_wfb : InductWFB (fun k => k ≤ 8) VBudget.empty cicEmpty vFalseDecl
    (fun _ => True) := by
  refine ⟨nv_false_wf, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  exact ⟨by simp [vFalseDecl, VLevel.eval], .nil,
    fun it hit => by simp [vFalseDecl] at hit; subst hit; exact .nil,
    fun it hit _ hc => by simp [vFalseDecl] at hit; subst hit; cases hc⟩
private theorem nv_false_hooks : RespectsStdHooks (.induct vFalseDecl) :=
  ⟨fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl), fun _ => rfl⟩
private theorem nv_true_wf {env : CicEnv} (hal : EnvFreshAligned nvLkEnv1 env) :
    vTrueDecl.WF env := by
  have hFr : ∀ nm ∈ vTrueDecl.allDeclaredNames, env.constants nm = none := by
    intro nm hnm
    have hF : ∀ s : LkName, vNameRoot (lkNameToVName s) = some "True".toUTF8.toList →
        nvLkEnv1.find? s = none := fun s hs => by
      simp [nvLkEnv1, LkEnv.find?, lk_ne_root (a := nvNmFalse) rfl hs (by decide),
        lk_ne_root (a := nvNmFalseRec) rfl hs (by decide)]
    simp [VInductDecl.allDeclaredNames, vTrueDecl] at hnm
    rcases hnm with rfl | rfl | rfl
    · exact hal nvNmTrue (hF nvNmTrue rfl)
    · exact hal nvNmTrueIntro (hF nvNmTrueIntro rfl)
    · exact hal nvNmTrueRec (hF nvNmTrueRec rfl)
  refine ⟨by decide, trivial, ?_, hFr, .nil, ?_, ?_, ?_, ?_,
    VInductDecl.synthClosed_of_bool (by decide)⟩
  · simp [VInductDecl.allDeclaredNames, vTrueDecl]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "True" "True" "intro",
            VName.mkStr1_ne_mkStr2 "True" "True" "rec"⟩,
           VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp [vTrueDecl] at hit; subst hit; exact .nil
  · intro it hit c hc; simp [vTrueDecl] at hit; subst hit; simp at hc; subst hc
    exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
  · exact ⟨fun _ => Or.inr (fun _ hi => nomatch hi), fun _ => rfl⟩
  · exact ⟨fun _ => ⟨VLevel.isZero_zero, rfl⟩, fun _ => rfl⟩
private theorem nv_true_wfb {bud : VBudget} {env : CicEnv} (hal : EnvFreshAligned nvLkEnv1 env) :
    InductWFB (fun k => k ≤ 8) bud env vTrueDecl (fun _ => True) := by
  refine ⟨nv_true_wf hal, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  exact ⟨by simp [vTrueDecl, VLevel.eval], .nil,
    fun it hit => by simp [vTrueDecl] at hit; subst hit; exact .nil,
    fun it hit c hc => by
      simp [vTrueDecl] at hit; subst hit; simp at hc; subst hc; exact ⟨.nil, .nil⟩⟩
private theorem nv_true_hooks : RespectsStdHooks (.induct vTrueDecl) :=
  hooks_of_nonstd_root (fun _ hm => root_of_mem_true hm)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem nv_bool_wf {env : CicEnv} (hal : EnvFreshAligned nvLkEnv2 env) :
    vBoolDecl.WF env := by
  have hFr : ∀ nm ∈ vBoolDecl.allDeclaredNames, env.constants nm = none := by
    intro nm hnm
    have hF : ∀ s : LkName, vNameRoot (lkNameToVName s) = some "Bool".toUTF8.toList →
        nvLkEnv2.find? s = none := fun s hs => by
      simp [nvLkEnv2, nvLkEnv1, LkEnv.find?, lk_ne_root (a := nvNmTrue) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueIntro) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueRec) rfl hs (by decide),
        lk_ne_root (a := nvNmFalse) rfl hs (by decide),
        lk_ne_root (a := nvNmFalseRec) rfl hs (by decide)]
    simp [VInductDecl.allDeclaredNames, vBoolDecl] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact hal nvNmBool (hF nvNmBool rfl)
    · exact hal nvNmBoolFalse (hF nvNmBoolFalse rfl)
    · exact hal nvNmBoolTrue (hF nvNmBoolTrue rfl)
    · exact hal nvNmBoolRec (hF nvNmBoolRec rfl)
  refine ⟨by decide, trivial, ?_, hFr, .nil, ?_, ?_, ?_, ?_,
    VInductDecl.synthClosed_of_bool (by decide)⟩
  · simp [VInductDecl.allDeclaredNames, vBoolDecl]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false",
            VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true",
            VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"⟩,
           ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
           VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp [vBoolDecl] at hit; subst hit; exact .nil
  · intro it hit c hc; simp [vBoolDecl] at hit; subst hit; simp at hc
    rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
  · exact ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_one), fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun ⟨hz, _⟩ => by have h0 := hz (fun _ => 0); cases h0⟩
private theorem nv_bool_wfb {bud : VBudget} {env : CicEnv} (hal : EnvFreshAligned nvLkEnv2 env) :
    InductWFB (fun k => k ≤ 8) bud env vBoolDecl (fun _ => True) := by
  refine ⟨nv_bool_wf hal, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  exact ⟨by simp [vBoolDecl, VLevel.eval], .nil,
    fun it hit => by simp [vBoolDecl] at hit; subst hit; exact .nil,
    fun it hit c hc => by
      simp [vBoolDecl] at hit; subst hit; simp at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩⟩
private theorem nv_bool_hooks : RespectsStdHooks (.induct vBoolDecl) :=
  hooks_of_nonstd_root (fun _ hm => root_of_mem_bool hm)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem nv_ht_const {env : CicEnv} {nm : VName} {ty : VExpr}
    (hf : env.constants nm = some ⟨0, ty⟩) (U : Nat) (Γ : List VExpr)
    (hI : ty.instL [] = ty := by rfl) : env.HasType U Γ (.const nm []) ty :=
  hI ▸ LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.constDF
    (ls1 := []) (ls2 := []) hf rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil
private theorem nv_sortU_ok : lkLevelToVLevel [nvNmU] (.param nvNmU) = some (.param 0) := by
  simp [lkLevelToVLevel, lkLookupParamIdx]
private theorem nv_addInduct_step1 :
    AddInduct {} cicEmpty [] 0 [nvLkFalseType] false nvLkEnv1 (vFalseDecl.addInduct cicEmpty) ∧
    AddInductDomainClosed {} nvLkEnv1 [nvLkFalseType] := by
  let env1 := vFalseDecl.addInduct cicEmpty
  have hTyF := nv_ht_const ((addInduct_const_lookup nv_false_wf).1 0 (by decide))
  have hadd : AddInduct {} cicEmpty [] 0 [nvLkFalseType] false nvLkEnv1 env1 := by
    refine ⟨rfl, List.nodup_nil, vFalseDecl, rfl, rfl, rfl, .induct nv_false_wf, rfl, rfl,
      (fun _ _ h => nomatch h), ?_⟩
    intro d lkIt vIt hlk hv; cases d with
    | succ _ => cases hlk
    | zero =>
      dsimp only [vFalseDecl] at hv
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
      have hne1 : nvNmFalse ≠ vNameToLkName vNameFalse.mkRec := fun h =>
        VName.mkStr1_ne_mkStr2 "False" "False" "rec" (congrArg lkNameToVName h)
      refine ⟨rfl, rfl,
        ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
        ⟨nvLkFalseIndVal, by simp [nvLkEnv1, nvLkFalseType, LkEnv.find?], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩,
        fun _ _ _ h1 _ => by simp [nvLkFalseType] at h1,
        ⟨nvLkFalseRecVal, by simp [nvLkEnv1, LkEnv.find?, nvNmFalseRec, hne1], rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, fun _ _ _ _ hR _ _ => by simp [nvLkFalseRecVal] at hR,
          ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
            .forallE (.forallE (.const rfl) (.sort nv_sortU_ok))
              (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))),
            ⟨_, .forallEDF
              (.forallEDF (hTyF 1 [])
                (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)))
              (.forallEDF (hTyF 1 _) (by
                have hM1 : env1.HasType 1
                    [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort (.param 0))]
                    (.bvar 1) (.forallE (.const vNameFalse []) (.sort (.param 0))) :=
                  .bvar (.succ .zero)
                exact .appDF hM1 (.bvar .zero)))⟩⟩⟩⟩
  refine ⟨hadd, fun nm ci hf => ?_⟩
  unfold LkEnv.find? at hf; dsimp only [nvLkEnv1] at hf
  by_cases h1 : nvNmFalse = nm
  · subst h1; simp at hf; subst hf; exact Or.inr ⟨0, nvLkFalseType, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
  by_cases h2 : nvNmFalseRec = nm
  · subst h2; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkFalseType, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
  simp [beq_eq_false_iff_ne.mpr h2] at hf
private theorem nv_addInduct_step2 {env1 : CicEnv} (hal1 : EnvFreshAligned nvLkEnv1 env1) :
    AddInduct nvLkEnv1 env1 [] 0 [nvLkTrueType] false nvLkEnv2 (vTrueDecl.addInduct env1) ∧
    AddInductDomainClosed nvLkEnv1 nvLkEnv2 [nvLkTrueType] := by
  have hwf := nv_true_wf hal1; let env2 := vTrueDecl.addInduct env1
  have hpres : ∀ nm ci, nvLkEnv1.find? nm = some ci → nvLkEnv2.find? nm = some ci := by
    intro nm ci hf
    have hrtF : vNameRoot (lkNameToVName nm) = some "False".toUTF8.toList := by
      unfold LkEnv.find? at hf; dsimp only [nvLkEnv1] at hf
      by_cases h1 : nvNmFalse = nm; · subst h1; rfl
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
      by_cases h2 : nvNmFalseRec = nm; · subst h2; rfl
      simp [beq_eq_false_iff_ne.mpr h2] at hf
    unfold LkEnv.find? at hf ⊢; dsimp only [nvLkEnv2]
    simp only [List.find?_cons, lk_ne_root (a := nvNmTrue) rfl hrtF (by decide),
      lk_ne_root (a := nvNmTrueIntro) rfl hrtF (by decide),
      lk_ne_root (a := nvNmTrueRec) rfl hrtF (by decide)]
    exact hf
  have hTyT := nv_ht_const ((addInduct_const_lookup hwf).1 0 (by decide))
  have hTyTI := nv_ht_const ((addInduct_const_lookup hwf).2.1 0 (by decide) 0 (by decide))
  have hadd : AddInduct nvLkEnv1 env1 [] 0 [nvLkTrueType] false nvLkEnv2 env2 := by
    refine ⟨rfl, List.nodup_nil, vTrueDecl, rfl, rfl, rfl, .induct hwf, rfl, rfl, hpres, ?_⟩
    intro d lkIt vIt hlk hv; cases d with
    | succ _ => cases hlk
    | zero =>
      dsimp only [vTrueDecl] at hv
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
      refine ⟨rfl, rfl,
        ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
        ⟨nvLkTrueIndVal, by simp [nvLkEnv2, nvLkTrueType, LkEnv.find?], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩, ?_, ?_⟩
      · intro ci lkC vC h1 h2; cases ci with
        | succ _ => simp [nvLkTrueType] at h1
        | zero =>
          simp only [nvLkTrueType, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2
          have hTIn : (vTrueDecl.addIndTypes env1).constants vNameTrue = some ⟨0, .sort .zero⟩ := by
            simp [VInductDecl.addIndTypes, vTrueDecl, VInductDecl.indTypeExpr, VExpr.foralls,
              LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw]
          have hne1 : (nvNmTrue == nvNmTrueIntro) = false := beq_eq_false_iff_ne.mpr fun h =>
            VName.mkStr1_ne_mkStr2 "True" "True" "intro" (congrArg lkNameToVName h)
          refine ⟨rfl, ⟨.const vNameTrue [], .zero, .const rfl, nv_ht_const hTIn 0 []⟩,
            ⟨nvLkTrueCtorVal, by simp [nvLkEnv2, nvLkTrueCtor, LkEnv.find?, hne1], rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .const rfl, ⟨.zero, hTyT 0 []⟩⟩⟩⟩
      · have hne1 : nvNmTrue ≠ vNameToLkName vNameTrue.mkRec := fun h =>
          VName.mkStr1_ne_mkStr2 "True" "True" "rec" (congrArg lkNameToVName h)
        have hne2 : nvNmTrueIntro ≠ vNameToLkName vNameTrue.mkRec := fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        have hMot : env2.HasType 1 [] (.forallE (.const vNameTrue []) (.sort (.param 0)))
            (.sort (.imax .zero (.succ (.param 0)))) :=
          .forallEDF (hTyT 1 []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
        have hM0 : env2.HasType 1 [.forallE (.const vNameTrue []) (.sort (.param 0))]
            (.bvar 0) (.forallE (.const vNameTrue []) (.sort (.param 0))) := .bvar .zero
        have hMin : env2.HasType 1 [.forallE (.const vNameTrue []) (.sort (.param 0))]
            (.app (.bvar 0) (.const vNameTrueIntro [])) (.sort (.param 0)) :=
          .appDF hM0 (hTyTI 1 _)
        refine ⟨nvLkTrueRecVal, by simp [nvLkEnv2, LkEnv.find?, nvNmTrueRec, hne1, hne2],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro ci lkRule lkC vC hR hC hVC; cases ci with
          | succ _ => simp [nvLkTrueRecVal] at hR
          | zero =>
            simp only [nvLkTrueRecVal, nvLkTrueType, List.getElem?_cons_zero, Option.some.injEq]
              at hR hC hVC; subst hR; subst hC; subst hVC
            exact ⟨rfl, rfl, (vTrueDecl.mkRecRule 0 ⟨vNameTrueIntro, [], [], []⟩).rhs, _,
              .lam (.forallE (.const rfl) (.sort nv_sortU_ok))
                (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl)),
              .lamDF hMot (.lamDF hMin (.bvar .zero))⟩
        · exact ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
            .forallE (.forallE (.const rfl) (.sort nv_sortU_ok))
              (.forallE (.app (.bvar rfl) (.const rfl))
                (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))),
            ⟨_, .forallEDF hMot (.forallEDF hMin (.forallEDF (hTyT 1 _) (by
              have hM2 : env2.HasType 1
                  [.const vNameTrue [], .app (.bvar 0) (.const vNameTrueIntro []),
                   .forallE (.const vNameTrue []) (.sort (.param 0))]
                  (.bvar 2) (.forallE (.const vNameTrue []) (.sort (.param 0))) :=
                .bvar (.succ (.succ .zero))
              exact .appDF hM2 (.bvar .zero))))⟩⟩
  refine ⟨hadd, fun nm ci hf => ?_⟩
  unfold LkEnv.find? at hf; dsimp only [nvLkEnv2] at hf
  by_cases h1 : nvNmTrue = nm
  · subst h1; simp at hf; subst hf; exact Or.inr ⟨0, nvLkTrueType, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
  by_cases h2 : nvNmTrueIntro = nm
  · subst h2; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkTrueType, rfl, Or.inr (Or.inl ⟨0, nvLkTrueCtor, rfl, rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h2] at hf
  by_cases h3 : nvNmTrueRec = nm
  · subst h3; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkTrueType, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h3] at hf; exact Or.inl hf
private theorem nv_addInduct_step3 {env2 : CicEnv} (hal2 : EnvFreshAligned nvLkEnv2 env2) :
    AddInduct nvLkEnv2 env2 [] 0 [nvLkBoolType] false nvLkEnv3 (vBoolDecl.addInduct env2) ∧
    AddInductDomainClosed nvLkEnv2 nvLkEnv3 [nvLkBoolType] := by
  have hwf := nv_bool_wf hal2; let env3 := vBoolDecl.addInduct env2
  have hpres : ∀ nm ci, nvLkEnv2.find? nm = some ci → nvLkEnv3.find? nm = some ci := by
    intro nm ci hf
    have hne : ∀ s : LkName, vNameRoot (lkNameToVName s) = some "Bool".toUTF8.toList →
        (s == nm) = false := fun s hs => beq_eq_false_iff_ne.mpr fun h => by
      subst h; unfold LkEnv.find? at hf; dsimp only [nvLkEnv2, nvLkEnv1] at hf
      simp only [List.find?_cons, lk_ne_root (a := nvNmTrue) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueIntro) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueRec) rfl hs (by decide),
        lk_ne_root (a := nvNmFalse) rfl hs (by decide),
        lk_ne_root (a := nvNmFalseRec) rfl hs (by decide), List.find?_nil] at hf
      cases hf
    unfold LkEnv.find? at hf ⊢; dsimp only [nvLkEnv3]
    simp only [List.find?_cons, hne nvNmBool rfl, hne nvNmBoolFalse rfl,
      hne nvNmBoolTrue rfl, hne nvNmBoolRec rfl]
    exact hf
  have hTyB := nv_ht_const ((addInduct_const_lookup hwf).1 0 (by decide))
  have hTyBF := nv_ht_const ((addInduct_const_lookup hwf).2.1 0 (by decide) 0 (by decide))
  have hTyBT := nv_ht_const ((addInduct_const_lookup hwf).2.1 0 (by decide) 1 (by decide))
  have hadd : AddInduct nvLkEnv2 env2 [] 0 [nvLkBoolType] false nvLkEnv3 env3 := by
    refine ⟨rfl, List.nodup_nil, vBoolDecl, rfl, rfl, rfl, .induct hwf, rfl, rfl, hpres, ?_⟩
    intro d lkIt vIt hlk hv; cases d with
    | succ _ => cases hlk
    | zero =>
      dsimp only [vBoolDecl] at hv
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
      refine ⟨rfl, rfl,
        ⟨.sort (.succ .zero), .succ (.succ .zero), .sort rfl,
          .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
        ⟨nvLkBoolIndVal, by simp [nvLkEnv3, nvLkBoolType, LkEnv.find?], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ (.succ .zero), .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩, ?_, ?_⟩
      · intro ci lkC vC h1 h2
        have hBIn : (vBoolDecl.addIndTypes env2).constants vNameBool =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simp [VInductDecl.addIndTypes, vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls,
            LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw]
        have hneB0 : (nvNmBool == nvNmBoolFalse) = false := beq_eq_false_iff_ne.mpr fun h =>
          VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false" (congrArg lkNameToVName h)
        have hneB1 : (nvNmBool == nvNmBoolTrue) = false := beq_eq_false_iff_ne.mpr fun h =>
          VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true" (congrArg lkNameToVName h)
        have hne01 : (nvNmBoolFalse == nvNmBoolTrue) = false := beq_eq_false_iff_ne.mpr fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        match ci, h1, h2 with
        | 0, h1, h2 =>
          simp only [nvLkBoolType, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2
          exact ⟨rfl, ⟨.const vNameBool [], .succ .zero, .const rfl, nv_ht_const hBIn 0 []⟩,
            ⟨nvLkBoolFalseVal, by simp [nvLkEnv3, nvLkBoolFalseCtor, LkEnv.find?, hneB0], rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .const rfl, ⟨.succ .zero, hTyB 0 []⟩⟩⟩⟩
        | 1, h1, h2 =>
          simp only [nvLkBoolType, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at h1 h2; subst h1; subst h2
          exact ⟨rfl, ⟨.const vNameBool [], .succ .zero, .const rfl, nv_ht_const hBIn 0 []⟩,
            ⟨nvLkBoolTrueVal, by simp [nvLkEnv3, nvLkBoolTrueCtor, LkEnv.find?, hneB1, hne01], rfl,
              rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨List.nodup_nil, rfl, .const rfl, ⟨.succ .zero, hTyB 0 []⟩⟩⟩⟩
        | _ + 2, h1, _ => simp [nvLkBoolType] at h1
      · have hne1 : nvNmBool ≠ vNameToLkName vNameBool.mkRec := fun h =>
          VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec" (congrArg lkNameToVName h)
        have hne2 : nvNmBoolFalse ≠ vNameToLkName vNameBool.mkRec := fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        have hne3 : nvNmBoolTrue ≠ vNameToLkName vNameBool.mkRec := fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        have hMot : env3.HasType 1 [] (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
          .forallEDF (hTyB 1 []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
        have hM0 : env3.HasType 1 [.forallE (.const vNameBool []) (.sort (.param 0))]
            (.bvar 0) (.forallE (.const vNameBool []) (.sort (.param 0))) := .bvar .zero
        have hMin0 : env3.HasType 1 [.forallE (.const vNameBool []) (.sort (.param 0))]
            (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort (.param 0)) :=
          .appDF hM0 (hTyBF 1 _)
        have hM1 : env3.HasType 1
            [.app (.bvar 0) (.const vNameBoolFalse []),
             .forallE (.const vNameBool []) (.sort (.param 0))]
            (.bvar 1) (.forallE (.const vNameBool []) (.sort (.param 0))) := .bvar (.succ .zero)
        have hMin1 : env3.HasType 1
            [.app (.bvar 0) (.const vNameBoolFalse []),
             .forallE (.const vNameBool []) (.sort (.param 0))]
            (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.param 0)) :=
          .appDF hM1 (hTyBT 1 _)
        refine ⟨nvLkBoolRecVal, by simp [nvLkEnv3, LkEnv.find?, nvNmBoolRec, hne1, hne2, hne3],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro ci lkRule lkC vC hR hC hVC
          match ci, hR, hC, hVC with
          | 0, hR, hC, hVC =>
            simp only [nvLkBoolRecVal, nvLkBoolType, List.getElem?_cons_zero, Option.some.injEq]
              at hR hC hVC; subst hR; subst hC; subst hVC
            exact ⟨rfl, rfl, (vBoolDecl.mkRecRule 0 ⟨vNameBoolFalse, [], [], []⟩).rhs, _,
              .lam (.forallE (.const rfl) (.sort nv_sortU_ok))
                (.lam (.app (.bvar rfl) (.const rfl))
                  (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl))),
              .lamDF hMot (.lamDF hMin0 (.lamDF hMin1 (.bvar (.succ .zero))))⟩
          | 1, hR, hC, hVC =>
            simp only [nvLkBoolRecVal, nvLkBoolType, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at hR hC hVC
            subst hR; subst hC; subst hVC
            exact ⟨rfl, rfl, (vBoolDecl.mkRecRule 1 ⟨vNameBoolTrue, [], [], []⟩).rhs, _,
              .lam (.forallE (.const rfl) (.sort nv_sortU_ok))
                (.lam (.app (.bvar rfl) (.const rfl))
                  (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl))),
              .lamDF hMot (.lamDF hMin0 (.lamDF hMin1 (.bvar .zero)))⟩
          | _ + 2, hR, _, _ => simp [nvLkBoolRecVal] at hR
        · exact ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
            .forallE (.forallE (.const rfl) (.sort nv_sortU_ok))
              (.forallE (.app (.bvar rfl) (.const rfl))
                (.forallE (.app (.bvar rfl) (.const rfl))
                  (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))))),
            ⟨_, .forallEDF hMot (.forallEDF hMin0 (.forallEDF hMin1 (.forallEDF (hTyB 1 _) (by
              have hM3 : env3.HasType 1
                  [.const vNameBool [], .app (.bvar 1) (.const vNameBoolTrue []),
                   .app (.bvar 0) (.const vNameBoolFalse []),
                   .forallE (.const vNameBool []) (.sort (.param 0))]
                  (.bvar 3) (.forallE (.const vNameBool []) (.sort (.param 0))) :=
                .bvar (.succ (.succ (.succ .zero)))
              exact .appDF hM3 (.bvar .zero)))))⟩⟩
  refine ⟨hadd, fun nm ci hf => ?_⟩
  unfold LkEnv.find? at hf; dsimp only [nvLkEnv3] at hf
  by_cases h1 : nvNmBool = nm
  · subst h1; simp at hf; subst hf; exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
  by_cases h2 : nvNmBoolFalse = nm
  · subst h2; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inr (Or.inl ⟨0, nvLkBoolFalseCtor, rfl, rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h2] at hf
  by_cases h3 : nvNmBoolTrue = nm
  · subst h3; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inr (Or.inl ⟨1, nvLkBoolTrueCtor, rfl, rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h3] at hf
  by_cases h4 : nvNmBoolRec = nm
  · subst h4; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h4] at hf; exact Or.inl hf
-- Generic `TrEnv'` lookups + typing witnesses for steps 4 (`idBool`), 5 (`true_ok`), and `False`:
private theorem nv_find_bool_of_tr3 {env : CicEnv} (htr : TrEnv' nvLkEnv3 env) :
    env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
  obtain ⟨⟨uv, ty⟩, hf, _, huv, htrTy, _⟩ :=
    htr.consts_tr nvNmBool (.inductInfo nvLkBoolIndVal) (by simp [nvLkEnv3, LkEnv.find?])
  cases htrTy with
  | sort hl =>
    simp only [nvLkBoolIndVal, lkLevelToVLevel, Option.map_some, Option.some.injEq] at hl huv
    subst hl; subst huv; exact hf
private theorem nv_find_true_of_tr4 {env : CicEnv} (htr : TrEnv' nvLkEnv4 env) :
    env.constants vNameTrue = some ⟨0, .sort .zero⟩ ∧
    env.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ := by
  have hNe : ∀ b, vNameRoot (lkNameToVName b) = some "True".toUTF8.toList →
      (nvNmIdBool == b) = false ∧ (nvNmBool == b) = false ∧ (nvNmBoolFalse == b) = false ∧
      (nvNmBoolTrue == b) = false ∧ (nvNmBoolRec == b) = false := fun _ hb =>
    ⟨lk_ne_root rfl hb (by decide), lk_ne_root rfl hb (by decide), lk_ne_root rfl hb (by decide),
     lk_ne_root rfl hb (by decide), lk_ne_root rfl hb (by decide)⟩
  have hfT : nvLkEnv4.find? nvNmTrue = some (.inductInfo nvLkTrueIndVal) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hNe nvNmTrue rfl
    simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, LkEnv.find?, h1, h2, h3, h4, h5]
  have hneTTI : (nvNmTrue == nvNmTrueIntro) = false := beq_eq_false_iff_ne.mpr fun h =>
    VName.mkStr1_ne_mkStr2 "True" "True" "intro" (congrArg lkNameToVName h)
  have hfTI : nvLkEnv4.find? nvNmTrueIntro = some (.ctorInfo nvLkTrueCtorVal) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hNe nvNmTrueIntro rfl
    simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, LkEnv.find?, h1, h2, h3, h4, h5, hneTTI]
  obtain ⟨⟨u1, t1⟩, h1, _, hu1, htr1, _⟩ := htr.consts_tr nvNmTrue _ hfT
  obtain ⟨⟨u2, t2⟩, h2, _, hu2, htr2, _⟩ := htr.consts_tr nvNmTrueIntro _ hfTI
  cases htr1 with
  | sort hl1 =>
    simp only [nvLkTrueIndVal, lkLevelToVLevel, Option.some.injEq] at hl1 hu1; subst hl1; subst hu1
    cases htr2 with
    | const hl2 =>
      simp only [nvLkTrueCtorVal, lkLevelsToVLevels, Option.some.injEq] at hl2 hu2
      cases hl2; subst hu2; exact ⟨h1, h2⟩
private theorem nv_find_false_of_tr5 {env : CicEnv} (htr : TrEnv' nvLkEnv5 env) :
    env.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hfF : nvLkEnv5.find? nvNmFalse = some (.inductInfo nvLkFalseIndVal) := by
    simp [nvLkEnv5, nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1, LkEnv.find?,
      lk_ne_root (a := nvNmTrueOk) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmIdBool) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBool) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolFalse) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolTrue) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolRec) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrue) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueIntro) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueRec) (b := nvNmFalse) rfl rfl (by decide)]
  obtain ⟨⟨u0, t0⟩, h0, _, hu0, htr0, _⟩ := htr.consts_tr nvNmFalse _ hfF
  cases htr0 with
  | sort hl0 =>
    simp only [nvLkFalseIndVal, lkLevelToVLevel, Option.some.injEq] at hl0 hu0
    cases hl0; subst hu0; exact h0
private theorem nv_idBool_typing {bud : VBudget} {env : CicEnv} (htr : TrEnv' nvLkEnv3 env) :
    nvLkEnv3.addConst (.defnInfo nvLkIdBoolDefn) = some nvLkEnv4 ∧
    TrExprS env nvLkEnv3 [] .empty nvLkIdBoolTy nvVIdBoolTy ∧
    TrExprS env nvLkEnv3 [] .empty nvLkIdBoolValExpr nvVIdBoolVal ∧
    env.HasType 0 [] nvVIdBoolTy (.sort (.succ .zero)) ∧
    env.HasType 0 [] nvVIdBoolVal nvVIdBoolTy ∧
    nvVIdBoolTy.WF 0 0 ∧ nvVIdBoolVal.WF 0 0 ∧
    nvVIdBoolTy.hasConst (fun n => (env.constants n).isNone) = false ∧
    nvVIdBoolVal.hasConst (fun n => (env.constants n).isNone) = false ∧
    (∀ (us : List Nat), us.length = 0 → bud.okConst vNameBool [] →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun i => us.getD i 0) [] nvVIdBoolVal nvVIdBoolTy) := by
  have hFindB := nv_find_bool_of_tr3 htr
  have hCont : nvLkEnv3.contains nvNmIdBool = false := by
    unfold LkEnv.contains LkEnv.find?; dsimp only [nvLkEnv3, nvLkEnv2, nvLkEnv1]
    simp [lk_ne_root (a := nvNmBool) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolFalse) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolTrue) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolRec) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrue) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueIntro) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueRec) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmFalse) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmFalseRec) (b := nvNmIdBool) rfl rfl (by decide)]
  have hAdd : nvLkEnv3.addConst (.defnInfo nvLkIdBoolDefn) = some nvLkEnv4 := by
    simp [LkEnv.addConst, LkConstInfo.name, LkConstInfo.toConstantVal, nvLkIdBoolDefn, hCont]; rfl
  have hTyB := nv_ht_const hFindB 0
  refine ⟨hAdd, .forallE (.const rfl) (.const rfl), .lam (.const rfl) (.bvar rfl),
    .defeq (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero)
      ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval])) (.forallEDF (hTyB []) (hTyB _)),
    .lamDF (hTyB []) (.bvar .zero), VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide),
    by simp [nvVIdBoolTy, VExpr.hasConst, hFindB], by simp [nvVIdBoolVal, VExpr.hasConst, hFindB],
    fun us hlen hBudB => by
      have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
      exact .lamDF (by simp [VLevel.inst, VLevel.eval])
        (.constDF hFindB rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil
          (by simpa using hBudB)) (.bvar .zero)⟩
private theorem nv_trueOk_typing {bud : VBudget} {env : CicEnv} (htr : TrEnv' nvLkEnv4 env) :
    nvLkEnv4.addConst (.thmInfo nvLkTrueOkThm) = some nvLkEnv5 ∧
    TrExprS env nvLkEnv4 [] .empty (.const nvNmTrue []) (.const vNameTrue []) ∧
    TrExprS env nvLkEnv4 [] .empty (.const nvNmTrueIntro []) (.const vNameTrueIntro []) ∧
    env.HasType 0 [] (.const vNameTrue []) (.sort .zero) ∧
    env.HasType 0 [] (.const vNameTrueIntro []) (.const vNameTrue []) ∧
    (VExpr.const vNameTrue []).WF 0 0 ∧ (VExpr.const vNameTrueIntro []).WF 0 0 ∧
    (VExpr.const vNameTrue []).hasConst (fun n => (env.constants n).isNone) = false ∧
    (VExpr.const vNameTrueIntro []).hasConst (fun n => (env.constants n).isNone) = false ∧
    (∀ (us : List Nat), us.length = 0 → bud.okConst vNameTrueIntro [] →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun i => us.getD i 0) []
        (.const vNameTrueIntro []) (.const vNameTrue [])) := by
  have hCont : nvLkEnv4.contains nvNmTrueOk = false := by
    unfold LkEnv.contains LkEnv.find?; dsimp only [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1]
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
  have hAdd : nvLkEnv4.addConst (.thmInfo nvLkTrueOkThm) = some nvLkEnv5 := by
    simp [LkEnv.addConst, LkConstInfo.name, LkConstInfo.toConstantVal, nvLkTrueOkThm, hCont]; rfl
  obtain ⟨hFindT, hFindTI⟩ := nv_find_true_of_tr4 htr
  exact ⟨hAdd, .const rfl, .const rfl, nv_ht_const hFindT 0 [], nv_ht_const hFindTI 0 [],
    VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide),
    by simp [VExpr.hasConst, hFindT], by simp [VExpr.hasConst, hFindTI], fun us hlen hBudTI => by
      have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
      exact .constDF hFindTI rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil
        (by simpa using hBudTI)⟩
-- Concrete `Mem 64` realization (`[0x3000, 0x7100)`): `LkEnv` (`0x3000`), `4` slots (`0x3100`),
-- `d1..d3` (`0x4100..0x4300`), `d4` (`0x4400` + `"idBool"` at `0x4800`), `d5` (`0x4500` +
-- `"true_ok"` at `0x4900`), and `LkAddDeclTcOps` (`0x7000`, `56` B).
private def nvSeqAddrs : LkTcCallbackAddrs :=
  { checkFn := 0xA000#64, ensureSortFn := 0xA008#64, isPropFn := 0xA010#64
  , isDefEqFn := 0xA018#64, addIndFn := 0xA020#64, tcCtx := 0x8000#64
  , indWhnfFn := 0xA028#64, indInferFn := 0xA030#64, indCheckFn := 0xA038#64
  , indEnsSortFn := 0xA040#64, indEnsTypeFn := 0xA048#64, indIsDefEqFn := 0xA050#64
  , indTcCtx := 0x8000#64 }

/-- Concrete `LkEnv` stage tracker in memory (`ver` at `0x3028` + slot count at `0x3010`)
linking concrete `Mem 64` states to `{}` → `nvLkEnv1` → `nvLkEnv2` → `nvLkEnv3` → `nvLkEnv4` →
`nvLkEnv5`! -/
private def nvSeqDen : LkHeapDen :=
  { denName := fun m p nm => UpNameAt m p nm
  , denLps := fun m p lps => lkUpNameListAt m lps p
  , denExpr := fun _ p e =>
      (p = 0x44E0#64 ∧ e = nvLkIdBoolTy) ∨
      (p = 0x44C0#64 ∧ e = nvLkIdBoolValExpr) ∨
      (p = 0x45E0#64 ∧ e = .const nvNmTrue []) ∨
      (p = 0x45C0#64 ∧ e = .const nvNmTrueIntro [])
  , denVExpr := fun _ p v =>
      ((p = 0x44E0#64 ∨ p = 3#64) ∧ v = nvVIdBoolTy) ∨
      (p = 0x44C0#64 ∧ v = nvVIdBoolVal) ∨
      ((p = 0x45E0#64 ∨ p = 5#64) ∧ v = .const vNameTrue []) ∨
      (p = 0x45C0#64 ∧ v = .const vNameTrueIntro []) ∨
      (p = 1#64 ∧ (v = .sort (.succ .zero) ∨ v = .sort .zero))
  , denLctx := fun _ _ _ => True
  , denEnv := fun m envP lkenv =>
      envP = 0x3000#64 ∧
      (∃ R, (cell64 (0x3000#64 + 48#64) 0#64 ⋆ R) m) ∧
      ((lkenv = {} ∧ ∃ R, (cell64 (0x3000#64 + 40#64) 0#64 ⋆ R) m) ∨
       (lkenv = nvLkEnv1 ∧ ∃ R, (cell64 (0x3000#64 + 40#64) 1#64 ⋆ R) m) ∨
       (lkenv = nvLkEnv2 ∧ ∃ R, (cell64 (0x3000#64 + 40#64) 2#64 ⋆ R) m) ∨
       (lkenv = nvLkEnv3 ∧ ∃ R, (cell64 (0x3000#64 + 40#64) 3#64 ⋆ R) m) ∨
       (lkenv = nvLkEnv4 ∧ ∃ R, (cell64 (0x3000#64 + 40#64) 4#64 ⋆ R) m) ∨
       (lkenv = nvLkEnv5 ∧ ∃ R, (cell64 (0x3000#64 + 40#64) 5#64 ⋆ R) m)) }

/-- Concrete `Γext` providing only `lk_expr_check_structural` returning `0#32` on our 4 well-formed
concrete `Expr` pointers (`0x44E0`, `0x44C0`, `0x45E0`, `0x45C0`). -/
private def nvSeqGammaExt : Env :=
  fun f as bs xs m Q _ =>
    f = "lk_expr_check_structural" ∧ ∃ (ha : as = [i64, i64]) (hb : bs = [i32]),
      (ha ▸ xs : Tup Val [i64, i64]).1 = 0x1000#64 ∧
      ((ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x44E0#64 ∨
       (ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x44C0#64 ∨
       (ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x45E0#64 ∨
       (ha ▸ xs : Tup Val [i64, i64]).2.1 = 0x45C0#64) ∧
      Q (hb ▸ (0#32, ())) m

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
  rcases hDen with ⟨_, _, ⟨rfl, _, h0⟩ | ⟨rfl, _, h1⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h3⟩ |
    ⟨rfl, _, h4⟩ | ⟨rfl, _, h5⟩⟩ <;>
  · have hEq := cell64_val_eq hv ‹_›; subst hEq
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
      {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i64]},
      nvSeqDen.denEnv m 0x3000#64 lkenv → nvSeqDen.denLps m lpsPtr lps →
      nvSeqDen.denExpr m ePtr eE →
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
              (∀ p e, nvSeqDen.denExpr m p e → nvSeqDen.denExpr m1 p e) ∧
              (∀ p v, nvSeqDen.denVExpr m p v → nvSeqDen.denVExpr m1 p v)))
        (fun _ _ _ _ => False) := by
    intro lps eE ePtr lpsPtr errPtr m Q hEnv hLps hExpr hCall
    rcases hCall with ⟨h0, _⟩ | ⟨_, _, _, h1, h2, h3', h4', h5', hbr⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨h0, _⟩ <;> try (cases h0; done)
    dsimp only at h1 h2 h3' h4' h5' hbr; subst h4'; have rflLps := hLpsNil hLps; subst rflLps
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', rfl, h5', ?_⟩)
    rcases hbr with ⟨⟨R3, hm3⟩, ⟨rfl, hq⟩ | ⟨rfl, hq⟩⟩ | ⟨⟨R4, hm4⟩, ⟨rfl, hq⟩ | ⟨rfl, hq⟩⟩
    · have hLk3 := (nvDenEnv_ver_eq hEnv hm3).2.2.2.1 rfl; subst hLk3
      rcases hExpr with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try (cases h'; done)
      obtain ⟨_, htrT, _, hTyT, _, hWfT, _, hUT, _, _⟩ := nv_idBool_typing (bud := bud) htr
      have hFB := nv_find_bool_of_tr3 htr
      refine Or.inl ⟨⟨R3, hm3⟩, Or.inl ⟨rfl, hq, fun _ _ =>
        ⟨nvVIdBoolTy, .sort (.succ .zero), htrT,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))),
          hTyT, hWfT, VExpr.wf_of_wfBool (by decide), hUT, rfl, fun us hl hok => by
            have hn := List.eq_nil_of_length_eq_zero hl; subst hn
            exact .defeq (by simp [VLevel.eval])
              (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero)
                ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval]) (by simp [VLevel.eval]))
              (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval])
                (nv_htB_const hFB hok.1 []) (nv_htB_const hFB hok.1 _)),
          hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩⟩
    · have hLk3 := (nvDenEnv_ver_eq hEnv hm3).2.2.2.1 rfl; subst hLk3
      rcases hExpr with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try (cases h'; done)
      obtain ⟨_, _, htrV, _, hTyV, hWfT, hWfV, hUT, hUV, hBV⟩ := nv_idBool_typing (bud := bud) htr
      exact Or.inl ⟨⟨R3, hm3⟩, Or.inr ⟨rfl, hq, fun _ _ =>
        ⟨nvVIdBoolVal, nvVIdBoolTy, htrV, Or.inl ⟨Or.inr rfl, rfl⟩, hTyV, hWfV, hWfT, hUV, hUT,
          fun us hl hok => hBV us hl hok.1, hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩⟩
    · have hLk4 := (nvDenEnv_ver_eq hEnv hm4).2.2.2.2.1 rfl; subst hLk4
      rcases hExpr with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ <;> try (cases h'; done)
      obtain ⟨_, htrT, _, hTyT, _, hWfT, _, hUT, _, _⟩ := nv_trueOk_typing (bud := bud) htr
      refine Or.inr ⟨⟨R4, hm4⟩, Or.inl ⟨rfl, hq, fun _ _ =>
        ⟨.const vNameTrue [], .sort .zero, htrT,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))),
          hTyT, hWfT, VExpr.wf_of_wfBool (by decide), hUT, rfl, fun us hl hok => by
            have hn := List.eq_nil_of_length_eq_zero hl; subst hn
            exact nv_htB_const (nv_find_true_of_tr4 htr).1 hok.2.1 [],
          hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩⟩
    · have hLk4 := (nvDenEnv_ver_eq hEnv hm4).2.2.2.2.1 rfl; subst hLk4
      rcases hExpr with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ <;> try (cases h'; done)
      obtain ⟨_, _, htrV, _, hTyV, hWfT, hWfV, hUT, hUV, hBV⟩ := nv_trueOk_typing (bud := bud) htr
      exact Or.inr ⟨⟨R4, hm4⟩, Or.inr ⟨rfl, hq, fun _ _ =>
        ⟨.const vNameTrueIntro [], .const vNameTrue [], htrV,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)), hTyV, hWfV, hWfT, hUV, hUT,
          fun us hl hok => hBV us hl hok.2.2, hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩⟩
  refine ⟨okV,
    { toTcSoundOps :=
        { codeSpec_mono := nvSeqPsi_mono RoState.empty
        , check_sound := fun hE hL hX _ _ _ hC =>
            nvSeqPsi_mono RoState.empty _ _ _ _ _ _ _ (hChkB hE hL hX hC)
              fun _ _ ⟨hq, hs⟩ => ⟨hq, fun he hr =>
                let ⟨e', ty', h1, h2, h3', h4', h5', _, _, _, h6', h7', h8'⟩ := hs he hr
                ⟨e', ty', h1, h2, h3', h4', h5', h6', h7', h8'⟩⟩
        , ensure_sort_sound := fun hE hS _ _ hHas hC => by
            rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, h1, h2, h3', h4', h5', hbr, hq⟩ |
              ⟨h0, _⟩ | ⟨h0, _⟩ <;> try (cases h0; done)
            dsimp only at h1 h2 h3' h4' h5' hbr
            refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', h4', h5', hbr, hq,
              fun _ _ => ?_⟩))
            rcases hS with ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl | rfl⟩ <;>
              try (rw [h4'] at h'; cases h')
            · exact ⟨.succ .zero, trivial, hHas, hE⟩
            · exact ⟨.zero, trivial, hHas, hE⟩
        , is_prop_sound := fun hE hX hTr hC => by
            rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
              ⟨_, _, _, h1, h2, h3', h4', h5', ⟨R4, hm4⟩, hq⟩ | ⟨h0, _⟩ <;> try (cases h0; done)
            dsimp only at h1 h2 h3' h4' h5'
            have hLk4 := (nvDenEnv_ver_eq hE hm4).2.2.2.2.1 rfl; subst hLk4; rw [h4'] at hX
            rcases hX with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ <;> try (cases h'; done)
            cases hTr with
            | const hls =>
              simp only [lkLevelsToVLevels, Option.some.injEq] at hls; cases hls
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', h4', h5',
                ⟨R4, hm4⟩, hq, fun _ _ => ⟨nv_ht_const (nv_find_true_of_tr4 htr).1 _ [], hE⟩⟩)))
        , is_def_eq_sound := fun hE hT hS _ hSU hC => by
            rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
              ⟨_, _, _, h1, h2, h3', h4', hbr, hq⟩ <;> try (cases h0; done)
            dsimp only at h1 h2 h3' h4' hbr
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h1, h2, h3', h4', hbr, hq,
              fun _ _ => ?_⟩)))
            rcases hbr with ⟨_, htE, hsE⟩ | ⟨_, htE, hsE⟩ <;> (rw [htE] at hT; rw [hsE] at hS)
            · rcases hT with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
              rcases hS with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
              exact ⟨hSU, hE⟩
            · rcases hT with ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
              rcases hS with ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
              exact ⟨hSU, hE⟩
        , whnf_sound := fun _ _ _ _ hC =>
            (by rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
        , ind_check_sound := fun _ _ _ _ hC =>
            (by rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
        , ind_is_def_eq_sound := fun _ _ _ _ _ hC =>
            (by rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0) }
    , check_bounded := fun hE hL hX _ _ _ hC => hChkB hE hL hX hC
    , is_def_eq_bounded := fun hE hT hS _ hSU hC => by
        rcases hC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨_, _, _, h1, h2, h3', h4', hbr, hq⟩ <;> try (cases h0; done)
        dsimp only at h1 h2 h3' h4' hbr
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h1, h2, h3', h4', hbr, hq,
          fun _ _ => ?_⟩)))
        rcases hbr with ⟨⟨R3, hm3⟩, htE, hsE⟩ | ⟨⟨R4, hm4⟩, htE, hsE⟩
        · have hLk3 := (nvDenEnv_ver_eq hE (show (cell64 (0x3000#64 + 40#64) 3#64 ⋆ _) _ by
            framecalc using hm3)).2.2.2.1 rfl; subst hLk3; rw [htE] at hT; rw [hsE] at hS
          rcases hT with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          rcases hS with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          have hFB := nv_find_bool_of_tr3 htr
          exact ⟨hSU, fun _ _ hok => ⟨.imax (.succ .zero) (.succ .zero), by simp [VLevel.eval],
            .forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval])
              (nv_htB_const hFB hok.1 []) (nv_htB_const hFB hok.1 _)⟩, hE⟩
        · have hLk4 := (nvDenEnv_ver_eq hE (show (cell64 (0x3000#64 + 40#64) 4#64 ⋆ _) _ by
            framecalc using hm4)).2.2.2.2.1 rfl; subst hLk4; rw [htE] at hT; rw [hsE] at hS
          rcases hT with ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          rcases hS with ⟨h' | h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> try cases h'
          exact ⟨hSU, fun _ _ hok => ⟨.zero, by simp [VLevel.eval],
            nv_htB_const (nv_find_true_of_tr4 htr).1 hok.2.1 []⟩, hE⟩ }⟩
private def nvSeqStaticMem : Mem 64 → Prop :=
  lkAddDeclTcOpsMem 0x7000#64 0xA000#64 0xA008#64 0xA010#64 0xA018#64 0xA020#64 0x8000#64
    0#32 0#32 ⋆
  LeanObjHdr.bytesRep.atPtr 0x4100#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
  LeanObjHdr.bytesRep.atPtr 0x4200#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
  LeanObjHdr.bytesRep.atPtr 0x4300#64 ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆
  LeanObjHdr.bytesRep.atPtr 0x4400#64 ⟨0#32, 16#16, 1#8, 1#8⟩ ⋆
  cell64 (0x4400#64 + 8#64) 0x4440#64 ⋆ cell64 (0x4440#64 + 8#64) 0x4480#64 ⋆
  cell64 (0x4440#64 + 16#64) 0x44C0#64 ⋆ cell (t := i8) (0x4440#64 + 40#64) 1#8 ⋆
  cell64 (0x4480#64 + 8#64) 0x4800#64 ⋆ cell64 (0x4480#64 + 16#64) 1#64 ⋆
  cell64 (0x4480#64 + 24#64) 0x44E0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x44C0#64 ⟨0#32, 32#16, 0#8, 6#8⟩ ⋆ cell64 (0x44C0#64 + 8#64) 0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x44E0#64 ⟨0#32, 32#16, 0#8, 7#8⟩ ⋆ cell64 (0x44E0#64 + 8#64) 0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x4800#64 ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆ cell64 (0x4800#64 + 8#64) 1#64 ⋆
  cell64 (0x4800#64 + 16#64) 0x4840#64 ⋆ cell64 (0x4800#64 + 24#64) nvNmIdBool.hash ⋆
  cell64 (0x4840#64 + 8#64) 7#64 ⋆ bytes (0x4840#64 + 32#64) "idBool".toUTF8.toList ⋆
  LeanObjHdr.bytesRep.atPtr 0x4500#64 ⟨0#32, 16#16, 1#8, 2#8⟩ ⋆
  cell64 (0x4500#64 + 8#64) 0x4540#64 ⋆ cell64 (0x4540#64 + 8#64) 0x4580#64 ⋆
  cell64 (0x4540#64 + 16#64) 0x45C0#64 ⋆ cell64 (0x4580#64 + 8#64) 0x4900#64 ⋆
  cell64 (0x4580#64 + 16#64) 1#64 ⋆ cell64 (0x4580#64 + 24#64) 0x45E0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x45C0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆ cell64 (0x45C0#64 + 8#64) 0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x45E0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ ⋆ cell64 (0x45E0#64 + 8#64) 0#64 ⋆
  LeanObjHdr.bytesRep.atPtr 0x4900#64 ⟨0#32, 32#16, 2#8, 1#8⟩ ⋆ cell64 (0x4900#64 + 8#64) 1#64 ⋆
  cell64 (0x4900#64 + 16#64) 0x4940#64 ⋆ cell64 (0x4900#64 + 24#64) nvNmTrueOk.hash ⋆
  cell64 (0x4940#64 + 8#64) 8#64 ⋆ bytes (0x4940#64 + 32#64) "true_ok".toUTF8.toList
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
  obtain ⟨m9, h9⟩ := mkHdrW 0x44C0#64 ⟨0#32, 32#16, 0#8, 6#8⟩ 0#64 (m := m8) (by framecalc)
  obtain ⟨m10, h10⟩ := mkHdrW 0x44E0#64 ⟨0#32, 32#16, 0#8, 7#8⟩ 0#64 (m := m9) (by framecalc)
  obtain ⟨m11, h11⟩ := mkHdrW 0x4500#64 ⟨0#32, 16#16, 1#8, 2#8⟩ 0x4540#64 (m := m10) (by framecalc)
  obtain ⟨m12, _, h12⟩ := mkVal48 0x4540#64 0x4580#64 0x45C0#64 (m := m11) (by framecalc)
  obtain ⟨m13, h13⟩ := put64_4 (a := 0x4580#64) 0#64 0x4900#64 1#64 0x45E0#64 (m := m12)
    (by framecalc)
  obtain ⟨m14, h14⟩ := mkHdrW 0x45C0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ 0#64 (m := m13) (by framecalc)
  obtain ⟨m15, h15⟩ := mkHdrW 0x45E0#64 ⟨0#32, 32#16, 0#8, 4#8⟩ 0#64 (m := m14) (by framecalc)
  obtain ⟨m16, h16⟩ := mkName 0x4800#64 0x4840#64 nvNmIdBool.hash (m := m15) (by framecalc)
  obtain ⟨m17, _, h17⟩ := mkStr 0x4840#64 [105, 100, 66, 111, 111, 108] (by decide) (m := m16)
    (by framecalc)
  obtain ⟨m18, h18⟩ := mkName 0x4900#64 0x4940#64 nvNmTrueOk.hash (m := m17) (by framecalc)
  obtain ⟨m19, _, h19⟩ := mkStr 0x4940#64 [116, 114, 117, 101, 95, 111, 107] (by decide) (m := m18)
    (by framecalc)
  obtain ⟨m20, h20⟩ := mkOps (m := m19) (by framecalc)
  refine ⟨m20, _, show (nvSeqStateMem 0#64 0#64 nvSlots0 ⋆ _) m20 by
    unfold nvSeqStateMem nvSeqStaticMem; rw [idBool_utf8, trueOk_utf8]
    dsimp only [List.length] at h20 ⊢; framecalc using h20⟩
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
    unfold nvSeqStateMem nvSeqStaticMem at hMem
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, by framecalc using hMem⟩
  rcases hHdr with ⟨Rh, hmH⟩
  refine ⟨⟨0#32, 24#16, 3#8, 6#8⟩, Rh, hmH, ?_⟩
  rw [ite_eq_right (by decide : ¬ (6#8 : BitVec 8).setWidth 32 = 4#32),
      ite_eq_right (by rw [hNe0.2]; decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  dsimp only [lkTcAddInductiveSpec]; rw [ite_eq_right (by decide)]
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem at hMem
  refine ⟨0xA020#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
  refine ⟨0x8000#64, 0#32, _, by framecalc using hMem, fun mw hmw => ?_⟩
  refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, ver, _, by framecalc using hmw, hCase,
    fun m' hm' => ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  refine ⟨0#32, _, by framecalc using hm', ?_⟩; rw [ite_eq_right (by decide)]
  apply hCont m'; unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem
  framecalc using hm'
-- Helper for `defnDecl` (`d4` = `idBool`) and `thmDecl` (`d5` = `true_ok`):
private theorem nv_upName_idBool {len ver : BitVec 64} {slots : List LkEnvSlot} {m : Mem 64}
    {R : Mem 64 → Prop} (hMem : (nvSeqStateMem len ver slots ⋆ R) m) :
    UpNameAt m 0x4800#64 nvNmIdBool := by
  unfold nvSeqStateMem nvSeqStaticMem at hMem
  dsimp only [nvNmIdBool, lkStrName1, UpNameAt, UpHdrAt, UpCell64, lkStringMemAt]
  rw [idBool_utf8] at hMem ⊢
  refine ⟨by decide, by decide, ⟨⟨0#32, 32#16, 2#8, 1#8⟩, rfl, _, by framecalc⟩, 1#64, 0x4840#64,
    ⟨_, by framecalc⟩, ⟨_, by framecalc⟩,
    ⟨_, by dsimp only [nvNmIdBool, lkStrName1] at hMem; rw [idBool_utf8] at hMem; framecalc⟩,
    rfl, by decide, _, by framecalc⟩
private theorem nv_upName_trueOk {len ver : BitVec 64} {slots : List LkEnvSlot} {m : Mem 64}
    {R : Mem 64 → Prop} (hMem : (nvSeqStateMem len ver slots ⋆ R) m) :
    UpNameAt m 0x4900#64 nvNmTrueOk := by
  unfold nvSeqStateMem nvSeqStaticMem at hMem
  dsimp only [nvNmTrueOk, lkStrName1, UpNameAt, UpHdrAt, UpCell64, lkStringMemAt]
  rw [trueOk_utf8] at hMem ⊢
  refine ⟨by decide, by decide, ⟨⟨0#32, 32#16, 2#8, 1#8⟩, rfl, _, by framecalc⟩, 1#64, 0x4940#64,
    ⟨_, by framecalc⟩, ⟨_, by framecalc⟩,
    ⟨_, by dsimp only [nvNmTrueOk, lkStrName1] at hMem; rw [trueOk_utf8] at hMem; framecalc⟩,
    rfl, by decide, _, by framecalc⟩
private theorem nv_expr_flags_fwd {ePtr : BitVec 64} {hdr : LeanObjHdr} {m : Mem 64}
    {R : Mem 64 → Prop} {errQ : BitVec 32 → Mem 64 → Prop} {okK : Mem 64 → Prop}
    (hMem : (LeanObjHdr.bytesRep.atPtr ePtr hdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆ R) m)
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
    ⟨hStMem, rfl, rfl, rfl, rfl, hPtr, ?_⟩))))))), fun _ _ h => h, fun _ _ _ _ h => h⟩,
    fun _ _ h => h⟩
  dsimp only [lkExpectOkRcSpec]; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  have hT : ¬ hdr.tag.setWidth 32 = 2#32 ∧ ¬ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true ∧
      ¬ hdr.tag.setWidth 32 = 0#32 ∧ ¬ (hdr.tag.setWidth 32 = 1#32 || lkDataHasFVar 0#64) = true ∧
      ¬ hdr.csSz.toNat < 16 + hdr.other.toNat * 8 := by
    rcases hCs with ⟨h1, h2⟩; rcases hTag with h3 | h3 | h3 <;> simp [h1, h2, h3] <;> decide
  dsimp only [lkCheckNoMVarNoFVarSpec]
  simp only [hNe.1, hNe.2, or_self, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hdr, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right hT.1, ite_eq_right hT.2.1, ite_eq_right hT.2.2.2.2]
  have hOff : ePtr + 8#64 + (hdr.other.setWidth 64 <<< 3) = ePtr + 8#64 := by
    rw [hCs.2]; simp
  refine ⟨0#64, _, by rw [hOff]; framecalc using hMem, ?_⟩
  rw [ite_eq_right (by decide : ¬ (lkDataHasExprMVar 0#64 || lkDataHasLevelMVar 0#64) = true),
      ite_eq_right hT.2.2.2.1]
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  dsimp only [lkCheckNoLooseBVarsSpec]
  simp only [hNe.1, hNe.2, or_self, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hdr, _, by framecalc using hMem, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hT.2.2.1 h; exact hT.2.1 h),
      ite_eq_right hT.2.2.2.2]
  refine ⟨0#64, _, by rw [hOff]; framecalc using hMem, ?_⟩
  rw [ite_eq_right (by decide)]
  simp only [Bool.true_eq_false, ↓reduceIte]
  exact hCont
private theorem nv_addConst_has :
    (lkEnvCertEnv : Env).Has (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_env_add_const"
      (fun (rt, pool, env, ci, ()) m Q X =>
        lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q X) :=
  Env.Sat.has_of_noExit_false lkEnvCertEnv_sat (by
    dsimp only [lkEnvCertSpecs]; apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_of_getElem? (i := 20) rfl) rfl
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
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem at hMem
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
  have hC := hMem
  rcases hCase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
  · first
    | (refine nv_expr_flags_fwd (ePtr := 0x44E0#64) (hdr := ⟨0#32, 32#16, 0#8, 7#8⟩)
        (by framecalc using hMem) (Or.inr (Or.inr rfl)) ⟨rfl, rfl⟩ (Or.inl rfl) ?_)
    | (refine nv_expr_flags_fwd (ePtr := 0x45E0#64) (hdr := ⟨0#32, 32#16, 0#8, 4#8⟩)
        (by framecalc using hMem) (Or.inl rfl) ⟨rfl, rfl⟩ (Or.inr (Or.inr (Or.inl rfl))) ?_)
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps]
    refine ⟨0xA000#64, 0x8000#64, 0#32, _,
      by rw [BitVec.add_zero]; framecalc using hMem, fun mw1 hmw1 => ?_⟩
    first
    | (refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨⟨_, by framecalc using hmw1⟩, Or.inl ⟨rfl, ?_⟩⟩⟩))
    | (refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨⟨_, by framecalc using hmw1⟩, Or.inl ⟨rfl, ?_⟩⟩⟩))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw1, ?_⟩; rw [ite_eq_right (by decide)]
    refine ⟨0xA008#64, 0x8000#64, 0#32, _, by framecalc using hmw1, fun mw2 hmw2 => ?_⟩
    first
    | (refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨⟨_, by framecalc using hmw2⟩, rfl⟩, ?_⟩)))
    | (refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨⟨_, by framecalc using hmw2⟩, rfl⟩, ?_⟩)))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw2, ?_⟩; rw [ite_eq_right (by decide)]
    refine Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]; refine Or.inr ?_
                      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                      exact hCont mw2 (by unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem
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
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem at hMem
  dsimp only [lkExpVoidCps, lkLeanCheckValHasTypeSpec, lkCps]
  rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨0xA000#64, 0xA018#64, _, by framecalc using hMem, ?_⟩; rw [ite_eq_right (by decide)]
    first
    | (refine nv_expr_flags_fwd (ePtr := 0x44C0#64) (hdr := ⟨0#32, 32#16, 0#8, 6#8⟩)
        (by framecalc using hMem) (Or.inr (Or.inl rfl)) ⟨rfl, rfl⟩ (Or.inr (Or.inl rfl)) ?_
       refine ⟨1#64, _, by framecalc using hMem, 0x44E0#64, _, by framecalc using hMem, ?_⟩)
    | (refine nv_expr_flags_fwd (ePtr := 0x45C0#64) (hdr := ⟨0#32, 32#16, 0#8, 4#8⟩)
        (by framecalc using hMem) (Or.inl rfl) ⟨rfl, rfl⟩ (Or.inr (Or.inr (Or.inr rfl))) ?_
       refine ⟨1#64, _, by framecalc using hMem, 0x45E0#64, _, by framecalc using hMem, ?_⟩)
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps]
    refine ⟨0xA000#64, 0x8000#64, 0#32, _,
      by rw [BitVec.add_zero]; framecalc using hMem, fun mw3 hmw3 => ?_⟩
    first
    | (refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨⟨_, by framecalc using hmw3⟩, Or.inr ⟨rfl, ?_⟩⟩⟩))
    | (refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨⟨_, by framecalc using hmw3⟩, Or.inr ⟨rfl, ?_⟩⟩⟩))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw3, ?_⟩; rw [ite_eq_right (by decide)]
    dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps]
    refine ⟨0xA018#64, 0x8000#64, 0#32, _, by framecalc using hmw3, fun mw4 hmw4 => ?_⟩
    first
    | (refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨⟨_, by framecalc using hmw4⟩, rfl, rfl⟩, ?_⟩))))
    | (refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨⟨_, by framecalc using hmw4⟩, rfl, rfl⟩, ?_⟩))))
    dsimp only; refine ⟨0#32, _, by framecalc using hmw4, ?_⟩; rw [ite_eq_right (by decide)]
    simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, decide_true,
      Bool.true_eq_false, ↓reduceIte]
    refine Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                      exact hCont mw4 (by unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem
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
      (cSpec Γb "lk_env_set_const" t4 [i32]) (0x1000#64, 0x2000#64, 0x3000#64, ciPtr, 1#32, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False) := by
  dsimp only [lkEnvStoreConstSpec, cSpec, cCall]; rw [ite_eq_left (by decide)]
  refine ⟨_, ⟨_, _, Or.inl (Or.inl (Or.inr (Or.inl (nv_addConst_has _ m _ _ ?_)))),
    fun _ _ h => h, fun _ _ _ _ h => h⟩, fun _ _ h => h⟩
  dsimp only [lkEnvInsertCoreSpec, lkCinfoKindSpec, lkObjTagSpec, lkCinfoCValFieldSpec]
  have hS := hMem
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem at hMem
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
    dsimp only [lkEnvInsertAfterLocalSpec]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [lkEnvInsertPhase2Spec]
    refine ⟨by decide, by decide, by decide, hLen,
      by unfold nvSeqStateMem at hS; framecalc using hS, ?_⟩
    rw [show (4#64 : BitVec 64) - 1#64 = 3#64 by decide, show (4#64 : BitVec 64).toNat = 4 from rfl,
        hIns]
    intro m5 hm5; unfold nvSeqStaticMem at hm5; dsimp only [lkIncSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨⟨0#32, 32#16, 2#8, 1#8⟩, _, by framecalc using hm5, fun m6 hm6 => ?_⟩
    rw [ite_eq_right (by decide),
      show lkIncRcN ⟨0#32, 32#16, 2#8, 1#8⟩ 1 = ⟨0#32, 32#16, 2#8, 1#8⟩ from rfl] at hm6
    first
    | (refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, _, by framecalc using hm6, fun m7 hm7 => ?_⟩
       rw [show lkIncRcN ⟨0#32, 16#16, 1#8, 1#8⟩ 1 = ⟨0#32, 16#16, 1#8, 1#8⟩ from rfl] at hm7)
    | (refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, _, by framecalc using hm6, fun m7 hm7 => ?_⟩
       rw [show lkIncRcN ⟨0#32, 16#16, 1#8, 2#8⟩ 1 = ⟨0#32, 16#16, 1#8, 2#8⟩ from rfl] at hm7)
    refine ⟨by unfold nvSeqStaticMem; framecalc using hm7, fun m8 hm8 => ?_⟩
    rw [ite_eq_right (by decide)]; exact hCont m8 (by unfold nvSeqStateMem; framecalc using hm8)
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
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem at hMem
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
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem at hMem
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
        rw [ite_eq_right (by decide : ¬ (1#64 : BitVec 64) = 0#64),
          ite_eq_right (by intro h; rw [hEq, ite_eq_left rfl] at h
                           exact hneNm (Option.some.inj h.2.2)), hG2]; rfl
      · dsimp only [lkEnvFindInsertSlot]; rw [hG1]; dsimp only [sl4]
        rw [ite_eq_right (by decide : ¬ (1#64 : BitVec 64) = 0#64),
          ite_eq_right (by decide : ¬ ((1#64 : BitVec 64) = 2#64 ∧ (4#64 : BitVec 64) = 4#64)),
          hG2]; rfl
    · have hG1 : (nvSlots0.set i4.toNat sl4)[iOk.toNat]? = some ⟨0#64, 0#64, 0#64, 0#64⟩ := by
        rw [List.getElem?_set_ne (Ne.symm hEq), nv_slot0 hltOk]
      exact ⟨by dsimp only [lkEnvFindSlot]; rw [hG1]; rfl,
             iOk, by dsimp only [lkEnvFindInsertSlot]; rw [hG1]; rfl⟩
  obtain ⟨hFindOk, dst5, hIns5⟩ := hProbe4
  refine nv_cval_fwd hS (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hLen4 (nv_upName_trueOk hS)
    (hMeta4 m (nv_upName_idBool hS)) hFindOk fun m2 hm2 => ?_
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps]
  unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem at hm2
  refine ⟨0xA010#64, 0x8000#64, 0#32, _, by framecalc using hm2, fun mw2b hmw2b => ?_⟩
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨_, by framecalc using hmw2b⟩, ?_⟩)))
  dsimp only; refine ⟨0#32, _, by framecalc using hmw2b, ?_⟩; rw [ite_eq_right (by decide)]
  simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, decide_true,
    Bool.true_eq_false, ↓reduceIte]
  have hm2b : (nvSeqStateMem 1#64 4#64 nvSlots4 ⋆ R) mw2b := by
    unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem lkEnvFullMem lkEnvStructMem
    framecalc using hmw2b
  exact nv_val_fwd hm2b (Or.inr ⟨rfl, rfl, rfl, rfl⟩) fun m4 hm4 =>
    nv_store_fwd hm4 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hLen4 (nv_upName_trueOk hm4)
      (hMeta4 m4 (nv_upName_idBool hm4)) hFindOk hIns5 fun m8 hm8 =>
      hCont m8 _ (by rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide,
                         show (4#64 : BitVec 64) + 1#64 = 5#64 by decide] at hm8; exact hm8)
private def nv5Decls : List (BitVec 64 × LkDecl) :=
  [ (0x4100#64, nvDecl1), (0x4200#64, nvDecl2), (0x4300#64, nvDecl3)
  , (0x4400#64, nvDecl4), (0x4500#64, nvDecl5) ]
private theorem nv_denEnv_of_ver {ver : BitVec 64} {m : Mem 64} {Rf : Mem 64 → Prop}
    (h : (cell64 (0x3000#64 + 40#64) ver ⋆ cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m) :
    (ver = 0#64 → nvSeqDen.denEnv m 0x3000#64 {}) ∧
    (ver = 1#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv1) ∧
    (ver = 2#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv2) ∧
    (ver = 3#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv3) ∧
    (ver = 4#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv4) ∧
    (ver = 5#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv5) := by
  have hUp : ∃ R1, (cell64 (0x3000#64 + 48#64) 0#64 ⋆ R1) m := ⟨_, by framecalc using h⟩
  have hVr : ∃ R1, (cell64 (0x3000#64 + 40#64) ver ⋆ R1) m := ⟨_, by framecalc using h⟩
  exact ⟨fun e => ⟨rfl, hUp, Or.inl ⟨rfl, e ▸ hVr⟩⟩,
    fun e => ⟨rfl, hUp, Or.inr (Or.inl ⟨rfl, e ▸ hVr⟩)⟩,
    fun e => ⟨rfl, hUp, Or.inr (Or.inr (Or.inl ⟨rfl, e ▸ hVr⟩))⟩,
    fun e => ⟨rfl, hUp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e ▸ hVr⟩)))⟩,
    fun e => ⟨rfl, hUp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e ▸ hVr⟩))))⟩,
    fun e => ⟨rfl, hUp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e ▸ hVr⟩))))⟩⟩
private theorem nv_denEnv_of_state {len ver : BitVec 64} {slots : List LkEnvSlot}
    {m : Mem 64} {R : Mem 64 → Prop} (hMem : (nvSeqStateMem len ver slots ⋆ R) m) :
    (ver = 0#64 → nvSeqDen.denEnv m 0x3000#64 {}) ∧
    (ver = 1#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv1) ∧
    (ver = 2#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv2) ∧
    (ver = 3#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv3) ∧
    (ver = 4#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv4) ∧
    (ver = 5#64 → nvSeqDen.denEnv m 0x3000#64 nvLkEnv5) :=
  nv_denEnv_of_ver (by unfold nvSeqStateMem lkEnvFullMem at hMem; framecalc using hMem)
private theorem nv_hdr_eq_of_mem {a : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr a h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr a h2 ⋆ R2) m) : h1 = h2 := by
  rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm1 hm2
  have hw := cell64_val_eq hm1 hm2
  have hEq := congrArg LeanObjHdr.fromWord hw
  simpa only [LeanObjHdr.fromWord_toWord] using hEq
-- Strengthen `lk_env_add_decl` on steps 1, 2, 3 (`inductDecl` at `0x4100`, `0x4200`, `0x4300`):
private theorem nv_strengthen_ind_step {ver declPtr : BitVec 64} {m : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i32]} {P : Mem 64 → Prop}
    (hMem : (nvSeqStateMem 0#64 ver nvSlots0 ⋆ R) m)
    (hCase : (declPtr = 0x4100#64 ∧ ver = 0#64) ∨
             (declPtr = 0x4200#64 ∧ ver = 1#64) ∨
             (declPtr = 0x4300#64 ∧ ver = 2#64))
    (hPost : ∀ m', (∃ Rf, (cell64 (0x3000#64 + 40#64) (ver + 1#64) ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m') → P m')
    (hPre : lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, declPtr, 1#32, 0x7000#64, ()) m Q (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, declPtr, 1#32, 0x7000#64, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → P m')) (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  have hNe0 : declPtr ≠ 0#64 ∧ isTaggedScalar declPtr = false := by
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hHdr0 : ∃ Rh0, (LeanObjHdr.bytesRep.atPtr declPtr ⟨0#32, 24#16, 3#8, 6#8⟩ ⋆ Rh0) m := by
    unfold nvSeqStateMem nvSeqStaticMem at hMem
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, by framecalc using hMem⟩
  rcases hHdr0 with ⟨Rh0, hmH0⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  rw [ite_eq_right (by intro h; rcases h with h | h | h; cases h; cases h; exact hNe0.1 h),
      ite_eq_right (by rw [hNe0.2]; decide)] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩
  have rflHdr := nv_hdr_eq_of_mem hmH hmH0; subst rflHdr
  refine ⟨⟨0#32, 24#16, 3#8, 6#8⟩, Rh, hmH, ?_⟩
  rw [ite_eq_right (by decide : ¬ (6#8 : BitVec 8).setWidth 32 = 4#32),
      ite_eq_right (by rw [hNe0.2]; decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  dsimp only [lkTcAddInductiveSpec] at hbr ⊢; rw [ite_eq_right (by decide)] at hbr ⊢
  rcases hbr with ⟨indFn, Ri, hmi, hbr1⟩
  have rflInd : indFn = 0xA020#64 := by
    unfold nvSeqStateMem nvSeqStaticMem lkAddDeclTcOpsMem at hMem
    exact cell64_val_eq hmi
      (show (cell64 (0x7000#64 + 32#64) 0xA020#64 ⋆ _) m by framecalc using hMem)
  subst rflInd; refine ⟨0xA020#64, Ri, hmi, ?_⟩; rw [ite_eq_right (by decide)] at hbr1 ⊢
  rcases hbr1 with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  refine ⟨tcCtx, oldE, R1, hm1, fun mw hmw => ?_⟩
  have hPsiCall := hk1 mw hmw
  rcases hPsiCall with ⟨_, _, _, h1, h2, h3, ver', Rf, hmV, hCase', hkV⟩ |
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> try (cases h0; done)
  have rflVer : ver' = ver := by
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rcases hCase' with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> first | rfl | cases h'
  subst ver'
  refine Or.inl ⟨rfl, rfl, rfl, h1, h2, h3, ver, Rf, hmV, hCase', fun m' hm' => ?_⟩
  have hRet := hkV m' hm'
  dsimp only at hRet ⊢
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at hRet ⊢
  rcases hRet with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
  by_cases heb : eb ≠ 0#32
  · rw [ite_eq_left heb] at hbr2 ⊢
    exact ⟨hQ2 false eb m' hbr2, fun h => absurd h heb⟩
  · rw [ite_eq_right heb] at hbr2 ⊢
    exact ⟨hQ2 true 0#32 m' hbr2, fun _ => hPost m' ⟨Rf, hm'⟩⟩
-- Read-only-prefix + `lkEnvInsertCoreSpec` strengthening for `d4` (`idBool`) and `d5` (`true_ok`):
private theorem nv_strengthen_env_insert_core {len ver ciPtr : BitVec 64} {m : Mem 64}
    {Rh : Mem 64 → Prop} {Q : Post [i32]} {P : Mem 64 → Prop}
    (hEnvCells : (cell64 (0x3000#64 + 8#64) 4#64 ⋆ cell64 (0x3000#64 + 16#64) len ⋆
      cell64 (0x3000#64 + 24#64) 0#64 ⋆ cell64 (0x3000#64 + 40#64) ver ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rh) m)
    (hLen : len = 0#64 ∨ len = 1#64)
    (hPost : ∀ m', (∃ Rf, (cell64 (0x3000#64 + 40#64) (ver + 1#64) ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m') → P m')
    (hSpec : lkEnvInsertCoreSpec (0x1000#64, 0x2000#64, 0x3000#64, ciPtr, 0#32, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvInsertCoreSpec (0x1000#64, 0x2000#64, 0x3000#64, ciPtr, 0#32, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → P m')) (fun _ _ _ _ => False) := by
  have hNe0 : ∀ {rc : BitVec 32}, rc ≠ 0#32 → ∀ m', Q (rc, ()) m' →
      Q (rc, ()) m' ∧ (rc = 0#32 → P m') := fun hne _ hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkEnvInsertCoreSpec] at hSpec ⊢
  by_cases hci : ciPtr = 0#64 ∨ isTaggedScalar ciPtr = true
  · rw [ite_eq_left hci] at hSpec ⊢; exact hNe0 (by decide) m hSpec
  rw [ite_eq_right hci] at hSpec ⊢
  -- Unfold `lkCinfoKindSpec` and `lkCinfoCValFieldSpec 0` (both preserve `m`!):
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hSpec ⊢
  have hns : isTaggedScalar ciPtr = false := Bool.eq_false_iff.mpr fun h => hci (Or.inr h)
  rw [hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rk, hmk, h1⟩; refine ⟨hdr, Rk, hmk, ?_⟩
  by_cases h7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left h7] at h1 ⊢; exact hNe0 (by decide) m h1
  rw [ite_eq_right h7] at h1 ⊢
  dsimp only [lkCinfoCValFieldSpec] at h1 ⊢
  rcases h1 with ⟨v0, cv0, nm0, r1, r2, r3, hm1, hm2, hm3, h2⟩
  refine ⟨v0, cv0, nm0, r1, r2, r3, hm1, hm2, hm3, ?_⟩
  by_cases hnm : nm0 = 0#64
  · rw [ite_eq_left hnm] at h2 ⊢; exact hNe0 (by decide) m h2
  rw [ite_eq_right hnm] at h2 ⊢
  rcases h2 with ⟨qnm, es, cap, len', tombs, qi, tl, ver', upEnv, upGen, slots, R2, hUp, hmEnv, h3⟩
  have hEqC : ∀ {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ R1) m → (cell64 a v2 ⋆ R2) m → v1 = v2 := cell64_val_eq
  have hmE : (lkEnvFullMem 0x3000#64 es cap len' tombs qi tl ver' upEnv upGen ⋆
      ((if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R2)) m := by
    framecalc using hmEnv
  unfold lkEnvFullMem lkEnvStructMem at hmE
  have rflCap : cap = 4#64 := hEqC (by framecalc using hmE) (by framecalc using hEnvCells)
  have rflLen : len' = len := hEqC (by framecalc using hmE) (by framecalc using hEnvCells)
  have rflTomb : tombs = 0#64 := hEqC (by framecalc using hmE) (by framecalc using hEnvCells)
  have rflVer : ver' = ver := hEqC (by framecalc using hmE) (by framecalc using hEnvCells)
  have rflUp : upEnv = 0#64 := hEqC (by framecalc using hmE) (by framecalc using hEnvCells)
  subst cap; subst len'; subst tombs; subst ver'; subst upEnv
  refine ⟨qnm, es, 4#64, len, 0#64, qi, tl, ver, 0#64, upGen, slots, R2, hUp, hmEnv, ?_⟩
  have hNoReh : ((4#64 : BitVec 64) * 3#64).ult ((len + 0#64 + 1#64) * 4#64) = false := by
    rcases hLen with rfl | rfl <;> decide
  have hAfter : ∀ hA : lkEnvInsertAfterLocalSpec 0x1000#64 0x3000#64 ciPtr nm0 qnm.hash 0#32
      es 4#64 len 0#64 qi tl ver 0#64 upGen slots R2 m Q,
      lkEnvInsertAfterLocalSpec 0x1000#64 0x3000#64 ciPtr nm0 qnm.hash 0#32
        es 4#64 len 0#64 qi tl ver 0#64 upGen slots R2 m
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → P m')) := by
    intro hA; dsimp only [lkEnvInsertAfterLocalSpec] at hA ⊢
    rw [ite_eq_right (by decide : ¬ (0#32 = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64)),
        ite_eq_right (by decide : ¬ (4#64 : BitVec 64) = 0#64),
        ite_eq_right (by rw [hNoReh]; decide)] at hA ⊢
    dsimp only [lkEnvInsertPhase2Spec] at hA ⊢
    rcases hA with ⟨h1', h2', h3', h4', h5', hbr'⟩
    refine ⟨h1', h2', h3', h4', h5', ?_⟩
    cases hIns : lkEnvFindInsertSlot slots (4#64 - 1#64) (qnm.hash &&& (4#64 - 1#64)) 4#64 4#64
        (4#64 : BitVec 64).toNat with
    | none => rw [hIns] at hbr'; exact hNe0 (by decide) m hbr'
    | some p =>
      rw [hIns] at hbr'; rcases p with ⟨dst, reused⟩
      intro m0 hm0
      refine lkIncSpec_mono _ _ _ _ _ _ (hbr' m0 hm0) fun () m1 h1' =>
        lkIncSpec_mono _ _ _ _ _ _ h1' fun () m2 ⟨hm2, hk2⟩ => ⟨hm2, fun m3 hm3 =>
          ⟨hk2 m3 hm3, fun _ => hPost m3 ⟨lkEnvStructMem 0x3000#64 es 4#64 (len + 1#64)
            (if reused = true then 0#64 - 1#64 else 0#64) qi tl ⋆ cell64 (0x3000#64 + 56#64) upGen ⋆
            lkEnvSlots es (slots.set dst.toNat ⟨nm0, qnm.hash, ciPtr, 1#64⟩) ⋆ R2, by
            unfold lkEnvFullMem at hm3; framecalc using hm3⟩⟩⟩
  by_cases hne : (4#64 : BitVec 64) ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hne] at h3 ⊢
    rcases h3 with ⟨kns, hc1, hc2, hc3, hMeta, hFind⟩
    refine ⟨kns, hc1, hc2, hc3, hMeta, ?_⟩
    cases hf : lkEnvFindSlot slots kns qnm.hash qnm (4#64 - 1#64) (qnm.hash &&& (4#64 - 1#64))
        (4#64 : BitVec 64).toNat with
    | some j => rw [hf] at hFind; dsimp only at hFind ⊢; exact hNe0 (by decide) m hFind
    | none => rw [hf] at hFind; exact hAfter hFind
  · rw [ite_eq_right hne] at h3 ⊢; exact hAfter h3
private theorem nv_checkVal_post {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {cvalPtr valPtr len ver : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hCase : (valPtr = 0x44C0#64 ∧ len = 0#64 ∧ ver = 3#64) ∨
             (valPtr = 0x45C0#64 ∧ len = 1#64 ∧ ver = 4#64))
    (hErr : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', (∃ Rh, (cell64 (0x3000#64 + 8#64) 4#64 ⋆ cell64 (0x3000#64 + 16#64) len ⋆
      cell64 (0x3000#64 + 24#64) 0#64 ⋆ cell64 (0x3000#64 + 40#64) ver ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rh) m') → Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (hSpec : lkLeanCheckValHasTypeSpec (nvSeqPsi RoState.empty) S_st
      (0x1000#64, 0x3000#64, cvalPtr, valPtr, 1#32, 0x7000#64, ()) m Q1 (fun _ _ _ _ => False)) :
    lkLeanCheckValHasTypeSpec (nvSeqPsi RoState.empty) S_st
      (0x1000#64, 0x3000#64, cvalPtr, valPtr, 1#32, 0x7000#64, ()) m Q2
      (fun _ _ _ _ => False) := by
  dsimp only [lkLeanCheckValHasTypeSpec] at hSpec ⊢
  by_cases h0 : 0x1000#64 = 0#64 ∨ 0x3000#64 = 0#64 ∨ cvalPtr = 0#64 ∨
      isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, ite_eq_right (by decide : ¬ (0x7000#64 : BitVec 64) = 0#64)] at hSpec ⊢
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩; refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkExprFlags_err_ne_zero hStM hErr (fun m1 ⟨lpsP, Rl, hml, tyP, Rt, hmt, h3⟩ => ?_) hbr
  refine ⟨lpsP, Rl, hml, tyP, Rt, hmt, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h3 ⊢
  rcases h3 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩; refine ⟨fn1, tc1, oe1, R1, hm1, fun mw1 hmw1 => ?_⟩
  have hPsi1 := hk1 mw1 hmw1
  rcases hPsi1 with ⟨_, ha, hb, _⟩ | ⟨rfl, _, _, h1, h2, h3', h4', h5', hbr1⟩ |
    ⟨_, _, _, _, _, _, hv1, _⟩ | ⟨_, ha, _⟩ | ⟨_, ha, hb, _⟩
  · cases hb
  · dsimp only at h1 h2 h3' h4' h5' hbr1
    refine Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, h2, h3', h4', h5', ?_⟩)
    let afterP (Q : Post [.bool, i32]) (r1 : BitVec 64) (m2 : Mem 64) : Prop :=
      ∃ e1 R2, (cell (t := i32) (0x7000#64 + 48#64) e1 ⋆ R2) m2 ∧
        if e1 ≠ 0#32 ∨ r1 = 0#64 then
          if r1 ≠ 0#64 then lkCps lkDecCoreSpec (0x1000#64, r1, ())
            (fun _ m3 => Q (false, if e1 ≠ 0#32 then e1 else 13#32, ()) m3) m2
          else Q (false, if e1 ≠ 0#32 then e1 else 13#32, ()) m2
        else lkExpBoolCps (lkTcIsDefEqSpec (nvSeqPsi RoState.empty))
          (0x1000#64, 0x7000#64, 0x3000#64, 1#32, r1, tyP, ())
          (fun e m3 => lkCps lkDecCoreSpec (0x1000#64, r1, ()) (fun _ m4 => Q (false, e, ()) m4) m3)
          (fun b m3 => lkCps lkDecCoreSpec (0x1000#64, r1, ())
            (fun _ m4 => if b = false then Q (false, 3#32, ()) m4 else Q (true, 0#32, ()) m4) m3) m2
    have hAfterCheck : ∀ {r1 : BitVec 64} {m2 : Mem 64},
        (r1 = 3#64 ∧ len = 0#64 ∧ ver = 3#64 ∨ r1 = 5#64 ∧ len = 1#64 ∧ ver = 4#64) →
        afterP Q1 r1 m2 → afterP Q2 r1 m2 := by
      intro r1 m2 hr1C ⟨e1, R2, hm2, hbr2⟩; refine ⟨e1, R2, hm2, ?_⟩
      by_cases hb1 : e1 ≠ 0#32 ∨ r1 = 0#64
      · rw [ite_eq_left hb1] at hbr2 ⊢
        have hec : (if e1 ≠ 0#32 then e1 else 13#32) ≠ 0#32 := by
          by_cases h : e1 ≠ 0#32; · rwa [ite_eq_left h]
          · rw [ite_eq_right h]; decide
        by_cases hr1 : r1 ≠ 0#64
        · rw [ite_eq_left hr1] at hbr2 ⊢
          exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m3 hq => hErr _ m3 hec hq
        · rw [ite_eq_right hr1] at hbr2 ⊢; exact hErr _ m2 hec hbr2
      rw [ite_eq_right hb1] at hbr2 ⊢
      dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps] at hbr2 ⊢
      rcases hbr2 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
      refine ⟨fn2, tc2, oe2, R3, hm3, fun mw2 hmw2 => ?_⟩
      rcases hk2 mw2 hmw2 with ⟨_, ha2, _⟩ | ⟨_, _, hb2, _⟩ | ⟨_, _, hb2, _⟩ | ⟨_, ha2, _⟩ |
        ⟨rfl, _, _, g1, g2, g3, g4, gbr, gq⟩
      · cases ha2
      · cases hb2
      · cases hb2
      · cases ha2
      · dsimp only at g1 g2 g3 g4 gbr
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, g1, g2, g3, g4, gbr, ?_⟩)))
        dsimp only at gq ⊢
        rcases gq with ⟨e2, R4, hm4, gq2⟩; refine ⟨e2, R4, hm4, ?_⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at gq2 ⊢
          exact lkCps_mono lkDecCoreSpec_mono gq2 fun _ m4 hq => hErr e2 m4 he2 hq
        rw [ite_eq_right he2] at gq2 ⊢
        simp only [ne_eq, show (1#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, decide_true,
          Bool.true_eq_false, ↓reduceIte] at gq2 ⊢
        rcases hr1C with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rcases gbr with ⟨⟨Ri, hmi⟩, _, _⟩ | ⟨_, hne, _⟩
          · exact Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                             exact hOk mw2 ⟨Ri, hmi⟩ (lkDecCoreSpec_tagged_elim (by decide) gq2))
          · cases hne
        · rcases gbr with ⟨_, hne, _⟩ | ⟨⟨Ri, hmi⟩, _, _⟩
          · cases hne
          · exact Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
                             exact hOk mw2 ⟨Ri, hmi⟩ (lkDecCoreSpec_tagged_elim (by decide) gq2))
    rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases hbr1 with ⟨hv3, ⟨he, _⟩ | ⟨he, hq⟩⟩ | ⟨_, ⟨he, _⟩ | ⟨he, _⟩⟩ <;> try cases he
      exact Or.inl ⟨hv3, Or.inr ⟨rfl, hAfterCheck (Or.inl ⟨rfl, rfl, rfl⟩) hq⟩⟩
    · rcases hbr1 with ⟨_, ⟨he, _⟩ | ⟨he, _⟩⟩ | ⟨hv4, ⟨he, _⟩ | ⟨he, hq⟩⟩ <;> try cases he
      exact Or.inr ⟨hv4, Or.inr ⟨rfl, hAfterCheck (Or.inr ⟨rfl, rfl, rfl⟩) hq⟩⟩
  · dsimp only at hv1; rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hv1
  · cases ha
  · cases hb
private theorem nv_storeConst_strengthen {len ver ciPtr : BitVec 64} {m : Mem 64}
    {Rh : Mem 64 → Prop} {Q1 Q2 : Post [.bool, i32]} {P : Mem 64 → Prop}
    (hCells : (cell64 (0x3000#64 + 8#64) 4#64 ⋆ cell64 (0x3000#64 + 16#64) len ⋆
      cell64 (0x3000#64 + 24#64) 0#64 ⋆ cell64 (0x3000#64 + 40#64) ver ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rh) m)
    (hLen : len = 0#64 ∨ len = 1#64)
    (hPost : ∀ m', (∃ Rf, (cell64 (0x3000#64 + 40#64) (ver + 1#64) ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m') → P m')
    (hErr : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ m', Q1 (true, 0#32, ()) m' → P m' → Q2 (true, 0#32, ()) m')
    (hSpec : lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty) "lk_env_set_const" t4 [i32])
      (0x1000#64, 0x2000#64, 0x3000#64, ciPtr, 1#32, ()) m Q1 (fun _ _ _ _ => False)) :
    lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty) "lk_env_set_const" t4 [i32])
      (0x1000#64, 0x2000#64, 0x3000#64, ciPtr, 1#32, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkEnvStoreConstSpec, cSpec, cCall] at hSpec ⊢; rw [ite_eq_left (by decide)] at hSpec ⊢
  rcases hSpec with ⟨Qb, hAdd, hQb⟩
  obtain ⟨Q4, hIns, hQ4⟩ := lkFullLayer3Base_unwrap_add_const hAdd
  have hIns2 := nv_strengthen_env_insert_core hCells hLen hPost hIns
  refine ⟨_, ⟨_, _, Or.inl (Or.inl (Or.inr (Or.inl (nv_addConst_has _ m _ _ hIns2)))),
    fun _ _ h => h, fun _ _ _ _ h => h⟩, ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m3 ⟨hq4, hp3⟩
  by_cases hrc : rc ≠ 0#32
  · have hqNe : lkQuotErrOfEnvRc rc ≠ 0#32 := by
      unfold lkQuotErrOfEnvRc; rw [ite_eq_right hrc]
      by_cases h2 : rc = 2#32; · rw [ite_eq_left h2]; decide
      rw [ite_eq_right h2]; by_cases h1 : rc = 1#32; · rw [ite_eq_left h1]; decide
      rw [ite_eq_right h1]; decide
    rw [ite_eq_left hrc]
    exact hErr (lkQuotErrOfEnvRc rc) m3 hqNe
      (by simpa [ite_eq_left hrc] using hQb _ _ (hQ4 _ _ hq4))
  · have h0 : rc = 0#32 := Classical.not_not.mp hrc; subst h0
    rw [ite_eq_right (by decide)]; exact hOk m3 (by simpa using hQb _ _ (hQ4 _ _ hq4)) (hp3 rfl)
private theorem nv_strengthen_defn_step {m : Mem 64} {R : Mem 64 → Prop} {Q : Post [i32]}
    {P : Mem 64 → Prop}
    (hMem : (nvSeqStateMem 0#64 3#64 nvSlots0 ⋆ R) m)
    (hPost : ∀ m', (∃ Rf, (cell64 (0x3000#64 + 40#64) 4#64 ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m') → P m')
    (hPre : lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4400#64, 1#32, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4400#64, 1#32, 0x7000#64, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → P m')) (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  unfold nvSeqStateMem nvSeqStaticMem at hMem
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩
  have rflHdr := nv_hdr_eq_of_mem hmH (show (LeanObjHdr.bytesRep.atPtr 0x4400#64
    ⟨0#32, 16#16, 1#8, 1#8⟩ ⋆ _) m by framecalc using hMem); subst rflHdr
  refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, Rh, hmH, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
  dsimp only [cSpec, cCall] at hbr ⊢; rcases hbr with ⟨Q2b, hbr, hQ2b⟩
  rw [lkQuotAddDeclCoreSteps_take22_18] at hbr ⊢
  obtain ⟨Q3, hDef, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _) hbr
  refine ⟨_, envFold_bind_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _) ?_, fun _ _ hx => hx⟩
  have hErr : ∀ e m', e ≠ 0#32 → Q3 (false, e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → P m') := fun e m' he hq =>
    ⟨hQ2 false e m' (hQ2b _ _ (hQ3 _ _ hq)), fun h => absurd h he⟩
  dsimp only [lkLeanAddDefnSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hDef ⊢
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hDef ⊢
  rcases hDef with ⟨hd2, Rh2, hm2, hDef1⟩
  have rflHd2 := nv_hdr_eq_of_mem hm2 (show (LeanObjHdr.bytesRep.atPtr 0x4400#64
    ⟨0#32, 16#16, 1#8, 1#8⟩ ⋆ _) m by framecalc using hMem); subst rflHd2
  refine ⟨⟨0#32, 16#16, 1#8, 1#8⟩, Rh2, hm2, ?_⟩; rw [ite_eq_right (by decide)] at hDef1 ⊢
  rcases hDef1 with ⟨dvP, Rdv, hmdv, cvP, Rcv, hmcv, valP, Rval, hmval, saf, Rsaf, hmsaf, hDef2⟩
  have rflDv : dvP = 0x4440#64 := cell64_val_eq hmdv (by framecalc using hMem); subst rflDv
  have rflCv : cvP = 0x4480#64 := cell64_val_eq hmcv (by framecalc using hMem); subst rflCv
  have rflVal : valP = 0x44C0#64 := cell64_val_eq hmval (by framecalc using hMem); subst rflVal
  have rflSaf : saf = 1#8 := Option.some.inj ((loadVal_cell (by decide) hmsaf).symm.trans
    (loadVal_cell (by decide)
      (show (cell (t := i8) (0x4440#64 + 40#64) 1#8 ⋆ _) m by framecalc using hMem)))
  subst rflSaf
  refine ⟨0x4440#64, Rdv, hmdv, 0x4480#64, Rcv, hmcv, 0x44C0#64, Rval, hmval, 1#8, Rsaf, hmsaf, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hDef2 ⊢
  have hStM : SpecMono (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty)
      "lk_expr_check_structural" t2 [i32]) :=
    fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩
  dsimp only [lkExpVoidCps, lkCps] at hDef2 ⊢
  refine lkLeanCheckConstantValSpec_err_ne_zero (nvSeqPsi_mono RoState.empty) hStM
    (fun e m' he hq => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 h1 => ?_) hDef2
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  refine nv_checkVal_post hStM (Or.inl ⟨rfl, rfl, rfl⟩) (fun e m' he hq => by
    simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq) (fun m2 ⟨_, hCells⟩ h2 => ?_) h1
  simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
  exact nv_storeConst_strengthen hCells (Or.inl rfl)
    (by simpa only [show (3#64 : BitVec 64) + 1#64 = 4#64 by decide] using hPost)
    (fun e m' he hq => hErr e m' he hq)
    (fun m' hq hp => ⟨hQ2 true 0#32 m' (hQ2b _ _ (hQ3 _ _ hq)), fun _ => hp⟩) h2
private theorem nv_strengthen_thm_step {m : Mem 64} {R : Mem 64 → Prop} {Q : Post [i32]}
    {P : Mem 64 → Prop}
    (hMem : (nvSeqStateMem 1#64 4#64 nvSlots4 ⋆ R) m)
    (hPost : ∀ m', (∃ Rf, (cell64 (0x3000#64 + 40#64) 5#64 ⋆
      cell64 (0x3000#64 + 48#64) 0#64 ⋆ Rf) m') → P m')
    (hPre : lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4500#64, 1#32, 0x7000#64, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddDeclIndFullEnv nvSeqGammaExt nvSeqPsi RoState.empty "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (0x1000#64, 0x2000#64, 0x3000#64, 0x4500#64, 1#32, 0x7000#64, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → P m')) (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lkAddDeclIndFullEnv_enter_add_decl ?_
  unfold nvSeqStateMem nvSeqStaticMem at hMem
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩
  have rflHdr := nv_hdr_eq_of_mem hmH (show (LeanObjHdr.bytesRep.atPtr 0x4500#64
    ⟨0#32, 16#16, 1#8, 2#8⟩ ⋆ _) m by framecalc using hMem); subst rflHdr
  refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, Rh, hmH, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  dsimp only [cSpec, cCall] at hbr ⊢; rcases hbr with ⟨Q2b, hbr, hQ2b⟩
  rw [lkQuotAddDeclCoreSteps_take22_19] at hbr ⊢
  obtain ⟨Q3, hThm, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _) hbr
  refine ⟨_, envFold_bind_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _) ?_, fun _ _ hx => hx⟩
  have hErr : ∀ e m', e ≠ 0#32 → Q3 (false, e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → P m') := fun e m' he hq =>
    ⟨hQ2 false e m' (hQ2b _ _ (hQ3 _ _ hq)), fun h => absurd h he⟩
  dsimp only [lkLeanAddThmSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hThm ⊢
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hThm ⊢
  rcases hThm with ⟨hd2, Rh2, hm2, hThm1⟩
  have rflHd2 := nv_hdr_eq_of_mem hm2 (show (LeanObjHdr.bytesRep.atPtr 0x4500#64
    ⟨0#32, 16#16, 1#8, 2#8⟩ ⋆ _) m by framecalc using hMem); subst rflHd2
  refine ⟨⟨0#32, 16#16, 1#8, 2#8⟩, Rh2, hm2, ?_⟩; rw [ite_eq_right (by decide)] at hThm1 ⊢
  rcases hThm1 with ⟨tvP, Rtv, hmtv, hThm2⟩
  have rflTv : tvP = 0x4540#64 := cell64_val_eq hmtv (by framecalc using hMem); subst rflTv
  refine ⟨0x4540#64, Rtv, hmtv, ?_⟩
  rw [ite_eq_left (by decide), ite_eq_right (by decide)] at hThm2 ⊢
  rcases hThm2 with ⟨ipFn, Rip, hmip, hThm3⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip : ipFn = 0#64
  · rw [ite_eq_left hip] at hThm3 ⊢; exact hErr 13#32 m (by decide) hThm3
  rw [ite_eq_right hip] at hThm3 ⊢
  rcases hThm3 with ⟨cvP, Rcv, hmcv, tyP, Rty, hmty, valP, Rval, hmval, hThm4⟩
  have rflCv : cvP = 0x4580#64 := cell64_val_eq hmcv (by framecalc using hMem); subst rflCv
  have rflTy : tyP = 0x45E0#64 := cell64_val_eq hmty (by framecalc using hMem); subst rflTy
  have rflVal : valP = 0x45C0#64 := cell64_val_eq hmval (by framecalc using hMem); subst rflVal
  refine ⟨0x4580#64, Rcv, hmcv, 0x45E0#64, Rty, hmty, 0x45C0#64, Rval, hmval, ?_⟩
  have hStM : SpecMono (cSpec (lkFullLayer3Base nvSeqGammaExt nvSeqPsi RoState.empty)
      "lk_expr_check_structural" t2 [i32]) :=
    fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩
  dsimp only [lkExpVoidCps, lkCps] at hThm4 ⊢
  refine lkLeanCheckConstantValSpec_err_ne_zero (nvSeqPsi_mono RoState.empty) hStM
    (fun e m' he hq => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 h1 => ?_) hThm4
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps] at h1 ⊢
  rcases h1 with ⟨fnP, tcP, oeP, RP, hmP, hkP⟩; refine ⟨fnP, tcP, oeP, RP, hmP, fun mwP hmwP => ?_⟩
  refine nvSeqPsi_mono RoState.empty _ _ _ _ _ _ _ (hkP mwP hmwP)
    fun ⟨rP, ⟨⟩⟩ m2 ⟨eP, ReP, hmeP, hbrP⟩ => ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32
  · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
  rw [ite_eq_right heP] at hbrP ⊢
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    exact hErr 12#32 m2 (by decide) hbrP
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  refine nv_checkVal_post hStM (Or.inr ⟨rfl, rfl, rfl⟩) (fun e m' he hq => by
    simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq) (fun m3 ⟨_, hCells⟩ h3 => ?_) hbrP
  simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
  exact nv_storeConst_strengthen hCells (Or.inr rfl)
    (by simpa only [show (4#64 : BitVec 64) + 1#64 = 5#64 by decide] using hPost)
    (fun e m' he hq => hErr e m' he hq)
    (fun m' hq hp => ⟨hQ2 true 0#32 m' (hQ2b _ _ (hQ3 _ _ hq)), fun _ => hp⟩) h3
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
`WFStd3B (≤ 8)`, `TrEnv'`, and `¬ ∃ p, HasTypeB ... (.const stdFalseName [])`! -/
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
  have hDen0 : nvSeqDen.denEnv m0 0x3000#64 {} := (nv_denEnv_of_state hMem0).1 rfl
  have hPre : LkAddDeclSeqPreB nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs
      0x1000#64 0x2000#64 0x3000#64 0x7000#64
      (fun _ (rc, ()) _ => rc = 0#32)
      (fun mEnd => ∃ slots5, (nvSeqStateMem 2#64 5#64 slots5 ⋆ R) mEnd)
      nv5Decls VBudget.empty {} cicEmpty m0 := by
    refine ⟨rfl, ⟨nvSeq_tcSound_step trEnv'_empty, fun _ hP =>
      nv_strengthen_ind_step hMem0 (Or.inl ⟨rfl, rfl⟩) (fun m1 ⟨_, h1⟩ => by
        rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide] at h1
        exact Or.inl ⟨nvLkEnv1, vFalseDecl, fun _ => True, rfl, (nv_denEnv_of_ver h1).2.1 rfl,
          nv_addInduct_step1.1, nv_addInduct_step1.2, nv_false_wfb, nv_false_hooks⟩) hP⟩, ?_⟩
    refine nv_ind_add_decl_step hMem0 (Or.inl ⟨rfl, rfl⟩) fun m1 hm1 =>
      ⟨rfl, fun _ bud1 lk1 env1 hD1 ho1 => ?_⟩
    rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide] at hm1
    have rflLk1 := (nvDenEnv_ver_eq hD1
      (by unfold nvSeqStateMem lkEnvFullMem at hm1; framecalc using hm1)).2.1 rfl
    subst rflLk1
    refine ⟨rfl, ⟨nvSeq_tcSound_step ho1.2.1, fun _ hP =>
      nv_strengthen_ind_step hm1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun m2 ⟨_, h2⟩ => by
        rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at h2
        exact Or.inl ⟨nvLkEnv2, vTrueDecl, fun _ => True, rfl, (nv_denEnv_of_ver h2).2.2.1 rfl,
          (nv_addInduct_step2 ho1.2.2.1).1, (nv_addInduct_step2 ho1.2.2.1).2,
          nv_true_wfb ho1.2.2.1, nv_true_hooks⟩) hP⟩, ?_⟩
    refine nv_ind_add_decl_step hm1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun m2 hm2 =>
      ⟨rfl, fun _ bud2 lk2 env2 hD2 ho2 => ?_⟩
    rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at hm2
    have rflLk2 := (nvDenEnv_ver_eq hD2
      (by unfold nvSeqStateMem lkEnvFullMem at hm2; framecalc using hm2)).2.2.1 rfl
    subst rflLk2
    refine ⟨rfl, ⟨nvSeq_tcSound_step ho2.2.1, fun _ hP =>
      nv_strengthen_ind_step hm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun m3 ⟨_, h3⟩ => by
        rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide] at h3
        exact Or.inl ⟨nvLkEnv3, vBoolDecl, fun _ => True, rfl, (nv_denEnv_of_ver h3).2.2.2.1 rfl,
          (nv_addInduct_step3 ho2.2.2.1).1, (nv_addInduct_step3 ho2.2.2.1).2,
          nv_bool_wfb ho2.2.2.1, nv_bool_hooks⟩) hP⟩, ?_⟩
    refine nv_ind_add_decl_step hm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) fun m3 hm3 =>
      ⟨rfl, fun _ bud3 lk3 env3 hD3 ho3 => ?_⟩
    rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide] at hm3
    have rflLk3 := (nvDenEnv_ver_eq hD3
      (by unfold nvSeqStateMem lkEnvFullMem at hm3; framecalc using hm3)).2.2.2.1 rfl
    subst rflLk3
    obtain ⟨hAdd4, htrT4, htrV4, hTy4, hVal4, hWfT4, hWfV4, hUT4, hUV4, hB4⟩ :=
      nv_idBool_typing (bud := bud3) ho3.2.1
    refine ⟨⟨rfl, nv_idBool_hooks⟩, ⟨nvSeq_tcSound_step ho3.2.1, fun _ hP =>
      nv_strengthen_defn_step hm3 (fun m4 ⟨_, h4⟩ =>
        ⟨nvLkEnv4, nvVIdBoolTy, nvVIdBoolVal, .succ .zero, fun _ => bud3.okConst vNameBool [],
          (nv_denEnv_of_ver h4).2.2.2.2.1 rfl, List.nodup_nil, hAdd4, htrT4, htrV4, hTy4, hVal4,
          hWfT4, hWfV4, hUT4, hUV4, hB4⟩) hP⟩, ?_⟩
    refine nv_defn_add_decl_step hm3 fun m4 hm4 => ⟨rfl, fun _ bud4 lk4 env4 hD4 ho4 => ?_⟩
    have rflLk4 := (nvDenEnv_ver_eq hD4
      (by unfold nvSeqStateMem lkEnvFullMem at hm4; framecalc using hm4)).2.2.2.2.1 rfl
    subst rflLk4
    obtain ⟨hAdd5, htrT5, htrV5, hTy5, hVal5, hWfT5, hWfV5, hUT5, hUV5, hB5⟩ :=
      nv_trueOk_typing (bud := bud4) ho4.2.1
    refine ⟨nv_trueOk_hooks, ⟨nvSeq_tcSound_step ho4.2.1, fun _ hP =>
      nv_strengthen_thm_step hm4 (fun m5 ⟨_, h5⟩ =>
        ⟨nvLkEnv5, .const vNameTrue [], .const vNameTrueIntro [],
          fun _ => bud4.okConst vNameTrueIntro [], (nv_denEnv_of_ver h5).2.2.2.2.2 rfl,
          List.nodup_nil, hAdd5, htrT5, htrV5, hTy5, hVal5, hWfT5, hWfV5, hUT5, hUV5, hB5⟩) hP⟩,
      ?_⟩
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
the same 5-declaration sequence from empty `LkEnv`/`CicEnv.empty`, proving `WFStd3StdHooks`,
`WFStd3`, `TrEnvStd3`, and `¬ ∃ p, env'.HasType 0 [] p (.const stdFalseName [])`! -/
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
  have hDen0 : nvSeqDen.denEnv m0 0x3000#64 {} := (nv_denEnv_of_state hMem0).1 rfl
  have hTcU : ∀ {env : CicEnv} {lkenv : LkEnv}, TrEnv' lkenv env →
      TcSoundOps nvSeqDen nvSeqAddrs (nvSeqPsi RoState.empty) env lkenv 0x3000#64 := fun htr =>
    let ⟨_, h⟩ := nvSeq_tcSound_step (bud := VBudget.empty) htr; h.toTcSoundOps
  have hPre : LkAddDeclSeqPreU nvSeqGammaExt nvSeqPsi RoState.empty nvSeqDen nvSeqAddrs
      0x1000#64 0x2000#64 0x3000#64 0x7000#64
      (fun _ (rc, ()) _ => rc = 0#32)
      (fun mEnd => ∃ slots5, (nvSeqStateMem 2#64 5#64 slots5 ⋆ R) mEnd)
      nv5Decls {} cicEmpty m0 := by
    refine ⟨rfl, ⟨hTcU trEnv'_empty, fun _ hP =>
      nv_strengthen_ind_step hMem0 (Or.inl ⟨rfl, rfl⟩) (fun m1 ⟨_, h1⟩ => by
        rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide] at h1
        exact Or.inl ⟨nvLkEnv1, vFalseDecl, rfl, (nv_denEnv_of_ver h1).2.1 rfl,
          nv_addInduct_step1.1, nv_addInduct_step1.2, .induct nv_false_wf, nv_false_hooks⟩) hP⟩,
      ?_⟩
    refine nv_ind_add_decl_step hMem0 (Or.inl ⟨rfl, rfl⟩) fun m1 hm1 =>
      ⟨rfl, fun _ lk1 env1 hD1 ho1 => ?_⟩
    rw [show (0#64 : BitVec 64) + 1#64 = 1#64 by decide] at hm1
    have rflLk1 := (nvDenEnv_ver_eq hD1
      (by unfold nvSeqStateMem lkEnvFullMem at hm1; framecalc using hm1)).2.1 rfl
    subst rflLk1
    refine ⟨rfl, ⟨hTcU ho1.2.2.1.toTrEnv', fun _ hP =>
      nv_strengthen_ind_step hm1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun m2 ⟨_, h2⟩ => by
        rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at h2
        exact Or.inl ⟨nvLkEnv2, vTrueDecl, rfl, (nv_denEnv_of_ver h2).2.2.1 rfl,
          (nv_addInduct_step2 ho1.2.2.2.1).1, (nv_addInduct_step2 ho1.2.2.2.1).2,
          .induct (nv_true_wf ho1.2.2.2.1), nv_true_hooks⟩) hP⟩, ?_⟩
    refine nv_ind_add_decl_step hm1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun m2 hm2 =>
      ⟨rfl, fun _ lk2 env2 hD2 ho2 => ?_⟩
    rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at hm2
    have rflLk2 := (nvDenEnv_ver_eq hD2
      (by unfold nvSeqStateMem lkEnvFullMem at hm2; framecalc using hm2)).2.2.1 rfl
    subst rflLk2
    refine ⟨rfl, ⟨hTcU ho2.2.2.1.toTrEnv', fun _ hP =>
      nv_strengthen_ind_step hm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun m3 ⟨_, h3⟩ => by
        rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide] at h3
        exact Or.inl ⟨nvLkEnv3, vBoolDecl, rfl, (nv_denEnv_of_ver h3).2.2.2.1 rfl,
          (nv_addInduct_step3 ho2.2.2.2.1).1, (nv_addInduct_step3 ho2.2.2.2.1).2,
          .induct (nv_bool_wf ho2.2.2.2.1), nv_bool_hooks⟩) hP⟩, ?_⟩
    refine nv_ind_add_decl_step hm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) fun m3 hm3 =>
      ⟨rfl, fun _ lk3 env3 hD3 ho3 => ?_⟩
    rw [show (2#64 : BitVec 64) + 1#64 = 3#64 by decide] at hm3
    have rflLk3 := (nvDenEnv_ver_eq hD3
      (by unfold nvSeqStateMem lkEnvFullMem at hm3; framecalc using hm3)).2.2.2.1 rfl
    subst rflLk3
    obtain ⟨hAdd4, htrT4, htrV4, hTy4, hVal4, hWfT4, hWfV4, _⟩ :=
      nv_idBool_typing (bud := VBudget.empty) ho3.2.2.1.toTrEnv'
    refine ⟨⟨rfl, nv_idBool_hooks⟩, ⟨hTcU ho3.2.2.1.toTrEnv', fun _ hP =>
      nv_strengthen_defn_step hm3 (fun m4 ⟨_, h4⟩ =>
        ⟨nvLkEnv4, nvVIdBoolTy, nvVIdBoolVal, .succ .zero, (nv_denEnv_of_ver h4).2.2.2.2.1 rfl,
          List.nodup_nil, hAdd4, htrT4, htrV4, hTy4, hVal4, hWfT4, hWfV4⟩) hP⟩, ?_⟩
    refine nv_defn_add_decl_step hm3 fun m4 hm4 => ⟨rfl, fun _ lk4 env4 hD4 ho4 => ?_⟩
    have rflLk4 := (nvDenEnv_ver_eq hD4
      (by unfold nvSeqStateMem lkEnvFullMem at hm4; framecalc using hm4)).2.2.2.2.1 rfl
    subst rflLk4
    obtain ⟨hAdd5, htrT5, htrV5, hTy5, hVal5, hWfT5, hWfV5, _⟩ :=
      nv_trueOk_typing (bud := VBudget.empty) ho4.2.2.1.toTrEnv'
    refine ⟨nv_trueOk_hooks, ⟨hTcU ho4.2.2.1.toTrEnv', fun _ hP =>
      nv_strengthen_thm_step hm4 (fun m5 ⟨_, h5⟩ =>
        ⟨nvLkEnv5, .const vNameTrue [], .const vNameTrueIntro [],
          (nv_denEnv_of_ver h5).2.2.2.2.2 rfl, List.nodup_nil, hAdd5, htrT5, htrV5, hTy5, hVal5,
          hWfT5, hWfV5⟩) hP⟩, ?_⟩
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

#eval IO.println ("[Lk4fDeclIndCicTest] PASS: 600-fn lkAddDeclIndFullMod + " ++
  "AddDecl/Quot/Inductive/Nested CIC bridges + 5-decl non-vacuity witnesses (<= std3, 0 ISA)")

end LeanQbeTest.T.Lk4fDeclIndCicTest
