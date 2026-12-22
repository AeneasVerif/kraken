/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Kissat Positive Non-Vacuity Capstone (`SingleFile/UnivV2KissatPosWitWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `isForall = false` compile-time `#eval` guard,
`0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, **ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) zero-hypothesis positive
witness capstone uniting:

1. **Exact `bs_kissat` 10-Decl Decoding & V2 Guards (`M = 0`, `depth ≤ 12 ≤ 64`, `<= std3`):**
   `bs_kissat` decodes via both `decodeLksfStream` and `sfDecodeFilePure` to `bs_kissat_decls`
   (`10` decls), ALL passing `v2DeclDepthNoMdata d 12 = true` and `v2CheckStd3DeclPure d = true`
   (`0` custom axioms, `0` unsafe/opaque/mutual).
2. **Baked-in `.rodata` `mv_kissat` (`2,018` B) + `"ByteArray.mk"` Pin + `V2SymMatchesBin` +
   Positively-Inhabited `V2Nb5EnvPinnedFaithfulB8` + `MR 129` `bvSolveVerifiedBin = 20`:**
   - Exact `mv_kissat` decode (`2,018` B, `12` pins including `"ByteArray.mk"`,
     `V2SymMatchesBin "bv_solve_bytes_buf" bvSolveVerifiedBin`, `.rodata` defs) + compiled
     `.rodata` accessor WPs (`lk_sf_v2_builtin_mv_ptr/len`, `lk_sf_v2_native_bin_table_ptr/count`).
   - Positively-inhabited `V2Nb5EnvPinnedFaithfulB8` + `lkQbe3ProofGateB8` feeding `MR 129`'s
     `v2Nb5_cb_sound_bvSolve_bounded8` to return **`evalNativeBinRc = 20`** with `IsDefEqB (≤ 8)`
     and `LkDefEqRel`!
3. **Full 10-Decl Prefix Chain (`k = 0..10`, `MR 105` + `MR 124` + `MR 129` + `MR 130`) +
   `WFStd3CastB (≤ 8)` + `¬ False` + Live Compiled **`hits = 1#64`**!**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitWitness

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.AccelHook TypeChecker.Spec TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.ByteSemBridge
open SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivDecodeSpec SingleFile.UnivTcFullCicBase SingleFile.UnivLoopCastB7Base
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivAddDeclIndWp
open SingleFile.UnivAddIndCoreSoundWitnessExec
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissatGEnvTrEnv
open SingleFile.UnivKissat10ModeVStepsBase
open SingleFile.UnivKissat10ModeVStepsChain SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivKissat10ModeVStepsWitness SingleFile.UnivKissat10HookStepWitness
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundTop SingleFile.UnivV2AccelSoundWitness
open SingleFile.UnivV2SimpleIndSoundTop SingleFile.UnivV2SimpleIndSoundWitness
open SingleFile.UnivV2KissatPosWitBase SingleFile.UnivV2KissatPosWitNb5Env
open SingleFile.UnivV2KissatPosWitNb5 SingleFile.UnivV2KissatPosWitTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatPosWitWitness leaked arch imports: {arch.toList}"

public section

/-- **Master Zero-Hypothesis (`isForall = false`) Live V2 `bs_kissat` Positive Witness Capstone
(`<= std3`, `0` ISA imports, `0` open structures, `0` `sorry`):**
proves `bs_kissat` decodes to `10` `LkDecl`s passing V2 `M = 0` depth `≤ 12 ≤ 64` & `std3`-only
checks, baked-in `.rodata` `mv_kissat` (`2,018` B, `"ByteArray.mk"` pin, `V2SymMatchesBin`)
satisfies positively-inhabited `V2Nb5EnvPinnedFaithfulB8` + `MR 129`'s
`v2Nb5_cb_sound_bvSolve_bounded8` (`= 20`), the full `10`-decl prefix chain (`k = 0..10`, reusing
`MR 105` + `MR 124` + `MR 129` + `MR 130`) yields `WFStd3CastB (≤ 8)` +
`¬ ∃ t, HasTypeCastB ... False` + `HasTypeCastB ... kissat_unsat_ok`, AND live compiled
`lk_cpp0_try_reduce_accel` transitions **`hits = 0#64 → 1#64`**! -/
theorem nv_univV2KissatPosWit_zero_hyp :
    -- (1) `bs_kissat` 10-decl decode + V2 `M = 0` depth `≤ 12 ≤ 64` & `<= std3`
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
      bs_kissat_decls.length = 10 ∧
      (∀ d ∈ bs_kissat_decls,
        v2DeclDepthNoMdata d 12 = true ∧ v2DeclDepthNoMdata d 64 = true ∧
        v2CheckStd3DeclPure d = true ∧ v2DeclZeroCustomAxioms d = true ∧
        v2DeclNoUnsafeOpaqueMutual d = true)) ∧
    -- (2) Baked-in `.rodata` `mv_kissat` (`2,018` B, `"ByteArray.mk"` pin, `V2SymMatchesBin`)
    (mv_kissat.length = 2018 ∧
      V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin ∧
      (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
        blob.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
        blob.pins.length = 12 ∧ (∃ p ∈ blob.pins, p.name = lkV2BaMkName))) ∧
    -- (3) Positively-inhabited `V2Nb5EnvPinnedFaithfulB8` + `MR 129` `bvSolveVerifiedBin = 20`
    (V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      lkQbe3ProofGateB8 budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat true
        (.const (lkStrName2 "True" "intro") [])
        (lkV2Nb5ExpectedType lkV2NbWpName v2KissatNbCodec
          "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192) ∧
      ∃ (hwpSem : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA (zeroByteArray 8192)) (h' : VExpr),
        (20 : UInt64) = evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA 8192 hwpSem ∧
        (∀ U v, IsDefEqB (fun k => k ≤ 8) budV2Nb5Kissat8 envV2Nb5Kissat U v []
          (vV2Nb5TriggerExpr lkV2EvalNbName v2KissatNbCodec
            "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192 h')
          (vV2Nb5OutExpr 20) vV2Nb5OutType) ∧
        LkDefEqRel lkenvV2Nb5Kissat
          (lkV2Nb5TriggerExpr lkV2EvalNbName v2KissatNbCodec
            "bv_solve_bytes_buf".toUTF8.data.toList kissatUnsatBA kissatFuelBA 8192
            (.const (lkStrName2 "True" "intro") []))
          (lkV2Nb5OutExpr 20)) ∧
    -- (4) Full `10/10` prefix chain (`k = 0..10`, `MR 105`) → `WFStd3CastB (≤ 8)` + `¬ False`
    ((∀ (k : Nat) (hk : k < 10),
        DeclAddOutcomeCastB7 (kissatPrefixBud 20 k) (kissatPrefixBud 20 k)
          (kissatPrefixLkEnv 20 k) (kissatPrefixEnv 20 k) (kissatPrefixOc k)
          ((kissat10MkDecls 20 20)[k]'(by simp [kissat10MkDecls]; omega))
          (kissatPrefixBud 20 (k + 1)) (kissatPrefixBud 20 (k + 1))
          (kissatPrefixLkEnv 20 (k + 1)) (kissatPrefixEnv 20 (k + 1))
          (kissatPrefixOc (k + 1))) ∧
      (∃ budSub8 bud8 : VBudget,
        budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
        WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissat10 ocKissat10) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      HasTypeCastB (fun k => k ≤ 8) budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)) ∧
    -- (5) Live compiled `hits = 0#64 → 1#64` (`lk_cpp0_try_reduce_accel`) + `MR 124`/`129`/`130`
    ((∃ (m0 : Mem 64),
        let hooks : BitVec 64 := 0x10000#64
        let cb : BitVec 64 := 0x20000#64
        let cbCtx : BitVec 64 := 0x30000#64
        let ePtr : BitVec 64 := 0x10030#64
        let argPtr : BitVec 64 := 0x10050#64
        let outPtr : BitVec 64 := 0x10060#64
        let eHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 2#8, tag := 5#8 }
        let aHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 9#8 }
        let rHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 1#8, tag := 9#8 }
        let Ψ : CodeSpecEnv := fun p as bs _ m Q _ =>
          p = cb ∧ [i64, i64, i64, i64] = as ∧ ∃ (hb : [i64] = bs), (hb ▸ Q) (outPtr, ()) m
        let Γ : Env := fun g as bs xs m Q X =>
          (g = "lk_is_scalar" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
            lkIsScalarSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
          (g = "lk_obj_tag" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
            lkObjTagSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
          (g = "lk_expr_is_ground" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
            lkExprIsGroundSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
          (g = "lk_ctor_get" ∧ ∃ (ha : [i64, i32] = as) (hb : [i64] = bs),
            lkCtorGetSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
          (g = "lk_dec" ∧ ∃ (ha : [i64, i64] = as) (hb : [i32] = bs),
            lkDecCoreSpec (ha ▸ xs) m (hb ▸ Q) X)
        (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
         cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
         cell64 (outPtr + 16#64) 0#64) m0 ∧
        Func.wpRoInd RoState.empty Γ Ψ lk_cpp0_try_reduce_accel.body
          (0x5000#64, 0x6000#64, hooks, ePtr, ()) m0
          (fun (r, ()) m3 =>
            r = outPtr ∧
            (∃ R3, (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 1#64 0#64 0#64 ⋆ R3) m3) ∧
            evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
              kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20)
          (fun _ _ _ _ => False)) ∧
      (sfTcSoundBudgetC 0 = 26 ∧ sfTcNonRecDepth + kBudget 0 128 6 0 ≤ 26 * 129 ∧
        lkSfV2ClampMrd 0 = 64 ∧ lkSfV2ClampFuel 0 = 128) ∧
      (SpecMono (lkAddDeclFullEntrySpec nvExBotEnv nvExBotPsi nvExRo) ∧
        sfTcSoundBudgetC 0 * (128 + 1) = 3354)) := by
  obtain ⟨_, hSf, hLen10, hGuards⟩ := bs_kissat_v2_decode_and_guards
  obtain ⟨hMvLen, hSym, ⟨blob, hDec, _, hEval, hCs, hPlen, hBaPin, _⟩, _⟩ :=
    mv_kissat_v2_rodata_and_pins
  obtain ⟨_, _, ⟨hPF, hSound20⟩, hChain⟩ := v2_kissat10_posWit_top_bundle
  obtain ⟨m0, hm0, hHits1⟩ := v2_accel_hits_1_wp_witness
  obtain ⟨hC0, hK, hMrd0, _, hFl0, _⟩ := nv_univV2AccelSound_zero_hyp
  obtain ⟨⟨hMono124, _⟩, _⟩ := nv_kissat10_hookStep_master_zero_hyp
  obtain ⟨hC0Ind, _⟩ := nv_univV2SimpleIndSound_zero_hyp.{0}
  refine ⟨⟨hSf, hLen10, hGuards⟩,
    ⟨hMvLen, hSym, ⟨blob, hDec, hEval, hCs, hPlen, hBaPin⟩⟩,
    ⟨hPF, nv_v2Nb5_kissat_proofGate, hSound20⟩,
    hChain,
    ⟨⟨m0, hm0, hHits1⟩, ⟨hC0, hK, hMrd0, hFl0⟩, ⟨hMono124, by rw [hC0Ind]⟩⟩⟩

end

/-! ## Compile-Time `isForall = false` & Direct `#assert_std3` Audit -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``nv_univV2KissatPosWit_zero_hyp
    | throwError "missing headline theorem nv_univV2KissatPosWit_zero_hyp"
  if info.type.isForall then
    throwError "nv_univV2KissatPosWit_zero_hyp must have 0 hypotheses (isForall = false)"

#assert_std3 nv_univV2KissatPosWit_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitWitness
