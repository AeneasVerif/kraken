/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Milestone-4 Universal Arbitrary-Circuit Kissat CIC Soundness Bridge
(`SingleFile/UnivM4ArbCircuitSound`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) universal arbitrary-circuit soundness bridge
connecting `NativeBinCb` / `NativeBinSpec` / `UnivV2AccelSoundTop` / `BvSolveInKernelBridge` to
19-rule `WFStd3CastB`, `EnvModel`, and `BVLogicalExpr.Unsat` for **ALL** fitting circuits
`(b0, b1, workCap)` (`b0.size + b1.size + workCap ≤ qbe3MaxBytes`):

1. **Exact ABI Alignment Audit & Roundtrip Bridge (`evalNativeBinRc` 6-arg ↔ 4-arg
   `lk_sf_v2_native_bin_cb` ↔ 5-arg `lk_sf_v2_native_bin5_cb`):**
   - `KernelV2`, `KernelV3`, `KernelV4`, and `KernelV4Deep` all route acceleration through
     `lk_sf_v3_alloc_accel_blk` → `lk_sf_v2_accel_cb`, which dispatches in order:
     1. 4-arg `lk_sf_v2_native_bin_cb`: `Const "LeanQbe.Native.evalNativeBinRc.<fn>" []`
        applied to `(b0_nat, b1_nat, workCap_nat, hwp)`, returning `UInt64.ofNat rc : UInt64`,
        checking `hwp : sing_heads[i] (sized_to_ba b0_nat) (sized_to_ba b1_nat) (zero_ba wcap)`.
     2. 5-arg `lk_sf_v2_native_bin5_cb`: `Const eval_wp_name []` applied to
        `(LitStr sym, ByteArray.mk b0_nat, ByteArray.mk b1_nat, workCap_nat, hwp)`, returning
        bare `LitNat rc : Nat`, checking `hwp : wp_head sym (ByteArray.mk b0_nat) ... wcap`.
   - `BvSolveInKernelBridge` / `bv_decide_qbe.inKernel = true` emits the 6-arg head
     `NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" (decodeByteArray n)
     (decodeByteArray cfgNat) workCap hwp : UInt64`.
   - The length-sentineled `Nat` wire format (`encodeBytes`/`decodeByteArray`/`SizedBytes`/
     `sizedBytesLen?`) and the 6-arg C entry ABI `(p0, l0, p1, l1, p2, l2) → rc` are 100%
     bit-for-bit identical across all 3 surfaces; `evalNativeBinRc4` bridges 4-arg `nb4` to
     6-arg `NativeBinCb.evalNativeBinRc` by `rfl` with complete roundtrip theorems.
2. **Verified Solver Execution → `evalNativeBinRc` Exactness & `BVLogicalExpr.Unsat`:**
   - Across `multi5VerifiedBins` unconditionally (`5/6` solvers) and `multi6VerifiedBins` given
     `CecFdPairTailRelocHyp` (`6/6`), plus unconditional `bvSolveVerifiedBin` flagship theorems
     combining `Qbe3WpSingleton`, `NativeBinAlignedSlabIndep`, `NativeProc.Returns`,
     `bvSolveBufPost`, `e.Unsat` (for `rc = 20`), AND SAT anti-unsoundness (`¬ e.Unsat → rc ≠ 20`),
     plus exact `= 20` on `bvSolveTrivialUnsatCond` and `= 0` on short `cfg` (`b1.size < 8`).
3. **19-Rule `WFStd3CastB` Multi-Circuit Conservativity, `EnvModel`, & `UnivV2AccelSound`:**
   - Proves `ValidQbe3WhnfRulesCastB`, 19-rule `isDefEqCastB_withQbe3WhnfRules_conservative`,
     5-part `wfStd3CastB_withQbe3WhnfRules_model_and_consistent`, simultaneous UNSAT (`rc = 20`) +
     SAT/unknown (`rc ≠ 20`) multi-circuit soundness without `0 = 20` unsoundness, impossibility
     of any constant stub (`m4_no_constant_stub_faithful_bvSolve`), and unified capstone
     `m4_arbCircuit_v2Accel_master_sound` over `sfV2Accel_all4_ad_master_sound_M0_fl128`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open Runtime.ProofsTwoZoneExt Core.Spec Env.Spec Spec Spec.Model Spec.ModelCastBase Spec.ModelCast
open Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.EngineWpCore TypeChecker.EngineWpState
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic TypeChecker.EngineProofs
open TypeChecker.LiveAccelWp
open Accel Accel.Qbe3WpKernelSound
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivNativeBinSlabIndepCecFd SingleFile.UnivNativeBinSlabIndepAll
open SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.FullWpCanon SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcWhnfDeepWpBase SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2
open SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose
open SingleFile.UnivTcFullCicCastEnv SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcStrictBridgeBase
open SingleFile.UnivModeVAccelStrictBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundCb SingleFile.UnivV2AccelSoundL2Lift
open SingleFile.UnivV2AccelSoundTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivM4ArbCircuitSound leaked arch imports: {arch.toList}"

/-! ## 0. Private Arithmetic & `SemHasType` / `Qbe3` Helpers -/

private theorem m4_qbe3MaxBytes_le_maxArena : qbe3MaxBytes ≤ maxNativeArenaBytes := by
  unfold qbe3MaxBytes maxNativeArenaBytes; decide

private theorem m4_semHasType_addDefEqs {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : Spec.VEnv} {M : ConstInterp H} {R : VDefEq → Prop} {v : Nat → Nat} :
    ∀ {ρ ρT : List H.Val} {e : VExpr} {T : H.Val},
      SemHasType H env M v ρ ρT e T →
      SemHasType H (env.addDefEqs R) M v ρ ρT e T
  | _, _, .bvar _, _, h => h
  | _, _, .sort _, _, h => h
  | _, _, .const _ _, _, h => h
  | _, _, .app _ _, _, ⟨A, B, hR, hC, hf, ha, hS⟩ =>
      ⟨A, B, hR, hC, hf, ha, m4_semHasType_addDefEqs hS⟩
  | _, _, .lam _ _, _, ⟨B, hR, hC, hm, hB⟩ =>
      ⟨B, hR, hC, hm, fun x hx => m4_semHasType_addDefEqs (hB x hx)⟩
  | _, _, .forallE _ _, _, h => h

private theorem m4_nat_lor_mul_pow2 :
    ∀ {k a b : Nat}, a < 2 ^ k → a ||| (b * 2 ^ k) = a + b * 2 ^ k
  | 0, a, b, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | k + 1, a, b, ha => by
    have ih := m4_nat_lor_mul_pow2 (k := k) (a := a / 2) (b := b)
      (by rw [Nat.pow_succ] at ha; omega)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc]
      have h1 : (b * 2 ^ k * 2) % 2 = 0 := by omega
      have h2 : (a + b * 2 ^ k * 2) % 2 = a % 2 := by omega
      simp [h1, h2]
    | succ j =>
      simp only [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc]
      have hdiv : (a + b * 2 ^ k * 2) / 2 = a / 2 + b * 2 ^ k := by omega
      have hdiv2 : (b * 2 ^ k * 2) / 2 = b * 2 ^ k := by omega
      rw [hdiv, hdiv2, ← ih, Nat.testBit_or]

private theorem m4_bv64_or_shl_eq_add {a b k : Nat} (hk : k < 64) (ha : a < 2 ^ k)
    (hb : b < 2 ^ (64 - k)) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha64 : a < 2 ^ 64 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  have hb64 : b < 2 ^ 64 := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : b * 2 ^ k < 2 ^ 64 := by
    have h1 : b * 2 ^ k < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
    rwa [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at h1
  have hsum : a + b * 2 ^ k < 2 ^ 64 := by
    have hle : b + 1 ≤ 2 ^ (64 - k) := hb
    have hmul : (b + 1) * 2 ^ k ≤ 2 ^ 64 := by
      calc (b + 1) * 2 ^ k ≤ 2 ^ (64 - k) * 2 ^ k := Nat.mul_le_mul_right _ hle
        _ = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hsum,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod]
  exact m4_nat_lor_mul_pow2 ha

private theorem m4_u64LE_of_bytes {bs : List UInt8} (h8 : 8 ≤ bs.length) :
    (BitVec.ofNat 64 bs[0].toNat |||
      BitVec.ofNat 64 bs[0 + 1].toNat <<< 8 |||
      BitVec.ofNat 64 bs[0 + 2].toNat <<< 16 |||
      BitVec.ofNat 64 bs[0 + 3].toNat <<< 24 |||
      BitVec.ofNat 64 bs[0 + 4].toNat <<< 32 |||
      BitVec.ofNat 64 bs[0 + 5].toNat <<< 40 |||
      BitVec.ofNat 64 bs[0 + 6].toNat <<< 48 |||
      BitVec.ofNat 64 bs[0 + 7].toNat <<< 56) =
    BitVec.ofNat 64 (NatBytes.decodeU64LE (bs.take 8)) := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _⟩
    ⟩⟩⟩⟩⟩⟩⟩
  · simp at h8
  · simp at h8
  · simp at h8
  · simp at h8
  · simp at h8
  · simp at h8
  · simp at h8
  · simp at h8
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons, List.take_zero,
      NatBytes.decodeU64LE, List.map_cons, List.map_nil, NatBytes.littleEndianNat]
    have h0 := c0.toNat_lt; have h1 := c1.toNat_lt; have h2 := c2.toNat_lt; have h3 := c3.toNat_lt
    have h4 := c4.toNat_lt; have h5 := c5.toNat_lt; have h6 := c6.toNat_lt; have h7 := c7.toNat_lt
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    rw [m4_bv64_or_shl_eq_add (by decide) (by omega) (by omega)]
    congr 1; omega

private theorem m4_evalNativeBinRc_congr {mod : Module} {fn : Sym}
    {b0 b0' b1 b1' : ByteArray} {workCap : Nat}
    (h0 : b0 = b0') (h1 : b1 = b1')
    (hwp : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray workCap))
    (hwp' : Qbe3WpSingleton mod fn b0' b1' (zeroByteArray workCap)) :
    NativeBinCb.evalNativeBinRc mod fn b0 b1 workCap hwp =
      NativeBinCb.evalNativeBinRc mod fn b0' b1' workCap hwp' := by
  subst h0; subst h1; rfl

private theorem m4_bvSolveBufWrap_triv_wp (Γ : Env)
    (hCall : ∀ xs m Q X,
      bvSolveUnit.env "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X,
      (fun (progPtr, progLen, cfgPtr, cfgLen, workPtr, workCap, ()) m Q _ =>
        ∃ (progBytes cfgBytes : List UInt8) (R : Mem 64 → Prop),
          progLen.toNat = progBytes.length ∧
          cfgLen.toNat = cfgBytes.length ∧
          cfgBytes.length ≤ 2 ^ 64 ∧
          (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
            region workPtr workCap.toNat ⋆ R) m ∧
          (cfgBytes.length < 8 → Q (0#64, ()) m) ∧
          (8 ≤ cfgBytes.length →
            ∀ (r : BitVec 64) (m' : Mem 64),
              (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
                region workPtr workCap.toNat ⋆ R) m' →
              (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog →
                prog.Unsat) →
              (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap
                (BitVec.ofNat 64 (NatBytes.decodeU64LE (cfgBytes.take 8))) → r = 20#64) →
              Q (r, ()) m')) xs m Q X →
      Func.wp Γ bvSolveBufFn.body xs m Q X := by
  rintro ⟨progPtr, progLen, cfgPtr, cfgLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨progBytes, cfgBytes, R, hPLen, hCLen, hCBound, hm, hLt8, hGe8⟩
  simp only [Func.wp, bvSolveBufFn]
  refine ⟨fun hSmall => ?_, fun hNotSmall => ?_⟩
  · have hlt : cfgBytes.length < 8 := by
      change cfgLen.ult 8#64 = true at hSmall
      have : cfgLen.toNat < 8 := by simpa [BitVec.ult] using hSmall
      omega
    exact hLt8 hlt
  · have h8le : 8 ≤ cfgBytes.length := by
      change cfgLen.ult 8#64 = false at hNotSmall
      have : ¬ cfgLen.toNat < 8 := by simpa [BitVec.ult] using hNotSmall
      omega
    have hmCfg : (bytes cfgPtr cfgBytes ⋆
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R)) m := by
      have hassoc :
          (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆ region workPtr workCap.toNat ⋆ R) =
          (bytes cfgPtr cfgBytes ⋆ (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R)) :=
        by
          rw [sep_comm (bytes progPtr progBytes) (bytes cfgPtr cfgBytes),
            sep_assoc (bytes cfgPtr cfgBytes) (bytes progPtr progBytes),
            sep_assoc (bytes cfgPtr cfgBytes)]
      exact sep_cast hm hassoc
    have hload := loadVal_bytes_u64 (off := 0) (by omega : 0 + 8 ≤ cfgBytes.length) hCBound hmCfg
    rw [BitVec.add_zero, m4_u64LE_of_bytes h8le] at hload
    refine ⟨BitVec.ofNat 64 (NatBytes.decodeU64LE (cfgBytes.take 8)), hload, ?_⟩
    have hmCall :
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ (bytes cfgPtr cfgBytes ⋆ R)) m :=
      by
        have hassoc :
            (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆ region workPtr workCap.toNat ⋆ R) =
            (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆
              (bytes cfgPtr cfgBytes ⋆ R)) := by
          rw [sep_assoc (bytes progPtr progBytes) (bytes cfgPtr cfgBytes)
                (region workPtr workCap.toNat),
            sep_comm (bytes cfgPtr cfgBytes) (region workPtr workCap.toNat),
            ← sep_assoc (bytes progPtr progBytes) (region workPtr workCap.toNat)
                (bytes cfgPtr cfgBytes),
            sep_assoc (bytes progPtr progBytes ⋆ region workPtr workCap.toNat)
                (bytes cfgPtr cfgBytes) R]
        exact sep_cast hm hassoc
    have hInner := hCall (progPtr, progLen, workPtr, workCap,
        BitVec.ofNat 64 (NatBytes.decodeU64LE (cfgBytes.take 8)), ()) m
      (fun (r, ()) m' => Q (r, ()) m') (fun _ _ _ _ => False)
      (bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
        ⟨progBytes, bytes cfgPtr cfgBytes ⋆ R, hPLen, hmCall,
          fun r m' hm' hunsat htriv => by
            have hmBack :
                (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
                  region workPtr workCap.toNat ⋆ R) m' := by
              have hassoc :
                  (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆
                    (bytes cfgPtr cfgBytes ⋆ R)) =
                  (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
                    region workPtr workCap.toNat ⋆ R) := by
                rw [sep_assoc (bytes progPtr progBytes) (bytes cfgPtr cfgBytes)
                      (region workPtr workCap.toNat),
                  sep_comm (bytes cfgPtr cfgBytes) (region workPtr workCap.toNat),
                  ← sep_assoc (bytes progPtr progBytes) (region workPtr workCap.toNat)
                      (bytes cfgPtr cfgBytes),
                  sep_assoc (bytes progPtr progBytes ⋆ region workPtr workCap.toNat)
                      (bytes cfgPtr cfgBytes) R]
              exact sep_cast hm' hassoc
            exact hGe8 h8le r m' hmBack hunsat htriv⟩)
    dsimp only [wp, vals, Arg.val]
    exact ⟨_, fun _ _ _ _ => False, hInner, fun ⟨r, ⟨⟩⟩ m' hr => hr, fun _ _ _ _ hx => nomatch hx⟩

private theorem m4_bvSolveBuf_triv_env_ok :
    ∃ Γ : Env, ModuleOk Γ bvSolveBufUnit.mod ∧
      ∀ (progPtr progLen cfgPtr cfgLen workPtr workCap : BitVec 64)
        (progBytes cfgBytes : List UInt8) (m : Mem 64) (R : Mem 64 → Prop) (Q : Post [i64]),
        progLen.toNat = progBytes.length →
        cfgLen.toNat = cfgBytes.length →
        cfgBytes.length ≤ 2 ^ 64 →
        (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
          region workPtr workCap.toNat ⋆ R) m →
        (cfgBytes.length < 8 → Q (0#64, ()) m) →
        (8 ≤ cfgBytes.length →
          ∀ (r : BitVec 64) (m' : Mem 64),
            (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
              region workPtr workCap.toNat ⋆ R) m' →
            (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog →
              prog.Unsat) →
            (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap
              (BitVec.ofNat 64 (NatBytes.decodeU64LE (cfgBytes.take 8))) → r = 20#64) →
            Q (r, ()) m') →
        Func.wp Γ bvSolveBufFn.body
          (progPtr, progLen, cfgPtr, cfgLen, workPtr, workCap, ()) m Q
          (fun _ _ _ _ => False) := by
  let S : Spec qbe3Sig [i64] :=
    fun (progPtr, progLen, cfgPtr, cfgLen, workPtr, workCap, ()) m Q _ =>
      ∃ (progBytes cfgBytes : List UInt8) (R : Mem 64 → Prop),
        progLen.toNat = progBytes.length ∧
        cfgLen.toNat = cfgBytes.length ∧
        cfgBytes.length ≤ 2 ^ 64 ∧
        (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
          region workPtr workCap.toNat ⋆ R) m ∧
        (cfgBytes.length < 8 → Q (0#64, ()) m) ∧
        (8 ≤ cfgBytes.length →
          ∀ (r : BitVec 64) (m' : Mem 64),
            (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆
              region workPtr workCap.toNat ⋆ R) m' →
            (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog →
              prog.Unsat) →
            (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap
              (BitVec.ofNat 64 (NatBytes.decodeU64LE (cfgBytes.take 8))) → r = 20#64) →
            Q (r, ()) m')
  let Γw : Env
    | "bv_solve_bytes_buf", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64] => S
    | "bv_solve_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        bvSolveUnit.env "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
    | _, _, _ => fun _ _ _ _ => False
  have hModW : ModuleOk Γw bvSolveBufWrapMod := by
    have hAc : bvSolveBufWrapMod.checkAcyclic = true := (moduleOk_parts bvSolveBufWrap_moduleOk).1
    refine Module.moduleOk_of_checkAcyclic hAc
      (fun f hf => bvSolveBufWrap_moduleOk.wf_mem hf) fun f hf xs m Q X hc => ?_
    simp only [bvSolveBufWrapMod, List.mem_singleton] at hf; subst hf
    exact m4_bvSolveBufWrap_triv_wp Γw (fun _ _ _ _ h => h) xs m Q X hc
  have hDisj : ∀ s ∈ bvSolveBufWrapMod.fns.map Fn.name, s ∉ bvSolveUnit.mod.names := by
    have hnd := bvSolveBufUnit.modOk.nodup
    intro s hs hm
    have hndApp := (List.nodup_append.mp hnd).1
    change (bvSolveUnit.mod.fns ++ [bvSolveBufFn]).map Fn.name |>.Nodup at hndApp
    rw [List.map_append] at hndApp
    have hdisj := (List.nodup_append.mp hndApp).2.2
    have hm' : s ∈ bvSolveUnit.mod.fns.map Fn.name := by
      unfold Module.names at hm
      simpa [bvSolveUnit, bitblastPlanLinkedModOfPkg] using hm
    exact hdisj s hm' s hs rfl
  have hExtSub : ∀ s ∈ bvSolveBufWrapMod.externs.map Extern.sig, s ∈ bvSolveUnit.mod.sigs := by
    intro s hs
    rcases List.mem_singleton.mp hs with rfl
    exact List.mem_append_left _ (List.mem_map_of_mem
      (bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan))
  have hLink := ModuleOk.link bvSolveUnit.modOk hModW rfl rfl hDisj hExtSub
    (fun e he _ _ _ _ h => by rcases List.mem_singleton.mp he with rfl; exact h)
  let Γ := Env.linkUnion bvSolveUnit.mod bvSolveUnit.env bvSolveBufWrapMod Γw
  refine ⟨Γ, hLink, fun p0 l0 p1 l1 p2 l2 b0s b1s m R Q hl0 hl1 hcb hm hlt hge => ?_⟩
  have hMem : bvSolveBufFn ∈ bvSolveBufUnit.mod.fns := bvSolveBufFn_mem_unit
  rcases List.mem_iff_append.mp hMem with ⟨pre, post, hsp⟩
  have hwp := (hLink.fnsOk pre bvSolveBufFn post hsp).2.2
  refine hwp (p0, l0, p1, l1, p2, l2, ()) m Q (fun _ _ _ _ => False) ?_
  dsimp only [Γ, Env.linkUnion]
  exact Or.inr ⟨List.mem_cons_self, ⟨b0s, b1s, R, hl0, hl1, hcb, hm, hlt, hge⟩⟩

private theorem m4_qbe3WpSingleton_of_hasTypeB8
    {ns : Qbe3KernelNames} {C : Qbe3SyntaxCodec} {bud : VBudget} {env : Spec.VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hfaith : VEnvFaithfulQbe3.{10} (fun k => k ≤ 8) ns C bud env)
    {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray} {h' : VExpr}
    (hwfMod : ModuleWf mod)
    (hty : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp ns C mod fn b0 b1 b2)) :
    Qbe3WpSingleton mod fn b0 b1 b2 := by
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists boundedHierarchy8 hwf
  have hCanEq : HasCanonicalEq boundedHierarchy8 M := (hhooks.1 hfaith.has_eq).1
  by_cases hOk : Qbe3WpSingleton mod fn b0 b1 b2
  · exact hOk
  · have hsd := hty.sound hcl hM .nil
    have hmem := hsd.2.1.sEq_mem_left hsd.2.2
    exact False.elim (hfaith.singleton_uninhabited_of_not hcl hM hCanEq
      mod fn b0 b1 b2 hwfMod hOk ⟨_, hmem⟩)

private theorem m4_vMkEvalNativeBinRcApp_wf (C : NativeBinSyntaxCodec) (bin : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat) {h' : VExpr} (hh : h'.WF 0 0) :
    (vMkEvalNativeBinRcApp C bin b0 b1 workCap h').WF 0 0 := by
  unfold vMkEvalNativeBinRcApp VExpr.apps
  dsimp only [List.foldl]
  have hc : (VExpr.const (lkNameToVName (lkNameOfDotted bin.triggerName)) []).WF 0 0 :=
    ⟨(fun _ h => nomatch h), trivial⟩
  have h1 : (VExpr.app _ (C.vSizedBytesNat b0)).WF 0 0 :=
    ⟨⟨hc.1, (C.vSizedBytesNat_wf b0).1⟩, ⟨hc.2, (C.vSizedBytesNat_wf b0).2⟩⟩
  have h2 : (VExpr.app _ (C.vSizedBytesNat b1)).WF 0 0 :=
    ⟨⟨h1.1, (C.vSizedBytesNat_wf b1).1⟩, ⟨h1.2, (C.vSizedBytesNat_wf b1).2⟩⟩
  have h3 : (VExpr.app _ (C.vNat workCap)).WF 0 0 :=
    ⟨⟨h2.1, (C.vNat_wf workCap).1⟩, ⟨h2.2, (C.vNat_wf workCap).2⟩⟩
  exact ⟨⟨h3.1, hh.1⟩, ⟨h3.2, hh.2⟩⟩

private theorem m4_vV2Nb5TriggerExpr_wf (evalWpName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) {h' : VExpr}
    (hStrWf : (trStrLit symBs).WF 0 0) (hh : h'.WF 0 0) :
    (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h').WF 0 0 := by
  unfold vV2Nb5TriggerExpr VExpr.apps vV2BaMkApp vV2BaMkConst
  dsimp only [List.foldl]
  have hc : (VExpr.const (lkNameToVName evalWpName) []).WF 0 0 :=
    ⟨(fun _ h => nomatch h), trivial⟩
  have hba : (VExpr.const (lkNameToVName lkV2BaMkName) []).WF 0 0 :=
    ⟨(fun _ h => nomatch h), trivial⟩
  have hb0 : (VExpr.app (VExpr.const (lkNameToVName lkV2BaMkName) []) (C.vSizedBytesNat b0)).WF
      0 0 := ⟨⟨hba.1, (C.vSizedBytesNat_wf b0).1⟩, ⟨hba.2, (C.vSizedBytesNat_wf b0).2⟩⟩
  have hb1 : (VExpr.app (VExpr.const (lkNameToVName lkV2BaMkName) []) (C.vSizedBytesNat b1)).WF
      0 0 := ⟨⟨hba.1, (C.vSizedBytesNat_wf b1).1⟩, ⟨hba.2, (C.vSizedBytesNat_wf b1).2⟩⟩
  have h1 : (VExpr.app _ (trStrLit symBs)).WF 0 0 :=
    ⟨⟨hc.1, hStrWf.1⟩, ⟨hc.2, hStrWf.2⟩⟩
  have h2 : (VExpr.app _ _).WF 0 0 := ⟨⟨h1.1, hb0.1⟩, ⟨h1.2, hb0.2⟩⟩
  have h3 : (VExpr.app _ _).WF 0 0 := ⟨⟨h2.1, hb1.1⟩, ⟨h2.2, hb1.2⟩⟩
  have h4 : (VExpr.app _ (C.vNat workCap)).WF 0 0 :=
    ⟨⟨h3.1, (C.vNat_wf workCap).1⟩, ⟨h3.2, (C.vNat_wf workCap).2⟩⟩
  exact ⟨⟨h4.1, hh.1⟩, ⟨h4.2, hh.2⟩⟩

private theorem m4_trNatLit_wf (n : Nat) : (trNatLit n).WF 0 0 := by
  induction n with
  | zero => exact ⟨(fun _ h => nomatch h), trivial⟩
  | succ _ ih =>
    have hs : (VExpr.const vNameNatSucc []).WF 0 0 := ⟨(fun _ h => nomatch h), trivial⟩
    exact ⟨⟨hs.1, ih.1⟩, ⟨hs.2, ih.2⟩⟩

private theorem m4_vV2Nb5OutType_wf : vV2Nb5OutType.WF 0 0 :=
  ⟨(fun _ h => nomatch h), trivial⟩

public section

/-! ## 1. Exact ABI Alignment Audit & Encoding/Decoding Roundtrip Lemmas -/

/-- Pure 4-arg adapter matching `lk_sf_v2_native_bin_cb`'s exact 4-arg `.data.rel.ro` trigger ABI
(`Const "LeanQbe.Native.evalNativeBinRc.<fn>" [] b0Nat b1Nat workCap hwp : UInt64`), defined
directly as `NativeBinCb.evalNativeBinRc` on `decodeByteArray b0Nat` and `decodeByteArray b1Nat`.
-/
@[expose] def evalNativeBinRc4 (bin : VerifiedNativeBin) (b0Nat b1Nat workCap : Nat)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) : UInt64 :=
  NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn
    (decodeByteArray b0Nat) (decodeByteArray b1Nat) workCap hwp

/-- Definitional identity (`rfl`) aligning 4-arg `evalNativeBinRc4` with 6-arg
`BvSolveInKernelBridge` / `NativeBinCb.evalNativeBinRc` on `decodeByteArray` inputs. -/
theorem m4_evalNativeBinRc4_eq_6arg (bin : VerifiedNativeBin) (b0Nat b1Nat workCap : Nat)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) :
    evalNativeBinRc4 bin b0Nat b1Nat workCap hwp =
      NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn
        (decodeByteArray b0Nat) (decodeByteArray b1Nat) workCap hwp :=
  rfl

/-- Definitional identity (`rfl`) aligning 4-arg `evalNativeBinRc4` with
`NativeBinSpec.evalNativeBinRc`. -/
theorem m4_evalNativeBinRc4_eq_spec (stackBound : Nat) (bin : VerifiedNativeBin)
    (b0Nat b1Nat workCap : Nat)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) :
    evalNativeBinRc4 bin b0Nat b1Nat workCap hwp =
      SingleFile.NativeBinSpec.evalNativeBinRc (bin.toSpecBin stackBound)
        (decodeByteArray b0Nat) (decodeByteArray b1Nat) workCap hwp :=
  rfl

/-- Exact `ByteArray` roundtrip: decoding `encodeByteArray b` recovers `b` identically. -/
theorem m4_decodeByteArray_encodeByteArray (b : ByteArray) :
    decodeByteArray (encodeByteArray b) = b :=
  decodeByteArray_encodeByteArray b

/-- Exact length-sentineled `Nat` roundtrip: re-encoding `decodeByteArray n` recovers `n` whenever
`IsEncodedBytes n` holds (equivalently `n >>> (8 * L) = 1` for `L = byteLen n`). -/
theorem m4_encodeByteArray_decodeByteArray {n : Nat} (hn : IsEncodedBytes n) :
    encodeByteArray (decodeByteArray n) = n := by
  rw [encodeByteArray_eq_encodeBytes, decodeByteArray_data_toList, encodeBytes_decodeBytes hn]

/-- Exact `SizedBytes` ↔ `ByteArray` ↔ `decodeByteArray` roundtrip for ANY valid `sb : SizedBytes`.
-/
theorem m4_sizedBytes_decodeByteArray_roundtrip {sb : SizedBytes} (hval : sb.Valid) :
    sb.toByteArray = decodeByteArray sb.n ∧
    encodeByteArray sb.toByteArray = sb.n ∧
    sb.toByteArray.size = sb.len ∧
    IsEncodedBytes sb.n ∧
    byteLen sb.n = sb.len := by
  have hba := SizedBytes.toByteArray_eq_decodeByteArray hval
  have henc : encodeByteArray sb.toByteArray = sb.n :=
    congrArg SizedBytes.n (SizedBytes.ofByteArray_toByteArray hval)
  have hsz := sizedBytes_toByteArray_size sb
  have his := isEncodedBytes_and_byteLen_iff_shiftRight.mpr hval
  exact ⟨hba, henc, hsz, his.1, his.2⟩

/-- Exact wire-length roundtrip matching `lk_ro_sized_bytes_len` (`NatBytesCore.sizedBytesLen?`)
for any `ByteArray` under `2^28` bytes. -/
theorem m4_sizedBytesLen?_encodeByteArray {b : ByteArray} (hlen : b.size < 2 ^ 28) :
    NatBytes.sizedBytesLen? (encodeByteArray b) = some b.size := by
  rw [encodeByteArray_eq_encodeBytes, ← NatBytes.encodeBytesNat_eq_native]
  have hl : (b.data.toList.map UInt8.toNat).length = b.size := by
    rw [List.length_map, Array.length_toList]; rfl
  simpa [hl] using NatBytes.sizedBytesLen?_encodeBytesNat (bs := b.data.toList.map UInt8.toNat)
    (by rw [hl]; exact hlen)

/-- Exact wire-copy roundtrip matching `lk_ro_sized_bytes_copy` (`NatBytesCore.decodeBytesNat?`)
for any `ByteArray` under `2^28` bytes. -/
theorem m4_decodeBytesNat?_encodeByteArray {b : ByteArray} (hlen : b.size < 2 ^ 28) :
    NatBytes.decodeBytesNat? (encodeByteArray b) = some (b.data.toList.map UInt8.toNat) := by
  rw [encodeByteArray_eq_encodeBytes, ← NatBytes.encodeBytesNat_eq_native]
  have hl : (b.data.toList.map UInt8.toNat).length = b.size := by
    rw [List.length_map, Array.length_toList]; rfl
  exact NatBytes.decodeBytesNat?_encodeBytesNat
    (fun x hx => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact u.toNat_lt)
    (by rw [hl]; exact hlen)

/-- Exact packed 32-bit `BVP1` word-stream roundtrip matching `BvSolveInKernelBridge`'s
`O(1)`-AST `bvSolve_qbe3WpSingleton_of_packed_len` and `unsat_of_evalNativeBinRc_eq_20_packed`. -/
theorem m4_packedWords_decodeByteArray_roundtrip (ws : List Nat)
    (hw : ∀ w ∈ ws, w < BVProg.u32Bound) :
    let packed := packWordsLE ws
    let n := packed + Nat.shiftLeft 1 (32 * ws.length)
    Nat.shiftRight packed (32 * ws.length) = 0 ∧
    Nat.shiftRight n (8 * (4 * ws.length)) = 1 ∧
    unpackWordsLE ws.length packed = ws ∧
    (decodeByteArray n).data.toList = BVProg.wordsToBytesLE ws ∧
    (decodeByteArray n).size = 4 * ws.length ∧
    encodeByteArray (decodeByteArray n) = n := by
  intro packed n
  have hsh0 : Nat.shiftRight packed (32 * ws.length) = 0 := packWordsLE_shiftRight_zero ws hw
  have henc : n = encodeBytes (BVProg.wordsToBytesLE ws) :=
    packWordsLE_add_shiftLeft_eq_encodeBytes ws hw
  have hlen : (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
    rw [← BVProgInit.wordsToBytesLE_eq]
    exact LeanQbe.T.Examples.Native.BvWordsEncode.wordsToBytesLE_length ws
  have his : IsEncodedBytes n := henc ▸ isEncodedBytes_encodeBytes _
  have hbl : byteLen n = 4 * ws.length := by
    rw [henc, byteLen_encodeBytes, hlen]
  have hsh1 : Nat.shiftRight n (8 * (4 * ws.length)) = 1 :=
    isEncodedBytes_and_byteLen_iff_shiftRight.mp ⟨his, hbl⟩
  have hdec : (decodeByteArray n).data.toList = BVProg.wordsToBytesLE ws := by
    rw [decodeByteArray_data_toList, henc, decodeBytes_encodeBytes]
  have hsz : (decodeByteArray n).size = 4 * ws.length := by
    rw [decodeByteArray_size, hbl]
  exact ⟨hsh0, hsh1, unpackWordsLE_packWordsLE ws hw, hdec, hsz,
    m4_encodeByteArray_decodeByteArray his⟩

/-- Exact roundtrip identity: invoking 4-arg `evalNativeBinRc4` on `(encodeByteArray b0,
encodeByteArray b1)` equals 6-arg `NativeBinCb.evalNativeBinRc` on `(b0, b1)`. -/
theorem m4_evalNativeBinRc4_encodeByteArray_eq (bin : VerifiedNativeBin) (b0 b1 : ByteArray)
    (workCap : Nat)
    (hwp4 : Qbe3WpSingleton bin.unit.mod bin.fn
      (decodeByteArray (encodeByteArray b0)) (decodeByteArray (encodeByteArray b1))
      (zeroByteArray workCap))
    (hwp6 : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc4 bin (encodeByteArray b0) (encodeByteArray b1) workCap hwp4 =
      NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp6 :=
  m4_evalNativeBinRc_congr (decodeByteArray_encodeByteArray b0)
    (decodeByteArray_encodeByteArray b1) hwp4 hwp6

/-- Exact `SizedBytes` identity between 4-arg `evalNativeBinRc4` and 6-arg
`NativeBinCb.evalNativeBinRc` on `sb0.toByteArray, sb1.toByteArray`. -/
theorem m4_evalNativeBinRc4_sizedBytes_eq (bin : VerifiedNativeBin) {sb0 sb1 : SizedBytes}
    (hv0 : sb0.Valid) (hv1 : sb1.Valid) (workCap : Nat)
    (hwp4 : Qbe3WpSingleton bin.unit.mod bin.fn
      (decodeByteArray sb0.n) (decodeByteArray sb1.n) (zeroByteArray workCap))
    (hwp6 : Qbe3WpSingleton bin.unit.mod bin.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap)) :
    evalNativeBinRc4 bin sb0.n sb1.n workCap hwp4 =
      NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn
        sb0.toByteArray sb1.toByteArray workCap hwp6 :=
  m4_evalNativeBinRc_congr (SizedBytes.toByteArray_eq_decodeByteArray hv0).symm
    (SizedBytes.toByteArray_eq_decodeByteArray hv1).symm hwp4 hwp6

/-- Direct `BVLogicalExpr.Unsat` consumer through the 4-arg `lk_sf_v2_native_bin_cb` ABI
(`evalNativeBinRc4 bvSolveVerifiedBin n cfgNat workCap hwp = 20`) matching
`BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed`. -/
theorem m4_evalNativeBinRc4_bvSolve_packed_unsat
    (wordCount packed n cfgNat workCap : Nat) (e : BVLogicalExpr)
    (hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap))
    (hrc : evalNativeBinRc4 bvSolveVerifiedBin n cfgNat workCap hwp = 20)
    (hparse : BVProg.parseWords (unpackWordsLE wordCount packed) = some e)
    (hbound : Nat.shiftRight packed (32 * wordCount) = 0)
    (hn : packed + Nat.shiftLeft 1 (32 * wordCount) = n) :
    e.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_packed wordCount packed n cfgNat workCap e hwp hrc hparse
    hbound hn

/-- ABI alignment check across ALL `6/6` solvers in `multi6VerifiedBins`: every solver matches
`lk_sf_v2_nb5_table_find` (`V2SymMatchesBin`) on BOTH its short entry symbol `bin.fn` AND its full
dotted 4-arg trigger name `bin.triggerName`. -/
theorem m4_nb5_symMatch_multi6 :
    ∀ bin ∈ multi6VerifiedBins,
      V2SymMatchesBin bin.fn.toUTF8.data.toList bin ∧
      V2SymMatchesBin bin.triggerName.toUTF8.data.toList bin := by
  intro bin hmem
  simp only [multi6VerifiedBins, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨Or.inl (by decide), Or.inr rfl⟩

/-- Exact Kissat `.data.rel.ro` dispatch-table metadata audit (`maxWorkCap = 262144` vs
`qbe3MaxBytes = 2^36`, `outLen = 0`, entry symbol `"bv_solve_bytes_buf"`). -/
theorem m4_bvSolve_abi_meta_audit :
    bvSolveVerifiedBin.fn = "bv_solve_bytes_buf" ∧
    bvSolveVerifiedBin.triggerName = "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf" ∧
    bvSolveVerifiedBin.maxWorkCap = 262144 ∧
    bvSolveVerifiedBin.outLen = 0 ∧
    bvSolveVerifiedBin.unit = bvSolveBufUnit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Universal Arbitrary-Circuit Verified Solver Execution → `evalNativeBinRc` Exactness -/

/-- Exact canonical-interpreter agreement: for ANY `bin : VerifiedNativeBin`, ANY fitting
`(b0, b1, workCap)`, ANY `hwp : Qbe3WpSingleton ...`, and ANY terminating `interpFn` execution of
`bin.fn` on `(qbe3Args, qbe3InitMem)`, the returned 64-bit word equals
`NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp`. -/
theorem m4_evalNativeBinRc_eq_of_interpFn_canon (bin : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))
    {body : Func qbe3Sig [i64]} {fuel : Nat} {rOut : BitVec 64} {m' : Mem 64}
    (hmem : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns)
    (hrun : interpFn bin.unit.mod fuel ⟨bin.fn, qbe3Sig, [i64], body⟩
      (qbe3Args b0 b1 (zeroByteArray workCap)) (qbe3InitMem b0 b1 (zeroByteArray workCap)) =
      .ok (rOut, ()) m') :
    UInt64.ofBitVec rOut = NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp := by
  have hnd := bin.unit.modOk.nodup
  have hwfB : body.Wf := bin.unit.modOk.wf_mem hmem
  have hrun_ok : runEnv bin.unit.mod bin.fn qbe3Sig [i64]
      (qbe3Args b0 b1 (zeroByteArray workCap)) (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun rets _ => rets.1 = rOut) (fun _ _ _ _ => False) :=
    ⟨body, fuel, .ok (rOut, ()) m', lookupFn_of_mem hnd hmem, hrun,
      (fun hc => by cases hc), rfl⟩
  have hwp_rc : Func.wp (Env.orRun bin.unit.env bin.unit.mod) body
      (qbe3Args b0 b1 (zeroByteArray workCap)) (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun rets _ => rets.1 = rOut) (fun _ _ _ _ => False) :=
    runEnv_wp_of_mem hnd bin.opsDet (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwfB _ _ _ _ hrun_ok
  obtain ⟨out, hq⟩ := hwp
  have hModOr : ModuleOk (Env.orRun bin.unit.env bin.unit.mod) bin.unit.mod :=
    bin.unit.modOk.orRun bin.opsDet
  have hwp_all : Func.wp (Env.ofModule bin.unit.mod (Env.orRun bin.unit.env bin.unit.mod)) body
      (qbe3Args b0 b1 (zeroByteArray workCap)) (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun rets _ => rets.1 = rOut) (fun _ _ _ _ => False) := by
    rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
    have ⟨hwf, hcalls, _⟩ := hModOr.fnsOk pre ⟨bin.fn, qbe3Sig, [i64], body⟩ post' hsplit
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwp_rc
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [bin.externs_nil] at he
  obtain ⟨e, hcall⟩ :=
    evalQbe3Wp_witness bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) ⟨out, hq⟩
  have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines bin.unit.mod) hnd hmem
  unfold interpQbe3Call at hcall
  rw [hlook] at hcall; dsimp only at hcall
  have hren := Func.renorm_spec hwfB hwp_all
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  have hEnv := flatEnv_sound_of_moduleOk hModOr bin.externs_nil
    (FlatModule.ofModule_refines bin.unit.mod)
  have hok := specInterpFlat_sound (FlatModule.ofModule bin.unit.mod)
    (Env.ofModule bin.unit.mod (Env.orRun bin.unit.env bin.unit.mod)) hEnv (2 ^ e) _ _ [] []
    (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) .nil hren
  change UInt64.ofBitVec rOut =
    (evalQbe3Wp bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) ⟨out, hq⟩).1
  cases hs : specInterpFlat (FlatModule.ofModule bin.unit.mod) (2 ^ e) []
      (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) with
  | outOfFuel | ub | exit _ _ _ => rw [hs] at hcall; cases hcall
  | ok rets' m'' =>
    rw [hs] at hcall hok
    dsimp only [SpecOk] at hok
    unfold qbe3ReadOut at hcall
    cases h0 : m''.loadBytes qbe3P0 b0.size <;>
      cases h1 : m''.loadBytes (qbe3P1 b0) b1.size <;>
      cases h2 : m''.loadBytes (qbe3P2 b0 b1) (zeroByteArray workCap).size <;>
      simp only [h0, h1, h2] at hcall
    · cases hcall
    · cases hcall
    · cases hcall
    · cases hcall
    · cases hcall
    · cases hcall
    · cases hcall
    · have h1eq := congrArg Prod.fst (Option.some.inj hcall)
      have hbv : rOut =
          (evalQbe3Wp bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) ⟨out, hq⟩).1.toBitVec := by
        rw [← h1eq]; simpa using hok.symm
      exact UInt64.eq_of_toBitVec_eq (by simpa using hbv)

/-- **Unconditional `5/6` Multi-Binary Arbitrary-Circuit Execution Exactness:**
for ALL `bin ∈ multi5VerifiedBins` (`bvSolve`, `cec`, `arisca`, `lrat`, `order`), ALL
`b0 b1 : ByteArray`, ALL `workCap : Nat`, and ALL `hwp : Qbe3WpSingleton ...`, the unique
placement-polymorphic return code equals `evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp`,
and `bin.unit.mod` realizes `nativeBinRcSpecCore bin` under `ModuleOk`. -/
theorem m4_multi5_arbCircuit_exec_exact :
    ∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)),
      NativeBinAlignedSlabIndep bin b0 b1 workCap
        (NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp) ∧
      (∀ rc', NativeBinAlignedSlabIndep bin b0 b1 workCap rc' →
        rc' = NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bin xs m Q X → Func.wp Γ body xs m Q X) := by
  intro bin hmem b0 b1 workCap hwp
  obtain ⟨rc, hsi⟩ := multi5_universal_alignedSlabIndep bin hmem b0 b1 workCap hwp
  have heq := evalNativeBinRc_eq_of_alignedSlabIndep hsi hwp
  refine ⟨heq ▸ hsi, fun rc' hsi' => (evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwp).symm,
    fun _ hfn => nativeBinRcSpecCore_of_alignedSlabIndep bin
      (multi5_universal_alignedSlabIndep bin hmem) hfn⟩

/-- **Full `6/6` `multi6VerifiedBins` Arbitrary-Circuit Execution Exactness** (discharging `5/6`
unconditionally and Binary #3 `cecFdVerifiedBin` modulo `CecFdPairTailRelocHyp`). -/
theorem m4_multi6_arbCircuit_exec_exact_of_fdPairHyp (hfd : CecFdPairTailRelocHyp) :
    ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat)
      (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)),
      NativeBinAlignedSlabIndep bin b0 b1 workCap
        (NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp) ∧
      (∀ rc', NativeBinAlignedSlabIndep bin b0 b1 workCap rc' →
        rc' = NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bin xs m Q X → Func.wp Γ body xs m Q X) := by
  intro bin hmem b0 b1 workCap hwp
  obtain ⟨rc, hsi⟩ := multi6_universal_alignedSlabIndep_of_fdPairHyp hfd bin hmem b0 b1 workCap hwp
  have heq := evalNativeBinRc_eq_of_alignedSlabIndep hsi hwp
  refine ⟨heq ▸ hsi, fun rc' hsi' => (evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwp).symm,
    fun _ hfn => nativeBinRcSpecCore_of_alignedSlabIndep bin
      (multi6_universal_alignedSlabIndep_of_fdPairHyp hfd bin hmem) hfn⟩

/-- **Flagship Unconditional Arbitrary-Circuit Kissat Exactness, `BVLogicalExpr.Unsat`, & SAT
Anti-Unsoundness Theorem:**
For **ALL** `b0 b1 : ByteArray`, `workCap : Nat` with `b0.size + b1.size + workCap ≤ qbe3MaxBytes`
(with ZERO `Qbe3WpSingleton` assumption!):
1. `Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap)` holds,
2. For EVERY `hwp`, `NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap (evalNativeBinRc
   ... hwp)` holds and is unique across all placements,
3. `(bvSolveBufProc workCap).Returns #[b0.data.toList, b1.data.toList] ⟨(evalNativeBinRc
   ...).toBitVec, #[]⟩` holds,
4. When `evalNativeBinRc ... hwp = 20`, `bvSolveBufPost` holds AND for EVERY reflected
   `e : BVLogicalExpr` with `BVProg.parse b0.data.toList = some e`, **`e.Unsat`** holds,
5. **SAT / non-UNSAT anti-unsoundness**: whenever `BVProg.parse b0.data.toList = some e` and
   `¬ e.Unsat`, **`evalNativeBinRc ... hwp ≠ 20`** AND no placement returns `20`! -/
theorem m4_bvSolve_arbCircuit_exact_and_unsat (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap) ∧
    ∀ (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
        (zeroByteArray workCap)),
      let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
        workCap hwp
      NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
      (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc' = rc) ∧
      (bvSolveBufProc workCap).Returns #[b0.data.toList, b1.data.toList] ⟨rc.toBitVec, #[]⟩ ∧
      (rc = 20 →
        bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨20#64, #[]⟩ ∧
        ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
      (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat →
        rc ≠ 20 ∧ ∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' →
          rc' ≠ 20) := by
  have hsing := bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  refine ⟨hsing, fun hwp => ?_⟩
  obtain ⟨hsi, huniq, _⟩ :=
    m4_multi5_arbCircuit_exec_exact bvSolveVerifiedBin List.mem_cons_self b0 b1 workCap hwp
  let sb0 := SizedBytes.ofByteArray b0
  let sb1 := SizedBytes.ofByteArray b1
  have hba0 : sb0.toByteArray = b0 := SizedBytes.toByteArray_ofByteArray b0
  have hba1 : sb1.toByteArray = b1 := SizedBytes.toByteArray_ofByteArray b1
  have hin : sizedInputs #[sb0, sb1] = #[b0.data.toList, b1.data.toList] := by
    simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, sb0, sb1,
      SizedBytes.toList_ofByteArray]
  have hdom : (bvSolveBufProc workCap).dom (sizedInputs #[sb0, sb1]) = true := by
    rw [hin]
    have hlen : b0.data.toList.length + b1.data.toList.length + workCap ≤ qbe3MaxBytes := by
      rw [Array.length_toList, Array.length_toList]; exact hfit
    exact bvSolveBufDom_of_len_le (Nat.le_trans hlen m4_qbe3MaxBytes_le_maxArena)
  have hwpSb : Qbe3WpSingleton (bvSolveVerifiedBin.toSpecBin 2048).unit.mod
      (bvSolveVerifiedBin.toSpecBin 2048).entrySym
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap) := by
    change Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap)
    rw [hba0, hba1]; exact hwp
  have hret := SingleFile.NativeBinSpec.nativeBin_returns_of_evalNativeBinRc
    (b := bvSolveVerifiedBin.toSpecBin 2048) (P := bvSolveBufProc workCap)
    (workCap := workCap) (sb0 := sb0) (sb1 := sb1)
    rfl rfl rfl hdom hfit hwpSb
  have hrcEq :
      SingleFile.NativeBinSpec.evalNativeBinRc (bvSolveVerifiedBin.toSpecBin 2048)
        sb0.toByteArray sb1.toByteArray workCap hwpSb =
      NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp :=
    m4_evalNativeBinRc_congr hba0 hba1 hwpSb hwp
  rw [hin, hrcEq] at hret
  refine ⟨hsi, huniq, hret, fun h20 => ?_, fun e hparse hnot => ?_⟩
  · exact ⟨bvSolveBufPost_of_evalNativeBinRc_eq_20 b0 b1 workCap hwp h20,
      fun e hparse => unsat_of_evalNativeBinRc_eq_20_parse b0 b1 workCap e hwp h20 hparse⟩
  · have hne20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        b0 b1 workCap hwp ≠ 20 := fun h20 =>
      hnot (unsat_of_evalNativeBinRc_eq_20_parse b0 b1 workCap e hwp h20 hparse)
    exact ⟨hne20, fun rc' hsi' h20' => hne20 ((huniq rc' hsi').symm.trans h20')⟩

/-- Exact `O(1)`-AST packed-`Nat` companion to `m4_bvSolve_arbCircuit_exact_and_unsat` matching
`BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed` and `bv_decide_qbe.inKernel = true`.
-/
theorem m4_bvSolve_arbCircuit_packed_exact_and_unsat
    (wordCount packed n cfgBytes cfgNat workCap : Nat)
    (hv0 : Nat.shiftRight n (8 * (4 * wordCount)) = 1)
    (hv1 : Nat.shiftRight cfgNat (8 * cfgBytes) = 1)
    (hfit : Nat.ble (4 * wordCount + cfgBytes + workCap) qbe3MaxBytes = true) :
    Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap) ∧
    ∀ (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
        (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap)),
      let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        (decodeByteArray n) (decodeByteArray cfgNat) workCap hwp
      rc = evalNativeBinRc4 bvSolveVerifiedBin n cfgNat workCap hwp ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (decodeByteArray n) (decodeByteArray cfgNat) workCap rc ∧
      (∀ e : BVLogicalExpr,
        BVProg.parseWords (unpackWordsLE wordCount packed) = some e →
        Nat.shiftRight packed (32 * wordCount) = 0 →
        packed + Nat.shiftLeft 1 (32 * wordCount) = n →
        (rc = 20 → e.Unsat) ∧ (¬ e.Unsat → rc ≠ 20)) := by
  have hsing := bvSolve_qbe3WpSingleton_of_packed_len (4 * wordCount) cfgBytes n cfgNat workCap
    hv0 hv1 hfit
  have hsz0 : (decodeByteArray n).size = 4 * wordCount := by
    rw [decodeByteArray_size, byteLen_of_shiftRight_eq_one hv0]
  have hsz1 : (decodeByteArray cfgNat).size = cfgBytes := by
    rw [decodeByteArray_size, byteLen_of_shiftRight_eq_one hv1]
  have hfitBA : (decodeByteArray n).size + (decodeByteArray cfgNat).size + workCap ≤
      qbe3MaxBytes := by
    rw [hsz0, hsz1]; exact Nat.le_of_ble_eq_true hfit
  have ⟨_, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat (decodeByteArray n)
    (decodeByteArray cfgNat) workCap hfitBA
  refine ⟨hsing, fun hwp => ?_⟩
  have ⟨hsi, _, _, _, _⟩ := hall hwp
  refine ⟨rfl, hsi, fun e hparse hbound hn => ⟨fun h20 =>
    unsat_of_evalNativeBinRc_eq_20_packed wordCount packed n cfgNat workCap e hwp h20 hparse
      hbound hn,
    fun hnot h20 => hnot (unsat_of_evalNativeBinRc_eq_20_packed wordCount packed n cfgNat workCap e
      hwp h20 hparse hbound hn)⟩⟩

/-- Exact return-code theorem (`= 20`) for ANY fitting `(b0, b1, workCap)` satisfying
`bvSolveTrivialUnsatCond` at canonical `qbe3` addresses with `8 ≤ b1.size`. -/
theorem m4_bvSolve_arbCircuit_trivialUnsat_eq_20 (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (h8 : 8 ≤ b1.size)
    (htriv : bvSolveTrivialUnsatCond qbe3P0 b0.data.toList (qbe3P2 b0 b1)
      (BitVec.ofNat 64 workCap) (BitVec.ofNat 64 (NatBytes.decodeU64LE (b1.data.toList.take 8))))
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap)) :
    NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 20 := by
  obtain ⟨Γ, hMod, hWpFn⟩ := m4_bvSolveBuf_triv_env_ok
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hq : qbe3MaxBytes = 2 ^ 36 := rfl
  have hl0 : (BitVec.ofNat 64 b0.size).toNat = b0.data.toList.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Array.length_toList]; rfl
  have hl1 : (BitVec.ofNat 64 b1.size).toNat = b1.data.toList.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Array.length_toList]; rfl
  have hwc : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm0 := qbe3InitMem_arenaMem hfit'
  dsimp only [qbe3Bufs, arenaMem] at hm0; rw [sep_emp] at hm0
  have hmReg : (bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
      region (qbe3P2 b0 b1) (BitVec.ofNat 64 workCap).toNat ⋆ emp)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by
    rw [hwc, sep_emp]
    have h1 : ((bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList) ⋆
        bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList)
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by
      dsimp only [bytes]; exact sep_cast hm0 (sep_assoc _ _ _).symm
    exact sep_mono_r (fun _ hb => ⟨(zeroByteArray workCap).data.toList,
      by rw [zeroByteArray_data_toList, List.length_replicate], hb.symm⟩) h1
  have hb1Len : b1.data.toList.length = b1.size := by rw [Array.length_toList]; rfl
  have hwpCall := hWpFn qbe3P0 (BitVec.ofNat 64 b0.size) (qbe3P1 b0) (BitVec.ofNat 64 b1.size)
    (qbe3P2 b0 b1) (BitVec.ofNat 64 workCap) b0.data.toList b1.data.toList
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) emp (fun rets _ => rets.1 = 20#64)
    hl0 hl1 (by rw [hb1Len]; omega) hmReg
    (fun hlt => by rw [hb1Len] at hlt; omega)
    (fun _ r _ _ _ htr => htr htriv)
  have hargs : (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size,
      qbe3P2 b0 b1, BitVec.ofNat 64 workCap, ()) =
      qbe3Args b0 b1 (zeroByteArray workCap) := by
    simp [qbe3Args, zeroByteArray_size]
  rw [hargs] at hwpCall
  let body : Func qbe3Sig [i64] := bvSolveBufFn.body
  have hmem : (⟨"bv_solve_bytes_buf", qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveBufUnit.mod.fns :=
    bvSolveBufFn_mem_unit
  have hwp_all : Func.wp (Env.ofModule bvSolveBufUnit.mod Γ) body
      (qbe3Args b0 b1 (zeroByteArray workCap)) (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun rets _ => rets.1 = 20#64) (fun _ _ _ _ => False) := by
    rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
    have ⟨hwf, hcalls, _⟩ := hMod.fnsOk pre ⟨"bv_solve_bytes_buf", qbe3Sig, [i64], body⟩
      post' hsplit
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwpCall
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [bvSolveBufUnit_externs] at he
  obtain ⟨e, hrun⟩ := evalQbe3Wp_witness bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
    (zeroByteArray workCap) hwp
  have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines bvSolveBufUnit.mod)
    hMod.nodup hmem
  unfold interpQbe3Call at hrun
  rw [hlook] at hrun; dsimp only at hrun
  have hwfB : body.Wf := hMod.wf_mem hmem
  have hren := Func.renorm_spec hwfB hwp_all
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  have hEnv := flatEnv_sound_of_moduleOk hMod bvSolveBufUnit_externs
    (FlatModule.ofModule_refines bvSolveBufUnit.mod)
  have hok := specInterpFlat_sound (FlatModule.ofModule bvSolveBufUnit.mod)
    (Env.ofModule bvSolveBufUnit.mod Γ) hEnv (2 ^ e) _ _ [] []
    (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) .nil hren
  rw [evalNativeBinRc_eq_fst]
  cases hs : specInterpFlat (FlatModule.ofModule bvSolveBufUnit.mod) (2 ^ e) []
      (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) with
  | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
  | ok rets' m'' =>
    rw [hs] at hrun hok
    dsimp only [SpecOk] at hok
    unfold qbe3ReadOut at hrun
    cases h0 : m''.loadBytes qbe3P0 b0.size <;>
      cases h1 : m''.loadBytes (qbe3P1 b0) b1.size <;>
      cases h2 : m''.loadBytes (qbe3P2 b0 b1) (zeroByteArray workCap).size <;>
      simp only [h0, h1, h2] at hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · cases hrun
    · have h1eq := congrArg Prod.fst (Option.some.inj hrun)
      have hbv : (evalQbe3Wp bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap) hwp).1.toBitVec = (20 : UInt64).toBitVec := by
        rw [← h1eq]; simpa using hok
      exact UInt64.eq_of_toBitVec_eq hbv

/-- Exact return-code theorem (`= 0`) for ANY fitting `(b0, b1, workCap)` with short `cfg`
buffer (`b1.size < 8`): `bv_solve_bytes_buf` immediately short-circuits and returns `0`. -/
theorem m4_bvSolve_arbCircuit_shortCfg_eq_0 (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hlt8 : b1.size < 8)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap)) :
    NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 0 := by
  have hsi : NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap 0 := by
    refine ⟨hfit, bvSolveBufUnit.env, bvSolveBufFn.body, bvSolveBufUnit.modOk,
      bvSolveBufFn_mem_unit, ?_⟩
    intro p0 p1 p2 m _ _ _ _ _ _
    simp only [Func.wp, bvSolveBufFn, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
    have hq : qbe3MaxBytes = 2 ^ 36 := rfl
    refine ⟨fun _ => rfl, fun hnot => ?_⟩
    have hlt : (BitVec.ofNat 64 b1.size).ult 8 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
        show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega : b1.size < 2 ^ 64)]
      exact hlt8
    rw [hlt] at hnot; cases hnot
  exact evalNativeBinRc_eq_of_alignedSlabIndep hsi hwp

/-- **Impossibility of a Constant Stub (`m4_no_constant_stub_faithful_bvSolve`):**
NO single constant `c : UInt64` can agree with `evalNativeBinRc bvSolveBufUnit.mod
"bv_solve_bytes_buf"` across all fitting circuits `(b0, b1, workCap)` (proved directly from
`nvProgBytes` returning `20` vs `ByteArray.empty` returning `0`, `20 ≠ 0`)! -/
theorem m4_no_constant_stub_faithful_bvSolve :
    ¬ ∃ c : UInt64,
      ∀ (b0 b1 : ByteArray) (workCap : Nat)
        (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap)),
        NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = c :=
  by
  rintro ⟨c, hc⟩
  let b0U : ByteArray := ByteArray.mk nvProgBytes.toArray
  let b1U : ByteArray := ByteArray.mk (NatBytes.encodeU64LE nvFuel.toNat).toArray
  have hb0Sz : b0U.size = 52 := rfl
  have hb1Sz : b1U.size = 8 := rfl
  have hfitU : b0U.size + b1U.size + 4096 ≤ qbe3MaxBytes := by
    rw [hb0Sz, hb1Sz]; unfold qbe3MaxBytes; decide
  have hP2Eq : qbe3P2 b0U b1U = BitVec.ofNat 64 (qbe3BaseAddr + 4096 + 4096) := by
    unfold qbe3P2; rw [hb0Sz, hb1Sz]; rfl
  have hFuelEq : BitVec.ofNat 64 (NatBytes.decodeU64LE (b1U.data.toList.take 8)) = nvFuel := by
    decide
  have htriv : bvSolveTrivialUnsatCond qbe3P0 b0U.data.toList (qbe3P2 b0U b1U)
      (BitVec.ofNat 64 4096) (BitVec.ofNat 64 (NatBytes.decodeU64LE (b1U.data.toList.take 8))) := by
    rw [hP2Eq, hFuelEq]
    change bvSolveTrivialUnsatCond qbe3P0 nvProgBytes (BitVec.ofNat 64 (qbe3BaseAddr + 4096 + 4096))
      (BitVec.ofNat 64 4096) nvFuel
    refine ⟨by decide, by decide, by decide,
      by rw [qbe3P0_toNat, show nvProgBytes.length = 52 from rfl]; unfold qbe3BaseAddr; decide,
      by unfold qbe3BaseAddr; decide,
      by unfold qbe3BaseAddr; decide,
      nvProgBytes_valid, ⟨by decide, by decide⟩, ?_, by decide⟩
    intro i hi
    have h3 : u32At nvProgBytes 3 = 1 := by decide
    have hi0 : i = 0 := by omega
    subst hi0; decide
  have hwpU := bvSolve_universal_qbe3WpSingleton b0U b1U 4096 hfitU
  have h20 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      b0U b1U 4096 hwpU = 20 :=
    m4_bvSolve_arbCircuit_trivialUnsat_eq_20 b0U b1U 4096 hfitU (by rw [hb1Sz]; decide) htriv hwpU
  have hfit0 : ByteArray.empty.size + ByteArray.empty.size + 0 ≤ qbe3MaxBytes := by
    unfold qbe3MaxBytes; decide
  have hwp0 := bvSolve_universal_qbe3WpSingleton ByteArray.empty ByteArray.empty 0 hfit0
  have h0 : NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      ByteArray.empty ByteArray.empty 0 hwp0 = 0 :=
    m4_bvSolve_arbCircuit_shortCfg_eq_0 ByteArray.empty ByteArray.empty 0 hfit0 (by decide) hwp0
  have heq : (20 : UInt64) = 0 := (h20.symm.trans (hc b0U b1U 4096 hwpU)).trans
    ((hc ByteArray.empty ByteArray.empty 0 hwp0).symm.trans h0)
  cases heq

/-! ## 3. 19-Rule `WFStd3CastB` Multi-Circuit Conservativity, `EnvModel`, & `UnivV2AccelSound` -/

/-- Pure predicate characterizing any collection `R : VDefEq → Prop` of closed (`uvars = 0`)
accelerated `whnf` reduction rules already derivable in 19-rule `IsDefEqCastB` (`0` new open
structures). -/
@[expose] def ValidQbe3WhnfRulesCastB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (R : VDefEq → Prop) : Prop :=
  ∀ df, R df →
    df.uvars = 0 ∧
    df.lhs.WF 0 0 ∧ df.rhs.WF 0 0 ∧ df.type.WF 0 0 ∧
    ∀ U v, IsDefEqCastB InBound bud env oc U v [] df.lhs df.rhs df.type

/-- Every 13-rule `ValidQbe3WhnfRulesB` rule set immediately upgrades to 19-rule
`ValidQbe3WhnfRulesCastB` via `isDefEqB_to_castB`. -/
theorem validQbe3WhnfRulesB_to_castB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {R : VDefEq → Prop}
    (hR : ValidQbe3WhnfRulesB InBound bud env R) :
    ValidQbe3WhnfRulesCastB InBound bud env oc R := fun df hdf =>
  let ⟨huv, hl, hr, ht, hder⟩ := hR df hdf
  ⟨huv, hl, hr, ht, fun U v => isDefEqB_to_castB (hder U v)⟩

/-- Union closure for `ValidQbe3WhnfRulesCastB`: combining any two valid multi-circuit rule sets
(e.g., 4-arg `nb4` + 5-arg `nb5`, or UNSAT + SAT circuits) preserves `ValidQbe3WhnfRulesCastB`. -/
theorem validQbe3WhnfRulesCastB_union {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {R₁ R₂ : VDefEq → Prop}
    (h1 : ValidQbe3WhnfRulesCastB InBound bud env oc R₁)
    (h2 : ValidQbe3WhnfRulesCastB InBound bud env oc R₂) :
    ValidQbe3WhnfRulesCastB InBound bud env oc (fun df => R₁ df ∨ R₂ df) :=
  fun df hdf => hdf.elim (h1 df) (h2 df)

/-- **19-Rule Syntactic Conservativity (`isDefEqCastB_withQbe3WhnfRules_conservative`):**
Adding ANY collection `R` of verified `ValidQbe3WhnfRulesCastB` accelerated `whnf` rules to `env`
adds **ZERO** new 19-rule `IsDefEqCastB` / `HasTypeCastB` derivations! -/
theorem isDefEqCastB_withQbe3WhnfRules_conservative {InBound : Nat → Prop}
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {R : VDefEq → Prop}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hR : ValidQbe3WhnfRulesCastB InBound bud env oc R)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 hw1 hw2 heq hok => exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast ih1 ih2
  | ctx_conv hB _ _ ih1 ih2 => exact .ctx_conv hB ih1 ih2
  | lam_congr_dom hB _ _ ih1 ih2 => exact .lam_congr_dom hB ih1 ih2
  | proj_coherence_prop hoc hp1 hi1 hp2 hi2 hf1 hih1 hf2 hih2 hm1 hm2 _ hBu _ _ _ _ _
      ihe ihTy ihP1 ihP2 ihR1 ihR2 =>
      exact .proj_coherence_prop hoc hp1 hi1 hp2 hi2 hf1 hih1 hf2 hih2 hm1 hm2
        ihe hBu ihTy ihP1 ihP2 ihR1 ihR2
  | proj_coherence_sort hoc hI hlI hokI hR0 hlR1 hokR1 hlR2 hokR2 hp1 hi1 hp2 hi2 hf1 hih1 hf2
      hih2 hm1 hm2 _ hBu hB1 hB2 _ _ _ _ _ _ _ ihe ihTy ihF1 ihM1 ihF2 ihM2 ihS1 ihS2 =>
      exact .proj_coherence_sort hoc hI hlI hokI hR0 hlR1 hokR1 hlR2 hokR2 hp1 hi1 hp2 hi2
        hf1 hih1 hf2 hih2 hm1 hm2 ihe hBu hB1 hB2 ihTy ihF1 ihM1 ihF2 ihM2 ihS1 ihS2
  | proj_coherence_eqTy hoc hI hlI hokI hR0 hlR1 hokR1 hlR2 hokR2 hp1 hi1 hp2 hi2 hf1 hih1 hf2
      hih2 hm1 hm2 _ hBu hBs _ _ _ _ _ _ _ _ ihe ihTy ihP ihF1 ihM1 ihF2 ihM2 ihR1 ihR2 =>
      exact .proj_coherence_eqTy hoc hI hlI hokI hR0 hlR1 hokR1 hlR2 hokR2 hp1 hi1 hp2 hi2
        hf1 hih1 hf2 hih2 hm1 hm2 ihe hBu hBs ihTy ihP ihF1 ihM1 ihF2 ihM2 ihR1 ihR2
  | @extra Γ' df ls hdf hlen hwf hok =>
    have hLiftRule : R df →
        IsDefEqCastB InBound bud env oc U v Γ'
          (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) := fun hRdf => by
      obtain ⟨huv, hlWf, hrWf, htWf, hder⟩ := hR df hRdf
      have hlsNil : ls = [] := List.eq_nil_of_length_eq_zero (hlen.trans huv)
      subst hlsNil
      have h0 := hder U v
      have hl0 : CtxLift 0 Γ'.length [] Γ' := by
        simpa using CtxLift.zero (Γ := []) (Δ := Γ') rfl
      have hw := h0.liftN hcl hcur hl0
      rw [VExpr.liftN_closed hlWf.2, VExpr.liftN_closed hrWf.2, VExpr.liftN_closed htWf.2] at hw
      have hp0 : ([] : List VLevel) = VLevel.params 0 := rfl
      rw [hp0, VExpr.instL_id (U := 0) hlWf.1, VExpr.instL_id (U := 0) hrWf.1,
        VExpr.instL_id (U := 0) htWf.1]
      exact hw
    rcases hdf with hdfOld | hdfNew
    · rcases hok with hokOld | ⟨hRdf, _⟩
      · exact .extra hdfOld hlen hwf hokOld
      · exact hLiftRule hRdf
    · exact hLiftRule hdfNew

/-- **19-Rule `WFStd3CastB` Multi-Circuit Model Preservation & `False` Consistency:**
For ANY `WFStd3CastB (fun k => k ≤ 8) budSub bud env oc` environment with canonical `False` and
ANY collection `R` of `ValidQbe3WhnfRulesCastB` accelerated rules:
1. 19-rule `IsDefEqCastB` conservativity holds over `env.addDefEqs R`,
2. There exists `M : ConstInterp boundedHierarchy8` satisfying `EnvModel`, `HasAllStdHooks`,
   `DefEqSemHasType`, AND `OneCtorProjSem` for `(budWithQbe3Rules bud R, env.addDefEqs R)`,
3. **`¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc 0
   (fun _ => 0) [] t (.const stdFalseName [])`**! -/
theorem wfStd3CastB_withQbe3WhnfRules_model_and_consistent
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {R : VDefEq → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hR : ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    (∀ U v Γ e1 e2 A,
      IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v Γ e1 e2 A →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ e1 e2 A) ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
      HasAllStdHooks boundedHierarchy8 (env.addDefEqs R) M ∧
      DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
      OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M oc) ∧
    (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc
      0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  obtain ⟨hcl, huses, _, M, hM, _, hhooks, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf
  have hcons := fun U v Γ e1 e2 A h =>
    isDefEqCastB_withQbe3WhnfRules_conservative hcl hwf.curIdx_lt hR
      (U := U) (v := v) (Γ := Γ) (e1 := e1) (e2 := e2) (A := A) h
  have hRuleSound : ∀ (df : VDefEq) (us : List Nat), R df → us.length = df.uvars →
      let v := fun i => us.getD i 0
      let T := evalExpr boundedHierarchy8 M v [] df.type
      (boundedHierarchy8.IsSetoid T ∧
       boundedHierarchy8.sEq T (evalExpr boundedHierarchy8 M v [] df.lhs)
         (evalExpr boundedHierarchy8 M v [] df.rhs)) ∧
      (SemHasType boundedHierarchy8 (env.addDefEqs R) M v [] [] df.lhs T ∧
       SemHasType boundedHierarchy8 (env.addDefEqs R) M v [] [] df.rhs T) := by
    intro df us hRdf _
    obtain ⟨_, _, _, _, hder⟩ := hR df hRdf
    have hs := (hder 0 (fun i => us.getD i 0)).sound hcl huses hM hDef h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    exact ⟨⟨hs.2.1, hs.2.2.1⟩,
      m4_semHasType_addDefEqs hs.2.2.2.1, m4_semHasType_addDefEqs hs.2.2.2.2⟩
  have hM' : EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M :=
    { consts_ok := hM.consts_ok
      defeqs_ok := fun df us hdf hlen hok => by
        rcases hdf with hdfOld | hdfNew
        · rcases hok with hokOld | ⟨hRdf, _⟩
          · exact hM.defeqs_ok df us hdfOld hlen hokOld
          · exact (hRuleSound df us hRdf hlen).1
        · exact (hRuleSound df us hdfNew hlen).1 }
  have hDef' : DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M := by
    intro df us hdf hlen hok
    rcases hdf with hdfOld | hdfNew
    · rcases hok with hokOld | ⟨hRdf, _⟩
      · have h0 := hDef df us hdfOld hlen hokOld
        exact ⟨m4_semHasType_addDefEqs h0.1, m4_semHasType_addDefEqs h0.2⟩
      · exact (hRuleSound df us hRdf hlen).2
    · exact (hRuleSound df us hdfNew hlen).2
  refine ⟨hcons, ⟨M, hM', hhooks, hDef', h1c⟩, ?_⟩
  rintro ⟨t, ht⟩
  exact wfStd3CastB_consistent_bounded hwf hFalse ⟨t, hcons 0 (fun _ => 0) [] t t _ ht⟩

/-- One 5-arg `VDefEq` `whnf`-reduction rule matching `lk_sf_v2_native_bin5_cb` (`evalNativeBinRc
sym (ByteArray.mk b0) (ByteArray.mk b1) workCap h' ≡ NatLit rc : Nat`). -/
@[expose] def m4Nb5WhnfRule (evalWpName : LkName) (C : NativeBinSyntaxCodec)
    (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h' : VExpr) (rc : UInt64) : VDefEq :=
  ⟨0, vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h', vV2Nb5OutExpr rc, vV2Nb5OutType⟩

/-- Simultaneous arbitrary-circuit 4-arg `lk_sf_v2_native_bin_cb` reduction rule family across ALL
`bin ∈ bins` and ALL fitting `(b0, b1, workCap)` (covering BOTH UNSAT `rc = 20` and SAT/unknown
`rc ≠ 20` simultaneously!). -/
@[expose] def m4ArbNb4WhnfRules (ns : Qbe3KernelNames) (C : NativeBinSyntaxCodec)
    (bins : List VerifiedNativeBin) (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (df : VDefEq) : Prop :=
  ∃ (bin : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat)
    (h : LkExpr) (h' : VExpr) (rc : UInt64),
    bin ∈ bins ∧
    b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
    TrExprS env lkenv [] .empty h h' ∧
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
      (vMkNbExpectedSingletonApp ns C bin b0 b1 workCap) ∧
    LkExprClosedStd3 lkenv h ∧
    h'.WF 0 0 ∧
    NativeBinAlignedSlabIndep bin b0 b1 workCap rc ∧
    df = nativeBinWhnfRule C bin b0 b1 workCap h' rc

/-- Simultaneous arbitrary-circuit 5-arg `lk_sf_v2_native_bin5_cb` reduction rule family across ALL
`bin ∈ bins`, ALL matching symbols `symBs` (`V2SymMatchesBin`), and ALL fitting `(b0, b1, workCap)`
(covering BOTH UNSAT `rc = 20` and SAT/unknown `rc ≠ 20` simultaneously!). -/
@[expose] def m4ArbNb5WhnfRules (evalWpName wpHeadName : LkName) (C : NativeBinSyntaxCodec)
    (bins : List VerifiedNativeBin) (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (df : VDefEq) : Prop :=
  ∃ (bin : VerifiedNativeBin) (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat)
    (h : LkExpr) (h' : VExpr) (rc : UInt64),
    bin ∈ bins ∧
    V2SymMatchesBin symBs bin ∧
    b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
    TrExprS env lkenv [] .empty h h' ∧
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
      (vV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
    LkExprClosedStd3 lkenv h ∧
    (trStrLit symBs).WF 0 0 ∧
    h'.WF 0 0 ∧
    NativeBinAlignedSlabIndep bin b0 b1 workCap rc ∧
    df = m4Nb5WhnfRule evalWpName C symBs b0 b1 workCap h' rc

/-- Every passing 4-arg `lkQbe3ProofGateB8` hit populates `m4ArbNb4WhnfRules`. -/
theorem m4ArbNb4WhnfRules_of_proofGate {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bins : List VerifiedNativeBin} {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0)
    (hsi : NativeBinAlignedSlabIndep bin b0 b1 workCap rc) :
    ∃ h', TrExprS env lkenv [] .empty h h' ∧
      m4ArbNb4WhnfRules ns C bins bud env lkenv (nativeBinWhnfRule C bin b0 b1 workCap h' rc) := by
  obtain ⟨_, h', ty', htrH, htrTy, htyB, hstd3⟩ := hgate
  rw [trExprS_nbExpectedSingletonType_inv htrTy] at htyB
  exact ⟨h', htrH, bin, b0, b1, workCap, h, h', rc, hbin, hfit, htrH, htyB, hstd3,
    hhWf h' htrH, hsi, rfl⟩

/-- Every passing 5-arg `lkQbe3ProofGateB8` hit populates `m4ArbNb5WhnfRules`. -/
theorem m4ArbNb5WhnfRules_of_proofGate {evalWpName wpHeadName : LkName}
    {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin} {bud : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {symBs : List UInt8} (hSym : V2SymMatchesBin symBs bin)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap))
    (hStrWf : (trStrLit symBs).WF 0 0)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0)
    (hsi : NativeBinAlignedSlabIndep bin b0 b1 workCap rc) :
    ∃ h', TrExprS env lkenv [] .empty h h' ∧
      m4ArbNb5WhnfRules evalWpName wpHeadName C bins bud env lkenv
        (m4Nb5WhnfRule evalWpName C symBs b0 b1 workCap h' rc) := by
  obtain ⟨_, h', ty', htrH, htrTy, htyB, hstd3⟩ := hgate
  rw [trExprS_v2Nb5ExpectedType_inv htrTy] at htyB
  exact ⟨h', htrH, bin, symBs, b0, b1, workCap, h, h', rc, hbin, hSym, hfit, htrH, htyB, hstd3,
    hStrWf, hhWf h' htrH, hsi, rfl⟩

/-- **All-Circuits 4-Arg Multi-Binary Validity (`ValidQbe3WhnfRulesB` /
`ValidQbe3WhnfRulesCastB`):**
for ANY `bins : List VerifiedNativeBin` in a `WFStd3B` environment satisfying
`VEnvFaithfulNativeBins`, the ENTIRE arbitrary-circuit rule family `m4ArbNb4WhnfRules` (across all
UNSAT and SAT circuits simultaneously!) satisfies `ValidQbe3WhnfRulesB` and
`ValidQbe3WhnfRulesCastB`. -/
theorem m4ArbNb4WhnfRules_valid_castB {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bins : List VerifiedNativeBin} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env) :
    ValidQbe3WhnfRulesB (fun k => k ≤ 8) bud env (m4ArbNb4WhnfRules ns C bins bud env lkenv) ∧
    ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc
      (m4ArbNb4WhnfRules ns C bins bud env lkenv) := by
  have hB : ValidQbe3WhnfRulesB (fun k => k ≤ 8) bud env
      (m4ArbNb4WhnfRules ns C bins bud env lkenv) := by
    rintro df ⟨bin, b0, b1, workCap, _, h', rc, hbin, _, _, htyB, _, hhWf, hsi, rfl⟩
    have hwfMod : ModuleWf bin.unit.mod := moduleWf_of_moduleOk bin.unit.modOk
    have htyQbe : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] h'
        (vMkQbe3WpSingletonApp ns C.base bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) :=
      IsDefEqB.defeq (by simp [VLevel.eval]) (hfaith.expectedType_defEq bin hbin b0 b1 workCap) htyB
    have hwpSem := m4_qbe3WpSingleton_of_hasTypeB8 hwf hfaith.base hwfMod htyQbe
    have hrcEq : rc = NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem :=
      (evalNativeBinRc_eq_of_alignedSlabIndep hsi hwpSem).symm
    refine ⟨rfl, m4_vMkEvalNativeBinRcApp_wf C bin b0 b1 workCap hhWf, C.vUInt64_wf rc,
      C.vUInt64Type_wf, fun U v => ?_⟩
    rw [hrcEq]
    exact hfaith.evalNativeBinRc_defEq bin hbin b0 b1 workCap hwpSem h' htyB U v
  exact ⟨hB, validQbe3WhnfRulesB_to_castB hB⟩

/-- **All-Circuits 5-Arg Multi-Binary Validity (`V2Nb5EnvPinnedFaithfulB8` →
`ValidQbe3WhnfRulesCastB`):**
for ANY `bins : List VerifiedNativeBin` in an environment satisfying `UnivV2AccelSound`'s NB5
contract `V2Nb5EnvPinnedFaithfulB8`, the ENTIRE arbitrary-circuit 5-arg rule family
`m4ArbNb5WhnfRules` (across all UNSAT and SAT circuits simultaneously!) satisfies
`ValidQbe3WhnfRulesB` and `ValidQbe3WhnfRulesCastB`. -/
theorem m4ArbNb5WhnfRules_valid_castB {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {bins : List VerifiedNativeBin}
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hPF : V2Nb5EnvPinnedFaithfulB8 ns C evalWpName wpHeadName bins bud env lkenv) :
    ValidQbe3WhnfRulesB (fun k => k ≤ 8) bud env
      (m4ArbNb5WhnfRules evalWpName wpHeadName C bins bud env lkenv) ∧
    ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc
      (m4ArbNb5WhnfRules evalWpName wpHeadName C bins bud env lkenv) := by
  obtain ⟨hwf, hfaithBase, _, hExpImp, hVDef, _⟩ := hPF
  have hB : ValidQbe3WhnfRulesB (fun k => k ≤ 8) bud env
      (m4ArbNb5WhnfRules evalWpName wpHeadName C bins bud env lkenv) := by
    rintro df ⟨bin, symBs, b0, b1, workCap, _, h', rc, hbin, hSym, _, _, htyB, _, hStrWf, hhWf,
      hsi, rfl⟩
    have hwfMod : ModuleWf bin.unit.mod := moduleWf_of_moduleOk bin.unit.modOk
    obtain ⟨hq, htyQbe⟩ := hExpImp bin hbin symBs hSym b0 b1 workCap h' htyB
    have hwpSem := m4_qbe3WpSingleton_of_hasTypeB8 hwf hfaithBase hwfMod htyQbe
    have hrcEq : rc = NativeBinCb.evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem :=
      (evalNativeBinRc_eq_of_alignedSlabIndep hsi hwpSem).symm
    refine ⟨rfl, m4_vV2Nb5TriggerExpr_wf evalWpName C symBs b0 b1 workCap hStrWf hhWf,
      m4_trNatLit_wf rc.toNat, m4_vV2Nb5OutType_wf, fun U v => ?_⟩
    rw [hrcEq]
    exact hVDef bin hbin symBs hSym b0 b1 workCap hwpSem h' htyB U v
  exact ⟨hB, validQbe3WhnfRulesB_to_castB hB⟩

/-- **Simultaneous Multi-Circuit UNSAT (`rc = 20`) + SAT/Unknown (`rc ≠ 20`) Joint CIC Soundness:**
In ONE single faithful `WFStd3CastB (fun k => k ≤ 8)` environment satisfying
`VEnvFaithfulNativeBins` and `V2Nb5EnvPinnedFaithfulB8` over `bins` (`bvSolveVerifiedBin ∈ bins`),
adding the combined 4-arg + 5-arg rule family `R := m4ArbNb4WhnfRules ∪ m4ArbNb5WhnfRules`:
1. Preserves 19-rule `IsDefEqCastB`, 5-part `EnvModel boundedHierarchy8` (`EnvModel`,
   `HasAllStdHooks`, `DefEqSemHasType`, `OneCtorProjSem`), AND `¬ ∃ t, HasTypeCastB ... False`,
2. For EVERY fitting UNSAT circuit `(b0_u, b1_u, w_u)` returning `20` and reflecting `e_u`, proves
   `e_u.Unsat` AND `rc_u = 20`,
3. Simultaneously, for EVERY fitting SAT circuit `(b0_s, b1_s, w_s)` reflecting `e_s` with
   `¬ e_s.Unsat`, proves `rc_s ≠ 20` (hence `rc_u ≠ rc_s` — zero `0 = 20` unsoundness!),
4. Every passing 4-arg or 5-arg Kissat hit on either circuit is unconditionally justified in
   `env.addDefEqs R`! -/
theorem m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {bins : List VerifiedNativeBin} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hfaith4 : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hPF5 : V2Nb5EnvPinnedFaithfulB8 ns C evalWpName wpHeadName bins bud env lkenv) :
    let R : VDefEq → Prop := fun df =>
      m4ArbNb4WhnfRules ns C bins bud env lkenv df ∨
      m4ArbNb5WhnfRules evalWpName wpHeadName C bins bud env lkenv df
    ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R ∧
    (∀ U v Γ e1 e2 A,
      IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v Γ e1 e2 A →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ e1 e2 A) ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
      HasAllStdHooks boundedHierarchy8 (env.addDefEqs R) M ∧
      DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
      OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M oc) ∧
    (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc
      0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (∀ (b0u b1u b0s b1s : ByteArray) (wu ws : Nat) (eu es : BVLogicalExpr),
      b0u.size + b1u.size + wu ≤ qbe3MaxBytes →
      b0s.size + b1s.size + ws ≤ qbe3MaxBytes →
      BVProg.parse b0u.data.toList = some eu →
      BVProg.parse b0s.data.toList = some es →
      ¬ es.Unsat →
      ∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u (zeroByteArray wu))
        (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s (zeroByteArray ws)),
        let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
          wu hwpu
        let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
          ws hwps
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0u b1u wu rcu ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0s b1s ws rcs ∧
        (rcu = 20 → eu.Unsat ∧ rcu ≠ rcs) ∧
        rcs ≠ 20) := by
  have hV4 := (m4ArbNb4WhnfRules_valid_castB (oc := oc) (lkenv := lkenv) hPF5.1 hfaith4).2
  have hV5 := (m4ArbNb5WhnfRules_valid_castB (oc := oc) hPF5).2
  have hVU := validQbe3WhnfRulesCastB_union hV4 hV5
  obtain ⟨hCons, hMod, hNoF⟩ :=
    wfStd3CastB_withQbe3WhnfRules_model_and_consistent hwfCast hVU hFalse
  refine ⟨hVU, hCons, hMod, hNoF, ?_⟩
  intro b0u b1u b0s b1s wu ws eu es hfu hfs hpu hps hsat
  obtain ⟨hwpu, hallu⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0u b1u wu hfu
  obtain ⟨hwps, halls⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0s b1s ws hfs
  obtain ⟨hsiu, _, _, h20u, _⟩ := hallu hwpu
  obtain ⟨hsis, _, _, _, hsats⟩ := halls hwps
  have hne20s := (hsats es hps hsat).1
  exact ⟨hwpu, hwps, hsiu, hsis, fun h20 =>
    ⟨(h20u h20).2 eu hpu, fun heq => hne20s (heq.symm.trans h20)⟩, hne20s⟩

/-- **Milestone-4 End-to-End Arbitrary-Circuit `UnivV2AccelSound` Master Capstone
(`m4_arbCircuit_v2Accel_master_sound`, ZERO Open Structures!):**
Unites ALL of Milestone 4 in one single theorem over `MR 123` (`M = 0, fl = 128`, LIVE
`Ψ ≤ sfV2CanonΨ1b` binding `"lk_sf_v2_accel_cb"`):
1. `SfStrictModeVAccelSound cfg Ψ`, live `lk_tc_accel_dispatch`, unconditional `bvSolveVerifiedBin`
   `ModuleOk`, ALL `7/7` compiled TypeChecker entrypoints (`sfTcAll7CicIn`), AND ALL `4/4` compiled
   V2 TC adapters (`sfV2Ad4SpecsAt`) via `sfV2Accel_all4_ad_master_sound_M0_fl128`,
2. Simultaneous arbitrary-circuit 4-arg + 5-arg `WFStd3CastB` conservativity, 5-part `EnvModel
   boundedHierarchy8`, AND `¬ ∃ t, HasTypeCastB ... False` across ALL fitting circuits (UNSAT and
   SAT alike!),
3. Unconditional arbitrary-circuit `bvSolveVerifiedBin` exactness, `BVLogicalExpr.Unsat` for every
   `rc = 20` circuit, AND `rc ≠ 20` for every SAT circuit! -/
theorem m4_arbCircuit_v2Accel_master_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {nsL : LkAccelNames}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hpin4 : LkEnvPinnedForNativeBins nsQ C [bvSolveVerifiedBin]
      (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith4 : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env)
    (hPF5 : V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hFMv : V2ModeVEnvFaithfulB8 nsL bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    (hResTyWf : vResPairTy.WF 0 0) (hPairTyWf : vPairTy.WF 0 0)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2AccelHitWitnessB8 nsQ C evalWpName wpHeadName nsL bud env oc lkenv v lps Δ
            vRunSafeWp vEvalWp vResOkPair vPairNat execRel H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    let R : VDefEq → Prop := fun df =>
      m4ArbNb4WhnfRules nsQ C [bvSolveVerifiedBin] bud env lkenv df ∨
      m4ArbNb5WhnfRules evalWpName wpHeadName C [bvSolveVerifiedBin] bud env lkenv df
    SfStrictModeVAccelSound cfg Ψ ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
    ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R ∧
    (∀ U v0 Γ e1 e2 A,
      IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v0 Γ e1 e2 A →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc U v0 Γ e1 e2 A) ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
      HasAllStdHooks boundedHierarchy8 (env.addDefEqs R) M ∧
      DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
      OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M oc) ∧
    (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc
      0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (∀ (b0 b1 : ByteArray) (workCap : Nat),
      b0.size + b1.size + workCap ≤ qbe3MaxBytes →
      ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap),
        let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          workCap hwp
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
        (rc = 20 → ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
        (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat → rc ≠ 20)) := by
  have ⟨hAcc, _, _, h7, h4⟩ := sfV2Accel_all4_ad_master_sound_M0_fl128 deps api hL2Sub Ψexec ro
    cfg hL1Le hΨM hΨLe hB hmE hpin4 hfaith4 hPF5 hFMv hExecSound hResTyWf hPairTyWf hCb
    hs hdI hdE hAd
  have ⟨hVR, hCons, hMod, hNoF, _⟩ :=
    m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound hwfCast hFalse hfaith4 hPF5
  refine ⟨hAcc, h7, h4, hVR, hCons, hMod, hNoF, fun b0 b1 workCap hfit => ?_⟩
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit
  obtain ⟨hsi, _, _, h20, hsat⟩ := hall hwp
  exact ⟨hwp, hsi, fun h => (h20 h).2, fun e hp hn => (hsat e hp hn).1⟩

end

/-! ## 4. Direct `#assert_std3` Guards (100% Public Coverage) -/

#assert_std3 evalNativeBinRc4
#assert_std3 m4_evalNativeBinRc4_eq_6arg
#assert_std3 m4_evalNativeBinRc4_eq_spec
#assert_std3 m4_decodeByteArray_encodeByteArray
#assert_std3 m4_encodeByteArray_decodeByteArray
#assert_std3 m4_sizedBytes_decodeByteArray_roundtrip
#assert_std3 m4_sizedBytesLen?_encodeByteArray
#assert_std3 m4_decodeBytesNat?_encodeByteArray
#assert_std3 m4_packedWords_decodeByteArray_roundtrip
#assert_std3 m4_evalNativeBinRc4_encodeByteArray_eq
#assert_std3 m4_evalNativeBinRc4_sizedBytes_eq
#assert_std3 m4_evalNativeBinRc4_bvSolve_packed_unsat
#assert_std3 m4_nb5_symMatch_multi6
#assert_std3 m4_bvSolve_abi_meta_audit
#assert_std3 m4_evalNativeBinRc_eq_of_interpFn_canon
#assert_std3 m4_multi5_arbCircuit_exec_exact
#assert_std3 m4_multi6_arbCircuit_exec_exact_of_fdPairHyp
#assert_std3 m4_bvSolve_arbCircuit_exact_and_unsat
#assert_std3 m4_bvSolve_arbCircuit_packed_exact_and_unsat
#assert_std3 m4_bvSolve_arbCircuit_trivialUnsat_eq_20
#assert_std3 m4_bvSolve_arbCircuit_shortCfg_eq_0
#assert_std3 m4_no_constant_stub_faithful_bvSolve
#assert_std3 ValidQbe3WhnfRulesCastB
#assert_std3 validQbe3WhnfRulesB_to_castB
#assert_std3 validQbe3WhnfRulesCastB_union
#assert_std3 isDefEqCastB_withQbe3WhnfRules_conservative
#assert_std3 wfStd3CastB_withQbe3WhnfRules_model_and_consistent
#assert_std3 m4Nb5WhnfRule
#assert_std3 m4ArbNb4WhnfRules
#assert_std3 m4ArbNb5WhnfRules
#assert_std3 m4ArbNb4WhnfRules_of_proofGate
#assert_std3 m4ArbNb5WhnfRules_of_proofGate
#assert_std3 m4ArbNb4WhnfRules_valid_castB
#assert_std3 m4ArbNb5WhnfRules_valid_castB
#assert_std3 m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound
#assert_std3 m4_arbCircuit_v2Accel_master_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound
