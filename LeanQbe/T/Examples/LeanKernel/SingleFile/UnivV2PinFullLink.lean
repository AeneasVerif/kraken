/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecodeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Phase-4 Complete `.rodata` -> Decode -> Verify -> Dynamic Soundness Link
(`SingleFile/UnivV2PinFullLink`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `unsafe`, `0` `maxHeartbeats`, **ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Exact Pin-Match Bridge (`MR 165` -> `MR 163`):**
   - `lkPinConstMatch_to_lkSfPinMatchesInfo`, `lkEnvBlobPinsMatch_to_lkSfEnvPassesPins`,
     `lkEnvPinsMatch_to_lkSfEnvPassesPins`, `kwPinSpecs_noMData_and_not_refl`, and
     `lkEnvBlobPinsMatch_kwPinBlob_to_passesPins` bridge compiled `lk_sf_verify_env_pinned == 1`
     (`LkEnvPinsMatch` / `LkEnvBlobPinsMatch`) directly into `lkSfEnvPassesPins`.
2. **Compiled `.rodata` -> `lk_sf_decode_mode_v_blob` -> `lk_sf_verify_env_pinned == 1` ->
   `lkSfEnvPassesPins`:**
   - `decodeLkmvBlob_header_and_pins_bounds`,
     `lk_sf_v2_rodata_decode_verify_blob_to_passesPins` (arbitrary `LKMV` blob), and
     `lk_sf_v2_rodata_decode_verify_mv_kissat_cic_to_passesPins` (`mv_kissat_cic`, `2,018 B`,
     `workCap = 8192`, `stubRet = 20`, null Tier-1/Tier-3 heads).
3. **4-Stage End-to-End Dynamic Soundness Master Theorems (`M = 0, fl = 128`, ZERO Global
   `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
   - `lk_sf_v2_rodata_decode_verify_to_dyn_sound_M0_fl128`: chains `.rodata` `mv_kissat_cic` ->
     compiled `lk_sf_decode_mode_v_blob` -> compiled `lk_sf_verify_env_pinned == 1` ->
     `lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)` -> `MR 163`
     `sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128` (`SfStrictModeVAccelSound`, live
     `lk_tc_accel_dispatch`, `bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn`, and ALL `4/4`
     `lk_sf_v2_ad_*` adapters).
   - `lk_sf_v2_rodata_decode_verify_to_dynNb5PF_arbCircuit_sound_M0_fl128`: parametric over ANY
     `.rodata` `LKMV` blob with `LkSfModeVBlobTier13Null`, chaining into `MR 163`
     `sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128` AND `MR 167` arbitrary-circuit
     `m4ArbNb5WhnfRules` conservativity / `EnvModel` / consistency / UNSAT-and-SAT exactness.
   - `lk_sf_v2_rodata_decode_verify_to_m4ArbCircuit_master_sound`: dynamically gates `MR 167`
     `m4_arbCircuit_v2Accel_master_sound` directly behind compiled `.rodata` decode +
     `lk_sf_verify_env_pinned == 1` with ZERO global environment hypotheses.
4. **Compile-Time `MetaM`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Witness:**
   - `lk_sf_v2_pin_full_link_zero_hyp_witness` exercises ALL four stages on concrete `.rodata`
     `mv_kissat_cic` (`pfWitRo`), `lkenvPinWit8K`, `MR 147` `envV2Nb5Kissat`, and `MR 167`
     arbitrary-circuit UNSAT (`rc = 20`) + SAT (`rc ≠ 20`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsWhnf Env.Std3CleanCacheWp
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.LiveAccelWp TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpCore TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
open Accel.Qbe3WpKernelSound
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.Wp2
open SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.NativeBinMulti SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.FullWpCanon SingleFile.FullWpDecode SingleFile.FullWpL2Api
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivModeVTotalSafeBase SingleFile.UnivModeVTotalSafeRo
open SingleFile.UnivAddDeclIndWp SingleFile.UnivAddIndSnapWpBase SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcCbUnifiedBase
open SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcStrictBridgeBase SingleFile.UnivModeVAccelStrictBase
open SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpWitness
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2KissatPosWitNb5Env
open SingleFile.UnivV2PinRoDecode SingleFile.UnivV2PinRoDecodeTop
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynTop SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinDynWitness
open SingleFile.UnivM4ArbCircuitSound
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinFullLink leaked arch imports: {arch.toList}"

private abbrev t1 : List Ty := [i64]
private abbrev t2 : List Ty := [i64, i64]
private abbrev t3 : List Ty := [i64, i64, i64]

attribute [local irreducible] mv_kissat_cic sfCanonΓL1

private theorem pfl_list_isEmpty_false_of_length_pos {α : Type} :
    ∀ {l : List α}, 0 < l.length → l.isEmpty = false
  | [], h => nomatch h
  | _ :: _, _ => rfl

private theorem pfl_u64_eq_cw (bs : List UInt8) :
    univDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem pfl_sfDecPinsAux_len {ns : Array LkName} {es : Array LkExpr} :
    ∀ (k : Nat) {bs rem : List UInt8} {ps : List LkSfPinSpec},
      ConcreteWitnesses.sfDecPinsAux ns es k bs = some (ps, rem) → ps.length = k
  | 0, _, _, _, h => by
    simp only [ConcreteWitnesses.sfDecPinsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; rfl
  | k + 1, _, _, _, h => by
    unfold ConcreteWitnesses.sfDecPinsAux at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ps2, _⟩, h2, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩
    simp [pfl_sfDecPinsAux_len k h2]

private theorem pfl_zero_cell64 (p : BitVec 64) :
    cell64 p 0#64 ((List.replicate 8 (0 : UInt8)).At p) := by
  change (Int.toBytes 8 (0#64 : BitVec 64).toInt).At p = (List.replicate 8 (0 : UInt8)).At p
  rw [show Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) by decide]

private theorem pfl_zero_cell32 (p : BitVec 64) :
    cell (t := i32) p 0#32 ((List.replicate 4 (0 : UInt8)).At p) := by
  change (Int.toBytes 4 (0#32 : BitVec 32).toInt).At p = (List.replicate 4 (0 : UInt8)).At p
  rw [show Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) by decide]

private theorem pfl_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem pfl_zero_split {a b : Nat} {p : BitVec 64} {P Q : Mem 64 → Prop}
    (hfit : a + b ≤ 2 ^ 64)
    (hP : P ((List.replicate a (0 : UInt8)).At p))
    (hQ : Q ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a))) :
    (P ⋆ Q) ((List.replicate (a + b) (0 : UInt8)).At p) := by
  have heq : Eq ((List.replicate (a + b) (0 : UInt8)).At p) =
      (Eq ((List.replicate a (0 : UInt8)).At p) ⋆
       Eq ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a))) := by
    rw [pfl_replicate_add]
    simpa [List.length_replicate] using
      eq_append_At p (List.replicate a 0) (List.replicate b 0) (by simp [hfit])
  have h1 : (Eq ((List.replicate a (0 : UInt8)).At p) ⋆
      Eq ((List.replicate b (0 : UInt8)).At (p + BitVec.ofNat 64 a)))
      ((List.replicate (a + b) (0 : UInt8)).At p) := heq ▸ rfl
  exact sep_mono (fun _ h => h ▸ hP) (sep_mono_r (fun _ h => h ▸ hQ) h1)

private theorem pfl_zero_array64 : ∀ (n : Nat) (p : BitVec 64), n * 8 ≤ 2 ^ 64 →
    array64 p (List.replicate n 0#64) ((List.replicate (n * 8) (0 : UInt8)).At p)
  | 0, p, _ => by
      rw [Nat.zero_mul, List.replicate_zero, List.replicate_zero, array64_nil]
      exact (eq_nil_At p).symm ▸ rfl
  | n + 1, p, hfit => by
      rw [List.replicate_succ, array64_cons, show (n + 1) * 8 = 8 + n * 8 by omega]
      exact pfl_zero_split (by omega) (pfl_zero_cell64 p)
        (pfl_zero_array64 n (p + 8#64) (by omega))

private theorem pfl_zero_decodeInv (rt : BitVec 64) :
    lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.empty) bagEmpty
      ((List.replicate 1600 (0 : UInt8)).At rt) := by
  have hmMh : MultiHeapInv rt [] AllocMap.empty ((List.replicate 1552 (0 : UInt8)).At rt) := by
    let st0 : MultiHeapState :=
      { active := 0, heaps := List.replicate 64 0#64, bases := List.replicate 64 0#64
      , ends := List.replicate 64 0#64, regs := [] }
    refine ⟨st0, ?_, rfl, rfl, ?_⟩
    · refine ⟨by decide, by simp [st0, mheapMaxRegions], by simp [st0, mheapMaxRegions],
        by simp [st0, mheapMaxRegions], fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0),
        fun _ _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · have h512 : ∀ q, array64 q (List.replicate 64 0#64)
          ((List.replicate 512 (0 : UInt8)).At q) :=
        fun q => pfl_zero_array64 64 q (by decide)
      have h4 : (array64 (rt + 528#64) (List.replicate 64 0#64) ⋆
          array64 (rt + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (512 + 512) (0 : UInt8)).At (rt + 528#64)) := by
        have h512b : array64 (rt + 1040#64) (List.replicate 64 0#64)
            ((List.replicate 512 (0 : UInt8)).At (rt + 528#64 + BitVec.ofNat 64 512)) := by
          rw [show rt + 528#64 + BitVec.ofNat 64 512 = rt + 1040#64 by
            rw [BitVec.add_assoc]; rfl]
          exact h512 (rt + 1040#64)
        exact pfl_zero_split (a := 512) (b := 512) (p := rt + 528#64) (by decide)
          (h512 (rt + 528#64)) h512b
      have h3 : (array64 (rt + 16#64) (List.replicate 64 0#64) ⋆
          array64 (rt + 528#64) (List.replicate 64 0#64) ⋆
          array64 (rt + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (512 + (512 + 512)) (0 : UInt8)).At (rt + 16#64)) := by
        have h4b : (array64 (rt + 528#64) (List.replicate 64 0#64) ⋆
            array64 (rt + 1040#64) (List.replicate 64 0#64))
            ((List.replicate (512 + 512) (0 : UInt8)).At (rt + 16#64 + BitVec.ofNat 64 512)) := by
          rw [show rt + 16#64 + BitVec.ofNat 64 512 = rt + 528#64 by rw [BitVec.add_assoc]; rfl]
          exact h4
        have t := pfl_zero_split (a := 512) (b := 512 + 512) (p := rt + 16#64) (by decide)
          (h512 (rt + 16#64)) h4b
        fperm t
      have h2 : (cell64 (rt + 8#64) 0#64 ⋆ array64 (rt + 16#64) (List.replicate 64 0#64) ⋆
          array64 (rt + 528#64) (List.replicate 64 0#64) ⋆
          array64 (rt + 1040#64) (List.replicate 64 0#64))
          ((List.replicate (8 + (512 + (512 + 512))) (0 : UInt8)).At (rt + 8#64)) := by
        have h3b : (array64 (rt + 16#64) (List.replicate 64 0#64) ⋆
            array64 (rt + 528#64) (List.replicate 64 0#64) ⋆
            array64 (rt + 1040#64) (List.replicate 64 0#64))
            ((List.replicate (512 + (512 + 512)) (0 : UInt8)).At
              (rt + 8#64 + BitVec.ofNat 64 8)) := by
          rw [show rt + 8#64 + BitVec.ofNat 64 8 = rt + 16#64 by rw [BitVec.add_assoc]; rfl]
          exact h3
        have t := pfl_zero_split (a := 8) (b := 512 + (512 + 512)) (p := rt + 8#64) (by decide)
          (pfl_zero_cell64 (rt + 8#64)) h3b
        fperm t
      have h1 := pfl_zero_split (a := 8) (b := 8 + (512 + (512 + 512))) (p := rt) (by decide)
        (pfl_zero_cell64 rt) h2
      unfold mheapMem; dsimp only [st0, regionsMem]; rw [sep_emp]; fperm h1
  have hmRm : lkRtMetaMem rt
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
      , liveMpzLimbs := 0, oomDrops := 0 }
      ((List.replicate 48 (0 : UInt8)).At (rt + 1552#64)) := by
    have h : array64 (rt + 1552#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
        ((List.replicate 48 (0 : UInt8)).At (rt + 1552#64)) :=
      pfl_zero_array64 6 (rt + 1552#64) (by decide)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkRtMetaMem; fperm h
  have hm := pfl_zero_split (a := 1552) (b := 48) (p := rt) (by decide) hmMh hmRm
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
    , liveMpzLimbs := 0, oomDrops := 0 }
  let w : LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := [], live := AllocMap.empty, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0
    , nd := List.nodup_nil, qnd := List.nodup_nil
    , disjHQ := fun _ => Or.inl rfl
    , domH := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := fun _ _ h => (by cases h)
    , popInLive := fun _ _ h => (by cases h)
    , rawDisj := fun _ _ h => (by cases h)
    , rawDisjPop := fun _ _ h => (by cases h)
    , objWf := fun _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , mpzWf := fun _ _ _ _ _ _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , liveDom := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by
        rcases h with h | h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩
        · cases h
        · cases h
        · exact absurd h (Nat.lt_irrefl 0)
        · cases h
        · cases h
        · exact h.elim (fun h1 => by cases h1) (fun h2 => by cases h2))⟩ }
  refine ⟨w, (fun _ h => by simp [bagEmpty] at h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  dsimp only [LkDecodeZoneData.mem, w, rm0, lkDelStackMem, lkHeapObjsMem]
  simp only [↓reduceIte, sep_emp]; exact hm

private theorem pfl_zero_modeVSpec (p : BitVec 64) :
    FullWpDecode.sfModeVSpecMem p 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      ((List.replicate 72 (0 : UInt8)).At p) := by
  have h8 : array64 p [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      ((List.replicate 64 (0 : UInt8)).At p) :=
    pfl_zero_array64 8 p (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h8
  have hTail : (cell (t := i32) (p + 64#64) 0#32 ⋆ cell (t := i32) (p + 68#64) 0#32)
      ((List.replicate (4 + 4) (0 : UInt8)).At (p + 64#64)) := by
    have hc2 : cell (t := i32) (p + 68#64) 0#32
        ((List.replicate 4 (0 : UInt8)).At (p + 64#64 + BitVec.ofNat 64 4)) := by
      rw [show p + 64#64 + BitVec.ofNat 64 4 = p + 68#64 by rw [BitVec.add_assoc]; rfl]
      exact pfl_zero_cell32 (p + 68#64)
    exact pfl_zero_split (a := 4) (b := 4) (p := p + 64#64) (by decide)
      (pfl_zero_cell32 (p + 64#64)) hc2
  have hAll := pfl_zero_split (a := 64) (b := 8) (p := p) (by decide) h8 hTail
  unfold FullWpDecode.sfModeVSpecMem; fperm hAll

private theorem pfl_zero_envMem (env : BitVec 64) (st : DecodeSt) :
    ({ LkDecodeEnvData.empty with qi := 0#32 }.mem st env)
      ((List.replicate 64 (0 : UInt8)).At env) := by
  unfold LkDecodeEnvData.mem LkDecodeEnvData.empty
  simp only [↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  have h0 : array64 env [0#64, 0#64, 0#64, 0#64] ((List.replicate 32 (0 : UInt8)).At env) :=
    pfl_zero_array64 4 env (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h0
  have hmid : (cell (t := i32) (env + 32#64) 0#32 ⋆ cell (t := i32) (env + 36#64) 0#32)
      ((List.replicate (4 + 4) (0 : UInt8)).At (env + 32#64)) := by
    have hc2 : cell (t := i32) (env + 36#64) 0#32
        ((List.replicate 4 (0 : UInt8)).At (env + 32#64 + BitVec.ofNat 64 4)) := by
      rw [show env + 32#64 + BitVec.ofNat 64 4 = env + 36#64 by rw [BitVec.add_assoc]; rfl]
      exact pfl_zero_cell32 (env + 36#64)
    exact pfl_zero_split (a := 4) (b := 4) (p := env + 32#64) (by decide)
      (pfl_zero_cell32 (env + 32#64)) hc2
  have htail : array64 (env + 40#64) [0#64, 0#64, 0#64]
      ((List.replicate 24 (0 : UInt8)).At (env + 40#64)) :=
    pfl_zero_array64 3 (env + 40#64) (by decide)
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at htail
  have h32b : ((cell (t := i32) (env + 32#64) 0#32 ⋆ cell (t := i32) (env + 36#64) 0#32) ⋆
      (cell64 (env + 40#64) 0#64 ⋆ cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) 0#64))
      ((List.replicate (8 + 24) (0 : UInt8)).At (env + 32#64)) := by
    have ht' : (cell64 (env + 40#64) 0#64 ⋆ cell64 (env + 48#64) 0#64 ⋆
        cell64 (env + 56#64) 0#64)
        ((List.replicate 24 (0 : UInt8)).At (env + 32#64 + BitVec.ofNat 64 8)) := by
      rw [show env + 32#64 + BitVec.ofNat 64 8 = env + 40#64 by rw [BitVec.add_assoc]; rfl]
      fperm htail
    exact pfl_zero_split (a := 8) (b := 24) (p := env + 32#64) (by decide) hmid ht'
  have h64 := pfl_zero_split (a := 32) (b := 32) (p := env) (by decide) h0 h32b
  unfold lkEnvFullMem lkEnvStructMem; fperm h64

private theorem pfl_mem_At_range {base a : BitVec 64} {bs : List UInt8}
    (hnw : base.toNat + bs.length < 2 ^ 64) (hm : a ∈ bs.At base) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hm
  have hTo : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq, hTo]; omega

private theorem pfl_inter_empty {m1 m2 : Mem 64} (h : ∀ a, a ∈ m1 → a ∉ m2) :
    m1.inter m2 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  refine Std.ExtHashMap.getElem?_eq_none fun hm => ?_
  have ⟨h1, h2⟩ := Std.ExtHashMap.mem_inter_iff.mp hm
  exact h k h1 h2

private def pflMkLkN : List String → LkName
  | [] => .anonymous
  | s :: rest => .str (pflMkLkN rest) s.toUTF8.toList

private theorem pflMkLkN_inj : Function.Injective pflMkLkN := by
  intro l1 l2 h
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp [pflMkLkN] at h
  | cons a as ih =>
    cases l2 with
    | nil => simp [pflMkLkN] at h
    | cons b bs =>
      simp only [pflMkLkN] at h; injection h with h1 h2
      exact congr (congrArg List.cons (String.toUTF8_toList_inj h2)) (ih h1)

private theorem pfl_list_nodup_map {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ => hl.1 (hf hfx ▸ hx), ih hl.2⟩

private theorem pfl_lkEnv_find?_of_map_pin {specs : List LkSfPinSpec}
    (hnd : (specs.map LkSfPinSpec.name).Nodup) {p : LkSfPinSpec} (hp : p ∈ specs) :
    ({ constants := specs.map fun q => (q.name, q.expected) } : LkEnv).find? p.name =
      some p.expected := by
  induction specs with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [LkEnv.find?, List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp
    · have hne : q.name ≠ p.name := fun heq => hnd.1 ⟨p, hmem, heq.symm⟩
      simp only [beq_eq_false_iff_ne.mpr hne]; exact ih hnd.2 hmem

public section

/-! ## 1. Exact Pin-Match Bridge (`MR 165` `LkEnvPinsMatch` -> `MR 163` `lkSfEnvPassesPins`) -/

/-- Exact entry-level bridge from `MR 165` `LkPinConstMatch` (proven by compiled
`lk_ro_check_pin_entry == 1`) directly into `MR 163` `lkSfPinMatchesInfo` for all `pinKind ∈ 0..5`
(given non-reflexivity on `.inductInfo`). -/
theorem lkPinConstMatch_to_lkSfPinMatchesInfo {got exp : LkConstInfo} {pinKind : Nat}
    (hMatch : LkPinConstMatch got exp pinKind)
    (hgRefl : ∀ iv, got = .inductInfo iv → iv.isReflexive = false)
    (heRefl : ∀ iv, exp = .inductInfo iv → iv.isReflexive = false) :
    lkSfPinMatchesInfo got exp pinKind := by
  match pinKind with
  | 0 =>
    rcases hMatch with ⟨hg, he, hcv⟩
    dsimp only [lkSfPinMatchesInfo]
    rw [ite_eq_left rfl]
    rcases hg with ⟨gv, rfl⟩ | ⟨gv, rfl, hgu⟩ <;> rcases he with ⟨ev, rfl⟩ | ⟨ev, rfl, heu⟩
    · exact hcv
    · exact ⟨heu, hcv⟩
    · exact ⟨hgu, hcv⟩
    · exact ⟨hgu, heu, hcv⟩
  | 1 =>
    rcases hMatch with ⟨gv, ev, rfl, rfl, hgs, heq⟩
    have hveq : gv = ev := LkConstInfo.defnInfo.inj heq
    subst hveq
    dsimp only [lkSfPinMatchesInfo]
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact ⟨hgs, hgs, rfl⟩
  | 2 =>
    rcases hMatch with ⟨gv, ev, rfl, rfl, hgu, heu, hcv, hnp, hni, hnn, hall, hct, hrec,
      _, _, _, _, _⟩
    dsimp only [lkSfPinMatchesInfo]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    exact ⟨hgu, heu, hcv, hnp, hni, hnn, hall, hct, hrec,
      (hgRefl gv rfl).trans (heRefl ev rfl).symm⟩
  | 3 =>
    rcases hMatch with ⟨gv, ev, rfl, rfl, hgu, heq⟩
    have hveq : gv = ev := LkConstInfo.ctorInfo.inj heq
    subst hveq
    dsimp only [lkSfPinMatchesInfo]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
    exact ⟨hgu, hgu, rfl⟩
  | 4 =>
    rcases hMatch with ⟨gv, ev, rfl, rfl, hgu, heq⟩
    have hveq : gv = ev := LkConstInfo.recInfo.inj heq
    subst hveq
    dsimp only [lkSfPinMatchesInfo]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]
    exact ⟨hgu, hgu, rfl⟩
  | 5 =>
    rcases hMatch with ⟨gv, ev, rfl, rfl, heq⟩
    have hveq : gv = ev := LkConstInfo.quotInfo.inj heq
    subst hveq
    dsimp only [lkSfPinMatchesInfo]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  | _ + 6 => exact False.elim hMatch

/-- Exact whole-blob bridge from `MR 165` `LkEnvBlobPinsMatch lkenv blob` directly into `MR 163`
`lkSfEnvPassesPins lkenv blob.pins`. -/
theorem lkEnvBlobPinsMatch_to_lkSfEnvPassesPins {lkenv : LkEnv} {blob : LkSfModeVBlob}
    (hne : blob.pins ≠ [])
    (heRefl : ∀ p ∈ blob.pins, ∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false)
    (hMatch : LkEnvBlobPinsMatch lkenv blob) :
    lkSfEnvPassesPins lkenv blob.pins :=
  ⟨hne, fun p hp =>
    let ⟨got, hfind, hcm, hgRefl⟩ := hMatch p hp
    ⟨got, hfind, lkPinConstMatch_to_lkSfPinMatchesInfo hcm hgRefl (heRefl p hp)⟩⟩

/-- Exact pin-list bridge from `MR 165` `LkEnvPinsMatch lkenv (pins.map ...)` directly into
`MR 163` `lkSfEnvPassesPins lkenv pins`. -/
theorem lkEnvPinsMatch_to_lkSfEnvPassesPins {lkenv : LkEnv} {pins : List LkSfPinSpec}
    (hne : pins ≠ [])
    (heRefl : ∀ p ∈ pins, ∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false)
    (hMatch : LkEnvPinsMatch lkenv (pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩)) :
    lkSfEnvPassesPins lkenv pins :=
  ⟨hne, fun p hp =>
    let ⟨got, hfind, hcm, hgRefl⟩ := hMatch ⟨p.name, p.expected, p.pinKind⟩
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
    ⟨got, hfind, lkPinConstMatch_to_lkSfPinMatchesInfo hcm hgRefl (heRefl p hp)⟩⟩

/-- All `12` pins of `kwPinSpecs workCap stubRet` are non-empty, mdata-free (`LkConstInfoNoMData`),
non-reflexive on `.inductInfo`, and `kwPinBlob workCap stubRet` satisfies `LkSfModeVBlobTier13Null`
for every `workCap stubRet : Nat` (covering `mv_kissat`, `mv_kissat_cic`, and
`mv_kissat_cic_64k`). -/
theorem kwPinSpecs_noMData_and_not_refl (workCap stubRet : Nat) :
    kwPinSpecs workCap stubRet ≠ [] ∧
    (kwPinSpecs workCap stubRet).length = 12 ∧
    LkSfModeVBlobTier13Null (kwPinBlob workCap stubRet) ∧
    (∀ p ∈ kwPinSpecs workCap stubRet,
      LkConstInfoNoMData p.expected ∧
      (∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false)) := by
  refine ⟨by simp [kwPinSpecs], by simp [kwPinSpecs], ⟨rfl, rfl, rfl, rfl⟩, fun p hp => ?_⟩
  simp only [kwPinSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi; rfl⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩
  · exact ⟨lkConstInfoNoMData_of_bool rfl, fun _ hi => by cases hi⟩

/-- Direct bridge from `LkEnvBlobPinsMatch lkenv (kwPinBlob workCap stubRet)` to
`lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)` (`0` extra hypotheses!). -/
theorem lkEnvBlobPinsMatch_kwPinBlob_to_passesPins {lkenv : LkEnv} {workCap stubRet : Nat}
    (hMatch : LkEnvBlobPinsMatch lkenv (kwPinBlob workCap stubRet)) :
    lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet) :=
  let ⟨hne, _, _, hnr⟩ := kwPinSpecs_noMData_and_not_refl workCap stubRet
  lkEnvBlobPinsMatch_to_lkSfEnvPassesPins hne (fun p hp => (hnr p hp).2) hMatch

/-- Direct bridge from `LkEnvPinsMatch lkenv ((kwPinSpecs workCap stubRet).map ...)` to
`lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)` (`0` extra hypotheses!). -/
theorem lkEnvPinsMatch_kwPinSpecs_to_passesPins {lkenv : LkEnv} {workCap stubRet : Nat}
    (hMatch : LkEnvPinsMatch lkenv
      ((kwPinSpecs workCap stubRet).map fun p => ⟨p.name, p.expected, p.pinKind⟩)) :
    lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet) :=
  lkEnvBlobPinsMatch_kwPinBlob_to_passesPins (lkEnvPinsMatch_iff_blob.mp hMatch)

/-- Exact header and pin-count bounds derived purely from `decodeLkmvBlob bs = some blob`. -/
theorem decodeLkmvBlob_header_and_pins_bounds {bs : List UInt8} {blob : LkSfModeVBlob}
    (hDec : decodeLkmvBlob bs = some blob) :
    8 ≤ bs.length ∧
    bs.length < 2 ^ 64 ∧
    (∀ totalLen rest, univDecU64 bs = some (totalLen, rest) →
      32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ bs.length) ∧
    1 ≤ blob.pins.length ∧ blob.pins.length ≤ 256 ∧ blob.pins ≠ [] := by
  unfold decodeLkmvBlob at hDec
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨tl, bs1⟩, h0, hDec⟩; dsimp only at hDec
  by_cases hbad0 : (tl < 32 || tl > 16777216 || tl != bs.length) = true
  · simp only [hbad0, ↓reduceIte] at hDec; cases hDec
  simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at hDec
  have htlRange : 32 ≤ tl ∧ tl ≤ 16777216 ∧ tl = bs.length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hbad0
    omega
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨magic, bs2⟩, _, hDec⟩; dsimp only at hDec
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨nN, bs3⟩, _, hDec⟩; dsimp only at hDec
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨nL, bs4⟩, _, hDec⟩; dsimp only at hDec
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨nE, bs5⟩, _, hDec⟩; dsimp only at hDec
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨nP, bs6⟩, _, hDec⟩; dsimp only at hDec
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨rsv, bs7⟩, _, hDec⟩; dsimp only at hDec
  by_cases hbad1 : (magic != lkMvMagic || rsv != 0 || nN > 65536 || nL > 65536 ||
      nE > 65536 || nP == 0 || nP > 256) = true
  · simp only [hbad1, ↓reduceIte] at hDec; cases hDec
  simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hDec
  have hnPRange : 1 ≤ nP ∧ nP ≤ 256 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, not_or] at hbad1
    omega
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨_, _⟩, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨_, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨_, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨_, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨_, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨_, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨_, _, hDec⟩
  rcases Option.bind_eq_some_iff.mp hDec with ⟨⟨pins, rem⟩, hps, hDec⟩
  dsimp only at hDec
  split at hDec
  · injection hDec with hbl; subst hbl
    have hplen : pins.length = nP := pfl_sfDecPinsAux_len nP hps
    dsimp only
    refine ⟨by omega, by omega, fun totalLen rest hu _ _ => ?_,
      by omega, by omega, fun hnil => by rw [hnil] at hplen; simp at hplen; omega⟩
    rw [pfl_u64_eq_cw, h0] at hu
    injection hu with hp; have heq := (Prod.mk.inj hp).1; omega
  · cases hDec

/-! ## 2. Compiled `.rodata` -> Decode -> Verify -> `lkSfEnvPassesPins` Bridge -/

/-- **General Compiled-C0 `.rodata` -> `lk_sf_decode_mode_v_blob` ->
`lk_sf_verify_env_pinned == 1` -> `lkSfEnvPassesPins lkenv blob.pins` Bridge:**
for ANY `LKMV` byte slice `bs` in `.rodata` (`decodeLkmvBlob bs = some blob`, mdata-free pins):
1. Compiled `lk_sf_decode_mode_v_blob` decodes all 6 trigger heads (putting `0#64` in all 4
   Tier-1/Tier-3 slots whenever `LkSfModeVBlobTier13Null blob`) and every pin entry in `pes` to
   exact `(blob.pins[i].name, blob.pins[i].expected, blob.pins[i].pinKind)`.
2. Chained compiled `lk_sf_verify_env_pinned` enforces `ok ≠ 0#32 → ok = 1#32 ∧
   LkEnvBlobPinsMatch lkenv blob ∧ lkSfEnvPassesPins lkenv blob.pins`! -/
theorem lk_sf_v2_rodata_decode_verify_blob_to_passesPins
    {Γ : Env} {ro : RoState} {Rmut Rro : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {bs : List UInt8} {blob : LkSfModeVBlob}
    {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hDecHas : Γ.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hPinHas : Γ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hDecBlob : decodeLkmvBlob bs = some blob)
    (hNoMd : ∀ p ∈ blob.pins, LkConstInfoNoMData p.expected)
    (hRo : (bytes pMv bs ⋆ Rro) ro.mem)
    (hm : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Q (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure bs = some mvM →
      1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧
      np.toNat = blob.pins.length ∧ pes.length = blob.pins.length ∧
      lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
      (LkSfModeVBlobTier13Null blob → rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64) ∧
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM ∧
      SfModeVRootsIn rsl ev roH pm cw cs pes roots' ∧
      (∀ (env : BitVec 64) (envData : LkDecodeEnvData) (lkenv : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData →
        sfEnvDataReflectsLkEnv st' envData lkenv →
        sfEnvPinsCacheSound lkenv envData pins np pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' env ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenv →
          sfEnvPinsCacheSound lkenv envData' pins np pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenv blob ∧
            lkSfEnvPassesPins lkenv blob.pins) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' env ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        Γ "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, env, pins, np, ())
          mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
      Q (0#32, ()) m') :
    Γ "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (m.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m') X := by
  obtain ⟨h8, hFit, hHdrSafe, _, _, hPinsNe⟩ := decodeLkmvBlob_header_and_pins_bounds hDecBlob
  refine lk_sf_decode_mode_v_blob_ro_exact_wp hDecHas hrt hpMv hout hdisj
    h8 hFit hHdrSafe hDecBlob hRo hm hErr ?_
  intro st' extra rsl ev roH pm cw cs pins np pes tokP m'
  dsimp only
  intro hpr hPure hMeta
  rcases hMeta with ⟨hnp1, hnp256, hpinsNe, hnpLen, hpesLen, hrawL,
    _, _, _, _, _, _, hNull, hPerPin, hDen, hRootsIn, hm'⟩
  have heRefl : ∀ p ∈ blob.pins, ∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi2, rfl⟩
    have hi1 : i < pes.length := by omega
    exact (hPerPin i hi1 hi2).2.2.2.2.2
  refine hAfterDecode st' extra rsl ev roH pm cw cs pins np pes tokP m' hpr hPure
    ⟨hnp1, hnp256, hpinsNe, hnpLen, hpesLen, hrawL, hNull, hDen, hRootsIn, ?_⟩ hm'
  intro env envData lkenv Fenv mE Qpin Xpin hSafeE hReflE hCacheE hmE hOutE
  refine lk_sf_verify_env_pinned_enforces_blob_pins hPinHas hnp256 (hpesLen.trans hnpLen.symm)
    hDen.2.2.2.2.2.2 hNoMd hSafeE hReflE hCacheE hmE
    fun ok envData' mP hupd hSafe' hRefl' hCache' hOk hmP =>
      hOutE ok envData' mP hupd hSafe' hRefl' hCache' (fun hne => ?_) hmP
  obtain ⟨h1, hBlobM⟩ := hOk hne
  exact ⟨h1, hBlobM, lkEnvBlobPinsMatch_to_lkSfEnvPassesPins hPinsNe heRefl hBlobM⟩

/-- **Concrete `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`, `2,018 B`) `.rodata` ->
Compiled `lk_sf_decode_mode_v_blob` -> Compiled `lk_sf_verify_env_pinned == 1` ->
`lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)` Bridge:**
extracts `mv_kissat_cic` from `rodataMemAt`, proves null Tier-1/Tier-3 heads
(`rsl = roH = pm = cw = 0#64`), exact `ev = "evalNativeBinRc"`, `cs = .const "NativeBinWp" []`,
`np = 12#64`, and chains compiled `lk_sf_verify_env_pinned == 1` directly into BOTH
`LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20)` AND
`lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)`! -/
theorem lk_sf_v2_rodata_decode_verify_mv_kissat_cic_to_passesPins
    {Γ : Env} {ro : RoState} {ds : List RodataDef} {R0 Rmut : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hDecHas : Γ.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hPinHas : Γ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hsub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat_cic, d ∈ ds)
    (hro : (rodataMemAt ro.addr ro.codeAddr ds ⋆ R0) ro.mem)
    (haMv : ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv)
    (hm : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Q (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (ev cs pins : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let blob := kwPinBlob kissatWorkCap8K 20
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure mv_kissat_cic = some mvM →
      pins ≠ 0#64 ∧ pes.length = 12 ∧
      lkDecodeModel.rawLive st' pins (12 * 32) tokP ∧
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
      ModeVBlobDen lkDecodeModel st' 0#64 ev 0#64 0#64 0#64 cs pes mvM ∧
      SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots' ∧
      (∀ (env : BitVec 64) (envData : LkDecodeEnvData) (lkenv : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData →
        sfEnvDataReflectsLkEnv st' envData lkenv →
        sfEnvPinsCacheSound lkenv envData pins 12#64 pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' env ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenv →
          sfEnvPinsCacheSound lkenv envData' pins 12#64 pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenv blob ∧
            lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' env ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        Γ "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, env, pins, 12#64, ())
          mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (12 * 32) tokP ⋆ Rmut) m' →
      Q (0#32, ()) m') :
    Γ "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (m.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m') X := by
  have hneMv : mv_kissat_cic.isEmpty = false :=
    pfl_list_isEmpty_false_of_length_pos (by rw [mv_kissat_cic_length_2018]; decide)
  obtain ⟨pMv', _, Rmv, _, haMv', _, hmMv, _, _⟩ := rodataMemAt_extract_builtinMv hneMv hsub hro
  have hpEq : pMv' = pMv := Option.some.inj (haMv'.symm.trans haMv)
  subst hpEq
  have ⟨_, hLen12, hNullT, hNoMdNR⟩ := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  refine lk_sf_v2_rodata_decode_verify_blob_to_passesPins hDecHas hPinHas hrt hpMv hout hdisj
    mv_kissat_cic_decode_exact.2.2 (fun p hp => (hNoMdNR p hp).1) hmMv hm hErr ?_
  intro st' extra rsl ev roH pm cw cs pins np pes tokP m'
  dsimp only
  intro hpr hPure hMeta hm'
  rcases hMeta with ⟨_, _, hpinsNe, hnpLen, hpesLen, hrawL, hNull, hDen, hRootsIn, hVer⟩
  obtain ⟨hrsl0, hro0, hpm0, hcw0⟩ := hNull hNullT
  subst hrsl0; subst hro0; subst hpm0; subst hcw0
  have hnp12 : np = 12#64 := BitVec.eq_of_toNat_eq (by simpa [kwPinBlob, hLen12] using hnpLen)
  subst hnp12
  have hpes12 : pes.length = 12 := by simpa [kwPinBlob, hLen12] using hpesLen
  have ⟨hevNe, hevDen⟩ :
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) := hDen.2.1
  have ⟨hcsNe, hcsDen⟩ :
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) :=
    hDen.2.2.2.2.2.1
  exact hAfterDecode st' extra ev cs pins pes tokP m' hpr hPure
    ⟨hpinsNe, hpes12, hrawL, hevNe, hevDen, hcsNe, hcsDen, hDen, hRootsIn, hVer⟩ hm'

/-! ## 3. Complete 4-Stage End-to-End Dynamic Soundness Master Theorems (`M = 0, fl = 128`) -/

section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub

/-- **Complete 4-Stage End-to-End `.rodata` -> Decode -> Verify -> Dynamic Soundness Master
Theorem (`M = 0, fl = 128`, ZERO Global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
chains ALL four stages in ONE arch-free theorem over ANY `WFStd3CastB (fun k => k ≤ 8)` +
`TrEnvCastB` environment `(env, lkenv)`:
1. `.rodata` extraction of `mv_kissat_cic` (`2,018 B`, `workCap = 8192`, `stubRet = 20`),
2. Compiled C0 `lk_sf_decode_mode_v_blob` -> exact 12 `LkSfPinEntry` structs + null Tier-1/Tier-3
   heads (`rsl = roH = pm = cw = 0#64`),
3. Compiled C0 `lk_sf_verify_env_pinned == 1` -> `LkEnvBlobPinsMatch lkenv (kwPinBlob 8192 20)` ->
   `lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)`,
4. `MR 163` `sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128` -> `SfStrictModeVAccelSound`,
   live `lk_tc_accel_dispatch`, `bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn`, and ALL `4/4`
   `lk_sf_v2_ad_*` adapters — accepting `LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20)`
   directly from compiled `lk_sf_verify_env_pinned == 1` inside `hCb`! -/
theorem lk_sf_v2_rodata_decode_verify_to_dyn_sound_M0_fl128
    {Frame : Type} {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {symIdx : VExpr}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {Γdec : Env} {ds : List RodataDef} {R0 Rmut : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {mDec : Mem 64} {Qdec : Post [i32]} {Xdec : XPost}
    (hDecHas : Γdec.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hPinHas : Γdec.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : mDec.inter ro.mem = ∅)
    (hsub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat_cic, d ∈ ds)
    (hro : (rodataMemAt ro.addr ro.codeAddr ds ⋆ R0) ro.mem)
    (haMv : ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv)
    (hmDec : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) mDec)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Qdec (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (ev cs pins : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let blob := kwPinBlob kissatWorkCap8K 20
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure mv_kissat_cic = some mvM →
      pins ≠ 0#64 ∧ pes.length = 12 ∧
      lkDecodeModel.rawLive st' pins (12 * 32) tokP ∧
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
      ModeVBlobDen lkDecodeModel st' 0#64 ev 0#64 0#64 0#64 cs pes mvM ∧
      SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots' ∧
      (∀ (envP : BitVec 64) (envData : LkDecodeEnvData) (lkenvP : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData →
        sfEnvDataReflectsLkEnv st' envData lkenvP →
        sfEnvPinsCacheSound lkenvP envData pins 12#64 pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' envP ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenvP →
          sfEnvPinsCacheSound lkenvP envData' pins 12#64 pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenvP blob ∧
            lkSfEnvPassesPins lkenvP (kwPinSpecs kissatWorkCap8K 20)) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' envP ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        Γdec "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, envP, pins, 12#64, ())
          mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (12 * 32) tokP ⋆ Rmut) m' →
      Qdec (0#32, ()) m')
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
          LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20) ∧
          (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r)) →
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
    Γdec "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (mDec.union ro.mem) (fun rets m' => (Qdec rets ⋆ Eq ro.mem) m') Xdec ∧
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
      (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) :=
  ⟨lk_sf_v2_rodata_decode_verify_mv_kissat_cic_to_passesPins hDecHas hPinHas hrt hpMv hout hdisj
      hsub hro haMv hmDec hErr hAfterDecode,
    sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128 deps api hL2Sub Ψexec ro cfg hTr hL1Le
      hΨM hΨLe hB hmE
      (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
          misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
        hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
          misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
          fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
              fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
            hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
              fuelN cenv' cver' m3 hle hflN herr
              (fun hw0 hr0 =>
                let ⟨hBlobM, hToHit⟩ := hhit hw0 hr0
                hToHit (lkEnvBlobPinsMatch_kwPinBlob_to_passesPins hBlobM)) hCore')
      hs hdI hdE hAd⟩

/-- **Parametric Arbitrary-Blob `.rodata` -> Decode -> Verify -> Dynamic `V2Nb5EnvPinnedFaithfulB8`
+ `MR 167` Arbitrary-Circuit Soundness (`M = 0, fl = 128`, ZERO Global `hpin4`/`hfaith4`/`hPF5`/
`hFMv`/`hExecSound`!):**
for ANY `.rodata` `LKMV` blob `bs` (`decodeLkmvBlob bs = some blob`, `LkSfModeVBlobTier13Null
blob`, mdata-free pins) whose dynamic `lkSfEnvPassesPins lkenv blob.pins` entails
`V2Nb5EnvPinnedFaithfulB8`:
1. Runs compiled `lk_sf_decode_mode_v_blob` -> null Tier-1/Tier-3 heads + exact `blob.pins`,
   chained into compiled `lk_sf_verify_env_pinned == 1` -> `LkEnvBlobPinsMatch lkenv blob` ->
   `lkSfEnvPassesPins lkenv blob.pins`,
2. Delivers ALL `5` `MR 163` deliverables (`SfStrictModeVAccelSound`, live `lk_tc_accel_dispatch`,
   `bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn`, and ALL `4/4` `lk_sf_v2_ad_*` adapters),
3. Dynamically upgrades `lkSfEnvPassesPins lkenv blob.pins` (zero global `hPF5`!) via `MR 167`
   to `ValidQbe3WhnfRulesCastB` for the ENTIRE arbitrary-circuit 5-arg family `m4ArbNb5WhnfRules`
   (UNSAT `rc = 20` AND SAT `rc ≠ 20` simultaneously!), `IsDefEqCastB` conservativity, 5-part
   `EnvModel boundedHierarchy8`, `¬ ∃ t, HasTypeCastB ... False`, AND unconditional
   arbitrary-circuit `bvSolveVerifiedBin` UNSAT/SAT exactness! -/
theorem lk_sf_v2_rodata_decode_verify_to_dynNb5PF_arbCircuit_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {bs : List UInt8} {blob : LkSfModeVBlob}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hPinToPF : lkSfEnvPassesPins lkenv blob.pins →
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    {Γdec : Env} {Rmut Rro : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {mDec : Mem 64} {Qdec : Post [i32]} {Xdec : XPost}
    (hDecHas : Γdec.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hPinHas : Γdec.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : mDec.inter ro.mem = ∅)
    (hDecBlob : decodeLkmvBlob bs = some blob)
    (hNoMd : ∀ p ∈ blob.pins, LkConstInfoNoMData p.expected)
    (hRo : (bytes pMv bs ⋆ Rro) ro.mem)
    (hmDec : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) mDec)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Qdec (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure bs = some mvM →
      1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧
      np.toNat = blob.pins.length ∧ pes.length = blob.pins.length ∧
      lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
      (LkSfModeVBlobTier13Null blob → rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64) ∧
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM ∧
      SfModeVRootsIn rsl ev roH pm cw cs pes roots' ∧
      (∀ (envP : BitVec 64) (envData : LkDecodeEnvData) (lkenvP : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData →
        sfEnvDataReflectsLkEnv st' envData lkenvP →
        sfEnvPinsCacheSound lkenvP envData pins np pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' envP ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenvP →
          sfEnvPinsCacheSound lkenvP envData' pins np pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenvP blob ∧
            lkSfEnvPassesPins lkenvP blob.pins) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' envP ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        Γdec "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, envP, pins, np, ())
          mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
      Qdec (0#32, ()) m')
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
          lkSfEnvPassesPins lkenv blob.pins ∧
          ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
            V2SymMatchesBin symBs bvSolveVerifiedBin ∧
            eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
            b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
            LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
            TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
                (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) →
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
    let R5 : VDefEq → Prop :=
      m4ArbNb5WhnfRules evalWpName wpHeadName C [bvSolveVerifiedBin] bud env lkenv
    Γdec "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (mDec.union ro.mem) (fun rets m' => (Qdec rets ⋆ Eq ro.mem) m') Xdec ∧
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
      (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) ∧
    (lkSfEnvPassesPins lkenv blob.pins →
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R5 ∧
      (∀ U v0 Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R5) (env.addDefEqs R5) oc U v0 Γ
          e1 e2 A →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v0 Γ e1 e2 A) ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules bud R5) (env.addDefEqs R5) M ∧
        HasAllStdHooks boundedHierarchy8 (env.addDefEqs R5) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R5) (env.addDefEqs R5) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R5) (env.addDefEqs R5) M oc) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R5) (env.addDefEqs R5) oc
        0 (fun _ => 0) [] t (.const stdFalseName []))) ∧
    (∀ (b0 b1 : ByteArray) (workCap : Nat),
      b0.size + b1.size + workCap ≤ qbe3MaxBytes →
      ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap),
        let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          workCap hwp
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
        (rc = 20 → ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
        (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat → rc ≠ 20)) := by
  have hDec := lk_sf_v2_rodata_decode_verify_blob_to_passesPins (X := Xdec) hDecHas hPinHas
    hrt hpMv hout hdisj hDecBlob hNoMd hRo hmDec hErr hAfterDecode
  have ⟨hAcc, hDisp, hBinOk, h7, h4⟩ := sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128 deps api
    hL2Sub (PinPass := lkSfEnvPassesPins lkenv blob.pins) Ψexec ro cfg hL1Le hΨM hΨLe hB hmE
    hPinToPF hCb hs hdI hdE hAd
  refine ⟨hDec, hAcc, hDisp, hBinOk, h7, h4, fun hPass => ?_, fun b0 b1 workCap hfit => ?_⟩
  · have hV5 := (m4ArbNb5WhnfRules_valid_castB (oc := oc) (hPinToPF hPass)).2
    have ⟨hCons, hMod, hNoF⟩ :=
      wfStd3CastB_withQbe3WhnfRules_model_and_consistent hwfCast hV5 hFalse
    exact ⟨hV5, hCons, hMod, hNoF⟩
  · obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit
    obtain ⟨hsi, _, _, h20, hsat⟩ := hall hwp
    exact ⟨hwp, hsi, fun h => (h20 h).2, fun e hp hn => (hsat e hp hn).1⟩

/-- **Dynamic Pin-Gated `MR 167` `m4_arbCircuit_v2Accel_master_sound` Bridge (ZERO Global
`hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
connects compiled `.rodata` `lk_sf_decode_mode_v_blob` + `lk_sf_verify_env_pinned == 1` ->
`lkSfEnvPassesPins lkenv blob.pins` directly into `MR 167`'s full 4-arg + 5-arg + Mode-V
arbitrary-circuit capstone `m4_arbCircuit_v2Accel_master_sound` strictly gated on dynamic pin
verification! -/
theorem lk_sf_v2_rodata_decode_verify_to_m4ArbCircuit_master_sound
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {nsL : LkAccelNames}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    {bs : List UInt8} {blob : LkSfModeVBlob}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hResTyWf : vResPairTy.WF 0 0) (hPairTyWf : vPairTy.WF 0 0)
    (hPinToM4 : lkSfEnvPassesPins lkenv blob.pins →
      LkEnvPinnedForNativeBins nsQ C [bvSolveVerifiedBin]
        (lkTrSpecGateB8 bud env lkenv) lkenv ∧
      VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env ∧
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv ∧
      V2ModeVEnvFaithfulB8 nsL bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
        vResPairTy vPairTy ∧
      V2ModeVJitExecSound execRel)
    {Γdec : Env} {Rmut Rro : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {mDec : Mem 64} {Qdec : Post [i32]} {Xdec : XPost}
    (hDecHas : Γdec.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hPinHas : Γdec.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : mDec.inter ro.mem = ∅)
    (hDecBlob : decodeLkmvBlob bs = some blob)
    (hNoMd : ∀ p ∈ blob.pins, LkConstInfoNoMData p.expected)
    (hRo : (bytes pMv bs ⋆ Rro) ro.mem)
    (hmDec : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) mDec)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Qdec (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure bs = some mvM →
      1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧
      np.toNat = blob.pins.length ∧ pes.length = blob.pins.length ∧
      lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
      (LkSfModeVBlobTier13Null blob → rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64) ∧
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM ∧
      SfModeVRootsIn rsl ev roH pm cw cs pes roots' ∧
      (∀ (envP : BitVec 64) (envData : LkDecodeEnvData) (lkenvP : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData →
        sfEnvDataReflectsLkEnv st' envData lkenvP →
        sfEnvPinsCacheSound lkenvP envData pins np pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' envP ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenvP →
          sfEnvPinsCacheSound lkenvP envData' pins np pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenvP blob ∧
            lkSfEnvPassesPins lkenvP blob.pins) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' envP ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        Γdec "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32] (rt, envP, pins, np, ())
          mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
      Qdec (0#32, ()) m')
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
    Γdec "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (mDec.union ro.mem) (fun rets m' => (Qdec rets ⋆ Eq ro.mem) m') Xdec ∧
    (lkSfEnvPassesPins lkenv blob.pins →
      SfStrictModeVAccelSound cfg Ψ ∧
      sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
      sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
        (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
        (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
        (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) ∧
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R ∧
      (∀ U v0 Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v0 Γ
          e1 e2 A →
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
          (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat → rc ≠ 20))) :=
  ⟨lk_sf_v2_rodata_decode_verify_blob_to_passesPins hDecHas hPinHas hrt hpMv hout hdisj
      hDecBlob hNoMd hRo hmDec hErr hAfterDecode,
   fun hPass =>
     let ⟨hpin4, hfaith4, hPF5, hFMv, hExecSound⟩ := hPinToM4 hPass
     m4_arbCircuit_v2Accel_master_sound deps api hL2Sub Ψexec ro cfg hL1Le hΨM hΨLe hB hmE
       hwfCast hFalse hpin4 hfaith4 hPF5 hFMv hExecSound hResTyWf hPairTyWf hCb hs hdI hdE hAd⟩

end

/-! ## 4. Concrete Arch-Free `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Witness -/

/-- Concrete read-only state hosting `2,018 B` `mv_kissat_cic` at `v2WitMvPtr = 0x100000#64`. -/
@[expose] def pfWitRo : RoState where
  addr := fun s =>
    if s = "lk_sf_v2_builtin_mv_bytes" then some v2WitMvPtr
    else if s = "lk_sf_v2_builtin_mv_len_val" then some v2WitMvLenPtr
    else none
  codeAddr := fun _ => none
  mem := (mv_kissat_cic.At v2WitMvPtr).union ((u64ToLeBytes 2018#64).At v2WitMvLenPtr)

/-- **Zero-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Arch-Free Full-Link Witness:**
exercises ALL four stages end-to-end with `0` hypotheses:
1. Compiled `sfCanonΓL1 lkSfRtLiveMod pfWitRo "lk_sf_decode_mode_v_blob"` reading `2,018 B`
   `mv_kissat_cic` from `pfWitRo.mem`, decoding null Tier-1/Tier-3 heads + all `12` pins, chained
   into compiled `"lk_sf_verify_env_pinned"` enforcing `ok ≠ 0#32 → ok = 1#32 ∧
   LkEnvBlobPinsMatch {} (kwPinBlob kissatWorkCap8K 20) ∧ lkSfEnvPassesPins {} (kwPinSpecs
   kissatWorkCap8K 20)`,
2. Positive `MR 165 -> MR 163` bridge on concrete `lkenvPinWit8K` (`LkEnvBlobPinsMatch` ->
   `lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20)` + `LkDefEqRel ... 20` +
   `bvSolve_kissatUnsat_alignedSlabIndep_20`),
3. `MR 165` `lk_sf_v2_pin_ro_decode_zero_hyp_witness` (`RoConformsAt v2WitMod v2WitRo` + Tier-1 &
   Tier-3 null-head miss), `MR 163` `nv_univV2PinDyn_zero_hyp` (empty-env miss + `MR 147`
   `envV2Nb5Kissat` + `stubRet = 0` obstruction), AND `MR 167` arbitrary-circuit exactness! -/
theorem lk_sf_v2_pin_full_link_zero_hyp_witness :
    -- 1. Compiled `.rodata` `mv_kissat_cic` -> decode -> verify -> `lkSfEnvPassesPins`:
    sfCanonΓL1 lkSfRtLiveMod pfWitRo "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32]
      (v2WitRt, v2WitMvPtr, v2WitOutMv, ()) (prtWitMemDecEnv.union pfWitRo.mem)
      (fun (rc, ()) m' =>
        ((fun _ => rc ≠ 0#32 ∨
          ∃ (st' : DecodeSt) (ev cs pins : BitVec 64) (pes : List PinEntryTuple) (mDec : Mem 64),
            let blob := kwPinBlob kissatWorkCap8K 20
            pins ≠ 0#64 ∧ pes.length = 12 ∧
            lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
            lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
            sfCanonΓL1 lkSfRtLiveMod pfWitRo "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
              (v2WitRt, prtWitEnvPtr, pins, 12#64, ()) mDec
              (fun (ok, ()) _ =>
                ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch {} blob ∧
                  lkSfEnvPassesPins {} (kwPinSpecs kissatWorkCap8K 20))
              (fun _ _ _ _ => False)) ⋆ Eq pfWitRo.mem) m')
      (fun _ _ _ _ => False) ∧
    -- 2. Positive `LkEnvBlobPinsMatch` -> `lkSfEnvPassesPins` on `lkenvPinWit8K` + `= 20`:
    (LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) ∧
      lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
        kissatWorkCap8K 20) ∧
    -- 3. `MR 165` `v2WitRo` conformance + `MR 163` `MR 147` `envV2Nb5Kissat` + `MR 167` exactness:
    (RoConformsAt v2WitMod v2WitRo ∧
      V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      (∀ (b0 b1 : ByteArray) (workCap : Nat),
        b0.size + b1.size + workCap ≤ qbe3MaxBytes →
        ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
            (zeroByteArray workCap),
          let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
            workCap hwp
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
          (rc = 20 → ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
          (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat → rc ≠ 20))) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hDisjRo : (mv_kissat_cic.At v2WitMvPtr).inter ((u64ToLeBytes 2018#64).At v2WitMvLenPtr) =
      ∅ := pfl_inter_empty fun a ha hb => by
    have r1 := pfl_mem_At_range (by rw [mv_kissat_cic_length_2018]; decide) ha
    have r2 := pfl_mem_At_range (by decide) hb
    rw [mv_kissat_cic_length_2018] at r1
    have hl2 : (u64ToLeBytes 2018#64).length = 8 := by decide
    rw [hl2] at r2
    simp only [v2WitMvPtr, v2WitMvLenPtr, BitVec.toNat_ofNat] at r1 r2; omega
  have hRoBytes : (bytes v2WitMvPtr mv_kissat_cic ⋆
      Eq ((u64ToLeBytes 2018#64).At v2WitMvLenPtr)) pfWitRo.mem :=
    sep_iff.mpr ⟨_, _, rfl, hDisjRo, rfl, rfl⟩
  have hDisjDec : prtWitMemDecEnv.inter pfWitRo.mem = ∅ := pfl_inter_empty fun a ha hr => by
    have r0 := pfl_mem_At_range (by rw [List.length_replicate]; decide) ha
    simp only [v2WitRt, List.length_replicate, BitVec.toNat_ofNat] at r0
    dsimp only [pfWitRo] at hr
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hr
    rcases hr with h | h
    · have r1 := pfl_mem_At_range (by rw [mv_kissat_cic_length_2018]; decide) h
      rw [mv_kissat_cic_length_2018] at r1
      simp only [v2WitMvPtr, BitVec.toNat_ofNat] at r1; omega
    · have r2 := pfl_mem_At_range (by decide) h
      have hl2 : (u64ToLeBytes 2018#64).length = 8 := by decide
      rw [hl2] at r2
      simp only [v2WitMvLenPtr, BitVec.toNat_ofNat] at r2; omega
  have hmDec : (lkDecodeModel.inv v2WitRt (LkHeapMap.empty, AllocMap.empty) bagEmpty ⋆
      sfModeVSpecMem v2WitOutMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr)) prtWitMemDecEnv := by
    have h1 : (1736 : Nat) = 1600 + (72 + 64) := rfl
    dsimp only [prtWitMemDecEnv]; rw [h1]
    have h72_64 : (sfModeVSpecMem v2WitOutMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr))
        ((List.replicate (72 + 64) (0 : UInt8)).At (v2WitRt + BitVec.ofNat 64 1600)) := by
      rw [show v2WitRt + BitVec.ofNat 64 1600 = v2WitOutMv by decide]
      refine pfl_zero_split (a := 72) (b := 64) (p := v2WitOutMv) (by decide)
        (pfl_zero_modeVSpec v2WitOutMv) ?_
      rw [show v2WitOutMv + BitVec.ofNat 64 72 = prtWitEnvPtr by decide]
    have hSp := pfl_zero_split (a := 1600) (b := 72 + 64) (p := v2WitRt) (by decide)
      (pfl_zero_decodeInv v2WitRt) h72_64
    fperm hSp
  let envEmpty0 : LkDecodeEnvData := { LkDecodeEnvData.empty with qi := 0#32 }
  have ⟨_, hLen12, hNullT, hNoMdNR⟩ := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  have hDecVer := lk_sf_v2_rodata_decode_verify_blob_to_passesPins
    (Γ := sfCanonΓL1 lkSfRtLiveMod pfWitRo) (ro := pfWitRo)
    (Rmut := Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr))
    (Rro := Eq ((u64ToLeBytes 2018#64).At v2WitMvLenPtr))
    (rt := v2WitRt) (pMv := v2WitMvPtr) (outMv := v2WitOutMv)
    (bs := mv_kissat_cic) (blob := kwPinBlob kissatWorkCap8K 20)
    (Q := fun (rc, ()) _ => rc ≠ 0#32 ∨
      ∃ (st' : DecodeSt) (ev cs pins : BitVec 64) (pes : List PinEntryTuple) (mDec : Mem 64),
        let blob := kwPinBlob kissatWorkCap8K 20
        pins ≠ 0#64 ∧ pes.length = 12 ∧
        lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
        lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
        sfCanonΓL1 lkSfRtLiveMod pfWitRo "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
          (v2WitRt, prtWitEnvPtr, pins, 12#64, ()) mDec
          (fun (ok, ()) _ =>
            ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch {} blob ∧
              lkSfEnvPassesPins {} (kwPinSpecs kissatWorkCap8K 20))
          (fun _ _ _ _ => False))
    (X := fun _ _ _ _ => False)
    (sfCanonΓL1_has_decode_mode_v_blob_live pfWitRo hnd)
    (sfCanonΓL1_has_verify_env_pinned pfWitRo hnd)
    (by decide) (by decide) (by decide) hDisjDec
    mv_kissat_cic_decode_exact.2.2 (fun p hp => (hNoMdNR p hp).1) hRoBytes hmDec
    (hErr := fun _ _ _ _ hne _ _ => Or.inl hne)
    (hAfterDecode := fun st' extra rsl ev roH pm cw cs pins np pes tokP m' _ _ hMeta hm' => by
      dsimp only at hMeta hm'
      rcases hMeta with ⟨_, _, hpinsNe, hnpLen, hpesLen, _, hNull, hDen, _, hVer⟩
      obtain ⟨hrsl0, hro0, hpm0, hcw0⟩ := hNull hNullT
      subst hrsl0; subst hro0; subst hpm0; subst hcw0
      have hnp12 : np = 12#64 := BitVec.eq_of_toNat_eq (by simpa [kwPinBlob, hLen12] using hnpLen)
      subst hnp12
      have hpes12 : pes.length = 12 := by simpa [kwPinBlob, hLen12] using hpesLen
      have hmEnv : (lkDecodeModel.inv v2WitRt st'
          (bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) bagEmpty)) ⋆
          envEmpty0.mem st' prtWitEnvPtr ⋆ univPinArrayMem pins pes ⋆
          (sfModeVSpecMem v2WitOutMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 0#32 ⋆
            lkDecodeModel.rawSlack pins ((12#64 : BitVec 64).toNat * 32) tokP)) m' := by
        have hEqM := sep_mono (P := Eq ((List.replicate 64 (0 : UInt8)).At prtWitEnvPtr))
          (fun _ he => he ▸ pfl_zero_envMem prtWitEnvPtr st') (by fperm hm')
        fperm hEqM
      have hPinCall := hVer prtWitEnvPtr envEmpty0 {} _ m'
        (fun (ok, ()) _ =>
          ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch {} (kwPinBlob kissatWorkCap8K 20) ∧
            lkSfEnvPassesPins {} (kwPinSpecs kissatWorkCap8K 20))
        (fun _ _ _ _ => False)
        ⟨by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
        (fun _ hs => nomatch hs)
        (sfEnvPinsCacheSound_of_uncached (by decide))
        hmEnv (fun _ _ _ _ _ _ _ hOk _ => hOk)
      exact Or.inr ⟨st', ev, cs, pins, pes, m', hpinsNe, hpes12, hDen.2.1.2,
        hDen.2.2.2.2.2.1.2, hPinCall⟩)
  have hPinWit := nv_univV2PinDyn_zero_hyp
  have hBlob8K : LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) := by
    have hndP : ((kwPinSpecs kissatWorkCap8K 20).map LkSfPinSpec.name).Nodup := by
      have htags : ([["Nat"], ["zero", "Nat"], ["succ", "Nat"], ["String"], ["mk", "String"],
          ["UInt64"], ["ByteArray"], ["mk", "ByteArray"], ["NativeBinWp"],
          ["mk_bv_unsat", "NativeBinWp"], ["evalNativeBinRc"], ["bvSolveRc"]] :
          List (List String)).Nodup := by decide
      exact pfl_list_nodup_map pflMkLkN_inj htags
    intro p hp
    refine ⟨p.expected, pfl_lkEnv_find?_of_map_pin hndP hp, ?_⟩
    simp only [kwPinBlob, kwPinSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ hi => by cases hi; rfl⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ hi => by cases hi; rfl⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ hi => by cases hi; rfl⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ hi => by cases hi; rfl⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
    · exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ hi => by cases hi⟩
  refine ⟨hDecVer,
    ⟨hBlob8K, lkEnvBlobPinsMatch_kwPinBlob_to_passesPins hBlob8K,
      bvSolve_kissatUnsat_alignedSlabIndep_20⟩,
    ⟨lk_sf_v2_pin_ro_decode_zero_hyp_witness.1, hPinWit.2.2.2.2.2.2.2.2.2.2.1.1,
      fun b0 b1 workCap hfit => ?_⟩⟩
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit
  obtain ⟨hsi, _, _, h20, hsat⟩ := hall hwp
  exact ⟨hwp, hsi, fun h => (h20 h).2, fun e hp hn => (hsat e hp hn).1⟩

end

/-! ## 5. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_pin_full_link_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis raw (isForall = false), got: {info.type}"
  let whnfTy ← Lean.Meta.whnf info.type
  if whnfTy.isForall then
    throwError "{nm} must be 0-hypothesis after whnf (isForall = false), got: {whnfTy}"

#assert_std3 lkPinConstMatch_to_lkSfPinMatchesInfo
#assert_std3 lkEnvBlobPinsMatch_to_lkSfEnvPassesPins
#assert_std3 lkEnvPinsMatch_to_lkSfEnvPassesPins
#assert_std3 kwPinSpecs_noMData_and_not_refl
#assert_std3 lkEnvBlobPinsMatch_kwPinBlob_to_passesPins
#assert_std3 lkEnvPinsMatch_kwPinSpecs_to_passesPins
#assert_std3 decodeLkmvBlob_header_and_pins_bounds
#assert_std3 lk_sf_v2_rodata_decode_verify_blob_to_passesPins
#assert_std3 lk_sf_v2_rodata_decode_verify_mv_kissat_cic_to_passesPins
#assert_std3 lk_sf_v2_rodata_decode_verify_to_dyn_sound_M0_fl128
#assert_std3 lk_sf_v2_rodata_decode_verify_to_dynNb5PF_arbCircuit_sound_M0_fl128
#assert_std3 lk_sf_v2_rodata_decode_verify_to_m4ArbCircuit_master_sound
#assert_std3 pfWitRo
#assert_std3 lk_sf_v2_pin_full_link_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
