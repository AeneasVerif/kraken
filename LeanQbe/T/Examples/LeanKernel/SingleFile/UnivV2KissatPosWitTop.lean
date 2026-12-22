/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsWitness
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Kissat Positive Witness Top (`SingleFile/UnivV2KissatPosWitTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) live V2 `bs_kissat` positive witness layer:

1. **Live Compiled `hits = 1#64` Witness & `lk_sf_v2_check_single_file_std3` WP:**
   - `v2_accel_hits_1_wp_witness`: live `Mem 64` `Func.wpRoInd` execution of compiled
     `lk_cpp0_try_reduce_accel` transitioning `lkAccelHooksMem ... hits=0#64` to **`hits = 1#64`**
     with callback `Ψ` returning a concrete ground `tag = 9` (`other = 1`, `data = 0`) heap object
     `outPtr` paired with `evalNativeBinRc = 20`!
   - `lk_sf_v2_check_single_file_std3_wp`: exact compiled `Func.wpRoInd` wiring `.rodata`
     `lk_sf_v2_builtin_mv_len` (`2018#64`) + `lk_sf_v2_builtin_mv_ptr` directly into
     `lk_sf_v2_check_arena_native`.
2. **Unified 10-Decl Prefix Chain (`k = 0..10`, `MR 105` + `MR 129`):**
   - `v2_kissat10_posWit_top_bundle`: unites `bs_kissat` decode + V2 `M = 0` depth `≤ 12 ≤ 64` +
     `<= std3`, baked-in `mv_kissat` (`2,018` B, `"ByteArray.mk"` pin, `V2SymMatchesBin`),
     positively-inhabited `V2Nb5EnvPinnedFaithfulB8` + `MR 129` `v2Nb5_cb_sound_bvSolve_bounded8`
     (`= 20`), and the full `k = 0..10` prefix chain yielding `WFStd3CastB (fun k => k ≤ 8)` +
     `¬ ∃ t, HasTypeCastB ... False` + `HasTypeCastB ... kissat_unsat_ok` (paired with
     `v2_accel_hits_1_wp_witness` for compiled `hits = 1#64`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitTop

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.AccelHook TypeChecker.Spec TypeChecker.Proofs
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.ByteSemBridge
open SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivDecodeSpec SingleFile.UnivMetaIndPreserveBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivLoopCastB7Base
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissatGEnvTrEnv
open SingleFile.UnivKissat10ModeVStepsBase
open SingleFile.UnivKissat10ModeVStepsChain SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivKissat10ModeVStepsWitness
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2KissatPosWitBase SingleFile.UnivV2KissatPosWitNb5Env
open SingleFile.UnivV2KissatPosWitNb5
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatPosWitTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Live Compiled `hits = 1#64` Witness & `lk_sf_v2_check_single_file_std3` WP -/

private theorem at_append_star {P Q : Mem 64 → Prop} {a b : BitVec 64} {l1 l2 : List UInt8}
    (hlen : l1.length + l2.length ≤ 2 ^ 64) (hb : b = a + BitVec.ofNat 64 l1.length)
    (h1 : P (l1.At a)) (h2 : Q (l2.At b)) : (P ⋆ Q) ((l1 ++ l2).At a) := by
  have hsp := (congrFun (Mem.At_append_sep l1 l2 a hlen) ((l1 ++ l2).At a)).mp rfl
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1 ▸ h1, hm2 ▸ (hb ▸ h2)⟩

private theorem hdr_at_bytes (p : BitVec 64) (h : LeanObjHdr) :
    LeanObjHdr.bytesRep.atPtr p h ((LeanObjHdr.bytesRep.toBytes h).At p) := by
  rw [LeanObjHdr.bytesRep.atPtr_eq_bytes]; rfl

/-- **Live Compiled C0 `hits = 1#64` Witness (`lk_cpp0_try_reduce_accel`):**
on concrete `Mem 64` with `lkAccelHooksMem ... hits=0#64`, ground `.app` trigger `e`, and callback
`Ψ` returning a concrete ground `tag = 9` (`other = 1`, `data = 0`) heap object `outPtr` paired
with `evalNativeBinRc = 20`, compiled `lk_cpp0_try_reduce_accel.body` transitions
**`hits = 0#64 → 1#64`** (`misses = 0`, `rej = 0`)! -/
theorem v2_accel_hits_1_wp_witness :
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
    ∃ (m0 : Mem 64),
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
        (fun _ _ _ _ => False) := by
  dsimp only
  let hooks : BitVec 64 := 0x10000#64
  let cb : BitVec 64 := 0x20000#64
  let cbCtx : BitVec 64 := 0x30000#64
  let ePtr : BitVec 64 := 0x10030#64
  let argPtr : BitVec 64 := 0x10050#64
  let outPtr : BitVec 64 := 0x10060#64
  let eHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 2#8, tag := 5#8 }
  let aHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 9#8 }
  let rHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 1#8, tag := 9#8 }
  let b64 := fun (v : BitVec 64) => Int.toBytes 8 ((toBits i64 v).setWidth 64).toInt
  let b32 := fun (v : BitVec 32) => Int.toBytes 4 ((toBits i32 v).setWidth 32).toInt
  let bsHk : List UInt8 :=
    ((((((b64 cb ++ b64 cbCtx) ++ b32 0#32) ++ b32 1#32) ++ b64 0#64) ++ b64 0#64) ++ b64 0#64)
  let bsObj : List UInt8 :=
    ((((((((LeanObjHdr.bytesRep.toBytes eHdr ++ b64 0#64) ++ b64 argPtr) ++ b64 0#64) ++
      LeanObjHdr.bytesRep.toBytes aHdr) ++ b64 0#64) ++
      LeanObjHdr.bytesRep.toBytes rHdr) ++ b64 0#64) ++ b64 0#64)
  let m0 : Mem 64 := (bsHk ++ bsObj).At hooks
  have hHk : lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 (bsHk.At hooks) := by
    have h1 := at_append_star (by decide) (by decide)
      (cell_bytes (t := i64) hooks cb) (cell_bytes (t := i64) (hooks + 8#64) cbCtx)
    have h2 := at_append_star (by decide) (by decide)
      h1 (cell_bytes (t := i32) (hooks + 16#64) 0#32)
    have h3 := at_append_star (by decide) (by decide)
      h2 (cell_bytes (t := i32) (hooks + 20#64) 1#32)
    have h4 := at_append_star (by decide) (by decide)
      h3 (cell_bytes (t := i64) (hooks + 24#64) 0#64)
    have h5 := at_append_star (by decide) (by decide)
      h4 (cell_bytes (t := i64) (hooks + 32#64) 0#64)
    have h6 := at_append_star (by decide) (by decide)
      h5 (cell_bytes (t := i64) (hooks + 40#64) 0#64)
    exact h6
  have hObj : (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
      cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) 0#64) (bsObj.At ePtr) := by
    have h1 := at_append_star (by decide) (by decide)
      (hdr_at_bytes ePtr eHdr) (cell_bytes (t := i64) (ePtr + 8#64) 0#64)
    have h2 := at_append_star (by decide) (by decide)
      h1 (cell_bytes (t := i64) (ePtr + 16#64) argPtr)
    have h3 := at_append_star (by decide) (by decide)
      h2 (cell_bytes (t := i64) (ePtr + 24#64) 0#64)
    have h4 := at_append_star (by decide) (by decide)
      h3 (hdr_at_bytes argPtr aHdr)
    have h5 := at_append_star (by decide) (by decide)
      h4 (cell_bytes (t := i64) (argPtr + 8#64) 0#64)
    have h6 := at_append_star (by decide) (by decide)
      h5 (hdr_at_bytes outPtr rHdr)
    have h7 := at_append_star (by decide) (by decide)
      h6 (cell_bytes (t := i64) (outPtr + 8#64) 0#64)
    have h8 := at_append_star (by decide) (by decide)
      h7 (cell_bytes (t := i64) (outPtr + 16#64) 0#64)
    exact h8
  have hm0_pair := at_append_star (by decide) (by decide) hHk hObj
  have hm0 : (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
      cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
      LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) 0#64) m0 := by
    fperm hm0_pair
  refine ⟨m0, hm0, ?_⟩
  apply lk_cpp0_try_reduce_accel_wp RoState.empty _ _
    (fun _ _ _ _ h => Or.inl ⟨rfl, rfl, rfl, h⟩)
    (fun _ _ _ _ h => Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))
    (fun _ _ _ _ h => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩)))
    (fun _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h⟩))))
    (fun _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))))
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : hooks ≠ 0#64)]
  refine ⟨cb, cbCtx, 0#32, 1#32, 0#64, 0#64, 0#64, _, hm0_pair, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨eHdr,
    lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
    cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
    cell64 (outPtr + 16#64) 0#64, by fperm hm0, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨0#64, ⟨lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
    cell64 (ePtr + 8#64) 0#64 ⋆ cell64 (ePtr + 16#64) argPtr ⋆
    LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
    cell64 (outPtr + 16#64) 0#64, by
      rw [show (ePtr + 8#64 + (eHdr.other.setWidth 64 <<< 3)) = ePtr + 24#64 from rfl]
      fperm hm0⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨argPtr,
    lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
    cell64 (ePtr + 24#64) 0#64 ⋆ LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆
    cell64 (argPtr + 8#64) 0#64 ⋆ LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆
    cell64 (outPtr + 8#64) 0#64 ⋆ cell64 (outPtr + 16#64) 0#64, by fperm hm0, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨aHdr, 0#64, ⟨lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
    cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
    cell64 (outPtr + 16#64) 0#64, by
      rw [show (argPtr + 8#64 + (aHdr.other.setWidth 64 <<< 3)) = argPtr + 8#64 from rfl]
      fperm hm0⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  intro m1 hm1
  refine ⟨rfl, rfl, rfl, cb, cbCtx, 1#32, 1#32, 0#64, 0#64, 0#64, _, hm1, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨rHdr, 0#64, ⟨lkAccelHooksMem hooks cb cbCtx 1#32 1#32 0#64 0#64 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
    cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
    cell64 (outPtr + 8#64) 0#64, by
      rw [show (outPtr + 8#64 + (rHdr.other.setWidth 64 <<< 3)) = outPtr + 16#64 from rfl]
      fperm hm1⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  intro m3 hm3
  exact ⟨rfl, ⟨_, hm3⟩, bvSolve_kissatUnsat_evalNativeBinRc_20⟩

/-- Exact compiled `Func.wpRoInd` for 1-input `lk_sf_v2_check_single_file_std3`:
loads baked-in `.rodata` `mv_len` (`≠ 0#64`, e.g. `2018#64` for `mv_kissat`), obtains `mv_ptr` via
`lk_sf_v2_builtin_mv_ptr`, and delegates directly to `lk_sf_v2_check_arena_native`! -/
theorem lk_sf_v2_check_single_file_std3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {mvLen mvPtr : BitVec 64}
    (hLen : Γ.Has (as := []) (bs := [i64]) "lk_sf_v2_builtin_mv_len"
      (fun _ m Q _ => Q (mvLen, ()) m))
    (hPtr : Γ.Has (as := []) (bs := [i64]) "lk_sf_v2_builtin_mv_ptr"
      (fun _ m Q _ => Q (mvPtr, ()) m))
    (hMvNz : mvLen ≠ 0#64)
    {S_arena : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hArena : Γ.Has "lk_sf_v2_check_arena_native" S_arena)
    (slabPtr slabLen filePtr fileLen outHitsPtr : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hCall : S_arena (slabPtr, slabLen, filePtr, fileLen, mvPtr, outHitsPtr, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body
      (slabPtr, slabLen, filePtr, fileLen, outHitsPtr, ()) m Q X := by
  dsimp [lk_sf_v2_check_single_file_std3]
  unfold Func.wpRoInd lk_sf_v2_check_single_file_std3_body
  apply FC.Head.head_wpRoInd_call rfl
  apply hLen
  apply FC.Head.wpRoInd_unroll_group
  intro J hJ
  apply FC.Head.head_wpRoInd_let
  simp only [Op.wp, OpCode.wp_cmp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  refine ⟨fun _ => ?_, fun hf => absurd (by simpa using hf) hMvNz⟩
  apply FC.Head.head_wpRoInd_call rfl
  apply hPtr
  apply hJ
  apply FC.Head.head_wpRoInd_call_ret rfl rfl
  exact hArena _ m Q X hCall

/-! ## 2. Unified 10-Decl Prefix Chain (`k = 0..10`, `MR 105` + `MR 129`) -/

/-- **Unified `bs_kissat` 10-Decl Prefix Chain & `WFStd3CastB` Consistency Theorem (`0` hyps!):**
combines `bs_kissat` decode + V2 `M = 0` depth `≤ 12 ≤ 64` + `std3`-only checks, baked-in `.rodata`
`mv_kissat` (`2,018` B, `"ByteArray.mk"` pin, `V2SymMatchesBin`), positively-inhabited
`V2Nb5EnvPinnedFaithfulB8` + `MR 129` `v2Nb5_cb_sound_bvSolve_bounded8` (`= 20`), and the full
`k = 0..10` prefix chain yielding `WFStd3CastB (fun k => k ≤ 8)` + `¬ ∃ t, HasTypeCastB ... False`
+ `HasTypeCastB ... kissat_unsat_ok` (see `v2_accel_hits_1_wp_witness` for `hits = 1#64`)! -/
theorem v2_kissat10_posWit_top_bundle :
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
      bs_kissat_decls.length = 10 ∧
      (∀ d ∈ bs_kissat_decls,
        v2DeclDepthNoMdata d 12 = true ∧ v2DeclDepthNoMdata d 64 = true ∧
        v2CheckStd3DeclPure d = true)) ∧
    (mv_kissat.length = 2018 ∧
      V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin ∧
      (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.pins.length = 12 ∧ (∃ p ∈ blob.pins, p.name = lkV2BaMkName))) ∧
    (V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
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
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)) := by
  obtain ⟨_, hSf, hLen10, hGuards⟩ := bs_kissat_v2_decode_and_guards
  obtain ⟨hMvLen, hSym, ⟨blob, hDec, _, _, _, hPlen, hBaPin, _⟩, _⟩ := mv_kissat_v2_rodata_and_pins
  obtain ⟨hwpSem, h', h20, _, hDeq, hLkDeq⟩ := v2Nb5_kissat_bvSolve_sound_20
  obtain ⟨_, _, _, _, _, hSteps, _, _, hNoF, _, hCastB⟩ := kissat10_modeV_steps_zero_hyp_witness
  refine ⟨⟨hSf, hLen10, fun d hd =>
      let ⟨h12, h64, hStd, _, _⟩ := hGuards d hd; ⟨h12, h64, hStd⟩⟩,
    ⟨hMvLen, hSym, ⟨blob, hDec, hPlen, hBaPin⟩⟩,
    ⟨nv_v2Nb5EnvPinnedFaithfulB8_kissat, ⟨hwpSem, h', h20, hDeq, hLkDeq⟩⟩,
    ⟨hSteps, wfStd3CastB7_to_wfStd3CastB8 wfStd3CastB7_kissat10, hNoF, hCastB⟩⟩

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 v2_accel_hits_1_wp_witness
#assert_std3 lk_sf_v2_check_single_file_std3_wp
#assert_std3 v2_kissat10_posWit_top_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitTop
