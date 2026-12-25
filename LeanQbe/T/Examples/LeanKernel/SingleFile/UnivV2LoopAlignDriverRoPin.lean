/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoPinBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvExpr
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Zero-`hEnvSub` `lk_sf_verify_env_pinned` Top Discharge
(`SingleFile/UnivV2LoopAlignDriverRoPin`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Completes the zero-`hEnvSub` / zero-`LkMpzAllocClosedOn` closure of `lk_sf_verify_env_pinned`:
1. Safe-miss C0 WPs for `lk_ro_check_cval`, `lk_ro_check_rec_rules`, and `lk_ro_check_pin_entry`
   directly over `LiveCInfoIn H` on `Eq mObjOk ⋆ Eq mObjBad`.
2. `lkRoCheckPinEntrySafeSpec` (`_mono`), `lkSfVerifyEnvPinnedSafeSpec` (`_mono`),
   `sfCanonΓL1_has_verify_env_pinned_safe`, and `plug_verifyEnvPinned_noEnvCl`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoPin

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.ProofsUpstreamBase
open TypeChecker.EngineWpState (SpecMono lkCps lkCps_mono)
open Accel.Hook.Codec Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Accel.Hook.ProofGate Accel.Hook.EnvPinned Accel.Hook.DispatchWp Accel.Hook.Cert
open Accel.Hook.DispatchWpCert
open Accel.Hook.ProofsBase Accel.Hook.Proofs Accel.Hook.ProofsEnvCore Accel.Hook.ProofsEnvExpr
open Accel.Hook.ProofGateCoreProofs
open Kernel Decode Wp WpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL1Clean
open FullWpCanon FullWpEmbed
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
  UnivDecodeBridgeWpBase
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVRootedCbSafeLifts
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugBridge
open UnivV2LoopAlignDriverRoPinBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverRoPin leaked arch imports: {arch.toList}"

/-! ## 0. Private RO & Env/Region Helpers -/

private theorem rp_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private theorem rp_liveNat_plug {H : LkHeapMap} {mOk mBad : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hn : LiveNatIn H p n) : PlugRoNat mOk mBad p := by
  rcases plug_liveNat_roOrBadMpz hRo hBad hn with h1 | h2
  · exact Or.inl ⟨n, h1⟩
  · exact Or.inr h2

private theorem rp_roArr0 {mObj : Mem 64} {p v : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v :: tl)) : RoCell64 mObj (p + 8#64) v := by
  rcases h with ⟨R, hm⟩; rw [array64_cons] at hm; exact ⟨_, by fperm hm⟩

private theorem rp_roArr1 {mObj : Mem 64} {p v0 v1 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: tl)) : RoCell64 mObj (p + 8#64 + 8#64) v1 := by
  rcases h with ⟨R, hm⟩; rw [array64_cons, array64_cons] at hm; exact ⟨_, by fperm hm⟩

private theorem rp_roArr2 {mObj : Mem 64} {p v0 v1 v2 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: v2 :: tl)) :
    RoCell64 mObj (p + 8#64 + 16#64) v2 := by
  rcases h with ⟨R, hm⟩; rw [array64_cons, array64_cons, array64_cons] at hm
  rw [show p + 8#64 + 8 + 8 = p + 8#64 + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
  exact ⟨_, by fperm hm⟩

private theorem rp_roArr3 {mObj : Mem 64} {p v0 v1 v2 v3 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: v2 :: v3 :: tl)) :
    RoCell64 mObj (p + 8#64 + 24#64) v3 := by
  rcases h with ⟨R, hm⟩; rw [array64_cons, array64_cons, array64_cons, array64_cons] at hm
  rw [show p + 8#64 + 8 + 8 + 8 = p + 8#64 + 24#64 by bv_omega] at hm
  exact ⟨_, by fperm hm⟩

private theorem rp_roArr4 {mObj : Mem 64} {p v0 v1 v2 v3 v4 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: v2 :: v3 :: v4 :: tl)) :
    RoCell64 mObj (p + 8#64 + 32#64) v4 := by
  rcases h with ⟨R, hm⟩
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons] at hm
  rw [show p + 8#64 + 8 + 8 + 8 + 8 = p + 8#64 + 32#64 by bv_omega] at hm
  exact ⟨_, by fperm hm⟩

private theorem rp_roArr5 {mObj : Mem 64} {p v0 v1 v2 v3 v4 v5 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: tl)) :
    RoCell64 mObj (p + 8#64 + 40#64) v5 := by
  rcases h with ⟨R, hm⟩
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons] at hm
  rw [show p + 8#64 + 8 + 8 + 8 + 8 + 8 = p + 8#64 + 40#64 by bv_omega] at hm
  exact ⟨_, by fperm hm⟩

private theorem rp_roArr6 {mObj : Mem 64} {p v0 v1 v2 v3 v4 v5 v6 : BitVec 64}
    {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: tl)) :
    RoCell64 mObj (p + 8#64 + 48#64) v6 := by
  rcases h with ⟨R, hm⟩
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_cons] at hm
  rw [show p + 8#64 + 8 + 8 + 8 + 8 + 8 + 8 = p + 8#64 + 48#64 by bv_omega] at hm
  exact ⟨_, by fperm hm⟩

private theorem rp_roBytes_at_cell8 {mObj : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hlt : bs.length < 2 ^ 64) (h : RoBytes mObj p bs) :
    ∀ (i : Nat) (hi : i < bs.length),
      RoCell8 mObj (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec := by
  induction bs generalizing p with
  | nil => intro _ hi; simp at hi
  | cons b tl ih =>
    rcases h with ⟨R, hm⟩
    have hsp : Eq ((b :: tl).At p) = (cell (t := i8) p b.toBitVec ⋆ Eq (tl.At (p + 1#64))) := by
      have h1 := bytes_append_split p [b] tl 1 rfl (by simp at hlt ⊢; omega)
      rw [show ([b] : List UInt8) ++ tl = b :: tl from rfl] at h1
      change bytes p (b :: tl) = _; rw [h1]; congr 1
      rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
      exact congrArg (bytes _) (toBytes_u8 b).symm
    rw [hsp] at hm
    intro i hi
    cases i with
    | zero => exact ⟨_, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; fperm hm⟩
    | succ k =>
      have hk := ih (p := p + 1#64) (by simp at hlt; omega) ⟨cell (t := i8) p b.toBitVec ⋆ R,
        by fperm hm⟩ k (Nat.lt_of_succ_lt_succ hi)
      have hoff : p + 1#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        congr 1; omega
      rwa [hoff] at hk

/-! ## 1. Safe-Miss Specs (`lkRoCheckPinEntrySafeSpec`, `lkSfVerifyEnvPinnedSafeSpec`) -/

private def rpCheckCvalSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (ga, eb, wlPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (cva cvb : LkConstantVal)
      (pairsPtr capPairs maxSteps : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      cva.Realizes H LkPersistMap.empty ga ∧ cvb.Realizes H LkPersistMap.empty eb ∧
      wlPtr ≠ 0#64 ∧ ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' → Q (r, ()) m'

private def rpCheckRecRulesSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (a, b, wlPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (ra rb : List LkRecursorRule)
      (pairsPtr capPairs maxSteps : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) ra a ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rb b ∧
      wlPtr ≠ 0#64 ∧ ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' → Q (r, ()) m'

public section

/-- Zero-`hEnvSub` total-safety MR 128 spec for `lk_ro_check_pin_entry` directly over
`LiveCInfoIn H` on `Eq mObjOk ⋆ Eq mObjBad` (ZERO `LkMpzAllocClosedOn` required!). -/
@[expose] def lkRoCheckPinEntrySafeSpec : Spec [i64, i64, i32, i64] [i32] :=
  fun (gotCi, expCi, _pinKind, wlPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (gci eci : LkConstInfo)
      (pairsPtr capPairs maxSteps : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveCInfoIn H gotCi gci ∧ LiveCInfoIn H expCi eci ∧
      wlPtr ≠ 0#64 ∧ ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' →
        Q (r, ()) m'

theorem lkRoCheckPinEntrySafeSpec_mono : SpecMono lkRoCheckPinEntrySafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, gci, eci, pp, cp, ms, ws, R, h1, h2, h3, h4, h5, h6, h7, hm, hQ⟩
      hi =>
    ⟨H, mOk, mBad, gci, eci, pp, cp, ms, ws, R, h1, h2, h3, h4, h5, h6, h7, hm,
      fun r ws' m' a b c => hi _ _ (hQ r ws' m' a b c)⟩

/-- Zero-`hEnvSub` total-safety contract for `lk_sf_verify_env_pinned`! -/
@[expose] def lkSfVerifyEnvPinnedSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  lkSfVerifyEnvPinnedSpec lkEnvCleanValidSpec lkEnvPinsCacheHitSpec lkEnvPinsCacheSetSpec
    c0MheapMallocSpec c0MheapFreeSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec

theorem lkSfVerifyEnvPinnedSafeSpec_mono : SpecMono lkSfVerifyEnvPinnedSafeSpec := by
  rintro ⟨rt, env, pins, numPins, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  have hPinLoopM : ∀ {env pins raw idx ps m Q1 Q2}, (∀ r m', Q1 r m' → Q2 r m') →
      lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec env pins raw idx ps m Q1 →
      lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec env pins raw idx ps m Q2 := by
    intro env pins raw idx ps; induction ps generalizing idx with
    | nil => intro _ _ _ hi h; exact hi _ _ h
    | cons p rest ih =>
      rintro m Q1 Q2 hi ⟨h1, h2⟩; refine ⟨h1, ?_⟩
      refine lkCps_mono lkSfEnvFindLocalSpec_mono h2 fun ⟨gotCi, ⟨⟩⟩ m1 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hg : gotCi = 0#64
      · rw [ite_eq_left hg] at h3 ⊢; exact hi _ _ h3
      · rw [ite_eq_right hg] at h3 ⊢; rcases h3 with ⟨h4, h5⟩
        refine ⟨h4, lkCps_mono lkRoCheckPinEntrySafeSpec_mono h5 fun ⟨ok, ⟨⟩⟩ m2 h6 => ?_⟩
        dsimp only at h6 ⊢
        by_cases ho : ok = 0#32
        · rw [ite_eq_left ho] at h6 ⊢; exact hi _ _ h6
        · rw [ite_eq_right ho] at h6 ⊢; exact ih hi h6
  have hSlow : ∀ pk mS, lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec
      c0MheapFreeSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec rt env pins numPins pk mS
      Q1 →
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec
      c0MheapFreeSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec rt env pins numPins pk mS
      Q2 := by
    intro pk mS hs; dsimp only [lkSfVerifyEnvPinnedSlow, lkCps] at hs ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hs fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢; rcases h1 with ⟨w0, w1, w2, Rw, hmw, hk2⟩
      refine ⟨w0, w1, w2, Rw, hmw, fun m2 hm2 => let ⟨ps, hpl, hpf, hlp⟩ := hk2 m2 hm2
        ⟨ps, hpl, hpf, hPinLoopM (fun ⟨ok, ⟨⟩⟩ m3 h3 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () m4 h4 => by
            by_cases hc : ok ≠ 0#32 ∧ pk ≠ 0#64
            · rw [ite_eq_left hc] at h4 ⊢
              exact lkEnvPinsCacheSetSpec_mono _ _ _ _ _ _ h4 fun () m5 => hi _ m5
            · rw [ite_eq_right hc] at h4 ⊢; exact hi _ _ h4) hlp⟩⟩
  dsimp only [lkSfVerifyEnvPinnedSafeSpec, lkSfVerifyEnvPinnedSpec, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, R0, hm0, hbr⟩; refine ⟨up, R0, hm0, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢
  by_cases hpn : pins = 0#64 ∨ numPins = 0#64; · rw [ite_eq_left hpn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hpn] at hbr ⊢
  refine lkEnvCleanValidSpec_mono _ _ _ _ _ _ hbr fun ⟨cv, ⟨⟩⟩ m0 h0b => ?_; dsimp only at h0b ⊢
  by_cases hcv : cv ≠ 0#32 ∧ numPins.ule 65535#64 = true
  · rw [ite_eq_left hcv] at h0b ⊢; rcases h0b with ⟨ps0, hpl0, hpe0, hph⟩
    refine ⟨ps0, hpl0, hpe0, lkEnvPinsCacheHitSpec_mono _ _ _ _ _ _ hph fun ⟨hit, ⟨⟩⟩ m0b h0c => ?_⟩
    dsimp only at h0c ⊢
    by_cases hh : hit ≠ 0#32
    · rw [ite_eq_left hh] at h0c ⊢; exact hi _ _ h0c
    · rw [ite_eq_right hh] at h0c ⊢; exact hSlow _ _ h0c
  · rw [ite_eq_right hcv] at h0b ⊢; exact hSlow _ _ h0b

end

/-! ## 2. Safe-Miss C0 WPs for `lk_ro_check_cval`, `lk_ro_check_rec_rules`,
  `lk_ro_check_pin_entry` -/

private theorem rp_check_cval_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hLNeq : Γ.Has "lk_ro_list_name_eq" rpListNameEqSafeSpec)
    (hEeq : Γ.Has "lk_ro_expr_eq" rpExprEqSafeSpec) :
    ∀ xs m Q X, rpCheckCvalSafeSpec xs m Q X → Func.wp Γ lk_ro_check_cval.body xs m Q X := by
  dsimp [lk_ro_check_cval]
  rintro ⟨ga, eb, wlPtr, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ⟨na, la, ta⟩, ⟨nb, lb, tb⟩, pp, cp, ms, ws, R, hRo, hBad,
     ⟨npa, lpa, tpa, hcta, hna, hla, hta⟩, ⟨npb, lpb, tpb, hctb, hnb, hlb, htb⟩,
     hwl0, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_check_cval_body; dsimp only
  by_cases heq : ga = eb
  · subst heq; c0_hsteps; exact hQ 1#32 ws m rfl (Or.inr rfl) hm
  obtain ⟨_, hnea, heva, _, _, _, harra, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hcta)
  obtain ⟨_, hneb, hevb, _, _, _, harrb, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctb)
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws ⋆ R)) m := by fperm hm
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harra) hmOk ?_
  refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harrb) hmOk ?_
  apply wp_call_of_spec; apply hNeq
  refine ⟨H, mOk, mBad, worklistMem wlPtr pp cp ms ws ⋆ R, ⟨hRo, hBad, na, hna⟩,
    ⟨hRo, hBad, nb, hnb⟩, by fperm hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ 0#32 ws m rfl (Or.inl rfl) hm
  refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harra))
    hmOk ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrb))
    hmOk ?_
  apply wp_call_of_spec; apply hLNeq
  refine ⟨H, mOk, mBad, la, lb, worklistMem wlPtr pp cp ms ws ⋆ R, hRo, hBad, hla, hlb, by fperm hm,
    fun _ _ => ?_⟩
  c0_hsteps; · exact hQ 0#32 ws m rfl (Or.inl rfl) hm
  refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harra))
    hmOk ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harrb))
    hmOk ?_
  apply wp_call_of_spec; apply hEeq
  exact ⟨H, mOk, mBad, pp, cp, ms, ws, R, ⟨hRo, hBad, ta, hta⟩, ⟨hRo, hBad, tb, htb⟩,
    hwl0, hwsL, hcap16, hm, hQ⟩

private theorem rp_check_rec_rules_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hEeq : Γ.Has "lk_ro_expr_eq" rpExprEqSafeSpec) :
    ∀ xs m Q X, rpCheckRecRulesSafeSpec xs m Q X →
      Func.wp Γ lk_ro_check_rec_rules.body xs m Q X := by
  dsimp [lk_ro_check_rec_rules]
  rintro ⟨a0, b0, wlPtr, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ra0, rb0, pp, cp, ms, ws0, R, hRo, hBad, ha0, hb0, hwl0, hws0L, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_check_rec_rules_body; dsimp only
  let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
    steps.toNat ≤ 256 ∧
    (∃ ra, LkListRealizes H LkPersistMap.empty
      (LkRecursorRule.Realizes H LkPersistMap.empty) ra a) ∧
    (∃ rb, LkListRealizes H LkPersistMap.empty
      (LkRecursorRule.Realizes H LkPersistMap.empty) rb b) ∧
    ∃ ws' : List (BitVec 64), ws'.length = ws0.length ∧
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pp cp ms ws' ⋆ R) m'
  refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
    (fun J hJ => hJ (a0, b0, 0#32, ()) m ⟨Nat.zero_le _, ⟨ra0, ha0⟩, ⟨rb0, hb0⟩, ws0, rfl, hm⟩)
    (fun J (a, b, steps, ()) m' ⟨hstLe, ⟨ra, hra⟩, ⟨rb, hrb⟩, ws', hwsL, hm'⟩ ih => ?_)
  by_cases hdone : 256 ≤ steps.toNat
  · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp [hdone]
    c0_hsteps
    · exact hQ 1#32 ws' m' hwsL (Or.inr rfl) hm'
    · exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
  have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simp; omega
  have hstInc : (steps + 1#32).toNat = steps.toNat + 1 := by bv_omega
  by_cases hab : a = b
  · subst hab; c0_hsteps; exact hQ 1#32 ws' m' hwsL (Or.inr rfl) hm'
  have hmOk' : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws' ⋆ R)) m' := by fperm hm'
  cases ra with
  | nil =>
    rw [LkListRealizes] at hra; subst hra; c0_hsteps; exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
  | cons r1 ra' =>
    cases rb with
    | nil =>
      rw [LkListRealizes] at hrb; subst hrb; rcases hra with ⟨_, _, hct, _, _⟩
      have hne1 : a ≠ 1#64 := fun h => by rw [h] at hct; exact absurd hct.2.1 (by decide)
      c0_hsteps; exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
    | cons r2 rb' =>
      rcases hra with ⟨raP, taP, hcta, ⟨cna, nfa, rhsa, hcr1, hcna, hnfa, hrhsa⟩, hta⟩
      rcases hrb with ⟨rbP, tbP, hctb, ⟨cnb, nfb, rhsb, hcr2, hcnb, hnfb, hrhsb⟩, htb⟩
      obtain ⟨_, hnea, heva, htga, _, hcHa, harra, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hcta)
      obtain ⟨_, hneb, hevb, htgb, _, hcHb, harrb, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctb)
      obtain ⟨_, hrnea, hrva, _, _, _, hrcra, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hcr1)
      obtain ⟨_, hrneb, hrvb, _, _, _, hrcrb, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hcr2)
      have haNe1 : a ≠ 1#64 := fun h => by rw [h] at heva; cases heva
      have hbNe1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hnea heva hcHa hmOk' ?_; rw [htga]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcHb hmOk' ?_; rw [htgb]
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harra) hmOk' ?_
      refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harrb) hmOk' ?_
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hrnea, hrva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hrneb, hrvb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 hrcra) hmOk' ?_
      refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 hrcrb) hmOk' ?_
      apply wp_call_of_spec; apply hNeq
      refine ⟨H, mOk, mBad, worklistMem wlPtr pp cp ms ws' ⋆ R, ⟨hRo, hBad, r1.ctor, hcna⟩,
        ⟨hRo, hBad, r2.ctor, hcnb⟩, by fperm hm', fun _ _ => ?_⟩
      c0_hsteps; · exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
      refine wp_call_ro_ctor_get hGet
        (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 hrcra)) hmOk' ?_
      refine wp_call_ro_ctor_get hGet
        (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 hrcrb)) hmOk' ?_
      apply wp_call_of_spec; apply hNatEq
      refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws' ⋆ R,
        rp_liveNat_plug hRo hBad hnfa, rp_liveNat_plug hRo hBad hnfb, by fperm hm', fun _ _ => ?_⟩
      c0_hsteps; · exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
      refine wp_call_ro_ctor_get hGet
        (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 hrcra)) hmOk' ?_
      refine wp_call_ro_ctor_get hGet
        (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 hrcrb)) hmOk' ?_
      apply wp_call_of_spec; apply hEeq
      refine ⟨H, mOk, mBad, pp, cp, ms, ws', R, ⟨hRo, hBad, r1.rhs, hrhsa⟩,
        ⟨hRo, hBad, r2.rhs, hrhsb⟩, hwl0, by omega, hcap16, hm', fun _ ws'' m'' hws'' _ hm'' => ?_⟩
      c0_hsteps; · exact hQ 0#32 ws'' m'' (by omega) (Or.inl rfl) hm''
      have hmOk'' : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws'' ⋆ R)) m'' := by fperm hm''
      refine wp_call_ro_ctor_get hGet
        (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harra)) hmOk'' ?_
      refine wp_call_ro_ctor_get hGet
        (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrb)) hmOk'' ?_
      c0_hsteps
      exact ih (taP, tbP, steps + 1#32, ()) m'' (by dsimp only; omega)
        ⟨by omega, ⟨ra', hta⟩, ⟨rb', htb⟩, ws'', by omega, hm''⟩

private theorem rp_cinfo_pin_cases {H : LkHeapMap} {mOk mBad : Mem 64} {ciP : BitVec 64}
    {ci : LkConstInfo} (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hci : LiveCInfoIn H ciP ci) :
    ∃ (hdr vP cvP : BitVec 64) (t : Nat) (cv : LkConstantVal),
      t ≤ 7 ∧ ciP ≠ 0#64 ∧ (ciP &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 t ∧
      vP ≠ 0#64 ∧ (vP &&& 1#64) = 0#64 ∧
      RoCell64 mOk ciP hdr ∧ RoCell64 mOk (ciP + 8#64) vP ∧ RoCell64 mOk (vP + 8#64) cvP ∧
      cv.Realizes H LkPersistMap.empty cvP ∧
      (t = 0 → ∃ b, RoCell8 mOk (vP + 8#64 + 8#64) b) ∧
      (t = 1 → ∃ (valP hP allP : BitVec 64) (b : BitVec 8) (valE : LkExpr) (all : List LkName),
        RoCell8 mOk (vP + 8#64 + 32#64) b ∧ RoCell64 mOk (vP + 8#64 + 8#64) valP ∧
        RoCell64 mOk (vP + 8#64 + 16#64) hP ∧ RoCell64 mOk (vP + 8#64 + 24#64) allP ∧
        LiveExprIn H valP valE ∧ LiveLpsIn H allP all ∧
        ((hP = 1#64 ∨ hP = 3#64) ∨ ∃ (hhdr : BitVec 64) (b0 b1 b2 b3 : BitVec 8),
          hP ≠ 0#64 ∧ (hP &&& 1#64) = 0#64 ∧ hdrTag hhdr = 2#32 ∧ RoCell64 mOk hP hhdr ∧
          RoCell8 mOk (hP + 8#64) b0 ∧ RoCell8 mOk (hP + 8#64 + 1#64) b1 ∧
          RoCell8 mOk (hP + 8#64 + 2#64) b2 ∧ RoCell8 mOk (hP + 8#64 + 3#64) b3)) ∧
      (t = 4 → ∃ b, RoCell8 mOk (vP + 8#64 + 8#64) b) ∧
      (t = 5 → ∃ (n1 n2 l1 l2 n3 : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8)
        (ls1 ls2 : List LkName),
        RoCell8 mOk (vP + 8#64 + 48#64) b0 ∧ RoCell8 mOk (vP + 8#64 + 49#64) b1 ∧
        RoCell8 mOk (vP + 8#64 + 50#64) b2 ∧ RoCell8 mOk (vP + 8#64 + 51#64) b3 ∧
        RoCell8 mOk (vP + 8#64 + 52#64) b4 ∧ RoCell8 mOk (vP + 8#64 + 53#64) b5 ∧
        RoCell8 mOk (vP + 8#64 + 54#64) b6 ∧
        RoCell64 mOk (vP + 8#64 + 8#64) n1 ∧ RoCell64 mOk (vP + 8#64 + 16#64) n2 ∧
        RoCell64 mOk (vP + 8#64 + 24#64) l1 ∧ RoCell64 mOk (vP + 8#64 + 32#64) l2 ∧
        RoCell64 mOk (vP + 8#64 + 40#64) n3 ∧
        PlugRoNat mOk mBad n1 ∧ PlugRoNat mOk mBad n2 ∧ PlugRoNat mOk mBad n3 ∧
        LiveLpsIn H l1 ls1 ∧ LiveLpsIn H l2 ls2) ∧
      (t = 6 → ∃ (inP n1 n2 n3 : BitVec 64) (b : BitVec 8),
        RoCell8 mOk (vP + 8#64 + 40#64) b ∧ RoCell64 mOk (vP + 8#64 + 8#64) inP ∧
        RoCell64 mOk (vP + 8#64 + 16#64) n1 ∧ RoCell64 mOk (vP + 8#64 + 24#64) n2 ∧
        RoCell64 mOk (vP + 8#64 + 32#64) n3 ∧ PlugRoName H mOk mBad inP ∧
        PlugRoNat mOk mBad n1 ∧ PlugRoNat mOk mBad n2 ∧ PlugRoNat mOk mBad n3) ∧
      (t = 7 → ∃ (allP n1 n2 n3 n4 rsP : BitVec 64) (b0 b1 : BitVec 8)
        (all : List LkName) (rs : List LkRecursorRule),
        RoCell8 mOk (vP + 8#64 + 56#64) b0 ∧ RoCell8 mOk (vP + 8#64 + 57#64) b1 ∧
        RoCell64 mOk (vP + 8#64 + 8#64) allP ∧ RoCell64 mOk (vP + 8#64 + 16#64) n1 ∧
        RoCell64 mOk (vP + 8#64 + 24#64) n2 ∧ RoCell64 mOk (vP + 8#64 + 32#64) n3 ∧
        RoCell64 mOk (vP + 8#64 + 40#64) n4 ∧ RoCell64 mOk (vP + 8#64 + 48#64) rsP ∧
        LiveLpsIn H allP all ∧ PlugRoNat mOk mBad n1 ∧ PlugRoNat mOk mBad n2 ∧
        PlugRoNat mOk mBad n3 ∧ PlugRoNat mOk mBad n4 ∧
        LkListRealizes H LkPersistMap.empty
          (LkRecursorRule.Realizes H LkPersistMap.empty) rs rsP) := by
  have no : ∀ {a b : Nat} {P : Prop}, a ≠ b → a = b → P := fun h heq => False.elim (h heq)
  cases ci with
  | axInfo av =>
    rcases hci with ⟨vP, hct0, cvP, hctV, hcv⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    have hb0 := rp_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, 0, av.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv,
      fun _ => ⟨_, by simpa [BitVec.add_assoc] using hb0⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | defnInfo dv =>
    rcases hci with ⟨vP, hct0, cvP, valP, hP, allP, hctV, hcv, hval, hhints, hall⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    have hb0 := rp_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    have hhC : (hP = 1#64 ∨ hP = 3#64) ∨ ∃ (hhdr : BitVec 64) (b0 b1 b2 b3 : BitVec 8),
        hP ≠ 0#64 ∧ (hP &&& 1#64) = 0#64 ∧ hdrTag hhdr = 2#32 ∧ RoCell64 mOk hP hhdr ∧
        RoCell8 mOk (hP + 8#64) b0 ∧ RoCell8 mOk (hP + 8#64 + 1#64) b1 ∧
        RoCell8 mOk (hP + 8#64 + 2#64) b2 ∧ RoCell8 mOk (hP + 8#64 + 3#64) b3 := by
      cases hhV : dv.hints with
      | opaqueHint => rw [hhV] at hhints; exact Or.inl (Or.inl hhints)
      | abbrevHint => rw [hhV] at hhints; exact Or.inl (Or.inr hhints)
      | regularHint d =>
        rw [hhV] at hhints
        obtain ⟨hhdr, hhne, hhev, hhtg, _, hhcH, _, hhsc, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hhints)
        have hlen4 : (scalarToBytes i32 d).length = 4 := scalarToBytes_length i32 d
        have c0 := rp_roBytes_at_cell8 (by omega) hhsc 0 (by omega)
        have c1 := rp_roBytes_at_cell8 (by omega) hhsc 1 (by omega)
        have c2 := rp_roBytes_at_cell8 (by omega) hhsc 2 (by omega)
        have c3 := rp_roBytes_at_cell8 (by omega) hhsc 3 (by omega)
        exact Or.inr ⟨hhdr, _, _, _, _, hhne, hhev, hhtg, hhcH,
          by simpa using c0, by simpa using c1, by simpa using c2, by simpa using c3⟩
    exact ⟨hdr, vP, cvP, 1, dv.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      fun _ => ⟨valP, hP, allP, _, dv.value, dv.all, by simpa [BitVec.add_assoc] using hb0,
        rp_roArr1 harrV, rp_roArr2 harrV, rp_roArr3 harrV, hval, hall, hhC⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h)⟩
  | thmInfo tv =>
    rcases hci with ⟨vP, hct0, cvP, _, _, hctV, hcv, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    exact ⟨hdr, vP, cvP, 2, tv.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | opaqueInfo ov =>
    rcases hci with ⟨vP, hct0, cvP, _, _, hctV, hcv, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    exact ⟨hdr, vP, cvP, 3, ov.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | quotInfo qv =>
    rcases hci with ⟨vP, hct0, cvP, hctV, hcv⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    have hb0 := rp_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, 4, qv.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      (fun h => no (by decide) h), fun _ => ⟨_, by simpa [BitVec.add_assoc] using hb0⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | inductInfo iv =>
    rcases hci with ⟨vP, hct0, _, cvP, npp, nip, ap, cp, nnp, hctV, hcv, hnpp, hnip, hap, hcp, hnnp⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    have hbi := fun i (hi : i < 7) => rp_roBytes_at_cell8 (by simp) hscV i (by simp; omega)
    exact ⟨hdr, vP, cvP, 5, iv.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h),
      fun _ => ⟨npp, nip, ap, cp, nnp, _, _, _, _, _, _, _, iv.all, iv.ctors,
        by simpa [BitVec.add_assoc] using hbi 0 (by decide),
        by simpa [BitVec.add_assoc] using hbi 1 (by decide),
        by simpa [BitVec.add_assoc] using hbi 2 (by decide),
        by simpa [BitVec.add_assoc] using hbi 3 (by decide),
        by simpa [BitVec.add_assoc] using hbi 4 (by decide),
        by simpa [BitVec.add_assoc] using hbi 5 (by decide),
        by simpa [BitVec.add_assoc] using hbi 6 (by decide),
        rp_roArr1 harrV, rp_roArr2 harrV, rp_roArr3 harrV, rp_roArr4 harrV, rp_roArr5 harrV,
        rp_liveNat_plug hRo hBad hnpp, rp_liveNat_plug hRo hBad hnip, rp_liveNat_plug hRo hBad hnnp,
        hap, hcp⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | ctorInfo cv =>
    rcases hci with ⟨vP, hct0, cvP, inP, cP, npP, nfP, hctV, hcv, hin, hc, hnp, hnf⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    have hb0 := rp_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, 6, cv.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      fun _ => ⟨inP, cP, npP, nfP, _, by simpa [BitVec.add_assoc] using hb0, rp_roArr1 harrV,
        rp_roArr2 harrV, rp_roArr3 harrV, rp_roArr4 harrV, ⟨hRo, hBad, cv.induct, hin⟩,
        rp_liveNat_plug hRo hBad hc, rp_liveNat_plug hRo hBad hnp, rp_liveNat_plug hRo hBad hnf⟩,
      (fun h => no (by decide) h)⟩
  | recInfo rv =>
    rcases hci with ⟨vP, hct0, cvP, allP, n1, n2, n3, n4, rsP, hctV, hcv, hall, h1, h2, h3, h4, hrs⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctV)
    have hb0 := rp_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    have hb1 := rp_roBytes_at_cell8 (by simp) hscV 1 (by simp)
    exact ⟨hdr, vP, cvP, 7, rv.toConstantVal, by decide, hne, hev, htg, hvne, hvev, hcH,
      rp_roArr0 harr0, rp_roArr0 harrV, hcv, (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h),
      fun _ => ⟨allP, n1, n2, n3, n4, rsP, _, _, rv.all, rv.rules,
        by simpa [BitVec.add_assoc] using hb0,
        by simpa [BitVec.add_assoc] using hb1,
        rp_roArr1 harrV, rp_roArr2 harrV, rp_roArr3 harrV, rp_roArr4 harrV, rp_roArr5 harrV,
        rp_roArr6 harrV, hall, rp_liveNat_plug hRo hBad h1, rp_liveNat_plug hRo hBad h2,
        rp_liveNat_plug hRo hBad h3, rp_liveNat_plug hRo hBad h4, hrs⟩⟩

private theorem rp_pin_ok {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ (B ⋆ C ⋆ D)) m := by fperm h

private theorem rp_pin_h4 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ B ⋆ (C ⋆ D)) m := by fperm h

private theorem rp_get8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mOk m : Mem 64} {F : Mem 64 → Prop} {a k64 : BitVec 64} {off : BitVec 32} {b : BitVec 8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (h : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hm : (Eq mOk ⋆ F) m) (hc : RoCell8 mOk (a + 8#64 + k64) b)
    (hoff : off.setWidth 64 = k64)
    (hk : wp Γ Q X (k (b.setWidth 32, ())) m) :
    wp Γ Q X (.call "lk_ro_ctor_get_u8" (as := [i64, i32]) (bs := [i32])
      (Arg.var a, Arg.imm off, ()) k) m :=
  wp_call_ro_ctor_get_u8 h (hoff.symm ▸ hc) hm hk

local macro "rp_u8" h:term:max hm:term:max hc:term:max : tactic =>
  `(tactic| (refine rp_get8 $h $hm $hc ?_ ?_; · decide))

private theorem rp_jnz_ne_imm_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {eF : Expr Val Cont [i32]} {ok} (hne : a ≠ b) (hQ0 : Q (0#32, ()) m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok,
        args := (Arg.var a, Arg.imm b, ()) }
      (fun p => .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ())) eF)) m := by
  change ((a != b) = true → Q (0#32, ()) m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun _ => hQ0, fun h => absurd (by simpa using h) hne⟩

private theorem rp_jnz_ne_var_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {eF : Expr Val Cont [i32]} {ok} (hne : a ≠ b) (hQ0 : Q (0#32, ()) m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok,
        args := (Arg.var a, Arg.var b, ()) }
      (fun p => .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ())) eF)) m := by
  change ((a != b) = true → Q (0#32, ()) m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun _ => hQ0, fun h => absurd (by simpa using h) hne⟩

private theorem rp_jnz_eq_imm_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {eT eF : Expr Val Cont rs} {ok} (hne : a ≠ b) (hF : wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok,
        args := (Arg.var a, Arg.imm b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a == b) = true → wp Γ Q X eT m) ∧ ((a == b) = false → wp Γ Q X eF m)
  exact ⟨fun h => absurd (beq_iff_eq.mp h) hne, fun _ => hF⟩

private theorem rp_jnz_ne_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok,
        args := (Arg.var a, Arg.var b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (by simpa using h), fun h => hF (by simpa using h)⟩

private theorem rp_jnz_ne_vv64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok,
        args := (Arg.var a, Arg.var b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (by simpa using h), fun h => hF (by simpa using h)⟩

private theorem rp_jnz_ne_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok,
        args := (Arg.var a, Arg.imm b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (by simpa using h), fun h => hF (by simpa using h)⟩

private theorem rp_bv32_ne_of_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun h => hne (by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this)

private theorem rp_check_pin_entry_pk01 (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hLNeq : Γ.Has "lk_ro_list_name_eq" rpListNameEqSafeSpec)
    (hEeq : Γ.Has "lk_ro_expr_eq" rpExprEqSafeSpec)
    (hCval : Γ.Has "lk_ro_check_cval" rpCheckCvalSafeSpec)
    {gotCi expCi wlPtr : BitVec 64} {pinKind : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpk : pinKind = 0#32 ∨ pinKind = 1#32)
    (hspec : lkRoCheckPinEntrySafeSpec (gotCi, expCi, pinKind, wlPtr, ()) m Q X) :
    Func.wp Γ lk_ro_check_pin_entry.body (gotCi, expCi, pinKind, wlPtr, ()) m Q X := by
  dsimp [lk_ro_check_pin_entry]
  rcases hspec with
    ⟨H, mOk, mBad, gci, eci, pp, cp, ms, ws, R, hRo, hBad, hgci, heci, hwl0, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_check_pin_entry_body; dsimp only
  obtain ⟨ghdr, gv, gcv, gt, gcvV, hgtLe, hgne, hgev, hgtg, hgvne, hgvev, hgcH, hgc0, hgvc0, hgcval,
    hg0, hg1, _, _, _, _⟩ := rp_cinfo_pin_cases hRo hBad hgci
  obtain ⟨ehdr, ev, ecv, et, ecvV, hetLe, hene, heev, hetg, hevne, hevev, hecH, hec0, hevc0, hecval,
    he0, he1, _, _, _, _⟩ := rp_cinfo_pin_cases hRo hBad heci
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws ⋆ R)) m := rp_pin_ok hm
  have hRet0 : ∀ ws' m', ws'.length = ws.length →
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pp cp ms ws' ⋆ R) m' → Q (0#32, ()) m' :=
    fun ws' m' hl hm' => hQ 0#32 ws' m' hl (Or.inl rfl) hm'
  have hQ0 : Q (0#32, ()) m := hQ 0#32 ws m rfl (Or.inl rfl) hm
  have hCallCv : wp Γ Q X
      (.call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var gv, Arg.imm 0, ())
        fun r0 =>
      .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var ev, Arg.imm 0, ())
        fun r1 =>
      .call (as := [i64, i64, i64]) (bs := [i32]) "lk_ro_check_cval"
        (Arg.var r0.1, Arg.var r1.1, Arg.var wlPtr, ()) fun r2 =>
        .ret (Arg.var r2.1, ())) m := by
    refine wp_call_ro_ctor_get hGet (by simpa using hgvc0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hevc0) hmOk ?_
    apply wp_call_of_spec; apply hCval
    exact ⟨H, mOk, mBad, gcvV, ecvV, pp, cp, ms, ws, R, hRo, hBad, hgcval, hecval,
      hwl0, hwsL, hcap16, hm, hQ⟩
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hgne, hgev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hgne hgev hgcH hmOk ?_; rw [hgtg]
  refine wp_call_ro_obj_tag_ptr hTag hene heev hecH hmOk ?_; rw [hetg]
  refine wp_call_ro_ctor_get hGet (by simpa using hgc0) hmOk ?_
  refine wp_call_ro_ctor_get hGet (by simpa using hec0) hmOk ?_
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hgvne, hgvev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hevne, hevev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  rcases hpk with rfl | rfl
  · refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_join_group (fun (gOk, ()) mG => mG = m ∧ (gOk = 0#32 ∨ gOk = 1#32))
      (fun _ (gOk, ()) mG ⟨hmG, hgOk⟩ => ?_) (fun _ hJg => ?_)
    · subst mG
      refine wp_join_group (fun (eOk, ()) mE => mE = m ∧ (eOk = 0#32 ∨ eOk = 1#32))
        (fun _ (eOk, ()) mE ⟨hmE, heOk⟩ => ?_) (fun _ hJe => ?_)
      · subst mE
        rcases hgOk with rfl | rfl
        · exact wp_cmp_eq_jnz (fun _ => hQ0) (fun h => absurd rfl h)
        rcases heOk with rfl | rfl
        · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          exact wp_cmp_eq_jnz (fun _ => hQ0) (fun h => absurd rfl h)
        refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
        refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
        exact hCallCv
      · have hetC : et = 2 ∨ et = 0 ∨ (et ≠ 2 ∧ et ≠ 0) := by omega
        rcases hetC with rfl | rfl | ⟨he2, he0'⟩
        · exact wp_cmp_eq_jnz (fun _ => hJe (1#32, ()) m ⟨rfl, Or.inr rfl⟩) (fun h => absurd rfl h)
        · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_join_group (fun (ok, ()) m' => m' = m ∧ (ok = 0#32 ∨ ok = 1#32))
            (fun _ p m' hp => hJe p m' hp) (fun _ hJe2 => ?_)
          refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
          obtain ⟨b, hb⟩ := he0 rfl
          rp_u8 hGet8 hmOk hb
          exact wp_cmp_eq_jnz (fun _ => hJe2 (1#32, ()) m ⟨rfl, Or.inr rfl⟩)
            (fun _ => hJe2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
        · refine rp_jnz_eq_imm_f (rp_bv32_ne_of_nat (by omega) (by decide) he2) ?_
          refine wp_join_group (fun (ok, ()) m' => m' = m ∧ (ok = 0#32 ∨ ok = 1#32))
            (fun _ p m' hp => hJe p m' hp) (fun _ hJe2 => ?_)
          exact rp_jnz_eq_imm_f (rp_bv32_ne_of_nat (by omega) (by decide) he0')
            (hJe2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
    · have hgtC : gt = 2 ∨ gt = 0 ∨ (gt ≠ 2 ∧ gt ≠ 0) := by omega
      rcases hgtC with rfl | rfl | ⟨hg2, hg0'⟩
      · exact wp_cmp_eq_jnz (fun _ => hJg (1#32, ()) m ⟨rfl, Or.inr rfl⟩) (fun h => absurd rfl h)
      · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
        refine wp_join_group (fun (ok, ()) m' => m' = m ∧ (ok = 0#32 ∨ ok = 1#32))
          (fun _ p m' hp => hJg p m' hp) (fun _ hJg2 => ?_)
        refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
        obtain ⟨b, hb⟩ := hg0 rfl
        rp_u8 hGet8 hmOk hb
        exact wp_cmp_eq_jnz (fun _ => hJg2 (1#32, ()) m ⟨rfl, Or.inr rfl⟩)
          (fun _ => hJg2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
      · refine rp_jnz_eq_imm_f (rp_bv32_ne_of_nat (by omega) (by decide) hg2) ?_
        refine wp_join_group (fun (ok, ()) m' => m' = m ∧ (ok = 0#32 ∨ ok = 1#32))
          (fun _ p m' hp => hJg p m' hp) (fun _ hJg2 => ?_)
        exact rp_jnz_eq_imm_f (rp_bv32_ne_of_nat (by omega) (by decide) hg0')
          (hJg2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
  · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun hteqBv => ?_)
    have hteq : gt = et := by
      have := congrArg BitVec.toNat hteqBv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hteq
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun hgt1Bv => ?_)
    have hgt1 : gt = 1 := by
      have := congrArg BitVec.toNat hgt1Bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hgt1
    obtain ⟨gvp, ghp, gap, gb, gve, gaL, hgb, hgv1, hgv2, hgv3, hgvE, hgaL, hgh⟩ := hg1 rfl
    obtain ⟨evp, ehp, eap, eb, eve, eaL, heb, hev1, hev2, hev3, hevE, heaL, heh⟩ := he1 rfl
    rp_u8 hGet8 hmOk hgb
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk heb
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (by simpa using hgvc0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hevc0) hmOk ?_
    apply wp_call_of_spec; apply hCval
    refine ⟨H, mOk, mBad, gcvV, ecvV, pp, cp, ms, ws, R, hRo, hBad, hgcval, hecval,
      hwl0, hwsL, hcap16, hm, fun _ ws1 m1 hws1 _ hm1 => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    have hmOk1 : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws1 ⋆ R)) m1 := rp_pin_ok hm1
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hgv1)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hev1)) hmOk1 ?_
    apply wp_call_of_spec; apply hEeq
    refine ⟨H, mOk, mBad, pp, cp, ms, ws1, R, ⟨hRo, hBad, gve, hgvE⟩, ⟨hRo, hBad, eve, hevE⟩,
      hwl0, by omega, hcap16, hm1, fun _ ws2 m2 hws2 _ hm2 => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws2 m2 (by omega) hm2) (fun _ => ?_)
    have hmOk2 : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws2 ⋆ R)) m2 := rp_pin_ok hm2
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hgv2)) hmOk2 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hev2)) hmOk2 ?_
    refine wp_join_group (fun () mH => mH = m2) (fun _ () mH hmH => ?_) (fun _ hJh => ?_)
    · subst mH
      refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hgv3))
        hmOk2 ?_
      refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hev3))
        hmOk2 ?_
      apply wp_call_of_spec; apply hLNeq
      exact ⟨H, mOk, mBad, gaL, eaL, worklistMem wlPtr pp cp ms ws2 ⋆ R, hRo, hBad, hgaL, heaL,
        rp_pin_h4 hm2, fun r hr => hQ r ws2 m2 (by omega) hr hm2⟩
    · refine rp_jnz_ne_vv64 (fun _ => ?_) (fun _ => hJh () m2 rfl)
      have hm2Fail : Q (0#32, ()) m2 := hRet0 ws2 m2 (by omega) hm2
      rcases hgh with (rfl | rfl) | ⟨ghh, gb0, gb1, gb2, gb3, ghne, ghev, ghtg, ghcH, hc0, hc1, hc2,
        hc3⟩
      · apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
        exact wp_cmp_eq_jnz (fun _ => hm2Fail) (fun h => absurd rfl h)
      · apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
        exact wp_cmp_eq_jnz (fun _ => hm2Fail) (fun h => absurd rfl h)
      · apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr ghne, ghev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
        rcases heh with (rfl | rfl) | ⟨ehh, eb0, eb1, eb2, eb3, ehne, ehev, ehtg, ehcH, ec0, ec1,
          ec2, ec3⟩
        · apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
          exact wp_cmp_eq_jnz (fun _ => hm2Fail) (fun h => absurd rfl h)
        · apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
          exact wp_cmp_eq_jnz (fun _ => hm2Fail) (fun h => absurd rfl h)
        · apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr ehne, ehev, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_obj_tag_ptr hTag ghne ghev ghcH hmOk2 ?_; rw [ghtg]
          refine rp_jnz_ne_imm (fun h => absurd rfl h) (fun _ => ?_)
          refine wp_call_ro_obj_tag_ptr hTag ehne ehev ehcH hmOk2 ?_; rw [ehtg]
          refine rp_jnz_ne_imm (fun h => absurd rfl h) (fun _ => ?_)
          rp_u8 hGet8 hmOk2 (by simpa using hc0 : RoCell8 mOk (ghp + 8#64 + 0#64) gb0)
          rp_u8 hGet8 hmOk2 (by simpa using ec0 : RoCell8 mOk (ehp + 8#64 + 0#64) eb0)
          refine rp_jnz_ne_vv (fun _ => hm2Fail) (fun _ => ?_)
          rp_u8 hGet8 hmOk2 hc1
          rp_u8 hGet8 hmOk2 ec1
          refine rp_jnz_ne_vv (fun _ => hm2Fail) (fun _ => ?_)
          rp_u8 hGet8 hmOk2 hc2
          rp_u8 hGet8 hmOk2 ec2
          refine rp_jnz_ne_vv (fun _ => hm2Fail) (fun _ => ?_)
          rp_u8 hGet8 hmOk2 hc3
          rp_u8 hGet8 hmOk2 ec3
          exact rp_jnz_ne_vv (fun _ => hm2Fail) (fun _ => hJh () m2 rfl)

private theorem rp_check_pin_entry_pk23 (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hLNeq : Γ.Has "lk_ro_list_name_eq" rpListNameEqSafeSpec)
    (hCval : Γ.Has "lk_ro_check_cval" rpCheckCvalSafeSpec)
    {gotCi expCi wlPtr : BitVec 64} {pinKind : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpk : pinKind = 2#32 ∨ pinKind = 3#32)
    (hspec : lkRoCheckPinEntrySafeSpec (gotCi, expCi, pinKind, wlPtr, ()) m Q X) :
    Func.wp Γ lk_ro_check_pin_entry.body (gotCi, expCi, pinKind, wlPtr, ()) m Q X := by
  dsimp [lk_ro_check_pin_entry]
  rcases hspec with
    ⟨H, mOk, mBad, gci, eci, pp, cp, ms, ws, R, hRo, hBad, hgci, heci, hwl0, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_check_pin_entry_body; dsimp only
  obtain ⟨ghdr, gv, gcv, gt, gcvV, hgtLe, hgne, hgev, hgtg, hgvne, hgvev, hgcH, hgc0, hgvc0, hgcval,
    _, _, _, hg5, hg6, _⟩ := rp_cinfo_pin_cases hRo hBad hgci
  obtain ⟨ehdr, ev, ecv, et, ecvV, hetLe, hene, heev, hetg, hevne, hevev, hecH, hec0, hevc0, hecval,
    _, _, _, he5, he6, _⟩ := rp_cinfo_pin_cases hRo hBad heci
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws ⋆ R)) m := rp_pin_ok hm
  have hRet0 : ∀ ws' m', ws'.length = ws.length →
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pp cp ms ws' ⋆ R) m' → Q (0#32, ()) m' :=
    fun ws' m' hl hm' => hQ 0#32 ws' m' hl (Or.inl rfl) hm'
  have hQ0 : Q (0#32, ()) m := hQ 0#32 ws m rfl (Or.inl rfl) hm
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hgne, hgev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hgne hgev hgcH hmOk ?_; rw [hgtg]
  refine wp_call_ro_obj_tag_ptr hTag hene heev hecH hmOk ?_; rw [hetg]
  refine wp_call_ro_ctor_get hGet (by simpa using hgc0) hmOk ?_
  refine wp_call_ro_ctor_get hGet (by simpa using hec0) hmOk ?_
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hgvne, hgvev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hevne, hevev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  have hpk0 : pinKind ≠ 0#32 := by rcases hpk with rfl | rfl <;> decide
  have hpk1 : pinKind ≠ 1#32 := by rcases hpk with rfl | rfl <;> decide
  refine rp_jnz_eq_imm_f hpk0 ?_
  refine rp_jnz_ne_vv (fun _ => hQ0) (fun hteqBv => ?_)
  have hteq : gt = et := by
    have := congrArg BitVec.toNat hteqBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this; exact this
  subst hteq
  refine rp_jnz_eq_imm_f hpk1 ?_
  rcases hpk with rfl | rfl
  · refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun hgt5Bv => ?_)
    have hgt5 : gt = 5 := by
      have := congrArg BitVec.toNat hgt5Bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hgt5
    obtain ⟨gn1, gn2, gl1, gl2, gn3, gb0, gb1, gb2, gb3, gb4, gb5, gb6, gls1, gls2,
      hgb0, hgb1, hgb2, hgb3, hgb4, hgb5, hgb6, hgn1c, hgn2c, hgl1c, hgl2c, hgn3c,
      hgn1, hgn2, hgn3, hgl1, hgl2⟩ := hg5 rfl
    obtain ⟨en1, en2, el1, el2, en3, eb0, eb1, eb2, eb3, eb4, eb5, eb6, els1, els2,
      heb0, heb1, heb2, heb3, heb4, heb5, heb6, hen1c, hen2c, hel1c, hel2c, hen3c,
      hen1, hen2, hen3, hel1, hel2⟩ := he5 rfl
    rp_u8 hGet8 hmOk hgb1
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk heb1
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb0
    rp_u8 hGet8 hmOk heb0
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb2
    rp_u8 hGet8 hmOk heb2
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb3
    rp_u8 hGet8 hmOk heb3
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb4
    rp_u8 hGet8 hmOk heb4
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb5
    rp_u8 hGet8 hmOk heb5
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb6
    rp_u8 hGet8 hmOk heb6
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (by simpa using hgvc0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hevc0) hmOk ?_
    apply wp_call_of_spec; apply hCval
    refine ⟨H, mOk, mBad, gcvV, ecvV, pp, cp, ms, ws, R, hRo, hBad, hgcval, hecval,
      hwl0, hwsL, hcap16, hm, fun _ ws1 m1 hws1 _ hm1 => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    have hmOk1 : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws1 ⋆ R)) m1 := rp_pin_ok hm1
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn1c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen1c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn1, hen1, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn2c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen2c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn2, hen2, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn3c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen3c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn3, hen3, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgl1c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hel1c)) hmOk1 ?_
    apply wp_call_of_spec; apply hLNeq
    refine ⟨H, mOk, mBad, gls1, els1, worklistMem wlPtr pp cp ms ws1 ⋆ R, hRo, hBad, hgl1, hel1,
      rp_pin_h4 hm1, fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgl2c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hel2c)) hmOk1 ?_
    apply wp_call_of_spec; apply hLNeq
    exact ⟨H, mOk, mBad, gls2, els2, worklistMem wlPtr pp cp ms ws1 ⋆ R, hRo, hBad, hgl2, hel2,
      rp_pin_h4 hm1, fun r hr => hQ r ws1 m1 hws1 hr hm1⟩
  · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun hgt6Bv => ?_)
    have hgt6 : gt = 6 := by
      have := congrArg BitVec.toNat hgt6Bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hgt6
    obtain ⟨gin, gn1, gn2, gn3, gb, hgb, hgic, hgn1c, hgn2c, hgn3c, hgi, hgn1, hgn2, hgn3⟩ :=
      hg6 rfl
    obtain ⟨ein, en1, en2, en3, eb, heb, heic, hen1c, hen2c, hen3c, hei, hen1, hen2, hen3⟩ :=
      he6 rfl
    rp_u8 hGet8 hmOk hgb
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk heb
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (by simpa using hgvc0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hevc0) hmOk ?_
    apply wp_call_of_spec; apply hCval
    refine ⟨H, mOk, mBad, gcvV, ecvV, pp, cp, ms, ws, R, hRo, hBad, hgcval, hecval,
      hwl0, hwsL, hcap16, hm, fun _ ws1 m1 hws1 _ hm1 => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    have hmOk1 : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws1 ⋆ R)) m1 := rp_pin_ok hm1
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hgic)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using heic)) hmOk1 ?_
    apply wp_call_of_spec; apply hNeq
    refine ⟨H, mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgi, hei, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn1c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen1c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn1, hen1, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn2c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen2c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn2, hen2, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn3c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen3c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn3, hen3, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    exact wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1)
      (fun _ => hQ 1#32 ws1 m1 hws1 (Or.inr rfl) hm1)

private theorem rp_check_pin_entry_pk45 (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hLNeq : Γ.Has "lk_ro_list_name_eq" rpListNameEqSafeSpec)
    (hCval : Γ.Has "lk_ro_check_cval" rpCheckCvalSafeSpec)
    (hRules : Γ.Has "lk_ro_check_rec_rules" rpCheckRecRulesSafeSpec)
    {gotCi expCi wlPtr : BitVec 64} {pinKind : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpk0 : pinKind ≠ 0#32) (hpk1 : pinKind ≠ 1#32)
    (hpk2 : pinKind ≠ 2#32) (hpk3 : pinKind ≠ 3#32)
    (hspec : lkRoCheckPinEntrySafeSpec (gotCi, expCi, pinKind, wlPtr, ()) m Q X) :
    Func.wp Γ lk_ro_check_pin_entry.body (gotCi, expCi, pinKind, wlPtr, ()) m Q X := by
  dsimp [lk_ro_check_pin_entry]
  rcases hspec with
    ⟨H, mOk, mBad, gci, eci, pp, cp, ms, ws, R, hRo, hBad, hgci, heci, hwl0, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_check_pin_entry_body; dsimp only
  obtain ⟨ghdr, gv, gcv, gt, gcvV, hgtLe, hgne, hgev, hgtg, hgvne, hgvev, hgcH, hgc0, hgvc0, hgcval,
    _, _, hg4, _, _, hg7⟩ := rp_cinfo_pin_cases hRo hBad hgci
  obtain ⟨ehdr, ev, ecv, et, ecvV, hetLe, hene, heev, hetg, hevne, hevev, hecH, hec0, hevc0, hecval,
    _, _, he4, _, _, he7⟩ := rp_cinfo_pin_cases hRo hBad heci
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws ⋆ R)) m := rp_pin_ok hm
  have hRet0 : ∀ ws' m', ws'.length = ws.length →
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pp cp ms ws' ⋆ R) m' → Q (0#32, ()) m' :=
    fun ws' m' hl hm' => hQ 0#32 ws' m' hl (Or.inl rfl) hm'
  have hQ0 : Q (0#32, ()) m := hQ 0#32 ws m rfl (Or.inl rfl) hm
  have hCallCv : wp Γ Q X
      (.call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var gv, Arg.imm 0, ())
        fun r0 =>
      .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var ev, Arg.imm 0, ())
        fun r1 =>
      .call (as := [i64, i64, i64]) (bs := [i32]) "lk_ro_check_cval"
        (Arg.var r0.1, Arg.var r1.1, Arg.var wlPtr, ()) fun r2 =>
        .ret (Arg.var r2.1, ())) m := by
    refine wp_call_ro_ctor_get hGet (by simpa using hgvc0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hevc0) hmOk ?_
    apply wp_call_of_spec; apply hCval
    exact ⟨H, mOk, mBad, gcvV, ecvV, pp, cp, ms, ws, R, hRo, hBad, hgcval, hecval,
      hwl0, hwsL, hcap16, hm, hQ⟩
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hgne, hgev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hgne hgev hgcH hmOk ?_; rw [hgtg]
  refine wp_call_ro_obj_tag_ptr hTag hene heev hecH hmOk ?_; rw [hetg]
  refine wp_call_ro_ctor_get hGet (by simpa using hgc0) hmOk ?_
  refine wp_call_ro_ctor_get hGet (by simpa using hec0) hmOk ?_
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hgvne, hgvev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hevne, hevev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine rp_jnz_eq_imm_f hpk0 ?_
  refine rp_jnz_ne_vv (fun _ => hQ0) (fun hteqBv => ?_)
  have hteq : gt = et := by
    have := congrArg BitVec.toNat hteqBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this; exact this
  subst hteq
  refine rp_jnz_eq_imm_f hpk1 (rp_jnz_eq_imm_f hpk2 (rp_jnz_eq_imm_f hpk3 ?_))
  refine wp_cmp_eq_jnz (fun _ => ?_) (fun _ => ?_)
  · refine rp_jnz_ne_imm (fun _ => hQ0) (fun hgt7Bv => ?_)
    have hgt7 : gt = 7 := by
      have := congrArg BitVec.toNat hgt7Bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hgt7
    obtain ⟨gall, gn1, gn2, gn3, gn4, grs, gb0, gb1, gaL, grL, hgb0, hgb1,
      hgac, hgn1c, hgn2c, hgn3c, hgn4c, hgrc, hga, hgn1, hgn2, hgn3, hgn4, hgr⟩ := hg7 rfl
    obtain ⟨eall, en1, en2, en3, en4, ers, eb0, eb1, eaL, erL, heb0, heb1,
      heac, hen1c, hen2c, hen3c, hen4c, herc, hea, hen1, hen2, hen3, hen4, her⟩ := he7 rfl
    rp_u8 hGet8 hmOk hgb1
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk heb1
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun _ => ?_)
    rp_u8 hGet8 hmOk hgb0
    rp_u8 hGet8 hmOk heb0
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (by simpa using hgvc0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hevc0) hmOk ?_
    apply wp_call_of_spec; apply hCval
    refine ⟨H, mOk, mBad, gcvV, ecvV, pp, cp, ms, ws, R, hRo, hBad, hgcval, hecval,
      hwl0, hwsL, hcap16, hm, fun _ ws1 m1 hws1 _ hm1 => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    have hmOk1 : (Eq mOk ⋆ (Eq mBad ⋆ worklistMem wlPtr pp cp ms ws1 ⋆ R)) m1 := rp_pin_ok hm1
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hgac)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using heac)) hmOk1 ?_
    apply wp_call_of_spec; apply hLNeq
    refine ⟨H, mOk, mBad, gaL, eaL, worklistMem wlPtr pp cp ms ws1 ⋆ R, hRo, hBad, hga, hea,
      rp_pin_h4 hm1, fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn1c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen1c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn1, hen1, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn2c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen2c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn2, hen2, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn3c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen3c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn3, hen3, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hgn4c)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off
      (by simpa [BitVec.add_assoc] using hen4c)) hmOk1 ?_
    apply wp_call_of_spec; apply hNatEq
    refine Or.inr ⟨mOk, mBad, worklistMem wlPtr pp cp ms ws1 ⋆ R, hgn4, hen4, rp_pin_h4 hm1,
      fun _ _ => ?_⟩
    refine wp_cmp_eq_jnz (fun _ => hRet0 ws1 m1 hws1 hm1) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using hgrc)) hmOk1 ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off (by simpa [BitVec.add_assoc] using herc)) hmOk1 ?_
    apply wp_call_of_spec; apply hRules
    exact ⟨H, mOk, mBad, grL, erL, pp, cp, ms, ws1, R, hRo, hBad, hgr, her, hwl0, by omega,
      hcap16, hm1, fun r ws2 m2 hws2 hr hm2 => hQ r ws2 m2 (by omega) hr hm2⟩
  · refine wp_cmp_eq_jnz (fun _ => ?_) (fun _ => hQ0)
    refine rp_jnz_ne_imm (fun _ => hQ0) (fun hgt4Bv => ?_)
    have hgt4 : gt = 4 := by
      have := congrArg BitVec.toNat hgt4Bv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    subst hgt4; obtain ⟨gb, hgb⟩ := hg4 rfl; obtain ⟨eb, heb⟩ := he4 rfl
    rp_u8 hGet8 hmOk hgb
    rp_u8 hGet8 hmOk heb
    refine rp_jnz_ne_vv (fun _ => hQ0) (fun _ => ?_)
    exact ⟨fun _ => hQ0, fun _ => hCallCv⟩

private theorem rp_check_pin_entry_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hLNeq : Γ.Has "lk_ro_list_name_eq" rpListNameEqSafeSpec)
    (hEeq : Γ.Has "lk_ro_expr_eq" rpExprEqSafeSpec)
    (hCval : Γ.Has "lk_ro_check_cval" rpCheckCvalSafeSpec)
    (hRules : Γ.Has "lk_ro_check_rec_rules" rpCheckRecRulesSafeSpec) :
    ∀ xs m Q X, lkRoCheckPinEntrySafeSpec xs m Q X →
      Func.wp Γ lk_ro_check_pin_entry.body xs m Q X := by
  rintro ⟨gotCi, expCi, pinKind, wlPtr, ⟨⟩⟩ m Q X hspec
  by_cases h0 : pinKind = 0#32
  · exact rp_check_pin_entry_pk01 Γ hIsPtr hTag hGet hGet8 hLNeq hEeq hCval (Or.inl h0) hspec
  by_cases h1 : pinKind = 1#32
  · exact rp_check_pin_entry_pk01 Γ hIsPtr hTag hGet hGet8 hLNeq hEeq hCval (Or.inr h1) hspec
  by_cases h2 : pinKind = 2#32
  · exact rp_check_pin_entry_pk23 Γ hIsPtr hTag hGet hGet8 hNatEq hNeq hLNeq hCval (Or.inl h2) hspec
  by_cases h3 : pinKind = 3#32
  · exact rp_check_pin_entry_pk23 Γ hIsPtr hTag hGet hGet8 hNatEq hNeq hLNeq hCval (Or.inr h3) hspec
  exact rp_check_pin_entry_pk45 Γ hIsPtr hTag hGet hGet8 hNatEq hLNeq hCval hRules h0 h1 h2 h3 hspec

/-! ## 3. Canonical `sfCanonΓL1` Lift & Zero-`hEnvSub` `plug_verifyEnvPinned_noEnvCl` -/

private theorem rp_sub_filt {xs : List Fn} (p : Fn → Bool) {ys : List Fn}
    (h : xs.filter p = ys) : List.Sublist ys xs := h ▸ List.filter_sublist

private theorem rp_wpHook_sub_rtCoreEnv {fs : List Fn} (h : List.Sublist fs lkWpHookMod.fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact ((List.nil_sublist _).append h).trans (List.sublist_append_left _ _)

private theorem rp_cell64_det {p v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 p v1 ⋆ R1) m) (h2 : UpCell64 m p v2) : v1 = v2 := by
  obtain ⟨R1, hm1⟩ := h1; obtain ⟨R2, hm2⟩ := h2
  exact Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem rp_mem_union_l {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem rp_mem_union_r {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m2) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr h

private theorem rp_bytes_same_dom {a : BitVec 64} {bs1 bs2 : List UInt8} {m1 m2 : Mem 64}
    (hlen : bs1.length = bs2.length) (h1 : bytes a bs1 m1) (h2 : bytes a bs2 m2) :
    ∀ q, q ∈ m1 → q ∈ m2 := by
  intro q hq
  change bs1.At a = m1 at h1; change bs2.At a = m2 at h2; subst h1; subst h2
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs1 a q).mp hq
  exact (mem_At_iff bs2 a _).mpr ⟨i, hlen ▸ hi, rfl⟩

private theorem rp_qi_bit0_eq (qi : BitVec 32) (np : BitVec 64) :
    ((((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)) &&& 1#32) =
      (qi &&& 1#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i; by_cases hi0 : i = 0; · subst hi0; simp
  · simp [hi0]

private theorem rp_envEntries_to_slots : ∀ (base : BitVec 64) (es : List LkEnvEntryVal) (m :
    Mem 64),
    lkEnvEntriesMem base es m →
    lkEnvSlots base (es.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩) m
  | _, [], _, h => h
  | base, e :: tl, m, hm => by
    simp only [lkEnvEntriesMem, List.map_cons, lkEnvSlots, LkEnvEntryVal.atPtr,
      LkEnvSlot.atPtr] at hm ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, rp_envEntries_to_slots _ tl m2 h2⟩

private theorem rp_envFindSlot_some_occ :
    ∀ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (h : BitVec 64) (nm : LkName)
      (mask idx : BitVec 64) (fuel j : Nat),
      lkEnvFindSlot slots kns h nm mask idx fuel = some j →
      ∃ (hj : j < slots.length), ((slots[j]'hj).state &&& 3#64) = 1#64
  | _, _, _, _, _, _, 0, _, h => by simp [lkEnvFindSlot] at h
  | slots, kns, h, nm, mask, idx, fuel + 1, j, hf => by
    simp only [lkEnvFindSlot] at hf
    split at hf
    · cases hf
    · rename_i s hget
      split at hf
      · cases hf
      · split at hf
        · cases hf; rename_i hst
          obtain ⟨hlt, hseq⟩ := List.getElem?_eq_some_iff.mp hget
          exact ⟨hlt, hseq ▸ hst.1⟩
        · exact rp_envFindSlot_some_occ slots kns h nm mask ((idx + 1#64) &&& mask) fuel j hf

private theorem rp_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (univPinArrayMem pins pes ⋆ R) m) :
    lkSfPinEntriesAt pins 0 (pes.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
  have hAux : ∀ (idx : Nat) (xs : List PinEntryTuple) (Rx : Mem 64 → Prop) (mx : Mem 64),
      (univPinArrayMem (pins + BitVec.ofNat 64 (idx * 32)) xs ⋆ Rx) mx →
      lkSfPinEntriesAt pins idx (xs.map fun e => (e.1, e.2.1, e.2.2.1)) mx := by
    intro idx xs; induction xs generalizing idx with
    | nil => intro _ _ _; trivial
    | cons x tl ih =>
      intro Rx mx hmx
      simp only [univPinArrayMem, univPinEntryMem, List.map_cons, lkSfPinEntriesAt] at hmx ⊢
      have hOff : pins + BitVec.ofNat 64 (idx * 32) + 32#64 =
          pins + BitVec.ofNat 64 ((idx + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.add_comm]
      rw [hOff] at hmx
      refine ⟨⟨_, by framecalc using hmx⟩, ih (idx + 1) _ mx (by framecalc using hmx)⟩
  exact hAux 0 pes R m (by simpa using hm)

private theorem rp_pinEntriesAt_get {pins : BitVec 64} :
    ∀ {base i : Nat} {ps : List (BitVec 64 × BitVec 64 × BitVec 32)} {m : Mem 64},
      lkSfPinEntriesAt pins base ps m → (hi : i < ps.length) →
      ∃ Rp, (cell64 (pins + BitVec.ofNat 64 ((base + i) * 32)) (ps[i]'hi).1 ⋆
             cell64 (pins + BitVec.ofNat 64 ((base + i) * 32) + 8#64) (ps[i]'hi).2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 ((base + i) * 32) + 16#64) (ps[i]'hi).2.2 ⋆
             Rp) m
  | _, _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, 0, _ :: _, _, hm, _ => by
    simp only [lkSfPinEntriesAt, Nat.add_zero, List.getElem_cons_zero] at hm ⊢; exact hm.1
  | base, i + 1, _ :: tl, _, hm, hi => by
    simp only [lkSfPinEntriesAt, List.getElem_cons_succ] at hm ⊢
    have h := rp_pinEntriesAt_get hm.2 (Nat.lt_of_succ_lt_succ hi)
    rwa [show base + 1 + i = base + (i + 1) by omega] at h

private theorem rp_cell_frame_eq {t : Ty} {p : BitVec 64} {v1 v2 : Val t} {R : Mem 64 → Prop}
    {mOther m : Mem 64}
    (hDet : ∀ {mx}, cell (t := t) p v1 mx → cell (t := t) p v2 mx → v1 = v2)
    (h1 : (cell (t := t) p v1 ⋆ Eq mOther) m) (h2 : (cell (t := t) p v2 ⋆ R) m) :
    v1 = v2 ∧ R mOther := by
  obtain ⟨m1, mO, hu1, hd1, hc1, hO⟩ := sep_iff.mp h1; subst hO
  obtain ⟨m2, mR, hu2, hd2, hc2, hR⟩ := sep_iff.mp h2
  have hdom : ∀ k, k ∈ m1 ↔ k ∈ m2 := fun k =>
    ⟨fun h => rp_bytes_same_dom (by simp) hc1 hc2 k h,
     fun h => rp_bytes_same_dom (by simp) hc2 hc1 k h⟩
  have hnotBoth : ∀ {a b : Mem 64}, a.inter b = ∅ → ∀ {k}, k ∈ a → k ∈ b → False := by
    intro a b hd k ha hb
    have hm : k ∈ a.inter b := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha, hb⟩
    rw [hd] at hm; exact Std.ExtHashMap.not_mem_empty hm
  have hReq : mR = mOther := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ m1
    · have hk2 : k ∈ m2 := (hdom k).mp hk
      rw [Std.ExtHashMap.getElem?_eq_none (fun h => hnotBoth hd2 hk2 h),
        Std.ExtHashMap.getElem?_eq_none (fun h => hnotBoth hd1 hk h)]
    · have hk2 : k ∉ m2 := fun h => hk ((hdom k).mpr h)
      have h1k : m[k]? = mOther[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hk]; cases mOther[k]? <;> rfl
      have h2k : m[k]? = mR[k]? := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hk2]; cases mR[k]? <;> rfl
      exact h2k.symm.trans h1k
  have hCeq : m1 = m2 := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ m1
    · have hk2 : k ∈ m2 := (hdom k).mp hk
      have h1k : m[k]? = m1[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none (fun h => hnotBoth hd1 hk h)]; cases m1[k]? <;> rfl
      have h2k : m[k]? = m2[k]? := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none (fun h => hnotBoth hd2 hk2 h)]; cases m2[k]? <;> rfl
      exact h1k.symm.trans h2k
    · have hk2 : k ∉ m2 := fun h => hk ((hdom k).mpr h)
      rw [Std.ExtHashMap.getElem?_eq_none hk, Std.ExtHashMap.getElem?_eq_none hk2]
  exact ⟨hDet hc1 (hCeq ▸ hc2), hReq ▸ hR⟩

public section

/-- Pure relation recording that `mB` differs from `mA` at most in `envP`'s pins-cache fields
(`envP + 32` preserving bit `0` = `quotInit`, and `envP + 56` = `upGen`). -/
@[expose] def v2EnvCacheMut (envP : BitVec 64) (mA mB : Mem 64) : Prop :=
  ∀ {qi : BitVec 32} {upGen : BitVec 64} {R : Mem 64 → Prop},
    (cell (t := i32) (envP + 32#64) qi ⋆ cell64 (envP + 56#64) upGen ⋆ R) mA →
    ∃ qi' upGen', (qi' &&& 1#32) = (qi &&& 1#32) ∧
      (cell (t := i32) (envP + 32#64) qi' ⋆ cell64 (envP + 56#64) upGen' ⋆ R) mB

theorem v2EnvCacheMut_refl (envP : BitVec 64) (m : Mem 64) : v2EnvCacheMut envP m m :=
  fun h => ⟨_, _, rfl, h⟩

theorem v2EnvCacheMut_trans {envP : BitVec 64} {m1 m2 m3 : Mem 64}
    (h12 : v2EnvCacheMut envP m1 m2) (h23 : v2EnvCacheMut envP m2 m3) :
    v2EnvCacheMut envP m1 m3 := by
  intro qi upGen R h
  obtain ⟨qi1, up1, hb1, h1⟩ := h12 h
  obtain ⟨qi2, up2, hb2, h2⟩ := h23 h1
  exact ⟨qi2, up2, hb2.trans hb1, h2⟩

end

private theorem rp_envCov_split_cells {H : LkHeapMap} {R_env : BitVec 64 → Nat}
    {envP envVer : BitVec 64} {lkenv : LkEnv} {mEnv : Mem 64}
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv) :
    ∃ (es cap upGen : BitVec 64) (qi : BitVec 32) (slots : List LkEnvEntryVal)
      (Rem : Mem 64 → Prop),
      envP ≠ 0#64 ∧ slots.length = cap.toNat ∧
      (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
      (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
       cell64 (envP + 56#64) upGen ⋆ Rem) mEnv ∧
      (cap ≠ 0#64 → ∃ Rs, (lkEnvSlots es (slots.map fun e =>
        ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) mEnv) ∧
      (∀ fl' up' mEnv', (fl' &&& 1#32) = (qi &&& 1#32) →
        (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) fl' ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
         cell64 (envP + 56#64) up' ⋆ Rem) mEnv' →
        lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' ∧ (∀ q, q ∈ mEnv → q ∈ mEnv') ∧
        v2EnvCacheMut envP mEnv mEnv') := by
  obtain ⟨⟨henvNe, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hlen, hcapNe, hOcc, hCompl, hmE⟩, hUpVer, hCapPow⟩ := hmEnv
  have hveq : ver = envVer := rp_cell64_det ⟨_, by fperm hmE⟩ hUpVer; subst ver
  obtain ⟨mFixed, mRem, huR, hdR, hmFix, hmRem⟩ := sep_iff.mp
    (by unfold lkEnvStructMem at hmE; fperm hmE :
      ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) upGen) ⋆
       (cell64 (envP + 16#64) len ⋆ cell64 (envP + 24#64) tomb ⋆
        cell (t := i32) (envP + 36#64) tl ⋆
        (if cap = 0#64 then emp else lkEnvEntriesMem es slots))) mEnv)
  have hCapCell : ∃ Rc, (cell64 (envP + 8#64) cap ⋆ Rc) mEnv :=
    ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩
  obtain ⟨RcCap, hmCap⟩ := hCapCell
  refine ⟨es, cap, upGen, qi, slots, Eq mRem, henvNe, hlen,
    fun hcap0 => ⟨hcapNe hcap0, hCapPow cap RcCap hmCap hcap0⟩,
    fun ent hent hst => let ⟨_, _, nm, ci, h1, h2, h3, _, _⟩ := hOcc ent hent hst; ⟨nm, ci, h1, h2,
      h3⟩,
    (by have h0 := sep_iff.mpr ⟨mFixed, mRem, huR, hdR, hmFix, rfl⟩; fperm h0),
    fun hcap0 => by
      rw [ite_eq_right hcap0] at hmE
      have h1 := sep_mono (P := lkEnvEntriesMem es slots)
        (fun _ hx => rp_envEntries_to_slots es slots _ hx) (by fperm hmE)
      exact ⟨_, by fperm h1⟩,
    fun fl' up' mEnv' hbit0 hmE' => ?_⟩
  obtain ⟨mFix', mRem', huR', hdR', hmFix', hEqR⟩ := sep_iff.mp
    (by fperm hmE' : ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
      cell (t := i32) (envP + 32#64) fl' ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) up') ⋆ Eq mRem) mEnv')
  subst hEqR
  have hmE'' : (lkEnvStructMem envP es cap len tomb fl' tl ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) up' ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem es slots)) mEnv' := by
    have h0 := sep_iff.mpr ⟨mFix', mRem, huR', hdR', hmFix', hmRem⟩
    unfold lkEnvStructMem; fperm h0
  have hCov' : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' := by
    refine ⟨⟨henvNe, es, cap, len, tomb, envVer, up', fl', tl, slots,
      by rw [hbit0]; exact hqi, htl, hlen, hcapNe, hOcc, hCompl, hmE''⟩,
      ⟨_, by fperm hmE''⟩, fun c Rc hRc hc0 => ?_⟩
    have hcEq : c = cap := rp_cell64_det ⟨Rc, hRc⟩
      ⟨_, by unfold lkEnvStructMem at hmE''; fperm hmE''⟩
    subst hcEq
    exact hCapPow c RcCap hmCap hc0
  have hDom64 : ∀ {p v1 v2 : BitVec 64} {m1 m2 : Mem 64},
      cell64 p v1 m1 → cell64 p v2 m2 → ∀ q, q ∈ m1 → q ∈ m2 :=
    fun h1 h2 => rp_bytes_same_dom (by simp [Int.toBytes_length]) h1 h2
  have hDom32 : ∀ {p : BitVec 64} {v1 v2 : BitVec 32} {m1 m2 : Mem 64},
      cell (t := i32) p v1 m1 → cell (t := i32) p v2 m2 → ∀ q, q ∈ m1 → q ∈ m2 :=
    fun h1 h2 => rp_bytes_same_dom (by simp [Int.toBytes_length]) h1 h2
  have hDom6 : ∀ {p1 p2 p3 p4 p5 p6 : BitVec 64} {v1 v2 v4 v5 v6 v6' : BitVec 64}
      {v3 v3' : BitVec 32} {mA mB : Mem 64},
      (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3 ⋆ cell64 p4 v4 ⋆
        cell64 p5 v5 ⋆ cell64 p6 v6) mA →
      (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3' ⋆ cell64 p4 v4 ⋆
        cell64 p5 v5 ⋆ cell64 p6 v6') mB → ∀ q, q ∈ mA → q ∈ mB := by
    intro p1 p2 p3 p4 p5 p6 v1 v2 v4 v5 v6 v6' v3 v3' mA mB hA hB q hq
    obtain ⟨a1, a6, huA6, _, hA5, ha6⟩ := sep_iff.mp hA
    obtain ⟨b1, b6, huB6, _, hB5, hb6⟩ := sep_iff.mp hB
    obtain ⟨a2, a5, huA5, _, hA4, ha5⟩ := sep_iff.mp hA5
    obtain ⟨b2, b5, huB5, _, hB4, hb5⟩ := sep_iff.mp hB5
    obtain ⟨a3, a4, huA4, _, hA3, ha4⟩ := sep_iff.mp hA4
    obtain ⟨b3, b4, huB4, _, hB3, hb4⟩ := sep_iff.mp hB4
    obtain ⟨a4x, a3x, huA3, _, hA2, ha3⟩ := sep_iff.mp hA3
    obtain ⟨b4x, b3x, huB3, _, hB2, hb3⟩ := sep_iff.mp hB3
    obtain ⟨a1x, a2x, huA2, _, ha1, ha2⟩ := sep_iff.mp hA2
    obtain ⟨b1x, b2x, huB2, _, hb1, hb2⟩ := sep_iff.mp hB2
    have hMemOr : ∀ {x y z : Mem 64}, x.union y = z → q ∈ z → q ∈ x ∨ q ∈ y := fun hu hz => by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hz; exact hz
    rcases hMemOr huA6 hq with h5 | h6
    · refine rp_mem_union_l huB6 ?_
      rcases hMemOr huA5 h5 with h4 | h5'
      · refine rp_mem_union_l huB5 ?_
        rcases hMemOr huA4 h4 with h3 | h4'
        · refine rp_mem_union_l huB4 ?_
          rcases hMemOr huA3 h3 with h2 | h3'
          · refine rp_mem_union_l huB3 ?_
            rcases hMemOr huA2 h2 with h1 | h2'
            · exact rp_mem_union_l huB2 (hDom64 ha1 hb1 q h1)
            · exact rp_mem_union_r huB2 (hDom64 ha2 hb2 q h2')
          · exact rp_mem_union_r huB3 (hDom32 ha3 hb3 q h3')
        · exact rp_mem_union_r huB4 (hDom64 ha4 hb4 q h4')
      · exact rp_mem_union_r huB5 (hDom64 ha5 hb5 q h5')
    · exact rp_mem_union_r huB6 (hDom64 ha6 hb6 q h6)
  refine ⟨hCov', (fun q hq => by
    rw [← huR, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hq
    rcases hq with h1 | h2
    · exact rp_mem_union_l huR' (hDom6 hmFix hmFix' q h1)
    · exact rp_mem_union_r huR' h2), ?_⟩
  intro qi0 up0 R0 hm0
  have hmOrig : (cell (t := i32) (envP + 32#64) qi ⋆ (cell64 (envP + 56#64) upGen ⋆
      (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell64 (envP + 40#64) envVer ⋆
       cell64 (envP + 48#64) 0#64 ⋆ Eq mRem))) mEnv := by
    have h0 := sep_iff.mpr ⟨mFixed, mRem, huR, hdR, hmFix, rfl⟩; fperm h0
  have hmNew : (cell (t := i32) (envP + 32#64) fl' ⋆ (cell64 (envP + 56#64) up' ⋆
      (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell64 (envP + 40#64) envVer ⋆
       cell64 (envP + 48#64) 0#64 ⋆ Eq mRem))) mEnv' := by
    have h0 := sep_iff.mpr ⟨mFix', mRem, huR', hdR', hmFix', rfl⟩; fperm h0
  obtain ⟨mQ, m1, hu1, hd1, hQ, h1⟩ := sep_iff.mp hmOrig
  obtain ⟨mU, mBase, hu2, hd2, hU, hBase⟩ := sep_iff.mp h1
  have hDet32 : ∀ {mx : Mem 64},
      cell (t := i32) (envP + 32#64) qi mx → cell (t := i32) (envP + 32#64) qi0 mx → qi = qi0 := by
    intro mx ha hb
    have h1 := loadVal_cell (t := i32) (R := emp) (by decide) (by rw [sep_emp]; exact ha)
    have h2 := loadVal_cell (t := i32) (R := emp) (by decide) (by rw [sep_emp]; exact hb)
    exact Option.some.inj (h1.symm.trans h2)
  have hDet64 : ∀ {mx : Mem 64},
      cell (t := i64) (envP + 56#64) upGen mx → cell (t := i64) (envP + 56#64) up0 mx →
        upGen = up0 := by
    intro mx ha hb
    have h1 := loadVal_cell64 (R := emp) (by rw [sep_emp]; exact ha)
    have h2 := loadVal_cell64 (R := emp) (by rw [sep_emp]; exact hb)
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨eQ, hR1⟩ := rp_cell_frame_eq (t := i32) hDet32
    (sep_iff.mpr ⟨mQ, m1, hu1, hd1, hQ, rfl⟩)
    (by fperm hm0 : (cell (t := i32) (envP + 32#64) qi0 ⋆ (cell64 (envP + 56#64) up0 ⋆ R0)) mEnv)
  obtain ⟨eU, hR2⟩ := rp_cell_frame_eq (t := i64) hDet64
    (sep_iff.mpr ⟨mU, mBase, hu2, hd2, hU, rfl⟩) hR1
  subst eQ; subst eU
  obtain ⟨mQ', m1', hu1', hd1', hQ', h1'⟩ := sep_iff.mp hmNew
  obtain ⟨mU', mBase', hu2', hd2', hU', hBase'⟩ := sep_iff.mp h1'
  have hBeq : mBase' = mBase := by
    obtain ⟨f1, k1, hu1, _, hf1, hk1⟩ := sep_iff.mp hBase'
    obtain ⟨f2, k2, hu2, _, hf2, hk2⟩ := sep_iff.mp hBase
    obtain ⟨d1, g1, huc1, _, hd1, hg1⟩ := sep_iff.mp hf1
    obtain ⟨d2, g2, huc2, _, hd2, hg2⟩ := sep_iff.mp hf2
    obtain ⟨b1, e1, hue1, _, hb1, he1⟩ := sep_iff.mp hd1
    obtain ⟨b2, e2, hue2, _, hb2, he2⟩ := sep_iff.mp hd2
    obtain ⟨a1, c1, hug1, _, ha1, hc1⟩ := sep_iff.mp hb1
    obtain ⟨a2, c2, hug2, _, ha2, hc2⟩ := sep_iff.mp hb2
    rw [← hu1, ← hu2, ← huc1, ← huc2, ← hue1, ← hue2, ← hug1, ← hug2,
      ha1.symm.trans ha2, hc1.symm.trans hc2, he1.symm.trans he2, hg1.symm.trans hg2,
      hk1.symm.trans hk2]
  exact ⟨fl', up', hbit0, by
    have hOut0 : (cell (t := i32) (envP + 32#64) fl' ⋆ (cell64 (envP + 56#64) up' ⋆ R0)) mEnv' :=
      sep_iff.mpr ⟨mQ', m1', hu1', hd1', hQ',
        sep_iff.mpr ⟨mU', mBase', hu2', hd2', hU', hBeq ▸ hR2⟩⟩
    fperm hOut0⟩

public section

/-- Lift zero-`hEnvSub` `lk_sf_verify_env_pinned` (`lkSfVerifyEnvPinnedSafeSpec`)
into `sfCanonΓL1`. -/
theorem sfCanonΓL1_has_verify_env_pinned_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedSafeSpec := by
  obtain ⟨hIsPtr, hTag, hGet, hGet8, hNatEq, hNeq, hLNeq, hEeq⟩ :=
    sfCanonΓL1_has_ro_pin_base_safe ro hnd
  have hCval : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_check_cval" rpCheckCvalSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_ctor_get, lk_ro_name_eq,
      lk_ro_list_name_eq, lk_ro_expr_eq]) (f := lk_ro_check_cval)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_list_name_eq" ||
        f.name == "lk_ro_expr_eq" || f.name == "lk_ro_check_cval") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_check_cval_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_check_cval_safe_wp _ hIsPtr hGet hNeq hLNeq hEeq xs m Q _ hs)
  have hRules : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_check_rec_rules" rpCheckRecRulesSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_nat_eq, lk_ro_name_eq, lk_ro_expr_eq]) (f := lk_ro_check_rec_rules)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_nat_eq" ||
        f.name == "lk_ro_name_eq" || f.name == "lk_ro_expr_eq" ||
        f.name == "lk_ro_check_rec_rules") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_check_rec_rules_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_check_rec_rules_safe_wp _ hIsPtr hTag hGet hNatEq hNeq hEeq xs m Q _ hs)
  have hPinE :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_check_pin_entry" lkRoCheckPinEntrySafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_ctor_get_u8, lk_ro_nat_eq, lk_ro_name_eq, lk_ro_list_name_eq, lk_ro_expr_eq,
      lk_ro_check_cval, lk_ro_check_rec_rules]) (f := lk_ro_check_pin_entry)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_ctor_get_u8" ||
        f.name == "lk_ro_nat_eq" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_list_name_eq" ||
        f.name == "lk_ro_expr_eq" || f.name == "lk_ro_check_cval" ||
        f.name == "lk_ro_check_rec_rules" || f.name == "lk_ro_check_pin_entry") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_check_pin_entry_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_check_pin_entry_safe_wp _ hIsPtr hTag hGet hGet8 hNatEq hNeq hLNeq hEeq
        hCval hRules xs m Q _ hs)
  have hSubPin : List.Sublist ([c0_mheap_malloc, c0_mheap_free, lk_sf_env_find_local,
      lk_env_clean_valid, lk_env_pins_cache_hit, lk_env_pins_cache_set, lk_ro_check_pin_entry] ++
      [lk_sf_verify_env_pinned]) lkSfRtCoreEnv_fns :=
    rp_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
      f.name == "lk_sf_env_find_local" || f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_pins_cache_hit" || f.name == "lk_env_pins_cache_set" ||
      f.name == "lk_ro_check_pin_entry" || f.name == "lk_sf_verify_env_pinned") (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_sf_env_find_local, lk_env_clean_valid,
      lk_env_pins_cache_hit, lk_env_pins_cache_set, lk_ro_check_pin_entry])
    (f := lk_sf_verify_env_pinned) hSubPin (by t_kernel_rfl) lk_sf_verify_env_pinned_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_verify_env_pinned_wp _ lkEnvCleanValidSpec_mono
      lkEnvPinsCacheHitSpec_mono lkEnvPinsCacheSetSpec_mono c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 lkSfEnvFindLocalSpec_mono lkRoCheckPinEntrySafeSpec_mono
      (sfCanonΓL1_has_env_clean_valid_full ro hnd) (sfCanonΓL1_has_env_pins_cache_hit ro hnd)
      (sfCanonΓL1_has_env_pins_cache_set ro hnd) (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_sf_env_find_local ro hnd) hPinE
      xs m Q _ hs)

/-- **Zero-`hEnvSub` `lk_sf_verify_env_pinned` Discharge (`plug_verifyEnvPinned_noEnvCl`):**
identical to `plug_verifyEnvPinned_envCov` EXCEPT **ZERO `LkMpzAllocClosedOn`** and
**ZERO `hEnvSub` / `hPinsSub`**! -/
theorem plug_verifyEnvPinned_noEnvCl {M : Nat} {rt envP envVer pins np : BitVec 64}
    {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat} {A_tot : AllocMap}
    {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {H : LkHeapMap} {mEnv m : Mem 64} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel (H, AllocMap.empty) pes mvPins)
    (hAlg : LkAlgHeapInvLe M H R_tot)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (mEnv' m' : Mem 64),
      lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' →
      (∀ q, q ∈ mEnv → q ∈ mEnv') →
      v2EnvCacheMut envP mEnv mEnv' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedSafeSpec (rt, envP, pins, np, ()) Q m := by
  obtain ⟨es, cap, upGen, qi, slots, Rem, henv0, hlen, hCapOk, hOcc,
    hmFix, hmSlots, hRepEnv⟩ := rp_envCov_split_cells hmEnv
  have hmLiftEnv : ∀ {P : Mem 64 → Prop} {mX : Mem 64} {RX : Mem 64 → Prop},
      P mEnv → (Eq mEnv ⋆ RX) mX → (P ⋆ RX) mX := fun hP hmX =>
    sep_mono (P := Eq mEnv) (fun _ h => h ▸ hP) hmX
  have hmCells0 := hmLiftEnv hmFix (by fperm hm)
  dsimp only [lkSfVerifyEnvPinnedSafeSpec, lkSfVerifyEnvPinnedSpec, lkCps]
  rw [ite_eq_right (fun h => h.elim hrt0 henv0)]
  refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hpn : pins = 0#64 ∨ np = 0#64
  · rw [ite_eq_left hpn]; exact hOut 0#32 mEnv m hmEnv (fun _ h => h) (v2EnvCacheMut_refl _ _) hm
  rw [ite_eq_right hpn]; have ⟨hpins0, hnp0⟩ := not_or.mp hpn
  have hnpLe65 : (65535#64 : BitVec 64).ult np = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [show (65535#64 : BitVec 64).toNat = 65535 from rfl]; omega
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hAlg (by fperm hm)
  have hBackTZ : ∀ rgs' (RX : Mem 64 → Prop) m',
      (MultiHeapInv rt rgs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObjOk ⋆ Eq mObjBad ⋆ RX) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ RX) m' := fun rgs' RX m' hm' =>
    hRepackSp rgs' RX m' (by framecalc using hm')
  have hSlow : ∀ (pinKey : BitVec 64),
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec c0MheapFreeSpec
        lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec rt envP pins np pinKey m Q := by
    intro pinKey
    let RtKeep : Mem 64 → Prop :=
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆
      univPinArrayMem pins pes ⋆ F
    refine ⟨w.regs, w.live, RtKeep, by dsimp only [RtKeep]; framecalc using hmSp,
      fun raw m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', rawCap, _, hraw0, _, hcapGe, _, _, _, hfitRaw, hrawNone, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOut 0#32 mEnv m1 hmEnv (fun _ h => h) (v2EnvCacheMut_refl _ _)
        (by have h := hBackTZ w.regs (Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F) m1
              (by dsimp only [RtKeep] at hm1; framecalc using hm1); fperm h)
    dsimp only; rw [ite_eq_right hraw0]
    have h2072 : (2072#64 : BitVec 64).toNat = 2072 := rfl; rw [h2072] at hcapGe
    have hspCap := sf_region_split (a := raw) (n₁ := 2072) (n₂ := rawCap - 2072) (by omega)
      (by have heq : 2072 + (rawCap - 2072) = rawCap := Nat.add_sub_of_le hcapGe
          rw [heq]; fperm hm1 : (region raw (2072 + (rawCap - 2072)) ⋆ _) m1)
    have hsp24 := sf_region_split (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
      (by fperm hspCap : (region raw (24 + 2048) ⋆ _) m1)
    obtain ⟨wsHdr, hwsHL, hm1a⟩ := sf_region_split_u64s (m := m1) (base := raw) (n := 3)
      (by omega) (by fperm hsp24)
    rcases wsHdr with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hwsHL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1a
    refine ⟨w0, w1, w2, _, by unfold lkSfWorklistMem; framecalc using hm1a, fun m2 hm2 => ?_⟩
    obtain ⟨wsP, hwsPL, hm2p⟩ := sf_region_split_u64s (m := m2) (base := raw + 24#64) (n := 256)
      (by decide) (by fperm hm2 : (region (raw + 24#64) (256 * 8) ⋆ _) m2)
    have hm2w : (worklistMem raw (raw + 24#64) 128#64 65536#64 wsP ⋆
        MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
        region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) m2 := by
      unfold lkSfWorklistMem at hm2p; unfold worklistMem; dsimp only [RtKeep] at hm2p ⊢
      framecalc using hm2p
    let psTriples := pes.map fun e => (e.1, e.2.1, e.2.2.1)
    refine ⟨psTriples, by simp [psTriples, hpesLen], by omega, ?_⟩
    have hAfterLoop : ∀ (ok : BitVec 32) (ws' : List (BitVec 64)) (m3 : Mem 64),
        ws'.length = 256 →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 ws' ⋆
         MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
         region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) m3 →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
          if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps lkEnvPinsCacheSetSpec (envP, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
          else Q (ok, ()) m4) m3 := by
      intro ok ws' m3 hwsL' hm3
      unfold worklistMem at hm3
      have hreg24 := sf_array64_to_region (m := m3) (base := raw)
        (vs := [raw + 24#64, 128#64, 65536#64]) (by simp)
        (show (array64 raw [raw + 24#64, 128#64, 65536#64] ⋆ _) m3 by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm3)
      have hreg2048 := sf_array64_to_region (m := m3) (base := raw + 24#64) (vs := ws')
        (by omega) (show (array64 (raw + 24#64) ws' ⋆ _) m3 by framecalc using hreg24)
      rw [hwsL'] at hreg2048
      have hreg2072 := sf_region_merge (a := raw) (n₁ := 24) (n₂ := 2048) (by decide)
        (by fperm hreg2048)
      have hregFull := sf_region_merge (a := raw) (n₁ := 2072) (n₂ := rawCap - 2072) (m := m3)
        (by omega) (by fperm hreg2072)
      rw [Nat.add_sub_of_le hcapGe] at hregFull
      refine ⟨regs', w.live.insert raw rawCap, RtKeep, ?_⟩
      rw [ite_eq_right hraw0]
      refine ⟨rawCap, AllocMap.insert_self _ _ _,
        by dsimp only [RtKeep] at hregFull ⊢; framecalc using hregFull,
        fun regs'' m4 _ hm4 => ?_⟩
      have her : AllocMap.erase (w.live.insert raw rawCap) raw = w.live := by
        funext q; by_cases hq : q = raw
        · subst hq; simp [AllocMap.erase, hrawNone]
        · simp [AllocMap.erase, AllocMap.insert, hq]
      rw [her] at hm4
      have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
          univPinArrayMem pins pes ⋆ F) m4 := by
        have h := hBackTZ regs'' (Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F) m4
          (by dsimp only [RtKeep] at hm4; framecalc using hm4)
        fperm h
      dsimp only
      by_cases hset : ok ≠ 0#32 ∧ pinKey ≠ 0#64
      · rw [ite_eq_left hset]; dsimp only [lkEnvPinsCacheSetSpec, lkCps]; rw [ite_eq_right henv0]
        have hmCells4 := hmLiftEnv hmFix (by fperm hm4')
        refine ⟨0#64, _, by framecalc using hmCells4, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hset.2 h; exact hnp0 h
                             exact absurd h (by rw [hnpLe65]; decide))]
        refine ⟨qi, upGen, _, by framecalc using hmCells4, ?_⟩
        by_cases hcv0 : (qi &&& 0x100#32) = 0#32
        · rw [ite_eq_left hcv0]
          exact hOut ok mEnv m4 hmEnv (fun _ h => h) (v2EnvCacheMut_refl _ _) hm4'
        · rw [ite_eq_right hcv0]; intro m5 hm5
          let fl' := ((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)
          obtain ⟨mEnv', mR5, hu5, hd5, hmE5, hmR5⟩ := sep_iff.mp
            (by fperm hm5 : ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
              cell (t := i32) (envP + 32#64) fl' ⋆ cell64 (envP + 40#64) envVer ⋆
              cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) pinKey ⋆ Rem) ⋆ _) m5)
          obtain ⟨hCov', hDom', hMut'⟩ := hRepEnv fl' pinKey mEnv' (rp_qi_bit0_eq qi np) hmE5
          have hm5' : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
              univPinArrayMem pins pes ⋆ F) m5 := by
            have h := sep_iff.mpr ⟨mEnv', mR5, hu5, hd5, rfl, hmR5⟩; fperm h
          exact hOut ok mEnv' m5 hCov' hDom' hMut' hm5'
      · rw [ite_eq_right hset]
        exact hOut ok mEnv m4 hmEnv (fun _ h => h) (v2EnvCacheMut_refl _ _) hm4'
    have hfuel : ∀ (n idx : Nat), pes.length - idx ≤ n →
        ∀ wsCur mCur, idx ≤ pes.length → wsCur.length = 256 →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
         MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
         region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) mCur →
        lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySafeSpec envP pins raw idx
          (psTriples.drop idx) mCur (fun (ok, ()) m3 =>
            lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
              if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
                lkCps lkEnvPinsCacheSetSpec (envP, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
              else Q (ok, ()) m4) m3) := by
      intro n; induction n with
      | zero =>
        intro idx hidx wsCur mCur _ hwsL hmC
        rw [List.drop_eq_nil_of_le (by dsimp only [psTriples]; rw [List.length_map]; omega)]
        exact hAfterLoop 1#32 wsCur mCur hwsL hmC
      | succ k ih =>
        intro idx hidx wsCur mCur hle hwsL hmC
        by_cases hlt : idx < pes.length
        · have hltT : idx < psTriples.length := by simpa [psTriples] using hlt
          rw [List.drop_eq_getElem_cons hltT]
          have hpeAt := rp_pinEntriesAt_of_univPinArray
            (by dsimp only [RtKeep] at hmC; fperm hmC : (univPinArrayMem pins pes ⋆ _) mCur)
          obtain ⟨Rp, hmPin⟩ := rp_pinEntriesAt_get hpeAt hltT
          rw [Nat.zero_add] at hmPin
          have hElemEq : psTriples[idx]'hltT =
              ((pes[idx]'hlt).1, (pes[idx]'hlt).2.1, (pes[idx]'hlt).2.2.1) := by simp [psTriples]
          rw [hElemEq] at hmPin ⊢
          dsimp only [lkSfPinLoopSpec]
          refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
          have hpesEq : pes.length = mvPins.length := hPinsDen.1
          obtain ⟨hnmNe, _, _, _, hnmDen, hciExpDen, _⟩ := hPinsDen.2 idx hlt (by omega)
          dsimp only [lkSfEnvFindLocalSpec, lkCps]
          rw [ite_eq_right (fun h => h.elim henv0 hnmNe)]
          have hmCellsC := hmLiftEnv hmFix (by dsimp only [RtKeep] at hmC; fperm hmC)
          refine ⟨es, cap, _, by framecalc using hmCellsC, ?_⟩
          by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
          · rw [ite_eq_left hloc]
            obtain ⟨_, hpow, hcapLt⟩ := hCapOk hloc.1
            obtain ⟨Rs0, hmSl0⟩ := hmSlots hloc.1
            have hmSlM : ∃ Rs, (lkEnvSlots es (slots.map fun e =>
                ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) mCur := by
              have h1 := hmLiftEnv hmSl0 (by dsimp only [RtKeep] at hmC; fperm hmC)
              exact ⟨_, by fperm h1⟩
            obtain ⟨Rs, hmSl⟩ := hmSlM
            have hmObjC : (Eq mObjOk ⋆ Eq mObjBad ⋆
              (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
                MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
                region (raw + 2072#64) (rawCap - 2072) ⋆ lkRtMetaMem rt w.rm ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F)) mCur := by
              dsimp only [RtKeep] at hmC; framecalc using hmC
            let slotsS : List LkEnvSlot := slots.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩
            have hSlOcc : ∀ (j : Nat) (hj : j < slotsS.length),
                ((slotsS[j]'hj).state &&& 3#64) = 1#64 →
                ∃ (nm : LkName) (ci : LkConstInfo),
                  LiveNameIn H (slotsS[j]'hj).name nm ∧ (slotsS[j]'hj).hash = nm.hash ∧
                  LiveCInfoIn H (slotsS[j]'hj).cinfo ci := by
              intro j hj hst
              have hj' : j < slots.length := by simpa [slotsS] using hj
              have hst' : ((slots[j]'hj').state &&& 3#64) = 1#64 := by simpa [slotsS] using hst
              obtain ⟨nm, ci, hnm, hh, hci⟩ := hOcc (slots[j]'hj') (List.getElem_mem hj') hst'
              exact ⟨nm, ci, by simpa [slotsS] using hnm, by simpa [slotsS] using hh,
                by simpa [slotsS] using hci⟩
            let kns : Nat → Option LkName := fun j =>
              if hj : j < slotsS.length then
                if hst : ((slotsS[j]'hj).state &&& 3#64) = 1#64 then
                  some (hSlOcc j hj hst).choose
                else none
              else none
            have hMeta : LkEnvSlotsMeta mCur slotsS kns := fun j hj hst => by
              obtain ⟨_, hnm, _, _⟩ := (hSlOcc j hj hst).choose_spec
              have hup := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjC hnm
              exact ⟨_, by simp [kns, hj, hst], UpNameAt.ne_zero hup, hup⟩
            refine ⟨slotsS, kns, (mvPins[idx]'(by omega)).name, Rs, hpow, hcapLt,
              by simpa [slotsS] using hlen, hmSl,
              plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjC hnmDen.2, hMeta, ?_⟩
            cases hfs : lkEnvFindSlot slotsS kns (mvPins[idx]'(by omega)).name.hash
                (mvPins[idx]'(by omega)).name (cap - 1#64)
                ((mvPins[idx]'(by omega)).name.hash &&& (cap - 1#64)) cap.toNat with
            | none =>
              dsimp only; rw [ite_eq_left rfl]; exact hAfterLoop 0#32 wsCur mCur hwsL hmC
            | some j =>
              dsimp only
              obtain ⟨hjLt, hjSt⟩ := rp_envFindSlot_some_occ slotsS kns _ _ _ _ _ j hfs
              have hgetEq : slotsS[j]! = slotsS[j]'hjLt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
              rw [hgetEq]
              obtain ⟨_, gotCiVal, _, _, hGotCi⟩ := hSlOcc j hjLt hjSt
              have hGotNe0 : (slotsS[j]'hjLt).cinfo ≠ 0#64 := by
                cases gotCiVal with
                | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
                | inductInfo _ | ctorInfo _ | recInfo _ =>
                  rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
              rw [ite_eq_right hGotNe0]
              refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
              refine ⟨H, mObjOk, mObjBad, gotCiVal, (mvPins[idx]'(by omega)).expected,
                raw + 24#64, 128#64, 65536#64, wsCur, _, hRoOk, hBad, hGotCi, hciExpDen.2,
                hraw0, by rw [hwsL]; decide, by decide,
                by dsimp only [RtKeep] at hmC; framecalc using hmC,
                fun pok ws' m2 hwsL' _ hm2 => ?_⟩
              dsimp only
              by_cases hpok : pok = 0#32
              · rw [ite_eq_left hpok]
                exact hAfterLoop 0#32 ws' m2 (by omega)
                  (by dsimp only [RtKeep]; framecalc using hm2)
              · rw [ite_eq_right hpok]
                exact ih (idx + 1) (by omega) ws' m2 (by omega) (by omega)
                  (by dsimp only [RtKeep]; framecalc using hm2)
          · rw [ite_eq_right hloc]; rw [ite_eq_left rfl]
            exact hAfterLoop 0#32 wsCur mCur hwsL hmC
        · rw [List.drop_eq_nil_of_le (by dsimp only [psTriples]; rw [List.length_map]; omega)]
          exact hAfterLoop 1#32 wsCur mCur hwsL hmC
    exact hfuel pes.length 0 (by omega) wsP m2 (Nat.zero_le _) hwsPL hm2w
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨qi, _, by framecalc using hmCells0, ?_⟩
  by_cases hcv : (if (qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) ≠ 0#32 ∧
      np.ule 65535#64 = true
  · rw [ite_eq_left hcv]
    refine ⟨pes.map fun e => (e.1, e.2.1, e.2.2.1), by simp [hpesLen],
      rp_pinEntriesAt_of_univPinArray (by fperm hm), ?_⟩
    dsimp only [lkEnvPinsCacheHitSpec]; rw [ite_eq_right henv0]
    refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    have hpkNe : lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1)) ≠ 0#64 := by
      intro hz; unfold lkSfPinsDigest at hz
      have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) hz; simp at hb
    rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hpkNe h; exact hnp0 h
                         exact absurd h (by rw [hnpLe65]; decide))]
    refine ⟨qi, _, by framecalc using hmCells0, ?_⟩
    by_cases hfl : (qi &&& 0x100#32) = 0#32 ∨ (qi &&& 0x200#32) = 0#32
    · rw [ite_eq_left hfl]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hfl]
    by_cases hcnt : (qi >>> 16#32).zeroExtend 64 ≠ np
    · rw [ite_eq_left hcnt]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hcnt]
    refine ⟨upGen, _, by framecalc using hmCells0, ?_⟩
    by_cases hhit : upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))
    · rw [ite_eq_left hhit]; rw [ite_eq_left (by decide)]
      exact hOut 1#32 mEnv m hmEnv (fun _ h => h) (v2EnvCacheMut_refl _ _) hm
    · rw [ite_eq_right hhit]; rw [ite_eq_right (by decide)]; exact hSlow _
  · rw [ite_eq_right hcv]; exact hSlow 0#64

end

#assert_std3 v2EnvCacheMut
#assert_std3 v2EnvCacheMut_refl
#assert_std3 v2EnvCacheMut_trans
#assert_std3 lkRoCheckPinEntrySafeSpec
#assert_std3 v2EnvCacheMut
#assert_std3 v2EnvCacheMut_refl
#assert_std3 v2EnvCacheMut_trans
#assert_std3 lkRoCheckPinEntrySafeSpec_mono
#assert_std3 lkSfVerifyEnvPinnedSafeSpec
#assert_std3 lkSfVerifyEnvPinnedSafeSpec_mono
#assert_std3 sfCanonΓL1_has_verify_env_pinned_safe
#assert_std3 plug_verifyEnvPinned_noEnvCl

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoPin
