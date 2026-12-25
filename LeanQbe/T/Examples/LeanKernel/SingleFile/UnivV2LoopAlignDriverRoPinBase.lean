/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugBridge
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
# V2 Loop Invariant Alignment — Zero-`hEnvSub` `lk_sf_verify_env_pinned` Safe-Miss Discharge
(`SingleFile/UnivV2LoopAlignDriverRoPinBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Removes `LkMpzAllocClosedOn` / `hEnvSub` completely from `lk_sf_verify_env_pinned` so Mode-V Kissat
acceleration remains unconditionally memory-safe after `SimpleInductV2` adds arbitrary inductive,
ctor, and recursor constants to `env`:
1. Safe-miss total-safety WPs over `LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk` + `LkBadMpzRo H
mObjBad`
   (`LiveCInfoIn H`, ZERO `mpAlloc < 2^31` required!) for `lk_ro_list_name_eq`,
   `lk_ro_level_eq_buf`,
   `lk_ro_list_level_eq_buf`, `lk_ro_lit_eq`, `lk_ro_expr_leaf_eq`, `lk_ro_expr_eq`,
   `lk_ro_check_cval`, `lk_ro_check_rec_rules`, and `lk_ro_check_pin_entry`.
2. `lkSfVerifyEnvPinnedSafeSpec` (`_mono`) + `sfCanonΓL1_has_verify_env_pinned_safe` +
   `plug_verifyEnvPinned_noEnvCl`: complete compiled `lk_sf_verify_env_pinned` discharge over
   `LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov` with **ZERO `LkMpzAllocClosedOn`** and
   **ZERO `hEnvSub`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoPinBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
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
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVRootedCbSafeLifts
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugBridge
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
    throwError "SingleFile.UnivV2LoopAlignDriverRoPinBase leaked arch imports: {arch.toList}"

/-! ## 0. Shared `mObjOk`/`mObjBad` Ctor, Nat, List, Level, Lit, & Expr Helpers -/

private theorem rp_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private theorem rp_liveStr_good {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LiveStrIn (lkHeapGoodMpz H) p bs := by
  rcases h with ⟨hp0, hns, hlt, ⟨o, sz, ac, ul, ho, htg, hpy, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · exact ⟨hp0, hns, hlt,
      Or.inl ⟨o, sz, ac, ul, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hpy, hsz⟩⟩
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

private theorem rp_roBytes_to_cell64 {mObj : Mem 64} {p v : BitVec 64}
    (h : RoBytes mObj p (scalarToBytes i64 v)) : RoCell64 mObj p v := h

private theorem rp_roBytes_split_u64_u8 {mObj : Mem 64} {p v : BitVec 64} {b : UInt8}
    (h : RoBytes mObj p (scalarToBytes i64 v ++ [b])) :
    RoCell64 mObj p v ∧ RoCell8 mObj (p + 8#64) b.toBitVec := by
  rcases h with ⟨R, hm⟩
  have hL : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hsp := bytes_append_split p (scalarToBytes i64 v) [b] 8 hL (by simp [hL])
  change bytes p (scalarToBytes i64 v ++ [b]) = _ at hsp
  change (bytes p (scalarToBytes i64 v ++ [b]) ⋆ R) mObj at hm
  rw [hsp] at hm
  have hC : bytes p (scalarToBytes i64 v) = cell64 p v := rfl
  have hB : bytes (p + 8#64) [b] = cell (t := i8) (p + 8#64) b.toBitVec := by
    rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
    exact congrArg (bytes _) (toBytes_u8 b).symm
  rw [hC, hB] at hm
  exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩

private theorem rp_bv64_pair0 {stk sp : BitVec 64} (h : 16 * sp.toNat < 2 ^ 64) :
    stk + (sp <<< (1 : BitVec 64)) * 8#64 = stk + BitVec.ofNat 64 (8 * (2 * sp.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem rp_bv64_pair1 {stk sp : BitVec 64} (h : 16 * sp.toNat + 8 < 2 ^ 64) :
    stk + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64 =
      stk + BitVec.ofNat 64 (8 * (2 * sp.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega

/-! ## 1. Safe-Miss Total-Safety Specs (`list_name`, `level`, `lit`, `expr`, `cval`, `rec_rules`,
    `check_pin_entry`) -/

public section

@[expose] def rpListNameEqSafeSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (la lb : List LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      LiveLpsIn H a la ∧ LiveLpsIn H b lb ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

@[expose] def rpExprEqSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (a, b, wlPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (pairsPtr capPairs maxSteps : BitVec 64)
      (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad a ∧ PlugRoExpr H mOk mBad b ∧
      wlPtr ≠ 0#64 ∧ ws.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mOk ⋆ Eq mBad ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' → Q (r, ()) m'

end

private def rpLevelEqBufSafeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (a, b, stk, cap, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      (∃ ua, LiveLevelIn H a ua) ∧ (∃ ub, LiveLevelIn H b ub) ∧
      ws.length = 2 * cap.toNat ∧ 16 * cap.toNat < 2 ^ 64 ∧
      (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws' ⋆ R) m' → Q (r, ()) m'

private def rpListLevelEqBufSafeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (a, b, stk, cap, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      PlugRoLevelList H mOk a ∧ PlugRoLevelList H mOk b ∧
      ws.length = 2 * cap.toNat ∧ 16 * cap.toNat < 2 ^ 64 ∧
      (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws ⋆ R) m ∧
      ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws' ⋆ R) m' → Q (r, ()) m'

private def rpLitEqSafeSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (la lb : LkLiteral) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      la.Realizes H LkPersistMap.empty a ∧ lb.Realizes H LkPersistMap.empty b ∧
      (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rpExprLeafEqSafeSpec : Spec [i64, i64, i32, i64, i64, i64] [i32] :=
  fun (x, y, tx, lvlStk, lvlCap, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (ex ey : LkExpr) (wsL : List (BitVec 64))
      (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mOk ∧ LkBadMpzRo H mBad ∧
      LiveExprIn H x ex ∧ LiveExprIn H y ey ∧
      (∃ hx, RoCell64 mOk x hx ∧ hdrTag hx = tx) ∧
      (∃ hy, RoCell64 mOk y hy ∧ hdrTag hy = tx) ∧
      wsL.length = 2 * lvlCap.toNat ∧ 16 * lvlCap.toNat < 2 ^ 64 ∧
      (Eq mOk ⋆ Eq mBad ⋆ array64 lvlStk wsL ⋆ R) m ∧
      ∀ (r : BitVec 32) (wsL' : List (BitVec 64)) (m' : Mem 64),
        wsL'.length = wsL.length → (r = 0#32 ∨ r = 1#32) →
        (Eq mOk ⋆ Eq mBad ⋆ array64 lvlStk wsL' ⋆ R) m' → Q (r, ()) m'

/-! ## 2. Compiled C0 Safe-Miss WPs for `lk_ro_list_name_eq` .. `lk_ro_check_pin_entry` -/

private theorem rp_list_name_eq_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec) :
    ∀ xs m Q X, rpListNameEqSafeSpec xs m Q X → Func.wp Γ lk_ro_list_name_eq.body xs m Q X := by
  dsimp [lk_ro_list_name_eq]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, la0, lb0, R, hRo, hBad, ha0, hb0, hm, hQ⟩
  unfold Func.wp lk_ro_list_name_eq_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
    m' = m ∧ steps.toNat ≤ 256 ∧ (∃ la, LiveLpsIn H a la) ∧ (∃ lb, LiveLpsIn H b lb)
  refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
    (fun J hJ => hJ (a0, b0, 0#32, ()) m ⟨rfl, Nat.zero_le _, ⟨la0, ha0⟩, ⟨lb0, hb0⟩⟩)
    (fun J (a, b, steps, ()) m' ⟨hmEq, hstLe, ⟨la, hla⟩, ⟨lb, hlb⟩⟩ ih => ?_)
  subst hmEq
  by_cases hdone : 256 ≤ steps.toNat
  · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp [hdone]
    c0_hsteps; all_goals first | exact hQ0 | exact hQ1
  have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simp; omega
  have hst1 : (steps + 1#32).toNat = steps.toNat + 1 := by bv_omega
  by_cases hab : a = b
  · subst hab; c0_hsteps; exact hQ1
  cases la with
  | nil =>
    rw [LiveLpsIn, LkListRealizes] at hla; subst hla; c0_hsteps; exact hQ0
  | cons na la' =>
    cases lb with
    | nil =>
      rw [LiveLpsIn, LkListRealizes] at hlb; subst hlb; c0_hsteps; exact hQ0
    | cons nb lb' =>
      rcases hla with ⟨haP, taP, hctA, hna, hta⟩
      rcases hlb with ⟨hbP, tbP, hctB, hnb, htb⟩
      obtain ⟨hdra, hnea, heva, htga, _, hcHa, harra, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctA)
      obtain ⟨hdrb, hneb, hevb, htgb, _, hcHb, harrb, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctB)
      have haNe1 : a ≠ 1#64 := fun h => by rw [h] at heva; cases heva
      have hbNe1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      have hca0 := rp_roArr0 harra; have hca1 := rp_roArr1 harra
      have hcb0 := rp_roArr0 harrb; have hcb1 := rp_roArr1 harrb
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hnea heva hcHa hmOk ?_; rw [htga]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcHb hmOk ?_; rw [htgb]
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using hca0) hmOk ?_
      refine wp_call_ro_ctor_get hGet (by simpa using hcb0) hmOk ?_
      apply wp_call_of_spec; apply hNeq
      refine ⟨H, mOk, mBad, R, ⟨hRo, hBad, na, hna⟩, ⟨hRo, hBad, nb, hnb⟩, hm, fun r _ => ?_⟩
      c0_hsteps; · exact hQ0
      refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hca1)) hmOk ?_
      refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hcb1)) hmOk ?_
      c0_hsteps
      exact ih (taP, tbP, steps + 1#32, ()) m' (by dsimp only; omega)
        ⟨rfl, by omega, ⟨la', hta⟩, ⟨lb', htb⟩⟩

private theorem rp_wp_let {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ts : List Ty}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.let_ op k) m = Op.wp op (fun xs => wp Γ Q X (k xs) m) := rfl

private theorem rp_wp_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.jnz c t f) m = ((c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X f m)) :=
  rfl

private theorem rp_wp_ret {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : Tup (Arg Val) rs} {m : Mem 64} :
    wp Γ Q X (.ret vs) m = Q (vals vs) m := rfl

private theorem rp_wp_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {J : Cont ts} {vs : Tup (Arg Val) ts} {m : Mem 64} :
    wp Γ Q X (.jump J vs) m = J (vals vs) m := rfl

private theorem rp_wp_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m')
    (hentry : ∀ (J : Cont ts), (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join body (fun J => entry (J, ())) P hbody hentry

private theorem rp_wp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = true) (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t f) m :=
  ⟨fun _ => ht, fun hf => False.elim (by rw [hc] at hf; cases hf)⟩

private theorem rp_wp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = false) (hf : wp Γ Q X f m) : wp Γ Q X (.jnz c t f) m :=
  ⟨fun ht => False.elim (by rw [hc] at ht; cases ht), fun _ => hf⟩

local macro "rp_head" : tactic =>
  `(tactic| (try dsimp only; repeat (rw [rp_wp_let]; dsimp only [Op.wp, OpCode.wp, op2, vals,
    Arg.val, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool])))

local macro "rp_step" : tactic =>
  `(tactic| (rp_head; try simp only [rp_wp_let, rp_wp_jnz, rp_wp_ret, rp_wp_jump,
    ne_self_iff_false, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
    decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.not_true, Bool.not_false, beq_self_eq_true, bne_self_eq_false,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    false_implies, true_implies, forall_const, true_and, and_true]))

private theorem rp_push_pair {Γ : Env} {Q : Post [i32]} {X : XPost}
    {mOk mBad : Mem 64} {stk x y px py : BitVec 64} {idx : BitVec 32}
    {sp a0 : BitVec 64} {ws : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (ha0 : a0 = stk + BitVec.ofNat 64 (8 * (2 * sp.toNat)))
    (hcx : RoCell64 mOk (x + 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64))) px)
    (hcy : RoCell64 mOk (y + 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64))) py)
    (hsp : 2 * sp.toNat + 1 < ws.length) (hfit : 16 * sp.toNat + 8 < 2 ^ 64)
    (hm : (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws ⋆ F) m)
    (hk : ∀ m', (Eq mOk ⋆ Eq mBad ⋆ array64 stk ((ws.set (2 * sp.toNat) px).set (2 * sp.toNat + 1)
      py) ⋆ F) m' → wp Γ Q X (k (sp + 1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var x, Arg.imm idx, ())
      fun r0 =>
      .store (t := i64) (Arg.var r0.1) (Arg.var a0)
        (.let_ (op2 (OpCode.shl i64) (Arg.var sp) (Arg.imm 1)) fun s1 =>
        .let_ (op2 (OpCode.add i64) (Arg.var s1.1) (Arg.imm 1)) fun s1p =>
        .let_ (op2 (OpCode.mul i64) (Arg.var s1p.1) (Arg.imm 8)) fun o1 =>
        .let_ (op2 (OpCode.add i64) (Arg.var stk) (Arg.var o1.1)) fun a1 =>
        .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var y, Arg.imm idx, ())
          fun r1 =>
        .store (t := i64) (Arg.var r1.1) (Arg.var a1.1)
          (.let_ (op2 (OpCode.add i64) (Arg.var sp) (Arg.imm 1)) k))) m := by
  have hL1 := rp_bv64_pair1 (stk := stk) (sp := sp) (by omega)
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ array64 stk ws ⋆ F)) m := by fperm hm
  have hmA : (array64 stk ws ⋆ (Eq mOk ⋆ Eq mBad ⋆ F)) m := by fperm hm
  refine wp_call_ro_ctor_get hGet (by simpa [Arg.val] using hcx) hmOk ?_
  refine wp_store_array64 (base := stk) (xs := ws) (i := 2 * sp.toNat)
    (by dsimp only [Arg.val]; exact ha0) (by omega) hmA fun m1 hm1 => ?_
  c0_hsteps
  refine wp_call_ro_ctor_get hGet (by simpa [Arg.val] using hcy) (by fperm hm1) ?_
  refine wp_store_array64 (base := stk) (xs := ws.set (2 * sp.toNat) px)
    (i := 2 * sp.toNat + 1) (by dsimp only [Arg.val]; exact hL1)
    (by simp; omega) hm1 fun m2 hm2 => ?_
  c0_hsteps
  exact hk m2 (by fperm hm2)

private theorem rp_level_eq_buf_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec) :
    ∀ xs m Q X, rpLevelEqBufSafeSpec xs m Q X → Func.wp Γ lk_ro_level_eq_buf.body xs m Q X := by
  dsimp [lk_ro_level_eq_buf]
  rintro ⟨a, b, stk, cap, maxSteps, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ws0, R, hRo, hBad, ha, hb, hws0L, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_level_eq_buf_body; dsimp only
  by_cases hab : a = b
  · subst hab; c0_hsteps; exact hQ 1#32 ws0 m rfl (Or.inr rfl) hm
  by_cases hbadS : stk = 0#64 ∨ cap = 0#64
  · rcases hbadS with rfl | rfl
    · c0_hsteps; exact hQ 0#32 ws0 m rfl (Or.inl rfl) hm
    · by_cases hs0 : stk = 0#64
      · subst hs0; c0_hsteps; exact hQ 0#32 ws0 m rfl (Or.inl rfl) hm
      · c0_hsteps; exact hQ 0#32 ws0 m rfl (Or.inl rfl) hm
  have ⟨hstk0, hcap0⟩ := not_or.mp hbadS
  have hcapPos : 0 < cap.toNat := by
    have : cap.toNat ≠ 0 := fun h => hcap0 (BitVec.eq_of_toNat_eq h); omega
  have hmA : (array64 stk ws0 ⋆ (Eq mOk ⋆ Eq mBad ⋆ R)) m := by fperm hm
  c0_hsteps
  refine wp_store_array64 (base := stk) (xs := ws0) (i := 0) (by simp [Arg.val]) (by omega) hmA
    fun m1 hm1 => ?_
  c0_hsteps
  refine wp_store_array64 (base := stk) (xs := ws0.set 0 a) (i := 1) (by simp [Arg.val])
    (by simp [hws0L]; omega) hm1 fun m2 hm2 => ?_
  let ws1 := (ws0.set 0 a).set 1 b
  have hFinish : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = 2 * cap.toNat → (r = 0#32 ∨ r = 1#32) →
      (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws' ⋆ R) m' → Q (r, ()) m' :=
    fun r ws' m' hl h01 hm' => hQ r ws' m' (hl.trans hws0L.symm) h01 hm'
  let lvlOk (ws : List (BitVec 64)) (sp : Nat) : Prop :=
    ∀ k, k < sp → (∃ h1 : 2 * k < ws.length, ∃ u, LiveLevelIn H (ws[2 * k]'h1) u) ∧
      (∃ h2 : 2 * k + 1 < ws.length, ∃ u, LiveLevelIn H (ws[2 * k + 1]'h2) u)
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (sp, steps, ()) m' =>
    sp.toNat ≤ cap.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
    ∃ ws' : List (BitVec 64), ws'.length = 2 * cap.toNat ∧
      (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws' ⋆ R) m' ∧ lvlOk ws' sp.toNat
  refine wp_loop_inv Inv (fun (_, steps, ()) _ => maxSteps.toNat - steps.toNat)
    (fun J hJ => ?_) (fun J (sp, steps, ()) m' hInv ih => ?_)
  · have h01 := ws_set_pair_get (ws := ws0) (sp := 0) (x := a) (y := b) (by omega)
    refine hJ (1#64, 0#64, ()) m2 ⟨by simp; omega, Nat.zero_le _, ws1,
      by rw [h01.1, hws0L], by dsimp only [ws1]; fperm hm2, fun k hk => ?_⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨⟨by rw [h01.1, hws0L]; omega, by simpa [ws1, h01.2.1] using ha⟩,
      ⟨by rw [h01.1, hws0L]; omega, by simpa [ws1, h01.2.2.1] using hb⟩⟩
  rcases hInv with ⟨hspLe, hstLe, ws', hwsL, hm', hOk⟩
  clear hmA hm1 hm2 hm m1 m2 ws1 ws0 hws0L ha hb hab hstk0 hcap0 hcapPos hQ
  by_cases hsp0 : sp.toNat = 0
  · have hgt : (0#64 : BitVec 64).ult sp = false := by unfold BitVec.ult; simp [hsp0]
    sym => fsteps; tactic => exact hFinish 1#32 ws' m' hwsL (Or.inr rfl) hm'
  have hspPos : 0 < sp.toNat := by omega
  have hgt : (0#64 : BitVec 64).ult sp = true := by unfold BitVec.ult; simpa using hspPos
  by_cases hstDone : maxSteps.toNat ≤ steps.toNat
  · have hge : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstDone]
    sym => fsteps; tactic => exact hFinish 0#32 ws' m' hwsL (Or.inl rfl) hm'
  have hge : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
  have hstInc : (steps + 1#64).toNat = steps.toNat + 1 := by bv_omega
  let sp1 := sp - 1#64
  have hsp1Nat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
  have hsp1Add1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by dsimp only [sp1]; bv_omega
  have ⟨⟨hxL, hxV⟩, ⟨hyL, hyV⟩⟩ := hOk sp1.toNat (by omega)
  let x := ws'[2 * sp1.toNat]'hxL
  let y := ws'[2 * sp1.toNat + 1]'hyL
  have hmOk' : (Eq mOk ⋆ (Eq mBad ⋆ array64 stk ws' ⋆ R)) m' := by fperm hm'
  have hmA' : (array64 stk ws' ⋆ (Eq mOk ⋆ Eq mBad ⋆ R)) m' := by fperm hm'
  have hLoad1 : stk + ((sp - 1#64) <<< (1 : BitVec 64)) * 8#64 =
      stk + BitVec.ofNat 64 (8 * (2 * sp1.toNat)) := by
    exact rp_bv64_pair0 (stk := stk) (sp := sp1) (by omega)
  have hLoad2 : stk + (((sp - 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 =
      stk + BitVec.ofNat 64 (8 * (2 * sp1.toNat + 1)) := by
    exact rp_bv64_pair1 (stk := stk) (sp := sp1) (by omega)
  c0_hsteps
  refine wp_load_array64 (base := stk) (xs := ws') (i := 2 * sp1.toNat)
    (by simpa [Arg.val] using hLoad1) hxL hmA' ?_
  c0_hsteps
  refine wp_load_array64 (base := stk) (xs := ws') (i := 2 * sp1.toNat + 1)
    (by simpa [Arg.val] using hLoad2) hyL hmA' ?_
  change wp Γ Q X (.let_ (op2 (OpCode.cmp CmpOp.eq i64 .bool) (Arg.var x) (Arg.var y)) _) m'
  by_cases hxy : x = y
  · rw [hxy]; c0_hsteps
    exact ih (sp1, steps + 1#64, ()) m' (by dsimp only; omega)
      ⟨by omega, by omega, ws', hwsL, hm', fun k hk => hOk k (by omega)⟩
  have hLvlCases : ∀ {p : BitVec 64}, (∃ u, LiveLevelIn H p u) →
      p = 1#64 ∨
      (∃ (hdr : BitVec 64) (t : Nat) (objs : List (BitVec 64)),
        1 ≤ t ∧ t ≤ 5 ∧ p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 t ∧
        RoCell64 mOk p hdr ∧ RoArray64 mOk (p + 8#64) objs ∧
        (t = 1 → ∃ p0, objs = [p0] ∧ ∃ u0, LiveLevelIn H p0 u0) ∧
        ((t = 2 ∨ t = 3) → ∃ p0 p1, objs = [p0, p1] ∧ (∃ u0, LiveLevelIn H p0 u0) ∧
          (∃ u1, LiveLevelIn H p1 u1)) ∧
        ((t = 4 ∨ t = 5) → ∃ np, objs = [np] ∧ PlugRoName H mOk mBad np)) := by
    intro p ⟨u, hu⟩
    cases u with
    | zero => exact Or.inl hu
    | succ u0 =>
      rcases hu with ⟨p0, hct, h0⟩
      obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
      exact Or.inr ⟨hdr, 1, [p0], by decide, by decide, hne, hev, htg, hcH, harr,
        fun _ => ⟨p0, rfl, ⟨u0, h0⟩⟩, (fun h => by rcases h with h | h <;> cases h),
        (fun h => by rcases h with h | h <;> cases h)⟩
    | max u0 u1 =>
      rcases hu with ⟨p0, p1, hct, h0, h1⟩
      obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
      exact Or.inr ⟨hdr, 2, [p0, p1], by decide, by decide, hne, hev, htg, hcH, harr,
        (fun h => False.elim (by cases h)), fun _ => ⟨p0, p1, rfl, ⟨u0, h0⟩, ⟨u1, h1⟩⟩,
        (fun h => by rcases h with h | h <;> cases h)⟩
    | imax u0 u1 =>
      rcases hu with ⟨p0, p1, hct, h0, h1⟩
      obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
      exact Or.inr ⟨hdr, 3, [p0, p1], by decide, by decide, hne, hev, htg, hcH, harr,
        (fun h => False.elim (by cases h)), fun _ => ⟨p0, p1, rfl, ⟨u0, h0⟩, ⟨u1, h1⟩⟩,
        (fun h => by rcases h with h | h <;> cases h)⟩
    | param nm =>
      rcases hu with ⟨np, hct, hnm⟩
      obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
      exact Or.inr ⟨hdr, 4, [np], by decide, by decide, hne, hev, htg, hcH, harr,
        (fun h => False.elim (by cases h)), (fun h => by rcases h with h | h <;> cases h),
        fun _ => ⟨np, rfl, ⟨hRo, hBad, nm, hnm⟩⟩⟩
    | mvar nm =>
      rcases hu with ⟨np, hct, hnm⟩
      obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
      exact Or.inr ⟨hdr, 5, [np], by decide, by decide, hne, hev, htg, hcH, harr,
        (fun h => False.elim (by cases h)), (fun h => by rcases h with h | h <;> cases h),
        fun _ => ⟨np, rfl, ⟨hRo, hBad, nm, hnm⟩⟩⟩
  rcases hLvlCases hxV with hx1 |
      ⟨hdrx, tx, ox, htxGe, htxLe, hnex, hevx, htgx, hcHx, harrx, hx1c, hx2c, hx4c⟩
  · sym =>
      fsteps_nogrp
      ftactic => apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val, hx1]
      fsteps; tactic => exact hFinish 0#32 ws' m' hwsL (Or.inl rfl) hm'
  rcases hLvlCases hyV with hy1 |
      ⟨hdry, ty, oy, htyGe, htyLe, hney, hevy, htgy, hcHy, harry, hy1c, hy2c, hy4c⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hnex, hevx, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val, hy1]
      fsteps; tactic => exact hFinish 0#32 ws' m' hwsL (Or.inl rfl) hm'
  clear hLvlCases
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hnex, hevx, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hney, hevy, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hnex hevx hcHx hmOk' ?_; rw [htgx]
  refine wp_call_ro_obj_tag_ptr hTag hney hevy hcHy hmOk' ?_; rw [htgy]
  by_cases hteq : tx = ty
  · subst hteq
    have hT : tx = 1 ∨ (tx = 2 ∨ tx = 3) ∨ (tx = 4 ∨ tx = 5) := by omega
    have hNe0 : BitVec.ofNat 32 tx ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : tx < 2 ^ 32)] at this; omega
    rp_head
    refine rp_wp_jnz_f ?_ ?_
    · dsimp only [Arg.val]; exact decide_eq_false (fun h => h rfl)
    rp_head
    refine rp_wp_jnz_f ?_ ?_
    · dsimp only [Arg.val]; exact decide_eq_false hNe0
    refine rp_wp_join (ts := [i64]) (fun xs m'' => J (xs.1, steps + 1#64, ()) m'')
      (fun _ _ h => h) fun Jjoin hJoin => ?_
    rcases hT with rfl | h23 | h45
    · obtain ⟨px0, rfl, hpx0⟩ := hx1c rfl; obtain ⟨py0, rfl, hpy0⟩ := hy1c rfl
      have hcx0 := rp_roArr0 harrx; have hcy0 := rp_roArr0 harry
      have hgeC : cap.ule (sp - 1#64) = false := by
        unfold BitVec.ule; simp only [decide_eq_false_iff_not]
        change ¬ cap.toNat ≤ sp1.toNat; omega
      rp_head
      refine rp_wp_jnz_t (by decide) ?_
      rp_head
      refine rp_wp_jnz_f ?_ ?_
      · dsimp only [Arg.val, liftCmp, CmpOp.evalBits]; exact hgeC
      rp_head
      refine rp_push_pair (sp := sp1) hGet hLoad1 (by simpa using hcx0) (by simpa using hcy0)
        (by omega) (by omega) hm' fun m2 hm2 => ?_
      have h01 := ws_set_pair_get (ws := ws') (sp := sp1.toNat) (x := px0) (y := py0) (by omega)
      refine hJoin (sp1 + 1#64, ()) m2 (ih (sp1 + 1#64, steps + 1#64, ()) m2 (by dsimp only; omega)
        ⟨by omega, by omega, (ws'.set (2 * sp1.toNat) px0).set (2 * sp1.toNat + 1) py0,
         by rw [h01.1, hwsL], by fperm hm2, fun k hk => ?_⟩)
      by_cases hkEq : k = sp1.toNat
      · subst hkEq
        exact ⟨⟨by rw [h01.1, hwsL]; omega, by simpa [h01.2.1] using hpx0⟩,
          ⟨by rw [h01.1, hwsL]; omega, by simpa [h01.2.2.1] using hpy0⟩⟩
      · obtain ⟨⟨h1, hv1⟩, ⟨h2, hv2⟩⟩ := hOk k (by omega)
        exact ⟨⟨by rw [h01.1]; exact h1, by simpa [(h01.2.2.2 k (by omega)).1] using hv1⟩,
          ⟨by rw [h01.1]; exact h2, by simpa [(h01.2.2.2 k (by omega)).2] using hv2⟩⟩
    · obtain ⟨px0, px1, rfl, hpx0, hpx1⟩ := hx2c h23
      obtain ⟨py0, py1, rfl, hpy0, hpy1⟩ := hy2c h23
      have hcx0 := rp_roArr0 harrx; have hcx1 := rp_roArr1 harrx
      have hcy0 := rp_roArr0 harry; have hcy1 := rp_roArr1 harry
      have h2Nat : (sp - 1#64 + 2#64).toNat = sp1.toNat + 2 := by
        dsimp only [sp1]
        have : sp.toNat < 2 ^ 60 := by omega
        bv_omega
      rcases h23 with rfl | rfl <;> (
        rp_head; refine rp_wp_jnz_f (by decide) ?_
        refine rp_wp_join (ts := [i64]) (fun xs m'' => J (xs.1, steps + 1#64, ()) m'')
          (fun xs m'' h => hJoin xs m'' h) fun Jjoin hJoin => ?_
        apply rp_wp_join (ts := []) (fun _ m'' => m' = m'')
        · rintro _ _ rfl
          by_cases hfull : cap.toNat < sp1.toNat + 2
          · have hgt2 : cap.ult (sp - 1#64 + 2#64) = true := by
              unfold BitVec.ult; simp [h2Nat, hfull]
            rp_head; refine rp_wp_jnz_t (by simp [Arg.val, hgt2]) ?_
            exact hFinish 0#32 ws' m' hwsL (Or.inl rfl) hm'
          have hgt2 : cap.ult (sp - 1#64 + 2#64) = false := by
            unfold BitVec.ult; simp [h2Nat]; omega
          have hsp2Nat : (sp1 + 1#64 + 1#64).toNat = sp1.toNat + 2 := by
            have : sp1.toNat < 2 ^ 60 := by omega
            bv_omega
          have hLoad1b := rp_bv64_pair0 (stk := stk) (sp := sp1 + 1#64) (by omega)
          rp_head; refine rp_wp_jnz_f (by simp [Arg.val, hgt2]) ?_
          rp_head
          refine rp_push_pair (sp := sp1) hGet hLoad1 (by simpa using hcx0) (by simpa using hcy0)
            (by omega) (by omega) hm' fun m2 hm2 => ?_
          let wsA := (ws'.set (2 * sp1.toNat) px0).set (2 * sp1.toNat + 1) py0
          have h01 := ws_set_pair_get (ws := ws') (sp := sp1.toNat) (x := px0) (y := py0) (by omega)
          rp_head
          refine rp_push_pair (sp := sp1 + 1#64) hGet hLoad1b
            (by simpa [BitVec.add_assoc] using hcx1) (by simpa [BitVec.add_assoc] using hcy1)
            (by rw [h01.1, hwsL]; omega) (by omega) hm2 fun m4 hm4 => ?_
          have h02 := ws_set_pair_get (ws := wsA) (sp := (sp1 + 1#64).toNat)
            (x := px1) (y := py1) (by rw [h01.1, hwsL]; omega)
          refine hJoin (sp1 + 1#64 + 1#64, ()) m4
            (ih (sp1 + 1#64 + 1#64, steps + 1#64, ()) m4 (by dsimp only; omega)
              ⟨by omega, by omega,
               (wsA.set (2 * (sp1 + 1#64).toNat) px1).set (2 * (sp1 + 1#64).toNat + 1) py1,
               by rw [h02.1, h01.1, hwsL], by fperm hm4, fun k hk => ?_⟩)
          by_cases hk2 : k = (sp1 + 1#64).toNat
          · subst hk2
            exact ⟨⟨by rw [h02.1, h01.1, hwsL]; omega, by simpa [h02.2.1] using hpx1⟩,
              ⟨by rw [h02.1, h01.1, hwsL]; omega, by simpa [h02.2.2.1] using hpy1⟩⟩
          · by_cases hk1 : k = sp1.toNat
            · subst hk1
              have hA := h02.2.2.2 sp1.toNat (by omega)
              exact ⟨⟨by rw [h02.1, h01.1, hwsL]; omega, by rw [hA.1, h01.2.1]; exact hpx0⟩,
                ⟨by rw [h02.1, h01.1, hwsL]; omega, by rw [hA.2, h01.2.2.1]; exact hpy0⟩⟩
            · obtain ⟨⟨h1, hv1⟩, ⟨h2, hv2⟩⟩ := hOk k (by omega)
              have hA := h02.2.2.2 k (by omega); have hB := h01.2.2.2 k (by omega)
              exact ⟨⟨by rw [h02.1, h01.1]; exact h1, by rw [hA.1, hB.1]; exact hv1⟩,
                ⟨by rw [h02.1, h01.1]; exact h2, by rw [hA.2, hB.2]; exact hv2⟩⟩
        · intro _ hJ2
          rp_head
          first
          | (refine rp_wp_jnz_t (by decide) ?_; exact hJ2 () m' rfl)
          | (refine rp_wp_jnz_f (by decide) ?_; rp_head
             refine rp_wp_jnz_t (by decide) ?_; exact hJ2 () m' rfl))
    · obtain ⟨npx, rfl, hnpx⟩ := hx4c h45; obtain ⟨npy, rfl, hnpy⟩ := hy4c h45
      have hcx0 := rp_roArr0 harrx; have hcy0 := rp_roArr0 harry
      rcases h45 with rfl | rfl <;> (
        rp_head; refine rp_wp_jnz_f (by decide) ?_
        refine rp_wp_join (ts := [i64]) (fun xs m'' => J (xs.1, steps + 1#64, ()) m'')
          (fun xs m'' h => hJoin xs m'' h) fun Jjoin hJoin => ?_
        apply rp_wp_join (ts := []) (fun _ _ => False)
        · intro _ _ h; exact False.elim h
        · intro _ _; rp_head; refine rp_wp_jnz_f (by decide) ?_
          rp_head; refine rp_wp_jnz_f (by decide) ?_
          apply rp_wp_join (ts := []) (fun _ m'' => m' = m'')
          · rintro _ _ rfl
            refine wp_call_ro_ctor_get hGet (by simpa using hcx0) hmOk' ?_
            refine wp_call_ro_ctor_get hGet (by simpa using hcy0) hmOk' ?_
            apply wp_call_of_spec; apply hNeq
            refine ⟨H, mOk, mBad, array64 stk ws' ⋆ R, hnpx, hnpy, by fperm hm', fun _ _ => ?_⟩
            rp_step
            exact ⟨fun _ => hFinish 0#32 ws' m' hwsL (Or.inl rfl) hm',
              fun _ => hJoin (sp1, ()) m' (ih (sp1, steps + 1#64, ()) m' (by dsimp only; omega)
                ⟨by omega, by omega, ws', hwsL, hm', fun k hk => hOk k (by omega)⟩)⟩
          · intro _ hJ4; rp_head
            first
            | (refine rp_wp_jnz_t (by decide) ?_; exact hJ4 () m' rfl)
            | (refine rp_wp_jnz_f (by decide) ?_; rp_head
               refine rp_wp_jnz_t (by decide) ?_; exact hJ4 () m' rfl))
  · have hne : BitVec.ofNat 32 tx ≠ BitVec.ofNat 32 ty := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this; exact hteq this
    rp_head
    refine rp_wp_jnz_t ?_ ?_
    · dsimp only [Arg.val]; exact decide_eq_true hne
    exact hFinish 0#32 ws' m' hwsL (Or.inl rfl) hm'

private theorem rp_list_level_eq_buf_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hLvlEq : Γ.Has "lk_ro_level_eq_buf" rpLevelEqBufSafeSpec) :
    ∀ xs m Q X, rpListLevelEqBufSafeSpec xs m Q X →
      Func.wp Γ lk_ro_list_level_eq_buf.body xs m Q X := by
  dsimp [lk_ro_list_level_eq_buf]
  rintro ⟨a0, b0, stk, cap, maxSteps, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ws0, R, hRo, hBad, ha0, hb0, hws0L, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_list_level_eq_buf_body; dsimp only
  let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
    steps.toNat ≤ 256 ∧ PlugRoLevelList H mOk a ∧ PlugRoLevelList H mOk b ∧
    ∃ ws' : List (BitVec 64), ws'.length = ws0.length ∧
      (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws' ⋆ R) m'
  refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
    (fun J hJ => hJ (a0, b0, 0#32, ()) m ⟨Nat.zero_le _, ha0, hb0, ws0, rfl, hm⟩)
    (fun J (a, b, steps, ()) m' ⟨hstLe, ⟨_, ua, hua⟩, ⟨_, ub, hub⟩, ws', hwsL, hm'⟩ ih => ?_)
  have hmOk' : (Eq mOk ⋆ (Eq mBad ⋆ array64 stk ws' ⋆ R)) m' := by fperm hm'
  by_cases hdone : 256 ≤ steps.toNat
  · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp [hdone]
    c0_hsteps
    · exact hQ 1#32 ws' m' hwsL (Or.inr rfl) hm'
    · exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
  have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simp; omega
  have hst1 : (steps + 1#32).toNat = steps.toNat + 1 := by bv_omega
  by_cases hab : a = b
  · subst hab; c0_hsteps; exact hQ 1#32 ws' m' hwsL (Or.inr rfl) hm'
  cases ua with
  | nil =>
    rw [LkListRealizes] at hua; subst hua; c0_hsteps; exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
  | cons u0 ua' =>
    cases ub with
    | nil =>
      rw [LkListRealizes] at hub; subst hub; c0_hsteps; exact hQ 0#32 ws' m' hwsL (Or.inl rfl) hm'
    | cons v0 ub' =>
      rcases hua with ⟨haP, taP, hctA, hu0, hta⟩
      rcases hub with ⟨hbP, tbP, hctB, hv0, htb⟩
      obtain ⟨hdra, hnea, heva, htga, _, hcHa, harra, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctA)
      obtain ⟨hdrb, hneb, hevb, htgb, _, hcHb, harrb, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctB)
      have haNe1 : a ≠ 1#64 := fun h => by rw [h] at heva; cases heva
      have hbNe1 : b ≠ 1#64 := fun h => by rw [h] at hevb; cases hevb
      have hca0 := rp_roArr0 harra; have hca1 := rp_roArr1 harra
      have hcb0 := rp_roArr0 harrb; have hcb1 := rp_roArr1 harrb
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
      refine wp_call_ro_ctor_get hGet (by simpa using hca0) hmOk' ?_
      refine wp_call_ro_ctor_get hGet (by simpa using hcb0) hmOk' ?_
      apply wp_call_of_spec; apply hLvlEq
      refine ⟨H, mOk, mBad, ws', R, hRo, hBad, ⟨u0, hu0⟩, ⟨v0, hv0⟩, hwsL.trans hws0L, hcap16, hm',
        fun _ ws'' m'' hwsL'' _ hm'' => ?_⟩
      c0_hsteps; · exact hQ 0#32 ws'' m'' (by omega) (Or.inl rfl) hm''
      have hmOk'' : (Eq mOk ⋆ (Eq mBad ⋆ array64 stk ws'' ⋆ R)) m'' := by fperm hm''
      refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hca1)) hmOk'' ?_
      refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hcb1)) hmOk'' ?_
      c0_hsteps
      exact ih (taP, tbP, steps + 1#32, ()) m'' (by dsimp only; omega)
        ⟨by omega, ⟨hRo, ua', hta⟩, ⟨hRo, ub', htb⟩, ws'', by omega, hm''⟩

private theorem rp_lit_eq_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hStrEq : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec) :
    ∀ xs m Q X, rpLitEqSafeSpec xs m Q X → Func.wp Γ lk_ro_lit_eq.body xs m Q X := by
  dsimp [lk_ro_lit_eq]
  rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, la, lb, R, hRo, hBad, ha, hb, hm, hQ⟩
  unfold Func.wp lk_ro_lit_eq_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  by_cases hab : a = b
  · subst hab; c0_hsteps; exact hQ1
  cases la with
  | natVal na =>
    rcases ha with ⟨pa, hctA, hna⟩
    obtain ⟨hdra, hnea, heva, htga, _, hcHa, harra, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctA)
    cases lb with
    | natVal nb =>
      rcases hb with ⟨pb, hctB, hnb⟩
      obtain ⟨hdrb, hneb, hevb, htgb, _, hcHb, harrb, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctB)
      have hca0 := rp_roArr0 harra; have hcb0 := rp_roArr0 harrb
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hnea heva hcHa hmOk ?_; rw [htga]
      refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcHb hmOk ?_; rw [htgb]
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using hca0) hmOk ?_
      refine wp_call_ro_ctor_get hGet (by simpa using hcb0) hmOk ?_
      apply wp_call_of_spec; apply hNatEq
      exact Or.inr ⟨mOk, mBad, R, rp_liveNat_plug hRo hBad hna, rp_liveNat_plug hRo hBad hnb,
        hm, fun r hr => hQ r hr⟩
    | strVal sb =>
      rcases hb with ⟨pb, hctB, _⟩
      obtain ⟨hdrb, hneb, hevb, htgb, _, hcHb, _, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctB)
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hnea heva hcHa hmOk ?_; rw [htga]
      refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcHb hmOk ?_; rw [htgb]
      c0_hsteps; exact hQ0
  | strVal sa =>
    rcases ha with ⟨pa, hctA, hsa⟩
    obtain ⟨hdra, hnea, heva, htga, _, hcHa, harra, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctA)
    cases lb with
    | natVal nb =>
      rcases hb with ⟨pb, hctB, _⟩
      obtain ⟨hdrb, hneb, hevb, htgb, _, hcHb, _, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctB)
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hnea heva hcHa hmOk ?_; rw [htga]
      refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcHb hmOk ?_; rw [htgb]
      c0_hsteps; exact hQ0
    | strVal sb =>
      rcases hb with ⟨pb, hctB, hsb⟩
      obtain ⟨hdrb, hneb, hevb, htgb, _, hcHb, harrb, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hctB)
      have hca0 := rp_roArr0 harra; have hcb0 := rp_roArr0 harrb
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag hnea heva hcHa hmOk ?_; rw [htga]
      refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcHb hmOk ?_; rw [htgb]
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using hca0) hmOk ?_
      refine wp_call_ro_ctor_get hGet (by simpa using hcb0) hmOk ?_
      apply wp_call_of_spec; apply hStrEq
      refine ⟨mOk, sa ++ [0], sb ++ [0], Eq mBad ⋆ R,
        lkDecodeObjsRo_roString hRo (rp_liveStr_good hsa),
        lkDecodeObjsRo_roString hRo (rp_liveStr_good hsb), hmOk, ?_⟩
      split
      · exact hQ1
      · exact hQ0

private theorem rp_expr_hdr_data_cases {H : LkHeapMap} {mOk mBad : Mem 64} {p : BitVec 64}
    {e : LkExpr} (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (he : LiveExprIn H p e) :
    ∃ (hdr : BitVec 64) (t : Nat) (objs : List (BitVec 64)),
      t ≤ 11 ∧ objs.length ≤ 4 ∧ p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 t ∧
      hdrNumObjs hdr = BitVec.ofNat 32 objs.length ∧
      RoCell64 mOk p hdr ∧ RoArray64 mOk (p + 8#64) objs ∧
      RoCell64 mOk (p + 8#64 + BitVec.ofNat 64 (objs.length * 8)) e.data ∧
      (t = 0 → ∃ bp, objs = [bp] ∧ PlugRoNat mOk mBad bp) ∧
      ((t = 1 ∨ t = 2) → ∃ np, objs = [np] ∧ PlugRoName H mOk mBad np) ∧
      (t = 3 → ∃ lp, objs = [lp] ∧ ∃ u, LiveLevelIn H lp u) ∧
      (t = 4 → ∃ np lsp, objs = [np, lsp] ∧ PlugRoName H mOk mBad np ∧
        PlugRoLevelList H mOk lsp) ∧
      (t = 5 → ∃ fp ap, objs = [fp, ap] ∧ PlugRoExpr H mOk mBad fp ∧ PlugRoExpr H mOk mBad ap) ∧
      ((t = 6 ∨ t = 7) → ∃ np dp bp b, objs = [np, dp, bp] ∧ PlugRoName H mOk mBad np ∧
        PlugRoExpr H mOk mBad dp ∧ PlugRoExpr H mOk mBad bp ∧ RoCell8 mOk (p + 8#64 + 32#64) b) ∧
      (t = 8 → ∃ np dp vp bp b, objs = [np, dp, vp, bp] ∧ PlugRoName H mOk mBad np ∧
        PlugRoExpr H mOk mBad dp ∧ PlugRoExpr H mOk mBad vp ∧ PlugRoExpr H mOk mBad bp ∧
        RoCell8 mOk (p + 8#64 + 40#64) b) ∧
      (t = 9 → ∃ (lp : BitVec 64) (l : LkLiteral), objs = [lp] ∧
        l.Realizes H LkPersistMap.empty lp) ∧
      (t = 10 → ∃ mp bp, objs = [mp, bp] ∧ PlugRoExpr H mOk mBad bp) ∧
      (t = 11 → ∃ np ip sp, objs = [np, ip, sp] ∧ PlugRoName H mOk mBad np ∧
        PlugRoNat mOk mBad ip ∧ PlugRoExpr H mOk mBad sp) := by
  have no : ∀ {a b : Nat} {P : Prop}, a ≠ b → a = b → P := fun h heq => False.elim (h heq)
  cases e with
  | bvar n =>
    rcases he with ⟨bp, hct, hn⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 0, [bp], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      fun _ => ⟨bp, rfl, rp_liveNat_plug hRo hBad hn.1⟩,
      (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | fvar nm =>
    rcases he with ⟨np, hct, hnm⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 1, [np], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), fun _ => ⟨np, rfl, ⟨hRo, hBad, nm, hnm⟩⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | mvar nm =>
    rcases he with ⟨np, hct, hnm⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 2, [np], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), fun _ => ⟨np, rfl, ⟨hRo, hBad, nm, hnm⟩⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | sort u =>
    rcases he with ⟨lp, hct, hu⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 3, [lp], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      fun _ => ⟨lp, rfl, ⟨u, hu.1⟩⟩, (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | const nm us =>
    rcases he with ⟨np, lsp, hct, hnm, hus⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 4, [np, lsp], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), fun _ => ⟨np, lsp, rfl, ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, us, hus.1⟩⟩,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h)⟩
  | app f a =>
    rcases he with ⟨fp, ap, hct, hf, ha⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 5, [fp, ap], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h),
      fun _ => ⟨fp, ap, rfl, ⟨hRo, hBad, f, hf⟩, ⟨hRo, hBad, a, ha⟩⟩,
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | lam nm ty body bi =>
    rcases he with ⟨np, dp, bp, hct, hnm, hdp, hbp⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    obtain ⟨hcD, hcB⟩ := rp_roBytes_split_u64_u8 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([np, dp, bp].length * 8) + 8#64 = p + 8#64 + 32#64 by
      simp only [List.length_cons, List.length_nil]; bv_omega] at hcB
    exact ⟨hdr, 6, [np, dp, bp], by decide, by simp, hne, hev, htg, hno, hcH, harr, hcD,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      fun _ => ⟨np, dp, bp, _, rfl, ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, hBad, ty, hdp⟩,
        ⟨hRo, hBad, body, hbp⟩, hcB⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h)⟩
  | forallE nm ty body bi =>
    rcases he with ⟨np, dp, bp, hct, hnm, hdp, hbp⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    obtain ⟨hcD, hcB⟩ := rp_roBytes_split_u64_u8 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([np, dp, bp].length * 8) + 8#64 = p + 8#64 + 32#64 by
      simp only [List.length_cons, List.length_nil]; bv_omega] at hcB
    exact ⟨hdr, 7, [np, dp, bp], by decide, by simp, hne, hev, htg, hno, hcH, harr, hcD,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      fun _ => ⟨np, dp, bp, _, rfl, ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, hBad, ty, hdp⟩,
        ⟨hRo, hBad, body, hbp⟩, hcB⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => no (by decide) h)⟩
  | letE nm ty val body nd =>
    rcases he with ⟨np, dp, vp, bp, hct, hnm, hdp, hvp, hbp⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    obtain ⟨hcD, hcB⟩ := rp_roBytes_split_u64_u8 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([np, dp, vp, bp].length * 8) + 8#64 =
      p + 8#64 + 40#64 by simp only [List.length_cons, List.length_nil]; bv_omega] at hcB
    exact ⟨hdr, 8, [np, dp, vp, bp], by decide, by simp, hne, hev, htg, hno, hcH, harr, hcD,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h),
      fun _ => ⟨np, dp, vp, bp, _, rfl, ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, hBad, ty, hdp⟩,
        ⟨hRo, hBad, val, hvp⟩, ⟨hRo, hBad, body, hbp⟩, hcB⟩,
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | lit l =>
    rcases he with ⟨lp, hct, hl⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 9, [lp], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      fun _ => ⟨lp, l, rfl, hl⟩, (fun h => no (by decide) h), (fun h => no (by decide) h)⟩
  | mdata md b =>
    rcases he with ⟨mp, bp, hct, _, hb⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 10, [mp, bp], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), fun _ => ⟨mp, bp, rfl, ⟨hRo, hBad, b, hb⟩⟩,
      (fun h => no (by decide) h)⟩
  | proj sn idx s =>
    rcases he with ⟨np, ip, sp, hct, hsn, hidx, hs⟩
    obtain ⟨hdr, hne, hev, htg, hno, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rp_liveCtor_good hct)
    exact ⟨hdr, 11, [np, ip, sp], by decide, by simp, hne, hev, htg, hno, hcH, harr,
      rp_roBytes_to_cell64 hsc,
      (fun h => no (by decide) h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => no (by decide) h), (fun h => no (by decide) h), (fun h => no (by decide) h),
      (fun h => by rcases h with h | h <;> cases h), (fun h => no (by decide) h),
      (fun h => no (by decide) h), (fun h => no (by decide) h),
      fun _ => ⟨np, ip, sp, rfl, ⟨hRo, hBad, sn, hsn⟩, rp_liveNat_plug hRo hBad hidx,
        ⟨hRo, hBad, s, hs⟩⟩⟩

private theorem rp_expr_leaf_eq_safe_wp (Γ : Env)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hLvlEq : Γ.Has "lk_ro_level_eq_buf" rpLevelEqBufSafeSpec)
    (hLLvlEq : Γ.Has "lk_ro_list_level_eq_buf" rpListLevelEqBufSafeSpec)
    (hLitEq : Γ.Has "lk_ro_lit_eq" rpLitEqSafeSpec) :
    ∀ xs m Q X, rpExprLeafEqSafeSpec xs m Q X → Func.wp Γ lk_ro_expr_leaf_eq.body xs m Q X := by
  dsimp [lk_ro_expr_leaf_eq]
  rintro ⟨x, y, tx, lvlStk, lvlCap, maxSteps, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ex, ey, wsL, R, hRo, hBad, hex, hey, ⟨hx0, hcxH0, htxX⟩, ⟨hy0, hcyH0, htxY⟩,
     hwsLL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_expr_leaf_eq_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ array64 lvlStk wsL ⋆ R)) m := by fperm hm
  obtain ⟨hdrx, txN, ox, htxLe, _, _, _, htgx, _, hcHx, harrx, _, hx0c, hx1c, hx3c, hx4c, _, _, _,
    hx9c,
    _, _⟩ := rp_expr_hdr_data_cases hRo hBad hex
  obtain ⟨hdry, tyN, oy, htyLe, _, _, _, htgy, _, hcHy, harry, _, hy0c, hy1c, hy3c, hy4c, _, _, _,
    hy9c,
    _, _⟩ := rp_expr_hdr_data_cases hRo hBad hey
  have htxEq : tx = BitVec.ofNat 32 txN := by
    rw [← htxX, roCell64_det hcxH0 hcHx, htgx]
  have htyEq : txN = tyN := by
    have h1 : BitVec.ofNat 32 txN = BitVec.ofNat 32 tyN := by
      rw [← htxEq, ← htxY, roCell64_det hcyH0 hcHy, htgy]
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h2; exact h2
  subst htxEq; subst htyEq
  have hT : txN = 0 ∨ (txN = 1 ∨ txN = 2) ∨ txN = 3 ∨ txN = 4 ∨ txN = 9 ∨
      (txN = 5 ∨ txN = 6 ∨ txN = 7 ∨ txN = 8 ∨ txN = 10 ∨ txN = 11) := by omega
  rcases hT with rfl | h12 | rfl | rfl | rfl | hOth
  · obtain ⟨bx, rfl, hbx⟩ := hx0c rfl; obtain ⟨by_, rfl, hby⟩ := hy0c rfl
    have hcx0 := rp_roArr0 harrx; have hcy0 := rp_roArr0 harry
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hcx0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcy0) hmOk ?_
    apply wp_call_of_spec; apply hNatEq
    exact Or.inr ⟨mOk, mBad, array64 lvlStk wsL ⋆ R, hbx, hby, by fperm hm,
      fun r hr => hQ r wsL m rfl hr hm⟩
  · obtain ⟨nx, rfl, hnx⟩ := hx1c h12; obtain ⟨ny, rfl, hny⟩ := hy1c h12
    have hcx0 := rp_roArr0 harrx; have hcy0 := rp_roArr0 harry
    have hStep : wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get"
        (Arg.var x, Arg.imm 0, ()) fun r0 =>
      .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var y, Arg.imm 0, ()) fun r1 =>
      .call (as := [i64, i64]) (bs := [i32]) "lk_ro_name_eq" (Arg.var r0.1, Arg.var r1.1, ())
        fun r2 => .ret (Arg.var r2.1, ())) m := by
      refine wp_call_ro_ctor_get hGet (by simpa using hcx0) hmOk ?_
      refine wp_call_ro_ctor_get hGet (by simpa using hcy0) hmOk ?_
      apply wp_call_of_spec; apply hNeq
      exact ⟨H, mOk, mBad, array64 lvlStk wsL ⋆ R, hnx, hny, by fperm hm,
        fun r hr => hQ r wsL m rfl hr hm⟩
    rcases h12 with rfl | rfl <;> (c0_hsteps; exact hStep)
  · obtain ⟨lx, rfl, hlx⟩ := hx3c rfl; obtain ⟨ly, rfl, hly⟩ := hy3c rfl
    have hcx0 := rp_roArr0 harrx; have hcy0 := rp_roArr0 harry
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hcx0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcy0) hmOk ?_
    apply wp_call_of_spec; apply hLvlEq
    exact ⟨H, mOk, mBad, wsL, R, hRo, hBad, hlx, hly, hwsLL, hcap16, hm, hQ⟩
  · obtain ⟨nx, lsx, rfl, hnx, hlsx⟩ := hx4c rfl; obtain ⟨ny, lsy, rfl, hny, hlsy⟩ := hy4c rfl
    have hcx0 := rp_roArr0 harrx; have hcx1 := rp_roArr1 harrx
    have hcy0 := rp_roArr0 harry; have hcy1 := rp_roArr1 harry
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hcx0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcy0) hmOk ?_
    apply wp_call_of_spec; apply hNeq
    refine ⟨H, mOk, mBad, array64 lvlStk wsL ⋆ R, hnx, hny, by fperm hm, fun _ _ => ?_⟩
    c0_hsteps; · exact hQ 0#32 wsL m rfl (Or.inl rfl) hm
    refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hcx1)) hmOk ?_
    refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hcy1)) hmOk ?_
    apply wp_call_of_spec; apply hLLvlEq
    exact ⟨H, mOk, mBad, wsL, R, hRo, hBad, hlsx, hlsy, hwsLL, hcap16, hm, hQ⟩
  · obtain ⟨lx, lxV, rfl, hlx⟩ := hx9c rfl; obtain ⟨ly, lyV, rfl, hly⟩ := hy9c rfl
    have hcx0 := rp_roArr0 harrx; have hcy0 := rp_roArr0 harry
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hcx0) hmOk ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcy0) hmOk ?_
    apply wp_call_of_spec; apply hLitEq
    exact ⟨H, mOk, mBad, lxV, lyV, array64 lvlStk wsL ⋆ R, hRo, hBad, hlx, hly, by fperm hm,
      fun r hr => hQ r wsL m rfl hr hm⟩
  · rcases hOth with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (c0_hsteps; exact hQ 0#32 wsL m rfl (Or.inl rfl) hm)

private def rpExprOk (H : LkHeapMap) (mOk mBad : Mem 64) (wsE : List (BitVec 64)) (sp : Nat) :
    Prop :=
  ∀ k, k < sp → (∃ h1 : 2 * k < wsE.length, PlugRoExpr H mOk mBad (wsE[2 * k]'h1)) ∧
    (∃ h2 : 2 * k + 1 < wsE.length, PlugRoExpr H mOk mBad (wsE[2 * k + 1]'h2))

private theorem rp_exprOk_push1 {H : LkHeapMap} {mOk mBad : Mem 64} {ws : List (BitVec 64)}
    {sp : Nat} {a b : BitVec 64} (hOk : rpExprOk H mOk mBad ws sp) (hlt : 2 * sp + 1 < ws.length)
    (ha : PlugRoExpr H mOk mBad a) (hb : PlugRoExpr H mOk mBad b) :
    rpExprOk H mOk mBad ((ws.set (2 * sp) a).set (2 * sp + 1) b) (sp + 1) := by
  have h01 := ws_set_pair_get (ws := ws) (sp := sp) (x := a) (y := b) hlt
  intro k hk
  by_cases hk0 : k = sp
  · subst hk0
    exact ⟨⟨by rw [h01.1]; omega, by simpa [h01.2.1] using ha⟩,
      ⟨by rw [h01.1]; omega, by simpa [h01.2.2.1] using hb⟩⟩
  · obtain ⟨⟨h1, p1⟩, ⟨h2, p2⟩⟩ := hOk k (by omega)
    exact ⟨⟨by rw [h01.1]; exact h1, by simpa [(h01.2.2.2 k (by omega)).1] using p1⟩,
      ⟨by rw [h01.1]; exact h2, by simpa [(h01.2.2.2 k (by omega)).2] using p2⟩⟩

private theorem rp_expr_push_pair2 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {H : LkHeapMap} {mOk mBad : Mem 64} {stk x y a1 b1 a2 b2 sp a0 : BitVec 64} {i1 i2 : BitVec 32}
    {ws : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (ha0 : a0 = stk + BitVec.ofNat 64 (8 * (2 * sp.toNat)))
    (hcx1 : RoCell64 mOk (x + 8#64 + (i1.setWidth 64 <<< (3 : BitVec 64))) a1)
    (hcy1 : RoCell64 mOk (y + 8#64 + (i1.setWidth 64 <<< (3 : BitVec 64))) b1)
    (hcx2 : RoCell64 mOk (x + 8#64 + (i2.setWidth 64 <<< (3 : BitVec 64))) a2)
    (hcy2 : RoCell64 mOk (y + 8#64 + (i2.setWidth 64 <<< (3 : BitVec 64))) b2)
    (hsp : 2 * (sp.toNat + 1) + 1 < ws.length) (hfit : 16 * (sp.toNat + 1) + 8 < 2 ^ 64)
    (hOk : rpExprOk H mOk mBad ws sp.toNat)
    (h1 : PlugRoExpr H mOk mBad a1) (h2 : PlugRoExpr H mOk mBad b1)
    (h3 : PlugRoExpr H mOk mBad a2) (h4 : PlugRoExpr H mOk mBad b2)
    (hm : (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws ⋆ F) m)
    (hk : ∀ ws' m', ws'.length = ws.length → rpExprOk H mOk mBad ws' (sp.toNat + 2) →
      (Eq mOk ⋆ Eq mBad ⋆ array64 stk ws' ⋆ F) m' → wp Γ Q X (k (sp + 1#64 + 1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var x, Arg.imm i1, ())
      fun r0 =>
      .store (t := i64) (Arg.var r0.1) (Arg.var a0)
        (.let_ (op2 (OpCode.shl i64) (Arg.var sp) (Arg.imm 1)) fun s1 =>
        .let_ (op2 (OpCode.add i64) (Arg.var s1.1) (Arg.imm 1)) fun s1p =>
        .let_ (op2 (OpCode.mul i64) (Arg.var s1p.1) (Arg.imm 8)) fun o1 =>
        .let_ (op2 (OpCode.add i64) (Arg.var stk) (Arg.var o1.1)) fun a1' =>
        .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var y, Arg.imm i1, ())
          fun r1 =>
        .store (t := i64) (Arg.var r1.1) (Arg.var a1'.1)
          (.let_ (op2 (OpCode.add i64) (Arg.var sp) (Arg.imm 1)) fun sp2 =>
          .let_ (op2 (OpCode.shl i64) (Arg.var sp2.1) (Arg.imm 1)) fun s2 =>
          .let_ (op2 (OpCode.mul i64) (Arg.var s2.1) (Arg.imm 8)) fun o2 =>
          .let_ (op2 (OpCode.add i64) (Arg.var stk) (Arg.var o2.1)) fun a2' =>
          .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var x, Arg.imm i2, ())
            fun r2 =>
          .store (t := i64) (Arg.var r2.1) (Arg.var a2'.1)
            (.let_ (op2 (OpCode.shl i64) (Arg.var sp2.1) (Arg.imm 1)) fun s3 =>
            .let_ (op2 (OpCode.add i64) (Arg.var s3.1) (Arg.imm 1)) fun s3p =>
            .let_ (op2 (OpCode.mul i64) (Arg.var s3p.1) (Arg.imm 8)) fun o3 =>
            .let_ (op2 (OpCode.add i64) (Arg.var stk) (Arg.var o3.1)) fun a3' =>
            .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var y, Arg.imm i2, ())
              fun r3 =>
            .store (t := i64) (Arg.var r3.1) (Arg.var a3'.1)
              (.let_ (op2 (OpCode.add i64) (Arg.var sp2.1) (Arg.imm 1)) k))))) m := by
  have hsp2N : (sp + 1#64).toNat = sp.toNat + 1 := by bv_omega
  have hL0b := rp_bv64_pair0 (stk := stk) (sp := sp + 1#64) (by omega)
  refine rp_push_pair hGet ha0 hcx1 hcy1 (by omega) (by omega) hm fun m1 hm1 => ?_
  let ws1 := (ws.set (2 * sp.toNat) a1).set (2 * sp.toNat + 1) b1
  have hws1L : ws1.length = ws.length := by simp [ws1]
  have hOk1 : rpExprOk H mOk mBad ws1 (sp + 1#64).toNat := by
    rw [hsp2N]; exact rp_exprOk_push1 hOk (by omega) h1 h2
  c0_hsteps
  refine rp_push_pair hGet hL0b hcx2 hcy2 (by rw [hws1L, hsp2N]; omega) (by rw [hsp2N]; omega) hm1
    fun m2 hm2 => ?_
  exact hk _ m2 (by simp)
    (by have h := rp_exprOk_push1 hOk1 (by rw [hws1L, hsp2N]; omega) h3 h4
        rwa [show (sp + 1#64).toNat + 1 = sp.toNat + 2 by omega] at h) hm2

private theorem rp_cmp_ne_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ne (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.var (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (bne_iff_ne.mp h), fun h => hF (by simpa using h)⟩

private theorem rp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .eq (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a == b) = true → wp Γ Q X eT m) ∧ ((a == b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (beq_iff_eq.mp h), fun h => hF (by simpa using h)⟩

private theorem rp_cmp_ule_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a.toNat ≤ b.toNat → wp Γ Q X eT m) (hF : b.toNat < a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ule (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (a.ule b = true → wp Γ Q X eT m) ∧ (a.ule b = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ule] using h), fun h => hF ?_⟩
  have h' : ¬(a.toNat ≤ b.toNat) := by simpa [BitVec.ule] using h
  omega

private theorem rp_add_ugt_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a k cap : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hT : cap.toNat < (a + k).toNat → wp Γ Q X eT m)
    (hF : (a + k).toNat ≤ cap.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (t := i64) a, Arg.imm (t := i64) k, ()) }
      (fun p => .let_ (ts := [Ty.bool])
        { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool ok,
          args := (Arg.var (t := i64) p.fst, Arg.var (t := i64) cap, ()) }
        (fun q => .jnz (Arg.var q.fst) eT eF))) m := by
  change (cap.ult (a + k) = true → wp Γ Q X eT m) ∧ (cap.ult (a + k) = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ult] using h), fun h => hF ?_⟩
  have h' : ¬(cap.toNat < (a + k).toNat) := by simpa [BitVec.ult] using h
  omega

private theorem rp_bv64_add_nat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem rp_cmp_ugt_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ugt (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (b.ult a = true → wp Γ Q X eT m) ∧ (b.ult a = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ult] using h), fun h => hF ?_⟩
  have h' : ¬(b.toNat < a.toNat) := by simpa [BitVec.ult] using h
  omega

private theorem rp_bv64_sub1 {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]; rfl

private theorem rp_push_pair_let {Γ : Env} {Q : Post [i32]} {X : XPost}
    {mOk : Mem 64} {stk x y px py : BitVec 64} {idx : BitVec 32}
    {sp : BitVec 64} {ws : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hm : (Eq mOk ⋆ (array64 stk ws ⋆ F)) m)
    (hcx : RoCell64 mOk (x + 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64))) px)
    (hcy : RoCell64 mOk (y + 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64))) py)
    (hsp : 2 * sp.toNat + 1 < ws.length) (hfit : 16 * sp.toNat + 8 < 2 ^ 64)
    (hk : ∀ m', (Eq mOk ⋆ (array64 stk ((ws.set (2 * sp.toNat) px).set (2 * sp.toNat + 1)
      py) ⋆ F)) m' → wp Γ Q X (k (sp + 1, ())) m') :
    wp Γ Q X (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var sp, Arg.imm 1, ()) } fun s0 =>
      .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var s0.fst, Arg.imm 8,
          ()) } fun o0 =>
      .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var stk, Arg.var o0.fst,
          ()) } fun a0 =>
      .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var x, Arg.imm idx, ())
        fun r0 =>
      .store (t := i64) (Arg.var r0.fst) (Arg.var a0.fst)
        (.let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var sp, Arg.imm 1,
            ()) } fun s1 =>
        .let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s1.fst, Arg.imm 1,
            ()) } fun s1p =>
        .let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var s1p.fst, Arg.imm 8,
            ()) } fun o1 =>
        .let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var stk, Arg.var o1.fst,
            ()) } fun a1 =>
        .call (as := [i64, i32]) (bs := [i64]) "lk_ro_ctor_get" (Arg.var y, Arg.imm idx, ())
          fun r1 =>
        .store (t := i64) (Arg.var r1.fst) (Arg.var a1.fst)
          (.let_ (ts := [i64])
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sp, Arg.imm 1,
              ()) } k))) m := by
  have hL0 := rp_bv64_pair0 (stk := stk) (sp := sp) (by omega)
  have hL1 := rp_bv64_pair1 (stk := stk) (sp := sp) (by omega)
  rp_head
  refine wp_call_ro_ctor_get hGet (by simpa [Arg.val] using hcx) hm ?_
  refine wp_store_array64 (base := stk) (xs := ws) (i := 2 * sp.toNat)
    (by dsimp only [Arg.val]; exact hL0) (by omega)
    (by fperm hm : (array64 stk ws ⋆ (Eq mOk ⋆ F)) m) fun m1 hm1 => ?_
  rp_head
  refine wp_call_ro_ctor_get hGet (by simpa [Arg.val] using hcy)
    (by fperm hm1 : (Eq mOk ⋆ (array64 stk (ws.set (2 * sp.toNat) px) ⋆ F)) m1) ?_
  refine wp_store_array64 (base := stk) (xs := ws.set (2 * sp.toNat) px)
    (i := 2 * sp.toNat + 1) (by dsimp only [Arg.val]; exact hL1)
    (by simp; omega) hm1 fun m2 hm2 => ?_
  rp_head
  exact hk m2 (by fperm hm2 :
    (Eq mOk ⋆ (array64 stk ((ws.set (2 * sp.toNat) px).set (2 * sp.toNat + 1) py) ⋆ F)) m2)

private abbrev rp_expr_push_pair := @rp_push_pair

private theorem rp_expr_eq_pair_data {mOk m : Mem 64} {R : Mem 64 → Prop}
    {p hdr d : BitVec 64} {ol : Nat} (hol : ol ≤ 4)
    (hno : hdrNumObjs hdr = BitVec.ofNat 32 ol)
    (hcH : RoCell64 mOk p hdr)
    (hcD : RoCell64 mOk (p + 8#64 + BitVec.ofNat 64 (ol * 8)) d)
    (hmOk : (Eq mOk ⋆ R) m) :
    ∃ R0, (cell64 p hdr ⋆ cell64 (p + 8#64 +
      ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) d ⋆ R0) m := by
  have hsh : ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)) = BitVec.ofNat 64 (ol * 8) := by
    rw [hno]; apply BitVec.eq_of_toNat_eq; wnf; omega
  have hoff : (8#64 + BitVec.ofNat 64 (ol * 8)).toNat = 8 + ol * 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨Rp, hmp⟩ := Accel.Hook.ProofsBase.roCell64_disjoint_pair hcH
    (by rwa [BitVec.add_assoc] at hcD) (by omega) (by omega)
  rw [← BitVec.add_assoc] at hmp
  have h1 := sep_mono (P := Eq mOk) (fun _ hx => hx ▸ hmp) hmOk
  exact ⟨Rp ⋆ R, by rw [hsh]; fperm h1⟩

private theorem rp_expr_eq_leaf_perm1 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D ⋆ E))) m) : (A ⋆ C ⋆ D ⋆ (B ⋆ E)) m := by fperm h

private theorem rp_expr_eq_leaf_perm2 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ D ⋆ (B ⋆ E)) m) : (A ⋆ (B ⋆ (C ⋆ D ⋆ E))) m := by fperm h

private theorem rp_expr_eq_step_arith {pairsPtr sp steps maxSteps exprCap : BitVec 64}
    {wsLen : Nat}
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ exprCap.toNat)
    (hECap16 : 16 * exprCap.toNat < 2 ^ 64) (hEL : wsLen = 2 * exprCap.toNat)
    (hstLt : steps.toNat < maxSteps.toNat) :
    let sp1 := sp - 1#64
    sp1.toNat = sp.toNat - 1 ∧
    (sp1 + 1#64).toNat = sp1.toNat + 1 ∧
    (steps + 1#64).toNat ≤ maxSteps.toNat ∧
    maxSteps.toNat - (steps + 1#64).toNat < maxSteps.toNat - steps.toNat ∧
    sp1.toNat ≤ exprCap.toNat ∧
    pairsPtr + ((sp - 1#64) <<< (1 : BitVec 64)) * 8#64 =
      pairsPtr + BitVec.ofNat 64 (8 * (2 * sp1.toNat)) ∧
    pairsPtr + (((sp - 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 =
      pairsPtr + BitVec.ofNat 64 (8 * (2 * sp1.toNat + 1)) ∧
    2 * sp1.toNat + 1 < wsLen ∧
    16 * sp1.toNat + 8 < 2 ^ 64 ∧
    ((sp - 1 + 2).toNat ≤ exprCap.toNat →
      2 * (sp - 1 + 1).toNat + 1 < wsLen ∧ 16 * (sp - 1 + 1).toNat + 8 < 2 ^ 64 ∧
      (sp - 1 + 1 + 1).toNat ≤ exprCap.toNat ∧
      (sp1 + 1#64).toNat + 1 = (sp - 1 + 1 + 1).toNat ∧
      2 * (sp1 + 1#64).toNat + 1 < wsLen) ∧
    ((sp - 1 + 3).toNat ≤ exprCap.toNat →
      (sp - 1 + 2).toNat ≤ exprCap.toNat ∧
      2 * (sp - 1 + 1 + 1).toNat + 1 < wsLen ∧
      16 * (sp - 1 + 1 + 1).toNat + 8 < 2 ^ 64 ∧
      (sp - 1 + 1 + 1 + 1).toNat ≤ exprCap.toNat ∧
      (sp - 1 + 1 + 1).toNat = (sp1 + 1#64).toNat + 1 ∧
      (sp - 1 + 1 + 1).toNat + 1 = (sp - 1 + 1 + 1 + 1).toNat ∧
      2 * (sp - 1 + 1 + 1).toNat + 1 < wsLen) := by
  intro sp1
  have hsp1Nat : sp1.toNat = sp.toNat - 1 := rp_bv64_sub1 hspPos
  have hsp1Add1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := rp_bv64_add_nat (k := 1) (by omega)
  have hsp3N : (sp1 + 1#64 + 1#64).toNat = sp1.toNat + 2 :=
    (rp_bv64_add_nat (k := 1) (by omega)).trans (by omega)
  have hsp4N : (sp1 + 1#64 + 1#64 + 1#64).toNat = sp1.toNat + 3 :=
    (rp_bv64_add_nat (k := 1) (by omega)).trans (by omega)
  have h2Nat : (sp - 1 + 2).toNat = sp1.toNat + 2 :=
    rp_bv64_add_nat (a := sp1) (k := 2) (by omega)
  have h3Nat : (sp - 1 + 3).toNat = sp1.toNat + 3 :=
    rp_bv64_add_nat (a := sp1) (k := 3) (by omega)
  have hstInc : (steps + 1#64).toNat = steps.toNat + 1 :=
    rp_bv64_add_nat (k := 1) (by have := maxSteps.isLt; omega)
  refine ⟨hsp1Nat, hsp1Add1, by omega, by omega, by omega,
    rp_bv64_pair0 (stk := pairsPtr) (sp := sp1) (by omega),
    rp_bv64_pair1 (stk := pairsPtr) (sp := sp1) (by omega),
    by omega, by omega, ?_, ?_⟩
  · intro hle2
    have h2' : sp1.toNat + 2 ≤ exprCap.toNat := by rw [← h2Nat]; exact hle2
    refine ⟨by rw [hEL]; change 2 * (sp1 + 1#64).toNat + 1 < 2 * exprCap.toNat; omega,
      by change 16 * (sp1 + 1#64).toNat + 8 < 2 ^ 64; omega,
      by change (sp1 + 1#64 + 1#64).toNat ≤ exprCap.toNat; omega,
      by change (sp1 + 1#64).toNat + 1 = (sp1 + 1#64 + 1#64).toNat; omega,
      by rw [hEL]; omega⟩
  · intro hle3
    have h3' : sp1.toNat + 3 ≤ exprCap.toNat := by rw [← h3Nat]; exact hle3
    refine ⟨by rw [h2Nat]; omega,
      by rw [hEL]; change 2 * (sp1 + 1#64 + 1#64).toNat + 1 < 2 * exprCap.toNat; omega,
      by change 16 * (sp1 + 1#64 + 1#64).toNat + 8 < 2 ^ 64; omega,
      by change (sp1 + 1#64 + 1#64 + 1#64).toNat ≤ exprCap.toNat; omega,
      by change (sp1 + 1#64 + 1#64).toNat = (sp1 + 1#64).toNat + 1; omega,
      by change (sp1 + 1#64 + 1#64).toNat + 1 = (sp1 + 1#64 + 1#64 + 1#64).toNat; omega,
      by rw [hEL]; change 2 * (sp1 + 1#64 + 1#64).toNat + 1 < 2 * exprCap.toNat; omega⟩

private theorem rp_expr_eq_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec)
    (hLeaf : Γ.Has "lk_ro_expr_leaf_eq" rpExprLeafEqSafeSpec) :
    ∀ xs m Q X, rpExprEqSafeSpec xs m Q X → Func.wp Γ lk_ro_expr_eq.body xs m Q X := by
  dsimp [lk_ro_expr_eq]
  rintro ⟨a, b, wlPtr, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, pairsPtr, capPairs, maxSteps, ws, R, ha, hb, hwl0, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_expr_eq_body
  by_cases hab : a = b
  · subst hab; sym => fsteps; ftactic => exact hQ 1#32 ws m rfl (Or.inr rfl) hm
  unfold worklistMem at hm
  by_cases hp0 : pairsPtr = 0#64
  · subst hp0; sym => fsteps; ftactic => exact hQ 0#32 ws m rfl (Or.inl rfl) hm
  by_cases hcapLt8 : capPairs.toNat < 8
  · have hult8 : capPairs.ult 8#64 = true := by unfold BitVec.ult; simpa using hcapLt8
    sym => fsteps; ftactic => exact hQ 0#32 ws m rfl (Or.inl rfl) hm
  have hult8 : capPairs.ult 8#64 = false := by unfold BitVec.ult; simp [hcapLt8]
  let exprCap := capPairs >>> (1 : BitVec 64)
  let lvlCap := capPairs - exprCap
  have hECapNat : exprCap.toNat = capPairs.toNat / 2 := by
    dsimp only [exprCap]
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  have hLCapNat : lvlCap.toNat = capPairs.toNat - exprCap.toNat := by
    dsimp only [lvlCap]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  have hLCap16 : 16 * lvlCap.toNat < 2 ^ 64 := by rw [hLCapNat]; omega
  have hECap16 : 16 * exprCap.toNat < 2 ^ 64 := by rw [hECapNat]; omega
  have hSplitK : 2 * exprCap.toNat ≤ ws.length := by omega
  let lvlStk := pairsPtr + (capPairs >>> (1 : BitVec 64) <<< (1 : BitVec 64)) * 8#64
  have hlvlAddr : lvlStk = pairsPtr + BitVec.ofNat 64 (8 * (2 * exprCap.toNat)) :=
    rp_bv64_pair0 (stk := pairsPtr) (sp := exprCap) (by omega)
  let wsE0 := ws.take (2 * exprCap.toNat)
  let wsL0 := ws.drop (2 * exprCap.toNat)
  have hwsE0L : wsE0.length = 2 * exprCap.toNat := List.length_take_of_le hSplitK
  have hwsL0L : wsL0.length = 2 * lvlCap.toNat := by simp [wsL0]; omega
  have hmSplit : (Eq mOk ⋆ Eq mBad ⋆ (array64 pairsPtr wsE0 ⋆ (array64 lvlStk wsL0 ⋆
      (cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆
        cell64 (wlPtr + 16#64) maxSteps ⋆ R)))) m := by
    dsimp only [wsE0, wsL0]; rw [array64_split_at hSplitK, ← hlvlAddr] at hm; fperm hm
  let Fwl : Mem 64 → Prop :=
    cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆ cell64 (wlPtr + 16#64) maxSteps ⋆ R
  have hFinish : ∀ (r : BitVec 32) (wsE' wsL' : List (BitVec 64)) (m' : Mem 64),
      wsE'.length = 2 * exprCap.toNat → wsL'.length = 2 * lvlCap.toNat → (r = 0#32 ∨ r = 1#32) →
      (Eq mOk ⋆ (array64 pairsPtr wsE' ⋆ (Eq mBad ⋆ array64 lvlStk wsL' ⋆ Fwl))) m' →
      Q (r, ()) m' := by
    intro r wsE' wsL' m' hEL hLL h01 hm'
    refine hQ r (wsE' ++ wsL') m' (by simp [hEL, hLL]; omega) h01 ?_
    unfold worklistMem; dsimp only [Fwl] at hm'
    rw [array64_append, hEL, ← hlvlAddr]; fperm hm'
  have hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk := ha.1
  have hBad : LkBadMpzRo H mBad := ha.2.1
  clear hm hQ
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 hpk1 hpk1L hm1 m2 pk2 hpk2 hpk2L hm2
      let wsE1 := (wsE0.set 0 a).set 1 b
      have hm2' : (Eq mOk ⋆ (array64 pairsPtr wsE1 ⋆ (Eq mBad ⋆ array64 lvlStk wsL0 ⋆
        Fwl))) m2 := by
        rw [hpk2, hpk1] at hm2; dsimp only [Fwl, wsE1]; fperm hm2
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (sp, steps, ()) m' =>
        sp.toNat ≤ exprCap.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
        ∃ wsE' wsL' : List (BitVec 64),
          wsE'.length = 2 * exprCap.toNat ∧ wsL'.length = 2 * lvlCap.toNat ∧
          (Eq mOk ⋆ (array64 pairsPtr wsE' ⋆ (Eq mBad ⋆ array64 lvlStk wsL' ⋆ Fwl))) m' ∧
          rpExprOk H mOk mBad wsE' sp.toNat
      refine wp_loop_inv Inv (fun (_, steps, ()) _ => maxSteps.toNat - steps.toNat)
        (fun J hJ => ?_) (fun J (sp, steps, ()) m' hInv ih => ?_)
      · have h01 := ws_set_pair_get (ws := wsE0) (sp := 0) (x := a) (y := b) (by omega)
        refine hJ (1#64, 0#64, ()) m2 ⟨by simp; omega, Nat.zero_le _, wsE1, wsL0,
          by rw [h01.1, hwsE0L], hwsL0L, hm2', fun k hk => ?_⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact ⟨⟨by rw [h01.1, hwsE0L]; omega, by simpa [wsE1, h01.2.1] using ha⟩,
          ⟨by rw [h01.1, hwsE0L]; omega, by simpa [wsE1, h01.2.2.1] using hb⟩⟩
      rcases hInv with ⟨hspLe, hstLe, wsE', wsL', hEL, hLL, hm', hOk⟩
      clear hm2' wsE1 hm2 hpk2L hpk2 pk2 m2 hm1 hpk1L hpk1 pk1 m1 hmSplit
        ha hb hab hp0 hcapLt8 hult8 wsE0 wsL0 hwsE0L hwsL0L hSplitK hwl0
      by_cases hsp0 : sp.toNat = 0
      · have hgtSp : (0#64 : BitVec 64).ult sp = false := by unfold BitVec.ult; simp [hsp0]
        sym => fsteps; tactic => exact hFinish 1#32 wsE' wsL' m' hEL hLL (Or.inr rfl) hm'
      have hspPos : 0 < sp.toNat := by omega
      have hgtSp : (0#64 : BitVec 64).ult sp = true := by unfold BitVec.ult; simpa using hspPos
      by_cases hstDone : maxSteps.toNat ≤ steps.toNat
      · have hgeSt : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstDone]
        sym => fsteps; tactic => exact hFinish 0#32 wsE' wsL' m' hEL hLL (Or.inl rfl) hm'
      have hgeSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
      let sp1 := sp - 1#64
      obtain ⟨hsp1Nat, hsp1Add1, hstNextLe, hstDec, hsp1Le, hL0, hL1, hSp11, hF0, hP1, hP2⟩ :=
        rp_expr_eq_step_arith (pairsPtr := pairsPtr) (sp := sp) (steps := steps)
          (maxSteps := maxSteps) (exprCap := exprCap) hspPos hspLe hECap16 hEL (by omega)
      have hOkPop : rpExprOk H mOk mBad wsE' sp1.toNat :=
        fun k hk => hOk k (Nat.lt_of_lt_of_le hk (by rw [hsp1Nat]; exact Nat.sub_le _ _))
      have ⟨⟨hxL, hxP⟩, ⟨hyL, hyP⟩⟩ := hOk sp1.toNat (by change (sp - 1#64).toNat < sp.toNat; omega)
      have hRet0 : Q (0#32, ()) m' := hFinish 0#32 wsE' wsL' m' hEL hLL (Or.inl rfl) hm'
      have hmOk' : (Eq mOk ⋆ (Eq mBad ⋆ array64 pairsPtr wsE' ⋆ array64 lvlStk wsL' ⋆ Fwl)) m' := by
        fperm hm'
      have hmA' : (array64 pairsPtr wsE' ⋆ (Eq mOk ⋆ Eq mBad ⋆ array64 lvlStk wsL' ⋆ Fwl)) m' := by
        fperm hm'
      let x := wsE'[2 * sp1.toNat]'hxL
      let y := wsE'[2 * sp1.toNat + 1]'hyL
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_load_array64 (base := pairsPtr) (xs := wsE') (i := 2 * sp1.toNat)
            (by dsimp only [Arg.val]; exact hL0) hxL hmA' ?_
        fsteps_nogrp
        ftactic =>
          refine wp_load_array64 (base := pairsPtr) (xs := wsE') (i := 2 * sp1.toNat + 1)
            (by dsimp only [Arg.val]; exact hL1) hyL hmA' ?_
        fsteps_nogrp
        · tactic => exact hstDec
        · tactic => exact ⟨hsp1Le, hstNextLe, wsE', wsL', hEL, hLL, hm', hOkPop⟩
        ftactic =>
          rcases hxP with ⟨_, _, ex, hex⟩; rcases hyP with ⟨_, _, ey, hey⟩
          obtain ⟨hdrx, tx, ox, htxLe, hoxLe, hnex, hevx, htgx, hnox, hcHx, harrx, hcdx,
            _, _, _, _, hx5, hx67, hx8, _, hx10, hx11⟩ := rp_expr_hdr_data_cases hRo hBad hex
          obtain ⟨hdry, ty, oy, htyLe, hoyLe, hney, hevy, htgy, hnoy, hcHy, harry, hcdy,
            _, _, _, _, hy5, hy67, hy8, _, hy10, hy11⟩ := rp_expr_hdr_data_cases hRo hBad hey
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hnex, hevx, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
          refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hney, hevy, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
          refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_obj_tag_ptr hTag hnex hevx hcHx hmOk' ?_; rw [htgx]
          refine wp_call_ro_obj_tag_ptr hTag hney hevy hcHy hmOk' ?_; rw [htgy]
          refine rp_cmp_ne_jnz (fun _ => hRet0) (fun hteqBv => ?_)
          have hteq : tx = ty := by
            have := congrArg BitVec.toNat hteqBv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at this; exact this
          subst hteq
          refine rp_cmp_ugt_jnz
            (fun hgt => absurd hgt (by simp [Nat.mod_eq_of_lt (by omega : tx < 2 ^ 32)]; omega))
            (fun _ => ?_)
          obtain ⟨Rdx, hmDx⟩ := rp_expr_eq_pair_data hoxLe hnox hcHx hcdx hmOk'
          obtain ⟨Rdy, hmDy⟩ := rp_expr_eq_pair_data hoyLe hnoy hcHy hcdy hmOk'
          apply wp_call_of_spec; apply hEData
          refine ⟨hdrx, ex.data, Rdx, hnex, hevx, hmDx, ?_⟩
          apply wp_call_of_spec; apply hEData
          refine ⟨hdry, ey.data, Rdy, hney, hevy, hmDy, ?_⟩
          refine rp_cmp_ne_jnz (fun _ => hRet0) (fun hdeq => ?_)
          by_cases hLf : tx ≤ 4 ∨ tx = 9
          · refine wp_join_group (fun _ m'' => m'' = m') (fun _ _ m'' hm'' => ?_) (fun _ hJlf => ?_)
            · subst m''
              apply wp_call_of_spec; apply hLeaf
              refine ⟨H, mOk, mBad, ex, ey, wsL', array64 pairsPtr wsE' ⋆ Fwl, hRo, hBad,
                hex, hey, ⟨hdrx, hcHx, htgx⟩, ⟨hdry, hcHy, htgy⟩, hLL, hLCap16,
                rp_expr_eq_leaf_perm1 hm',
                fun _ wsL'' m'' hLL'' _ hm'' => ?_⟩
              dsimp only
              refine rp_cmp_eq_jnz
                (fun _ => hFinish 0#32 wsE' wsL'' m'' hEL (hLL''.trans hLL) (Or.inl rfl)
                  (rp_expr_eq_leaf_perm2 hm''))
                (fun _ => ih (sp1, steps + 1#64, ()) m'' hstDec
                  ⟨hsp1Le, hstNextLe, wsE', wsL'', hEL, hLL''.trans hLL,
                    rp_expr_eq_leaf_perm2 hm'', hOkPop⟩)
            · rcases hLf with h4 | rfl
              · exact rp_cmp_ule_jnz (fun _ => hJlf () m' rfl)
                  (fun hgt => absurd hgt (by
                    simp [Nat.mod_eq_of_lt (by omega : tx < 2 ^ 32)]; omega))
              · exact rp_cmp_ule_jnz (fun hle => by simp at hle)
                  (fun _ => rp_cmp_eq_jnz (fun _ => hJlf () m' rfl) (fun hne => absurd rfl hne))
          have hNonLf : tx = 5 ∨ (tx = 6 ∨ tx = 7) ∨ tx = 8 ∨ tx = 10 ∨ tx = 11 := by omega
          have hne9 : BitVec.ofNat 32 tx ≠ 9#32 := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)] at this; change tx = 9 at this; omega
          clear hLf Rdx hmDx Rdy hmDy hdeq hteqBv hcHx hcHy hcdx hcdy
            htgx htgy hnox hnoy hoxLe hoyLe hnex hney hevx hevy hgtSp hgeSt
            hL0 hL1 hmA'
          refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ => ?_)
          refine rp_cmp_ule_jnz
            (fun hle => by simp [Nat.mod_eq_of_lt (by omega : tx < 2 ^ 32)] at hle; omega) (fun _ =>
            rp_cmp_eq_jnz (fun h => absurd h hne9) (fun _ => ?_))
          have hSetL : ∀ (ws : List (BitVec 64)) (i j : Nat) (a b : BitVec 64),
              ((ws.set i a).set j b).length = ws.length := fun _ _ _ _ _ => by simp
          rcases hNonLf with rfl | h67 | rfl | rfl | rfl
          · obtain ⟨fx, ax, rfl, hfx, hax⟩ := hx5 rfl
            obtain ⟨fy, ay, rfl, hfy, hay⟩ := hy5 rfl
            clear hx5 hx67 hx8 hx10 hx11 hy5 hy67 hy8 hy10 hy11 hOk
            refine rp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine rp_add_ugt_jnz (fun _ => hRet0) (fun hle2 => ?_)
            refine rp_push_pair_let hGet hm'
              (by simpa using rp_roArr0 harrx) (by simpa using rp_roArr0 harry)
              hSp11 hF0 ?_
            intro m1 hm1; dsimp only
            have hQ1 := hP1 hle2
            refine rp_push_pair_let hGet hm1
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrx))
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harry))
              (by rw [hSetL]; exact hQ1.1) hQ1.2.1 ?_
            intro m2 hm2
            exact ih (sp - 1 + 1 + 1, steps + 1, ()) m2 hstDec
              ⟨hQ1.2.2.1, hstNextLe, _, wsL', by rw [hSetL, hSetL, hEL], hLL, hm2,
               by have h1 := rp_exprOk_push1 hOkPop hSp11 hfx hfy
                  have h2 := rp_exprOk_push1 (hsp1Add1 ▸ h1)
                    (by rw [hSetL]; exact hQ1.2.2.2.2) hax hay
                  rwa [hQ1.2.2.2.1] at h2⟩
          · have hne5 : BitVec.ofNat 32 tx ≠ 5#32 := by rcases h67 with rfl | rfl <;> decide
            obtain ⟨nx, dx, bx, ux, rfl, hnx, hdx, hbx, hux⟩ := hx67 h67
            obtain ⟨ny, dy, by_, uy, rfl, hny, hdy, hby, huy⟩ := hy67 h67
            clear hx5 hx67 hx8 hx10 hx11 hy5 hy67 hy8 hy10 hy11 hOk
            refine rp_cmp_eq_jnz (fun h => absurd h hne5) (fun _ => ?_)
            refine wp_join_group (fun _ m'' => m'' = m') (fun _ _ m'' hm'' => ?_) (fun _ hJ67 => ?_)
            · subst m''
              refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hux) hmOk' ?_
              refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using huy) hmOk' ?_
              refine rp_cmp_ne_jnz (fun _ => hRet0) (fun _ => ?_)
              refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harrx) hmOk' ?_
              refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harry) hmOk' ?_
              apply wp_call_of_spec; apply hNeq
              refine ⟨H, mOk, mBad, array64 pairsPtr wsE' ⋆ (array64 lvlStk wsL' ⋆ Fwl),
                hnx, hny, by fperm hm', fun _ _ => ?_⟩
              dsimp only
              refine rp_cmp_eq_jnz (fun _ => hRet0) (fun _ => ?_)
              refine rp_add_ugt_jnz (fun _ => hRet0) (fun hle2 => ?_)
              refine rp_push_pair_let hGet hm'
                (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrx))
                (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harry))
                hSp11 hF0 ?_
              intro m1 hm1; dsimp only
              have hQ1 := hP1 hle2
              refine rp_push_pair_let hGet hm1
                (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harrx))
                (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harry))
                (by rw [hSetL]; exact hQ1.1) hQ1.2.1 ?_
              intro m2 hm2
              exact ih (sp - 1 + 1 + 1, steps + 1, ()) m2 hstDec
                ⟨hQ1.2.2.1, hstNextLe, _, wsL', by rw [hSetL, hSetL, hEL], hLL, hm2,
                 by have h1 := rp_exprOk_push1 hOkPop hSp11 hdx hdy
                    have h2 := rp_exprOk_push1 (hsp1Add1 ▸ h1)
                      (by rw [hSetL]; exact hQ1.2.2.2.2) hbx hby
                    rwa [hQ1.2.2.2.1] at h2⟩
            · rcases h67 with rfl | rfl
              · exact rp_cmp_eq_jnz (fun _ => hJ67 () m' rfl) (fun hne => absurd rfl hne)
              · exact rp_cmp_eq_jnz (fun h => by cases h)
                  (fun _ => rp_cmp_eq_jnz (fun _ => hJ67 () m' rfl) (fun hne => absurd rfl hne))
          · obtain ⟨nx, dx, vx, bx, ux, rfl, hnx, hdx, hvx, hbx, hux⟩ := hx8 rfl
            obtain ⟨ny, dy, vy, by_, uy, rfl, hny, hdy, hvy, hby, huy⟩ := hy8 rfl
            clear hx5 hx67 hx8 hx10 hx11 hy5 hy67 hy8 hy10 hy11 hOk
            refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ =>
              rp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)))
            refine rp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hux) hmOk' ?_
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using huy) hmOk' ?_
            refine rp_cmp_ne_jnz (fun _ => hRet0) (fun _ => ?_)
            refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harrx) hmOk' ?_
            refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harry) hmOk' ?_
            apply wp_call_of_spec; apply hNeq
            refine ⟨H, mOk, mBad, array64 pairsPtr wsE' ⋆ (array64 lvlStk wsL' ⋆ Fwl),
              hnx, hny, by fperm hm', fun _ _ => ?_⟩
            dsimp only
            refine rp_cmp_eq_jnz (fun _ => hRet0) (fun _ => ?_)
            refine rp_add_ugt_jnz (fun _ => hRet0) (fun hle3 => ?_)
            have hQ2 := hP2 hle3
            refine rp_push_pair_let hGet hm'
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrx))
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harry))
              hSp11 hF0 ?_
            intro m1 hm1; dsimp only
            have hQ1 := hP1 hQ2.1
            refine rp_push_pair_let hGet hm1
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harrx))
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harry))
              (by rw [hSetL]; exact hQ1.1) hQ1.2.1 ?_
            intro m2 hm2; dsimp only
            refine rp_push_pair_let hGet hm2
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr3 harrx))
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr3 harry))
              (by rw [hSetL, hSetL]; exact hQ2.2.1) hQ2.2.2.1 ?_
            intro m3 hm3
            exact ih (sp - 1 + 1 + 1 + 1, steps + 1, ()) m3 hstDec
              ⟨hQ2.2.2.2.1, hstNextLe, _, wsL', by rw [hSetL, hSetL, hSetL, hEL], hLL, hm3,
               by have h1 := rp_exprOk_push1 hOkPop hSp11 hdx hdy
                  have h2 := rp_exprOk_push1 (hsp1Add1 ▸ h1)
                    (by rw [hSetL]; exact hQ1.2.2.2.2) hvx hvy
                  have h2' := hQ2.2.2.2.2.1.symm ▸ h2
                  have h3 := rp_exprOk_push1 h2'
                    (by rw [hSetL, hSetL]; exact hQ2.2.2.2.2.2.2) hbx hby
                  rwa [hQ2.2.2.2.2.2.1] at h3⟩
          · obtain ⟨_, bx, rfl, hbx⟩ := hx10 rfl; obtain ⟨_, by_, rfl, hby⟩ := hy10 rfl
            clear hx5 hx67 hx8 hx10 hx11 hy5 hy67 hy8 hy10 hy11 hOk
            refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ =>
              rp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)))
            refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              rp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
            refine rp_add_ugt_jnz (fun _ => hRet0) (fun hle1 => ?_)
            refine rp_push_pair_let hGet hm'
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrx))
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harry))
              hSp11 hF0 ?_
            intro m1 hm1
            exact ih (sp - 1 + 1, steps + 1, ()) m1 hstDec
              ⟨hle1, hstNextLe, _, wsL', by rw [hSetL, hEL], hLL, hm1,
               hsp1Add1 ▸ rp_exprOk_push1 hOkPop hSp11 hbx hby⟩
          · obtain ⟨nx, ix, sx, rfl, hnx, hix, hsx⟩ := hx11 rfl
            obtain ⟨ny, iy, sy, rfl, hny, hiy, hsy⟩ := hy11 rfl
            clear hx5 hx67 hx8 hx10 hx11 hy5 hy67 hy8 hy10 hy11 hOk
            refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ =>
              rp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                rp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)))
            refine rp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              rp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                rp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
            refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harrx) hmOk' ?_
            refine wp_call_ro_ctor_get hGet (by simpa using rp_roArr0 harry) hmOk' ?_
            apply wp_call_of_spec; apply hNeq
            refine ⟨H, mOk, mBad, array64 pairsPtr wsE' ⋆ (array64 lvlStk wsL' ⋆ Fwl),
              hnx, hny, by fperm hm', fun _ _ => ?_⟩
            dsimp only
            refine rp_cmp_eq_jnz (fun _ => hRet0) (fun _ => ?_)
            refine wp_call_ro_ctor_get hGet
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harrx)) hmOk' ?_
            refine wp_call_ro_ctor_get hGet
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr1 harry)) hmOk' ?_
            apply wp_call_of_spec; apply hNatEq
            refine Or.inr ⟨mOk, mBad, array64 pairsPtr wsE' ⋆ (array64 lvlStk wsL' ⋆ Fwl),
              hix, hiy, by fperm hm', fun _ _ => ?_⟩
            dsimp only
            refine rp_cmp_eq_jnz (fun _ => hRet0) (fun _ => ?_)
            refine rp_add_ugt_jnz (fun _ => hRet0) (fun hle1 => ?_)
            refine rp_push_pair_let hGet hm'
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harrx))
              (roCell64_off (by simpa [BitVec.add_assoc] using rp_roArr2 harry))
              hSp11 hF0 ?_
            intro m1 hm1
            exact ih (sp - 1 + 1, steps + 1, ()) m1 hstDec
              ⟨hle1, hstNextLe, _, wsL', by rw [hSetL, hEL], hLL,
               hm1, hsp1Add1 ▸ rp_exprOk_push1 hOkPop hSp11 hsx hsy⟩

private theorem rp_sub_filt {xs : List Fn} (p : Fn → Bool) {ys : List Fn}
    (h : xs.filter p = ys) : List.Sublist ys xs := h ▸ List.filter_sublist

private theorem rp_wpHook_sub_rtCoreEnv {fs : List Fn} (h : List.Sublist fs lkWpHookMod.fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact ((List.nil_sublist _).append h).trans (List.sublist_append_left _ _)

private theorem rp_wpHook_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hnd f hf hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hspec rfl xs m Q X hs)

local macro "rp_mem_spec" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-- Lift all `DriverRoPinBase` safe-miss callees (`is_ptr`, `obj_tag`, `ctor_get`, `ctor_get_u8`,
`nat_eq`, `name_eq`, `list_name_eq`, `expr_eq`) directly into `sfCanonΓL1`. -/
theorem sfCanonΓL1_has_ro_pin_base_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    let Γ := sfCanonΓL1 lkSfRtLiveMod ro
    Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec ∧
    Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec ∧
    Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec ∧
    Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec ∧
    Γ.Has "lk_ro_nat_eq" lkRoNatEqSafeSpec ∧
    Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec ∧
    Γ.Has "lk_ro_list_name_eq" rpListNameEqSafeSpec ∧
    Γ.Has "lk_ro_expr_eq" rpExprEqSafeSpec := by
  have hBaseW : List.Sublist [lk_ro_is_scalar, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_ctor_get_u8, lk_ro_mpz_valid, lk_ro_string_eq, lk_ro_name_hash, lk_ro_expr_data]
      lkWpHookMod.fns :=
    rp_sub_filt (fun f => f.name == "lk_ro_is_scalar" || f.name == "lk_ro_is_ptr" ||
      f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_ctor_get_u8" ||
      f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_string_eq" || f.name == "lk_ro_name_hash" ||
      f.name == "lk_ro_expr_data")
      (by t_kernel_rfl)
  have hmemC : ∀ {s}, s ∈ lkHookCodecSpecs → s ∈ lkWpHookFullSpecs := fun h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ h))))
  have hmemE : ∀ {s}, s ∈ lkHookEnvSpecs → s ∈ lkWpHookFullSpecs := fun h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ h))))
  have hIsSc := rp_wpHook_has ro hnd lk_ro_is_scalar lkRoIsScalarSpec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hIsPtr := rp_wpHook_has ro hnd lk_ro_is_ptr lkRoIsPtrSpec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hTag := rp_wpHook_has ro hnd lk_ro_obj_tag lkRoObjTagSpec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hGet := rp_wpHook_has ro hnd lk_ro_ctor_get lkRoCtorGetSpec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hGet8 := rp_wpHook_has ro hnd lk_ro_ctor_get_u8 lkRoCtorGetU8Spec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hMpzV := rp_wpHook_has ro hnd lk_ro_mpz_valid lkRoMpzValidSpec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hStrEq := rp_wpHook_has ro hnd lk_ro_string_eq lkRoStringEqSpec
    (hBaseW.subset (by simp)) (hmemC (by rp_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hNmHash := rp_wpHook_has ro hnd lk_ro_name_hash lkRoNameHashSpec
    (hBaseW.subset (by simp)) (hmemE (by rp_mem_spec lkHookEnvSpecs)) (by t_kernel_rfl)
  have hEData := rp_wpHook_has ro hnd lk_ro_expr_data lkRoExprDataSpec
    (hBaseW.subset (by simp)) (hmemE (by rp_mem_spec lkHookEnvSpecs)) (by t_kernel_rfl)
  have hNatEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_nat_eq" lkRoNatEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_scalar, lk_ro_mpz_valid]) (f := lk_ro_nat_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_scalar" ||
        f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_nat_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_nat_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ro_nat_eq_safe_wp _ hIsSc hMpzV xs m Q _ hs)
  have hLast : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_last_part_eq"
      lkRoNameLastPartEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_nat_eq, lk_ro_string_eq]) (f := lk_ro_name_last_part_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_nat_eq" ||
        f.name == "lk_ro_string_eq" || f.name == "lk_ro_name_last_part_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_last_part_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ro_name_last_part_eq_safe_wp _ hIsPtr hTag hGet hNatEq hStrEq
        xs m Q _ hs)
  have hNeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_ctor_get, lk_ro_name_hash,
      lk_ro_name_last_part_eq]) (f := lk_ro_name_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_hash" ||
        f.name == "lk_ro_name_last_part_eq" || f.name == "lk_ro_name_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ro_name_eq_safe_wp _ hIsPtr hGet hNmHash hLast xs m Q _ hs)
  have hLNeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_list_name_eq" rpListNameEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_name_eq]) (f := lk_ro_list_name_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" ||
        f.name == "lk_ro_list_name_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_list_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_list_name_eq_safe_wp _ hIsPtr hTag hGet hNeq xs m Q _ hs)
  have hLvlEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_level_eq_buf" rpLevelEqBufSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_name_eq]) (f := lk_ro_level_eq_buf)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" ||
        f.name == "lk_ro_level_eq_buf") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_level_eq_buf_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_level_eq_buf_safe_wp _ hIsPtr hTag hGet hNeq xs m Q _ hs)
  have hLLvlEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_list_level_eq_buf"
      rpListLevelEqBufSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_level_eq_buf]) (f := lk_ro_list_level_eq_buf)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_level_eq_buf" || f.name == "lk_ro_list_level_eq_buf") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_list_level_eq_buf_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_list_level_eq_buf_safe_wp _ hIsPtr hTag hGet hLvlEq xs m Q _ hs)
  have hLitEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_lit_eq" rpLitEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_nat_eq, lk_ro_string_eq]) (f := lk_ro_lit_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_nat_eq" ||
        f.name == "lk_ro_string_eq" || f.name == "lk_ro_lit_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_lit_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_lit_eq_safe_wp _ hIsPtr hTag hGet hNatEq hStrEq xs m Q _ hs)
  have hLeaf : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_expr_leaf_eq" rpExprLeafEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_ctor_get, lk_ro_nat_eq, lk_ro_name_eq,
      lk_ro_level_eq_buf, lk_ro_list_level_eq_buf, lk_ro_lit_eq]) (f := lk_ro_expr_leaf_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_ctor_get" ||
        f.name == "lk_ro_nat_eq" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_level_eq_buf" ||
        f.name == "lk_ro_list_level_eq_buf" || f.name == "lk_ro_lit_eq" ||
        f.name == "lk_ro_expr_leaf_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_expr_leaf_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_expr_leaf_eq_safe_wp _ hGet hNatEq hNeq hLvlEq hLLvlEq hLitEq
        xs m Q _ hs)
  have hEeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_expr_eq" rpExprEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_ctor_get_u8, lk_ro_nat_eq, lk_ro_name_eq, lk_ro_expr_data, lk_ro_expr_leaf_eq])
      (f := lk_ro_expr_eq)
      (rp_wpHook_sub_rtCoreEnv (rp_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_ctor_get_u8" ||
        f.name == "lk_ro_nat_eq" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_expr_data" ||
        f.name == "lk_ro_expr_leaf_eq" || f.name == "lk_ro_expr_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_expr_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rp_expr_eq_safe_wp _ hIsPtr hTag hGet hGet8 hNatEq hNeq hEData hLeaf
        xs m Q _ hs)
  exact ⟨hIsPtr, hTag, hGet, hGet8, hNatEq, hNeq, hLNeq, hEeq⟩

end

#assert_std3 rpListNameEqSafeSpec
#assert_std3 rpExprEqSafeSpec
#assert_std3 sfCanonΓL1_has_ro_pin_base_safe


end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoPinBase
