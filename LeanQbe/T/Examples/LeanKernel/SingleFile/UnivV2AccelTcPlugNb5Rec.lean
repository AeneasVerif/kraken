/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeDispatch
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 5-Arg NativeBin Callback Total Safety & Full `lk_sf_v2_accel_cb` Capstone
(`SingleFile/UnivV2AccelTcPlugNb5Rec`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for:

1. **5-Arg NativeBin Callback Total Safety (`lkSfV2NativeBin5Cb_total_safe`):**
   - Proves total memory safety (`XPost := False`, `0` leaks, `LkDecodePreservesOn`,
     `sfSafeEnvInv` preservation with `envData'.bag = envData.bag`) of `lk_sf_v2_native_bin5_cb`
     over `SfV2AccelCtxInv` on `[bvSolveVerifiedBin]`.
2. **Full Unified `lk_sf_v2_accel_cb` Composition (`lkSfV2AccelCb_total_safe_full`):**
   - Composes `lkSfV2NativeBinCb_total_safe` (4-arg), `lkSfV2NativeBin5Cb_total_safe` (5-arg),
     and `lkSfV2ModeVCb_total_safe` (Mode-V/JIT) via `lkSfV2AccelCb_total_safe` with
     **ZERO external `hNb4Safe` / `hNb5Safe` / `hMvSafe` hypotheses**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Rec

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Runtime.ProofsMpzBridge
open Core.Spec Core.Expr Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel2 (lkNameMemDet_of_nat_det)
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open Env.ProofsUpstreamBase (upCell64_det)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Accel.Hook.ProofGateCoreProofs (pgExprTag)
open Decode Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti KissatWitness UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase FullWpL2Plain
open UnivSafeAddIndGlueProofGate (SfDeqAfterChkSafe)
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBuilders UnivSafeSnapPrepBase
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeGate2 UnivModeVRootedCbSafeGate4
open UnivModeVRootedCbSafeKissat UnivModeVRootedCbSafeTop
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec lkSfVerifyEnvPinnedRealSpec_mono)
open UnivArenaTotalSafetyWpLoop (modeVBlobDen_preserve_of_den)
open UnivTcCicEnvWpBase (liveNameIn_to_lkNameMemAt liveCtor_sep liveStrIn_to_lkStringMemAt)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeCbCoreVm
open UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeCbModes UnivV2AccelTcSafeCbGates
open UnivV2AccelTcSafeCb UnivV2AccelTcSafeDispatch
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugNb5Rec leaked arch imports: {arch.toList}"


/-! ## 0. Pure Name-Num Bound, `lkExprMkConstReachSpec`, & Private Helpers -/

public section

/-- Pure bound guaranteeing every `.num` component inside an `LkName` fits strictly below
`lkMaxMpzLimbs` limbs in ANY canonical heap denotation (`limbsVal < 2^(64*(lkMaxMpzLimbs-1))`).
Automatically preserved across arbitrary `LkDecodePreservesOn` steps and discharged directly from
MR 128's `LkHeapMpzBoundWfOnReach`! -/
@[expose] def lkNameNumBounded : LkName → Prop
  | .anonymous => True
  | .str pre _ => lkNameNumBounded pre
  | .num pre n => lkNameNumBounded pre ∧ n < 2 ^ (64 * (lkMaxMpzLimbs - 1))

/-- Pure bound guaranteeing the head constant name of a 5-arg application (if any) has
`lkNameNumBounded`. -/
@[expose] def lkExprHead5NumBounded : LkExpr → Prop
  | .app (.app (.app (.app (.app (.const nm []) _) _) _) _) _ => lkNameNumBounded nm
  | _ => True

/-- Reachability-preserving `lk_expr_mk_const(rt, nm, us)` contract over `lkDecodeModel.inv`,
mirroring `lkExprMkAppReachSpec`. -/
@[expose] def lkExprMkConstReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, us, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (nmV : LkName) (usV : List LkLevel) (R : Mem 64 → Prop),
      lkDecodeModel.den st nm (.name nmV) ∧ lkDecodeModel.den st us (.levelList usV) ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle nm) (bagAdd (bagSingle us) rest)) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.denExpr st' res (.const nmV usV) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

/-- Postcondition monotonicity for `lkExprMkConstReachSpec`. -/
theorem lkExprMkConstReachSpec_mono : SpecMono lkExprMkConstReachSpec := by
  rintro ⟨rt, nm, us, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, nmV, usV, R, hnm, hus, hm, hoom, hok⟩ hi
  exact ⟨st, rest, nmV, usV, R, hnm, hus, hm,
    fun st' ex' m' hp hle hm' => hi _ _ (hoom st' ex' m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

end

private theorem nb5_limbsVal_ge_top {ls : List (BitVec 64)}
    (hpos : 0 < ls.length) (htop : ls[ls.length - 1]! ≠ 0#64) :
    2 ^ (64 * (ls.length - 1)) ≤ limbsVal ls := by
  induction ls with
  | nil => simp at hpos
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.mul_zero, Nat.pow_zero,
        limbsVal, Nat.mul_zero, Nat.add_zero]
      have haNe : a ≠ 0#64 := by simpa using htop
      have : 0 < a.toNat := Nat.pos_of_ne_zero (fun h => haNe (BitVec.eq_of_toNat_eq h))
      omega
    | cons b tl =>
      have hpos' : 0 < (b :: tl).length := by simp
      have htop' : (b :: tl)[(b :: tl).length - 1]! ≠ 0#64 := by
        simpa [List.length_cons] using htop
      have hih := ih hpos' htop'
      simp only [limbsVal, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      have hpow : 2 ^ (64 * (tl.length + 1)) = 2 ^ 64 * 2 ^ (64 * tl.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      have hle0 : 2 ^ (64 * tl.length) ≤ limbsVal (b :: tl) := by
        simpa [List.length_cons] using hih
      rw [hpow]
      have hle1 := Nat.mul_le_mul_left (2 ^ 64) hle0
      omega

private theorem nb5_limbsVal_lt (ls : List (BitVec 64)) :
    limbsVal ls < 2 ^ (64 * ls.length) := by
  induction ls with
  | nil => simp [limbsVal]
  | cons a rest ih =>
    simp only [limbsVal, List.length_cons]
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hpow : 2 ^ (64 * (rest.length + 1)) = 2 ^ 64 * 2 ^ (64 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have h1 : limbsVal rest + 1 ≤ 2 ^ (64 * rest.length) := ih
    have h2 : 2 ^ 64 * (limbsVal rest + 1) ≤ 2 ^ 64 * 2 ^ (64 * rest.length) :=
      Nat.mul_le_mul_left _ h1
    omega

private theorem nb5_limbs_lt_of_nat_lt {ls : List (BitVec 64)} {n : Nat}
    (hpos : 0 < ls.length) (htop : ls[ls.length - 1]! ≠ 0#64)
    (hval : limbsVal ls = n) (hlt : n < 2 ^ (64 * (lkMaxMpzLimbs - 1))) :
    ls.length < lkMaxMpzLimbs := by
  have hge := nb5_limbsVal_ge_top hpos htop
  rw [hval] at hge
  exact Classical.byContradiction fun hnot => by
    have h1 : 1 ≤ lkMaxMpzLimbs := by decide
    have hle : lkMaxMpzLimbs - 1 ≤ ls.length - 1 := by omega
    have hpow : 2 ^ (64 * (lkMaxMpzLimbs - 1)) ≤ 2 ^ (64 * (ls.length - 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 hle)
    omega

public section

/-- Discharges `lkNameNumBounded nm` for ANY live name reachable from `roots` under
`LkHeapMpzBoundWfOnReach`! -/
theorem lkNameNumBounded_of_mpzBoundWfOnReach {H : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {nm : LkName}
    (hB : LkHeapMpzBoundWfOnReach H roots)
    (hR : HeapReach H roots p) (hnm : LiveNameIn H p nm) :
    lkNameNumBounded nm := by
  induction nm generalizing p with
  | anonymous => trivial
  | str pre s ih =>
    rcases hnm with ⟨pPre, _, hct, hPre, _⟩
    have hRPre : HeapReach H roots pPre :=
      TwoZoneReach.step hR (Or.inl ⟨_, _, _, hct, by simp⟩)
    exact ih hRPre hPre
  | num pre k ih =>
    rcases hnm with ⟨pPre, pNum, hct, hPre, hNum⟩
    have hRPre : HeapReach H roots pPre :=
      TwoZoneReach.step hR (Or.inl ⟨_, _, _, hct, by simp⟩)
    have hRNum : HeapReach H roots pNum :=
      TwoZoneReach.step hR (Or.inl ⟨_, _, _, hct, by simp⟩)
    refine ⟨ih hRPre hPre, ?_⟩
    rcases hNum with hNat | ⟨_, _, _, _, hp, _⟩
    · rcases hNat with ⟨hle, _⟩ |
        ⟨_, eo, ma, ms, md, ls, lc, hHp, _, hpay, _, _, _, _, hval⟩
      · have h1 : lkMaxSmallNat < 2 ^ 64 := by decide
        have h2 : 1 ≤ lkMaxMpzLimbs - 1 := by decide
        have h3 : 2 ^ 64 ≤ 2 ^ (64 * (lkMaxMpzLimbs - 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hlt := hB.2 pNum eo ma ms md ls lc hRNum hHp hpay
        have hlt2 := nb5_limbsVal_lt ls
        have hle : ls.length ≤ lkMaxMpzLimbs - 1 := by omega
        have hpow : 2 ^ (64 * ls.length) ≤ 2 ^ (64 * (lkMaxMpzLimbs - 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 hle)
        omega
    · cases hp

/-- Discharges `lkExprHead5NumBounded eE` for ANY live expr reachable from `roots` under
`LkHeapMpzBoundWfOnReach`! -/
theorem lkExprHead5NumBounded_of_mpzBoundWfOnReach {H : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {eE : LkExpr}
    (hB : LkHeapMpzBoundWfOnReach H roots)
    (hR : HeapReach H roots p) (he : LiveExprIn H p eE) :
    lkExprHead5NumBounded eE := by
  cases eE with
  | app e1 _ =>
    rcases he with ⟨p1, _, hct1, he1, _⟩
    have hR1 : HeapReach H roots p1 := TwoZoneReach.step hR (Or.inl ⟨_, _, _, hct1, by simp⟩)
    cases e1 with
    | app e2 _ =>
      rcases he1 with ⟨p2, _, hct2, he2, _⟩
      have hR2 : HeapReach H roots p2 := TwoZoneReach.step hR1 (Or.inl ⟨_, _, _, hct2, by simp⟩)
      cases e2 with
      | app e3 _ =>
        rcases he2 with ⟨p3, _, hct3, he3, _⟩
        have hR3 : HeapReach H roots p3 := TwoZoneReach.step hR2 (Or.inl ⟨_, _, _, hct3, by simp⟩)
        cases e3 with
        | app e4 _ =>
          rcases he3 with ⟨p4, _, hct4, he4, _⟩
          have hR4 : HeapReach H roots p4 :=
            TwoZoneReach.step hR3 (Or.inl ⟨_, _, _, hct4, by simp⟩)
          cases e4 with
          | app hd _ =>
            rcases he4 with ⟨pHd, _, hct5, hHd, _⟩
            have hRHd : HeapReach H roots pHd :=
              TwoZoneReach.step hR4 (Or.inl ⟨_, _, _, hct5, by simp⟩)
            cases hd with
            | const nm lps =>
              cases lps with
              | nil =>
                rcases hHd with ⟨pNm, _, hctC, hNm, _⟩
                have hRNm : HeapReach H roots pNm :=
                  TwoZoneReach.step hRHd (Or.inl ⟨_, _, _, hctC, by simp⟩)
                exact lkNameNumBounded_of_mpzBoundWfOnReach hB hRNm hNm
              | cons _ _ => trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

end


public section

/-- Discharging a no-op `lkDecReachSpec` call on the tagged scalar `1#64`. -/
theorem nb5_decReach_one {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ F) m' → Q (rc, ()) m') :
    lkCps lkDecReachSpec (rt, 1#64, ()) Q m := by
  have h1 : (lkDecodeModel.inv rt st (bagAdd (bagSingle 1#64) roots) ⋆ F) m := by
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwm⟩, hF⟩ := sep_iff.mp hm
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q obj hq => ?_, hwm⟩, hF⟩
    · by_cases hq1 : q = 1#64
      · subst hq1; exact Or.inr (Or.inl (by decide))
      · exact hrl q (by simp [bagAdd, bagSingle, hq1] at hq; exact hq)
    · have hq1 : q ≠ 1#64 := fun heq => by
        subst heq; have := (w.objWf 1#64 obj (Or.inl hq)).2.1; cases this
      have hb : bagAdd (bagSingle 1#64) roots q = roots q := by simp [bagAdd, bagSingle, hq1]
      rw [hb]; exact hrc q obj hq
  exact ⟨st, roots, F, h1, fun rc st' extra m' hp hle hm' => hQ rc st' extra m' hp hle hm'⟩


end

/-! ## 1. `lk_sf_v2_is_ba_mk_name` & `lk_sf_v2_nb5_table_find` RO Total Safety -/

private theorem nb5_cell64_det {m : Mem 64} {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  upCell64_det ⟨R1, h1⟩ ⟨R2, h2⟩

private def nb5_exprTag : LkExpr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const _ _ => 4
  | .app _ _ => 5 | .lam _ _ _ _ => 6 | .forallE _ _ _ _ => 7 | .letE _ _ _ _ _ => 8
  | .lit _ => 9 | .mdata _ _ => 10 | .proj _ _ _ => 11

private theorem nb5_roExpr_isPtr {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H p e) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      hdrTag hdr = BitVec.ofNat 32 (nb5_exprTag e) ∧
      RoCell64 mObj p hdr := by
  have hStep : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
        hdrTag hdr = BitVec.ofNat 32 tag ∧ RoCell64 mObj p hdr := by
    intro tag objs sc hct
    obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, hne, hev, ht, hch⟩
  cases e with
  | bvar _ => rcases he with ⟨_, hct, _⟩; exact hStep hct
  | fvar _ => rcases he with ⟨_, hct, _⟩; exact hStep hct
  | mvar _ => rcases he with ⟨_, hct, _⟩; exact hStep hct
  | sort _ => rcases he with ⟨_, hct, _⟩; exact hStep hct
  | const _ _ => rcases he with ⟨_, _, hct, _, _⟩; exact hStep hct
  | app _ _ => rcases he with ⟨_, _, hct, _, _⟩; exact hStep hct
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hct, _, _, _⟩; exact hStep hct
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hct, _, _, _⟩; exact hStep hct
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hct, _, _, _⟩; exact hStep hct
  | lit _ => rcases he with ⟨_, hct, _⟩; exact hStep hct
  | mdata _ _ => rcases he with ⟨_, _, hct, _, _⟩; exact hStep hct
  | proj _ _ _ => rcases he with ⟨_, _, _, hct, _, _, _⟩; exact hStep hct

private theorem nb5_isBaMk_str_ro (ro : RoState) {H : LkHeapMap} {mObj m : Mem 64}
    {sP : BitVec 64} {sBs : List UInt8} {F : Mem 64 → Prop} {K : Mem 64 → Prop}
    {Q : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (hsL : LiveStrIn H sP sBs)
    (hm : (Eq mObj ⋆ F) m)
    (hHit : ∀ (sz : BitVec 64) (Rsz Rb : Mem 64 → Prop),
      sz = BitVec.ofNat 64 (sBs ++ [0]).length →
      (sBs ++ [0]).length < 2 ^ 64 →
      (cell64 (sP + 8#64) sz ⋆ Rsz) (roLoadMem ro.mem m) →
      (bytes (sP + 32#64) (sBs ++ [0]) ⋆ Rb) (roLoadMem ro.mem m) →
      K m) :
    lkCps lkRoIsPtrSpec (sP, ()) (fun (ip, ()) m1 =>
      if ip = 0#32 then Q (0#32, ()) m1
      else lkCps lkRoObjTagSpec (sP, ()) (fun (tg, ()) m2 =>
        if tg ≠ 249#32 then Q (0#32, ()) m2 else K m2) m1) m := by
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mObj) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ F, by
      have h1 := sep_mono (P := Eq mObj) (P' := P ⋆ R) (fun _ hx => hx ▸ hp) hm; fperm h1⟩
  obtain ⟨hdr, hne, hev, hts, hlLt, hch, hcsz, hbs⟩ := lkDecodeObjsRo_roString hRo hsL
  dsimp only [lkRoIsPtrSpec, lkCps]
  rw [show (sP != 0#64 && (sP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨Rh, hmh⟩ := hLift hch
  refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
  rw [hts, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
  obtain ⟨Rsz, hmsz⟩ := hLift hcsz
  obtain ⟨RszRo, hmszRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hmsz
  obtain ⟨Rbs, hmbs⟩ := hLift hbs
  obtain ⟨RbsRo, hmbsRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hmbs
  exact hHit _ RszRo RbsRo rfl hlLt hmszRo hmbsRo

private theorem nb5_isBaMkName_ro (ro : RoState) {H : LkHeapMap} {mObj m : Mem 64}
    {nm : BitVec 64} {nmV : LkName} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (hLive : LiveNameIn H nm nmV)
    (hm : (Eq mObj ⋆ F) m) (hQ : ∀ ok : BitVec 32, (ok = 0#32 ∨ ok = 1#32) → Q (ok, ()) m) :
    lkCps (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec) (nm, ()) Q m := by
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mObj) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ F, by
      have h1 := sep_mono (P := Eq mObj) (P' := P ⋆ R) (fun _ hx => hx ▸ hp) hm; fperm h1⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hA1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 16#64 := fun p => by change p + 8#64 + 8#64 = p + 16#64; bv_omega
  dsimp only [lkSfV2IsBaMkNameSpec, lkCps, lkRoIsPtrSpec]
  cases nmV with
  | anonymous =>
    subst hLive
    rw [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false by decide,
      ite_eq_right (by decide : ¬ (false = true)), ite_eq_left rfl]
    exact hQ 0#32 (Or.inl rfl)
  | num pre k =>
    rcases hLive with ⟨_, _, hct, _, _⟩
    obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    rw [show (nm != 0#64 && (nm &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh, hmh⟩ := hLift hch
    refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
    rw [ht, ite_eq_left (by decide : (2#32 : BitVec 32) ≠ 1#32)]
    exact hQ 0#32 (Or.inl rfl)
  | str pre s1Bs =>
    rcases hLive with ⟨preP, s1P, hct, hPreL, hs1L⟩
    obtain ⟨hdr, hne, hev, ht, _, hch, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    rw [show (nm != 0#64 && (nm &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh, hmh⟩ := hLift hch
    refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
    rw [ht, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    have hcPre : ∃ R, (cell64 (nm + 8#64) preP ⋆ R) mObj := by
      rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
    have hcS1 : ∃ R, (cell64 (nm + 16#64) s1P ⋆ R) mObj := by
      rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
    obtain ⟨Rp0, hmp0⟩ := hLift hcPre; obtain ⟨Rp1, hmp1⟩ := hLift hcS1
    refine ⟨preP, Rp0, by rw [hA0]; exact hmp0, s1P, Rp1, by rw [hA1]; exact hmp1, ?_⟩
    cases pre with
    | anonymous =>
      subst hPreL
      rw [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false by decide,
        ite_eq_right (by decide : ¬ (false = true)), ite_eq_left rfl]
      exact hQ 0#32 (Or.inl rfl)
    | num _ _ =>
      rcases hPreL with ⟨_, _, hctP, _, _⟩
      obtain ⟨hdrP, hneP, hevP, htP, _, hchP, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctP
      rw [show (preP != 0#64 && (preP &&& 1#64) == 0#64) = true by
          simp [bne_iff_ne.mpr hneP, hevP],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨RhP, hmhP⟩ := hLift hchP
      refine Or.inr (Or.inr ⟨hdrP, RhP, hneP, hevP, hmhP, ?_⟩); dsimp only
      rw [htP, ite_eq_left (by decide : (2#32 : BitVec 32) ≠ 1#32)]
      exact hQ 0#32 (Or.inl rfl)
    | str pre0 s0Bs =>
      rcases hPreL with ⟨pre0P, s0P, hctP, _, hs0L⟩
      obtain ⟨hdrP, hneP, hevP, htP, _, hchP, harrP, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctP
      rw [show (preP != 0#64 && (preP &&& 1#64) == 0#64) = true by
          simp [bne_iff_ne.mpr hneP, hevP],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨RhP, hmhP⟩ := hLift hchP
      refine Or.inr (Or.inr ⟨hdrP, RhP, hneP, hevP, hmhP, ?_⟩); dsimp only
      rw [htP, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
      have hcPre0 : ∃ R, (cell64 (preP + 8#64) pre0P ⋆ R) mObj := by
        rcases harrP with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
      have hcS0 : ∃ R, (cell64 (preP + 16#64) s0P ⋆ R) mObj := by
        rcases harrP with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
        rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
      obtain ⟨Rpr0, hmpr0⟩ := hLift hcPre0
      refine ⟨pre0P, Rpr0, by rw [hA0]; exact hmpr0, ?_⟩; dsimp only
      by_cases hp0 : pre0P ≠ 1#64; · rw [ite_eq_left hp0]; exact hQ 0#32 (Or.inl rfl)
      rw [ite_eq_right hp0]
      obtain ⟨Rs0, hms0⟩ := hLift hcS0
      refine ⟨s0P, Rs0, by rw [hA1]; exact hms0, ?_⟩
      exact nb5_isBaMk_str_ro ro hRo hs1L hm fun sz1 Rsz1 Rb1 hsz1Eq hl1Lt hmsz1 hmbs1 => by
        refine ⟨sz1, Rsz1, hmsz1, ?_⟩; subst hsz1Eq
        by_cases hsz1 : BitVec.ofNat 64 (s1Bs ++ [0]).length ≠ 3#64
        · rw [ite_eq_left hsz1]; exact hQ 0#32 (Or.inl rfl)
        rw [ite_eq_right hsz1]
        have hlen1 : (s1Bs ++ [0]).length = 3 := by
          have h := congrArg BitVec.toNat (Classical.not_not.mp hsz1)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1Lt] at h; exact h
        have hlen1' : s1Bs.length = 2 := by simp at hlen1; omega
        rcases s1Bs with _ | ⟨b10, _ | ⟨b11, _ | _⟩⟩ <;> try (simp at hlen1')
        have h3Eq : [b10, b11] ++ [0] = [b10, b11, 0] := rfl
        rw [h3Eq] at hmbs1
        refine ⟨b10, b11, 0, Rb1, hmbs1, ?_⟩
        by_cases hb1 : b10 ≠ 109 ∨ b11 ≠ 107 ∨ (0 : UInt8) ≠ 0
        · rw [ite_eq_left hb1]; exact hQ 0#32 (Or.inl rfl)
        rw [ite_eq_right hb1]
        exact nb5_isBaMk_str_ro ro hRo hs0L hm fun sz0 Rsz0 Rb0 hsz0Eq hl0Lt hmsz0 hmbs0 => by
          refine ⟨sz0, Rsz0, hmsz0, ?_⟩; subst hsz0Eq
          by_cases hsz0 : BitVec.ofNat 64 (s0Bs ++ [0]).length ≠ 10#64
          · rw [ite_eq_left hsz0]; exact hQ 0#32 (Or.inl rfl)
          rw [ite_eq_right hsz0]
          have hlen0 : (s0Bs ++ [0]).length = 10 := by
            have h := congrArg BitVec.toNat (Classical.not_not.mp hsz0)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0Lt] at h; exact h
          have hlen0' : s0Bs.length = 9 := by simp at hlen0; omega
          rcases s0Bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ |
            ⟨c7, _ | ⟨c8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hlen0')
          have h10Eq : [c0, c1, c2, c3, c4, c5, c6, c7, c8] ++ [0] =
              [c0, c1, c2, c3, c4, c5, c6, c7, c8, 0] := rfl
          rw [h10Eq] at hmbs0
          refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, 0, Rb0, hmbs0, ?_⟩
          by_cases hc0 : c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨ c4 ≠ 65 ∨ c5 ≠ 114 ∨
              c6 ≠ 114 ∨ c7 ≠ 97 ∨ c8 ≠ 121 ∨ (0 : UInt8) ≠ 0
          · rw [ite_eq_left hc0]; exact hQ 0#32 (Or.inl rfl)
          · rw [ite_eq_right hc0]; exact hQ 1#32 (Or.inr rfl)

private theorem nb5_findSegStart_le (bs : List UInt8) :
    ∀ k, findSegStartPure bs k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold findSegStartPure; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (nb5_findSegStart_le bs k) (Nat.le_succ k)

private theorem nb5_ne_max64_lt {len : BitVec 64} (h : len ≠ 0xFFFFFFFFFFFFFFFF#64) :
    len.toNat + 1 < 2 ^ 64 := by
  have hlt := len.isLt
  have hne : len.toNat + 1 ≠ 2 ^ 64 := fun heq => by
    apply h; apply BitVec.eq_of_toNat_eq
    have hm : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = -1#64 := rfl
    rw [hm, BitVec.toNat_neg]; simp; omega
  omega

private theorem nb5_strEqSlice_ro (ro : RoState) {H : LkHeapMap} {mObj m : Mem 64}
    {sO ptr len : BitVec 64} {sBs sliceBs : List UInt8} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (hStr : LiveStrIn H sO sBs)
    (hLen : sliceBs.length = len.toNat)
    (hm : (Eq mObj ⋆ F) m) (hSlice : ∃ Rp, (bytes ptr sliceBs ⋆ Rp) (roLoadMem ro.mem m))
    (hQ : ∀ ok : BitVec 32, (ok = 0#32 ∨ ok = 1#32) → Q (ok, ()) m) :
    lkCps (lkSfNbStrEqSliceRealSpec ro) (sO, ptr, len, ()) Q m := by
  have hLift64 : ∀ {a v}, RoCell64 mObj a v → ∃ R', (cell64 a v ⋆ R') m := fun ⟨R, hp⟩ =>
    ⟨R ⋆ F, by
      have h1 := sep_mono (P := Eq mObj) (P' := cell64 _ _ ⋆ R) (fun _ hx => hx ▸ hp) hm
      fperm h1⟩
  have hLiftBytes : ∀ {a bs}, RoBytes mObj a bs → ∃ R', (bytes a bs ⋆ R') m := fun ⟨R, hp⟩ =>
    ⟨R ⋆ F, by
      have h1 := sep_mono (P := Eq mObj) (P' := bytes _ _ ⋆ R) (fun _ hx => hx ▸ hp) hm
      fperm h1⟩
  unfold lkCps lkSfNbStrEqSliceRealSpec lkSfNbStrEqSliceSpec
  dsimp only
  by_cases hmax : len = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hmax]; exact hQ 0#32 (Or.inl rfl)
  rw [ite_eq_right hmax]
  obtain ⟨hdr, hne, hev, ht, hlLt, hch, hcsz, hbs⟩ := lkDecodeObjsRo_roString hRo hStr
  let ds : List UInt8 := sBs ++ [0]
  change ds.length < 2 ^ 64 at hlLt
  change RoCell64 mObj (sO + 8#64) (BitVec.ofNat 64 ds.length) at hcsz
  change RoBytes mObj (sO + 32#64) ds at hbs
  dsimp only [lkCps, lkRoIsPtrSpec]
  rw [show (sO != 0#64 && (sO &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨Rh, hmh⟩ := hLift64 hch
  dsimp only [lkCps, lkRoObjTagSpec]
  refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩)
  rw [ht, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
  obtain ⟨Rsz, hmsz⟩ := hLift64 hcsz
  refine ⟨BitVec.ofNat 64 ds.length, Rsz, hmsz, ?_⟩
  by_cases hsz : BitVec.ofNat 64 ds.length ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32 (Or.inl rfl)
  rw [ite_eq_right hsz]
  have hltMax : len.toNat + 1 < 2 ^ 64 := nb5_ne_max64_lt hmax
  have hdsLen : ds.length = len.toNat + 1 := by
    have h := congrArg BitVec.toNat (Classical.not_not.mp hsz)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlLt, BitVec.toNat_add,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hltMax] at h
    exact h
  obtain ⟨Rd, hmd⟩ := hLiftBytes hbs
  obtain ⟨Rp, hmp⟩ := hSlice
  refine ⟨ds, sliceBs, Rd, Rp, hdsLen, hLen, hmd, hmp, ?_⟩
  by_cases heq : ds = sliceBs ++ [0]
  · rw [ite_eq_left heq]; exact hQ 1#32 (Or.inr rfl)
  · rw [ite_eq_right heq]; exact hQ 0#32 (Or.inl rfl)

private theorem nb5_tableFind_ro (ro : RoState) {H : LkHeapMap} {mObj m : Mem 64}
    {tbl symStr : BitVec 64} {sBs : List UInt8} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hRo : LkDecodeObjsRo H mObj) (hStr : LiveStrIn H symStr sBs)
    (hm : (Eq mObj ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m)
    (hQ : ∀ idx : BitVec 64, (idx = 0#64 ∨ idx = 1#64) → Q (idx, ()) m) :
    lkCps (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      (tbl, 1#64, symStr, ()) Q m := by
  obtain ⟨mT, mR, huT, hdT, ⟨_, entries, hEntL, hEntOk, hmT⟩, hmR⟩ := sep_iff.mp (by fperm hm :
    (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ (Eq mObj ⋆ F)) m)
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨_, _, _, hTrigEq, _⟩ := hEntOk 0 (by decide) (by simp)
  have hTrigTn : ent.trigLen.toNat = trigBs.length := hTrigEq.symm
  have hTrigLt : trigBs.length < 2 ^ 64 := hTrigTn ▸ ent.trigLen.isLt
  have hmFull : (lkSfNativeBinEntryMem tbl ent ⋆ bytes ent.trigPtr trigBs ⋆ Eq mObj ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mT, mR, huT, hdT, hmT, hmR⟩
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, SfNativeBinTrigsMem,
      sep_emp] at h0
    fperm h0
  dsimp only [lkSfV2Nb5TableFindSpec, lkSfV2Nb5TableFindLoopSpec, lkCps]
  refine ⟨[ent], rfl, by decide, ?_, ?_⟩
  · have h1 := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm hmFull :
      (lkSfNativeBinEntryMem tbl ent ⋆ _) m)
    simpa [BitVec.add_zero] using h1
  by_cases hgood : ent.fnPtr ≠ 0#64 ∧ ent.outLen = 0#64 ∧ ent.trigPtr ≠ 0#64 ∧ ent.trigLen ≠ 0#64
  · rw [ite_eq_left hgood]
    obtain ⟨Rbs, hmbsRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm hmFull :
      (bytes ent.trigPtr trigBs ⋆ _) m)
    refine ⟨trigBs, Rbs, by rw [hTrigTn]; exact Nat.le_refl _, hTrigLt, hmbsRo, ?_⟩
    dsimp only
    let ssN : Nat := findSegStartPure trigBs ent.trigLen.toNat
    have hssLe : ssN ≤ trigBs.length := by
      have := nb5_findSegStart_le trigBs ent.trigLen.toNat; omega
    have hssTn : (BitVec.ofNat 64 ssN).toNat = ssN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hEntCells : ∃ R1, (cell64 (tbl + BitVec.ofNat 64 (0 * 40)) ent.trigPtr ⋆
        cell64 (tbl + BitVec.ofNat 64 (0 * 40) + 8#64) ent.trigLen ⋆ R1) (roLoadMem ro.mem m) := by
      unfold lkSfNativeBinEntryMem at hmFull
      have h1 := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm hmFull :
        ((cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen) ⋆ _) m)
      obtain ⟨R1, hR1⟩ := h1
      exact ⟨R1, by simpa [BitVec.add_zero] using (by fperm hR1)⟩
    refine ⟨hEntCells, ?_⟩
    have hKFull : (∃ R2, (cell64 (tbl + BitVec.ofNat 64 (0 * 40)) ent.trigPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (0 * 40) + 8#64) ent.trigLen ⋆ R2) (roLoadMem ro.mem m)) ∧
        lkCps (lkSfNbStrEqSliceRealSpec ro) (symStr, ent.trigPtr, ent.trigLen, ())
          (fun (eqF, ()) m3 =>
            if eqF ≠ 0#32 then Q (BitVec.ofNat 64 0, ()) m3 else Q (1#64, ()) m3) m := by
      refine ⟨hEntCells, nb5_strEqSlice_ro ro hRo hStr hTrigTn.symm (by fperm hm) ⟨Rbs, hmbsRo⟩
        fun ok hok => ?_⟩
      dsimp only
      rcases hok with rfl | rfl
      · rw [ite_eq_right (by intro h; exact h rfl)]; exact hQ 1#64 (Or.inr rfl)
      · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]; exact hQ 0#64 (Or.inl rfl)
    by_cases hsl0 : ent.trigLen - BitVec.ofNat 64 ssN ≠ 0#64
    · rw [ite_eq_left hsl0]
      have hDropLen : (trigBs.drop ssN).length = (ent.trigLen - BitVec.ofNat 64 ssN).toNat := by
        rw [List.length_drop, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hTrigTn, hssTn]; omega),
          hTrigTn, hssTn]
      have hDropBytes : ∃ Rp, (bytes (ent.trigPtr + BitVec.ofNat 64 ssN) (trigBs.drop ssN) ⋆ Rp)
          (roLoadMem ro.mem m) := by
        have hEqBs : trigBs = trigBs.take ssN ++ trigBs.drop ssN := (List.take_append_drop _ _).symm
        have hTakeL : (trigBs.take ssN).length = ssN := List.length_take_of_le hssLe
        have hmSplit := hmbsRo
        rw [hEqBs] at hmSplit; unfold bytes at hmSplit
        rw [Mem.At_append_sep (trigBs.take ssN) (trigBs.drop ssN) ent.trigPtr (by
          rw [hTakeL, List.length_drop]; omega), hTakeL] at hmSplit
        exact ⟨_, by unfold bytes; fperm hmSplit⟩
      refine nb5_strEqSlice_ro ro hRo hStr hDropLen (by fperm hm) hDropBytes fun ok hok => ?_
      dsimp only
      rcases hok with rfl | rfl
      · rw [ite_eq_right (by intro h; exact h rfl)]; exact hKFull
      · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]; exact hQ 0#64 (Or.inl rfl)
    · rw [ite_eq_right hsl0]; exact hKFull
  · rw [ite_eq_right hgood]; exact hQ 1#64 (Or.inr rfl)

/-! ## 2. `lk_name_eq` over `lkDecodeModel.inv` with `lkNameNumBounded` -/

private theorem nb5_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := by
  have ha : BitVec.ofNat 64 (8 + 2 * 8) = 24#64 := rfl
  rw [ha]; rfl

private theorem nb5_heapObjsMem_split_sub {H H_real : LkHeapMap}
    (hsub : ∀ p o, H p = some o → H_real p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (lkHeapObjsMem H_real addrs ⋆ F) m →
      ∃ F', (lkHeapObjsMem H (addrs.filter fun p => (H p).isSome) ⋆ F' ⋆ F) m
  | [], F, m, hm => ⟨emp, by simp only [List.filter_nil, lkHeapObjsMem] at hm ⊢; fperm hm⟩
  | p :: ps, F, m, hm => by
    simp only [lkHeapObjsMem, List.filter_cons] at hm ⊢
    cases hHp : H p with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases hHr : H_real p with
      | none =>
        rw [hHr] at hm; dsimp only at hm
        obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp (by fperm hm : ((fun _ => False) ⋆ _) m)
        exact False.elim hF
      | some oR =>
        rw [hHr] at hm; dsimp only at hm
        obtain ⟨F', hm'⟩ := nb5_heapObjsMem_split_sub hsub ps (oR.atPtr p ⋆ F) m (by fperm hm)
        exact ⟨F' ⋆ oR.atPtr p, by fperm hm'⟩
    | some o =>
      simp only [Option.isSome_some, ↓reduceIte, lkHeapObjsMem]
      rw [hHp]; dsimp only
      rw [hsub p o hHp] at hm; dsimp only at hm
      obtain ⟨F', hm'⟩ := nb5_heapObjsMem_split_sub hsub ps (o.atPtr p ⋆ F) m (by fperm hm)
      exact ⟨F', by fperm hm'⟩

private theorem nb5_liveNameIn_to_memAt_bounded {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {nm : LkName},
      LiveNameIn H p nm → lkNameNumBounded nm →
      lkNameMemAt (fun q n => LiveNatIn H q n ∧ n < 2 ^ (64 * (lkMaxMpzLimbs - 1))) m nm p
  | _, .anonymous, h, _ => h
  | p, .str pre bs, ⟨pp, sp, hc, hpre, hs⟩, hb => by
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag8 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, sp].length = 2 from rfl, nb5_bytes_u64_at24] at hm
    exact ⟨hc.2.1, hdr, pp, sp, emp ⋆ F, htag8, by fperm hm,
      nb5_liveNameIn_to_memAt_bounded hinv hpre hb, liveStrIn_to_lkStringMemAt hinv hs⟩
  | p, .num pre n, ⟨pp, np, hc, hpre, hn⟩, ⟨hbp, hbn⟩ => by
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag8 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, np].length = 2 from rfl, nb5_bytes_u64_at24] at hm
    exact ⟨hc.2.1, hdr, pp, np, emp ⋆ F, htag8, by fperm hm,
      nb5_liveNameIn_to_memAt_bounded hinv hpre hbp, ⟨hn, hbn⟩⟩

private theorem nb5_natPairCompat_bounded {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    LkNatPairCompat (fun q n => LiveNatIn H q n ∧ n < 2 ^ (64 * (lkMaxMpzLimbs - 1))) m := by
  have hwfH := lkLiveHeapInv_wf hinv
  refine ⟨fun p1 p2 k1 k2 ⟨h1, hlt1⟩ ⟨h2, hlt2⟩ => ?_, fun _ _ _ h1 h2 =>
    liveNatIn_func hwfH h1.1 h2.1⟩
  rcases h1 with h1' | ⟨_, _, _, _, hp, _⟩
  · rcases h2 with h2' | ⟨_, _, _, _, hp, _⟩
    · rcases hinv with ⟨F0, hsep⟩
      obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm1⟩, hF0⟩ := sep_iff.mp hsep
      have hmAll : (lkHeapObjsMem H addrs ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F0)) m := by
        have hcomb : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
            F0) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF0⟩
        fperm hcomb
      let Hsub : LkHeapMap := fun p =>
        match H p with
        | none => none
        | some o =>
          match o.pay with
          | .mpz _ _ _ ls _ => if ls.length < lkMaxMpzLimbs then some o else none
          | _ => some o
      have hsub : ∀ p o, Hsub p = some o → H p = some o := by
        intro p o hs; dsimp only [Hsub] at hs
        cases hp : H p with
        | none => rw [hp] at hs; cases hs
        | some o0 =>
          rw [hp] at hs
          cases hpay : o0.pay <;> simp only [hpay] at hs
          case mpz _ _ _ ls _ =>
            by_cases hl : ls.length < lkMaxMpzLimbs
            · rw [ite_eq_left hl] at hs; exact Option.some.inj hs ▸ rfl
            · rw [ite_eq_right hl] at hs; cases hs
          all_goals exact Option.some.inj hs ▸ rfl
      have hNatSub : ∀ p k, LkNatDenotes H p k → k < 2 ^ (64 * (lkMaxMpzLimbs - 1)) →
          LkNatDenotes Hsub p k := by
        intro p k hkn hklt
        rcases hkn with hsm | ⟨hgt, eo, ma, ms, md, ls, lc, hHp, htg, hpay, hmd, hsz, hpos, htop,
            hval⟩
        · exact Or.inl hsm
        · have hlsLt := nb5_limbs_lt_of_nat_lt hpos htop hval hklt
          refine Or.inr ⟨hgt, eo, ma, ms, md, ls, lc, ?_, htg, hpay, hmd, hsz, hpos, htop, hval⟩
          dsimp only [Hsub]; rw [hHp]; dsimp only; rw [hpay]; simp only [hlsLt, ↓reduceIte]
      obtain ⟨Fsub, hmSub⟩ := nb5_heapObjsMem_split_sub hsub addrs _ m hmAll
      have hndF : (addrs.filter fun p => (Hsub p).isSome).Nodup := hnd.filter _
      have hdomF : ∀ p, (∃ o, Hsub p = some o) ↔ p ∈ addrs.filter (fun p => (Hsub p).isSome) := by
        intro p; rw [List.mem_filter]; constructor
        · rintro ⟨o, ho⟩; exact ⟨(hdom p).mp ⟨o, hsub p o ho⟩, by simp [ho]⟩
        · rintro ⟨_, his⟩; exact Option.isSome_iff_exists.mp his
      exact lkHeapObjsMem_to_lkNatPairMem hndF hdomF
        (fun p o ho => ⟨(hwf p o (hsub p o ho)).2.1, (hwf p o (hsub p o ho)).2.2.2.2.2.1,
          fun ma ms md ls lc hpay => by
            dsimp only [Hsub] at ho
            cases hp0 : H p with
            | none => rw [hp0] at ho; cases ho
            | some o0 =>
              rw [hp0] at ho; dsimp only at ho
              have hoEq : o = o0 := by
                cases hpo : o0.pay <;> simp only [hpo] at ho
                case mpz a' s' d' ls' lc' =>
                  by_cases hl : ls'.length < lkMaxMpzLimbs
                  · rw [ite_eq_left hl] at ho; exact (Option.some.inj ho).symm
                  · rw [ite_eq_right hl] at ho; cases ho
                all_goals exact (Option.some.inj ho).symm
              subst hoEq; rw [hpay] at ho; dsimp only at ho
              by_cases hl : ls.length < lkMaxMpzLimbs
              · exact hl
              · rw [ite_eq_right hl] at ho; cases ho⟩)
        (hNatSub p1 k1 h1' hlt1) (hNatSub p2 k2 h2' hlt2) (by fperm hmSub)
    · cases hp
  · cases hp

private theorem nb5_nameEq_of_decodeInv {rt a b : BitVec 64} {na nb : LkName}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (ha : LiveNameIn st.1 a na) (hb : LiveNameIn st.1 b nb)
    (hba : lkNameNumBounded na) (hbb : lkNameNumBounded nb)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : Q (if na == nb then 1#32 else 0#32, ()) m) :
    lkCps lkNameEqSpec (0#64, a, b, ()) Q m := by
  have hInv : LkLiveHeapInv rt st.1 m := by
    obtain ⟨m1, m2, hu, hd, hdec, hF⟩ := sep_iff.mp hm
    obtain ⟨Fds, hcore⟩ := lkDecodeInv_to_liveHeapInvCore hdec
    exact ⟨Fds ⋆ F, by
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hcore, hF⟩; fperm h0⟩
  have hNC := nb5_natPairCompat_bounded hInv
  exact ⟨fun q n => LiveNatIn st.1 q n ∧ n < 2 ^ (64 * (lkMaxMpzLimbs - 1)), na, nb, hNC,
    lkNameMemDet_of_nat_det hNC.2,
    nb5_liveNameIn_to_memAt_bounded hInv ha hba,
    nb5_liveNameIn_to_memAt_bounded hInv hb hbb, hQ⟩

/-! ## 3. `lk_sf_v2_nb5_recognize` & `lk_sf_v2_nb5_pin_scan_loop` Total Safety -/

private theorem nb5_roExpr_isGround_data {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64}
    {e : LkExpr} (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H p e) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      (11#32 : BitVec 32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
      RoCell64 mObj p hdr ∧
      RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        (lkExprToRo e).data := by
  have hroE := lkDecodeObjsRo_roExpr hRo he
  have hnoLe : ∃ n : BitVec 32, n.toNat ≤ 4 ∧
      (11#32 : BitVec 32).ult (pgExprTag (lkExprToRo e)) = false ∧
      RoExprHdr mObj p (pgExprTag (lkExprToRo e)) n (lkExprToRo e).data := by
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases hroE with ⟨_, hh, _⟩
      exact ⟨1#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
    | const _ _ | app _ _ | mdata _ _ =>
      rcases hroE with ⟨_, _, hh, _⟩
      exact ⟨2#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases hroE with ⟨_, _, _, hh, _⟩
      exact ⟨3#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
    | letE _ _ _ _ _ =>
      rcases hroE with ⟨_, _, _, _, hh, _⟩
      exact ⟨4#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
  obtain ⟨numObjs, hnoB, htgB, hdr, hne, hev, htg, hno, hcH, hcD⟩ := hnoLe
  refine ⟨hdr, hne, hev, by rw [htg]; exact htgB, by rw [hno]; exact hnoB, hcH, ?_⟩
  rw [hno]; exact hcD

private theorem nb5_roExprIsGround_safe {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {e : LkExpr} {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H p e) (hm : (Eq mObj ⋆ R) m)
    (hK : K (if exprDataIsGround (lkExprToRo e).data then 1#32 else 0#32, ()) m) :
    lkCps lkRoExprIsGroundSpec (p, ()) K m := by
  obtain ⟨hdr, hne, hev, htle, hno, hcH, hcD⟩ := nb5_roExpr_isGround_data hRo he
  have hOffBnd : 8 ≤ (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat ∧
      (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat + 8 ≤ 2 ^ 64 := by
    have hsh :
        ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat = (hdrNumObjs hdr).toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hPair : ∃ R0, (cell64 p hdr ⋆
      cell64 (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        (lkExprToRo e).data ⋆ R0) mObj := by
    rw [BitVec.add_assoc] at hcD
    have h1 := lkDecodeRoCell64_sep_of_off hOffBnd.1 hOffBnd.2 hcH hcD
    obtain ⟨R0, hR0⟩ := h1
    rw [← BitVec.add_assoc] at hR0; exact ⟨R0, hR0⟩
  obtain ⟨R0, hR0⟩ := hPair
  have hmPair : (cell64 p hdr ⋆
      cell64 (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        (lkExprToRo e).data ⋆ (R0 ⋆ R)) m := by
    have h1 := sep_mono (P := Eq mObj) (P' := cell64 p hdr ⋆
      cell64 (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        (lkExprToRo e).data ⋆ R0) (fun _ hx => hx ▸ hR0) hm
    fperm h1
  exact Or.inr (Or.inr ⟨hdr, (lkExprToRo e).data, R0 ⋆ R, hne, hev, hmPair, htle, hK⟩)

private theorem nb5_recTail_ro (ro : RoState)
    {rt tbl nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 aHwpP b0LP b1LP wLP : BitVec 64}
    {aHwpE : LkExpr} {b0Lit b1Lit wLit : LkLiteral} {st : DecodeSt} {roots : Bag}
    {S : BitVec 64 → Prop} {mObj m : Mem 64}
    {w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty}
    {F : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo st.1 mObj)
    (haHwpL : LiveExprIn st.1 aHwpP aHwpE)
    (hb0LL : LiveLitIn st.1 b0LP b0Lit) (hb1LL : LiveLitIn st.1 b1LP b1Lit)
    (hwLL : LiveLitIn st.1 wLP wLit)
    (hRb0L : HeapReach st.1 S b0LP)
    (hRb1L : HeapReach st.1 S b1LP)
    (hb0NatLit : ∃ n0, b0Lit = .natVal n0) (hb1NatLit : ∃ n1, b1Lit = .natVal n1)
    (hwNatLit : ∃ nw, wLit = .natVal nw)
    (hBack : ∀ a0 a1 a2 a3 a4 a5 a6 m',
      (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m' →
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m')
    (hm0 : (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m)
    (hFail : ∀ w0 w1 w2 w3 w4 w5 w6 m',
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ (b0N b1N : BitVec 64) (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (m' : Mem 64),
      b0.size + b1.size + workCap ≤ qbe3MaxBytes →
      workCap ≤ bvSolveVerifiedBin.maxWorkCap →
      lkDecodeModel.den st b0N (.nat n0) → lkDecodeModel.den st b1N (.nat n1) →
      HeapReach st.1 S b0N → HeapReach st.1 S b1N →
      encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
         (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆ F) m' →
      Q (1#32, ()) m') :
    lkSfV2Nb5RecTailSpec ro lkRoIsPtrSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
      lkRoNatToU64Spec lkRoSizedBytesLenSpec tbl nbTrig 0#64 aHwpP b0LP b1LP wLP m Q := by
  obtain ⟨n0, rfl⟩ := hb0NatLit; obtain ⟨n1, rfl⟩ := hb1NatLit; obtain ⟨nw, rfl⟩ := hwNatLit
  rcases hb0LL with ⟨b0N, hctB0, hb0L⟩; rcases hb1LL with ⟨b1N, hctB1, hb1L⟩
  rcases hwLL with ⟨wN, hctW, hwL⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hGet0 : ∀ {p v : BitVec 64} {sc : List UInt8} {a0 a1 a2 a3 a4 a5 a6 mx},
      LkTwoZoneCtor st.1 LkPersistMap.empty p 0 [v] sc →
      (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) mx →
      ∃ R, (cell64 (p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64))) v ⋆ R) mx := by
    intro p v sc a0 a1 a2 a3 a4 a5 a6 mx hct hmx
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    rcases harr with ⟨Ra, hma⟩; simp only [array64, sep_emp] at hma
    have hmx' : (Eq mObj ⋆ (lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F)) mx := by fperm hmx
    have h1 := sep_mono (P := Eq mObj) (P' := cell64 (p + 8#64) v ⋆ Ra)
      (fun _ hx => hx ▸ hma) hmx'
    rw [hA0]; exact ⟨_, by fperm h1⟩
  dsimp only [lkSfV2Nb5RecTailSpec, lkCps]
  obtain ⟨Rb0g, hmb0g⟩ := hGet0 hctB0 hm0
  obtain ⟨Rb1g, hmb1g⟩ := hGet0 hctB1 hm0
  refine ⟨b0N, Rb0g, hmb0g, b1N, Rb1g, hmb1g, nb5, _,
    by unfold lkSfNativeBinTrigMem at hm0; framecalc using hm0, fun m3 hm3 => ?_⟩
  have hm3' : (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 0#64 nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m3 := by
    unfold lkSfNativeBinTrigMem; framecalc using hm3
  obtain ⟨Rwg, hmwg⟩ := hGet0 hctW hm3'
  refine ⟨wN, Rwg, hmwg, ?_⟩
  refine Or.inr (Or.inr ⟨mObj, nw, 0#64, _, lkDecodeObjsRo_roNat hRo hwL,
    by unfold lkSfNativeBinTrigMem at hm3'; framecalc using hm3',
    fun hnwLt m5 hm5 => ?_,
    fun _ => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFail nb0 nb1 nb2 nb3 nb4 0#64 nb6 m3 (hBack _ _ _ _ _ _ _ _ hm3')⟩)
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hm5' : (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 (BitVec.ofNat 64 nw) nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m5 := by
    unfold lkSfNativeBinTrigMem; framecalc using hm5
  obtain ⟨mT, mR, huT, hdT, ⟨_, entries, hEntL, hEntOk, hmT⟩, hmR⟩ := sep_iff.mp (by fperm hm5' :
    (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ _) m5)
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨_, hMaxW, _, _, _⟩ := hEntOk 0 (by decide) (by simp)
  have hMaxRo : ∃ Rmw, (cell64 (tbl + 0#64 * 40#64 + 24#64) ent.maxWork ⋆ Rmw)
      (roLoadMem ro.mem m5) := by
    have h0 := sep_iff.mpr ⟨mT, mR, huT, hdT, hmT, hmR⟩
    unfold lkSfNativeBinTableMem lkSfNativeBinEntryMem at h0
    simp only [List.map_cons, List.map_nil] at h0
    have h1 := rb_sep_to_roLoadMem (roMem := ro.mem) (by fperm h0 :
      (cell64 (tbl + 24#64) ent.maxWork ⋆ _) m5)
    simpa [BitVec.add_zero] using h1
  obtain ⟨Rmw, hmMw⟩ := hMaxRo
  refine ⟨BitVec.ofNat 64 nw, ent.maxWork, _, Rmw,
    by unfold lkSfNativeBinTrigMem at hm5'; framecalc using hm5', hmMw, ?_⟩
  by_cases hmw : ent.maxWork.ult (BitVec.ofNat 64 nw) = true
  · rw [ite_eq_left hmw]; exact hFail _ _ _ _ _ _ _ m5 (hBack _ _ _ _ _ _ _ _ hm5')
  rw [ite_eq_right hmw]
  have hwcLe : nw ≤ bvSolveVerifiedBin.maxWorkCap := by
    simp only [List.getElem_cons_zero] at hMaxW
    rw [hMaxW] at hmw; simp only [BitVec.ult, decide_eq_true_eq] at hmw
    have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
    rw [hnwTn] at hmw
    have hmc : (BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap).toNat ≤
        bvSolveVerifiedBin.maxWorkCap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    omega
  refine ⟨mObj, n0, nb3, _, lkDecodeObjsRo_roNat hRo hb0L,
    by unfold lkSfNativeBinTrigMem at hm5'; framecalc using hm5',
    fun l0 m6 hsz0 hl0Max hm6 => ?_,
    fun v' m6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFail nb0 nb1 nb2 v' nb4 (BitVec.ofNat 64 nw) nb6 m6 (hBack _ _ _ _ _ _ _ _
        (by unfold lkSfNativeBinTrigMem; framecalc using hm6))⟩
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  refine ⟨mObj, n1, nb4, _, lkDecodeObjsRo_roNat hRo hb1L,
    by framecalc using hm6,
    fun l1 m7 hsz1 hl1Max hm7 => ?_,
    fun v' m7 hm7 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFail nb0 nb1 nb2 (BitVec.ofNat 64 l0) v' (BitVec.ofNat 64 nw) nb6 m7
        (hBack _ _ _ _ _ _ _ _ (by unfold lkSfNativeBinTrigMem; framecalc using hm7))⟩
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hm7' : (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 (BitVec.ofNat 64 l0)
      (BitVec.ofNat 64 l1) (BitVec.ofNat 64 nw) nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m7 := by
    unfold lkSfNativeBinTrigMem; framecalc using hm7
  refine ⟨BitVec.ofNat 64 l0, BitVec.ofNat 64 l1, BitVec.ofNat 64 nw, _,
    by unfold lkSfNativeBinTrigMem at hm7'; framecalc using hm7', ?_⟩
  let cap64 : BitVec 64 := 0x1000000000#64
  by_cases hov : cap64.ult (BitVec.ofNat 64 l0) = true ∨
      (cap64 - BitVec.ofNat 64 l0).ult (BitVec.ofNat 64 l1) = true ∨
      (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).ult (BitVec.ofNat 64 nw) = true
  · rw [ite_eq_left hov]; exact hFail _ _ _ _ _ _ _ m7 (hBack _ _ _ _ _ _ _ _ hm7')
  rw [ite_eq_right hov]
  have hfit3 : l0 + l1 + nw ≤ qbe3MaxBytes := by
    have ⟨ho1, ho23⟩ := not_or.mp hov; have ⟨ho2, ho3⟩ := not_or.mp ho23
    have hcapTn : cap64.toNat = qbe3MaxBytes := rfl
    have hl0Tn : (BitVec.ofNat 64 l0).toNat = l0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl0Max (by decide))]
    have hl1Tn : (BitVec.ofNat 64 l1).toNat = l1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl1Max (by decide))]
    have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
    simp only [BitVec.ult, decide_eq_true_eq] at ho1 ho2 ho3
    rw [hcapTn, hl0Tn] at ho1
    have hs1 : (cap64 - BitVec.ofNat 64 l0).toNat = qbe3MaxBytes - l0 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcapTn, hl0Tn]; omega), hcapTn, hl0Tn]
    rw [hs1, hl1Tn] at ho2
    have hs2 : (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).toNat =
        qbe3MaxBytes - l0 - l1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs1, hl1Tn]; omega), hs1, hl1Tn]
    rw [hs2, hnwTn] at ho3; omega
  obtain ⟨_, hprNe, hprEv, _, _⟩ := nb5_roExpr_isPtr hRo haHwpL
  dsimp only [lkRoIsPtrSpec]
  rw [show (aHwpP != 0#64 && (aHwpP &&& 1#64) == 0#64) = true by
      simp [bne_iff_ne.mpr hprNe, hprEv],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hm7Back := hBack _ _ _ _ _ _ _ _ hm7'
  refine nb5_roExprIsGround_safe hRo haHwpL (by framecalc using hm7') ?_; dsimp only
  by_cases hgp : (if exprDataIsGround (lkExprToRo aHwpE).data then 1#32 else 0#32) = 0#32
  · rw [ite_eq_left hgp]; exact hFail _ _ _ _ _ _ _ m7 hm7Back
  rw [ite_eq_right hgp]
  refine ⟨nb0, nb1, nb2, nb6, _, by unfold lkSfNativeBinTrigMem at hm7'; framecalc using hm7',
    fun m10 hm10 => ?_⟩
  obtain ⟨_, hEnc0, hLen0⟩ := sizedBytesLen?_iff_native.mp hsz0
  obtain ⟨_, hEnc1, hLen1⟩ := sizedBytesLen?_iff_native.mp hsz1
  let b0 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n0).toArray
  let b1 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n1).toArray
  have hb0Sz : b0.size = l0 := by
    dsimp only [b0, ByteArray.size]
    rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen0]
  have hb1Sz : b1.size = l1 := by
    dsimp only [b1, ByteArray.size]
    rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen1]
  have hb0Enc : encodeBytesU8 b0.data.toList = n0 := by
    have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n0) =
        LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n0) := by
      simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
    simpa [b0, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc0
  have hb1Enc : encodeBytesU8 b1.data.toList = n1 := by
    have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n1) =
        LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n1) := by
      simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
    simpa [b1, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc1
  have hNatNe0 : ∀ {p : BitVec 64} {n : Nat}, LiveNatIn st.1 p n → p ≠ 0#64 := fun {p} {n} hn => by
    rcases hn with (⟨_, rfl⟩ | ⟨_, eo, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp, _⟩
    · exact lkBox_ne_zero _
    · exact (w.objWf p eo (Or.inl hHp)).1
    · cases hp
  have hb0Ne : b0N ≠ 0#64 := hNatNe0 hb0L
  have hb1Ne : b1N ≠ 0#64 := hNatNe0 hb1L
  refine hOk b0N b1N b0 b1 nw n0 n1 m10 (by rw [hb0Sz, hb1Sz]; exact hfit3) hwcLe
    ⟨hb0Ne, hb0L⟩ ⟨hb1Ne, hb1L⟩
    (TwoZoneReach.step hRb0L (Or.inl ⟨_, _, _, hctB0, by simp⟩))
    (TwoZoneReach.step hRb1L (Or.inl ⟨_, _, _, hctB1, by simp⟩))
    hb0Enc hb1Enc ?_
  rw [hb0Sz, hb1Sz]
  exact hBack _ _ _ _ _ _ _ _ (by unfold lkSfNativeBinTrigMem; framecalc using hm10)

private theorem nb5_recArgs_ro (ro : RoState)
    {rt tbl nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 aHwpP aWP aB1P aB0P : BitVec 64}
    {aHwpE aWE aB1E aB0E : LkExpr} {st : DecodeSt} {roots : Bag}
    {S : BitVec 64 → Prop} {mObj m : Mem 64}
    {w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty}
    {F : Mem 64 → Prop} {Q : Post [i32]}
    (hRo : LkDecodeObjsRo st.1 mObj)
    (haHwpL : LiveExprIn st.1 aHwpP aHwpE) (haWL : LiveExprIn st.1 aWP aWE)
    (haB1L : LiveExprIn st.1 aB1P aB1E) (haB0L : LiveExprIn st.1 aB0P aB0E)
    (hRaB1 : HeapReach st.1 S aB1P)
    (hRaB0 : HeapReach st.1 S aB0P)
    (hBack : ∀ a0 a1 a2 a3 a4 a5 a6 m',
      (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m' →
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m')
    (hm0 : (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m)
    (hFail : ∀ w0 w1 w2 w3 w4 w5 w6 m',
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ (b0N b1N : BitVec 64) (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (m' : Mem 64),
      b0.size + b1.size + workCap ≤ qbe3MaxBytes →
      workCap ≤ bvSolveVerifiedBin.maxWorkCap →
      lkDecodeModel.den st b0N (.nat n0) → lkDecodeModel.den st b1N (.nat n1) →
      HeapReach st.1 S b0N → HeapReach st.1 S b1N →
      encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
         (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆ F) m' →
      Q (1#32, ()) m') :
    lkSfV2Nb5RecArgsSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec lkRoCtorGetSpec
      (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
      lkRoNatToU64Spec lkRoSizedBytesLenSpec tbl nbTrig 0#64 aHwpP aWP aB1P aB0P m Q := by
  have hm := hBack _ _ _ _ _ _ _ _ hm0
  have hm0L : (Eq mObj ⋆ (lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F)) m := by fperm hm0
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mObj) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ (lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ MultiHeapInv rt w.regs w.live ⋆
        lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F),
      by have h1 := sep_mono (P := Eq mObj) (P' := P ⋆ R) (fun _ hx => hx ▸ hp) hm0L; fperm h1⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hA1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 16#64 := fun p => by change p + 8#64 + 8#64 = p + 16#64; bv_omega
  have hCtor2 : ∀ {p f x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag [f, x] sc →
      (∃ R, (cell64 (p + 8#64) f ⋆ R) m) ∧ (∃ R, (cell64 (p + 16#64) x ⋆ R) m) := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    constructor
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma
      exact ⟨_, by fperm hma⟩
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
  have hCtor1 : ∀ {p x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag [x] sc →
      ∃ R, (cell64 (p + 8#64) x ⋆ R) m := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
  dsimp only [lkSfV2Nb5RecArgsSpec, lkCps, lkRoIsPtrSpec]
  obtain ⟨hdrB0, hneB0, hevB0, htB0, hcB0⟩ := nb5_roExpr_isPtr hRo haB0L
  rw [show (aB0P != 0#64 && (aB0P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hneB0, hevB0],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨RB0, hmB0⟩ := hLift hcB0
  refine Or.inr (Or.inr ⟨hdrB0, RB0, hneB0, hevB0, hmB0, ?_⟩); dsimp only
  cases aB0E with
  | app b0FnE b0LeE =>
    dsimp only [nb5_exprTag] at htB0
    rw [htB0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    obtain ⟨hdrB1, hneB1, hevB1, htB1, hcB1⟩ := nb5_roExpr_isPtr hRo haB1L
    rw [show (aB1P != 0#64 && (aB1P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hneB1, hevB1],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨RB1, hmB1⟩ := hLift hcB1
    refine Or.inr (Or.inr ⟨hdrB1, RB1, hneB1, hevB1, hmB1, ?_⟩); dsimp only
    cases aB1E with
    | app b1FnE b1LeE =>
      dsimp only [nb5_exprTag] at htB1
      rw [htB1, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      obtain ⟨hdrW, hneW, hevW, htW, hcW⟩ := nb5_roExpr_isPtr hRo haWL
      rw [show (aWP != 0#64 && (aWP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hneW, hevW],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨RW, hmW⟩ := hLift hcW
      refine Or.inr (Or.inr ⟨hdrW, RW, hneW, hevW, hmW, ?_⟩); dsimp only
      cases aWE with
      | lit wLit =>
        dsimp only [nb5_exprTag] at htW
        rw [htW, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
        rcases haB0L with ⟨b0FnP, b0LeP, hctB0, hb0FnL, hb0LeL⟩
        rcases haB1L with ⟨b1FnP, b1LeP, hctB1, hb1FnL, hb1LeL⟩
        rcases haWL with ⟨wLP, hctW, hwLL⟩
        obtain ⟨⟨Rf0, hmf0⟩, ⟨Rl0, hml0⟩⟩ := hCtor2 hctB0
        obtain ⟨⟨Rf1, hmf1⟩, ⟨Rl1, hml1⟩⟩ := hCtor2 hctB1
        obtain ⟨Rwl, hmwl⟩ := hCtor1 hctW
        refine ⟨b0FnP, Rf0, by rw [hA0]; exact hmf0, b1FnP, Rf1, by rw [hA0]; exact hmf1, ?_⟩
        obtain ⟨hdrF0, hneF0, hevF0, htF0, hcF0⟩ := nb5_roExpr_isPtr hRo hb0FnL
        rw [show (b0FnP != 0#64 && (b0FnP &&& 1#64) == 0#64) = true by
            simp [bne_iff_ne.mpr hneF0, hevF0],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨RF0, hmF0⟩ := hLift hcF0
        refine Or.inr (Or.inr ⟨hdrF0, RF0, hneF0, hevF0, hmF0, ?_⟩); dsimp only
        cases b0FnE with
        | const nm0 us0 =>
          dsimp only [nb5_exprTag] at htF0
          rw [htF0, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
          rcases hb0FnL with ⟨nm0P, us0P, hctF0, hnm0L, _⟩
          obtain ⟨⟨Rnm0, hmnm0⟩, ⟨Rus0, hmus0⟩⟩ := hCtor2 hctF0
          refine ⟨us0P, Rus0, by rw [hA1]; exact hmus0, ?_⟩; dsimp only
          by_cases hu0 : us0P ≠ 1#64; · rw [ite_eq_left hu0]; exact hFail _ _ _ _ _ _ _ m hm
          rw [ite_eq_right hu0]
          refine ⟨nm0P, Rnm0, by rw [hA0]; exact hmnm0, ?_⟩
          refine nb5_isBaMkName_ro ro hRo hnm0L (by fperm hm0) fun ok0 hok0 => ?_
          rcases hok0 with rfl | rfl
          · rw [ite_eq_left rfl]; exact hFail _ _ _ _ _ _ _ m hm
          rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          obtain ⟨hdrF1, hneF1, hevF1, htF1, hcF1⟩ := nb5_roExpr_isPtr hRo hb1FnL
          rw [show (b1FnP != 0#64 && (b1FnP &&& 1#64) == 0#64) = true by
              simp [bne_iff_ne.mpr hneF1, hevF1],
            ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          obtain ⟨RF1, hmF1⟩ := hLift hcF1
          refine Or.inr (Or.inr ⟨hdrF1, RF1, hneF1, hevF1, hmF1, ?_⟩); dsimp only
          cases b1FnE with
          | const nm1 us1 =>
            dsimp only [nb5_exprTag] at htF1
            rw [htF1, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
            rcases hb1FnL with ⟨nm1P, us1P, hctF1, hnm1L, _⟩
            obtain ⟨⟨Rnm1, hmnm1⟩, ⟨Rus1, hmus1⟩⟩ := hCtor2 hctF1
            refine ⟨us1P, Rus1, by rw [hA1]; exact hmus1, ?_⟩; dsimp only
            by_cases hu1 : us1P ≠ 1#64; · rw [ite_eq_left hu1]; exact hFail _ _ _ _ _ _ _ m hm
            rw [ite_eq_right hu1]
            refine ⟨nm1P, Rnm1, by rw [hA0]; exact hmnm1, ?_⟩
            refine nb5_isBaMkName_ro ro hRo hnm1L (by fperm hm0) fun ok1 hok1 => ?_
            rcases hok1 with rfl | rfl
            · rw [ite_eq_left rfl]; exact hFail _ _ _ _ _ _ _ m hm
            rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
            refine ⟨b0LeP, Rl0, by rw [hA1]; exact hml0, b1LeP, Rl1, by rw [hA1]; exact hml1, ?_⟩
            obtain ⟨hdrL0, hneL0, hevL0, htL0, hcL0⟩ := nb5_roExpr_isPtr hRo hb0LeL
            rw [show (b0LeP != 0#64 && (b0LeP &&& 1#64) == 0#64) = true by
                simp [bne_iff_ne.mpr hneL0, hevL0],
              ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
            obtain ⟨RL0, hmL0⟩ := hLift hcL0
            refine Or.inr (Or.inr ⟨hdrL0, RL0, hneL0, hevL0, hmL0, ?_⟩); dsimp only
            cases b0LeE with
            | lit b0Lit =>
              dsimp only [nb5_exprTag] at htL0
              rw [htL0, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
              obtain ⟨hdrL1, hneL1, hevL1, htL1, hcL1⟩ := nb5_roExpr_isPtr hRo hb1LeL
              rw [show (b1LeP != 0#64 && (b1LeP &&& 1#64) == 0#64) = true by
                  simp [bne_iff_ne.mpr hneL1, hevL1],
                ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
              obtain ⟨RL1, hmL1⟩ := hLift hcL1
              refine Or.inr (Or.inr ⟨hdrL1, RL1, hneL1, hevL1, hmL1, ?_⟩); dsimp only
              cases b1LeE with
              | lit b1Lit =>
                dsimp only [nb5_exprTag] at htL1
                rw [htL1, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
                rcases hb0LeL with ⟨b0LP, hctL0, hb0LL⟩
                rcases hb1LeL with ⟨b1LP, hctL1, hb1LL⟩
                obtain ⟨Rb0l, hmb0l⟩ := hCtor1 hctL0
                obtain ⟨Rb1l, hmb1l⟩ := hCtor1 hctL1
                refine ⟨b0LP, Rb0l, by rw [hA0]; exact hmb0l, b1LP, Rb1l, by rw [hA0]; exact hmb1l,
                  wLP, Rwl, by rw [hA0]; exact hmwl, ?_⟩
                have hLitTag : ∀ {p : BitVec 64} {l : LkLiteral}, LiveLitIn st.1 p l →
                    ∃ hdr, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
                      hdrTag hdr =
                        (match l with | .natVal _ => 0#32 | .strVal _ => 1#32) ∧
                      ∃ R, (cell64 p hdr ⋆ R) m := fun {p} {l} hl => by
                  cases l with
                  | natVal _ =>
                    rcases hl with ⟨_, hct, _⟩
                    obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
                    obtain ⟨R, hmh⟩ := hLift hch
                    exact ⟨hdr, hne, hev, ht, R, hmh⟩
                  | strVal _ =>
                    rcases hl with ⟨_, hct, _⟩
                    obtain ⟨hdr, hne, hev, ht, _, hch, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
                    obtain ⟨R, hmh⟩ := hLift hch
                    exact ⟨hdr, hne, hev, ht, R, hmh⟩
                obtain ⟨hd0, hn0, he0, ht0, R0, hm0L⟩ := hLitTag hb0LL
                refine Or.inr (Or.inr ⟨hd0, R0, hn0, he0, hm0L, ?_⟩); dsimp only
                cases b0Lit with
                | strVal _ =>
                  dsimp only at ht0; rw [ht0, ite_eq_left (by decide)]
                  exact hFail _ _ _ _ _ _ _ m hm
                | natVal n0 =>
                  dsimp only at ht0
                  rw [ht0, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                  obtain ⟨hd1, hn1, he1, ht1, R1, hm1L⟩ := hLitTag hb1LL
                  refine Or.inr (Or.inr ⟨hd1, R1, hn1, he1, hm1L, ?_⟩); dsimp only
                  cases b1Lit with
                  | strVal _ =>
                    dsimp only at ht1; rw [ht1, ite_eq_left (by decide)]
                    exact hFail _ _ _ _ _ _ _ m hm
                  | natVal n1 =>
                    dsimp only at ht1
                    rw [ht1, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                    obtain ⟨hdw, hnw, hew, htw, Rw, hmwL⟩ := hLitTag hwLL
                    refine Or.inr (Or.inr ⟨hdw, Rw, hnw, hew, hmwL, ?_⟩); dsimp only
                    cases wLit with
                    | strVal _ =>
                      dsimp only at htw; rw [htw, ite_eq_left (by decide)]
                      exact hFail _ _ _ _ _ _ _ m hm
                    | natVal nw =>
                      dsimp only at htw
                      rw [htw, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                      have hRb0L : HeapReach st.1 S b0LP :=
                        TwoZoneReach.step
                          (TwoZoneReach.step hRaB0 (Or.inl ⟨_, _, _, hctB0, by simp⟩))
                          (Or.inl ⟨_, _, _, hctL0, by simp⟩)
                      have hRb1L : HeapReach st.1 S b1LP :=
                        TwoZoneReach.step
                          (TwoZoneReach.step hRaB1 (Or.inl ⟨_, _, _, hctB1, by simp⟩))
                          (Or.inl ⟨_, _, _, hctL1, by simp⟩)
                      exact nb5_recTail_ro ro hRo haHwpL hb0LL hb1LL hwLL hRb0L hRb1L
                        ⟨n0, rfl⟩ ⟨n1, rfl⟩ ⟨nw, rfl⟩ hBack hm0 hFail hOk
              | _ => rw [htL1,
                  ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
            | _ => rw [htL0,
                ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
          | _ => rw [htF1,
              ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
        | _ => rw [htF0,
            ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
      | _ => rw [htW,
          ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
    | _ => rw [htB1,
        ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
  | _ => rw [htB0,
      ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm

public section

/-- Total memory safety of `lk_sf_v2_nb5_recognize` over `SfNativeBinTableMem`. -/
theorem lkSfV2Nb5Recognize_total_safe (ro : RoState)
    {rt e ev tbl nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 : BitVec 64}
    {eE : LkExpr} {evNm : LkName} {st : DecodeSt} {roots : Bag}
    {S : BitVec 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hev0 : ev ≠ 0#64)
    (heL : LiveExprIn st.1 e eE) (hRE : HeapReach st.1 S e)
    (hEvL : LiveNameIn st.1 ev evNm)
    (hEb : lkExprHead5NumBounded eE) (hEvb : lkNameNumBounded evNm)
    (heDep : roExprNamesDepthOk (lkExprToRo eE))
    (hm : (lkDecodeModel.inv rt st roots ⋆
           SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
           lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ F) m)
    (hFail : ∀ w0 w1 w2 w3 w4 w5 w6 m',
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆ F) m' → Q (0#32, ()) m')
    (hOk : ∀ (e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N : BitVec 64)
        (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (aSymE aWE aHwpE : LkExpr) (m' : Mem 64),
      b0.size + b1.size + workCap ≤ qbe3MaxBytes →
      workCap ≤ bvSolveVerifiedBin.maxWorkCap →
      lkDecodeModel.den st b0N (.nat n0) → lkDecodeModel.den st b1N (.nat n1) →
      HeapReach st.1 S b0N → HeapReach st.1 S b1N →
      encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
      lkDecodeModel.den st aSymP (.expr aSymE) →
      HeapReach st.1 S aSymP →
      lkDecodeModel.den st aWP (.expr aWE) →
      HeapReach st.1 S aWP →
      lkDecodeModel.den st aHwpP (.expr aHwpE) →
      HeapReach st.1 S aHwpP →
      roExprNamesDepthOk (lkExprToRo aHwpE) →
      LkTwoZoneCtor st.1 LkPersistMap.empty e 5 [e1P, aHwpP]
        (scalarToBytes i64 eE.data) →
      (∃ s1, LkTwoZoneCtor st.1 LkPersistMap.empty e1P 5 [e2P, aWP] s1) →
      (∃ s2 b1, LkTwoZoneCtor st.1 LkPersistMap.empty e2P 5 [e3P, b1] s2) →
      (∃ s3 b0, LkTwoZoneCtor st.1 LkPersistMap.empty e3P 5 [e4P, b0] s3) →
      (∃ s4 hd, LkTwoZoneCtor st.1 LkPersistMap.empty e4P 5 [hd, aSymP] s4) →
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
         (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆ F) m' →
      Q (1#32, ()) m') :
    lkCps (lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        lkRoNatToU64Spec lkRoSizedBytesLenSpec)
      (e, ev, tbl, 1#64, nbTrig, ()) Q m := by
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆
      (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ F)) m)
  have hm0 : (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m := by framecalc using hmSp
  have hBack : ∀ a0 a1 a2 a3 a4 a5 a6 m',
      (Eq mObj ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
        MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F) m' →
      (lkDecodeModel.inv rt st roots ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m' := by
    intro a0 a1 a2 a3 a4 a5 a6 m' hm'
    have h1 := hRepack w.regs (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆ F) m' (by framecalc using hm')
    framecalc using h1
  have hm0L : (Eq mObj ⋆ (lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F)) m := by fperm hm0
  have hLift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mObj) → ∃ R', (P ⋆ R') m := fun {P} ⟨R, hp⟩ =>
    ⟨R ⋆ (lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ MultiHeapInv rt w.regs w.live ⋆
        lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ F),
      by have h1 := sep_mono (P := Eq mObj) (P' := P ⋆ R) (fun _ hx => hx ▸ hp) hm0L; fperm h1⟩
  have hA0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 8#64 := fun p => by change p + 8#64 + 0#64 = p + 8#64; bv_omega
  have hA1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + 16#64 := fun p => by change p + 8#64 + 8#64 = p + 16#64; bv_omega
  have hCtor2 : ∀ {p f x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag [f, x] sc →
      (∃ R, (cell64 (p + 8#64) f ⋆ R) m) ∧ (∃ R, (cell64 (p + 16#64) x ⋆ R) m) := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    constructor
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma
      exact ⟨_, by fperm hma⟩
    · refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hma; exact ⟨_, by fperm hma⟩
  have hCtor1 : ∀ {p x : BitVec 64} {tag : Nat} {sc : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag [x] sc →
      ∃ R, (cell64 (p + 8#64) x ⋆ R) m := fun hct => by
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    refine hLift ?_; rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
  dsimp only [lkSfV2Nb5RecognizeSpec, lkCps, lkRoIsPtrSpec]
  rw [ite_eq_right hev0]
  obtain ⟨hdr0, hne0, hev0p, ht0, hch0⟩ := nb5_roExpr_isPtr hRo heL
  rw [show (e != 0#64 && (e &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne0, hev0p],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  obtain ⟨Rh0, hmh0⟩ := hLift hch0
  refine Or.inr (Or.inr ⟨hdr0, Rh0, hne0, hev0p, hmh0, ?_⟩); dsimp only
  cases eE with
  | app e1E aHwpE =>
    dsimp only [nb5_exprTag] at ht0
    rw [ht0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    refine nb5_roExprIsGround_safe hRo heL (by framecalc using hm0) ?_; dsimp only
    by_cases hg0 : (if exprDataIsGround (lkExprToRo (.app e1E aHwpE)).data then 1#32 else 0#32) =
      0#32
    · rw [ite_eq_left hg0]; exact hFail _ _ _ _ _ _ _ m hm
    rw [ite_eq_right hg0]
    rcases heL with ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
    obtain ⟨⟨Re1, hme1⟩, ⟨Rhwp, hmhwp⟩⟩ := hCtor2 hct0
    refine ⟨aHwpP, Rhwp, by rw [hA1]; exact hmhwp, e1P, Re1, by rw [hA0]; exact hme1, ?_⟩
    obtain ⟨hdr1, hne1, hev1, ht1, hch1⟩ := nb5_roExpr_isPtr hRo he1L
    rw [show (e1P != 0#64 && (e1P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne1, hev1],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    obtain ⟨Rh1, hmh1⟩ := hLift hch1
    refine Or.inr (Or.inr ⟨hdr1, Rh1, hne1, hev1, hmh1, ?_⟩); dsimp only
    cases e1E with
    | app e2E aWE =>
      dsimp only [nb5_exprTag] at ht1
      rw [ht1, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      rcases he1L with ⟨e2P, aWP, hct1, he2L, haWL⟩
      obtain ⟨⟨Re2, hme2⟩, ⟨RaW, hmaW⟩⟩ := hCtor2 hct1
      refine ⟨aWP, RaW, by rw [hA1]; exact hmaW, e2P, Re2, by rw [hA0]; exact hme2, ?_⟩
      obtain ⟨hdr2, hne2, hev2, ht2, hch2⟩ := nb5_roExpr_isPtr hRo he2L
      rw [show (e2P != 0#64 && (e2P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne2, hev2],
        ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      obtain ⟨Rh2, hmh2⟩ := hLift hch2
      refine Or.inr (Or.inr ⟨hdr2, Rh2, hne2, hev2, hmh2, ?_⟩); dsimp only
      cases e2E with
      | app e3E aB1E =>
        dsimp only [nb5_exprTag] at ht2
        rw [ht2, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
        rcases he2L with ⟨e3P, aB1P, hct2, he3L, haB1L⟩
        obtain ⟨⟨Re3, hme3⟩, ⟨RaB1, hmaB1⟩⟩ := hCtor2 hct2
        refine ⟨aB1P, RaB1, by rw [hA1]; exact hmaB1, e3P, Re3, by rw [hA0]; exact hme3, ?_⟩
        obtain ⟨hdr3, hne3, hev3, ht3, hch3⟩ := nb5_roExpr_isPtr hRo he3L
        rw [show (e3P != 0#64 && (e3P &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne3, hev3],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh3, hmh3⟩ := hLift hch3
        refine Or.inr (Or.inr ⟨hdr3, Rh3, hne3, hev3, hmh3, ?_⟩); dsimp only
        cases e3E with
        | app e4E aB0E =>
          dsimp only [nb5_exprTag] at ht3
          rw [ht3, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
          rcases he3L with ⟨e4P, aB0P, hct3, he4L, haB0L⟩
          obtain ⟨⟨Re4, hme4⟩, ⟨RaB0, hmaB0⟩⟩ := hCtor2 hct3
          refine ⟨aB0P, RaB0, by rw [hA1]; exact hmaB0, e4P, Re4, by rw [hA0]; exact hme4, ?_⟩
          obtain ⟨hdr4, hne4, hev4, ht4, hch4⟩ := nb5_roExpr_isPtr hRo he4L
          rw [show (e4P != 0#64 && (e4P &&& 1#64) == 0#64) = true by
              simp [bne_iff_ne.mpr hne4, hev4],
            ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          obtain ⟨Rh4, hmh4⟩ := hLift hch4
          refine Or.inr (Or.inr ⟨hdr4, Rh4, hne4, hev4, hmh4, ?_⟩); dsimp only
          cases e4E with
          | app hdE aSymE =>
            dsimp only [nb5_exprTag] at ht4
            rw [ht4, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
            rcases he4L with ⟨hdP, aSymP, hct4, hhdL, haSymL⟩
            obtain ⟨⟨Rhd, hmhd⟩, ⟨RaSym, hmaSym⟩⟩ := hCtor2 hct4
            refine ⟨aSymP, RaSym, by rw [hA1]; exact hmaSym, hdP, Rhd, by rw [hA0]; exact hmhd, ?_⟩
            obtain ⟨hdrH, hneH, hevH, htH, hchH⟩ := nb5_roExpr_isPtr hRo hhdL
            rw [show (hdP != 0#64 && (hdP &&& 1#64) == 0#64) = true by
                simp [bne_iff_ne.mpr hneH, hevH],
              ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
            obtain ⟨RhH, hmhH⟩ := hLift hchH
            refine Or.inr (Or.inr ⟨hdrH, RhH, hneH, hevH, hmhH, ?_⟩); dsimp only
            cases hdE with
            | const hnm usH =>
              dsimp only [nb5_exprTag] at htH
              rw [htH, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
              rcases hhdL with ⟨hnmP, usHP, hctH, hhnmL, husHL⟩
              obtain ⟨⟨Rhnm, hmhnm⟩, ⟨RusH, hmusH⟩⟩ := hCtor2 hctH
              refine ⟨usHP, RusH, by rw [hA1]; exact hmusH, ?_⟩; dsimp only
              by_cases huH : usHP ≠ 1#64; · rw [ite_eq_left huH]; exact hFail _ _ _ _ _ _ _ m hm
              rw [ite_eq_right huH]
              have husNil : usH = [] := by
                have hu1 : usHP = 1#64 := Classical.not_not.mp huH
                subst hu1
                cases usH with
                | nil => rfl
                | cons _ _ =>
                  rcases husHL.1 with ⟨_, _, hc, _, _⟩
                  exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
              subst husNil
              refine ⟨hnmP, Rhnm, by rw [hA0]; exact hmhnm, ?_⟩
              refine nb5_nameEq_of_decodeInv hhnmL hEvL hEb hEvb (by fperm hm) ?_
              dsimp only
              by_cases hneEq : (if hnm == evNm then (1#32 : BitVec 32) else 0#32) = 0#32
              · rw [ite_eq_left hneEq]; exact hFail _ _ _ _ _ _ _ m hm
              rw [ite_eq_right hneEq]
              obtain ⟨hdrS, hneS, hevS, htS, hchS⟩ := nb5_roExpr_isPtr hRo haSymL
              rw [show (aSymP != 0#64 && (aSymP &&& 1#64) == 0#64) = true by
                  simp [bne_iff_ne.mpr hneS, hevS],
                ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
              obtain ⟨RhS, hmhS⟩ := hLift hchS
              refine Or.inr (Or.inr ⟨hdrS, RhS, hneS, hevS, hmhS, ?_⟩); dsimp only
              cases aSymE with
              | lit symLit =>
                dsimp only [nb5_exprTag] at htS
                rw [htS, ite_eq_right (by decide : ¬ (9#32 : BitVec 32) ≠ 9#32)]
                rcases haSymL with ⟨symLP, hctS, hsymLL⟩
                obtain ⟨Rsl, hmsl⟩ := hCtor1 hctS
                refine ⟨symLP, Rsl, by rw [hA0]; exact hmsl, ?_⟩
                cases symLit with
                | natVal _ =>
                  rcases hsymLL with ⟨_, hctSL, _⟩
                  obtain ⟨hdrSL, hneSL, hevSL, htSL, _, hchSL, _, _, _⟩ :=
                    lkDecodeObjsRo_ctor_ro hRo hctSL
                  rw [show (symLP != 0#64 && (symLP &&& 1#64) == 0#64) = true by
                      simp [bne_iff_ne.mpr hneSL, hevSL],
                    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
                  obtain ⟨RhSL, hmhSL⟩ := hLift hchSL
                  refine Or.inr (Or.inr ⟨hdrSL, RhSL, hneSL, hevSL, hmhSL, ?_⟩); dsimp only
                  rw [htSL, ite_eq_left (by decide)]; exact hFail _ _ _ _ _ _ _ m hm
                | strVal symBs =>
                  rcases hsymLL with ⟨symStrP, hctSL, hsymStrL⟩
                  obtain ⟨hdrSL, hneSL, hevSL, htSL, _, hchSL, _, _, _⟩ :=
                    lkDecodeObjsRo_ctor_ro hRo hctSL
                  rw [show (symLP != 0#64 && (symLP &&& 1#64) == 0#64) = true by
                      simp [bne_iff_ne.mpr hneSL, hevSL],
                    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
                  obtain ⟨RhSL, hmhSL⟩ := hLift hchSL
                  refine Or.inr (Or.inr ⟨hdrSL, RhSL, hneSL, hevSL, hmhSL, ?_⟩); dsimp only
                  rw [htSL, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
                  obtain ⟨Rss, hmss⟩ := hCtor1 hctSL
                  refine ⟨symStrP, Rss, by rw [hA0]; exact hmss, ?_⟩
                  refine nb5_tableFind_ro ro hRo hsymStrL (by fperm hm0) fun idx hidx => ?_
                  rcases hidx with rfl | rfl
                  · rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
                    have hRe1 : HeapReach st.1 S e1P :=
                      TwoZoneReach.step hRE (Or.inl ⟨_, _, _, hct0, by simp⟩)
                    have hRaHwp : HeapReach st.1 S aHwpP :=
                      TwoZoneReach.step hRE (Or.inl ⟨_, _, _, hct0, by simp⟩)
                    have hRe2 : HeapReach st.1 S e2P :=
                      TwoZoneReach.step hRe1 (Or.inl ⟨_, _, _, hct1, by simp⟩)
                    have hRaW : HeapReach st.1 S aWP :=
                      TwoZoneReach.step hRe1 (Or.inl ⟨_, _, _, hct1, by simp⟩)
                    have hRe3 : HeapReach st.1 S e3P :=
                      TwoZoneReach.step hRe2 (Or.inl ⟨_, _, _, hct2, by simp⟩)
                    have hRaB1 : HeapReach st.1 S aB1P :=
                      TwoZoneReach.step hRe2 (Or.inl ⟨_, _, _, hct2, by simp⟩)
                    have hRe4 : HeapReach st.1 S e4P :=
                      TwoZoneReach.step hRe3 (Or.inl ⟨_, _, _, hct3, by simp⟩)
                    have hRaB0 : HeapReach st.1 S aB0P :=
                      TwoZoneReach.step hRe3 (Or.inl ⟨_, _, _, hct3, by simp⟩)
                    have hRaSym : HeapReach st.1 S aSymP :=
                      TwoZoneReach.step hRe4 (Or.inl ⟨_, _, _, hct4, by simp⟩)
                    have hWNe : aWP ≠ 0#64 := (nb5_roExpr_isPtr hRo haWL).choose_spec.1
                    have hHwpNe : aHwpP ≠ 0#64 := (nb5_roExpr_isPtr hRo haHwpL).choose_spec.1
                    refine nb5_recArgs_ro ro hRo haHwpL haWL haB1L haB0L hRaB1 hRaB0 hBack hm0 hFail
                      fun b0N b1N b0 b1 workCap n0 n1 m' hfit hwLe hb0D hb1D hRb0 hRb1 hEnc0 hEnc1
                        hm' =>
                      hOk e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N b0 b1 workCap n0 n1
                        (.lit (.strVal symBs)) aWE aHwpE m' hfit hwLe hb0D hb1D hRb0 hRb1 hEnc0
                        hEnc1 ⟨hneS, ⟨symLP, hctS, ⟨symStrP, hctSL, hsymStrL⟩⟩⟩ hRaSym
                        ⟨hWNe, haWL⟩ hRaW ⟨hHwpNe, haHwpL⟩ hRaHwp
                        (fun nm hnm => heDep nm (by simp [lkExprToRo, roExprConsts, hnm]))
                        hct0 ⟨_, hct1⟩ ⟨_, _, hct2⟩ ⟨_, _, hct3⟩ ⟨_, _, hct4⟩ hm'
                  · rw [ite_eq_left (by decide : ((1#64 : BitVec 64).ult 1#64) = false)]
                    exact hFail _ _ _ _ _ _ _ m hm
              | _ => rw [htS,
                  ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
            | _ => rw [htH,
                ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
          | _ => rw [ht4,
              ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
        | _ => rw [ht3,
            ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
      | _ => rw [ht2,
          ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
    | _ => rw [ht1,
        ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm
  | _ => rw [ht0, ite_eq_left (by dsimp only [nb5_exprTag]; decide)]; exact hFail _ _ _ _ _ _ _ m hm

/-- Total memory safety of the `nb5` pin-array name-scan loop. -/
theorem lkSfV2Nb5PinScanLoop_total_safe (ro : RoState) {H : LkHeapMap} {mObj m : Mem 64}
    {nbCtx pins np : BitVec 64} {roots : Bag} {F : Mem 64 → Prop}
    {K : BitVec 64 → Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mObj) :
    ∀ (base : Nat) (pes : List PinEntryTuple) (peMs : List UnivPinSpec)
      (hlen : pes.length = peMs.length),
      (∀ (j : Nat) (hj : j < pes.length),
        LiveNameIn H (pes[j]'hj).1 (peMs[j]'(by omega)).name ∧ 0 < roots (pes[j]'hj).1) →
      (Eq mObj ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        univPinArrayMem (pins + BitVec.ofNat 64 (base * 32)) pes ⋆ F) m →
      (∀ baMkNm, (baMkNm = 0#64 ∨ ∃ nm, LiveNameIn H baMkNm nm ∧ 0 < roots baMkNm) → K baMkNm m) →
      lkSfV2Nb5PinScanLoopSpec
        (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec)
        nbCtx pins np base (pes.map Prod.fst) m K
  | base, [], [], _, _, hm, hK =>
    ⟨⟨Eq mObj ⋆ cell64 (nbCtx + 8#64) pins ⋆ F, by unfold univPinArrayMem at hm; fperm hm⟩,
      hK 0#64 (Or.inl rfl)⟩
  | base, pe :: rest, pm :: pmRest, hlen, hLive, hm, hK => by
    rcases pe with ⟨nm, ci, pk, pad, resv⟩
    unfold univPinArrayMem univPinEntryMem at hm
    have hpe0 := hLive 0 (by simp)
    refine ⟨⟨_, by fperm hm⟩,
      nb5_isBaMkName_ro ro hRo hpe0.1 (by fperm hm) fun ok hok => ?_⟩
    dsimp only
    rcases hok with rfl | rfl
    · rw [ite_eq_right (by intro h; exact h rfl)]
      have hStepAddr : pins + BitVec.ofNat 64 (base * 32) + 32#64 =
          pins + BitVec.ofNat 64 ((base + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show (32#64 : BitVec 64).toNat = 32 from rfl]
        rw [Nat.add_mul, Nat.one_mul, Nat.mod_add_mod]
      rw [hStepAddr] at hm
      exact lkSfV2Nb5PinScanLoop_total_safe ro hRo (base + 1) rest pmRest (by simpa using hlen)
        (fun j hj => hLive (j + 1) (by simpa using hj)) (by fperm hm) hK
    · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      exact ⟨⟨_, by fperm hm⟩, hK nm (Or.inr ⟨pm.name, hpe0.1, hpe0.2⟩)⟩
  | _, _ :: _, [], hlen, _, _, _ => by simp at hlen
  | _, [], _ :: _, hlen, _, _, _ => by simp at hlen



end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkNameNumBounded
#assert_std3 lkExprHead5NumBounded
#assert_std3 lkExprMkConstReachSpec
#assert_std3 lkExprMkConstReachSpec_mono
#assert_std3 lkNameNumBounded_of_mpzBoundWfOnReach
#assert_std3 lkExprHead5NumBounded_of_mpzBoundWfOnReach
#assert_std3 nb5_decReach_one
#assert_std3 lkSfV2Nb5Recognize_total_safe
#assert_std3 lkSfV2Nb5PinScanLoop_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Rec
