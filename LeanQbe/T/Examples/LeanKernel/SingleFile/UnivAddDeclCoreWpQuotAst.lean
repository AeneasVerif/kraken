/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Composed Quot AST Builders on `UnivEnvAt` (`UnivAddDeclCoreWpQuotAst`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) composed Quot AST-builder stepping
lemmas on `UnivEnvAt` for both:
- **Phase A (`lkLeanCheckEqTypeSpec`, `eqQ = true`)**: `univEnvAt_quotMkExpectedEqType_step` and
  `univEnvAt_quotMkExpectedEqReflType_step` returning exact `TempDagWf` + `EnvSlotsIn` preservation.
- **Phase B (`lkLeanEnvAddQuotSpec`, `eqQ = false`)**: `univEnvAt_quotMkLpsUV_step`,
  `univEnvAt_quotMkType_step`, `univEnvAt_quotMkMkType_step`, `univEnvAt_quotMkLiftType_step`,
  `univEnvAt_quotMkIndType_step`, and `univEnvAt_quotMkCinfoExp_step` with `LkHeapLeInc` and exact
  `lkRcIsLastRef = false` tracking for `lkQuotRbUnwind`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst

open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotAst leaked forbidden ISA imports: {bad.toList}"

/-! ## 1. Packed UTF-8 & BinderInfo Helpers -/

private theorem ba_toList_eq_data (ba : ByteArray) : ba.toList = ba.data.toList := by
  have h : ∀ (n i : Nat) (acc : List UInt8), i + n = ba.size →
      ByteArray.toList.loop ba i acc = acc.reverse ++ ba.data.toList.drop i := by
    intro n; induction n with
    | zero =>
      intro i acc hi; rw [ByteArray.toList.loop.eq_1]
      have hge : ¬ i < ba.size := by omega
      simp only [hge, ↓reduceIte]
      have hdrop : ba.data.toList.drop i = [] := List.drop_eq_nil_of_le (by
        rw [Array.length_toList]; change ba.size ≤ i; omega)
      rw [hdrop, List.append_nil]
    | succ k ih =>
      intro i acc hi; rw [ByteArray.toList.loop.eq_1]
      have hlt : i < ba.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (ba.get! i :: acc) (by omega), List.reverse_cons, List.append_assoc]
      congr 1
      have hltL : i < ba.data.toList.length := by rw [Array.length_toList]; exact hlt
      rw [List.drop_eq_getElem_cons hltL]
      have hget : ba.get! i = ba.data.toList[i]'hltL := by simp [ByteArray.get!, hlt]
      rw [hget]; rfl
  simpa [ByteArray.toList] using h ba.size 0 [] (by omega)

public theorem packed_bytes_toUTF8 (spec : BitVec 64) (s : String)
    (h : lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64) = s.toUTF8.data.toList) :
    lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64) = s.toUTF8.toList := by
  rw [ba_toList_eq_data]; exact h

private theorem packed_name_eqs :
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000061#64 >>> 48).toNat
      (0x0001000100000061#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "a" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000062#64 >>> 48).toNat
      (0x0001000100000062#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "b" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000066#64 >>> 48).toNat
      (0x0001000100000066#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "f" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000071#64 >>> 48).toNat
      (0x0001000100000071#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "q" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000072#64 >>> 48).toNat
      (0x0001000100000072#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "r" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x000200010000B1CE#64 >>> 48).toNat
      (0x000200010000B1CE#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "α" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x000200010000B2CE#64 >>> 48).toNat
      (0x000200010000B2CE#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "β" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
      (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "mk" := by
  unfold lkStrName1
  exact ⟨congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl)⟩

private theorem bi_default_eq :
    ((0#32 &&& 3#32).setWidth 8).toNat.toUInt8 = LkBinderInfo.default.toU8.toNat.toUInt8 := by
  decide

private theorem bi_implicit_eq :
    ((1#32 &&& 3#32).setWidth 8).toNat.toUInt8 = LkBinderInfo.implicit.toU8.toNat.toUInt8 := by
  decide

private theorem lkLevelMkParamSpec_mono_q : SpecMono lkLevelMkParamSpec :=
  fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm, hO, hK⟩ hi =>
    ⟨nh, r, l, rm, R, hA, hm,
      fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2 => hi _ _ h2,
      fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkLevel_zero_db : LkLevel.zero.DepthBounded := by
  unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide

private theorem lkLevel_param_db (nm : LkName) : (LkLevel.param nm).DepthBounded := by
  simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]

private theorem lkLevel_max1u_db (nm : LkName) :
    (LkLevel.max (.succ .zero) (.param nm)).DepthBounded := by
  simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]

private theorem lkLvlDataDepth_mk0 (h : BitVec 64) :
    lkLvlDataDepth (lkLevelMkData h 0 false true) = 0 := by
  unfold lkLvlDataDepth lkLevelMkData
  simp only [show ¬ (0 > lkLevelMaxDepth) by unfold lkLevelMaxDepth; decide, ↓reduceIte,
    Bool.false_eq_true, BitVec.zero_shiftLeft, BitVec.or_zero]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : (h &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl]
    have := Nat.and_le_right (n := h.toNat) (m := 2 ^ 32 - 1); omega
  have h2 : ((h &&& 0xFFFFFFFF#64) ||| (1#64 <<< 33)).toNat < 2 ^ 40 := by
    rw [BitVec.toNat_or, show (1#64 <<< 33 : BitVec 64).toNat = 2 ^ 33 from rfl]
    exact Nat.or_lt_two_pow (by omega) (by omega)
  exact Nat.div_eq_of_lt h2

private theorem liveNameIn_heap_of_nonSc {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) (hns : isTaggedScalar p = false) :
    p ≠ 0#64 ∧ ∃ eo, H p = some eo := by
  cases nm with
  | anonymous => rw [h] at hns; cases hns
  | str _ _ =>
    rcases h with ⟨_, _, ⟨hp0, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact ⟨hp0, eo, heo⟩
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨hp0, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact ⟨hp0, eo, heo⟩
    · cases hp

/-! ## 2. Shared Composed Helpers (`RelTy`, `Const1`) & Phase A (`ExpectedEq*`) -/

private theorem univEnvAt_quotMkRelTy_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkRelTySpec (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkRelTySpec (rt, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H' op,
          H p = none ∧ H' p = some op ∧
          FreshAllocLog H H' (fun _ _ => False) ∧
          LiveExprIn H' p lkQuotRelTy ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkRelTySpec] at hSpec ⊢
  refine lkCps_mono lkExprMkSortSpec_mono_q
    (univEnvAt_exprMkSort_step (lv := .zero) lkLevel_zero_db hEnv rfl hSpec) ?_
  rintro ⟨prop, ⟨⟩⟩ m1 ⟨h1, hRes1⟩
  have hStep2 : lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ())
      (fun (b1, ()) m2 =>
        lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, b1, prop, 0#32, ())
          (fun (inner, ()) =>
            lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (b0, ()) =>
              lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, b0, inner, 0#32, ()) Q)) m2 ∧
        (prop ≠ 0#64 → b1 ≠ 0#64 → ∃ H2,
          FreshAllocLog H H2 (fun _ _ => False) ∧
          (H prop = none ∧ ∃ op, H2 prop = some op) ∧ (H b1 = none ∧ ∃ ob, H2 b1 = some ob) ∧
          LiveExprIn H2 prop (.sort .zero) ∧ LiveExprIn H2 b1 (.bvar 1) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H2 m2 ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m2))) m1 := by
    by_cases hp1 : prop = 0#64
    · exact lkCps_mono lkExprMkBVarSpec_mono_q h1 fun ⟨b1, ⟨⟩⟩ m2 h2 =>
        ⟨h2, fun hne _ => absurd hp1 hne⟩
    · obtain ⟨o1, hHnone1, hLog1, hLive1, hEnv1, hPres1⟩ := hRes1 hp1
      have hLog01 : FreshAllocLog H (H.insert prop o1) (fun _ _ => False) :=
        hLog1.mono fun _ _ ⟨_, h1eq, _, hns⟩ => by rw [h1eq] at hns; exact absurd hns (by decide)
      refine lkCps_mono lkExprMkBVarSpec_mono_q
        (univEnvAt_exprMkBVar_step (by unfold lkExprMaxBvr; decide) hEnv1 h1) ?_
      rintro ⟨b1, ⟨⟩⟩ m2 ⟨h2, hRes2⟩
      refine ⟨h2, fun _ hb1 => ?_⟩
      obtain ⟨o2, hHnone2, hLog2, hLive2, hEnv2, hPres2⟩ := hRes2 hb1
      have hLog02 := freshAllocLog_extend hLog01 hLog2 fun _ _ _ hf => False.elim hf
      have hpIn2 : ∃ op, ((H.insert prop o1).insert b1 o2) prop = some op :=
        let ⟨op, hop, _⟩ := hLog2.1.1 prop o1 trivial (by simp [LkHeapMap.insert]); ⟨op, hop⟩
      exact ⟨_, hLog02, ⟨hHnone1, hpIn2⟩,
        ⟨h0_none_of_fresh hLog01.1.1 hHnone2, o2, by simp [LkHeapMap.insert]⟩,
        liveExprIn_mono hLog2.1.1 hLive1, hLive2, hEnv2,
        fun H_ref hRef => hPres2 H_ref (hPres1 H_ref hRef)⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q hStep2 ?_
  rintro ⟨b1, ⟨⟩⟩ m2 ⟨h2, hPre2⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (univEnvAt_quotMkForall_cond (C := prop ≠ 0#64 ∧ b1 ≠ 0#64) (H0 := H)
      (Ext := fun _ _ => False) (Keep := fun _ => True) (et := .bvar 1) (eb := .sort .zero)
      (biVal := .default) (by decide) bi_default_eq (fun _ _ => trivial)
      (fun hpb _ _ => let ⟨H2, hL, hDp, hDb, hLp, hLb, hE, _⟩ := hPre2 hpb.1 hpb.2
        ⟨H2, trivial, hL, hDb, hDp, hLb, hLp, hE⟩) h2) ?_
  rintro ⟨inner, ⟨⟩⟩ m3 ⟨h3, hInNe, hRes3⟩
  have hStep4 : lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ())
      (fun (b0, ()) m4 =>
        lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, b0, inner, 0#32, ()) Q m4 ∧
        (inner ≠ 0#64 → b0 ≠ 0#64 → ∃ H4,
          FreshAllocLog H H4 (fun _ _ => False) ∧
          (H inner = none ∧ ∃ oi, H4 inner = some oi) ∧
          (H b0 = none ∧ ∃ ob, H4 b0 = some ob) ∧
          LiveExprIn H4 inner (.forallE (lkStrName1 "a") (.bvar 1) (.sort .zero) .default) ∧
          LiveExprIn H4 b0 (.bvar 0) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H4 m4 ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m4))) m3 := by
    by_cases hi0 : inner = 0#64
    · exact lkCps_mono lkExprMkBVarSpec_mono_q h3 fun ⟨b0, ⟨⟩⟩ m4 h4 =>
        ⟨h4, fun hne _ => absurd hi0 hne⟩
    · have hbp := hInNe hi0
      obtain ⟨_, _, _, _, _, _, _, hPres2⟩ := hPre2 hbp.2 hbp.1
      obtain ⟨H3, _, hLog3, ⟨h0i, oi, hHi⟩, hLive3, hEnv3, hPres3⟩ := hRes3 ⟨hbp.2, hbp.1⟩ hi0
      refine lkCps_mono lkExprMkBVarSpec_mono_q
        (univEnvAt_exprMkBVar_step (by unfold lkExprMaxBvr; decide) hEnv3 h3) ?_
      rintro ⟨b0, ⟨⟩⟩ m4 ⟨h4, hRes4⟩
      refine ⟨h4, fun _ hb0 => ?_⟩
      obtain ⟨o4, hHnone4, hLog4, hLive4, hEnv4, hPres4⟩ := hRes4 hb0
      have hLog04 := freshAllocLog_extend hLog3 hLog4 fun _ _ _ hf => False.elim hf
      obtain ⟨oi4, hoi4, _⟩ := hLog4.1.1 inner oi trivial hHi
      rw [packed_name_eqs.1] at hLive3
      exact ⟨_, hLog04, ⟨h0i, oi4, hoi4⟩,
        ⟨h0_none_of_fresh hLog3.1.1 hHnone4, o4, by simp [LkHeapMap.insert]⟩,
        liveExprIn_mono hLog4.1.1 hLive3, hLive4, hEnv4,
        fun H_ref hRef => hPres4 H_ref (hPres3 H_ref (hPres2 H_ref hRef))⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q hStep4 ?_
  rintro ⟨b0, ⟨⟩⟩ m4 ⟨h4, hPre4⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (univEnvAt_quotMkForall_cond (C := inner ≠ 0#64 ∧ b0 ≠ 0#64) (H0 := H)
      (Ext := fun _ _ => False) (Keep := fun _ => True) (et := .bvar 0)
      (eb := .forallE (lkStrName1 "a") (.bvar 1) (.sort .zero) .default)
      (biVal := .default) (by decide) bi_default_eq (fun _ _ => trivial)
      (fun hbi _ _ => let ⟨H4, hL, hDi, hDb, hLi, hLb, hE, _⟩ := hPre4 hbi.1 hbi.2
        ⟨H4, trivial, hL, hDb, hDi, hLb, hLi, hE⟩) h4) ?_
  rintro ⟨rel, ⟨⟩⟩ m5 ⟨hQ5, hRelNe, hRes5⟩
  refine ⟨hQ5, fun hrel => ?_⟩
  have hbi := hRelNe hrel
  obtain ⟨_, _, _, _, _, _, _, hPres4⟩ := hPre4 hbi.2 hbi.1
  obtain ⟨H5, _, hLog5, ⟨h0r, or_, hHr⟩, hLive5, hEnv5, hPres5⟩ := hRes5 ⟨hbi.2, hbi.1⟩ hrel
  rw [packed_name_eqs.1] at hLive5
  exact ⟨H5, or_, h0r, hHr, hLog5, hLive5, hEnv5,
    fun H_ref hRef => hPres5 H_ref (hPres4 H_ref hRef)⟩

private theorem univEnvAt_quotMkConst1_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm lvl : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {nmVal : LkName} {lvVal : LkLevel} {m : Mem 64} {Q : Post [i64]}
    (hdb : lvVal.DepthBounded)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hNm : LiveNameIn H nm nmVal) (hLv : LiveLevelIn H lvl lvVal)
    (hSpec : lkQuotMkConst1Spec (rt, nm, lvl, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkConst1Spec (rt, nm, lvl, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H' op us,
          H p = none ∧ H' p = some op ∧ op.pay.children = [nm, us] ∧ H us = none ∧
          FreshAllocLog H H'
            (fun x c => (x = p ∧ c = nm ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∨
              (x = us ∧ c = lvl ∧ c ≠ 0#64 ∧ isTaggedScalar c = false)) ∧
          (∀ eo, H nm = some eo → ∃ eo', H' nm = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
          (∀ eo, H lvl = some eo → ∃ eo', H' lvl = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
          LiveExprIn H' p (.const nmVal [lvVal]) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkConst1Spec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv (liveLevelIn_in_heap_or_scalar_q hLv) hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hLog1, hNL1, hEnv1, hPres1⟩
  let H1 := H.incAtN lvl 1
  have hLv1 := liveLevelIn_mono hLog1.1.1 hLv
  have hNm1 := liveNameIn_mono hLog1.1.1 hNm
  refine lkCps_mono lkListConsSpec_mono_q
    (univEnvAt_listCons_step (R_el := fun H' u p => LiveLevelIn H' p u)
      (fun hle h => liveLevelIn_mono hle h) hEnv1 hLv1 (as := []) rfl h1) ?_
  rintro ⟨us, ⟨⟩⟩ m2 ⟨h2, hRes2⟩
  dsimp only at h2 ⊢
  by_cases hus0 : us = 0#64
  · rw [ite_eq_left hus0] at h2 ⊢; exact ⟨h2, fun h => absurd rfl h⟩
  rw [ite_eq_right hus0] at h2 ⊢
  obtain ⟨ous, hH1usNone, _, hLog2, hUs2, hEnv2, hPres2⟩ := hRes2 hus0
  let H2 := H1.insert us ous
  have h0us : H us = none := h0_none_of_fresh hLog1.1.1 hH1usNone
  have hNm2 := liveNameIn_mono hLog2.1.1 hNm1
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv2 (liveNameIn_in_heap_or_scalar_q hNm2) h2) ?_
  rintro ⟨⟩ m3 ⟨h3, hLog3, hNL3, hEnv3, hPres3⟩
  let H3 := H2.incAtN nm 1
  have hNm3 := liveNameIn_mono hLog3.1.1 hNm2
  have hUs3 : LkListRealizes H3 LkPersistMap.empty (LkLevel.Realizes H3 LkPersistMap.empty)
      [lvVal] us := by
    rcases hUs2 with ⟨hp_, tp_, ⟨hp0_, hpns_, ⟨o_, ho_, ht_, hoth_, hpay_⟩ | ⟨_, hp_, _⟩⟩, hl_, hr_⟩
    · obtain ⟨o3, ho3, hp3, ht3, ho3', _⟩ := hLog3.1.1 us o_ trivial ho_
      exact ⟨hp_, tp_, ⟨hp0_, hpns_, Or.inl ⟨o3, ho3, by rw [ht3, ht_], by rw [ho3', hoth_],
        by rw [hp3, hpay_]⟩⟩, liveLevelIn_mono hLog3.1.1 hl_, hr_⟩
    · cases hp_
  refine lkCps_mono lkExprMkConstSpec_mono_q
    (univEnvAt_exprMkConst_step (fun lv hlv => (List.mem_singleton.mp hlv) ▸ hdb)
      hEnv3 hNm3 hUs3 h3) ?_
  rintro ⟨p, ⟨⟩⟩ m4 ⟨hQ4, hRes4⟩
  refine ⟨hQ4, fun hp0 => ?_⟩
  obtain ⟨op, hH3pNone, hopCh, hLog4, hLive4, hEnv4, hPres4⟩ := hRes4 hp0
  let H4 := H3.insert p op
  let Ext : BitVec 64 → BitVec 64 → Prop :=
    fun x c => (x = p ∧ c = nm ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∨
      (x = us ∧ c = lvl ∧ c ≠ 0#64 ∧ isTaggedScalar c = false)
  have hLog02 : FreshAllocLog H H2 Ext :=
    freshAllocLog_extend (hLog1.mono fun _ _ hf => False.elim hf) hLog2
      fun _ c _ ⟨hxu, hc1, hc0, hcns⟩ => by
        rcases hc1 with rfl | h1eq
        · exact Or.inr (Or.inr ⟨hxu, rfl, hc0, hcns⟩)
        · rw [h1eq] at hcns; exact absurd hcns (by decide)
  have hLog03 : FreshAllocLog H H3 Ext :=
    freshAllocLog_extend hLog02 hLog3 fun _ _ _ hf => False.elim hf
  obtain ⟨ous3, hous3, _⟩ := hLog3.1.1 us ous trivial (by simp [LkHeapMap.insert])
  have hLog04 : FreshAllocLog H H4 Ext :=
    freshAllocLog_extend hLog03 hLog4 fun _ c _ ⟨hxp, hcm, hc0, hcns⟩ => by
      rcases hcm with rfl | rfl
      · exact Or.inr (Or.inl ⟨hxp, rfl, hc0, hcns⟩)
      · exact Or.inl ⟨h0us, ous3, hous3⟩
  refine ⟨H4, op, us, h0_none_of_fresh hLog03.1.1 hH3pNone,
    by dsimp only [H4]; simp [LkHeapMap.insert],
    hopCh, h0us, hLog04, fun eo heo => ?_, fun eo heo => ?_, hLive4, hEnv4,
    fun H_ref hRef => hPres4 H_ref (hPres3 H_ref (hPres2 H_ref (hPres1 H_ref hRef)))⟩
  · obtain ⟨eo2, heo2, _⟩ := hLog02.1.1 nm eo trivial heo
    obtain ⟨eo3, heo3, hnl3⟩ := hNL3 eo2 heo2
    exact hLog4.1.2 nm eo3 heo3 hnl3
  · obtain ⟨eo1, heo1, hnl1⟩ := hNL1 eo heo
    exact (hLog2.1.trans (hLog3.1.trans hLog4.1)).2 lvl eo1 heo1 hnl1

public section

/-- `lkQuotMkExpectedEqTypeSpec` step on `UnivEnvAt`, returning exact `TempDagWf` for dropping
`expEq` via `univEnvAt_drop_temp_step`. -/
theorem univEnvAt_quotMkExpectedEqType_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr uName : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {uNmVal : LkName} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hU : LiveNameIn H0 uName uNmVal)
    (hSpec : lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m
      (fun (expEq, ()) m' =>
        Q (expEq, ()) m' ∧
        (expEq ≠ 0#64 → ∃ H' o_exp u,
          H0 expEq = none ∧ H' expEq = some o_exp ∧
          LkHeapLeInc H0 H' ∧
          LiveExprIn H' expEq (lkExpectedEqType uNmVal) ∧
          TempDagWf H' (fun x => H0 x = none ∧ ∃ o, H' x = some o)
            (fun x => x = uName ∧ isTaggedScalar uName = false) (fun _ => u) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkExpectedEqTypeSpec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv (liveNameIn_in_heap_or_scalar_q hU) hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hLog1, hNL1, hEnv1, hPres1⟩
  let H1 := H0.incAtN uName 1
  have hU1 := liveNameIn_mono hLog1.1.1 hU
  refine lkCps_mono lkLevelMkParamSpec_mono_q (univEnvAt_levelMkParam_step hEnv1 hU1 h1) ?_
  rintro ⟨u, ⟨⟩⟩ m2 ⟨h2, hRes2⟩
  dsimp only at h2 ⊢
  by_cases hu0 : u = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact ⟨h2, fun h => absurd rfl h⟩
  rw [ite_eq_right hu0] at h2 ⊢
  obtain ⟨ou, hH1uNone, houCh, hLog2, hLu, hEnv2, hPres2⟩ := hRes2 hu0
  let H2 := H1.insert u ou
  let Ext : BitVec 64 → BitVec 64 → Prop :=
    fun x c => x = u ∧ c = uName ∧ isTaggedScalar uName = false
  let Keep : LkHeapMap → Prop := fun H =>
    (∀ eo, H0 uName = some eo → ∃ eo', H uName = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
    (∃ ou', H u = some ou' ∧ ou'.pay.children = [uName])
  have hKM : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → Keep Ha → Keep Hb := fun hle ⟨hNL, ou', hou', hch⟩ =>
    ⟨fun eo heo => let ⟨e1, h1', hnl1⟩ := hNL eo heo; hle.2 uName e1 h1' hnl1,
     let ⟨ou2, hou2, hpay2, _, _, _⟩ := hle.1 u ou' trivial hou'
     ⟨ou2, hou2, by rw [hpay2, hch]⟩⟩
  have hKeep2 : Keep H2 :=
    ⟨fun eo heo => let ⟨e1, h1', hnl1⟩ := hNL1 eo heo; hLog2.1.2 uName e1 h1' hnl1,
     ⟨ou, by simp [H2, LkHeapMap.insert], houCh⟩⟩
  have hLog02 : FreshAllocLog H0 H2 Ext :=
    freshAllocLog_extend (hLog1.mono fun _ _ hf => False.elim hf) hLog2
      fun _ _ _ ⟨hxu, hcu, _, hcns⟩ => Or.inr ⟨hxu, hcu, hcu ▸ hcns⟩
  have h0u : H0 u = none := h0_none_of_fresh hLog1.1.1 hH1uNone
  refine lkCps_mono lkExprMkSortSpec_mono_q
    (univEnvAt_exprMkSort_step (lv := .param uNmVal) (lkLevel_param_db uNmVal) hEnv2 hLu h2) ?_
  rintro ⟨su, ⟨⟩⟩ m3 ⟨h3, hRes3⟩
  have hStep4 : lkCps lkQuotMkRelTySpec (rt, ())
      (fun (rel, ()) m4 =>
        lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, rel, 1#32, ()) Q m4 ∧
        (su ≠ 0#64 → rel ≠ 0#64 → ∃ H4,
          Keep H4 ∧ FreshAllocLog H0 H4 Ext ∧
          (H0 su = none ∧ ∃ os, H4 su = some os) ∧ (H0 rel = none ∧ ∃ or_, H4 rel = some or_) ∧
          LiveExprIn H4 su (.sort (.param uNmVal)) ∧ LiveExprIn H4 rel lkQuotRelTy ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H4 m4 ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m4))) m3 := by
    by_cases hsu0 : su = 0#64
    · exact lkCps_mono lkQuotMkRelTySpec_mono_q h3 fun ⟨rel, ⟨⟩⟩ m4 h4 =>
        ⟨h4, fun hne _ => absurd hsu0 hne⟩
    · obtain ⟨osu, hH2suNone, hLog3, hLsu, hEnv3, hPres3⟩ := hRes3 hsu0
      let H3 := H2.insert su osu
      have hLog03 := freshAllocLog_extend hLog02 hLog3 fun _ c _ ⟨_, hcu, _, _⟩ =>
        Or.inl ⟨hcu ▸ h0u, ou, by rw [hcu]; dsimp only [H2]; simp [LkHeapMap.insert]⟩
      refine lkCps_mono lkQuotMkRelTySpec_mono_q (univEnvAt_quotMkRelTy_step hEnv3 h3) ?_
      rintro ⟨rel, ⟨⟩⟩ m4 ⟨h4, hRes4⟩
      refine ⟨h4, fun _ hrel => ?_⟩
      obtain ⟨H4, orel, hH3relNone, hH4rel, hLog34, hLrel, hEnv4, hPres4⟩ := hRes4 hrel
      have hLog04 := freshAllocLog_extend hLog03 hLog34 fun _ _ _ hf => False.elim hf
      obtain ⟨osu4, hosu4, _⟩ := hLog34.1.1 su osu trivial (by simp [LkHeapMap.insert])
      exact ⟨H4, hKM (hLog3.1.trans hLog34.1) hKeep2, hLog04,
        ⟨h0_none_of_fresh hLog02.1.1 hH2suNone, osu4, hosu4⟩,
        ⟨h0_none_of_fresh hLog03.1.1 hH3relNone, orel, hH4rel⟩,
        liveExprIn_mono hLog34.1.1 hLsu, hLrel, hEnv4,
        fun H_ref hRef => hPres4 H_ref (hPres3 H_ref (hPres2 H_ref (hPres1 H_ref hRef)))⟩
  refine lkCps_mono lkQuotMkRelTySpec_mono_q hStep4 ?_
  rintro ⟨rel, ⟨⟩⟩ m4 ⟨h4, hPre4⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (univEnvAt_quotMkForall_cond (C := su ≠ 0#64 ∧ rel ≠ 0#64) (H0 := H0) (Ext := Ext)
      (Keep := Keep) (et := .sort (.param uNmVal)) (eb := lkQuotRelTy) (biVal := .implicit)
      (by decide) bi_implicit_eq hKM
      (fun hsr _ _ => let ⟨H4, hK, hL, hDs, hDr, hLs, hLr, hE, _⟩ := hPre4 hsr.1 hsr.2
        ⟨H4, hK, hL, hDs, hDr, hLs, hLr, hE⟩) h4) ?_
  rintro ⟨expEq, ⟨⟩⟩ m5 ⟨hQ5, hExpNe, hRes5⟩
  refine ⟨hQ5, fun hexp => ?_⟩
  have hsr := hExpNe hexp
  obtain ⟨_, _, _, _, _, _, _, _, hPres4⟩ := hPre4 hsr.1 hsr.2
  obtain ⟨H5, ⟨hNL5, ou5, hou5, hou5Ch⟩, hLog5, ⟨h0e, oe, hH5e⟩, hLive5, hEnv5, hPres5⟩ :=
    hRes5 hsr hexp
  rw [packed_name_eqs.2.2.2.2.2.1] at hLive5
  have hDag : TempDagWf H5 (fun x => H0 x = none ∧ ∃ o, H5 x = some o)
      (fun x => x = uName ∧ isTaggedScalar uName = false) (fun _ => u) := by
    refine freshAllocLog_to_tempDagWf hLog5 (fun b ⟨rfl, hns⟩ => ?_) (fun b ⟨rfl, hns⟩ => ?_)
      (fun x c ⟨hxu, hcu, hns⟩ => ⟨⟨hcu, hns⟩, hxu⟩) (fun b o ⟨rfl, _⟩ hu5 => ?_)
    · obtain ⟨hp0, eo, heo⟩ := liveNameIn_heap_of_nonSc hU hns; exact ⟨hp0, hns, eo, heo⟩
    · obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc hU hns; exact hNL5 eo heo
    · rw [hou5] at hu5; injection hu5 with he; subst he; rw [hou5Ch]; simp
  exact ⟨H5, oe, u, h0e, hH5e, hLog5.1, hLive5, hDag, hEnv5,
    fun H_ref hRef => hPres5 H_ref (hPres4 H_ref hRef)⟩

/-- `lkQuotMkExpectedEqReflTypeSpec` step on `UnivEnvAt`, returning exact `TempDagWf` for dropping
`expR` via `univEnvAt_drop_temp_step`. -/
theorem univEnvAt_quotMkExpectedEqReflType_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmEq uName : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {uNmVal : LkName} {m : Mem 64} {Q : Post [i64]}
    (hNe : nmEq ≠ uName)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hEq : LiveNameIn H0 nmEq (lkStrName1 "Eq")) (hU : LiveNameIn H0 uName uNmVal)
    (hSpec : lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m
      (fun (expR, ()) m' =>
        Q (expR, ()) m' ∧
        (expR ≠ 0#64 → ∃ H' o_exp u eqU,
          H0 expR = none ∧ H' expR = some o_exp ∧
          LkHeapLeInc H0 H' ∧
          LiveExprIn H' expR (lkExpectedEqReflType uNmVal) ∧
          TempDagWf H' (fun x => H0 x = none ∧ ∃ o, H' x = some o)
            (fun x => (x = uName ∧ isTaggedScalar uName = false) ∨ x = nmEq)
            (fun b => if b = nmEq then eqU else u) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  have hEqNs : isTaggedScalar nmEq = false := by
    rcases hEq with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns
  dsimp only [lkQuotMkExpectedEqReflTypeSpec, lkQuotMkApp3Spec, lkQuotMkApp2Spec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv (liveNameIn_in_heap_or_scalar_q hU) hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hLog1, hNLu1, hEnv1, hPres1⟩
  let H1 := H0.incAtN uName 1
  have hU1 := liveNameIn_mono hLog1.1.1 hU
  have hEq1 := liveNameIn_mono hLog1.1.1 hEq
  refine lkCps_mono lkLevelMkParamSpec_mono_q (univEnvAt_levelMkParam_step hEnv1 hU1 h1) ?_
  rintro ⟨u, ⟨⟩⟩ m2 ⟨h2, hRes2⟩
  dsimp only at h2 ⊢
  by_cases hu0 : u = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact ⟨h2, fun h => absurd rfl h⟩
  rw [ite_eq_right hu0] at h2 ⊢
  obtain ⟨ou, hH1uNone, houCh, hLog2, hLu, hEnv2, hPres2⟩ := hRes2 hu0
  let H2 := H1.insert u ou
  have h0u : H0 u = none := h0_none_of_fresh hLog1.1.1 hH1uNone
  have hEq2 := liveNameIn_mono hLog2.1.1 hEq1
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (univEnvAt_quotMkConst1_step (lkLevel_param_db uNmVal) hEnv2 hEq2 hLu h2) ?_
  rintro ⟨eqU, ⟨⟩⟩ m3 ⟨h3, hRes3⟩
  -- Build `Ext` and `Keep` once `eqU ≠ 0#64`, carrying `b1..expR`!
  let B : BitVec 64 → Prop := fun x => (x = uName ∧ isTaggedScalar uName = false) ∨ x = nmEq
  let Ext : BitVec 64 → BitVec 64 → Prop := fun x c =>
    (x = u ∧ c = uName ∧ isTaggedScalar uName = false) ∨ (x = eqU ∧ c = nmEq)
  let Keep : LkHeapMap → Prop := fun H =>
    (∀ eo, H0 uName = some eo → ∃ eo', H uName = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
    (∀ eo, H0 nmEq = some eo → ∃ eo', H nmEq = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
    (∃ ou', H u = some ou' ∧ ou'.pay.children = [uName]) ∧
    (∃ oq us, H eqU = some oq ∧ oq.pay.children = [nmEq, us] ∧ H0 us = none) ∧
    LiveLevelIn H u (.param uNmVal) ∧ (H0 u = none ∧ ∃ ou', H u = some ou')
  have hKM : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → Keep Ha → Keep Hb :=
    fun hle ⟨hNLu, hNLe, ⟨ou', hou', hcu⟩, ⟨oq, us, hoq, hcq, h0us⟩, hLv, h0u', ou2, hou2⟩ =>
      ⟨fun eo heo => let ⟨e1, h1', hnl⟩ := hNLu eo heo; hle.2 uName e1 h1' hnl,
       fun eo heo => let ⟨e1, h1', hnl⟩ := hNLe eo heo; hle.2 nmEq e1 h1' hnl,
       let ⟨ou3, hou3, hp3, _, _, _⟩ := hle.1 u ou' trivial hou'; ⟨ou3, hou3, by rw [hp3, hcu]⟩,
       let ⟨oq3, hoq3, hp3, _, _, _⟩ := hle.1 eqU oq trivial hoq
       ⟨oq3, us, hoq3, by rw [hp3, hcq], h0us⟩,
       liveLevelIn_mono hle.1 hLv, h0u',
       let ⟨ou3, hou3, _⟩ := hle.1 u ou2 trivial hou2; ⟨ou3, hou3⟩⟩
  have hLog02 : FreshAllocLog H0 H2 Ext :=
    freshAllocLog_extend (hLog1.mono fun _ _ hf => False.elim hf) hLog2
      fun _ _ _ ⟨hxu, hcu, _, hcns⟩ => Or.inr (Or.inl ⟨hxu, hcu, hcu ▸ hcns⟩)
  have hPre3 : eqU ≠ 0#64 → ∃ H3, Keep H3 ∧ FreshAllocLog H0 H3 Ext ∧
      (H0 eqU = none ∧ ∃ oq, H3 eqU = some oq) ∧
      LiveExprIn H3 eqU (.const (lkStrName1 "Eq") [.param uNmVal]) ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H3 m3 ∧
      (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m3) := by
    intro heqU
    obtain ⟨H3, oq, us, hH2qNone, hH3q, hoqCh, hH2usNone, hLog23, hNLq3, _, hLeq3, hEnv3, hPres3⟩ :=
      hRes3 heqU
    have hLog03 : FreshAllocLog H0 H3 Ext :=
      freshAllocLog_extend hLog02 hLog23 fun _ c _ h => by
        rcases h with ⟨hxp, hcn, _, _⟩ | ⟨_, hcu, _, _⟩
        · exact Or.inr (Or.inr ⟨hxp, hcn⟩)
        · exact Or.inl ⟨hcu ▸ h0u, ou, by rw [hcu]; simp [H2, LkHeapMap.insert]⟩
    have hK3 : Keep H3 := by
      refine ⟨fun eo heo => ?_, fun eo heo => ?_, ?_,
        ⟨oq, us, hH3q, hoqCh, h0_none_of_fresh hLog02.1.1 hH2usNone⟩,
        liveLevelIn_mono hLog23.1.1 hLu, h0u,
        let ⟨ou3, hou3, _⟩ := hLog23.1.1 u ou trivial (by simp [LkHeapMap.insert]); ⟨ou3, hou3⟩⟩
      · obtain ⟨e1, h1', hnl1⟩ := hNLu1 eo heo
        exact (hLog2.1.trans hLog23.1).2 uName e1 h1' hnl1
      · obtain ⟨e2, h2', _⟩ := hLog02.1.1 nmEq eo trivial heo; exact hNLq3 e2 h2'
      · obtain ⟨ou3, hou3, hp3, _, _, _⟩ := hLog23.1.1 u ou trivial (by simp [LkHeapMap.insert])
        exact ⟨ou3, hou3, by rw [hp3, houCh]⟩
    exact ⟨H3, hK3, hLog03, ⟨h0_none_of_fresh hLog02.1.1 hH2qNone, oq, hH3q⟩, hLeq3, hEnv3,
      fun H_ref hRef => hPres3 H_ref (hPres2 H_ref (hPres1 H_ref hRef))⟩
  -- Helper: advance across `lkExprMkBVarSpec (rt, lkBox k)` preserving `Keep`, `FreshAllocLog`,
  -- and `EnvSlotsIn`.
  have hBVar := fun {k : BitVec 64} (hk : k.toNat < lkExprMaxBvr) {mA : Mem 64} {QA : Post [i64]}
      {CA : Prop} [Decidable CA] {KeepA : LkHeapMap → Prop}
      (hKMA : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → KeepA Ha → KeepA Hb)
      (hPA : CA → ∃ HA, KeepA HA ∧ FreshAllocLog H0 HA Ext ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ HA mA ∧
        (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv mA))
      (hSA : lkCps lkExprMkBVarSpec (rt, lkBox k, ()) QA mA) =>
    show lkCps lkExprMkBVarSpec (rt, lkBox k, ())
      (fun (bv, ()) mB => QA (bv, ()) mB ∧
        (CA → bv ≠ 0#64 → ∃ HB, KeepA HB ∧ FreshAllocLog H0 HB Ext ∧
          (H0 bv = none ∧ ∃ obv, HB bv = some obv) ∧ LiveExprIn HB bv (.bvar k.toNat) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ HB mB ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv mB))) mA by
      by_cases hca : CA
      · obtain ⟨HA, hKA, hLA, hEA, hPrA⟩ := hPA hca
        refine lkCps_mono lkExprMkBVarSpec_mono_q (univEnvAt_exprMkBVar_step hk hEA hSA) ?_
        rintro ⟨bv, ⟨⟩⟩ mB ⟨hqB, hResB⟩; refine ⟨hqB, fun _ hbv => ?_⟩
        obtain ⟨obv, hNone, hLogB, hLiveB, hEB, hPrB⟩ := hResB hbv
        exact ⟨HA.insert bv obv, hKMA hLogB.1 hKA,
          freshAllocLog_extend hLA hLogB fun _ _ _ hf => False.elim hf,
          ⟨h0_none_of_fresh hLA.1.1 hNone, obv, by simp [LkHeapMap.insert]⟩, hLiveB, hEB,
          fun H_ref hRef => hPrB H_ref (hPrA H_ref hRef)⟩
      · exact lkCps_mono lkExprMkBVarSpec_mono_q hSA fun ⟨bv, ⟨⟩⟩ mB hqB =>
          ⟨hqB, fun h _ => absurd h hca⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (hBVar (k := 1#64) (by unfold lkExprMaxBvr; decide) (CA := eqU ≠ 0#64)
      (KeepA := fun H => Keep H ∧ (H0 eqU = none ∧ ∃ oq, H eqU = some oq) ∧
        LiveExprIn H eqU (.const (lkStrName1 "Eq") [.param uNmVal]))
      (fun hle ⟨hK, ⟨h0q, oq, hoq⟩, hLe⟩ =>
        ⟨hKM hle hK, ⟨h0q, let ⟨oq', hoq', _⟩ := hle.1 eqU oq trivial hoq; ⟨oq', hoq'⟩⟩,
         liveExprIn_mono hle.1 hLe⟩)
      (fun h => let ⟨H3, hK, hL, hDq, hLe, hE, hP⟩ := hPre3 h; ⟨H3, ⟨hK, hDq, hLe⟩, hL, hE, hP⟩)
      h3) ?_
  rintro ⟨b1, ⟨⟩⟩ m4 ⟨h4, hPre4⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (hBVar (k := 0#64) (by unfold lkExprMaxBvr; decide) (CA := eqU ≠ 0#64 ∧ b1 ≠ 0#64)
      (KeepA := fun H => Keep H ∧ (H0 eqU = none ∧ ∃ oq, H eqU = some oq) ∧
        LiveExprIn H eqU (.const (lkStrName1 "Eq") [.param uNmVal]) ∧
        (H0 b1 = none ∧ ∃ ob, H b1 = some ob) ∧ LiveExprIn H b1 (.bvar 1))
      (fun hle ⟨hK, ⟨h0q, oq, hoq⟩, hLe, ⟨h0b, ob, hob⟩, hLb⟩ =>
        ⟨hKM hle hK, ⟨h0q, let ⟨oq', hoq', _⟩ := hle.1 eqU oq trivial hoq; ⟨oq', hoq'⟩⟩,
         liveExprIn_mono hle.1 hLe,
         ⟨h0b, let ⟨ob', hob', _⟩ := hle.1 b1 ob trivial hob; ⟨ob', hob'⟩⟩,
         liveExprIn_mono hle.1 hLb⟩)
      (fun h => let ⟨H4, ⟨hK, hDq, hLe⟩, hL, hDb, hLb, hE, hP⟩ := hPre4 h.1 h.2
        ⟨H4, ⟨hK, hDq, hLe, hDb, hLb⟩, hL, hE, hP⟩) h4) ?_
  rintro ⟨b0a, ⟨⟩⟩ m5 ⟨h5, hPre5⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (hBVar (k := 0#64) (by unfold lkExprMaxBvr; decide) (CA := eqU ≠ 0#64 ∧ b1 ≠ 0#64 ∧ b0a ≠ 0#64)
      (KeepA := fun H => Keep H ∧ (H0 eqU = none ∧ ∃ oq, H eqU = some oq) ∧
        LiveExprIn H eqU (.const (lkStrName1 "Eq") [.param uNmVal]) ∧
        (H0 b1 = none ∧ ∃ ob, H b1 = some ob) ∧ LiveExprIn H b1 (.bvar 1) ∧
        (H0 b0a = none ∧ ∃ ob, H b0a = some ob) ∧ LiveExprIn H b0a (.bvar 0))
      (fun hle ⟨hK, ⟨h0q, oq, hoq⟩, hLe, ⟨h0b1, ob1, hob1⟩, hLb1, ⟨h0b0, ob0, hob0⟩, hLb0⟩ =>
        ⟨hKM hle hK, ⟨h0q, let ⟨oq', hoq', _⟩ := hle.1 eqU oq trivial hoq; ⟨oq', hoq'⟩⟩,
         liveExprIn_mono hle.1 hLe,
         ⟨h0b1, let ⟨ob', hob', _⟩ := hle.1 b1 ob1 trivial hob1; ⟨ob', hob'⟩⟩,
         liveExprIn_mono hle.1 hLb1,
         ⟨h0b0, let ⟨ob', hob', _⟩ := hle.1 b0a ob0 trivial hob0; ⟨ob', hob'⟩⟩,
         liveExprIn_mono hle.1 hLb0⟩)
      (fun h =>
        let ⟨H5, ⟨hK, hDq, hLe, hDb1, hLb1⟩, hL, hDb0, hLb0, hE, hP⟩ := hPre5 ⟨h.1, h.2.1⟩ h.2.2
        ⟨H5, ⟨hK, hDq, hLe, hDb1, hLb1, hDb0, hLb0⟩, hL, hE, hP⟩) h5) ?_
  rintro ⟨b0b, ⟨⟩⟩ m6 ⟨h6, hPre6⟩
  -- `app1 := app eqU b1`
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (univEnvAt_quotMkApp_cond (C := eqU ≠ 0#64 ∧ b1 ≠ 0#64 ∧ b0a ≠ 0#64 ∧ b0b ≠ 0#64)
      (H0 := H0) (Ext := Ext)
      (Keep := fun H => Keep H ∧ (H0 b0a = none ∧ ∃ ob, H b0a = some ob) ∧
        LiveExprIn H b0a (.bvar 0) ∧
        (H0 b0b = none ∧ ∃ ob, H b0b = some ob) ∧ LiveExprIn H b0b (.bvar 0))
      (fun hle ⟨hK, ⟨h0a, oa, hoa⟩, hLa, ⟨h0b, ob, hob⟩, hLb⟩ =>
        ⟨hKM hle hK, ⟨h0a, let ⟨oa', hoa', _⟩ := hle.1 b0a oa trivial hoa; ⟨oa', hoa'⟩⟩,
         liveExprIn_mono hle.1 hLa,
         ⟨h0b, let ⟨ob', hob', _⟩ := hle.1 b0b ob trivial hob; ⟨ob', hob'⟩⟩,
         liveExprIn_mono hle.1 hLb⟩)
      (fun h _ _ =>
        let ⟨H6, ⟨hK, hDq, hLe, hDb1, hLb1, hDb0a, hLb0a⟩, hL, hDb0b, hLb0b, hE, _⟩ :=
          hPre6 ⟨h.1, h.2.1, h.2.2.1⟩ h.2.2.2
        ⟨H6, ⟨hK, hDb0a, hLb0a, hDb0b, hLb0b⟩, hL, hDq, hDb1, hLe, hLb1, hE⟩) h6) ?_
  rintro ⟨app1, ⟨⟩⟩ m7 ⟨h7, hNe7, hRes7⟩
  -- `app2 := app app1 b0a`
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (univEnvAt_quotMkApp_cond (C := app1 ≠ 0#64 ∧ b0a ≠ 0#64 ∧ b0b ≠ 0#64)
      (H0 := H0) (Ext := Ext)
      (Keep := fun H => Keep H ∧ (H0 b0b = none ∧ ∃ ob, H b0b = some ob) ∧
        LiveExprIn H b0b (.bvar 0))
      (fun hle ⟨hK, ⟨h0b, ob, hob⟩, hLb⟩ =>
        ⟨hKM hle hK, ⟨h0b, let ⟨ob', hob', _⟩ := hle.1 b0b ob trivial hob; ⟨ob', hob'⟩⟩,
         liveExprIn_mono hle.1 hLb⟩)
      (fun h _ _ =>
        let hq1 := hNe7 h.1
        let ⟨H7, ⟨hK, hDa, hLa, hDb, hLb⟩, hL, hD1, hL1, hE, _⟩ :=
          hRes7 ⟨hq1.1, hq1.2, h.2.1, h.2.2⟩ h.1
        ⟨H7, ⟨hK, hDb, hLb⟩, hL, hD1, hDa, hL1, hLa, hE⟩) h7) ?_
  rintro ⟨app2, ⟨⟩⟩ m8 ⟨h8, hNe8, hRes8⟩
  -- `body := app app2 b0b`
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (univEnvAt_quotMkApp_cond (C := app2 ≠ 0#64 ∧ b0b ≠ 0#64) (H0 := H0) (Ext := Ext)
      (Keep := Keep) hKM
      (fun h _ _ =>
        let ha1 := hNe8 h.1
        let ⟨H8, ⟨hK, hDb, hLb⟩, hL, hD2, hL2, hE, _⟩ := hRes8 ⟨ha1.1, ha1.2, h.2⟩ h.1
        ⟨H8, hK, hL, hD2, hDb, hL2, hLb, hE⟩) h8) ?_
  rintro ⟨body, ⟨⟩⟩ m9 ⟨h9, hNe9, hRes9⟩
  -- `aTy := bvar 0`
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (hBVar (k := 0#64) (by unfold lkExprMaxBvr; decide) (CA := body ≠ 0#64)
      (KeepA := fun H => Keep H ∧ (H0 body = none ∧ ∃ ob, H body = some ob) ∧
        LiveExprIn H body (.app (.app (.app (.const (lkStrName1 "Eq") [.param uNmVal]) (.bvar 1))
          (.bvar 0)) (.bvar 0)))
      (fun hle ⟨hK, ⟨h0b, ob, hob⟩, hLb⟩ =>
        ⟨hKM hle hK, ⟨h0b, let ⟨ob', hob', _⟩ := hle.1 body ob trivial hob; ⟨ob', hob'⟩⟩,
         liveExprIn_mono hle.1 hLb⟩)
      (fun hbo => by
        have h9' := hNe9 hbo; have h8' := hNe8 h9'.1; have h7' := hNe7 h8'.1
        obtain ⟨_, _, _, _, _, _, hPr6⟩ := hPre6 ⟨h7'.1, h7'.2, h8'.2⟩ h9'.2
        obtain ⟨_, _, _, _, _, _, hPr7⟩ := hRes7 ⟨h7'.1, h7'.2, h8'.2, h9'.2⟩ h8'.1
        obtain ⟨_, _, _, _, _, _, hPr8⟩ := hRes8 ⟨h8'.1, h8'.2, h9'.2⟩ h9'.1
        obtain ⟨H9, hK, hL, hDb, hLb, hE, hPr9⟩ := hRes9 h9' hbo
        exact ⟨H9, ⟨hK, hDb, hLb⟩, hL, hE,
          fun H_ref hRef => hPr9 H_ref (hPr8 H_ref (hPr7 H_ref (hPr6 H_ref hRef)))⟩) h9) ?_
  rintro ⟨aTy, ⟨⟩⟩ m10 ⟨h10, hPre10⟩
  -- `piA := forall "a" aTy body .default`
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (univEnvAt_quotMkForall_cond (C := body ≠ 0#64 ∧ aTy ≠ 0#64) (H0 := H0) (Ext := Ext)
      (Keep := Keep) (by decide) bi_default_eq hKM
      (fun h _ _ => let ⟨H10, ⟨hK, hDb, hLb⟩, hL, hDa, hLa, hE, _⟩ := hPre10 h.1 h.2
        ⟨H10, hK, hL, hDa, hDb, hLa, hLb, hE⟩) h10) ?_
  rintro ⟨piA, ⟨⟩⟩ m11 ⟨h11, hNe11, hRes11⟩
  -- `su := sort u`
  have hStep12 : lkCps lkExprMkSortSpec (rt, u, ())
      (fun (su, ()) m12 =>
        lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ()) Q m12 ∧
        (piA ≠ 0#64 → su ≠ 0#64 → ∃ H12, Keep H12 ∧ FreshAllocLog H0 H12 Ext ∧
          (H0 su = none ∧ ∃ os, H12 su = some os) ∧ (H0 piA = none ∧ ∃ op, H12 piA = some op) ∧
          LiveExprIn H12 su (.sort (.param uNmVal)) ∧
          LiveExprIn H12 piA (.forallE (lkStrName1 "a") (.bvar 0)
            (.app (.app (.app (.const (lkStrName1 "Eq") [.param uNmVal]) (.bvar 1)) (.bvar 0))
              (.bvar 0)) .default) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H12 m12 ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m12))) m11 := by
    by_cases hp0 : piA = 0#64
    · exact lkCps_mono lkExprMkSortSpec_mono_q h11 fun ⟨su, ⟨⟩⟩ m12 h12 =>
        ⟨h12, fun hne _ => absurd hp0 hne⟩
    · have h11' := hNe11 hp0
      obtain ⟨_, _, _, _, _, _, hPr10⟩ := hPre10 h11'.2 h11'.1
      obtain ⟨H11, hK11, hLog11, ⟨h0p, op11, hHp11⟩, hLp11, hE11, hPr11⟩ :=
        hRes11 ⟨h11'.2, h11'.1⟩ hp0
      refine lkCps_mono lkExprMkSortSpec_mono_q
        (univEnvAt_exprMkSort_step (lkLevel_param_db uNmVal) hE11 hK11.2.2.2.2.1 h11) ?_
      rintro ⟨su, ⟨⟩⟩ m12 ⟨h12, hRes12⟩
      refine ⟨h12, fun _ hsu => ?_⟩
      obtain ⟨osu, hNone12, hLog12, hLsu, hE12, hPr12⟩ := hRes12 hsu
      have hLog012 := freshAllocLog_extend hLog11 hLog12 fun _ c _ ⟨_, hcu, _, _⟩ =>
        Or.inl (hcu ▸ hK11.2.2.2.2.2)
      obtain ⟨op12, hop12, _⟩ := hLog12.1.1 piA op11 trivial hHp11
      rw [packed_name_eqs.1] at hLp11
      exact ⟨H11.insert su osu, hKM hLog12.1 hK11, hLog012,
        ⟨h0_none_of_fresh hLog11.1.1 hNone12, osu, by simp [LkHeapMap.insert]⟩,
        ⟨h0p, op12, hop12⟩, hLsu, liveExprIn_mono hLog12.1.1 hLp11, hE12,
        fun H_ref hRef => hPr12 H_ref (hPr11 H_ref (hPr10 H_ref hRef))⟩
  refine lkCps_mono lkExprMkSortSpec_mono_q hStep12 ?_
  rintro ⟨su, ⟨⟩⟩ m12 ⟨h12, hPre12⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (univEnvAt_quotMkForall_cond (C := piA ≠ 0#64 ∧ su ≠ 0#64) (H0 := H0) (Ext := Ext)
      (Keep := Keep) (by decide) bi_implicit_eq hKM
      (fun h _ _ => let ⟨H12, hK, hL, hDs, hDp, hLs, hLp, hE, _⟩ := hPre12 h.1 h.2
        ⟨H12, hK, hL, hDs, hDp, hLs, hLp, hE⟩) h12) ?_
  rintro ⟨expR, ⟨⟩⟩ m13 ⟨hQ13, hNe13, hRes13⟩
  refine ⟨hQ13, fun hexp => ?_⟩
  have h13' := hNe13 hexp
  obtain ⟨_, _, _, _, _, _, _, _, hPr12⟩ := hPre12 h13'.2 h13'.1
  obtain ⟨H13, ⟨hNLu, hNLe, ⟨ou13, hou13, hou13Ch⟩, ⟨oq13, us13, hoq13, hoq13Ch, h0us13⟩, _, _⟩,
    hLog13, ⟨h0e, oe, hH13e⟩, hLive13, hE13, hPr13⟩ := hRes13 ⟨h13'.2, h13'.1⟩ hexp
  rw [packed_name_eqs.2.2.2.2.2.1] at hLive13
  have hDag : TempDagWf H13 (fun x => H0 x = none ∧ ∃ o, H13 x = some o) B
      (fun b => if b = nmEq then eqU else u) := by
    refine freshAllocLog_to_tempDagWf hLog13 (fun b hBb => ?_) (fun b hBb => ?_)
      (fun x c hExt => ?_) (fun b o hBb hpar => ?_)
    · rcases hBb with ⟨rfl, hns⟩ | rfl
      · obtain ⟨hp0, eo, heo⟩ := liveNameIn_heap_of_nonSc hU hns; exact ⟨hp0, hns, eo, heo⟩
      · obtain ⟨hp0, eo, heo⟩ := liveNameIn_heap_of_nonSc hEq hEqNs; exact ⟨hp0, hEqNs, eo, heo⟩
    · rcases hBb with ⟨rfl, hns⟩ | rfl
      · obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc hU hns; exact hNLu eo heo
      · obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc hEq hEqNs; exact hNLe eo heo
    · rcases hExt with ⟨hxu, hcu, hns⟩ | ⟨hxq, hcn⟩
      · refine ⟨Or.inl ⟨hcu, hns⟩, ?_⟩; rw [hcu, ite_eq_right hNe.symm]; exact hxu
      · refine ⟨Or.inr hcn, ?_⟩; rw [hcn, ite_eq_left rfl]; exact hxq
    · rcases hBb with ⟨hbU, _⟩ | hbE
      · rw [hbU, ite_eq_right hNe.symm, hou13] at hpar; injection hpar with he; subst he
        rw [hou13Ch, hbU]; simp
      · rw [hbE, ite_eq_left rfl, hoq13] at hpar; injection hpar with he; subst he
        rw [hoq13Ch, hbE]
        have hNeUs : nmEq ≠ us13 := fun heq => by
          obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc hEq hEqNs
          rw [heq, h0us13] at heo; cases heo
        simp [Ne.symm hNeUs]
  exact ⟨H13, oe, u, eqU, h0e, hH13e, hLog13.1, hLive13, hDag, hE13,
    fun H_ref hRef => hPr13 H_ref (hPr12 H_ref hRef)⟩

/-- `lkQuotMkLpsUVSpec` step on `UnivEnvAt`. -/
theorem univEnvAt_quotMkLpsUV_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmU nmV : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {uVal vVal : LkName} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hU : LiveNameIn H nmU uVal) (hV : LiveNameIn H nmV vVal)
    (hSpec : lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H',
          H p = none ∧ LkHeapLeInc H H' ∧ LiveLpsIn H' p [uVal, vVal] ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkLpsUVSpec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv (liveNameIn_in_heap_or_scalar_q hV) hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hLog1, _, hEnv1, _⟩
  let H1 := H.incAtN nmV 1
  have hV1 := liveNameIn_mono hLog1.1.1 hV
  have hU1 := liveNameIn_mono hLog1.1.1 hU
  refine lkCps_mono lkListConsSpec_mono_q
    (univEnvAt_listCons_step (R_el := fun H' x p => LiveNameIn H' p x)
      (fun hle h => liveNameIn_mono hle h) hEnv1 hV1 (as := []) rfl h1) ?_
  rintro ⟨tl, ⟨⟩⟩ m2 ⟨h2, hRes2⟩
  dsimp only at h2 ⊢
  by_cases htl0 : tl = 0#64
  · rw [ite_eq_left htl0] at h2 ⊢; exact ⟨h2, fun h => absurd rfl h⟩
  rw [ite_eq_right htl0] at h2 ⊢
  obtain ⟨otl, _, _, hLog2, hTl2, hEnv2, _⟩ := hRes2 htl0
  let H2 := H1.insert tl otl
  have hU2 := liveNameIn_mono hLog2.1.1 hU1
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv2 (liveNameIn_in_heap_or_scalar_q hU2) h2) ?_
  rintro ⟨⟩ m3 ⟨h3, hLog3, _, hEnv3, _⟩
  let H3 := H2.incAtN nmU 1
  have hU3 := liveNameIn_mono hLog3.1.1 hU2
  have hTl3 : LiveLpsIn H3 tl [vVal] := liveLpsIn_mono hLog3.1.1 hTl2
  refine lkCps_mono lkListConsSpec_mono_q
    (univEnvAt_listCons_step (R_el := fun H' x p => LiveNameIn H' p x)
      (fun hle h => liveNameIn_mono hle h) hEnv3 hU3 hTl3 h3) ?_
  rintro ⟨p, ⟨⟩⟩ m4 ⟨hQ4, hRes4⟩
  refine ⟨hQ4, fun hp0 => ?_⟩
  obtain ⟨op, hH3pNone, _, hLog4, hLps4, hEnv4, _⟩ := hRes4 hp0
  have hLe03 : LkHeapLeInc H H3 := hLog1.1.trans (hLog2.1.trans hLog3.1)
  exact ⟨H3.insert p op, h0_none_of_fresh hLe03.1 hH3pNone, hLe03.trans hLog4.1, hLps4, hEnv4⟩

end

/-! ## 3. Phase B Combinators & Builders (`Type`, `MkType`, `LiftType`, `IndType`, `CinfoExp`) -/

private theorem pb_inc {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {m : Mem 64} {Q : Post []} {C : Prop} [Decidable C]
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ (o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo) ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' => Q () m' ∧ (C → ∃ H', Keep H' ∧
        (∀ eo, H' o = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  by_cases hc : C
  · obtain ⟨H, hK, hIn, hEnv⟩ := hPre hc
    refine lkCps_mono lkIncSpec_mono (univEnvAt_inc_step_full hEnv hIn hSpec) ?_
    rintro ⟨⟩ m' ⟨hq, hLog, hNL, hEnv', _⟩
    refine ⟨hq, fun _ => ⟨_, hKM hLog.1 hK, fun eo' heo' => ?_, hEnv'⟩⟩
    rcases hIn with h0 | hsc | ⟨eo, heo⟩
    · have w := lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv') o eo' heo'
      exact absurd h0 w.1
    · have w := lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv') o eo' heo'
      rw [w.2] at hsc; cases hsc
    · obtain ⟨eo1, heo1, hnl1⟩ := hNL eo heo; rw [heo'] at heo1; injection heo1 with he
      exact he ▸ hnl1
  · exact lkCps_mono lkIncSpec_mono hSpec fun ⟨⟩ m' hq => ⟨hq, fun h => absurd h hc⟩

private theorem pb_bvar {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {k : BitVec 64} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hk : k.toNat < lkExprMaxBvr)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkExprMkBVarSpec (rt, lkBox k, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkBVarSpec (rt, lkBox k, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.bvar k.toNat) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  by_cases hc : C
  · obtain ⟨H, hK, hEnv⟩ := hPre hc
    refine lkCps_mono lkExprMkBVarSpec_mono_q (univEnvAt_exprMkBVar_step hk hEnv hSpec) ?_
    rintro ⟨p, ⟨⟩⟩ m' ⟨hq, hRes⟩
    refine ⟨hq, fun ⟨_, hp⟩ => ?_⟩
    obtain ⟨o, _, hLog, hLive, hEnv', _⟩ := hRes hp
    exact ⟨H.insert p o, hKM hLog.1 hK, hLive, hEnv'⟩
  · exact lkCps_mono lkExprMkBVarSpec_mono_q hSpec fun ⟨p, ⟨⟩⟩ m' hq =>
      ⟨hq, fun ⟨h, _⟩ => absurd h hc⟩

private theorem pb_sort {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr u : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {lv : LkLevel} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hdb : lv.DepthBounded)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ LiveLevelIn H u lv ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkExprMkSortSpec (rt, u, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkSortSpec (rt, u, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.sort lv) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  by_cases hc : C
  · obtain ⟨H, hK, hU, hEnv⟩ := hPre hc
    refine lkCps_mono lkExprMkSortSpec_mono_q (univEnvAt_exprMkSort_step hdb hEnv hU hSpec) ?_
    rintro ⟨p, ⟨⟩⟩ m' ⟨hq, hRes⟩; refine ⟨hq, fun ⟨_, hp⟩ => ?_⟩
    obtain ⟨o, _, hLog, hLive, hEnv', _⟩ := hRes hp
    exact ⟨H.insert p o, hKM hLog.1 hK, hLive, hEnv'⟩
  · exact lkCps_mono lkExprMkSortSpec_mono_q hSpec fun ⟨p, ⟨⟩⟩ m' hq =>
      ⟨hq, fun ⟨h, _⟩ => absurd h hc⟩

private theorem pb_relTy {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkRelTySpec (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkRelTySpec (rt, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p lkQuotRelTy ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  by_cases hc : C
  · obtain ⟨H, hK, hEnv⟩ := hPre hc
    refine lkCps_mono lkQuotMkRelTySpec_mono_q (univEnvAt_quotMkRelTy_step hEnv hSpec) ?_
    rintro ⟨p, ⟨⟩⟩ m' ⟨hq, hRes⟩; refine ⟨hq, fun ⟨_, hp⟩ => ?_⟩
    obtain ⟨H', _, _, _, hLog, hLive, hEnv', _⟩ := hRes hp
    exact ⟨H', hKM hLog.1 hK, hLive, hEnv'⟩
  · exact lkCps_mono lkQuotMkRelTySpec_mono_q hSpec fun ⟨p, ⟨⟩⟩ m' hq =>
      ⟨hq, fun ⟨h, _⟩ => absurd h hc⟩

private theorem pb_const1 {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm lvl : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {nmVal : LkName} {lvVal : LkLevel} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hdb : lvVal.DepthBounded)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ LiveNameIn H nm nmVal ∧ LiveLevelIn H lvl lvVal ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkConst1Spec (rt, nm, lvl, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkConst1Spec (rt, nm, lvl, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.const nmVal [lvVal]) ∧
          (∀ eo, H' nm = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          (∀ eo, H' lvl = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  by_cases hc : C
  · obtain ⟨H, hK, hNm, hLv, hEnv⟩ := hPre hc
    refine lkCps_mono lkQuotMkConst1Spec_mono_q
      (univEnvAt_quotMkConst1_step hdb hEnv hNm hLv hSpec) ?_
    rintro ⟨p, ⟨⟩⟩ m' ⟨hq, hRes⟩; refine ⟨hq, fun ⟨_, hp⟩ => ?_⟩
    obtain ⟨H', _, _, _, _, _, _, hLog, hNLn, hNLl, hLive, hEnv', _⟩ := hRes hp
    refine ⟨H', hKM hLog.1 hK, hLive, fun eo' heo' => ?_, fun eo' heo' => ?_, hEnv'⟩
    · rcases liveNameIn_in_heap_or_scalar_q hNm with h0 | hsc | ⟨eo, heo⟩
      · exact absurd h0 (lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv') nm eo' heo').1
      · rw [(lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv') nm eo' heo').2] at hsc; cases hsc
      · obtain ⟨eo1, heo1, hnl1⟩ := hNLn eo heo; rw [heo'] at heo1; injection heo1 with he
        exact he ▸ hnl1
    · rcases liveLevelIn_in_heap_or_scalar_q hLv with h0 | hsc | ⟨eo, heo⟩
      · exact absurd h0 (lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv') lvl eo' heo').1
      · rw [(lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv') lvl eo' heo').2] at hsc; cases hsc
      · obtain ⟨eo1, heo1, hnl1⟩ := hNLl eo heo; rw [heo'] at heo1; injection heo1 with he
        exact he ▸ hnl1
  · exact lkCps_mono lkQuotMkConst1Spec_mono_q hSpec fun ⟨p, ⟨⟩⟩ m' hq =>
      ⟨hq, fun ⟨h, _⟩ => absurd h hc⟩

private theorem pb_app {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr f a : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {ef ea : LkExpr} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → f ≠ 0#64 → a ≠ 0#64 →
      ∃ H, Keep H ∧ LiveExprIn H f ef ∧ LiveExprIn H a ea ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkAppSpec (rt, f, a, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkAppSpec (rt, f, a, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → f ≠ 0#64 ∧ a ≠ 0#64) ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.app ef ea) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkAppSpec] at hSpec ⊢
  by_cases hz : f = 0#64 ∨ a = 0#64
  · rw [ite_eq_left hz] at hSpec ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hSpec fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h, fun ⟨_, h⟩ => absurd rfl h⟩
  · rw [ite_eq_right hz] at hSpec ⊢
    have hf : f ≠ 0#64 := fun h => hz (Or.inl h)
    have ha : a ≠ 0#64 := fun h => hz (Or.inr h)
    by_cases hc : C
    · obtain ⟨H, hK, hFn, hArg, hEnv⟩ := hPre hc hf ha
      refine lkCps_mono lkExprMkAppSpec_mono_q (univEnvAt_exprMkApp_step hEnv hFn hArg hSpec) ?_
      rintro ⟨p, ⟨⟩⟩ m' ⟨hq, hRes⟩
      refine ⟨hq, fun _ => ⟨hf, ha⟩, fun ⟨_, hp⟩ => ?_⟩
      obtain ⟨o, _, hLog, hLive, hEnv', _⟩ := hRes hp
      exact ⟨H.insert p o, hKM hLog.1 hK, hLive, hEnv'⟩
    · exact lkCps_mono lkExprMkAppSpec_mono_q hSpec fun ⟨p, ⟨⟩⟩ m' hq =>
        ⟨hq, fun _ => ⟨hf, ha⟩, fun ⟨h, _⟩ => absurd h hc⟩

private theorem pb_app2 {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr f a b : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {ef ea eb : LkExpr} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → f ≠ 0#64 → a ≠ 0#64 → b ≠ 0#64 →
      ∃ H, Keep H ∧ LiveExprIn H f ef ∧ LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkApp2Spec (rt, f, a, b, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkApp2Spec (rt, f, a, b, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → f ≠ 0#64 ∧ a ≠ 0#64 ∧ b ≠ 0#64) ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.app (.app ef ea) eb) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkApp2Spec] at hSpec ⊢
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (pb_app (C := C ∧ b ≠ 0#64) (Keep := fun H => Keep H ∧ LiveExprIn H b eb)
      (fun hle ⟨hK, hLb⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hLb⟩)
      (fun ⟨hc, hb⟩ hf ha => let ⟨H, hK, hLf, hLa, hLb, hE⟩ := hPre hc hf ha hb
        ⟨H, ⟨hK, hLb⟩, hLf, hLa, hE⟩) hSpec) ?_
  rintro ⟨fa, ⟨⟩⟩ m1 ⟨h1, hNe1, hRes1⟩
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (pb_app (C := C ∧ fa ≠ 0#64 ∧ b ≠ 0#64) (Keep := Keep) hKM
      (fun ⟨hc, hfa, hb⟩ _ _ => let ⟨H1, ⟨hK, hLb⟩, hLfa, hE⟩ := hRes1 ⟨⟨hc, hb⟩, hfa⟩
        ⟨H1, hK, hLfa, hLb, hE⟩) h1) ?_
  rintro ⟨p, ⟨⟩⟩ m2 ⟨hq, hNe2, hRes2⟩
  refine ⟨hq, fun hp => let ⟨hfa, hb⟩ := hNe2 hp; let ⟨hf, ha⟩ := hNe1 hfa; ⟨hf, ha, hb⟩,
    fun ⟨hc, hp⟩ => let ⟨hfa, hb⟩ := hNe2 hp; hRes2 ⟨⟨hc, hfa, hb⟩, hp⟩⟩

private theorem pb_app3 {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr f a b c : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {ef ea eb ec : LkExpr} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → f ≠ 0#64 → a ≠ 0#64 → b ≠ 0#64 → c ≠ 0#64 →
      ∃ H, Keep H ∧ LiveExprIn H f ef ∧ LiveExprIn H a ea ∧ LiveExprIn H b eb ∧ LiveExprIn H c ec ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkApp3Spec (rt, f, a, b, c, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkApp3Spec (rt, f, a, b, c, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → f ≠ 0#64 ∧ a ≠ 0#64 ∧ b ≠ 0#64 ∧ c ≠ 0#64) ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.app (.app (.app ef ea) eb) ec) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkApp3Spec] at hSpec ⊢
  refine lkCps_mono lkQuotMkApp2Spec_mono_q
    (pb_app2 (C := C ∧ c ≠ 0#64) (Keep := fun H => Keep H ∧ LiveExprIn H c ec)
      (fun hle ⟨hK, hLc⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hLc⟩)
      (fun ⟨hc, hc0⟩ hf ha hb => let ⟨H, hK, hLf, hLa, hLb, hLc, hE⟩ := hPre hc hf ha hb hc0
        ⟨H, ⟨hK, hLc⟩, hLf, hLa, hLb, hE⟩) hSpec) ?_
  rintro ⟨fab, ⟨⟩⟩ m1 ⟨h1, hNe1, hRes1⟩
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (pb_app (C := C ∧ fab ≠ 0#64 ∧ c ≠ 0#64) (Keep := Keep) hKM
      (fun ⟨hc, hfab, hc0⟩ _ _ => let ⟨H1, ⟨hK, hLc⟩, hLfab, hE⟩ := hRes1 ⟨⟨hc, hc0⟩, hfab⟩
        ⟨H1, hK, hLfab, hLc, hE⟩) h1) ?_
  rintro ⟨p, ⟨⟩⟩ m2 ⟨hq, hNe2, hRes2⟩
  refine ⟨hq, fun hp => let ⟨hfab, hc0⟩ := hNe2 hp; let ⟨hf, ha, hb⟩ := hNe1 hfab
      ⟨hf, ha, hb, hc0⟩,
    fun ⟨hc, hp⟩ => let ⟨hfab, hc0⟩ := hNe2 hp; hRes2 ⟨⟨hc, hfab, hc0⟩, hp⟩⟩

private theorem pb_forall {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmSpec dom body : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {bi : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {Keep : LkHeapMap → Prop} {et eb : LkExpr} {nmVal : LkName} {biVal : LkBinderInfo}
    {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hblen : (nmSpec >>> 48).toNat ≤ 4)
    (hNmEq : LkName.str .anonymous (lkQuotPackedBytes (nmSpec >>> 48).toNat
      (nmSpec &&& 0xFFFFFFFF#64)) = nmVal)
    (hbi : ((bi &&& 3#32).setWidth 8).toNat.toUInt8 = biVal.toU8.toNat.toUInt8)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → dom ≠ 0#64 → body ≠ 0#64 →
      ∃ H, Keep H ∧ LiveExprIn H dom et ∧ LiveExprIn H body eb ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → dom ≠ 0#64 ∧ body ≠ 0#64) ∧
        (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.forallE nmVal et eb biVal) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkForallSpec] at hSpec ⊢
  by_cases hz : dom = 0#64 ∨ body = 0#64
  · rw [ite_eq_left hz] at hSpec ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hSpec fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h, fun ⟨_, h⟩ => absurd rfl h⟩
  · rw [ite_eq_right hz] at hSpec ⊢
    have hd : dom ≠ 0#64 := fun h => hz (Or.inl h)
    have hb : body ≠ 0#64 := fun h => hz (Or.inr h)
    by_cases hc : C
    · obtain ⟨H, hK, hTy, hBo, hEnv⟩ := hPre hc hd hb
      refine lkCps_mono lkQuotMkNameSpec_mono_q
        (univEnvAt_quotMkName_step hblen hEnv (preNm := .anonymous) rfl hSpec) ?_
      rintro ⟨nm, ⟨⟩⟩ m1 ⟨hbr, hNmRes⟩
      by_cases hnm0 : nm = 0#64
      · rw [ite_eq_left hnm0] at hbr ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ _ h1 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ hq =>
            ⟨hq, fun h => absurd rfl h, fun ⟨_, h⟩ => absurd rfl h⟩
      · rw [ite_eq_right hnm0] at hbr ⊢
        obtain ⟨H1, _, _, _, _, _, _, _, _, _, _, hLogNm, _, hNmLive, hEnv1, _⟩ := hNmRes hnm0
        rw [hNmEq] at hNmLive
        refine lkCps_mono lkExprMkBinderSpec_mono_q
          (univEnvAt_exprMkForall_step hbi hEnv1 hNmLive (liveExprIn_mono hLogNm.1.1 hTy)
            (liveExprIn_mono hLogNm.1.1 hBo) hbr) ?_
        rintro ⟨p, ⟨⟩⟩ m2 ⟨hq, hRes⟩
        refine ⟨hq, fun _ => ⟨hd, hb⟩, fun ⟨_, hp⟩ => ?_⟩
        obtain ⟨o, _, hLog2, hLive, hEnv2, _⟩ := hRes hp
        exact ⟨H1.insert p o, hKM (hLogNm.1.trans hLog2.1) hK, hLive, hEnv2⟩
    · refine lkCps_mono lkQuotMkNameSpec_mono_q hSpec fun ⟨nm, ⟨⟩⟩ m1 h1 => ?_
      by_cases hnm0 : nm = 0#64
      · rw [ite_eq_left hnm0] at h1 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq =>
            ⟨hq, fun h => absurd rfl h, fun ⟨_, h⟩ => absurd rfl h⟩
      · rw [ite_eq_right hnm0] at h1 ⊢
        exact lkCps_mono lkExprMkBinderSpec_mono_q h1 fun ⟨p, ⟨⟩⟩ m2 hq =>
          ⟨hq, fun _ => ⟨hd, hb⟩, fun ⟨h, _⟩ => absurd h hc⟩

private theorem pb_bvar_forall {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmSpec body : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {bi : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {Keep : LkHeapMap → Prop} {k : BitVec 64} {eb : LkExpr} {nmVal : LkName} {biVal : LkBinderInfo}
    {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hk : k.toNat < lkExprMaxBvr) (hblen : (nmSpec >>> 48).toNat ≤ 4)
    (hNmEq : LkName.str .anonymous (lkQuotPackedBytes (nmSpec >>> 48).toNat
      (nmSpec &&& 0xFFFFFFFF#64)) = nmVal)
    (hbi : ((bi &&& 3#32).setWidth 8).toNat.toUInt8 = biVal.toU8.toNat.toUInt8)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → body ≠ 0#64 → ∃ H, Keep H ∧ LiveExprIn H body eb ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkCps lkExprMkBVarSpec (rt, lkBox k, ()) (fun (dom, ()) =>
      lkCps lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) Q) m) :
    lkCps lkExprMkBVarSpec (rt, lkBox k, ()) (fun (dom, ()) =>
      lkCps lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ())
        (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → body ≠ 0#64) ∧
          (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧
            LiveExprIn H' p (.forallE nmVal (.bvar k.toNat) eb biVal) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))) m := by
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ body ≠ 0#64) (Keep := fun H => Keep H ∧ LiveExprIn H body eb) hk
      (fun hle ⟨hK, hB⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hB⟩)
      (fun ⟨hc, hb⟩ => let ⟨H, hK, hB, hE⟩ := hPre hc hb; ⟨H, ⟨hK, hB⟩, hE⟩) hSpec) ?_
  rintro ⟨dom, ⟨⟩⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := C) (Keep := Keep) hblen hNmEq hbi hKM
      (fun hc hd hb =>
        let ⟨H1, ⟨hK, hB⟩, hD, hE⟩ := hR1 ⟨⟨hc, hb⟩, hd⟩; ⟨H1, hK, hD, hB, hE⟩) h1) ?_
  rintro ⟨p, ⟨⟩⟩ m2 ⟨hq, hNe, hRes⟩
  exact ⟨hq, fun hp => (hNe hp).2, hRes⟩

private theorem pb_rel_forall {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmSpec body : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {bi : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {Keep : LkHeapMap → Prop} {eb : LkExpr} {nmVal : LkName} {biVal : LkBinderInfo}
    {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hblen : (nmSpec >>> 48).toNat ≤ 4)
    (hNmEq : LkName.str .anonymous (lkQuotPackedBytes (nmSpec >>> 48).toNat
      (nmSpec &&& 0xFFFFFFFF#64)) = nmVal)
    (hbi : ((bi &&& 3#32).setWidth 8).toNat.toUInt8 = biVal.toU8.toNat.toUInt8)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → body ≠ 0#64 → ∃ H, Keep H ∧ LiveExprIn H body eb ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkCps lkQuotMkRelTySpec (rt, ()) (fun (rel, ()) =>
      lkCps lkQuotMkForallSpec (rt, nmSpec, rel, body, bi, ()) Q) m) :
    lkCps lkQuotMkRelTySpec (rt, ()) (fun (rel, ()) =>
      lkCps lkQuotMkForallSpec (rt, nmSpec, rel, body, bi, ())
        (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → body ≠ 0#64) ∧
          (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.forallE nmVal lkQuotRelTy eb biVal) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))) m := by
  refine lkCps_mono lkQuotMkRelTySpec_mono_q
    (pb_relTy (C := C ∧ body ≠ 0#64) (Keep := fun H => Keep H ∧ LiveExprIn H body eb)
      (fun hle ⟨hK, hB⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hB⟩)
      (fun ⟨hc, hb⟩ => let ⟨H, hK, hB, hE⟩ := hPre hc hb; ⟨H, ⟨hK, hB⟩, hE⟩) hSpec) ?_
  rintro ⟨rel, ⟨⟩⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := C) (Keep := Keep) hblen hNmEq hbi hKM
      (fun hc hr hb =>
        let ⟨H1, ⟨hK, hB⟩, hR, hE⟩ := hR1 ⟨⟨hc, hb⟩, hr⟩; ⟨H1, hK, hR, hB, hE⟩) h1) ?_
  rintro ⟨p, ⟨⟩⟩ m2 ⟨hq, hNe, hRes⟩
  exact ⟨hq, fun hp => (hNe hp).2, hRes⟩

private theorem pb_inc_sort_forall {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr lvl nmSpec body : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {bi : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {Keep : LkHeapMap → Prop} {lv : LkLevel} {eb : LkExpr} {nmVal : LkName} {biVal : LkBinderInfo}
    {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hdb : lv.DepthBounded) (hblen : (nmSpec >>> 48).toNat ≤ 4)
    (hNmEq : LkName.str .anonymous (lkQuotPackedBytes (nmSpec >>> 48).toNat
      (nmSpec &&& 0xFFFFFFFF#64)) = nmVal)
    (hbi : ((bi &&& 3#32).setWidth 8).toNat.toUInt8 = biVal.toU8.toNat.toUInt8)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → body ≠ 0#64 → ∃ H, Keep H ∧ LiveLevelIn H lvl lv ∧ LiveExprIn H body eb ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkCps lkIncSpec (lvl, ()) (fun () => lkCps lkExprMkSortSpec (rt, lvl, ())
      (fun (su, ()) => lkCps lkQuotMkForallSpec (rt, nmSpec, su, body, bi, ()) Q)) m) :
    lkCps lkIncSpec (lvl, ()) (fun () => lkCps lkExprMkSortSpec (rt, lvl, ())
      (fun (su, ()) => lkCps lkQuotMkForallSpec (rt, nmSpec, su, body, bi, ())
        (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → body ≠ 0#64) ∧
          (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.forallE nmVal (.sort lv) eb biVal) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m')))) m := by
  refine lkCps_mono lkIncSpec_mono
    (pb_inc (C := C ∧ body ≠ 0#64)
      (Keep := fun H => Keep H ∧ LiveLevelIn H lvl lv ∧ LiveExprIn H body eb)
      (fun hle ⟨hK, hL, hB⟩ =>
        ⟨hKM hle hK, liveLevelIn_mono hle.1 hL, liveExprIn_mono hle.1 hB⟩)
      (fun ⟨hc, hb⟩ => let ⟨H, hK, hL, hB, hE⟩ := hPre hc hb
        ⟨H, ⟨hK, hL, hB⟩, liveLevelIn_in_heap_or_scalar_q hL, hE⟩) hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkExprMkSortSpec_mono_q
    (pb_sort (C := C ∧ body ≠ 0#64) (Keep := fun H => Keep H ∧ LiveExprIn H body eb) hdb
      (fun hle ⟨hK, hB⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hB⟩)
      (fun h => let ⟨H1, ⟨hK, hL, hB⟩, _, hE⟩ := hR1 h; ⟨H1, ⟨hK, hB⟩, hL, hE⟩) h1) ?_
  rintro ⟨su, ⟨⟩⟩ m2 ⟨h2, hR2⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := C) (Keep := Keep) hblen hNmEq hbi hKM
      (fun hc hs hb =>
        let ⟨H2, ⟨hK, hB⟩, hS, hE⟩ := hR2 ⟨⟨hc, hb⟩, hs⟩; ⟨H2, hK, hS, hB, hE⟩) h2) ?_
  rintro ⟨p, ⟨⟩⟩ m3 ⟨hq, hNe, hRes⟩
  exact ⟨hq, fun hp => (hNe hp).2, hRes⟩

private theorem pb_bvars_app {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {k1 k2 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hk1 : k1.toNat < lkExprMaxBvr) (hk2 : k2.toNat < lkExprMaxBvr)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkCps lkExprMkBVarSpec (rt, lkBox k1, ()) (fun (a0, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k2, ()) (fun (a1, ()) =>
      lkCps lkQuotMkAppSpec (rt, a0, a1, ()) Q)) m) :
    lkCps lkExprMkBVarSpec (rt, lkBox k1, ()) (fun (a0, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k2, ()) (fun (a1, ()) =>
      lkCps lkQuotMkAppSpec (rt, a0, a1, ())
        (fun (p, ()) m' => Q (p, ()) m' ∧
          (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧ LiveExprIn H' p (.app (.bvar k1.toNat) (.bvar k2.toNat)) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m')))) m := by
  refine lkCps_mono lkExprMkBVarSpec_mono_q (pb_bvar (C := C) hk1 hKM hPre hSpec) ?_
  rintro ⟨a0, ⟨⟩⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ a0 ≠ 0#64) (Keep := fun H => Keep H ∧ LiveExprIn H a0 (.bvar k1.toNat)) hk2
      (fun hle ⟨hK, hA⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hA⟩)
      (fun h => let ⟨H1, hK, hA, hE⟩ := hR1 h; ⟨H1, ⟨hK, hA⟩, hE⟩) h1) ?_
  rintro ⟨a1, ⟨⟩⟩ m2 ⟨h2, hR2⟩
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (pb_app (C := C) (Keep := Keep) hKM
      (fun hc ha0 ha1 => let ⟨H2, ⟨hK, hA0⟩, hA1, hE⟩ := hR2 ⟨⟨hc, ha0⟩, ha1⟩
        ⟨H2, hK, hA0, hA1, hE⟩) h2) ?_
  rintro ⟨p, ⟨⟩⟩ m3 ⟨hq, _, hRes⟩; exact ⟨hq, hRes⟩

private theorem pb_const1_app2_bvars {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm lvl : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {nmVal : LkName} {lvVal : LkLevel} {k1 k2 : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {C : Prop} [Decidable C]
    (hdb : lvVal.DepthBounded) (hk1 : k1.toNat < lkExprMaxBvr) (hk2 : k2.toNat < lkExprMaxBvr)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ LiveNameIn H nm nmVal ∧ LiveLevelIn H lvl lvVal ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkCps lkQuotMkConst1Spec (rt, nm, lvl, ()) (fun (f, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k1, ()) (fun (b1, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k2, ()) (fun (b2, ()) =>
      lkCps lkQuotMkApp2Spec (rt, f, b1, b2, ()) Q))) m) :
    lkCps lkQuotMkConst1Spec (rt, nm, lvl, ()) (fun (f, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k1, ()) (fun (b1, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k2, ()) (fun (b2, ()) =>
      lkCps lkQuotMkApp2Spec (rt, f, b1, b2, ())
        (fun (p, ()) m' => Q (p, ()) m' ∧
          (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧
            LiveExprIn H' p (.app (.app (.const nmVal [lvVal]) (.bvar k1.toNat)) (.bvar k2.toNat)) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))))) m := by
  refine lkCps_mono lkQuotMkConst1Spec_mono_q (pb_const1 (C := C) hdb hKM hPre hSpec) ?_
  rintro ⟨f, ⟨⟩⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ f ≠ 0#64)
      (Keep := fun H => Keep H ∧ LiveExprIn H f (.const nmVal [lvVal])) hk1
      (fun hle ⟨hK, hF⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hF⟩)
      (fun h => let ⟨H1, hK, hF, _, _, hE⟩ := hR1 h; ⟨H1, ⟨hK, hF⟩, hE⟩) h1) ?_
  rintro ⟨b1, ⟨⟩⟩ m2 ⟨h2, hR2⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ f ≠ 0#64 ∧ b1 ≠ 0#64)
      (Keep := fun H => Keep H ∧ LiveExprIn H f (.const nmVal [lvVal]) ∧
        LiveExprIn H b1 (.bvar k1.toNat)) hk2
      (fun hle ⟨hK, hF, hB1⟩ =>
        ⟨hKM hle hK, liveExprIn_mono hle.1 hF, liveExprIn_mono hle.1 hB1⟩)
      (fun h => let ⟨H2, ⟨hK, hF⟩, hB1, hE⟩ := hR2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        ⟨H2, ⟨hK, hF, hB1⟩, hE⟩) h2) ?_
  rintro ⟨b2, ⟨⟩⟩ m3 ⟨h3, hR3⟩
  refine lkCps_mono lkQuotMkApp2Spec_mono_q
    (pb_app2 (C := C) (Keep := Keep) hKM
      (fun hc hf hb1 hb2 => let ⟨H3, ⟨hK, hF, hB1⟩, hB2, hE⟩ := hR3 ⟨⟨hc, hf, hb1⟩, hb2⟩
        ⟨H3, hK, hF, hB1, hB2, hE⟩) h3) ?_
  rintro ⟨p, ⟨⟩⟩ m4 ⟨hq, _, hRes⟩; exact ⟨hq, hRes⟩

private theorem pb_const1_app3_bvars {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm lvl : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {Keep : LkHeapMap → Prop}
    {nmVal : LkName} {lvVal : LkLevel} {k1 k2 k3 : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {C : Prop} [Decidable C]
    (hdb : lvVal.DepthBounded) (hk1 : k1.toNat < lkExprMaxBvr) (hk2 : k2.toNat < lkExprMaxBvr)
    (hk3 : k3.toNat < lkExprMaxBvr)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → ∃ H, Keep H ∧ LiveNameIn H nm nmVal ∧ LiveLevelIn H lvl lvVal ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkCps lkQuotMkConst1Spec (rt, nm, lvl, ()) (fun (f, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k1, ()) (fun (b1, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k2, ()) (fun (b2, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k3, ()) (fun (b3, ()) =>
      lkCps lkQuotMkApp3Spec (rt, f, b1, b2, b3, ()) Q)))) m) :
    lkCps lkQuotMkConst1Spec (rt, nm, lvl, ()) (fun (f, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k1, ()) (fun (b1, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k2, ()) (fun (b2, ()) =>
      lkCps lkExprMkBVarSpec (rt, lkBox k3, ()) (fun (b3, ()) =>
      lkCps lkQuotMkApp3Spec (rt, f, b1, b2, b3, ())
        (fun (p, ()) m' => Q (p, ()) m' ∧
          (C ∧ p ≠ 0#64 → ∃ H', Keep H' ∧
            LiveExprIn H' p (.app (.app (.app (.const nmVal [lvVal]) (.bvar k1.toNat))
              (.bvar k2.toNat)) (.bvar k3.toNat)) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m')))))) m := by
  refine lkCps_mono lkQuotMkConst1Spec_mono_q (pb_const1 (C := C) hdb hKM hPre hSpec) ?_
  rintro ⟨f, ⟨⟩⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ f ≠ 0#64)
      (Keep := fun H => Keep H ∧ LiveExprIn H f (.const nmVal [lvVal])) hk1
      (fun hle ⟨hK, hF⟩ => ⟨hKM hle hK, liveExprIn_mono hle.1 hF⟩)
      (fun h => let ⟨H1, hK, hF, _, _, hE⟩ := hR1 h; ⟨H1, ⟨hK, hF⟩, hE⟩) h1) ?_
  rintro ⟨b1, ⟨⟩⟩ m2 ⟨h2, hR2⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ f ≠ 0#64 ∧ b1 ≠ 0#64)
      (Keep := fun H => Keep H ∧ LiveExprIn H f (.const nmVal [lvVal]) ∧
        LiveExprIn H b1 (.bvar k1.toNat)) hk2
      (fun hle ⟨hK, hF, hB1⟩ =>
        ⟨hKM hle hK, liveExprIn_mono hle.1 hF, liveExprIn_mono hle.1 hB1⟩)
      (fun h => let ⟨H2, ⟨hK, hF⟩, hB1, hE⟩ := hR2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        ⟨H2, ⟨hK, hF, hB1⟩, hE⟩) h2) ?_
  rintro ⟨b2, ⟨⟩⟩ m3 ⟨h3, hR3⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := C ∧ f ≠ 0#64 ∧ b1 ≠ 0#64 ∧ b2 ≠ 0#64)
      (Keep := fun H => Keep H ∧ LiveExprIn H f (.const nmVal [lvVal]) ∧
        LiveExprIn H b1 (.bvar k1.toNat) ∧ LiveExprIn H b2 (.bvar k2.toNat)) hk3
      (fun hle ⟨hK, hF, hB1, hB2⟩ =>
        ⟨hKM hle hK, liveExprIn_mono hle.1 hF, liveExprIn_mono hle.1 hB1,
          liveExprIn_mono hle.1 hB2⟩)
      (fun h => let ⟨H3, ⟨hK, hF, hB1⟩, hB2, hE⟩ := hR3 ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
        ⟨H3, ⟨hK, hF, hB1, hB2⟩, hE⟩) h3) ?_
  rintro ⟨b3, ⟨⟩⟩ m4 ⟨h4, hR4⟩
  refine lkCps_mono lkQuotMkApp3Spec_mono_q
    (pb_app3 (C := C) (Keep := Keep) hKM
      (fun hc hf hb1 hb2 hb3 =>
        let ⟨H4, ⟨hK, hF, hB1, hB2⟩, hB3, hE⟩ := hR4 ⟨⟨hc, hf, hb1, hb2⟩, hb3⟩
        ⟨H4, hK, hF, hB1, hB2, hB3, hE⟩) h4) ?_
  rintro ⟨p, ⟨⟩⟩ m5 ⟨hq, _, hRes⟩; exact ⟨hq, hRes⟩

private theorem univEnvAt_quotMkLiftSanity_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmEq lvlV : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hEq : LiveNameIn H0 nmEq (lkStrName1 "Eq"))
    (hLv : LiveLevelIn H0 lvlV (.param (lkStrName1 "v")))
    (hSpec : lkQuotMkLiftSanitySpec (rt, nmEq, lvlV, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkLiftSanitySpec (rt, nmEq, lvlV, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H', LkHeapLeInc H0 H' ∧
          (∀ eo, H' nmEq = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          (∀ eo, H' lvlV = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          LiveExprIn H' p lkQuotLiftSanity ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkLiftSanitySpec] at hSpec ⊢
  let K0 : LkHeapMap → Prop := fun H => LkHeapLeInc H0 H ∧
    (∀ eo, H nmEq = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
    (∀ eo, H lvlV = some eo → lkRcIsLastRef eo.hdr.rc = false)
  have hEqHeap : ∃ e0, H0 nmEq = some e0 := by
    rcases hEq with ⟨_, _, ⟨_, _, ⟨e0, he0, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact ⟨e0, he0⟩
    · cases hp
  have hLvHeap : ∃ e0, H0 lvlV = some e0 := by
    rcases hLv with ⟨_, ⟨_, _, ⟨e0, he0, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact ⟨e0, he0⟩
    · cases hp
  have hK0M : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → K0 Ha → K0 Hb := fun hle ⟨h0a, hn, hl⟩ =>
    ⟨h0a.trans hle,
     fun eo heo => by
       obtain ⟨e0, he0⟩ := hEqHeap
       obtain ⟨e1, he1, _⟩ := h0a.1 nmEq e0 trivial he0
       obtain ⟨e2, he2, hnl2⟩ := hle.2 nmEq e1 he1 (hn e1 he1)
       rw [heo] at he2; injection he2 with he; exact he ▸ hnl2,
     fun eo heo => by
       obtain ⟨e0, he0⟩ := hLvHeap
       obtain ⟨e1, he1, _⟩ := h0a.1 lvlV e0 trivial he0
       obtain ⟨e2, he2, hnl2⟩ := hle.2 lvlV e1 he1 (hl e1 he1)
       rw [heo] at he2; injection he2 with he; exact he ▸ hnl2⟩
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (pb_const1 (C := True) (Keep := LkHeapLeInc H0) (lkLevel_param_db (lkStrName1 "v"))
      (fun hle h => h.trans hle) (fun _ => ⟨H0, LkHeapLeInc.refl H0, hEq, hLv, hEnv⟩) hSpec) ?_
  rintro ⟨eqV, ⟨⟩⟩ m1 ⟨h1, hR1⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q (pb_bvars_app (C := eqV ≠ 0#64)
    (Keep := fun H => K0 H ∧ LiveExprIn H eqV (.const (lkStrName1 "Eq") [.param (lkStrName1 "v")]))
    (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide)
    (fun hle ⟨hK, hL⟩ => ⟨hK0M hle hK, liveExprIn_mono hle.1 hL⟩)
    (fun h =>
      let ⟨H1, h01, hL, hn, hl, hE⟩ := hR1 ⟨trivial, h⟩; ⟨H1, ⟨⟨h01, hn, hl⟩, hL⟩, hE⟩) h1) ?_
  rintro ⟨a0, ⟨⟩⟩ m1a h1a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h1a fun ⟨a1, ⟨⟩⟩ m1b h1b =>
    lkCps_mono lkQuotMkAppSpec_mono_q h1b fun ⟨fa, ⟨⟩⟩ m2 ⟨h2, hR2⟩ => ?_
  refine lkCps_mono lkExprMkBVarSpec_mono_q (pb_bvars_app (C := eqV ≠ 0#64 ∧ fa ≠ 0#64)
    (Keep := fun H => K0 H ∧ LiveExprIn H eqV (.const (lkStrName1 "Eq") [.param (lkStrName1 "v")]) ∧
      LiveExprIn H fa (.app (.bvar 3) (.bvar 2)))
    (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide)
    (fun hle ⟨hK, h1_, h2_⟩ =>
      ⟨hK0M hle hK, liveExprIn_mono hle.1 h1_, liveExprIn_mono hle.1 h2_⟩)
    (fun h => let ⟨H2, ⟨hK, h1_⟩, h2_, hE⟩ := hR2 h; ⟨H2, ⟨hK, h1_, h2_⟩, hE⟩) h2) ?_
  rintro ⟨b0, ⟨⟩⟩ m2a h2a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h2a fun ⟨b1, ⟨⟩⟩ m2b h2b =>
    lkCps_mono lkQuotMkAppSpec_mono_q h2b fun ⟨fb, ⟨⟩⟩ m3 ⟨h3, hR3⟩ => ?_
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := eqV ≠ 0#64 ∧ fa ≠ 0#64 ∧ fb ≠ 0#64)
      (Keep := fun H =>
        K0 H ∧ LiveExprIn H eqV (.const (lkStrName1 "Eq") [.param (lkStrName1 "v")]) ∧
        LiveExprIn H fa (.app (.bvar 3) (.bvar 2)) ∧ LiveExprIn H fb (.app (.bvar 3) (.bvar 1)))
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨hK, h1_, h2_, h3_⟩ =>
        ⟨hK0M hle hK, liveExprIn_mono hle.1 h1_, liveExprIn_mono hle.1 h2_,
          liveExprIn_mono hle.1 h3_⟩)
      (fun h => let ⟨H3, ⟨hK, h1_, h2_⟩, h3_, hE⟩ := hR3 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        ⟨H3, ⟨hK, h1_, h2_, h3_⟩, hE⟩) h3) ?_
  rintro ⟨v4, ⟨⟩⟩ m4 ⟨h4, hR4⟩
  refine lkCps_mono lkQuotMkApp3Spec_mono_q
    (pb_app3 (C := True) (Keep := K0) hK0M
      (fun _ heq hv4 hfa hfb =>
        let ⟨H4, ⟨hK, h1_, h2_, h3_⟩, h4_, hE⟩ := hR4 ⟨⟨heq, hfa, hfb⟩, hv4⟩
        ⟨H4, hK, h1_, h4_, h2_, h3_, hE⟩) h4) ?_
  rintro ⟨eqApp, ⟨⟩⟩ m5 ⟨h5, _, hR5⟩
  -- `rab := app2 r0 r1 r2` where `r0 = bvar 4, r1 = bvar 1, r2 = bvar 0`
  let eqE := LkExpr.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "v")]) (.bvar 4))
    (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1))
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := eqApp ≠ 0#64) (Keep := fun H => K0 H ∧ LiveExprIn H eqApp eqE)
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨hK, h1_⟩ => ⟨hK0M hle hK, liveExprIn_mono hle.1 h1_⟩)
      (fun h => let ⟨H5, hK, h1_, hE⟩ := hR5 ⟨trivial, h⟩; ⟨H5, ⟨hK, h1_⟩, hE⟩) h5) ?_
  rintro ⟨r0, ⟨⟩⟩ m6 ⟨h6, hR6⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := eqApp ≠ 0#64 ∧ r0 ≠ 0#64)
      (Keep := fun H => K0 H ∧ LiveExprIn H eqApp eqE ∧ LiveExprIn H r0 (.bvar 4))
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨hK, h1_, h2_⟩ =>
      ⟨hK0M hle hK, liveExprIn_mono hle.1 h1_, liveExprIn_mono hle.1 h2_⟩)
      (fun h => let ⟨H6, ⟨hK, h1_⟩, h2_, hE⟩ := hR6 h; ⟨H6, ⟨hK, h1_, h2_⟩, hE⟩) h6) ?_
  rintro ⟨r1, ⟨⟩⟩ m7 ⟨h7, hR7⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := eqApp ≠ 0#64 ∧ r0 ≠ 0#64 ∧ r1 ≠ 0#64)
      (Keep := fun H => K0 H ∧ LiveExprIn H eqApp eqE ∧ LiveExprIn H r0 (.bvar 4) ∧
        LiveExprIn H r1 (.bvar 1))
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨hK, h1_, h2_, h3_⟩ =>
        ⟨hK0M hle hK, liveExprIn_mono hle.1 h1_, liveExprIn_mono hle.1 h2_,
          liveExprIn_mono hle.1 h3_⟩)
      (fun h => let ⟨H7, ⟨hK, h1_, h2_⟩, h3_, hE⟩ := hR7 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        ⟨H7, ⟨hK, h1_, h2_, h3_⟩, hE⟩) h7) ?_
  rintro ⟨r2, ⟨⟩⟩ m8 ⟨h8, hR8⟩
  refine lkCps_mono lkQuotMkApp2Spec_mono_q
    (pb_app2 (C := eqApp ≠ 0#64) (Keep := fun H => K0 H ∧ LiveExprIn H eqApp eqE)
      (fun hle ⟨hK, h1_⟩ => ⟨hK0M hle hK, liveExprIn_mono hle.1 h1_⟩)
      (fun heq hr0 hr1 hr2 =>
        let ⟨H8, ⟨hK, h1_, h2_, h3_⟩, h4_, hE⟩ := hR8 ⟨⟨heq, hr0, hr1⟩, hr2⟩
        ⟨H8, ⟨hK, h1_⟩, h2_, h3_, h4_, hE⟩) h8) ?_
  rintro ⟨rab, ⟨⟩⟩ m9 ⟨h9, _, hR9⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := K0) (by decide) packed_name_eqs.1 bi_default_eq hK0M
      (fun _ hrab heq => let ⟨H9, ⟨hK, h1_⟩, h2_, hE⟩ := hR9 ⟨heq, hrab⟩; ⟨H9, hK, h2_, h1_, hE⟩)
      h9) ?_
  rintro ⟨arr, ⟨⟩⟩ m10 ⟨h10, _, hR10⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar_forall (C := True) (Keep := K0) (by unfold lkExprMaxBvr; decide) (by decide)
      packed_name_eqs.2.1 bi_default_eq hK0M (fun _ ha => hR10 ⟨trivial, ha⟩) h10) ?_
  rintro ⟨bt, ⟨⟩⟩ m10a h10a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h10a fun ⟨piB, ⟨⟩⟩ m11 ⟨h11, _, hR11⟩ => ?_
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar_forall (C := True) (Keep := K0) (by unfold lkExprMaxBvr; decide) (by decide)
      packed_name_eqs.1 bi_default_eq hK0M (fun _ hb => hR11 ⟨trivial, hb⟩) h11) ?_
  rintro ⟨at_, ⟨⟩⟩ m11a h11a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h11a fun ⟨res, ⟨⟩⟩ m12 ⟨hq, _, hR12⟩ => ?_
  refine ⟨hq, fun hres => ?_⟩
  obtain ⟨H', ⟨h0', hn', hl'⟩, hL', hE'⟩ := hR12 ⟨trivial, hres⟩
  exact ⟨H', h0', hn', hl', hL', hE'⟩

public section

/-- `lkQuotMkTypeSpec` step on `UnivEnvAt`, establishing `LiveExprIn H' tQ lkQuotType` and
`lkRcIsLastRef = false` on `lvlU`. -/
theorem univEnvAt_quotMkType_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr lvlU : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hLvU : LiveLevelIn H0 lvlU (.param (lkStrName1 "u")))
    (hSpec : lkQuotMkTypeSpec (rt, lvlU, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkTypeSpec (rt, lvlU, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H', LkHeapLeInc H0 H' ∧
          (∀ eo, H' lvlU = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          LiveExprIn H' p lkQuotType ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkTypeSpec] at hSpec ⊢
  refine lkCps_mono lkLevelMkOneSpec_mono_q (univEnvAt_levelMkOne_step hEnv hSpec) ?_
  rintro ⟨one, ⟨⟩⟩ m1 ⟨h1, hR1⟩; dsimp only at h1 ⊢
  by_cases ho0 : one = 0#64
  · rw [ite_eq_left ho0] at h1 ⊢; exact ⟨h1, fun h => absurd rfl h⟩
  rw [ite_eq_right ho0] at h1 ⊢
  obtain ⟨o1, _, hLog1, hL1, hE1, _⟩ := hR1 ho0
  have hU1 := liveLevelIn_mono hLog1.1.1 hLvU
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE1 (liveLevelIn_in_heap_or_scalar_q hU1) h1) ?_
  rintro ⟨⟩ m2 ⟨h2, hLog2, hNLu, hE2, _⟩
  have h1_2 := liveLevelIn_mono hLog2.1.1 hL1
  have hU2 := liveLevelIn_mono hLog2.1.1 hU1
  have hDep : Nat.max (lkLvlDataDepth (LkLevel.succ .zero).data)
      (lkLvlDataDepth (LkLevel.param (lkStrName1 "u")).data) + 1 ≤ lkLevelMaxDepth := by
    have h1d : lkLvlDataDepth (LkLevel.succ .zero).data = 1 := by decide
    have h2d : lkLvlDataDepth (LkLevel.param (lkStrName1 "u")).data = 0 := lkLvlDataDepth_mk0 _
    rw [h1d, h2d]; unfold lkLevelMaxDepth; decide
  refine lkCps_mono lkLevelMkMaxRawSpec_mono_q
    (univEnvAt_levelMkMaxRaw_step hDep hE2 h1_2 hU2 h2) ?_
  rintro ⟨max1u, ⟨⟩⟩ m3 ⟨h3, hR3⟩; dsimp only at h3 ⊢
  by_cases hm0 : max1u = 0#64
  · rw [ite_eq_left hm0] at h3 ⊢; exact ⟨h3, fun h => absurd rfl h⟩
  rw [ite_eq_right hm0] at h3 ⊢
  obtain ⟨o3, _, hLog3, hL3, hE3, _⟩ := hR3 hm0
  let H3 := ((H0.insert one o1).incAtN lvlU 1).insert max1u o3
  let K0 : LkHeapMap → Prop := fun H => LkHeapLeInc H0 H ∧
    (∀ eo, H lvlU = some eo → lkRcIsLastRef eo.hdr.rc = false)
  have hLvHeap : ∃ e0, H0 lvlU = some e0 := by
    rcases hLvU with ⟨_, ⟨_, _, ⟨e0, he0, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact ⟨e0, he0⟩
    · cases hp
  have hK0M : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → K0 Ha → K0 Hb := fun hle ⟨h0a, hl⟩ =>
    ⟨h0a.trans hle, fun eo heo => by
      obtain ⟨e0, he0⟩ := hLvHeap
      obtain ⟨e1, he1, _⟩ := h0a.1 lvlU e0 trivial he0
      obtain ⟨e2, he2, hnl2⟩ := hle.2 lvlU e1 he1 (hl e1 he1)
      rw [heo] at he2; injection he2 with he; exact he ▸ hnl2⟩
  have hK3 : K0 H3 := ⟨hLog1.1.trans (hLog2.1.trans hLog3.1), fun eo heo => by
    obtain ⟨e0, he0⟩ := hLvHeap
    obtain ⟨e1, he1, _⟩ := hLog1.1.1 lvlU e0 trivial he0
    obtain ⟨e2, he2, hnl2⟩ := hNLu e1 he1
    obtain ⟨e3, he3, hnl3⟩ := hLog3.1.2 lvlU e2 he2 hnl2
    change H3 lvlU = some e3 at he3
    rw [heo] at he3; injection he3 with he; exact he ▸ hnl3⟩
  refine lkCps_mono lkExprMkSortSpec_mono_q
    (pb_sort (C := True) (Keep := K0) (lkLevel_max1u_db (lkStrName1 "u")) hK0M
      (fun _ => ⟨H3, hK3, hL3, hE3⟩) h3) ?_
  rintro ⟨body, ⟨⟩⟩ m4 ⟨h4, hR4⟩
  refine lkCps_mono lkQuotMkRelTySpec_mono_q
    (pb_rel_forall (C := True) (Keep := K0) (by decide) packed_name_eqs.2.2.2.2.1 bi_default_eq hK0M
      (fun _ hb => hR4 ⟨trivial, hb⟩) h4) ?_
  rintro ⟨rel, ⟨⟩⟩ m4a h4a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h4a fun ⟨piR, ⟨⟩⟩ m5 ⟨h5, _, hR5⟩ => ?_
  refine lkCps_mono lkIncSpec_mono
    (pb_inc_sort_forall (C := True) (Keep := K0) (lkLevel_param_db (lkStrName1 "u")) (by decide)
      packed_name_eqs.2.2.2.2.2.1 bi_implicit_eq hK0M
      (fun _ hp => let ⟨H5, hK5, hL5, hE5⟩ := hR5 ⟨trivial, hp⟩
        ⟨H5, hK5, liveLevelIn_mono hK5.1.1 hLvU, hL5, hE5⟩) h5) ?_
  rintro ⟨⟩ m5a h5a
  refine lkCps_mono lkExprMkSortSpec_mono_q h5a fun ⟨su, ⟨⟩⟩ m5b h5b =>
    lkCps_mono lkQuotMkForallSpec_mono_q h5b fun ⟨res, ⟨⟩⟩ m6 ⟨hq, _, hR6⟩ => ?_
  refine ⟨hq, fun hres => ?_⟩
  obtain ⟨H', ⟨h0', hl'⟩, hL', hE'⟩ := hR6 ⟨trivial, hres⟩
  exact ⟨H', h0', hl', hL', hE'⟩

/-- `lkQuotMkMkTypeSpec` step on `UnivEnvAt`. -/
theorem univEnvAt_quotMkMkType_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmQ lvlU : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hQ : LiveNameIn H0 nmQ (lkStrName1 "Quot"))
    (hLvU : LiveLevelIn H0 lvlU (.param (lkStrName1 "u")))
    (hSpec : lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H', LkHeapLeInc H0 H' ∧ LiveExprIn H' p lkQuotMkType ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkMkTypeSpec] at hSpec ⊢
  have hK0M : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → LkHeapLeInc H0 Ha → LkHeapLeInc H0 Hb :=
    fun hle h => h.trans hle
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (pb_const1_app2_bvars (C := True) (Keep := LkHeapLeInc H0) (lkLevel_param_db (lkStrName1 "u"))
      (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide) hK0M
      (fun _ => ⟨H0, LkHeapLeInc.refl H0, hQ, hLvU, hEnv⟩) hSpec) ?_
  rintro ⟨qU, ⟨⟩⟩ m1a h1a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h1a fun ⟨b2, ⟨⟩⟩ m1b h1b =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1b fun ⟨b1, ⟨⟩⟩ m1c h1c =>
    lkCps_mono lkQuotMkApp2Spec_mono_q h1c fun ⟨body, ⟨⟩⟩ m2 ⟨h2, hR2⟩ => ?_
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar_forall (C := True) (Keep := LkHeapLeInc H0) (by unfold lkExprMaxBvr; decide)
      (by decide) packed_name_eqs.1 bi_default_eq hK0M (fun _ hb => hR2 ⟨trivial, hb⟩) h2) ?_
  rintro ⟨aTy, ⟨⟩⟩ m2a h2a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h2a fun ⟨piA, ⟨⟩⟩ m3 ⟨h3, _, hR3⟩ => ?_
  refine lkCps_mono lkQuotMkRelTySpec_mono_q
    (pb_rel_forall (C := True) (Keep := LkHeapLeInc H0) (by decide) packed_name_eqs.2.2.2.2.1
      bi_default_eq hK0M (fun _ hp => hR3 ⟨trivial, hp⟩) h3) ?_
  rintro ⟨rel, ⟨⟩⟩ m3a h3a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h3a fun ⟨piR, ⟨⟩⟩ m4 ⟨h4, _, hR4⟩ => ?_
  refine lkCps_mono lkIncSpec_mono
    (pb_inc_sort_forall (C := True) (Keep := LkHeapLeInc H0) (lkLevel_param_db (lkStrName1 "u"))
      (by decide) packed_name_eqs.2.2.2.2.2.1 bi_implicit_eq hK0M
      (fun _ hp => let ⟨H4, h04, hL4, hE4⟩ := hR4 ⟨trivial, hp⟩
        ⟨H4, h04, liveLevelIn_mono h04.1 hLvU, hL4, hE4⟩) h4) ?_
  rintro ⟨⟩ m4a h4a
  refine lkCps_mono lkExprMkSortSpec_mono_q h4a fun ⟨su, ⟨⟩⟩ m4b h4b =>
    lkCps_mono lkQuotMkForallSpec_mono_q h4b fun ⟨res, ⟨⟩⟩ m5 ⟨hq, _, hR5⟩ =>
      ⟨hq, fun hres => hR5 ⟨trivial, hres⟩⟩

/-- `lkQuotMkLiftTypeSpec` step on `UnivEnvAt`, establishing `LiveExprIn H' tL lkQuotLiftType`
and `lkRcIsLastRef = false` on `nmEq` and `lvlV`. -/
theorem univEnvAt_quotMkLiftType_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmEq nmQ lvlU lvlV : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hEq : LiveNameIn H0 nmEq (lkStrName1 "Eq"))
    (hQ : LiveNameIn H0 nmQ (lkStrName1 "Quot"))
    (hLvU : LiveLevelIn H0 lvlU (.param (lkStrName1 "u")))
    (hLvV : LiveLevelIn H0 lvlV (.param (lkStrName1 "v")))
    (hSpec : lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H', LkHeapLeInc H0 H' ∧
          (∀ eo, H' nmEq = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          (∀ eo, H' lvlV = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          LiveExprIn H' p lkQuotLiftType ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkLiftTypeSpec] at hSpec ⊢
  have hK0M : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → LkHeapLeInc H0 Ha → LkHeapLeInc H0 Hb :=
    fun hle h => h.trans hle
  let K1 : LkHeapMap → Prop := fun H => LkHeapLeInc H0 H ∧
    (∀ eo, H nmEq = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
    (∀ eo, H lvlV = some eo → lkRcIsLastRef eo.hdr.rc = false)
  have hEqHeap : ∃ e0, H0 nmEq = some e0 := by
    rcases hEq with ⟨_, _, ⟨_, _, ⟨e0, he0, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact ⟨e0, he0⟩
    · cases hp
  have hLvHeap : ∃ e0, H0 lvlV = some e0 := by
    rcases hLvV with ⟨_, ⟨_, _, ⟨e0, he0, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact ⟨e0, he0⟩
    · cases hp
  have hK1M : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → K1 Ha → K1 Hb := fun hle ⟨h0a, hn, hl⟩ =>
    ⟨h0a.trans hle,
     fun eo heo => by
       obtain ⟨e0, he0⟩ := hEqHeap; obtain ⟨e1, he1, _⟩ := h0a.1 nmEq e0 trivial he0
       obtain ⟨e2, he2, hnl2⟩ := hle.2 nmEq e1 he1 (hn e1 he1)
       rw [heo] at he2; injection he2 with he; exact he ▸ hnl2,
     fun eo heo => by
       obtain ⟨e0, he0⟩ := hLvHeap; obtain ⟨e1, he1, _⟩ := h0a.1 lvlV e0 trivial he0
       obtain ⟨e2, he2, hnl2⟩ := hle.2 lvlV e1 he1 (hl e1 he1)
       rw [heo] at he2; injection he2 with he; exact he ▸ hnl2⟩
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (pb_const1_app2_bvars (C := True) (Keep := LkHeapLeInc H0) (lkLevel_param_db (lkStrName1 "u"))
      (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide) hK0M
      (fun _ => ⟨H0, LkHeapLeInc.refl H0, hQ, hLvU, hEnv⟩) hSpec) ?_
  rintro ⟨qU, ⟨⟩⟩ m1a h1a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h1a fun ⟨v4, ⟨⟩⟩ m1b h1b =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1b fun ⟨v3, ⟨⟩⟩ m1c h1c =>
    lkCps_mono lkQuotMkApp2Spec_mono_q h1c fun ⟨qr5, ⟨⟩⟩ m2 ⟨h2, hR2⟩ => ?_
  let q5E :=
    LkExpr.app (.app (.const (lkStrName1 "Quot") [.param (lkStrName1 "u")]) (.bvar 4)) (.bvar 3)
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := qr5 ≠ 0#64) (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H qr5 q5E)
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨h0, hQ5⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hQ5⟩)
      (fun h => let ⟨H2, h02, hQ5, hE2⟩ := hR2 ⟨trivial, h⟩; ⟨H2, ⟨h02, hQ5⟩, hE2⟩) h2) ?_
  rintro ⟨b3, ⟨⟩⟩ m3 ⟨h3, hR3⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := LkHeapLeInc H0) (by decide) packed_name_eqs.1 bi_default_eq hK0M
      (fun _ hq5 hb3 => let ⟨H3, ⟨h03, hQ5⟩, hB3, hE3⟩ := hR3 ⟨hq5, hb3⟩; ⟨H3, h03, hQ5, hB3, hE3⟩)
      h3) ?_
  rintro ⟨arrQ, ⟨⟩⟩ m4 ⟨h4, _, hR4⟩
  -- `san := lkQuotMkLiftSanitySpec (rt, nmEq, lvlV)`
  let arrQE := LkExpr.forallE (lkStrName1 "a") q5E (.bvar 3) .default
  let k5 : BitVec 64 → Mem 64 → Prop := fun san =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, san, arrQ, 0#32, ()) fun (arrS, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) fun (f0, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) fun (f1, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, f0, f1, 0#32, ()) fun (fTy, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000066#64, fTy, arrS, 0#32, ()) fun (piF, ()) =>
    lkCps lkIncSpec (lvlV, ()) fun () => lkCps lkExprMkSortSpec (rt, lvlV, ()) fun (sv, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B2CE#64, sv, piF, 1#32, ()) fun (piB, ()) =>
    lkCps lkQuotMkRelTySpec (rt, ()) fun (rel, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000072#64, rel, piB, 1#32, ()) fun (piR, ()) =>
    lkCps lkIncSpec (lvlU, ()) fun () => lkCps lkExprMkSortSpec (rt, lvlU, ()) fun (su, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piR, 1#32, ()) Q
  have hStep5 : lkCps lkQuotMkLiftSanitySpec (rt, nmEq, lvlV, ())
      (fun (san, ()) m5 => k5 san m5 ∧
        (arrQ ≠ 0#64 → san ≠ 0#64 → ∃ H5, K1 H5 ∧ LiveExprIn H5 arrQ arrQE ∧
          LiveExprIn H5 san lkQuotLiftSanity ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H5 m5)) m4 := by
    by_cases ha0 : arrQ = 0#64
    · exact lkCps_mono lkQuotMkLiftSanitySpec_mono_q h4 fun ⟨san, ⟨⟩⟩ m5 h5 =>
        ⟨h5, fun hne _ => absurd ha0 hne⟩
    · obtain ⟨H4, h04, hAQ4, hE4⟩ := hR4 ⟨trivial, ha0⟩
      refine lkCps_mono lkQuotMkLiftSanitySpec_mono_q
        (univEnvAt_quotMkLiftSanity_step hE4 (liveNameIn_mono h04.1 hEq)
          (liveLevelIn_mono h04.1 hLvV) h4) ?_
      rintro ⟨san, ⟨⟩⟩ m5 ⟨h5, hR5⟩; refine ⟨h5, fun _ hsan => ?_⟩
      obtain ⟨H5, h45, hn5, hl5, hLs5, hE5⟩ := hR5 hsan
      exact ⟨H5, ⟨h04.trans h45, hn5, hl5⟩, liveExprIn_mono h45.1 hAQ4, hLs5, hE5⟩
  refine lkCps_mono lkQuotMkLiftSanitySpec_mono_q hStep5 ?_
  rintro ⟨san, ⟨⟩⟩ m5 ⟨h5, hR5⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := K1) (by decide) packed_name_eqs.1 bi_default_eq hK1M
      (fun _ hsan haq =>
        let ⟨H5, hK5, hAQ, hS, hE5⟩ := hR5 haq hsan; ⟨H5, hK5, hS, hAQ, hE5⟩) h5) ?_
  rintro ⟨arrS, ⟨⟩⟩ m6 ⟨h6, _, hR6⟩
  let arrSE := LkExpr.forallE (lkStrName1 "a") lkQuotLiftSanity arrQE .default
  -- `f0 := bvar 2; f1 := bvar 1; fTy := forall "a" f0 f1 .default`
  -- `piF := forall "f" fTy arrS .default`
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := arrS ≠ 0#64) (Keep := fun H => K1 H ∧ LiveExprIn H arrS arrSE)
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨hK, hA⟩ => ⟨hK1M hle hK, liveExprIn_mono hle.1 hA⟩)
      (fun h => let ⟨H6, hK6, hA6, hE6⟩ := hR6 ⟨trivial, h⟩; ⟨H6, ⟨hK6, hA6⟩, hE6⟩) h6) ?_
  rintro ⟨f0, ⟨⟩⟩ m7 ⟨h7, hR7⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := arrS ≠ 0#64 ∧ f0 ≠ 0#64)
      (Keep := fun H => K1 H ∧ LiveExprIn H arrS arrSE ∧ LiveExprIn H f0 (.bvar 2))
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨hK, hA, hF0⟩ =>
        ⟨hK1M hle hK, liveExprIn_mono hle.1 hA, liveExprIn_mono hle.1 hF0⟩)
      (fun h => let ⟨H7, ⟨hK, hA⟩, hF0, hE7⟩ := hR7 h; ⟨H7, ⟨hK, hA, hF0⟩, hE7⟩) h7) ?_
  rintro ⟨f1, ⟨⟩⟩ m8 ⟨h8, hR8⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := arrS ≠ 0#64) (Keep := fun H => K1 H ∧ LiveExprIn H arrS arrSE) (by decide)
      packed_name_eqs.1 bi_default_eq
      (fun hle ⟨hK, hA⟩ => ⟨hK1M hle hK, liveExprIn_mono hle.1 hA⟩)
      (fun ha hf0 hf1 => let ⟨H8, ⟨hK, hA, hF0⟩, hF1, hE8⟩ := hR8 ⟨⟨ha, hf0⟩, hf1⟩
        ⟨H8, ⟨hK, hA⟩, hF0, hF1, hE8⟩) h8) ?_
  rintro ⟨fTy, ⟨⟩⟩ m9 ⟨h9, _, hR9⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := K1) (by decide) packed_name_eqs.2.2.1 bi_default_eq hK1M
      (fun _ hft ha => let ⟨H9, ⟨hK, hA⟩, hFT, hE9⟩ := hR9 ⟨ha, hft⟩; ⟨H9, hK, hFT, hA, hE9⟩) h9) ?_
  rintro ⟨piF, ⟨⟩⟩ m10 ⟨h10, _, hR10⟩
  refine lkCps_mono lkIncSpec_mono
    (pb_inc_sort_forall (C := True) (Keep := K1) (lkLevel_param_db (lkStrName1 "v")) (by decide)
      packed_name_eqs.2.2.2.2.2.2.1 bi_implicit_eq hK1M
      (fun _ hp => let ⟨H10, hK10, hL10, hE10⟩ := hR10 ⟨trivial, hp⟩
        ⟨H10, hK10, liveLevelIn_mono hK10.1.1 hLvV, hL10, hE10⟩) h10) ?_
  rintro ⟨⟩ m10a h10a
  refine lkCps_mono lkExprMkSortSpec_mono_q h10a fun ⟨sv, ⟨⟩⟩ m10b h10b =>
    lkCps_mono lkQuotMkForallSpec_mono_q h10b fun ⟨piB, ⟨⟩⟩ m11 ⟨h11, _, hR11⟩ => ?_
  refine lkCps_mono lkQuotMkRelTySpec_mono_q
    (pb_rel_forall (C := True) (Keep := K1) (by decide) packed_name_eqs.2.2.2.2.1
      bi_implicit_eq hK1M
      (fun _ hp => hR11 ⟨trivial, hp⟩) h11) ?_
  rintro ⟨rel, ⟨⟩⟩ m11a h11a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h11a fun ⟨piR, ⟨⟩⟩ m12 ⟨h12, _, hR12⟩ => ?_
  refine lkCps_mono lkIncSpec_mono
    (pb_inc_sort_forall (C := True) (Keep := K1) (lkLevel_param_db (lkStrName1 "u")) (by decide)
      packed_name_eqs.2.2.2.2.2.1 bi_implicit_eq hK1M
      (fun _ hp => let ⟨H12, hK12, hL12, hE12⟩ := hR12 ⟨trivial, hp⟩
        ⟨H12, hK12, liveLevelIn_mono hK12.1.1 hLvU, hL12, hE12⟩) h12) ?_
  rintro ⟨⟩ m12a h12a
  refine lkCps_mono lkExprMkSortSpec_mono_q h12a fun ⟨su, ⟨⟩⟩ m12b h12b =>
    lkCps_mono lkQuotMkForallSpec_mono_q h12b fun ⟨res, ⟨⟩⟩ m13 ⟨hq, _, hR13⟩ => ?_
  refine ⟨hq, fun hres => ?_⟩
  obtain ⟨H', ⟨h0', hn', hl'⟩, hL', hE'⟩ := hR13 ⟨trivial, hres⟩
  exact ⟨H', h0', hn', hl', hL', hE'⟩

/-- `lkQuotMkIndTypeSpec` step on `UnivEnvAt`. -/
theorem univEnvAt_quotMkIndType_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmQ nmMk lvlU : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H0 m)
    (hQ : LiveNameIn H0 nmQ (lkStrName1 "Quot"))
    (hMk : LiveNameIn H0 nmMk (lkStrName2 "Quot" "mk"))
    (hLvU : LiveLevelIn H0 lvlU (.param (lkStrName1 "u")))
    (hSpec : lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ H', LkHeapLeInc H0 H' ∧ LiveExprIn H' p lkQuotIndType ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkIndTypeSpec] at hSpec ⊢
  have hK0M : ∀ {Ha Hb}, LkHeapLeInc Ha Hb → LkHeapLeInc H0 Ha → LkHeapLeInc H0 Hb :=
    fun hle h => h.trans hle
  let u := LkLevel.param (lkStrName1 "u")
  let betaQE := LkExpr.app (.bvar 2) (.bvar 0)
  let q4E := LkExpr.app (.app (.const (lkStrName1 "Quot") [u]) (.bvar 3)) (.bvar 2)
  let piQE := LkExpr.forallE (lkStrName1 "q") q4E betaQE .default
  let mkAE :=
    LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [u]) (.bvar 3)) (.bvar 2)) (.bvar 0)
  let allQE := LkExpr.forallE (lkStrName1 "a") (.bvar 2) (.app (.bvar 1) mkAE) .default
  let piMkE := LkExpr.forallE (lkStrName1 "mk") allQE piQE .default
  let q2E := LkExpr.app (.app (.const (lkStrName1 "Quot") [u]) (.bvar 1)) (.bvar 0)
  let bTyE := LkExpr.forallE (lkStrName1 "a") q2E (.sort .zero) .default
  -- 1. `betaQ := app (bvar 2) (bvar 0)`
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvars_app (C := True) (Keep := LkHeapLeInc H0) (by unfold lkExprMaxBvr; decide)
      (by unfold lkExprMaxBvr; decide) hK0M (fun _ => ⟨H0, LkHeapLeInc.refl H0, hEnv⟩) hSpec) ?_
  rintro ⟨c0, ⟨⟩⟩ m1a h1a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h1a fun ⟨c1, ⟨⟩⟩ m1b h1b =>
    lkCps_mono lkQuotMkAppSpec_mono_q h1b fun ⟨betaQ, ⟨⟩⟩ m2 ⟨h2, hR2⟩ => ?_
  -- 2. `qr4 := app2 (const Quot [u]) (bvar 3) (bvar 2)`
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (pb_const1_app2_bvars (C := betaQ ≠ 0#64)
      (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H betaQ betaQE)
      (lkLevel_param_db (lkStrName1 "u"))
      (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨h0, hB⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hB⟩)
      (fun h => let ⟨H2, h02, hB2, hE2⟩ := hR2 ⟨trivial, h⟩
        ⟨H2, ⟨h02, hB2⟩, liveNameIn_mono h02.1 hQ, liveLevelIn_mono h02.1 hLvU, hE2⟩) h2) ?_
  rintro ⟨qU4, ⟨⟩⟩ m2a h2a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h2a fun ⟨a3, ⟨⟩⟩ m2b h2b =>
    lkCps_mono lkExprMkBVarSpec_mono_q h2b fun ⟨a2, ⟨⟩⟩ m2c h2c =>
    lkCps_mono lkQuotMkApp2Spec_mono_q h2c fun ⟨qr4, ⟨⟩⟩ m3 ⟨h3, hR3⟩ => ?_
  -- 3. `piQ := forall "q" qr4 betaQ .default`
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := LkHeapLeInc H0) (by decide) packed_name_eqs.2.2.2.1
      bi_default_eq hK0M
      (fun _ hq4 hbq => let ⟨H3, ⟨h03, hB⟩, hQ4, hE3⟩ := hR3 ⟨hbq, hq4⟩; ⟨H3, h03, hQ4, hB, hE3⟩)
      h3) ?_
  rintro ⟨piQ, ⟨⟩⟩ m4 ⟨h4, _, hR4⟩
  -- 4. `mkA := app3 (const Quot.mk [u]) (bvar 3) (bvar 2) (bvar 0)`
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (pb_const1_app3_bvars (C := piQ ≠ 0#64)
      (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piQ piQE)
      (lkLevel_param_db (lkStrName1 "u")) (by unfold lkExprMaxBvr; decide)
      (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨h0, hP⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hP⟩)
      (fun h => let ⟨H4, h04, hP4, hE4⟩ := hR4 ⟨trivial, h⟩
        ⟨H4, ⟨h04, hP4⟩, liveNameIn_mono h04.1 hMk, liveLevelIn_mono h04.1 hLvU, hE4⟩) h4) ?_
  rintro ⟨mkU, ⟨⟩⟩ m4a h4a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h4a fun ⟨m3v, ⟨⟩⟩ m4b h4b =>
    lkCps_mono lkExprMkBVarSpec_mono_q h4b fun ⟨m2v, ⟨⟩⟩ m4c h4c =>
    lkCps_mono lkExprMkBVarSpec_mono_q h4c fun ⟨m0v, ⟨⟩⟩ m4d h4d =>
    lkCps_mono lkQuotMkApp3Spec_mono_q h4d fun ⟨mkA, ⟨⟩⟩ m5 ⟨h5, hR5⟩ => ?_
  -- 5. `b1 := bvar 1; betaMk := app b1 mkA; allQ := forall "a" (bvar 2) betaMk .default`
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar (C := piQ ≠ 0#64 ∧ mkA ≠ 0#64)
      (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piQ piQE ∧ LiveExprIn H mkA mkAE)
      (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨h0, hP, hM⟩ =>
        ⟨h0.trans hle, liveExprIn_mono hle.1 hP, liveExprIn_mono hle.1 hM⟩)
      (fun h => let ⟨H5, ⟨h05, hP5⟩, hM5, hE5⟩ := hR5 h; ⟨H5, ⟨h05, hP5, hM5⟩, hE5⟩) h5) ?_
  rintro ⟨b1, ⟨⟩⟩ m6 ⟨h6, hR6⟩
  refine lkCps_mono lkQuotMkAppSpec_mono_q
    (pb_app (C := piQ ≠ 0#64) (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piQ piQE)
      (fun hle ⟨h0, hP⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hP⟩)
      (fun hp hb1 hmk => let ⟨H6, ⟨h06, hP6, hM6⟩, hB1, hE6⟩ := hR6 ⟨⟨hp, hmk⟩, hb1⟩
        ⟨H6, ⟨h06, hP6⟩, hB1, hM6, hE6⟩) h6) ?_
  rintro ⟨betaMk, ⟨⟩⟩ m7 ⟨h7, _, hR7⟩
  refine lkCps_mono lkExprMkBVarSpec_mono_q
    (pb_bvar_forall (C := piQ ≠ 0#64) (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piQ piQE)
      (by unfold lkExprMaxBvr; decide) (by decide) packed_name_eqs.1 bi_default_eq
      (fun hle ⟨h0, hP⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hP⟩)
      (fun hp hb => hR7 ⟨hp, hb⟩) h7) ?_
  rintro ⟨a2t, ⟨⟩⟩ m7a h7a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h7a fun ⟨allQ, ⟨⟩⟩ m8 ⟨h8, _, hR8⟩ => ?_
  -- 6. `piMk := forall "mk" allQ piQ .default`
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := LkHeapLeInc H0) (by decide) packed_name_eqs.2.2.2.2.2.2.2
      bi_default_eq hK0M
      (fun _ hal hpq => let ⟨H8, ⟨h08, hP8⟩, hA8, hE8⟩ := hR8 ⟨hpq, hal⟩; ⟨H8, h08, hA8, hP8, hE8⟩)
      h8) ?_
  rintro ⟨piMk, ⟨⟩⟩ m9 ⟨h9, _, hR9⟩
  -- 7. `qr2 := app2 (const Quot [u]) (bvar 1) (bvar 0); pr := sort 0; bTy := forall "a" qr2 pr`
  refine lkCps_mono lkQuotMkConst1Spec_mono_q
    (pb_const1_app2_bvars (C := piMk ≠ 0#64)
      (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piMk piMkE)
      (lkLevel_param_db (lkStrName1 "u"))
      (by unfold lkExprMaxBvr; decide) (by unfold lkExprMaxBvr; decide)
      (fun hle ⟨h0, hP⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hP⟩)
      (fun h => let ⟨H9, h09, hP9, hE9⟩ := hR9 ⟨trivial, h⟩
        ⟨H9, ⟨h09, hP9⟩, liveNameIn_mono h09.1 hQ, liveLevelIn_mono h09.1 hLvU, hE9⟩) h9) ?_
  rintro ⟨qU2, ⟨⟩⟩ m9a h9a
  refine lkCps_mono lkExprMkBVarSpec_mono_q h9a fun ⟨u1, ⟨⟩⟩ m9b h9b =>
    lkCps_mono lkExprMkBVarSpec_mono_q h9b fun ⟨u0, ⟨⟩⟩ m9c h9c =>
    lkCps_mono lkQuotMkApp2Spec_mono_q h9c fun ⟨qr2, ⟨⟩⟩ m10 ⟨h10, hR10⟩ => ?_
  refine lkCps_mono lkExprMkSortSpec_mono_q
    (pb_sort (C := piMk ≠ 0#64 ∧ qr2 ≠ 0#64)
      (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piMk piMkE ∧ LiveExprIn H qr2 q2E)
      lkLevel_zero_db
      (fun hle ⟨h0, hP, hQ2⟩ =>
        ⟨h0.trans hle, liveExprIn_mono hle.1 hP, liveExprIn_mono hle.1 hQ2⟩)
      (fun h => let ⟨H10, ⟨h010, hP10⟩, hQ2, hE10⟩ := hR10 h; ⟨H10, ⟨h010, hP10, hQ2⟩, rfl, hE10⟩)
      h10) ?_
  rintro ⟨pr, ⟨⟩⟩ m11 ⟨h11, hR11⟩
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := piMk ≠ 0#64) (Keep := fun H => LkHeapLeInc H0 H ∧ LiveExprIn H piMk piMkE)
      (by decide) packed_name_eqs.1 bi_default_eq
      (fun hle ⟨h0, hP⟩ => ⟨h0.trans hle, liveExprIn_mono hle.1 hP⟩)
      (fun hp hq2 hpr => let ⟨H11, ⟨h011, hP11, hQ2⟩, hPr, hE11⟩ := hR11 ⟨⟨hp, hq2⟩, hpr⟩
        ⟨H11, ⟨h011, hP11⟩, hQ2, hPr, hE11⟩) h11) ?_
  rintro ⟨bTy, ⟨⟩⟩ m12 ⟨h12, _, hR12⟩
  -- 8. `piB := forall "β" bTy piMk .implicit; piR := forall "r" rel piB .implicit`
  -- `res := forall "α" su piR .implicit`
  refine lkCps_mono lkQuotMkForallSpec_mono_q
    (pb_forall (C := True) (Keep := LkHeapLeInc H0) (by decide) packed_name_eqs.2.2.2.2.2.2.1
      bi_implicit_eq hK0M
      (fun _ hbt hpm => let ⟨H12, ⟨h012, hP12⟩, hBT, hE12⟩ := hR12 ⟨hpm, hbt⟩
        ⟨H12, h012, hBT, hP12, hE12⟩) h12) ?_
  rintro ⟨piB, ⟨⟩⟩ m13 ⟨h13, _, hR13⟩
  refine lkCps_mono lkQuotMkRelTySpec_mono_q
    (pb_rel_forall (C := True) (Keep := LkHeapLeInc H0) (by decide) packed_name_eqs.2.2.2.2.1
      bi_implicit_eq hK0M (fun _ hp => hR13 ⟨trivial, hp⟩) h13) ?_
  rintro ⟨rel, ⟨⟩⟩ m13a h13a
  refine lkCps_mono lkQuotMkForallSpec_mono_q h13a fun ⟨piR, ⟨⟩⟩ m14 ⟨h14, _, hR14⟩ => ?_
  refine lkCps_mono lkIncSpec_mono
    (pb_inc_sort_forall (C := True) (Keep := LkHeapLeInc H0) (lkLevel_param_db (lkStrName1 "u"))
      (by decide) packed_name_eqs.2.2.2.2.2.1 bi_implicit_eq hK0M
      (fun _ hp => let ⟨H14, h014, hL14, hE14⟩ := hR14 ⟨trivial, hp⟩
        ⟨H14, h014, liveLevelIn_mono h014.1 hLvU, hL14, hE14⟩) h14) ?_
  rintro ⟨⟩ m14a h14a
  refine lkCps_mono lkExprMkSortSpec_mono_q h14a fun ⟨su, ⟨⟩⟩ m14b h14b =>
    lkCps_mono lkQuotMkForallSpec_mono_q h14b fun ⟨res, ⟨⟩⟩ m15 ⟨hq, _, hR15⟩ =>
      ⟨hq, fun hres => hR15 ⟨trivial, hres⟩⟩

/-- `lkQuotMkCinfoExpSpec` step on `UnivEnvAt`, establishing `LiveCInfoIn H' ci (.quotInfo ...)`
and `lkRcIsLastRef = false` on both `nm` and `lps`. -/
theorem univEnvAt_quotMkCinfoExp_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm lps ty : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {kind : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {H0 : LkHeapMap} {nmVal : LkName} {lpsVal : List LkName} {tyVal : LkExpr}
    {kindVal : LkQuotKind} {m : Mem 64} {Q : Post [.bool, i64, i32]}
    (hkLe : kind.toNat ≤ 3)
    (hkEq : (kind.setWidth 8).toNat.toUInt8 = kindVal.toU8.toNat.toUInt8)
    (hTyPre : ty ≠ 0#64 → ∃ H, LkHeapLeInc H0 H ∧ LiveNameIn H nm nmVal ∧ LiveLpsIn H lps lpsVal ∧
      LiveExprIn H ty tyVal ∧ UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) m
      (fun (ok, ci, err, ()) m' => Q (ok, ci, err, ()) m' ∧
        (ok = true → ci ≠ 0#64 ∧ ∃ H', H0 ci = none ∧ LkHeapLeInc H0 H' ∧
          (∀ eo, H' nm = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          (∀ eo, H' lps = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          LiveCInfoIn H' ci (.quotInfo ⟨⟨nmVal, lpsVal, tyVal⟩, kindVal⟩) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCps] at hSpec ⊢
  by_cases hty0 : ty = 0#64
  · rw [ite_eq_left hty0] at hSpec ⊢
    rw [ite_eq_left rfl] at hSpec ⊢; exact ⟨hSpec, fun h => Bool.noConfusion h⟩
  rw [ite_eq_right hty0] at hSpec ⊢
  obtain ⟨H, h0H, hNm, hLps, hTy, hEnv⟩ := hTyPre hty0
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv (liveNameIn_in_heap_or_scalar_q hNm) hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hLog1, hNL1, hE1, _⟩
  let H1 := H.incAtN nm 1
  have hNm1 := liveNameIn_mono hLog1.1.1 hNm
  have hLps1 := liveLpsIn_mono hLog1.1.1 hLps
  have hTy1 := liveExprIn_mono hLog1.1.1 hTy
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE1 (liveLpsIn_in_heap_or_scalar_q hLps1) h1) ?_
  rintro ⟨⟩ m2 ⟨h2, hLog2, hNL2, hE2, _⟩
  let H2 := H1.incAtN lps 1
  have hNm2 := liveNameIn_mono hLog2.1.1 hNm1
  have hLps2 := liveLpsIn_mono hLog2.1.1 hLps1
  have hTy2 := liveExprIn_mono hLog2.1.1 hTy1
  dsimp only [lkCps, lkCvalMkSpec] at h2 ⊢
  refine lkMkCtorSpecCore_mono
    (univEnvAt_mkCtorCore_step (by unfold lkMaxCtorTag; decide) (by simp) (by simp) hE2 h2) ?_
  rintro ⟨cval, ⟨⟩⟩ m3 ⟨h3, hR3⟩; dsimp only at h3 ⊢
  by_cases hcv0 : cval = 0#64
  · rw [ite_eq_left hcv0] at h3 ⊢
    rw [ite_eq_left rfl] at h3 ⊢; exact ⟨h3, fun h => Bool.noConfusion h⟩
  rw [ite_eq_right hcv0] at h3 ⊢
  obtain ⟨ocv, _, hLe3, hCvCtor, hE3⟩ := hR3 hcv0
  let H3 := H2.insert cval ocv
  have hCv3 : LkConstantVal.Realizes H3 LkPersistMap.empty ⟨nmVal, lpsVal, tyVal⟩ cval :=
    ⟨nm, lps, ty, hCvCtor, liveNameIn_mono hLe3.1 hNm2, liveLpsIn_mono hLe3.1 hLps2,
      liveExprIn_mono hLe3.1 hTy2⟩
  dsimp only [lkCps, lkQuotValMkSpec] at h3 ⊢
  refine lkMkCtorSpecCore_mono
    (univEnvAt_mkCtorCore_step (by unfold lkMaxCtorTag; decide) (by simp) (by simp) hE3 h3) ?_
  rintro ⟨qval, ⟨⟩⟩ m4 ⟨h4, hR4⟩; dsimp only at h4 ⊢
  by_cases hqv0 : qval = 0#64
  · rw [ite_eq_left hqv0] at h4 ⊢
    rw [ite_eq_left rfl] at h4 ⊢; exact ⟨h4, fun h => Bool.noConfusion h⟩
  rw [ite_eq_right hqv0] at h4 ⊢
  obtain ⟨oqv, _, hLe4, hQvCtor, hE4⟩ := hR4 hqv0
  let H4 := H3.insert qval oqv
  rw [ite_eq_left hkLe] at hQvCtor; simp only [List.map, hkEq] at hQvCtor
  have hQv4 : LkQuotVal.Realizes H4 LkPersistMap.empty ⟨⟨nmVal, lpsVal, tyVal⟩, kindVal⟩ qval := by
    refine ⟨cval, hQvCtor, ?_⟩
    rcases hCv3 with ⟨np, lp, tp, hc, hn, hl, ht⟩
    exact ⟨np, lp, tp, (by
      rcases hc with ⟨hp0, hpns, ⟨o_, ho_, ht_, hoth_, hp_⟩ | ⟨_, hp_, _⟩⟩
      · obtain ⟨o4, ho4, hp4, ht4, ho4', _⟩ := hLe4.1 cval o_ trivial ho_
        exact ⟨hp0, hpns, Or.inl ⟨o4, ho4, by rw [ht4, ht_], by rw [ho4', hoth_], by rw [hp4, hp_]⟩⟩
      · cases hp_), liveNameIn_mono hLe4.1 hn, liveLpsIn_mono hLe4.1 hl,
      liveExprIn_mono hLe4.1 ht⟩
  dsimp only [lkCps, lkWrap1Spec] at h4 ⊢
  refine lkMkCtorSpecCore_mono
    (univEnvAt_mkCtorCore_step (by unfold lkMaxCtorTag; decide) (by simp) (by simp) hE4 h4) ?_
  rintro ⟨ci, ⟨⟩⟩ m5 ⟨h5, hR5⟩; dsimp only at h5 ⊢
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0] at h5 ⊢; exact ⟨h5, fun h => Bool.noConfusion h⟩
  rw [ite_eq_right hci0] at h5 ⊢
  obtain ⟨oci, hH4ciNone, hLe5, hCiCtor, hE5⟩ := hR5 hci0
  let H5 := H4.insert ci oci
  have hLe04 : LkHeapLeInc H0 H4 :=
    h0H.trans (hLog1.1.trans (hLog2.1.trans (hLe3.trans hLe4)))
  have hLe05 : LkHeapLeInc H0 H5 := hLe04.trans hLe5
  have hCi5 : LiveCInfoIn H5 ci (.quotInfo ⟨⟨nmVal, lpsVal, tyVal⟩, kindVal⟩) := by
    refine ⟨qval, hCiCtor, ?_⟩
    rcases hQv4 with ⟨cvp, hqc, ⟨np, lp, tp, hcc, hn, hl, ht⟩⟩
    have liftC : ∀ {p tag objs sc}, LkTwoZoneCtor H4 LkPersistMap.empty p tag objs sc →
        LkTwoZoneCtor H5 LkPersistMap.empty p tag objs sc := by
      intro p tag objs sc hc
      rcases hc with ⟨hp0, hpns, ⟨o_, ho_, ht_, hoth_, hp_⟩ | ⟨_, hp_, _⟩⟩
      · obtain ⟨o5, ho5, hp5, ht5, ho5', _⟩ := hLe5.1 p o_ trivial ho_
        exact ⟨hp0, hpns, Or.inl ⟨o5, ho5, by rw [ht5, ht_], by rw [ho5', hoth_], by rw [hp5, hp_]⟩⟩
      · cases hp_
    exact ⟨cvp, liftC hqc, np, lp, tp, liftC hcc, liveNameIn_mono hLe5.1 hn,
      liveLpsIn_mono hLe5.1 hl, liveExprIn_mono hLe5.1 ht⟩
  refine ⟨h5, fun _ => ⟨hci0, H5, h0_none_of_fresh hLe04.1 hH4ciNone, hLe05,
    fun eo heo => ?_, fun eo heo => ?_, hCi5, hE5⟩⟩
  · rcases liveNameIn_in_heap_or_scalar_q hNm with h0 | hsc | ⟨e0, he0⟩
    · exact absurd h0 (lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hE5) nm eo heo).1
    · rw [(lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hE5) nm eo heo).2] at hsc; cases hsc
    · obtain ⟨e1, he1, hnl1⟩ := hNL1 e0 he0
      obtain ⟨e5, he5, hnl5⟩ := (hLog2.1.trans (hLe3.trans (hLe4.trans hLe5))).2 nm e1 he1 hnl1
      change H5 nm = some e5 at he5; rw [heo] at he5; injection he5 with he; exact he ▸ hnl5
  · rcases liveLpsIn_in_heap_or_scalar_q hLps1 with h0 | hsc | ⟨e1, he1⟩
    · exact absurd h0 (lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hE5) lps eo heo).1
    · rw [(lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hE5) lps eo heo).2] at hsc; cases hsc
    · obtain ⟨e2, he2, hnl2⟩ := hNL2 e1 he1
      obtain ⟨e5, he5, hnl5⟩ := (hLe3.trans (hLe4.trans hLe5)).2 lps e2 he2 hnl2
      change H5 lps = some e5 at he5; rw [heo] at he5; injection he5 with he; exact he ▸ hnl5

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 packed_bytes_toUTF8
#assert_std3 univEnvAt_quotMkExpectedEqType_step
#assert_std3 univEnvAt_quotMkExpectedEqReflType_step
#assert_std3 univEnvAt_quotMkLpsUV_step
#assert_std3 univEnvAt_quotMkType_step
#assert_std3 univEnvAt_quotMkMkType_step
#assert_std3 univEnvAt_quotMkLiftType_step
#assert_std3 univEnvAt_quotMkIndType_step
#assert_std3 univEnvAt_quotMkCinfoExp_step
