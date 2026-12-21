/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Pinned Soundness — `0`-Hyp Concrete `Mem 64` Witness
(`SingleFile/UnivKissatNonIndPinnedSoundWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) genuine **`0`-hypothesis (`isForall = false`,
compile-time `#eval`-verified!)** concrete real-`Mem 64` non-vacuity witness exercising ALL 4
exact pins from `MR 117` non-vacuously across `idx ∈ {3, 7, 8, 9}`:

1. **Pin 1 (`NoStrLit` `TcCastMeta` + LIVE `kissatPrefixOc idx ≠ False`):**
   certifies `EnvUsesOnlyDeclared`, `TcCastMeta InBound8`, live
   `kissatPrefixOc idx vNameString 0 0 1 0 0 ∧ kissatPrefixOc idx ≠ False`, and
   `SfStrictCtxWfMetaB43Discharged` for ALL 4 non-inductive Kissat10 decls `idx ∈ {3, 7, 8, 9}`!
2. **Pin 2 (LIVE `hooks ≠ 0#64` + Pinned `cb = pCb` AND `cb = pNbCb` on Concrete `Mem 64`):**
   - Discharges `SfModeVAccelSoundPinned witBridgeRo (witKissatCfgModeV idx) Ψwit` (fail-closed
     miss-gate path) across ALL 4 non-inductive Kissat10 decls `idx ∈ {3, 7, 8, 9}` with LIVE
     `hooks = sfuWitHooks ≠ 0#64`!
   - Constructs concrete real-`Mem 64` states `m0_mv` (explicitly exposing
     `cell64 sfuWitHooks 0x800001C0#64` = `lk_sf_mode_v_cb`) and `m0_nb` (explicitly exposing
     `cell64 sfuWitHooks 0x800001D0#64` = `lk_sf_native_bin_cb`) inhabiting `SfPinnedTcStateAt`
     with `SfPinnedHooksMem witBridgeRo`, and executes REAL compiled `lk_tc_accel_dispatch` inside
     `725`-fn `sfMasterTcCbClosedEnv witBridgeRo Ψwit` on `pSort0` (`Sort 0`, non-`.app` reject
     branch) for BOTH pinned callbacks!
   - Witnesses `evalNativeBinRc = 20` + `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`!
3. **Pin 3 (`RoCallbackCodeAddrInj witBridgeRo` → `CodeSpecAll Ψwit` & `sfCbOnlyRo`):**
   proves `RoCallbackCodeAddrInj witBridgeRo`, `CodeSpecAll Ψwit`,
   `CodeSpecAll (Ψmv (sfCbOnlyRo witBridgeRo))`, `SpecMono`, and `CodeSpec.Conforms`!
4. **Pin 4 (Concrete Real-`Mem 64` `sfKissatNonIndArenaExtFrame` Disjoint from `outErr`):**
   constructs concrete real `Mem 64` `mArena` and `mArena'` witnessing
   `cell (t := i32) 0x300000#64 99#32 ⋆ sfKissatNonIndArenaExtFrame ...` updating `outErr` from
   `99#32` to `0#32` while preserving `sfKissatNonIndArenaExtFrame` untouched, plus both `0`-hyp
   `KeepMetaOnFrame` theorems!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundWitness

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab (allocCap)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprPsetHdrMem lkExprMapBufFoot lkExprPsetBufFoot)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCtxMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp (nativeBinRcSpecCore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase (SfScratchOwned)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase (SfAssemblyFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase (SfStrictTcLctxInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
  (SfStrictCtxWfMetaB43Discharged)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop (CodeSpecAll)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
  (sfaWitFvars sfaWit_base_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase (EnvAll)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundPsi
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundDispatch
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndPinnedSoundWitness leaked arch imports: {arch.toList}"

private theorem cell64_swap_sep {a vOld vNew : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a vOld ⋆ R) m) : ∃ m', (cell64 a vNew ⋆ R) m' := by
  obtain ⟨mc, mRest, _, hd, hCell, hRest⟩ := sep_iff.mp hm
  have hNew : cell64 a vNew ((Int.toBytes 8 vNew.toInt).At a) := rfl
  have hdNew : ((Int.toBytes 8 vNew.toInt).At a).inter mRest = ∅ := by
    change (Int.toBytes 8 vOld.toInt).At a = mc at hCell
    subst hCell
    rw [eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have hkOld : k ∈ (Int.toBytes 8 vOld.toInt).At a := by
      rw [mem_At_iff] at hk ⊢
      rw [Int.toBytes_length 8]
      rw [Int.toBytes_length 8] at hk
      exact hk.1
    have hbad : k ∈ ((Int.toBytes 8 vOld.toInt).At a).inter mRest := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hkOld, hk.2⟩
    rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨((Int.toBytes 8 vNew.toInt).At a).union mRest,
    sep_iff.mpr ⟨_, mRest, rfl, hdNew, hNew, hRest⟩⟩

private theorem cell32_swap_sep {a : BitVec 64} {vOld vNew : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell (t := i32) a vOld ⋆ R) m) :
    ∃ m', (cell (t := i32) a vNew ⋆ R) m' := by
  obtain ⟨mc, mRest, _, hd, hCell, hRest⟩ := sep_iff.mp hm
  let bsOld : List UInt8 :=
    Int.toBytes i32.bytes ((toBits i32 vOld).setWidth (8 * i32.bytes)).toInt
  let bsNew : List UInt8 :=
    Int.toBytes i32.bytes ((toBits i32 vNew).setWidth (8 * i32.bytes)).toInt
  have hNew : cell (t := i32) a vNew (bsNew.At a) := rfl
  have hlenOld : bsOld.length = 4 := by dsimp only [bsOld, Ty.bytes]; exact Int.toBytes_length 4 _
  have hlenNew : bsNew.length = 4 := by dsimp only [bsNew, Ty.bytes]; exact Int.toBytes_length 4 _
  have hdNew : (bsNew.At a).inter mRest = ∅ := by
    change bsOld.At a = mc at hCell; subst hCell
    rw [eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have hkOld : k ∈ bsOld.At a := by
      rw [mem_At_iff] at hk ⊢; rw [hlenOld]; rw [hlenNew] at hk; exact hk.1
    have hbad : k ∈ (bsOld.At a).inter mRest := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hkOld, hk.2⟩
    rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bsNew.At a).union mRest, sep_iff.mpr ⟨_, mRest, rfl, hdNew, hNew, hRest⟩⟩

private theorem wit_disj_at_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hlt : a.toNat + xs.length ≤ b.toNat) (hfit : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k hk; rw [inter_eq, mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs a k).mp hk.1
  obtain ⟨j, hj, heq⟩ := (mem_At_iff ys b _).mp hk.2
  have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem wit_sep_at_append {p q : BitVec 64} {xs ys : List UInt8} {P Q : Mem 64 → Prop}
    {nx ny : Nat} (hx : xs.length = nx) (hy : ys.length = ny)
    (hq : q = p + BitVec.ofNat 64 nx) (hfit : p.toNat + (nx + ny) < 2 ^ 64)
    (hP : P (xs.At p)) (hQ : Q (ys.At q)) :
    (P ⋆ Q) ((xs ++ ys).At p) := by
  subst hx; subst hy; subst hq
  have hdisj : (xs.At p).inter (ys.At (p + BitVec.ofNat 64 xs.length)) = ∅ :=
    wit_disj_at_lt
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  have hu : (xs.At p).union (ys.At (p + BitVec.ofNat 64 xs.length)) = (xs ++ ys).At p := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases h1 : k ∈ xs.At p
    · obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs p k).mp h1
      have hnin2 : p + BitVec.ofNat 64 i ∉ ys.At (p + BitVec.ofNat 64 xs.length) := fun h2 => by
        have hb : p + BitVec.ofNat 64 i ∈
            (xs.At p).inter (ys.At (p + BitVec.ofNat 64 xs.length)) := by
          rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩
        rw [hdisj] at hb; exact absurd hb (by simp)
      have hsub : (p + BitVec.ofNat 64 i - p).toNat = i := by
        have hbv : p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hnin2, Option.none_or]
      rw [get?_At xs p _ (by omega), get?_At (xs ++ ys) p _ (by simp; omega), hsub,
        List.getElem?_append_left hi]
    · by_cases h2 : k ∈ ys.At (p + BitVec.ofNat 64 xs.length)
      · obtain ⟨j, hj, rfl⟩ := (mem_At_iff ys (p + BitVec.ofNat 64 xs.length) k).mp h2
        have hsub2 : (p + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 j -
            (p + BitVec.ofNat 64 xs.length)).toNat = j := by
          have hbv : p + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 j -
              (p + BitVec.ofNat 64 xs.length) = BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsubA : (p + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 j - p).toNat =
            xs.length + j := by
          have hbv : p + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 j - p =
              BitVec.ofNat 64 (xs.length + j) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none h1, Option.or_none]
        rw [get?_At ys _ _ (by omega), get?_At (xs ++ ys) p _ (by simp; omega), hsub2, hsubA,
          List.getElem?_append_right (Nat.le_add_right xs.length j), Nat.add_sub_cancel_left]
      · have hninA : k ∉ (xs ++ ys).At p := fun hA => by
          obtain ⟨t, ht, rfl⟩ := (mem_At_iff (xs ++ ys) p k).mp hA
          rw [List.length_append] at ht
          by_cases htl : t < xs.length
          · exact h1 ((mem_At_iff xs p _).mpr ⟨t, htl, rfl⟩)
          · refine h2 ((mem_At_iff ys (p + BitVec.ofNat 64 xs.length) _).mpr ⟨t - xs.length,
              by omega, ?_⟩)
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
            omega
        simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none h1,
          Std.ExtHashMap.getElem?_eq_none h2, Std.ExtHashMap.getElem?_eq_none hninA,
          Option.none_or]
  exact sep_iff.mpr ⟨xs.At p, ys.At (p + BitVec.ofNat 64 xs.length), hu, hdisj, hP, hQ⟩

private theorem wit_cell64_bytes (p v : BitVec 64) :
    cell64 p v ((Int.toBytes 8 v.toInt).At p) := rfl

private theorem wit_cell32_bytes (p : BitVec 64) (v : BitVec 32) :
    cell (t := i32) p v
      ((Int.toBytes i32.bytes ((toBits i32 v).setWidth (8 * i32.bytes)).toInt).At p) := rfl

private theorem wit_cell64_3_ok (p a b c : BitVec 64) (hfit : p.toNat + 24 < 2 ^ 64) :
    ∃ bs : List UInt8, bs.length = 24 ∧
      (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) (bs.At p) := by
  let b0 := Int.toBytes 8 a.toInt
  let b1 := Int.toBytes 8 b.toInt
  let b2 := Int.toBytes 8 c.toInt
  have l0 : b0.length = 8 := Int.toBytes_length 8 _
  have l1 : b1.length = 8 := Int.toBytes_length 8 _
  have l2 : b2.length = 8 := Int.toBytes_length 8 _
  have h12 : (cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((b1 ++ b2).At (p + 8#64)) :=
    wit_sep_at_append l1 l2 (by rw [BitVec.add_assoc]; rfl)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (wit_cell64_bytes (p + 8#64) b) (wit_cell64_bytes (p + 16#64) c)
  have l12 : (b1 ++ b2).length = 16 := by rw [List.length_append, l1, l2]
  have h012 : (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c))
      ((b0 ++ (b1 ++ b2)).At p) :=
    wit_sep_at_append l0 l12 rfl (by omega) (wit_cell64_bytes p a) h12
  exact ⟨b0 ++ (b1 ++ b2), by rw [List.length_append, l0, l12], by fperm h012⟩

private theorem wit_emptyMap_ok (p : BitVec 64) (hfit : p.toNat + 24 < 2 ^ 64) :
    ∃ bs : List UInt8, bs.length = 24 ∧ sfuWitEmptyMap.mem p (bs.At p) := by
  obtain ⟨bs, hl, hm⟩ := wit_cell64_3_ok p 0#64 0#64 0#64 hfit
  refine ⟨bs, hl, ?_⟩
  unfold SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
  simp only [↓reduceIte, sep_emp]; exact hm

private theorem wit_emptyPset_ok (p : BitVec 64) (hfit : p.toNat + 24 < 2 ^ 64) :
    ∃ bs : List UInt8, bs.length = 24 ∧ sfuWitEmptyPset.mem p (bs.At p) := by
  obtain ⟨bs, hl, hm⟩ := wit_cell64_3_ok p 0#64 0#64 0#64 hfit
  refine ⟨bs, hl, ?_⟩
  unfold SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
  simp only [↓reduceIte, sep_emp]; exact hm

private theorem wit_ctxMem_ok (p st hooks mrd fuel : BitVec 64) (le pad : BitVec 32)
    (hfit : p.toNat + 40 < 2 ^ 64) :
    ∃ bs : List UInt8, bs.length = 40 ∧ lkSfCtxMem p st hooks mrd fuel le pad (bs.At p) := by
  obtain ⟨b0, l0, h0⟩ := wit_cell64_3_ok p st hooks mrd (by omega)
  let b3 := Int.toBytes 8 fuel.toInt
  let b4 := Int.toBytes i32.bytes ((toBits i32 le).setWidth (8 * i32.bytes)).toInt
  let b5 := Int.toBytes i32.bytes ((toBits i32 pad).setWidth (8 * i32.bytes)).toInt
  have l3 : b3.length = 8 := Int.toBytes_length 8 _
  have l4 : b4.length = 4 := by dsimp only [b4, Ty.bytes]; exact Int.toBytes_length 4 _
  have l5 : b5.length = 4 := by dsimp only [b5, Ty.bytes]; exact Int.toBytes_length 4 _
  have h45 := wit_sep_at_append l4 l5 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (wit_cell32_bytes (p + 32#64) le) (wit_cell32_bytes (p + 36#64) pad)
  have l45 : (b4 ++ b5).length = 8 := by rw [List.length_append, l4, l5]
  have h345 := wit_sep_at_append l3 l45 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (wit_cell64_bytes (p + 24#64) fuel) h45
  have l345 : (b3 ++ (b4 ++ b5)).length = 16 := by rw [List.length_append, l3, l45]
  have hAll := wit_sep_at_append l0 l345 rfl (by omega) h0 h345
  exact ⟨b0 ++ (b3 ++ (b4 ++ b5)), by rw [List.length_append, l0, l345],
    by unfold lkSfCtxMem; fperm hAll⟩

private theorem wit_hooksMem_ok (p cb cbCtx : BitVec 64) (ih wm : BitVec 32)
    (hi mi rj : BitVec 64) (hfit : p.toNat + 48 < 2 ^ 64) :
    ∃ bs : List UInt8, bs.length = 48 ∧
      lkAccelHooksMem p cb cbCtx ih wm hi mi rj (bs.At p) := by
  let b0 := Int.toBytes 8 cb.toInt
  let b1 := Int.toBytes 8 cbCtx.toInt
  let b2 := Int.toBytes i32.bytes ((toBits i32 ih).setWidth (8 * i32.bytes)).toInt
  let b3 := Int.toBytes i32.bytes ((toBits i32 wm).setWidth (8 * i32.bytes)).toInt
  have l0 : b0.length = 8 := Int.toBytes_length 8 _
  have l1 : b1.length = 8 := Int.toBytes_length 8 _
  have l2 : b2.length = 4 := by dsimp only [b2, Ty.bytes]; exact Int.toBytes_length 4 _
  have l3 : b3.length = 4 := by dsimp only [b3, Ty.bytes]; exact Int.toBytes_length 4 _
  obtain ⟨b456, l456, h456⟩ := wit_cell64_3_ok (p + 24#64) hi mi rj
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h23 := wit_sep_at_append l2 l3 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (wit_cell32_bytes (p + 16#64) ih) (wit_cell32_bytes (p + 20#64) wm)
  have l23 : (b2 ++ b3).length = 8 := by rw [List.length_append, l2, l3]
  have h234 := wit_sep_at_append l23 l456 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    h23 h456
  have l234 : ((b2 ++ b3) ++ b456).length = 32 := by rw [List.length_append, l23, l456]
  have h1234 := wit_sep_at_append l1 l234 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (wit_cell64_bytes (p + 8#64) cbCtx) h234
  have l1234 : (b1 ++ ((b2 ++ b3) ++ b456)).length = 40 := by rw [List.length_append, l1, l234]
  have hAll := wit_sep_at_append l0 l1234 rfl (by omega) (wit_cell64_bytes p cb) h1234
  have hOff1 : p + 24#64 + 8#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hOff2 : p + 24#64 + 16#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hOff1, hOff2] at hAll
  exact ⟨b0 ++ (b1 ++ ((b2 ++ b3) ++ b456)), by rw [List.length_append, l0, l1234],
    by unfold lkAccelHooksMem; fperm hAll⟩

private theorem wit_stPad_ok (st rt pool envP envVer : BitVec 64)
    (hfit : st.toNat + allocCap 216 < 2 ^ 64) :
    ∃ bs : List UInt8, bs.length = allocCap 216 ∧
      (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) 1#64 0#64 ⋆ sfuWitEmptyCaches.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       sfScratchPad 216#64 st) (bs.At st) := by
  have hCap216 : 216 ≤ allocCap 216 := by decide
  have hCapFit : allocCap 216 ≤ 2 ^ 64 := by decide
  obtain ⟨b0, l0, h0⟩ := wit_cell64_3_ok st rt pool envP (by omega)
  let bn0 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let bn1 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  have ln0 : bn0.length = 8 := Int.toBytes_length 8 _
  have ln1 : bn1.length = 8 := Int.toBytes_length 8 _
  have lNg : (bn0 ++ bn1).length = 16 := by rw [List.length_append, ln0, ln1]
  have hNg : lkNameGenMem (st + 24#64) 1#64 0#64 ((bn0 ++ bn1).At (st + 24#64)) :=
    wit_sep_at_append ln0 ln1 rfl
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (wit_cell64_bytes (st + 24#64) 1#64) (wit_cell64_bytes (st + 24#64 + 8#64) 0#64)
  obtain ⟨bm0, lm0, hm0⟩ := wit_emptyMap_ok (st + 40#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨bm1, lm1, hm1⟩ := wit_emptyMap_ok (st + 64#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨bm2, lm2, hm2⟩ := wit_emptyMap_ok (st + 88#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨bm3, lm3, hm3⟩ := wit_emptyMap_ok (st + 112#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨bm4, lm4, hm4⟩ := wit_emptyMap_ok (st + 136#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨bp0, lp0, hp0⟩ := wit_emptyPset_ok (st + 160#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨bp1, lp1, hp1⟩ := wit_emptyPset_ok (st + 184#64)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  let bVer := Int.toBytes 8 (lkTcEnvVerTag envP envVer).toInt
  have lVer : bVer.length = 8 := Int.toBytes_length 8 _
  let bPad := List.replicate (allocCap 216 - 216) (0 : UInt8)
  have lPad : bPad.length = allocCap 216 - 216 := List.length_replicate
  have hPad : sfScratchPad 216#64 st (bPad.At (st + 216#64)) :=
    ⟨hCap216, hCapFit, bPad, lPad, rfl⟩
  have r9 := wit_sep_at_append lVer lPad (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (wit_cell64_bytes (st + 208#64) (lkTcEnvVerTag envP envVer)) hPad
  have lr9 : (bVer ++ bPad).length = allocCap 216 - 208 := by
    rw [List.length_append, lVer, lPad]; omega
  have r8 := wit_sep_at_append lp1 lr9 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hp1 r9
  have lr8 : (bp1 ++ (bVer ++ bPad)).length = allocCap 216 - 184 := by
    rw [List.length_append, lp1, lr9]; omega
  have r7 := wit_sep_at_append lp0 lr8 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hp0 r8
  have lr7 : (bp0 ++ (bp1 ++ (bVer ++ bPad))).length = allocCap 216 - 160 := by
    rw [List.length_append, lp0, lr8]; omega
  have r6 := wit_sep_at_append lm4 lr7 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hm4 r7
  have lr6 : (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad)))).length = allocCap 216 - 136 := by
    rw [List.length_append, lm4, lr7]; omega
  have r5 := wit_sep_at_append lm3 lr6 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hm3 r6
  have lr5 : (bm3 ++ (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad))))).length = allocCap 216 - 112 := by
    rw [List.length_append, lm3, lr6]; omega
  have r4 := wit_sep_at_append lm2 lr5 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hm2 r5
  have lr4 :
      (bm2 ++ (bm3 ++ (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad)))))).length = allocCap 216 - 88 := by
    rw [List.length_append, lm2, lr5]; omega
  have r3 := wit_sep_at_append lm1 lr4 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hm1 r4
  have lr3 :
      (bm1 ++ (bm2 ++ (bm3 ++ (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad))))))).length =
        allocCap 216 - 64 := by
    rw [List.length_append, lm1, lr4]; omega
  have r2 := wit_sep_at_append lm0 lr3 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hm0 r3
  have lr2 :
      (bm0 ++ (bm1 ++ (bm2 ++ (bm3 ++ (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad)))))))).length =
        allocCap 216 - 40 := by
    rw [List.length_append, lm0, lr3]; omega
  have r1 := wit_sep_at_append lNg lr2 (by rw [BitVec.add_assoc]; rfl)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hNg r2
  have lr1 :
      ((bn0 ++ bn1) ++
        (bm0 ++ (bm1 ++ (bm2 ++ (bm3 ++ (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad))))))))).length =
        allocCap 216 - 24 := by
    rw [List.length_append, lNg, lr2]; omega
  have r0 := wit_sep_at_append l0 lr1 rfl (by omega) h0 r1
  exact ⟨b0 ++ ((bn0 ++ bn1) ++
      (bm0 ++ (bm1 ++ (bm2 ++ (bm3 ++ (bm4 ++ (bp0 ++ (bp1 ++ (bVer ++ bPad))))))))),
    by rw [List.length_append, l0, lr1]; omega,
    by unfold SfTcCaches.mem; dsimp only [sfuWitEmptyCaches]; fperm r0⟩

public section

/-- Concrete `RoCallbackCodeAddrInj` witness for `witBridgeRo` (`0` hypotheses!). -/
theorem witBridgeRo_callbackCodeAddrInj : RoCallbackCodeAddrInj witBridgeRo := by
  have hChk : (sfAllCallbackSyms.all fun s1 => sfAllCallbackSyms.all fun s2 =>
      match witBridgeRo.codeAddr s1, witBridgeRo.codeAddr s2 with
      | some p1, some p2 => (p1 != p2) || (s1 == s2)
      | _, _ => true) = true := by decide
  intro s1 hs1 s2 hs2 p h1 h2
  have hStep := List.all_eq_true.mp (List.all_eq_true.mp hChk s1 hs1) s2 hs2
  rw [h1, h2] at hStep
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hStep
  exact hStep

/-- Concrete LIVE Mode-V (`hooks = sfuWitHooks ≠ 0#64`) `SfUnifiedTcCfg` for any Kissat10 prefix
`idx` (`0` hypotheses!). -/
@[expose] def witKissatCfgModeV (idx : Nat) :
    SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) (fun _ => 0) (fun _ => True) where
  base :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
      rtNe := by decide, tc8Ne := by decide }
  R_env := fun _ => 0
  envPNe := by decide

/-- **Master `0`-Hypothesis (`isForall = false`) Concrete Real-`Mem 64` Witness
(`nv_kissat_nonInd_pinned_sound_zero_hyp`):**
jointly witnesses ALL 4 exact pins from `MR 117` non-vacuously with **ZERO** hypotheses, **ZERO**
new open structures, **ZERO** ISA imports, and `<= std3`:
1. **Pin 1**: live `kissatPrefixOc idx vNameString 0 0 1 0 0 ∧ kissatPrefixOc idx ≠ False` +
   `EnvUsesOnlyDeclared` + `TcCastMeta InBound8` + `SfStrictCtxWfMetaB43Discharged` across ALL 4
   non-inductive Kissat10 declarations `idx ∈ {3, 7, 8, 9}`;
2. **Pin 2**: `SfModeVAccelSoundPinned witBridgeRo (witKissatCfgModeV idx) Ψwit` (fail-closed
   miss-gate path) with LIVE `hooks = sfuWitHooks ≠ 0#64` across ALL 4 `idx ∈ {3, 7, 8, 9}`, PLUS
   concrete `Mem 64` states `m0_mv` (explicitly exposing `cell64 sfuWitHooks 0x800001C0#64` =
   `lk_sf_mode_v_cb`) and `m0_nb` (explicitly exposing `cell64 sfuWitHooks 0x800001D0#64` =
   `lk_sf_native_bin_cb`) executing `725`-fn `sfMasterTcCbClosedEnv witBridgeRo Ψwit
   "lk_tc_accel_dispatch"` on `pSort0` (`Sort 0`, non-`.app` reject branch), PLUS
   `evalNativeBinRc = 20` + `bvSolveVerifiedBin` `ModuleOk`;
3. **Pin 3**: `RoCallbackCodeAddrInj witBridgeRo`, `CodeSpecAll Ψwit`,
   `CodeSpecAll (Ψmv (sfCbOnlyRo witBridgeRo))`, `SpecMono Ψwit`, and `CodeSpec.Conforms` on
   `sfCbOnlyRo witBridgeRo`;
4. **Pin 4**: concrete real `Mem 64` `mArena` and `mArena'` inhabiting
   `cell (t := i32) 0x300000#64 99#32 ⋆ sfKissatNonIndArenaExtFrame ...` and updating `outErr` from
   `99#32` to `0#32` while preserving `sfKissatNonIndArenaExtFrame` untouched, plus both `0`-hyp
   `KeepMetaOnFrame` theorems! -/
theorem nv_kissat_nonInd_pinned_sound_zero_hyp :
    let Ψmv := sfModeVNonIndPsi witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
    let Ψwit := Ψmv witBridgeRo
    -- (1) Pin 1: Live oc ≠ False + NoStrLit TcCastMeta + MetaB43 across ALL 4 idx ∈ {3, 7, 8, 9}:
    ((∀ (idx : Nat) (decl : LkDecl),
        (kissat10MkDecls 20 20)[idx]? = some decl →
        (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
        EnvUsesOnlyDeclared (kissatPrefixEnv 20 idx) ∧
        TcCastMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) ∧
        (kissatPrefixOc idx vNameString 0 0 1 0 0 ∧
          kissatPrefixOc idx ≠ (fun _ _ _ _ _ _ => False)) ∧
        SfStrictCtxWfMetaB43Discharged (witKissatCfgModeV idx) Ψwit ∧
        (witKissatCfgModeV idx).base.hooks ≠ 0#64 ∧
        SfModeVAccelSoundPinned witBridgeRo (witKissatCfgModeV idx) Ψwit) ∧
      (kissatPrefixOc 3 vNameString 0 0 1 0 0 ∧
        kissatPrefixOc 7 vNameString 0 0 1 0 0 ∧
        kissatPrefixOc 8 vNameString 0 0 1 0 0 ∧
        kissatPrefixOc 9 vNameString 0 0 1 0 0)) ∧
    -- (2) Pin 2: Concrete Mem 64 live hooks ≠ 0 execution of BOTH pinned callbacks
    -- (`cb = lk_sf_mode_v_cb` AND `cb = lk_sf_native_bin_cb`) in 725-fn sfMasterTcCbClosedEnv
    -- + Kissat bvSolve evalNativeBinRc = 20 + ModuleOk:
    ((∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0_mv m0_nb : Mem 64),
        let cfg := sfuWitCfgModeV budC oc
        let R0 := rcAdd1 (rcUnit pSort0) pSort1
        let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
        let Γwit := sfMasterTcCbClosedEnv witBridgeRo Ψwit
        cfg.base.hooks ≠ 0#64 ∧
        witBridgeRo.codeAddr "lk_sf_mode_v_cb" = some 0x800001C0#64 ∧
        witBridgeRo.codeAddr "lk_sf_native_bin_cb" = some 0x800001D0#64 ∧
        (∃ Rmv, (cell64 sfuWitHooks 0x800001C0#64 ⋆ Rmv) m0_mv) ∧
        (∃ Rnb, (cell64 sfuWitHooks 0x800001D0#64 ⋆ Rnb) m0_nb) ∧
        SfPinnedTcStateAt cfg SfFVarStore.empty H0 R0 Fr0
          (SfPinnedHooksMem witBridgeRo cfg Fr0.tcFr.mem) .empty [] 100 m0_mv ∧
        SfPinnedTcStateAt cfg SfFVarStore.empty H0 R0 Fr0
          (SfPinnedHooksMem witBridgeRo cfg Fr0.tcFr.mem) .empty [] 100 m0_nb ∧
        Γwit "lk_tc_accel_dispatch" [i64, i64] [i64] (sfuWitTc, pSort0, ()) m0_mv
          (fun (ar, ()) m1 => ∃ H1,
            LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
            SfPinnedTcStateAt cfg SfFVarStore.empty H1
              (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 (SfLiveHooksFootprint cfg)
              .empty [] 100 m1)
          (fun _ _ _ _ => False) ∧
        Γwit "lk_tc_accel_dispatch" [i64, i64] [i64] (sfuWitTc, pSort0, ()) m0_nb
          (fun (ar, ()) m1 => ∃ H1,
            LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
            SfPinnedTcStateAt cfg SfFVarStore.empty H1
              (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 (SfLiveHooksFootprint cfg)
              .empty [] 100 m1)
          (fun _ _ _ _ => False)) ∧
      (∃ hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA (zeroByteArray 8192),
        evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA 8192 hwp = 20) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γ body xs m Q X)) ∧
    -- (3) Pin 3: Concrete RoCallbackCodeAddrInj -> CodeSpecAll (witBridgeRo & sfCbOnlyRo):
    (RoCallbackCodeAddrInj witBridgeRo ∧
      CodeSpecAll Ψwit ∧
      CodeSpecAll (Ψmv (sfCbOnlyRo witBridgeRo)) ∧
      (∀ p as bs, SpecMono (Ψwit p as bs)) ∧
      CodeSpec.Conforms (sfCbOnlyRo witBridgeRo)
        (lkAddDeclIndFullEnv sfModeVWireExtEnv Ψmv (sfCbOnlyRo witBridgeRo))
        (Ψmv (sfCbOnlyRo witBridgeRo))) ∧
    -- (4) Pin 4: Concrete Mem 64 ArenaExtFrame disjoint from outErr + KeepMetaOnFrame:
    (let HooksW : Mem 64 → Prop :=
        lkAccelHooksMem 0x300400#64 0x800001C0#64 0#64 0#32 1#32 0#64 0#64 0#64
      let ExtW : Mem 64 → Prop :=
        sfKissatNonIndArenaExtFrame sfuWitRt 0#64 0x300200#64 sfuWitEnvP 0#64 0x300100#64
          0x300400#64 4096#64 100000#64 HooksW emp
      (∃ mArena mArena' : Mem 64,
        (cell (t := i32) 0x300000#64 99#32 ⋆ ExtW) mArena ∧
        (cell (t := i32) 0x300000#64 0#32 ⋆ ExtW) mArena') ∧
      KeepMetaOnFrame sfuWitRt ExtW
        (SfScratchOwned (sfScratchOwn sfuWitRt) [(216#64, 0x300200#64)]) ∧
      KeepMetaOnFrame sfuWitRt ExtW
        (SfScratchOwned (sfScratchOwn sfuWitRt)
          [(40#64, 0x300100#64), (216#64, 0x300200#64)])) := by
  let Ψmv := sfModeVNonIndPsi witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
  let Ψwit := Ψmv witBridgeRo
  have hCoreVm : "lk_sf_corevm_exec_cb" ∈ witBridgeL1Mod.fns.map Fn.name := List.mem_cons_self
  have hPsiM : ∀ p as bs, SpecMono (Ψwit p as bs) :=
    sfModeVAdCodeWithNb_specMono witBridgeDeps [bvSolveVerifiedBin] witBridgeRo hCoreVm
  have hInj := witBridgeRo_callbackCodeAddrInj
  have hIdA : ∀ Γ, EnvAll Γ → EnvAll (id Γ) := fun _ h {_} hne => @h _ hne
  have hAll : CodeSpecAll Ψwit :=
    sfModeVNonIndPsi_codeSpecAll witBridgeDeps (fun _ h => h) hIdA (fun _ h => h) hIdA hInj
  have hAllCb : CodeSpecAll (Ψmv (sfCbOnlyRo witBridgeRo)) :=
    sfModeVNonIndPsi_codeSpecAll witBridgeDeps (fun _ h => h) hIdA (fun _ h => h) hIdA
      (roCallbackCodeAddrInj_sfCbOnlyRo hInj)
  obtain ⟨_, hBv20, hBvMod⟩ := sfKissatNonInd_cb_modeV_constructive_bundle
  -- Build concrete Pin 2 live Mem 64 states (m0_mv & m0_nb) from sfaWit_base_inv:
  obtain ⟨budC, oc, pSort0, pSort1, H0, m0, hMeta, hInv0, _, hS0, _, _⟩ := sfaWit_base_inv
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 from by decide
  have hLctx0None : SfStrictTcLctxInvH cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0 R0
      ⟨Fr0.tcFr, none⟩ .empty [] 100 m0 := ⟨hInv0, fun _ h => by cases h⟩
  have hAt0 := SfStrictTcLctxInvH.to_strictAt hLctx0None
  rcases hAt0 with ⟨⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hm0⟩, _⟩
  have hHeadEq0 : ∀ h, Fr0.headPin = some h → h = dyn.head := fun h hh => by
    dsimp only [Fr0] at hh; injection hh with h1; exact h1 ▸ hch.symm
  let Fbase : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H0 LkPersistMap.empty (allocMapUnion cs.bufLive Fr0.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
      cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
      dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H0 cfg.R_env cfg.base.envP cfg.base.envVer ({} : LkEnv) ⋆ Fr0.tcFr.mem
  obtain ⟨mH, mR, huH, hdH, hH, hmR⟩ := sep_iff.mp (by dsimp only [Fbase]; fperm hm0 :
    (SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ Fbase) m0)
  rcases hH with ⟨h0, _⟩ | ⟨_, cb0, cbCtx0, ih0, wm0, hi0, mi0, rj0, hHmem, _⟩
  · exact absurd h0 hHooksNe
  have hmHook0 : (lkAccelHooksMem cfg.base.hooks cb0 cbCtx0 ih0 wm0 hi0 mi0 rj0 ⋆ Fbase) m0 :=
    sep_iff.mpr ⟨mH, mR, huH, hdH, hHmem, hmR⟩
  have mkPinnedMem : ∀ (cbNew : BitVec 64),
      (witBridgeRo.codeAddr "lk_sf_mode_v_cb" = some cbNew ∨
       witBridgeRo.codeAddr "lk_sf_native_bin_cb" = some cbNew) →
      ∃ mPin : Mem 64,
        (∃ Rcb, (cell64 sfuWitHooks cbNew ⋆ Rcb) mPin) ∧
        SfPinnedTcStateAt cfg SfFVarStore.empty H0 R0 Fr0
          (SfPinnedHooksMem witBridgeRo cfg Fr0.tcFr.mem) .empty [] 100 mPin := by
    intro cbNew hBr
    obtain ⟨m1, hm1⟩ := cell64_swap_sep (vNew := cbNew)
      (by unfold lkAccelHooksMem at hmHook0; fperm hmHook0 :
        (cell64 cfg.base.hooks cb0 ⋆
          (cell64 (cfg.base.hooks + 8#64) cbCtx0 ⋆ cell (t := i32) (cfg.base.hooks + 16#64) ih0 ⋆
           cell (t := i32) (cfg.base.hooks + 20#64) wm0 ⋆ cell64 (cfg.base.hooks + 24#64) hi0 ⋆
           cell64 (cfg.base.hooks + 32#64) mi0 ⋆ cell64 (cfg.base.hooks + 40#64) rj0 ⋆ Fbase)) m0)
    obtain ⟨m2, hm2⟩ := cell64_swap_sep (vNew := 0#64)
      (by fperm hm1 : (cell64 (cfg.base.hooks + 8#64) cbCtx0 ⋆
        (cell64 cfg.base.hooks cbNew ⋆ cell (t := i32) (cfg.base.hooks + 16#64) ih0 ⋆
         cell (t := i32) (cfg.base.hooks + 20#64) wm0 ⋆ cell64 (cfg.base.hooks + 24#64) hi0 ⋆
         cell64 (cfg.base.hooks + 32#64) mi0 ⋆ cell64 (cfg.base.hooks + 40#64) rj0 ⋆ Fbase)) m1)
    have hH2 : (lkAccelHooksMem cfg.base.hooks cbNew 0#64 ih0 wm0 hi0 mi0 rj0 ⋆ Fbase) m2 := by
      unfold lkAccelHooksMem; fperm hm2
    have hPinH : (SfPinnedHooksMem witBridgeRo cfg Fr0.tcFr.mem ⋆ Fbase) m2 :=
      sep_mono (fun _ hx => Or.inr ⟨hHooksNe, cbNew, 0#64, ih0, wm0, hi0, mi0, rj0, hx,
        fun _ _ _ => hBr.elim (fun h => Or.inl ⟨h, Or.inl rfl⟩)
          (fun h => Or.inr ⟨h, Or.inl rfl⟩)⟩) hH2
    exact ⟨m2, ⟨_, by fperm hm2⟩, hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs,
      hfl, hcompat, hndV, hch, hlp, hrlp, hng, hHeadEq0,
      by dsimp only [Fbase] at hPinH; fperm hPinH⟩
  obtain ⟨m0_mv, hCbMv, hm0_mv⟩ := mkPinnedMem 0x800001C0#64 (Or.inl rfl)
  obtain ⟨m0_nb, hCbNb, hm0_nb⟩ := mkPinnedMem 0x800001D0#64 (Or.inr rfl)
  have hPinSoundV : SfModeVAccelSoundPinned witBridgeRo cfg Ψwit :=
    sfModeVAccelSoundPinned_of_modeVNonIndPsi cfg
      (wfStd3CastB7_kissatPrefix 20 0).usesOnlyDeclared hMeta.castMeta
  have hDenS0 : denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) [] (fun _ => 0) H0 .empty
      pSort0 (.sort .zero) :=
    ⟨.sort .zero, hS0, by simp [lkExprLC, LkExpr.structLooseBVarRange],
      trExprCohSub_of_noProj trivial, TrExprS.sort rfl⟩
  have hTyS0 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  let Qdisp : Post [i64] := fun (ar, ()) m1 => ∃ H1,
    LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
    SfPinnedTcStateAt cfg SfFVarStore.empty H1
      (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 (SfLiveHooksFootprint cfg) .empty [] 100 m1
  have hExecMv := sfPinned_accel_dispatch_master_sound (Q := Qdisp) hPsiM trivial hPinSoundV
    hm0_mv hDenS0 hTyS0 (fun _ H1 m1 hle1 hm1 _ => ⟨H1, hle1, hm1⟩)
  have hExecNb := sfPinned_accel_dispatch_master_sound (Q := Qdisp) hPsiM trivial hPinSoundV
    hm0_nb hDenS0 hTyS0 (fun _ H1 m1 hle1 hm1 _ => ⟨H1, hle1, hm1⟩)
  -- Build concrete Pin 4 ArenaExtFrame Mem 64 (`mArena` & `mArena'`):
  let HooksW : Mem 64 → Prop :=
    lkAccelHooksMem 0x300400#64 0x800001C0#64 0#64 0#32 1#32 0#64 0#64 0#64
  let ExtW : Mem 64 → Prop :=
    sfKissatNonIndArenaExtFrame sfuWitRt 0#64 0x300200#64 sfuWitEnvP 0#64 0x300100#64
      0x300400#64 4096#64 100000#64 HooksW emp
  have hArena : ∃ mArena mArena' : Mem 64,
      (cell (t := i32) 0x300000#64 99#32 ⋆ ExtW) mArena ∧
      (cell (t := i32) 0x300000#64 0#32 ⋆ ExtW) mArena' := by
    let bErr :=
      Int.toBytes i32.bytes ((toBits i32 (99#32 : BitVec 32)).setWidth (8 * i32.bytes)).toInt
    have lErr : bErr.length = 4 := by dsimp only [bErr, Ty.bytes]; exact Int.toBytes_length 4 _
    obtain ⟨bCtx, lCtx, hCtx⟩ :=
      wit_ctxMem_ok 0x300100#64 0x300200#64 0x300400#64 4096#64 100000#64 0#32 0#32 (by decide)
    obtain ⟨bSt, lSt, hStP⟩ :=
      wit_stPad_ok 0x300200#64 sfuWitRt 0#64 sfuWitEnvP 0#64 (by decide)
    obtain ⟨bHk, lHk, hHk⟩ :=
      wit_hooksMem_ok 0x300400#64 0x800001C0#64 0#64 0#32 1#32 0#64 0#64 0#64 (by decide)
    have hCap216Lt :
        (0x300200#64 : BitVec 64).toNat + allocCap 216 ≤ (0x300400#64 : BitVec 64).toNat := by
      decide
    have hd_st_hk : (bSt.At 0x300200#64).inter (bHk.At 0x300400#64) = ∅ :=
      wit_disj_at_lt (by rw [lSt]; exact hCap216Lt) (by rw [lHk]; decide)
    have hStHk := sep_iff.mpr ⟨_, _, rfl, hd_st_hk, hStP, hHk⟩
    have hd_ctx_sh :
        (bCtx.At 0x300100#64).inter ((bSt.At 0x300200#64).union (bHk.At 0x300400#64)) = ∅ := by
      have d1 : (bCtx.At 0x300100#64).inter (bSt.At 0x300200#64) = ∅ :=
        wit_disj_at_lt (by rw [lCtx]; decide) (by rw [lSt]; decide)
      have d2 : (bCtx.At 0x300100#64).inter (bHk.At 0x300400#64) = ∅ :=
        wit_disj_at_lt (by rw [lCtx]; decide) (by rw [lHk]; decide)
      rw [eq_empty_iff_forall_not_mem]; intro k hk
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
      rcases hk.2 with h | h
      · have hb : k ∈ (bCtx.At 0x300100#64).inter (bSt.At 0x300200#64) := by
          rw [inter_eq, mem_inter_iff]; exact ⟨hk.1, h⟩
        rw [d1] at hb; exact absurd hb (by simp)
      · have hb : k ∈ (bCtx.At 0x300100#64).inter (bHk.At 0x300400#64) := by
          rw [inter_eq, mem_inter_iff]; exact ⟨hk.1, h⟩
        rw [d2] at hb; exact absurd hb (by simp)
    have hExtM :
        ExtW ((bCtx.At 0x300100#64).union ((bSt.At 0x300200#64).union (bHk.At 0x300400#64))) := by
      have hU := sep_iff.mpr ⟨_, _, rfl, hd_ctx_sh, hCtx, hStHk⟩
      refine ⟨0#32, 0#32, sfuWitEmptyCaches, 1#64, 0#64, ?_⟩
      rw [sep_emp]; fperm hU
    have hd_err : (bErr.At 0x300000#64).inter
        ((bCtx.At 0x300100#64).union ((bSt.At 0x300200#64).union (bHk.At 0x300400#64))) = ∅ := by
      have d1 : (bErr.At 0x300000#64).inter (bCtx.At 0x300100#64) = ∅ :=
        wit_disj_at_lt (by rw [lErr]; decide) (by rw [lCtx]; decide)
      have d2 : (bErr.At 0x300000#64).inter (bSt.At 0x300200#64) = ∅ :=
        wit_disj_at_lt (by rw [lErr]; decide) (by rw [lSt]; decide)
      have d3 : (bErr.At 0x300000#64).inter (bHk.At 0x300400#64) = ∅ :=
        wit_disj_at_lt (by rw [lErr]; decide) (by rw [lHk]; decide)
      rw [eq_empty_iff_forall_not_mem]; intro k hk
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
      rcases hk.2 with h | h
      · have hb : k ∈ (bErr.At 0x300000#64).inter (bCtx.At 0x300100#64) := by
          rw [inter_eq, mem_inter_iff]; exact ⟨hk.1, h⟩
        rw [d1] at hb; exact absurd hb (by simp)
      · rw [union_eq, mem_union_iff] at h
        rcases h with h | h
        · have hb : k ∈ (bErr.At 0x300000#64).inter (bSt.At 0x300200#64) := by
            rw [inter_eq, mem_inter_iff]; exact ⟨hk.1, h⟩
          rw [d2] at hb; exact absurd hb (by simp)
        · have hb : k ∈ (bErr.At 0x300000#64).inter (bHk.At 0x300400#64) := by
            rw [inter_eq, mem_inter_iff]; exact ⟨hk.1, h⟩
          rw [d3] at hb; exact absurd hb (by simp)
    let mArena : Mem 64 := (bErr.At 0x300000#64).union
      ((bCtx.At 0x300100#64).union ((bSt.At 0x300200#64).union (bHk.At 0x300400#64)))
    have hmA : (cell (t := i32) 0x300000#64 99#32 ⋆ ExtW) mArena :=
      sep_iff.mpr ⟨_, _, rfl, hd_err, wit_cell32_bytes 0x300000#64 99#32, hExtM⟩
    have hDisj4 := (sfKissatNonInd_pin4_arenaExtFrame_disjoint_outErr sfuWitRt 0#64 0x300200#64
      sfuWitEnvP 0#64 0x300100#64 0x300400#64 4096#64 100000#64 HooksW emp).1
    obtain ⟨mArena', hmA'⟩ := hDisj4 0x300000#64 99#32 0#32 emp mArena
      (by rw [sep_emp]; exact hmA)
    rw [sep_emp] at hmA'
    exact ⟨mArena, mArena', hmA, hmA'⟩
  have hPin4Meta := sfKissatNonInd_pin4_arenaExtFrame_disjoint_outErr sfuWitRt 0#64 0x300200#64
    sfuWitEnvP 0#64 0x300100#64 0x300400#64 4096#64 100000#64 HooksW emp
  have hOc3 := (kissatPrefixOc_live_nonInd (idx := 3) rfl (fun _ _ _ _ h => by cases h)).1
  have hOc7 := (kissatPrefixOc_live_nonInd (idx := 7) rfl (fun _ _ _ _ h => by cases h)).1
  have hOc8 := (kissatPrefixOc_live_nonInd (idx := 8) rfl (fun _ _ _ _ h => by cases h)).1
  have hOc9 := (kissatPrefixOc_live_nonInd (idx := 9) rfl (fun _ _ _ _ h => by cases h)).1
  refine ⟨⟨fun idx decl hAt hNotInd => ?_, ⟨hOc3, hOc7, hOc8, hOc9⟩⟩,
    ⟨⟨budC, oc, pSort0, pSort1, H0, m0_mv, m0_nb, hHooksNe, rfl, rfl, hCbMv, hCbNb,
      hm0_mv, hm0_nb, hExecMv, hExecNb⟩, hBv20, hBvMod⟩,
    ⟨hInj, hAll, hAllCb, hPsiM, sfCbOnlyRo_conforms Ψmv witBridgeRo⟩,
    ⟨hArena, hPin4Meta.2.1, hPin4Meta.2.2⟩⟩
  have h1 := sfKissatNonInd_pin1_meta_all4 hAt hNotInd
  exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1 (witKissatCfgModeV idx) Ψwit,
    show sfuWitHooks ≠ 0#64 from by decide,
    sfKissatNonInd_pin2_modeVAccelPinned_all4 hAt hNotInd (witKissatCfgModeV idx)⟩

end

/-! ## Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let nm := ``nv_kissat_nonInd_pinned_sound_zero_hyp
  let some info := (← Lean.getEnv).find? nm
    | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 witBridgeRo_callbackCodeAddrInj
#assert_std3 witKissatCfgModeV
#assert_std3 nv_kissat_nonInd_pinned_sound_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundWitness
