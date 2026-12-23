/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeDispatch
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis (`isForall = false`) V2 Accel & TC Adapters Witness
(`SingleFile/UnivV2AccelTcSafeWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) concrete finite-`Mem 64`
non-vacuity certification for `SF-E6-V2AccelTcSafe`:

1. **Concrete `Mem 64` Inhabiting BOTH `SfV2AdPreInv` AND `SfV2AccelExtInv`:**
   - Real 4-object `MultiHeapInv` + `LkTwoZoneExtInv` heap (`pSort` = `Sort 0` with `rc = 3`,
     `pCv`, `pQv`, `pCi` = `QuotInfo .type` for `ModeVBlobDen`) built via real `c0_mheap_add_region`
     and `c0_mheap_malloc` over `sfuWit_modeV_inv` (`lkEnvEmpty`, `SfMemSafeCachesWf`).
   - Concrete disjoint `1280`-byte V2 struct block at `0x60000#64` hosting `lkAccelHooksMem`
     (`hooks = 0x60000#64 ≠ 0#64`, `pAccelCb = 0x80000100#64 ≠ 0#64`), `mvTc.mem`,
     `lkSfHookCfgMem`, `lkSfWpTriggerMem`, `lkSfModeVCtxMem`, `lkSfNativeBinTrigMem`,
     `lkSfNativeBinCtxMem` (`nbCtx = nbTrig + 56#64`), `lkSfV2AccelCtxMem`,
     `SfNativeBinTableMem witV2Ro [bvSolveVerifiedBin]`, `array64 singH [0#64]`,
     `univPinArrayMem` (1-entry pin tuple), `sfCtxMem`, `cell (t := i32) outErr`,
     `lkWhnfCtxMem`, and `lkTcAccelDispatch` cells.
2. **ALL `4` V2 TC Adapters with LIVE `hooks ≠ 0#64` over MR 128 `SfL2BudgetApi`:**
   - Instantiates `lkSfV2AdCheck_budgetApi_rawExt`, `lkSfV2AdEnsureSort_budgetApi_rawExt`,
     `lkSfV2AdIsProp_budgetApi_rawExt`, and `lkSfV2AdIsDefEq_budgetApi_rawExt` wired to
     `sfMemSafeAccelReachExtOk_v2Ext_of_cb` (`hooks = 0x60000#64 ≠ 0#64`,
     `pAccelCb = 0x80000100#64 ≠ 0#64`, `Ψ = sfMissCodeSpecEnv`, `outErr ≠ 0#64`, `e = pSort`,
     `lps = 1#64`, `M = 0`, `fl = 128`, `4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 3.5 MiB ≤ 8 MiB`)
     over `sfV2AdTcEnv witV2Ro sfMissCodeSpecEnv (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB)
     (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)`.
3. **ALL `4` V2 TC Adapters in Plain-v2Ext Mode (`hooks = 0#64`):**
   - Directly invokes `lkSfV2Ad4_budgetApi_plain_v2Ext` on concrete `Mem 64` framing
     `SfV2AccelExtInv`.
4. **Real Compiled V2 Callback & Live Dispatch (`UnivV2AccelTcSafeDispatch`):**
   - Invokes `lkSfV2AccelCb_total_safe` on real compiled `lk_sf_v2_accel_cb` (and compiled
     `lk_sf_v2_native_bin_cb`, `lk_sf_v2_native_bin5_cb`, `lk_sf_v2_mode_v_cb`) over concrete
     `SfV2AccelCtxInv` (`e = pSort`, `envP = 0#64` null-env miss path).
   - Invokes `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok` + `lkTcAccelDispatch_v2_reachExtEnv_ok`
     on concrete `Mem 64` (`hooks = 0x60000#64 ≠ 0#64`, `pAccelCb = 0x80000100#64 ≠ 0#64`,
     `envP = 0x60400#64 ≠ 0#64`, `e = pSort` non-app path, `Ψ = sfMissCodeSpecEnv`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.FullCert Core.ProofsTwoZone Core.ProofsCoreAlgName
open Env.Spec hiding lkWhnfCtxMem
open Env.ProofsEnv
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem lkTcInitSpec)
open TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open TypeChecker.EngineWpState (lkTcEnvVerTag SpecMono lkCps)
open TypeChecker.LiveAccelWp (lkTcAccelDispatchSpec)
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Hook.Spec
open Wp (lkSfModeVCtxMem)
open Wp2 (lkSfWpTriggerMem lkSfHookCfgMem lkSfListNilSpec lkSfModeVCbSpec)
open FullWpCanon (EnvXFree foldFnEnv)
open FullWpL3Plain (sfCtxMem)
open NativeBinWpCore
  (NativeBinEntryVal lkSfNativeBinEntryMem lkSfNativeBinTableMem
   lkSfNativeBinTrigMem lkSfNativeBinCtxMem)
open UnivHeapDen (LiveExprIn LkHeapWf LkObjCsSzWf HeapReach)
open UnivDecodeHelpersWp
  (UnivModeVBlob Bag bagAdd bagSingle bagEmpty bagAdd_empty_left
   bagAdd_pos_left bagAdd_pos_right bagSingle_pos)
open UnivDecodeHelpersWp7 (univPinArrayMem univPinEntryMem bagOfOpt bagOfPins)
open UnivDecodeHelpersWp8 (ModeVBlobDen)
open UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag)
open UnivModeVTotalSafeCb
  (lkDecMkNatLitSpec lkDecMkNatLitSpec_mono lkDecMkResOkSpec lkDecMkProdSpec)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv (sfMissCodeSpecEnv SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov SfUnifiedHooksMem sfTcCachesMapRc)
open UnivTcCicUnifiedWp (lkEnvEmpty)
open UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitRtBytes sfuWitStBytes sfuWitTcBytes
   sfuWitEnvBytes sfuWitHooksBytes sfuWitMemModeV sfuWitCfgModeV sfuWit_modeV_inv)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull LkLiveObjAtH lkInDeg LkRcInv LkHeapNoDanglingH LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (SfMemSafeCachesWf MsStep RcReachMs)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeWitnessBase
open UnivMpzBoundLeReach UnivMpzBoundLeTop
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepMemSafeTop UnivTcBudgetStepMemSafeWitness
open UnivModeVRootedCbSafeGate4 NativeBinMulti
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeDispatch
open UnivV2AccelTcSafeNb5Wp (lkSfV2NativeBinCbSpec)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcSafeTop UnivV2AccelTcSafeTopBridgeBase UnivV2AccelTcSafeTopBridge

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeWitness leaked arch imports: {arch.toList}"

/-! ## 1. Concrete V2 Address Layout, `RoState`, `UnivModeVBlob` & Byte Packers -/

private def witV2Hooks   : BitVec 64 := 0x60000#64
private def witV2TcSt    : BitVec 64 := 0x60030#64
private def witV2HkCfg   : BitVec 64 := 0x60108#64
private def witV2MvTrig  : BitVec 64 := 0x60128#64
private def witV2Mctx    : BitVec 64 := 0x60158#64
private def witV2NbTrig  : BitVec 64 := 0x601C0#64
private def witV2NbCtx   : BitVec 64 := 0x601F8#64
private def witV2Actx    : BitVec 64 := 0x60260#64
private def witV2Tbl     : BitVec 64 := 0x60270#64
private def witV2SingH   : BitVec 64 := 0x60298#64
private def witV2Pins    : BitVec 64 := 0x602A0#64
private def witV2CtxRaw  : BitVec 64 := 0x602C0#64
private def witV2OutErr  : BitVec 64 := 0x602E8#64
private def witV2Wctx    : BitVec 64 := 0x602F0#64
private def witV2Tc      : BitVec 64 := 0x60350#64
private def witV2DispSt  : BitVec 64 := 0x603C8#64
private def witV2DispEnv : BitVec 64 := 0x60400#64
private def witV2AccelCb : BitVec 64 := 0x80000100#64
private def witV2ExecPtr : BitVec 64 := 0x800001B0#64
private def witV2BvFnPtr : BitVec 64 := 0x80000200#64

/-- Concrete architecture-free `RoState` pinning `lk_sf_corevm_exec_cb` and
`bv_solve_bytes_buf`. -/
public def witV2Ro : RoState :=
  { addr := fun _ => none
    mem := ∅
    codeAddr := fun
      | "lk_sf_corevm_exec_cb" => some witV2ExecPtr
      | "bv_solve_bytes_buf" => some witV2BvFnPtr
      | _ => none }

private def witV2QuotCi : LkConstInfo :=
  .quotInfo { toConstantVal := { name := .anonymous, levelParams := [], type := .sort .zero }
              kind := .type }

/-- Concrete 1-pin `UnivModeVBlob` (`QuotInfo .type` pin on `.anonymous`) used to inhabit
`ModeVBlobDen` inside `SfV2AccelExtInv` and `SfV2AccelCtxInv`. -/
@[expose] public def witV2MvBlob : UnivModeVBlob :=
  { rslWpName := some .anonymous, evalWpName := some .anonymous,
    resOkHead := none, prodMkHead := none, csWithinHead := none, csHead := none,
    pins := [{ name := .anonymous,
               expected := .quotInfo {
                 toConstantVal := { name := .anonymous, levelParams := [], type := .sort .zero }
                 kind := .type },
               pinKind := 0 }] }

private def witV2SortObj : LkHeapObj :=
  { hdr := { rc := 3#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
    cap := 32 }

private def witV2CvObj (pSort : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 3#8, tag := 0#8 }
    pay := .ctor [1#64, 1#64, pSort] []
    cap := 32 }

private def witV2QvObj (pCv : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 17#16, other := 1#8, tag := 0#8 }
    pay := .ctor [pCv] [0]
    cap := 32 }

private def witV2CiObj (pQv : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 16#16, other := 1#8, tag := 4#8 }
    pay := .ctor [pQv] []
    cap := 32 }

private theorem v2w_at_append_sep {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    {P1 P2 : Mem 64 → Prop} (hl1 : bs1.length = n1) (hl2 : bs2.length = n2)
    (hfit : n1 + n2 ≤ 2 ^ 64) (ha2 : a1 + BitVec.ofNat 64 n1 = a2)
    (h1 : P1 (bs1.At a1)) (h2 : P2 (bs2.At a2)) :
    (P1 ⋆ P2) ((bs1 ++ bs2).At a1) := by
  have hsp := Mem.At_append_sep bs1 bs2 a1 (by rw [hl1, hl2]; exact hfit)
  rw [hl1, ha2] at hsp
  have h0 : (Eq (bs1.At a1) ⋆ Eq (bs2.At a2)) ((bs1 ++ bs2).At a1) := by rw [← hsp]
  exact sep_mono (fun _ hx => hx ▸ h1) (sep_mono_r (fun _ hx => hx ▸ h2) h0)

private theorem v2w_disj_at_range {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (hl1 : bs1.length = n1) (hl2 : bs2.length = n2)
    (h1 : a1.toNat + n1 ≤ a2.toNat) (h2 : a2.toNat + n2 < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
  cases hk : ((bs1.At a1).inter (bs2.At a2))[k]? with
  | none => rfl
  | some _ =>
    have hmem : k ∈ (bs1.At a1).inter (bs2.At a2) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [inter_eq, mem_inter_iff] at hmem
    obtain ⟨i, hi, hk1⟩ := (mem_At_iff bs1 a1 k).mp hmem.1
    obtain ⟨j, hj, hk2⟩ := (mem_At_iff bs2 a2 k).mp hmem.2
    rw [hl1] at hi; rw [hl2] at hj
    have hk1n : k.toNat = a1.toNat + i := by
      rw [hk1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hk2n : k.toNat = a2.toNat + j := by
      rw [hk2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega

private theorem v2w_disj_union_r {m0 m1 m2 : Mem 64}
    (h01 : m0.inter m1 = ∅) (h02 : m0.inter m2 = ∅) : m0.inter (m1.union m2) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
  cases hk : (m0.inter (m1.union m2))[k]? with
  | none => rfl
  | some _ =>
    have hm := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hm
    rcases hm.2 with h1 | h2
    · have hb : k ∈ m0.inter m1 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h1⟩
      rw [h01] at hb; simp at hb
    · have hb : k ∈ m0.inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h2⟩
      rw [h02] at hb; simp at hb

private theorem v2w_disj_symm {m1 m2 : Mem 64} (h : m1.inter m2 = ∅) : m2.inter m1 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
  cases hk : (m2.inter m1)[k]? with
  | none => rfl
  | some _ =>
    have hm := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [inter_eq, mem_inter_iff] at hm
    have hb : k ∈ m1.inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.2, hm.1⟩
    rw [h] at hb; simp at hb

private theorem v2w_region_split {p : BitVec 64} {n1 n2 : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64) (hm : (region p (n1 + n2) ⋆ F) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ F) m := by
  rw [region_split hle] at hm; framecalc using hm

private theorem v2w_region_join {p : BitVec 64} {n1 n2 : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : n1 + n2 ≤ 2 ^ 64)
    (hm : (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ F) m) :
    (region p (n1 + n2) ⋆ F) m := by
  rw [region_split hle]; framecalc using hm

private theorem v2w_i32_pair (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem v2w_hooks_bytes (p cb cbCtx : BitVec 64) :
    ∃ mH : Mem 64, lkAccelHooksMem p cb cbCtx 0#32 1#32 0#64 0#64 0#64 mH ∧ region p 48 mH := by
  let b1 := bytes64 [cb, cbCtx]
  let b2 := bytesOf (t := i32) [0#32, 1#32]
  let b3 := bytes64 [0#64, 0#64, 0#64]
  have h1 : (cell64 p cb ⋆ cell64 (p + 8#64) cbCtx) (b1.At p) := by
    have h := array64_bytes p [cb, cbCtx] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; exact h
  have h2 := v2w_i32_pair (p + 16#64) 0#32 1#32
  have h3 : (cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 0#64 ⋆
      cell64 (p + 40#64) 0#64) (b3.At (p + 24#64)) := by
    have h := array64_bytes (p + 24#64) [0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have s2 := v2w_at_append_sep (n1 := 8) (n2 := 24)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [b3, bytes64_length])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := v2w_at_append_sep (n1 := 16) (n2 := 32)
    (by simp [b1, bytes64_length])
    (by simp [b3, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) rfl h1 s2
  refine ⟨(b1 ++ (b2 ++ b3)).At p, ?_,
    ⟨b1 ++ (b2 ++ b3),
      by simp [b1, b2, b3, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  unfold lkAccelHooksMem; rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl] at s1
  fperm s1

private theorem v2w_ctx_bytes (p st hooks mrd fuel : BitVec 64) :
    ∃ mC : Mem 64, sfCtxMem p st hooks mrd fuel 0#32 0#32 mC ∧ region p 40 mC := by
  let b1 := bytes64 [st, hooks, mrd, fuel]
  let b2 := bytesOf (t := i32) [0#32, 0#32]
  have h1 : (cell64 p st ⋆ cell64 (p + 8#64) hooks ⋆ cell64 (p + 16#64) mrd ⋆
      cell64 (p + 24#64) fuel) (b1.At p) := by
    have h := array64_bytes p [st, hooks, mrd, fuel] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h2 := v2w_i32_pair (p + 32#64) 0#32 0#32
  have s1 := v2w_at_append_sep (n1 := 32) (n2 := 8) (by simp [b1, bytes64_length])
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 h2
  refine ⟨(b1 ++ b2).At p, ?_,
    ⟨b1 ++ b2, by simp [b1, b2, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  unfold sfCtxMem; rw [show p + 32#64 + 4#64 = p + 36#64 by rw [BitVec.add_assoc]; rfl] at s1
  fperm s1

private theorem v2w_wpTrig_bytes (p : BitVec 64) :
    ∃ mT : Mem 64, lkSfWpTriggerMem p 0#32 0#32 0#64 0#64 0#64 0#64 0#64 mT ∧ region p 48 mT := by
  let b1 := bytesOf (t := i32) [0#32, 0#32]
  let b2 := bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]
  have h1 := v2w_i32_pair p 0#32 0#32
  have h2 : (cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆
      cell64 (p + 32#64) 0#64 ⋆ cell64 (p + 40#64) 0#64) (b2.At (p + 8#64)) := by
    have h := array64_bytes (p + 8#64) [0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have s1 := v2w_at_append_sep (n1 := 8) (n2 := 40)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [b2, bytes64_length])
    (by decide) rfl h1 h2
  refine ⟨(b1 ++ b2).At p, ?_,
    ⟨b1 ++ b2, by simp [b1, b2, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  unfold lkSfWpTriggerMem; fperm s1

private theorem v2w_nbTbl1_bytes (tbl : BitVec 64) :
    ∃ mT : Mem 64,
      SfNativeBinTableMem witV2Ro [bvSolveVerifiedBin] tbl mT ∧ region tbl 40 mT := by
  let ent : NativeBinEntryVal :=
    ⟨0#64, 0#64, witV2BvFnPtr, BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap, 0#64⟩
  let ws := [ent.trigPtr, ent.trigLen, ent.fnPtr, ent.maxWork, ent.outLen]
  have h := array64_bytes tbl ws (by simp [ws])
  simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  have hEnt : lkSfNativeBinEntryMem tbl ent ((bytes64 ws).At tbl) := by
    unfold lkSfNativeBinEntryMem; fperm h
  refine ⟨(bytes64 ws).At tbl, ⟨by decide, [(ent, [])], rfl, fun i hi _ => ?_, ?_⟩,
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩
  · have hi0 : i = 0 := by simp at hi; exact hi
    subst hi0; exact ⟨rfl, rfl, rfl, rfl, by simp [ent]⟩
  · have hEmp : (bytes 0#64 [] : Mem 64 → Prop) = emp := by
      unfold bytes; exact (eq_nil_At 0#64).symm
    simp only [List.map, lkSfNativeBinTableMem, SfNativeBinTrigsMem, sep_emp]
    rw [hEmp, sep_emp]; exact hEnt

private theorem v2w_pin1_bytes (p ci : BitVec 64) :
    ∃ mP : Mem 64,
      univPinArrayMem p [(1#64, ci, 0#32, 0#32, 0#64)] mP ∧ region p 32 mP := by
  let b1 := bytes64 [1#64, ci]
  let b2 := bytesOf (t := i32) [0#32, 0#32]
  let b3 := bytes64 [0#64]
  have h1 : (cell64 p 1#64 ⋆ cell64 (p + 8#64) ci) (b1.At p) := by
    have h := array64_bytes p [1#64, ci] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; exact h
  have h2 := v2w_i32_pair (p + 16#64) 0#32 0#32
  have h3 : cell64 (p + 24#64) 0#64 (b3.At (p + 24#64)) := by
    have h := array64_bytes (p + 24#64) [0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; exact h
  have s2 := v2w_at_append_sep (n1 := 8) (n2 := 8)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [b3, bytes64_length])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := v2w_at_append_sep (n1 := 16) (n2 := 16) (by simp [b1, bytes64_length])
    (by simp [b3, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 s2
  refine ⟨(b1 ++ (b2 ++ b3)).At p, ?_,
    ⟨b1 ++ (b2 ++ b3),
      by simp [b1, b2, b3, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  simp only [univPinArrayMem, univPinEntryMem, sep_emp]
  rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl] at s1; fperm s1

private theorem v2w_whnfCtx_bytes (p envP : BitVec 64) :
    ∃ mW : Mem 64,
      TypeChecker.LiveAccelWp.lkWhnfCtxMem p envP 0#64 0#64 0#64 0#64 0#64 0#64 128#64
        0#32 0#32 1#32 1#32 envP 0#64 mW ∧ region p 96 mW := by
  let b1 := bytes64 [envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 128#64]
  let b2 := bytesOf (t := i32) [0#32, 0#32, 1#32, 1#32]
  let b3 := bytes64 [envP, 0#64]
  have h1 : (cell64 p envP ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 0#64 ⋆ cell64 (p + 40#64) 0#64 ⋆
      cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 128#64) (b1.At p) := by
    have h := array64_bytes p [envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 128#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h2 : (cell (t := i32) (p + 64#64) 0#32 ⋆ cell (t := i32) (p + 68#64) 0#32 ⋆
      cell (t := i32) (p + 72#64) 1#32 ⋆ cell (t := i32) (p + 76#64) 1#32)
      (b2.At (p + 64#64)) := by
    have h := array_bytes (t := i32) (p + 64#64) [0#32, 0#32, 1#32, 1#32]
      (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_cons, array_cons, array_cons, array_nil, sep_emp] at h
    simp only [BitVec.add_assoc] at h; fperm h
  have h3 : (cell64 (p + 80#64) envP ⋆ cell64 (p + 88#64) 0#64) (b3.At (p + 80#64)) := by
    have h := array64_bytes (p + 80#64) [envP, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have s2 := v2w_at_append_sep (n1 := 16) (n2 := 16)
    (by simp [b2, bytesOf_length, Ty.bytes, Ty.size]) (by simp [b3, bytes64_length])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := v2w_at_append_sep (n1 := 64) (n2 := 32) (by simp [b1, bytes64_length])
    (by simp [b2, b3, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 s2
  refine ⟨(b1 ++ (b2 ++ b3)).At p, ?_,
    ⟨b1 ++ (b2 ++ b3),
      by simp [b1, b2, b3, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm s1

private theorem v2w_dispTc_bytes (tc stPtr fuel0 hooks : BitVec 64) :
    ∃ mT : Mem 64,
      (cell64 tc stPtr ⋆ cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 (tc + 104#64) hooks ⋆ region (tc + 8#64) 56 ⋆ region (tc + 112#64) 8) mT ∧
      region tc 120 mT := by
  let b1 := bytes64 [stPtr]
  let b2 := List.replicate 56 (0 : UInt8)
  let b3 := bytes64 [fuel0]
  let b4 := bytesOf (t := i32) [0#32, 0#32]
  let b5 := bytes64 [0#64, 0#64, 0#64, hooks]
  let b6 := List.replicate 8 (0 : UInt8)
  have h1 : cell64 tc stPtr (b1.At tc) := by
    have h := array64_bytes tc [stPtr] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; exact h
  have h2 : region (tc + 8#64) 56 (b2.At (tc + 8#64)) := ⟨b2, List.length_replicate, rfl⟩
  have h3 : cell64 (tc + 64#64) fuel0 (b3.At (tc + 64#64)) := by
    have h := array64_bytes (tc + 64#64) [fuel0] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; exact h
  have h4 := v2w_i32_pair (tc + 72#64) 0#32 0#32
  have h5 : (cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆ cell64 (tc + 96#64) 0#64 ⋆
      cell64 (tc + 104#64) hooks) (b5.At (tc + 80#64)) := by
    have h := array64_bytes (tc + 80#64) [0#64, 0#64, 0#64, hooks] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h6 : region (tc + 112#64) 8 (b6.At (tc + 112#64)) := ⟨b6, List.length_replicate, rfl⟩
  have s5 := v2w_at_append_sep (n1 := 32) (n2 := 8) (by simp [b5, bytes64_length])
    List.length_replicate (by decide) (by rw [BitVec.add_assoc]; rfl) h5 h6
  have s4 := v2w_at_append_sep (n1 := 8) (n2 := 40)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [b5, bytes64_length])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h4 s5
  have s3 := v2w_at_append_sep (n1 := 8) (n2 := 48) (by simp [b3, bytes64_length])
    (by simp [b5, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h3 s4
  have s2 := v2w_at_append_sep (n1 := 56) (n2 := 56) List.length_replicate
    (by simp [b3, b5, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h2 s3
  have s1 := v2w_at_append_sep (n1 := 8) (n2 := 112) (by simp [b1, bytes64_length])
    (by simp [b3, b5, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) rfl h1 s2
  refine ⟨(b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ b6))))).At tc, ?_,
    ⟨b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ b6)))),
     by simp [b1, b2, b3, b4, b5, b6, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  unfold lkKernelDiagMem
  rw [show tc + 72#64 + 4#64 = tc + 76#64 by rw [BitVec.add_assoc]; rfl] at s1 ⊢
  rw [show tc + 72#64 + 8#64 = tc + 80#64 by rw [BitVec.add_assoc]; rfl,
      show tc + 72#64 + 16#64 = tc + 88#64 by rw [BitVec.add_assoc]; rfl,
      show tc + 72#64 + 24#64 = tc + 96#64 by rw [BitVec.add_assoc]; rfl]
  fperm s1

private theorem v2w_eq_use {m0 : Mem 64} {P F : Mem 64 → Prop} {m : Mem 64}
    (hP : P m0) (h : (Eq m0 ⋆ F) m) : (P ⋆ F) m :=
  sep_mono (fun _ he => he ▸ hP) h

private theorem v2w_ext_block (st : DecodeSt) (pSort pCi : BitVec 64)
    (hSort0 : pSort ≠ 0#64) (hCi0 : pCi ≠ 0#64)
    (hSortD : lkDecodeModel.den st pSort (.expr (.sort .zero)))
    (hCiD : lkDecodeModel.denCinfo st pCi witV2QuotCi) :
    let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
    let td := LkDecodeTcStateData.init 1#64 0#64
    let v2Ext := SfV2AccelExtInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Hooks witV2AccelCb
      witV2Actx witV2TcSt witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64
      witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
      [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp
    ∃ mExt mCtxLive mCtxPlain mOutErr mWctx mDisp : Mem 64,
      region witV2Hooks 704 mExt ∧
      v2Ext st.1 (bagAdd td.bag rest) AllocMap.empty mExt ∧
      (∃ mH mC, mExt = mH.union mC ∧ mH.inter mC = ∅ ∧
        lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 0#64 0#64 0#64 mH ∧
        SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
          witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
          1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
          [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
          st td.bag mC) ∧
      region witV2CtxRaw 40 mCtxLive ∧
      sfCtxMem witV2CtxRaw sfuWitSt witV2Hooks 16#64 128#64 0#32 0#32 mCtxLive ∧
      region witV2CtxRaw 40 mCtxPlain ∧
      sfCtxMem witV2CtxRaw sfuWitSt 0#64 16#64 128#64 0#32 0#32 mCtxPlain ∧
      region witV2OutErr 4 mOutErr ∧ cell (t := i32) witV2OutErr 0#32 mOutErr ∧
      region witV2Wctx 96 mWctx ∧
      TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 128#64
        0#32 0#32 1#32 1#32 0#64 0#64 mWctx ∧
      region witV2Tc 240 mDisp ∧
      (cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
       cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
       lkKernelDiagMem (witV2Tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 (witV2Tc + 104#64) witV2Hooks ⋆ LkDecodeEnvData.empty.mem st witV2DispEnv ⋆
       region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
       cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32) mDisp := by
  let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
  let td := LkDecodeTcStateData.init 1#64 0#64
  have hBlob : ModeVBlobDen lkDecodeModel st 1#64 1#64 0#64 0#64 0#64 0#64
      [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob := by
    refine ⟨⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, fun i hi _ => ?_⟩
    cases i with
    | zero => exact ⟨by simp, hCi0, rfl, rfl, ⟨by simp, rfl⟩, hCiD, rfl⟩
    | succ _ => simp at hi
  have hRoots : SfV2RootsIn 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort
      [(1#64, pCi, 0#32, 0#32, 0#64)] [0#64] rest := by
    refine ⟨fun q hq => ?_,
      bagAdd_pos_left (bagSingle_pos _), bagAdd_pos_left (bagSingle_pos _),
      bagAdd_pos_left (bagSingle_pos _), fun sh hmem hne => by simp at hmem; exact absurd hmem hne⟩
    unfold sfModeVRootsBag bagOfPins bagOfOpt at hq
    simp only [List.map, ↓reduceIte, bagAdd_empty_left] at hq
    by_cases hq1 : q = 1#64
    · subst hq1; exact bagAdd_pos_right (bagAdd_pos_right (bagSingle_pos _))
    · by_cases hqc : q = pCi
      · subst hqc; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
      · exfalso; dsimp only [bagAdd] at hq
        simp [bagOfPins, bagSingle, bagEmpty, hCi0, hq1, hqc] at hq
  have hMvInv : UnivSafeAddIndGlueBase.sfSafeMvTcInv st witV2TcSt 0#64 td :=
    ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩, fun _ => rfl,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
     UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty st,
     UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty st,
     UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty st⟩
  have hR0 : region witV2Hooks 704 ((List.replicate 704 0).At witV2Hooks) :=
    ⟨List.replicate 704 0, List.length_replicate, rfl⟩
  have hSp : (region witV2Hooks 48 ⋆ region witV2TcSt 216 ⋆ region witV2HkCfg 32 ⋆
      region witV2MvTrig 48 ⋆ region witV2Mctx 104 ⋆ region witV2NbTrig 56 ⋆
      region witV2NbCtx 104 ⋆ region witV2Actx 16 ⋆ region witV2Tbl 40 ⋆
      region witV2SingH 8 ⋆ region witV2Pins 32) ((List.replicate 704 0).At witV2Hooks) := by
    have a0 : (region witV2Hooks 704 ⋆ emp) ((List.replicate 704 0).At witV2Hooks) := by
      rwa [sep_emp]
    have a1 := v2w_region_split (n1 := 48) (n2 := 656) (by decide) a0
    have a2 := v2w_region_split (n1 := 216) (n2 := 440) (by decide) (by fperm a1)
    have a3 := v2w_region_split (n1 := 32) (n2 := 408) (by decide) (by fperm a2)
    have a4 := v2w_region_split (n1 := 48) (n2 := 360) (by decide) (by fperm a3)
    have a5 := v2w_region_split (n1 := 104) (n2 := 256) (by decide) (by fperm a4)
    have a6 := v2w_region_split (n1 := 56) (n2 := 200) (by decide) (by fperm a5)
    have a7 := v2w_region_split (n1 := 104) (n2 := 96) (by decide) (by fperm a6)
    have a8 := v2w_region_split (n1 := 16) (n2 := 80) (by decide) (by fperm a7)
    have a9 := v2w_region_split (n1 := 40) (n2 := 40) (by decide) (by fperm a8)
    have a10 := v2w_region_split (p := witV2SingH) (n1 := 8) (n2 := 32) (by decide) (by fperm a9)
    have a10' : ((region witV2Hooks 48 ⋆ region witV2TcSt 216 ⋆ region witV2HkCfg 32 ⋆
        region witV2MvTrig 48 ⋆ region witV2Mctx 104 ⋆ region witV2NbTrig 56 ⋆
        region witV2NbCtx 104 ⋆ region witV2Actx 16 ⋆ region witV2Tbl 40 ⋆
        region witV2SingH 8 ⋆ region witV2Pins 32) ⋆ emp) ((List.replicate 704 0).At witV2Hooks) :=
      by fperm a10
    rwa [sep_emp] at a10'
  obtain ⟨mHk, hHkM, hHkR⟩ := v2w_hooks_bytes witV2Hooks witV2AccelCb witV2Actx
  obtain ⟨mTc, hTcM, hTcR⟩ := tcInit_mem_bytes_w st witV2TcSt sfuWitRt 0#64 1#64 0#64
  have hHkCfgM : lkSfHookCfgMem witV2HkCfg 1#64 1#64 witV2Pins 1#64
      ((bytes64 [1#64, 1#64, witV2Pins, 1#64]).At witV2HkCfg) := by
    have h := array64_bytes witV2HkCfg [1#64, 1#64, witV2Pins, 1#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkSfHookCfgMem; fperm h
  obtain ⟨mMvTr, hMvTrM, hMvTrR⟩ := v2w_wpTrig_bytes witV2MvTrig
  have hMctxM : lkSfModeVCtxMem witV2Mctx witV2TcSt witV2HkCfg witV2MvTrig 0#64 0#64 0#64 0#64
      witV2ExecPtr 0#64 0#64 0#64 0#64 0#64
      ((bytes64 [witV2TcSt, witV2HkCfg, witV2MvTrig, 0#64, 0#64, 0#64, 0#64, witV2ExecPtr,
        0#64, 0#64, 0#64, 0#64, 0#64]).At witV2Mctx) := by
    have h := array64_bytes witV2Mctx
      [witV2TcSt, witV2HkCfg, witV2MvTrig, 0#64, 0#64, 0#64, 0#64, witV2ExecPtr,
       0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkSfModeVCtxMem; fperm h
  have hNbTrM : lkSfNativeBinTrigMem witV2NbTrig 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At witV2NbTrig) := by
    have h := array64_bytes witV2NbTrig [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkSfNativeBinTrigMem; fperm h
  have hNbCtxM : lkSfNativeBinCtxMem witV2NbCtx witV2TcSt witV2Pins 1#64 witV2Tbl
      (BitVec.ofNat 64 [bvSolveVerifiedBin].length) witV2NbTrig witV2SingH pSort pSort pSort
      0#64 0#64 0#64
      ((bytes64 [witV2TcSt, witV2Pins, 1#64, witV2Tbl,
        BitVec.ofNat 64 [bvSolveVerifiedBin].length, witV2NbTrig, witV2SingH,
        pSort, pSort, pSort, 0#64, 0#64, 0#64]).At witV2NbCtx) := by
    have h := array64_bytes witV2NbCtx
      [witV2TcSt, witV2Pins, 1#64, witV2Tbl, BitVec.ofNat 64 [bvSolveVerifiedBin].length,
       witV2NbTrig, witV2SingH, pSort, pSort, pSort, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkSfNativeBinCtxMem; fperm h
  have hActxM : lkSfV2AccelCtxMem witV2Actx witV2Mctx witV2NbCtx
      ((bytes64 [witV2Mctx, witV2NbCtx]).At witV2Actx) := by
    have h := array64_bytes witV2Actx [witV2Mctx, witV2NbCtx] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; unfold lkSfV2AccelCtxMem; exact h
  obtain ⟨mTbl, hTblM, hTblR⟩ := v2w_nbTbl1_bytes witV2Tbl
  have hSingM : array64 witV2SingH [0#64] ((bytes64 [0#64]).At witV2SingH) :=
    array64_bytes witV2SingH [0#64] (by simp)
  obtain ⟨mPin, hPinM, hPinR⟩ := v2w_pin1_bytes witV2Pins pCi
  let mHkCfg := (bytes64 [1#64, 1#64, witV2Pins, 1#64]).At witV2HkCfg
  let mMctx := (bytes64 [witV2TcSt, witV2HkCfg, witV2MvTrig, 0#64, 0#64, 0#64, 0#64, witV2ExecPtr,
    0#64, 0#64, 0#64, 0#64, 0#64]).At witV2Mctx
  let mNbTr := (bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At witV2NbTrig
  let mNbCtx := (bytes64 [witV2TcSt, witV2Pins, 1#64, witV2Tbl,
    BitVec.ofNat 64 [bvSolveVerifiedBin].length, witV2NbTrig, witV2SingH,
    pSort, pSort, pSort, 0#64, 0#64, 0#64]).At witV2NbCtx
  let mActx := (bytes64 [witV2Mctx, witV2NbCtx]).At witV2Actx
  let mSing := (bytes64 [0#64]).At witV2SingH
  have hHkCfgR : region witV2HkCfg 32 mHkCfg := ⟨_, by simp [bytes64_length], rfl⟩
  have hMctxR : region witV2Mctx 104 mMctx := ⟨_, by simp [bytes64_length], rfl⟩
  have hNbTrR : region witV2NbTrig 56 mNbTr := ⟨_, by simp [bytes64_length], rfl⟩
  have hNbCtxR : region witV2NbCtx 104 mNbCtx := ⟨_, by simp [bytes64_length], rfl⟩
  have hActxR : region witV2Actx 16 mActx := ⟨_, by simp [bytes64_length], rfl⟩
  have hSingR : region witV2SingH 8 mSing := ⟨_, by simp [bytes64_length], rfl⟩
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hSp) mHk (rfl : Eq mHk mHk) hHkR
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mTc (rfl : Eq mTc mTc) hTcR
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2) mHkCfg (rfl : Eq mHkCfg mHkCfg) hHkCfgR
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mMvTr (rfl : Eq mMvTr mMvTr) hMvTrR
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mMctx (rfl : Eq mMctx mMctx) hMctxR
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5) mNbTr (rfl : Eq mNbTr mNbTr) hNbTrR
  obtain ⟨m7, hm7⟩ := region_replace_w (by fperm hm6) mNbCtx (rfl : Eq mNbCtx mNbCtx) hNbCtxR
  obtain ⟨m8, hm8⟩ := region_replace_w (by fperm hm7) mActx (rfl : Eq mActx mActx) hActxR
  obtain ⟨m9, hm9⟩ := region_replace_w (by fperm hm8) mTbl (rfl : Eq mTbl mTbl) hTblR
  obtain ⟨m10, hm10⟩ := region_replace_w (by fperm hm9) mSing (rfl : Eq mSing mSing) hSingR
  obtain ⟨mExt, hmExt⟩ := region_replace_w (by fperm hm10) mPin (rfl : Eq mPin mPin) hPinR
  have hExtReg : region witV2Hooks 704 mExt := by
    have hr : (region witV2Hooks 48 ⋆ region witV2TcSt 216 ⋆ region witV2HkCfg 32 ⋆
        region witV2MvTrig 48 ⋆ region witV2Mctx 104 ⋆ region witV2NbTrig 56 ⋆
        region witV2NbCtx 104 ⋆ region witV2Actx 16 ⋆ region witV2Tbl 40 ⋆
        region witV2SingH 8 ⋆ region witV2Pins 32) mExt := by
      have s1 := v2w_eq_use hHkR (by fperm hmExt)
      have s2 := v2w_eq_use hTcR (by fperm s1)
      have s3 := v2w_eq_use hHkCfgR (by fperm s2)
      have s4 := v2w_eq_use hMvTrR (by fperm s3)
      have s5 := v2w_eq_use hMctxR (by fperm s4)
      have s6 := v2w_eq_use hNbTrR (by fperm s5)
      have s7 := v2w_eq_use hNbCtxR (by fperm s6)
      have s8 := v2w_eq_use hActxR (by fperm s7)
      have s9 := v2w_eq_use hTblR (by fperm s8)
      have s10 := v2w_eq_use hSingR (by fperm s9)
      have s11 := v2w_eq_use hPinR (by fperm s10)
      fperm s11
    have j1 := v2w_region_join (p := witV2SingH) (n1 := 8) (n2 := 32) (by decide) (by fperm hr)
    have j2 := v2w_region_join (p := witV2Tbl) (n1 := 40) (n2 := 40) (by decide) (by fperm j1)
    have j3 := v2w_region_join (p := witV2Actx) (n1 := 16) (n2 := 80) (by decide) (by fperm j2)
    have j4 := v2w_region_join (p := witV2NbCtx) (n1 := 104) (n2 := 96) (by decide) (by fperm j3)
    have j5 := v2w_region_join (p := witV2NbTrig) (n1 := 56) (n2 := 200) (by decide) (by fperm j4)
    have j6 := v2w_region_join (p := witV2Mctx) (n1 := 104) (n2 := 256) (by decide) (by fperm j5)
    have j7 := v2w_region_join (p := witV2MvTrig) (n1 := 48) (n2 := 360) (by decide) (by fperm j6)
    have j8 := v2w_region_join (p := witV2HkCfg) (n1 := 32) (n2 := 408) (by decide) (by fperm j7)
    have j9 := v2w_region_join (p := witV2TcSt) (n1 := 216) (n2 := 440) (by decide) (by fperm j8)
    rw [region_split (n1 := 48) (n2 := 656) (by decide)]; fperm j9
  have hmExtAll : (lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 0#64 0#64 0#64 ⋆
      td.mem st witV2TcSt sfuWitRt 0#64 0#64 ⋆
      lkSfHookCfgMem witV2HkCfg 1#64 1#64 witV2Pins 1#64 ⋆
      lkSfWpTriggerMem witV2MvTrig 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem witV2Mctx witV2TcSt witV2HkCfg witV2MvTrig 0#64 0#64 0#64 0#64
        witV2ExecPtr 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinTrigMem witV2NbTrig 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem witV2NbCtx witV2TcSt witV2Pins 1#64 witV2Tbl
        (BitVec.ofNat 64 [bvSolveVerifiedBin].length) witV2NbTrig witV2SingH pSort pSort pSort
        0#64 0#64 0#64 ⋆
      lkSfV2AccelCtxMem witV2Actx witV2Mctx witV2NbCtx ⋆
      SfNativeBinTableMem witV2Ro [bvSolveVerifiedBin] witV2Tbl ⋆
      array64 witV2SingH [0#64] ⋆
      univPinArrayMem witV2Pins [(1#64, pCi, 0#32, 0#32, 0#64)]) mExt := by
    have s1 := v2w_eq_use hHkM (by fperm hmExt)
    have s2 := v2w_eq_use hTcM (by fperm s1)
    have s3 := v2w_eq_use hHkCfgM (by fperm s2)
    have s4 := v2w_eq_use hMvTrM (by fperm s3)
    have s5 := v2w_eq_use hMctxM (by fperm s4)
    have s6 := v2w_eq_use hNbTrM (by fperm s5)
    have s7 := v2w_eq_use hNbCtxM (by fperm s6)
    have s8 := v2w_eq_use hActxM (by fperm s7)
    have s9 := v2w_eq_use hTblM (by fperm s8)
    have s10 := v2w_eq_use hSingM (by fperm s9)
    have s11 := v2w_eq_use hPinM (by fperm s10)
    fperm s11
  have hAext0 : allocMapUnion (sfV2DecodeTcBufLive td) AllocMap.empty = AllocMap.empty := by
    funext q; simp [sfV2DecodeTcBufLive, sfV2DecodeMapBufLive, sfV2DecodePsetBufLive,
      td, LkDecodeTcStateData.init, LkDecodeExprMapData.empty, LkDecodeExprPsetData.empty,
      allocMapUnion, AllocMap.empty]
  have hv2Ext : SfV2AccelExtInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Hooks witV2AccelCb
      witV2Actx witV2TcSt witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64
      witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
      [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp
      st.1 (bagAdd td.bag rest) AllocMap.empty mExt := by
    refine ⟨fun _ _ h => by simp [AllocMap.empty] at h,
      st.2, td.bag, 0#64, 0#64, 0#64, td, 0#64, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      rfl, hAext0.symm, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, rfl, by decide, by decide, by decide, by decide,
      rfl, hSort0, hSort0, hSort0, by decide, hBlob,
      ⟨.sort .zero, hSortD, rfl⟩, ⟨.sort .zero, hSortD⟩, ⟨.sort .zero, hSortD⟩,
      fun sh hmem hne => by simp at hmem; exact absurd hmem hne, hRoots, hMvInv, ?_⟩
    rw [sep_emp]; exact hmExtAll
  obtain ⟨mH, mC, huHC, hdHC, hmH, hmC0⟩ := sep_iff.mp (by fperm hmExtAll :
    (lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 0#64 0#64 0#64 ⋆
      (td.mem st witV2TcSt sfuWitRt 0#64 0#64 ⋆ lkSfHookCfgMem witV2HkCfg 1#64 1#64 witV2Pins 1#64 ⋆
       lkSfWpTriggerMem witV2MvTrig 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfModeVCtxMem witV2Mctx witV2TcSt witV2HkCfg witV2MvTrig 0#64 0#64 0#64 0#64 witV2ExecPtr
         0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfNativeBinTrigMem witV2NbTrig 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfNativeBinCtxMem witV2NbCtx witV2TcSt witV2Pins 1#64 witV2Tbl
         (BitVec.ofNat 64 [bvSolveVerifiedBin].length) witV2NbTrig witV2SingH pSort pSort pSort
         0#64 0#64 0#64 ⋆
       lkSfV2AccelCtxMem witV2Actx witV2Mctx witV2NbCtx ⋆
       SfNativeBinTableMem witV2Ro [bvSolveVerifiedBin] witV2Tbl ⋆
       array64 witV2SingH [0#64] ⋆
       univPinArrayMem witV2Pins [(1#64, pCi, 0#32, 0#32, 0#64)])) mExt)
  have hCtxInv : SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt
      witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
      1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
      [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
      st td.bag mC :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, rfl, by decide, by decide, by decide, by decide, rfl,
     hSort0, hSort0, hSort0, by decide, hBlob,
     ⟨.sort .zero, hSortD, rfl⟩, ⟨.sort .zero, hSortD⟩, ⟨.sort .zero, hSortD⟩,
     fun sh hmem hne => by simp at hmem; exact absurd hmem hne,
     sfV2RootsIn_mono hRoots (fun _ h => bagAdd_pos_left h),
     td, 0#64, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, rfl, hMvInv, hmC0⟩
  obtain ⟨mCtxL, hCtxLM, hCtxLR⟩ := v2w_ctx_bytes witV2CtxRaw sfuWitSt witV2Hooks 16#64 128#64
  obtain ⟨mCtxP, hCtxPM, hCtxPR⟩ := v2w_ctx_bytes witV2CtxRaw sfuWitSt 0#64 16#64 128#64
  have hOutM : cell (t := i32) witV2OutErr 0#32 ((bytesOf (t := i32) [0#32]).At witV2OutErr) := by
    have h := array_bytes (t := i32) witV2OutErr [0#32] (by simp [Ty.bytes, Ty.size])
    rw [array_cons, array_nil, sep_emp] at h; exact h
  have hOutR : region witV2OutErr 4 ((bytesOf (t := i32) [0#32]).At witV2OutErr) :=
    ⟨_, by simp [bytesOf_length, Ty.bytes, Ty.size], rfl⟩
  obtain ⟨mWctx, hWctxM, hWctxR⟩ := v2w_whnfCtx_bytes witV2Wctx 0#64
  obtain ⟨mDTc, hDTcM, hDTcR⟩ := v2w_dispTc_bytes witV2Tc witV2DispSt 128#64 witV2Hooks
  have hDStM : (cell64 witV2DispSt sfuWitRt ⋆ cell64 (witV2DispSt + 8#64) 0#64 ⋆
      cell64 (witV2DispSt + 16#64) witV2DispEnv)
      ((bytes64 [sfuWitRt, 0#64, witV2DispEnv]).At witV2DispSt) := by
    have h := array64_bytes witV2DispSt [sfuWitRt, 0#64, witV2DispEnv] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  obtain ⟨mDEnv, hDEnvM, hDEnvR⟩ :=
    envStruct_mem_bytes_w witV2DispEnv 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64
  have hDEnvEmp : LkDecodeEnvData.empty.mem st witV2DispEnv mDEnv := by
    unfold LkDecodeEnvData.mem LkDecodeEnvData.empty; simp only [↓reduceIte, true_and]; exact hDEnvM
  have hDisp0 : (region witV2Tc 120 ⋆ region witV2DispSt 24 ⋆ region (witV2DispSt + 24#64) 32 ⋆
      region witV2DispEnv 64) ((List.replicate 240 0).At witV2Tc) := by
    have a0 : (region witV2Tc 240 ⋆ emp) ((List.replicate 240 0).At witV2Tc) := by
      rw [sep_emp]; exact ⟨List.replicate 240 0, List.length_replicate, rfl⟩
    have a1 := v2w_region_split (n1 := 120) (n2 := 120) (by decide) a0
    have a2 := v2w_region_split (p := witV2DispSt) (n1 := 24) (n2 := 96) (by decide) (by fperm a1)
    have a3 := v2w_region_split (p := witV2DispSt + 24#64) (n1 := 32) (n2 := 64) (by decide)
      (by fperm a2)
    have a3' : ((region witV2Tc 120 ⋆ region witV2DispSt 24 ⋆ region (witV2DispSt + 24#64) 32 ⋆
        region witV2DispEnv 64) ⋆ emp) ((List.replicate 240 0).At witV2Tc) := by fperm a3
    rwa [sep_emp] at a3'
  let mDSt := (bytes64 [sfuWitRt, 0#64, witV2DispEnv]).At witV2DispSt
  have hDStR : region witV2DispSt 24 mDSt := ⟨_, by simp [bytes64_length], rfl⟩
  obtain ⟨md1, hmd1⟩ := region_replace_w (by fperm hDisp0) mDTc (rfl : Eq mDTc mDTc) hDTcR
  obtain ⟨md2, hmd2⟩ := region_replace_w (by fperm hmd1) mDSt (rfl : Eq mDSt mDSt) hDStR
  obtain ⟨mDisp, hmDisp⟩ := region_replace_w (by fperm hmd2) mDEnv (rfl : Eq mDEnv mDEnv) hDEnvR
  have hDispReg : region witV2Tc 240 mDisp := by
    have s1 := v2w_eq_use hDTcR (by fperm hmDisp)
    have s2 := v2w_eq_use hDStR (by fperm s1)
    have s3 := v2w_eq_use hDEnvR (by fperm s2)
    have j1 := v2w_region_join (p := witV2DispSt + 24#64) (n1 := 32) (n2 := 64) (by decide)
      (by fperm s3)
    have j2 := v2w_region_join (p := witV2DispSt) (n1 := 24) (n2 := 96) (by decide) (by fperm j1)
    rw [region_split (n1 := 120) (n2 := 120) (by decide)]; fperm j2
  have hDispAll : (cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
      cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
      lkKernelDiagMem (witV2Tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (witV2Tc + 104#64) witV2Hooks ⋆ LkDecodeEnvData.empty.mem st witV2DispEnv ⋆
      region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
      cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32) mDisp := by
    have s1 := v2w_eq_use hDTcM (by fperm hmDisp)
    have s2 := v2w_eq_use hDStM (by fperm s1)
    have s3 := v2w_eq_use hDEnvEmp (by fperm s2)
    fperm s3
  exact ⟨mExt, mCtxL, mCtxP, _, mWctx, mDisp, hExtReg, hv2Ext,
    ⟨mH, mC, huHC.symm, hdHC, hmH, hCtxInv⟩,
    hCtxLR, hCtxLM, hCtxPR, hCtxPM, hOutR, hOutM, hWctxR, hWctxM, hDispReg, hDispAll⟩

/-! ## 2. Concrete 4-Object `MultiHeapInv` + `SfV2AdPreInv` + `SfV2AccelExtInv` Builder -/

private theorem v2w_mheap_run {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem v2w_mheap_add_alloc {regs : List RegionEntry} {live : AllocMap}
    {base sz : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m)
    (hlen : regs.length < mheapMaxRegions) (_hsz0 : sz ≠ 0#64)
    (hCapGe : initPad base + heapBytes + pageStride ≤ 33500) (hsz2k : sz.toNat ≤ 2048)
    (hDisj : ∀ r ∈ regs, DisjointInterval base 33500 r.base r.cap)
    (hfit : base.toNat + 33500 < 2 ^ 64) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom (regs ++ [RegionEntry.mk (base + BitVec.ofNat 64 (initPad base))
        base 33500 AllocMap.empty]) regs' ∧
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
        region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  have hMemAdd : c0_mheap_add_region ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  have hMemMal : c0_mheap_malloc ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := v2w_mheap_run hMemAdd
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap]; exact hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap] at h3; omega
          · rw [hcap] at h4; omega
          · rw [hcap] at hnd; exact hnd (hDisj r hr)
        · rw [hcap] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, regs', hGeom, hp0, hpal, hnone, hm2⟩ := v2w_mheap_run hMemMal
    (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
      (fun (p, ()) m2 => ∃ regs',
        SameRegionsGeom (regs ++ [rNew]) regs' ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
        (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
          region p (allocCap sz.toNat) ⋆ F) m2) _
      ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
        rcases hres with ⟨_, hoom, _⟩ |
            ⟨regs', cap', hGeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
        · exact False.elim (not_mayOom_small_empty hsz2k (hoom rNew (by simp)))
        · rw [hcapAc] at hm2; exact ⟨regs', hGeom, hp0, hpal, hnone, hm2⟩⟩)
  exact ⟨p, regs', m2, hGeom, hp0, hpal, hnone, hm2⟩

private theorem v2w_align16_ns {p : BitVec 64} (hal : p.toNat % 16 = 0) :
    isTaggedScalar p = false ∧ p ≠ 1#64 := by
  have hns : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  exact ⟨hns, fun h => by subst h; exact absurd hns (by decide)⟩

private theorem v2w_envLift (H : LkHeapMap) :
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty =
    lkEnvLiveMemVerCov H (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty := by
  funext m'; apply propext; constructor <;>
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13, h14, h15, h16⟩, hv, hp⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13,
      fun ent hmem hst => by
        obtain ⟨_, _, _, _, _, _, hf⟩ := h14 ent hmem hst; simp [LkEnv.find?, lkEnvEmpty] at hf,
      fun _ _ hf => by simp [LkEnv.find?, lkEnvEmpty] at hf, h16⟩, hv, hp⟩

private theorem v2w_csSafe {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (hcsWf : UnivTcCicUnifiedWpBase.SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt
      LkHeapMap.empty R_pin cs) (hBuf0 : ∀ q, cs.bufLive q = none) :
    SfMemSafeCachesWf H R_pin cs := by
  rcases hcsWf with ⟨w1, s1, m1, w2, s2, m2, w3, s3, m3, w4, s4, m4, w5, s5, m5,
    w6, s6, m6, _, w7, s7, m7, _⟩
  have hNoEmpty : ∀ {p e}, LiveExprIn LkHeapMap.empty p e → False := fun he => by
    have ⟨_, _, o, ho⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
    simp [LkHeapMap.empty] at ho
  refine ⟨w1, s1, fun e he hst => let ⟨_, _, hk, _, _⟩ := m1 e he hst; False.elim (hNoEmpty hk),
    w2, s2, fun e he hst => let ⟨_, _, hk, _, _⟩ := m2 e he hst; False.elim (hNoEmpty hk),
    w3, s3, fun e he hst => let ⟨_, _, hk, _, _⟩ := m3 e he hst; False.elim (hNoEmpty hk),
    w4, s4, fun e he hst => let ⟨_, _, hk, _, _⟩ := m4 e he hst; False.elim (hNoEmpty hk),
    w5, s5, fun e he hst => let ⟨_, _, hk, _, _⟩ := m5 e he hst; False.elim (hNoEmpty hk),
    w6, s6, fun e he hst => let ⟨_, _, ha, _, _⟩ := m6 e he hst; False.elim (hNoEmpty ha),
    fun e he hst => let ⟨_, _, ha, _, _⟩ := m6 e he hst; False.elim (hNoEmpty ha),
    w7, s7, fun e he hst => let ⟨⟨_, ha⟩, _⟩ := m7 e he hst; False.elim (hNoEmpty ha),
    fun e he hst => let ⟨⟨_, ha⟩, _⟩ := m7 e he hst; False.elim (hNoEmpty ha),
    UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_of_bufLive_empty hBuf0 w6 w7⟩

private theorem v2w_sfuWitMemModeV_cells :
    (cell64 sfuWitRt 0#64 ⋆ fun _ => True) sfuWitMemModeV ∧
    (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ fun _ => True) sfuWitMemModeV := by
  have hLenRt : sfuWitRtBytes.length = 1600 := by
    simp [sfuWitRtBytes, bytes64_length, mheapMaxRegions]
  have hLenSt : sfuWitStBytes.length = 216 := by simp [sfuWitStBytes, bytes64_length]
  have hLenTc : (sfuWitTcBytes sfuWitHooks).length = 120 := by
    simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenEnv : sfuWitEnvBytes.length = 64 := by
    simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenHk : sfuWitHooksBytes.length = 48 := by
    simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  let tail := sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hLenTail : tail.length = 448 := by simp [tail, hLenSt, hLenTc, hLenEnv, hLenHk]
  have hModeVEq : sfuWitMemModeV = (sfuWitRtBytes ++ tail).At sfuWitRt := by
    simp [sfuWitMemModeV, tail, List.append_assoc]
  rw [hModeVEq]
  constructor
  · have hEq : sfuWitRtBytes ++ tail =
        bytes64 [0#64] ++ (bytes64 [0#64] ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++ tail) := by
      simp [sfuWitRtBytes, bytes64, List.append_assoc]
    rw [hEq]
    have hc : cell64 sfuWitRt 0#64 ((bytes64 [0#64]).At sfuWitRt) := by
      have h := array64_bytes sfuWitRt [0#64] (by simp)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    exact v2w_at_append_sep (n1 := 8) (n2 := 2040) (by simp [bytes64_length])
      (by simp [bytes64_length, mheapMaxRegions, hLenTail]) (by decide) rfl hc trivial
  · let pfx := bytes64 [0#64, 0#64] ++
      bytes64 (List.replicate mheapMaxRegions 0#64) ++
      bytes64 (List.replicate mheapMaxRegions 0#64) ++
      bytes64 (List.replicate mheapMaxRegions 0#64) ++
      bytes64 [0#64, 0#64]
    let sfx := bytes64 [0#64, 0#64, 0#64] ++ tail
    have hEq : sfuWitRtBytes ++ tail = pfx ++ (bytes64 [0#64] ++ sfx) := by
      simp [sfuWitRtBytes, pfx, sfx, bytes64, List.append_assoc]
    rw [hEq]
    have hc : cell64 (sfuWitRt + 1568#64) 0#64 ((bytes64 [0#64]).At (sfuWitRt + 1568#64)) := by
      have h := array64_bytes (sfuWitRt + 1568#64) [0#64] (by simp)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have hR := v2w_at_append_sep (P2 := fun _ => True) (bs2 := sfx) (a2 := sfuWitRt + 1576#64)
      (n1 := 8) (n2 := 472) (by simp [bytes64_length]) (by simp [sfx, bytes64_length, hLenTail])
      (by decide) (by decide) hc trivial
    have hAll := v2w_at_append_sep (P1 := fun _ => True) (bs1 := pfx) (a1 := sfuWitRt)
      (n1 := 1568) (n2 := 480) (by simp [pfx, bytes64_length, mheapMaxRegions])
      (by simp [sfx, bytes64_length, hLenTail]) (by decide) (by decide) trivial hR
    exact sep_mono_r (fun _ _ => trivial)
      (by fperm hAll : (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ ((fun _ => True) ⋆ fun _ => True)) _)

private theorem v2w_alloc_4regs :
    ∃ (pSort pCv pQv pCi head : BitVec 64) (regs4 : List RegionEntry) (rm : LkRtMeta)
      (dsRest : List (BitVec 64)) (dsCapBytes : Nat) (cs : SfTcCaches)
      (R_pin : BitVec 64 → Nat) (mPers m4 : Mem 64),
      let live4 : AllocMap :=
        (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧ pSort ≠ 1#64 ∧
      pCv ≠ 0#64 ∧ pCv.toNat % 16 = 0 ∧ isTaggedScalar pCv = false ∧ pCv ≠ 1#64 ∧
      pQv ≠ 0#64 ∧ pQv.toNat % 16 = 0 ∧ isTaggedScalar pQv = false ∧ pQv ≠ 1#64 ∧
      pCi ≠ 0#64 ∧ pCi.toNat % 16 = 0 ∧ isTaggedScalar pCi = false ∧ pCi ≠ 1#64 ∧
      pCv ≠ pSort ∧ pQv ≠ pCv ∧ pQv ≠ pSort ∧ pCi ≠ pQv ∧ pCi ≠ pCv ∧ pCi ≠ pSort ∧
      rm.delLen = 0 ∧ rm.delLen ≤ rm.delCap ∧ rm.delCap = 0 ∧
      rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0 ∧
      (∀ p, rcSupp (fun q => (rcUnit head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull (fun _ => 0) (fun _ => 0) q) p → LkLiveObjAtH LkHeapMap.empty p) ∧
      (∀ H, SfMemSafeCachesWf H R_pin cs) ∧
      (∀ q, cs.bufLive q = none) ∧
      LkPersistMem LkPersistMap.empty mPers ∧
      (MultiHeapInv sfuWitRt regs4 live4 ⋆
        region pSort 32 ⋆ region pCv 32 ⋆ region pQv 32 ⋆ region pCi 32 ⋆
        region 0x60000#64 1280 ⋆
        lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆
        cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
        cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty) m4 := by
  obtain ⟨budC, oc, _, hInv0⟩ := sfuWit_modeV_inv
  rcases hInv0 with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, hLive0, hcsWf, _, _, _,
    _, _, _, hMem0⟩
  dsimp only [sfuWitCfgModeV] at hLive0
  let Rest0 : Mem 64 → Prop :=
    lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv
  have hSplit0 : (LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) ⋆ Rest0) sfuWitMemModeV := by
    rw [sep_emp] at hMem0; dsimp only [Rest0, sfuWitCfgModeV] at hMem0 ⊢; fperm hMem0
  obtain ⟨mTZ, mRest, hu0, hd0, ⟨_, hmCore0⟩, hmRest⟩ := sep_iff.mp hSplit0
  obtain ⟨mCore, mPers, huP, hdP, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, hdomA,
    _, hdl, hdlc, _, _, hdc0, hdcP, hexLive, _, _, hmCore⟩, hPers⟩ := sep_iff.mp hmCore0
  have hmCoreFull : ((MultiHeapInv sfuWitRt regs live ⋆ lkRtMetaMem sfuWitRt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ (Eq mPers ⋆ Rest0)) sfuWitMemModeV := by
    have h1 := sep_iff.mpr ⟨mCore, mPers, huP, hdP, hmCore, rfl⟩
    have h2 := sep_iff.mpr ⟨mTZ, mRest, hu0, hd0, h1, hmRest⟩; fperm h2
  have hAddrsNil : addrs = [] := by
    cases addrs with
    | nil => rfl
    | cons a _ => obtain ⟨_, ho⟩ := (hdomA a).mpr List.mem_cons_self; simp [LkHeapMap.empty] at ho
  have hRegsNil : regs = [] ∧ live = AllocMap.empty := by
    obtain ⟨mMH, mOth, huM, hdM, ⟨stM, hstWf, hstRegs, hstLive, hmhMem⟩, _⟩ :=
      sep_iff.mp (by fperm hmCoreFull : (MultiHeapInv sfuWitRt regs live ⋆ _) sfuWitMemModeV)
    have hCell1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True)
        sfuWitMemModeV := by
      unfold mheapMem at hmhMem
      have h1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) mMH :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmhMem)
      obtain ⟨ma, mb, hua, hda, hca, _⟩ := sep_iff.mp h1
      have h2 : ((cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) ⋆
          fun _ => True) sfuWitMemModeV :=
        sep_iff.mpr ⟨mMH, mOth, huM, hdM, sep_iff.mpr ⟨ma, mb, hua, hda, hca, trivial⟩, trivial⟩
      exact sep_mono_r (fun _ _ => trivial) (by fperm h2)
    have hEqBv : BitVec.ofNat 64 stM.regs.length = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCell1).symm.trans
        (loadVal_cell64 v2w_sfuWitMemModeV_cells.1))
    have hLen0 : stM.regs.length = 0 := by
      have h1 := congrArg BitVec.toNat hEqBv
      have hlt : stM.regs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hstWf.1 (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h1
    have hNil : regs = [] := by rw [← hstRegs]; exact List.eq_nil_of_length_eq_zero hLen0
    exact ⟨hNil, by rw [← hstLive, hNil]; rfl⟩
  rcases hRegsNil with ⟨hRegsEq, hLiveEq⟩; subst hRegsEq; subst hLiveEq; subst hAddrsNil
  have hDelCap0 : rm.delCap = 0 := by
    have hCellD : (cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆ fun _ => True)
        sfuWitMemModeV := by
      have h1 : (lkRtMetaMem sfuWitRt rm ⋆ fun _ => True) sfuWitMemModeV :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmCoreFull)
      unfold lkRtMetaMem at h1; exact sep_mono_r (fun _ _ => trivial) (by fperm h1)
    have hEqBv : BitVec.ofNat 64 rm.delCap = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCellD).symm.trans
        (loadVal_cell64 v2w_sfuWitMemModeV_cells.2))
    by_cases h0 : rm.delCap = 0
    · exact h0
    · exfalso; have hpos : 0 < rm.delCap := Nat.pos_of_ne_zero h0
      have hlt : rm.delCap < 2 ^ 64 := by
        have := (hdcP hpos).2.2.1; have := (hdcP hpos).2.2.2.1; omega
      have h1 := congrArg BitVec.toNat hEqBv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h0 h1
  obtain ⟨hDelStk0, hDsRestNil, hDsCap0⟩ := hdc0 hDelCap0
  have hCsBufNone : ∀ q, cs.bufLive q = none := fun q => by
    cases hc : cs.bufLive q with
    | none => rfl
    | some c =>
      have h := hexLive q c (by simp [allocMapUnion, hc]); simp [AllocMap.empty] at h
  have hLenModeV : (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++
      sfuWitEnvBytes ++ sfuWitHooksBytes).length = 2048 := by
    simp [sfuWitRtBytes, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
      bytes64_length, bytesOf_length, Ty.bytes, Ty.size, mheapMaxRegions]
  let mR1 : Mem 64 := (List.replicate 33500 0).At 0x20000#64
  let mR2 : Mem 64 := (List.replicate 33500 0).At 0x30000#64
  let mR3 : Mem 64 := (List.replicate 33500 0).At 0x40000#64
  let mR4 : Mem 64 := (List.replicate 33500 0).At 0x50000#64
  let mR5 : Mem 64 := (List.replicate 1280 0).At 0x60000#64
  have hD01 : sfuWitMemModeV.inter mR1 = ∅ :=
    v2w_disj_at_range hLenModeV List.length_replicate (by decide) (by decide)
  have hD02 : sfuWitMemModeV.inter mR2 = ∅ :=
    v2w_disj_at_range hLenModeV List.length_replicate (by decide) (by decide)
  have hD03 : sfuWitMemModeV.inter mR3 = ∅ :=
    v2w_disj_at_range hLenModeV List.length_replicate (by decide) (by decide)
  have hD04 : sfuWitMemModeV.inter mR4 = ∅ :=
    v2w_disj_at_range hLenModeV List.length_replicate (by decide) (by decide)
  have hD05 : sfuWitMemModeV.inter mR5 = ∅ :=
    v2w_disj_at_range hLenModeV List.length_replicate (by decide) (by decide)
  have hD12 : mR1.inter mR2 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD13 : mR1.inter mR3 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD14 : mR1.inter mR4 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD15 : mR1.inter mR5 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD23 : mR2.inter mR3 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD24 : mR2.inter mR4 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD25 : mR2.inter mR5 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD34 : mR3.inter mR4 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD35 : mR3.inter mR5 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hD45 : mR4.inter mR5 = ∅ :=
    v2w_disj_at_range List.length_replicate List.length_replicate (by decide) (by decide)
  have hR45 : (region 0x50000#64 33500 ⋆ region 0x60000#64 1280) (mR4.union mR5) :=
    sep_iff.mpr ⟨mR4, mR5, rfl, hD45, ⟨_, List.length_replicate, rfl⟩,
      ⟨_, List.length_replicate, rfl⟩⟩
  have hR35 : (region 0x40000#64 33500 ⋆ (region 0x50000#64 33500 ⋆ region 0x60000#64 1280))
      (mR3.union (mR4.union mR5)) :=
    sep_iff.mpr ⟨mR3, mR4.union mR5, rfl, v2w_disj_union_r hD34 hD35,
      ⟨_, List.length_replicate, rfl⟩, hR45⟩
  have hR25 : (region 0x30000#64 33500 ⋆ (region 0x40000#64 33500 ⋆
      (region 0x50000#64 33500 ⋆ region 0x60000#64 1280)))
      (mR2.union (mR3.union (mR4.union mR5))) :=
    sep_iff.mpr ⟨mR2, mR3.union (mR4.union mR5), rfl,
      v2w_disj_union_r hD23 (v2w_disj_union_r hD24 hD25), ⟨_, List.length_replicate, rfl⟩, hR35⟩
  have hR15 : (region 0x20000#64 33500 ⋆ (region 0x30000#64 33500 ⋆ (region 0x40000#64 33500 ⋆
      (region 0x50000#64 33500 ⋆ region 0x60000#64 1280))))
      (mR1.union (mR2.union (mR3.union (mR4.union mR5)))) :=
    sep_iff.mpr ⟨mR1, mR2.union (mR3.union (mR4.union mR5)), rfl,
      v2w_disj_union_r hD12 (v2w_disj_union_r hD13 (v2w_disj_union_r hD14 hD15)),
      ⟨_, List.length_replicate, rfl⟩, hR25⟩
  let Frame0 : Mem 64 → Prop :=
    lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆ Rest0
  have hmBig : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ region 0x20000#64 33500 ⋆
      (region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆
       region 0x60000#64 1280 ⋆ Frame0))
      (sfuWitMemModeV.union (mR1.union (mR2.union (mR3.union (mR4.union mR5))))) := by
    have h0a := v2w_disj_union_r hD01 (v2w_disj_union_r hD02
      (v2w_disj_union_r hD03 (v2w_disj_union_r hD04 hD05)))
    have h1 := sep_iff.mpr ⟨sfuWitMemModeV, _, rfl, h0a, hmCoreFull, hR15⟩
    dsimp only [Frame0]; fperm h1
  have hAc32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨pSort, regs1, m1, hG1, hS0, hSAl, _, hm1⟩ :=
    v2w_mheap_add_alloc (base := 0x20000#64) (sz := 32#64) hmBig
      (by decide) (by decide) (by unfold initPad heapBytes pageStride; decide) (by decide)
      (fun _ h => by cases h) (by decide)
  rw [hAc32] at hm1
  have hDj1 : ∀ r ∈ regs1, DisjointInterval 0x30000#64 33500 r.base r.cap := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hl : regs1.length = 1 := hG1.1
    have hi0 : i = 0 := by omega
    subst hi0; obtain ⟨_, hb, hc⟩ := hG1.2 0 (by simp) hi
    rw [hb, hc]; unfold DisjointInterval; decide
  obtain ⟨pCv, regs2, m2, hG2, hCv0, hCvAl, hCvN1, hm2⟩ :=
    v2w_mheap_add_alloc (base := 0x30000#64) (sz := 32#64) (by fperm hm1)
      (by rw [hG1.1]; decide) (by decide) (by unfold initPad heapBytes pageStride; decide)
      (by decide) hDj1 (by decide)
  rw [hAc32] at hm2
  have hDj2 : ∀ r ∈ regs2, DisjointInterval 0x40000#64 33500 r.base r.cap := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hl1 : regs1.length = 1 := hG1.1
    have hl2 : regs2.length = 2 := by rw [hG2.1]; simp [hl1]
    obtain ⟨_, hb, hc⟩ := hG2.2 i (by rw [← hG2.1]; exact hi) hi
    by_cases h0 : i = 0
    · subst h0; rw [List.getElem_append_left (by omega)] at hb hc
      obtain ⟨_, hb0, hc0⟩ := hG1.2 0 (by simp) (by omega)
      rw [hb, hc, hb0, hc0]; unfold DisjointInterval; decide
    · have h1 : i = 1 := by omega
      subst h1; rw [List.getElem_append_right (by omega)] at hb hc
      simp [hl1] at hb hc; rw [hb, hc]; unfold DisjointInterval; decide
  obtain ⟨pQv, regs3, m3, hG3, hQv0, hQvAl, hQvN2, hm3⟩ :=
    v2w_mheap_add_alloc (base := 0x40000#64) (sz := 32#64) (by fperm hm2)
      (by rw [hG2.1]; simp [hG1.1]; decide) (by decide)
      (by unfold initPad heapBytes pageStride; decide) (by decide) hDj2 (by decide)
  rw [hAc32] at hm3
  have hDj3 : ∀ r ∈ regs3, DisjointInterval 0x50000#64 33500 r.base r.cap := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hl1 : regs1.length = 1 := hG1.1
    have hl2 : regs2.length = 2 := by rw [hG2.1]; simp [hl1]
    have hl3 : regs3.length = 3 := by rw [hG3.1]; simp [hl2]
    obtain ⟨_, hb, hc⟩ := hG3.2 i (by rw [← hG3.1]; exact hi) hi
    by_cases h2 : i < 2
    · rw [List.getElem_append_left (by omega)] at hb hc
      obtain ⟨_, hb2, hc2⟩ := hG2.2 i (by rw [← hG2.1]; omega) (by omega)
      by_cases h0 : i = 0
      · subst h0; rw [List.getElem_append_left (by omega)] at hb2 hc2
        obtain ⟨_, hb0, hc0⟩ := hG1.2 0 (by simp) (by omega)
        rw [hb, hc, hb2, hc2, hb0, hc0]; unfold DisjointInterval; decide
      · have h1 : i = 1 := by omega
        subst h1; rw [List.getElem_append_right (by omega)] at hb2 hc2
        simp [hl1] at hb2 hc2; rw [hb, hc, hb2, hc2]; unfold DisjointInterval; decide
    · have h2e : i = 2 := by omega
      subst h2e; rw [List.getElem_append_right (by omega)] at hb hc
      simp [hl2] at hb hc; rw [hb, hc]; unfold DisjointInterval; decide
  obtain ⟨pCi, regs4, m4, _, hCi0, hCiAl, hCiN3, hm4⟩ :=
    v2w_mheap_add_alloc (base := 0x50000#64) (sz := 32#64) (by fperm hm3)
      (by rw [hG3.1]; simp [hG2.1, hG1.1]; decide) (by decide)
      (by unfold initPad heapBytes pageStride; decide) (by decide) hDj3 (by decide)
  rw [hAc32] at hm4
  have hCvNeS : pCv ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hCvN1
  have hQvNeCv : pQv ≠ pCv := fun h => by subst h; simp [AllocMap.insert] at hQvN2
  have hQvNeS : pQv ≠ pSort := fun h => by subst h; simp [AllocMap.insert, Ne.symm hCvNeS] at hQvN2
  have hCiNeQv : pCi ≠ pQv := fun h => by subst h; simp [AllocMap.insert] at hCiN3
  have hCiNeCv : pCi ≠ pCv := fun h => by subst h; simp [AllocMap.insert, Ne.symm hQvNeCv] at hCiN3
  have hCiNeS : pCi ≠ pSort := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hQvNeS, Ne.symm hCvNeS] at hCiN3
  obtain ⟨hSNs, hSNe1⟩ := v2w_align16_ns hSAl
  obtain ⟨hCvNs, hCvNe1⟩ := v2w_align16_ns hCvAl
  obtain ⟨hQvNs, hQvNe1⟩ := v2w_align16_ns hQvAl
  obtain ⟨hCiNs, hCiNe1⟩ := v2w_align16_ns hCiAl
  obtain ⟨m4Core, _, _, _, hm4Core, _⟩ := sep_iff.mp (by
    dsimp only [Frame0, Rest0] at hm4
    simp only [lkHeapObjsMem, sep_emp] at hm4 ⊢
    fperm hm4 :
    ((MultiHeapInv sfuWitRt regs4
        ((((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32) ⋆
      region pSort 32 ⋆ region pCv 32 ⋆ region pQv 32 ⋆ region pCi 32 ⋆
      region 0x60000#64 1280 ⋆
      lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty) ⋆
     (lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
        dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
      SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv)) m4)
  exact ⟨pSort, pCv, pQv, pCi, dyn.head, regs4, rm, dsRest, dsCapBytes, cs, R_pin, mPers, m4Core,
    hS0, hSAl, hSNs, hSNe1, hCv0, hCvAl, hCvNs, hCvNe1,
    hQv0, hQvAl, hQvNs, hQvNe1, hCi0, hCiAl, hCiNs, hCiNe1,
    hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hdl, hdlc, hDelCap0, hDelStk0, hDsRestNil, hDsCap0,
    hLive0, fun _ => v2w_csSafe hcsWf hCsBufNone, hCsBufNone, hPers, hm4Core⟩

private theorem v2w_split_1280 {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region 0x60000#64 1280 ⋆ F) m) :
    (region witV2Hooks 704 ⋆ region witV2CtxRaw 40 ⋆ region witV2OutErr 4 ⋆
     region (witV2OutErr + 4#64) 4 ⋆ region witV2Wctx 96 ⋆ region witV2Tc 240 ⋆
     region (witV2Tc + 240#64) 192 ⋆ F) m := by
  have a1 := v2w_region_split (n1 := 704) (n2 := 576) (by decide) h
  have a2 := v2w_region_split (n1 := 40) (n2 := 536) (by decide) (by fperm a1)
  have a3 := v2w_region_split (n1 := 4) (n2 := 532) (by decide) (by fperm a2)
  have a4 := v2w_region_split (n1 := 4) (n2 := 528) (by decide) (by fperm a3)
  have a5 := v2w_region_split (n1 := 96) (n2 := 432) (by decide) (by fperm a4)
  have a6 := v2w_region_split (n1 := 240) (n2 := 192) (by decide) (by fperm a5)
  fperm a6

private theorem v2w_make_twozone {pSort pCv pQv pCi : BitVec 64} {H_sub : LkHeapMap}
    {regs4 : List RegionEntry} {rm1 : LkRtMeta} {dsRest : List (BitVec 64)} {dsCapBytes : Nat}
    {mPers mC : Mem 64}
    (hS0 : pSort ≠ 0#64) (hSAl : pSort.toNat % 16 = 0) (hSNs : isTaggedScalar pSort = false)
    (hCv0 : pCv ≠ 0#64) (hCvAl : pCv.toNat % 16 = 0) (hCvNs : isTaggedScalar pCv = false)
    (hQv0 : pQv ≠ 0#64) (hQvAl : pQv.toNat % 16 = 0) (hQvNs : isTaggedScalar pQv = false)
    (hCi0 : pCi ≠ 0#64) (hCiAl : pCi.toNat % 16 = 0) (hCiNs : isTaggedScalar pCi = false)
    (hCvNeS : pCv ≠ pSort) (hQvNeCv : pQv ≠ pCv) (hQvNeS : pQv ≠ pSort)
    (hCiNeQv : pCi ≠ pQv) (hCiNeCv : pCi ≠ pCv) (hCiNeS : pCi ≠ pSort)
    (hH_ci : H_sub pCi = some (witV2CiObj pQv)) (hH_qv : H_sub pQv = some (witV2QvObj pCv))
    (hH_cv : H_sub pCv = some (witV2CvObj pSort)) (hH_s : H_sub pSort = some witV2SortObj)
    (hH_cases : ∀ q o, H_sub q = some o →
      (q = pCi ∧ o = witV2CiObj pQv) ∨ (q = pQv ∧ o = witV2QvObj pCv) ∨
      (q = pCv ∧ o = witV2CvObj pSort) ∨ (q = pSort ∧ o = witV2SortObj))
    (hdl : rm1.delLen = 0) (hdlc : rm1.delLen ≤ rm1.delCap) (hDelCap0 : rm1.delCap = 0)
    (hLive4 : rm1.liveObjs = 4)
    (hDelStk0 : rm1.delStack = 0#64) (hDsRestNil : dsRest = []) (hDsCap0 : dsCapBytes = 0)
    (hPers : LkPersistMem LkPersistMap.empty mPers)
    (hmC : (MultiHeapInv sfuWitRt regs4
        ((((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32) ⋆
      lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
      witV2SortObj.atPtr pSort ⋆ (witV2CvObj pSort).atPtr pCv ⋆
      (witV2QvObj pCv).atPtr pQv ⋆ (witV2CiObj pQv).atPtr pCi ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) mC) :
    LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty mC := by
  let live4 : AllocMap :=
    (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32
  have hsc8 : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  refine ⟨fun _ => Or.inr rfl, ?_⟩
  refine sep_mono (P := MultiHeapInv sfuWitRt regs4 live4 ⋆ lkRtMetaMem sfuWitRt rm1 ⋆
      lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
      witV2SortObj.atPtr pSort ⋆ (witV2CvObj pSort).atPtr pCv ⋆
      (witV2QvObj pCv).atPtr pQv ⋆ (witV2CiObj pQv).atPtr pCi ⋆
      lkHeapObjsMem LkHeapMap.empty [])
    (P' := LkZoneCoreInv sfuWitRt H_sub [] LkHeapMap.empty 0 AllocMap.empty 0) ?_
    (sep_mono_r (Q := Eq mPers) (Q' := LkPersistMem LkPersistMap.empty)
      (fun _ h => h ▸ hPers) (by fperm hmC))
  intro mZ hmZ
  refine ⟨regs4, live4, rm1, [pCi, pQv, pCv, pSort], dsRest, dsCapBytes,
    by simp [hCiNeQv, hCiNeCv, hCiNeS, hQvNeCv, hQvNeS, hCvNeS],
    List.nodup_nil, fun _ => Or.inr rfl,
    fun q => ⟨fun ⟨o, ho⟩ => by rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ <;> simp,
      fun hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl
                   · exact ⟨_, hH_ci⟩
                   · exact ⟨_, hH_qv⟩
                   · exact ⟨_, hH_cv⟩
                   · exact ⟨_, hH_s⟩⟩,
    fun _ => by simp [LkHeapMap.empty], hdl, hdlc, Nat.zero_le _, hLive4,
    fun _ => ⟨hDelStk0, hDsRestNil, hDsCap0⟩,
    fun h => absurd hDelCap0 (Nat.ne_of_gt h),
    fun _ _ h => by simp [AllocMap.empty] at h,
    fun q o hqo => by
      rcases hqo with hq | hq
      · rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hCi0, hCiNs, hCiAl, by simp [witV2CiObj],
            by dsimp only [live4]; simp [AllocMap.insert, witV2CiObj],
            ⟨by dsimp only [witV2CiObj]; unfold lkMaxCtorTag; decide,
             by simp [witV2CiObj],
             by unfold lkMaxCtorNumObjs; simp,
             by simp [witV2CiObj], by simp [witV2CiObj]⟩, fun _ _ h => by cases h⟩
        · exact ⟨hQv0, hQvNs, hQvAl, by simp [witV2QvObj],
            by dsimp only [live4]; simp [AllocMap.insert, hCiNeQv.symm, witV2QvObj],
            ⟨by dsimp only [witV2QvObj]; unfold lkMaxCtorTag; decide,
             by simp [witV2QvObj],
             by unfold lkMaxCtorNumObjs; simp,
             by simp [witV2QvObj], by simp [witV2QvObj]⟩, fun _ _ h => by cases h⟩
        · exact ⟨hCv0, hCvNs, hCvAl, by simp [witV2CvObj],
            by dsimp only [live4]; simp [AllocMap.insert, hCiNeCv.symm, hQvNeCv.symm, witV2CvObj],
            ⟨by dsimp only [witV2CvObj]; unfold lkMaxCtorTag; decide,
             by simp [witV2CvObj],
             by unfold lkMaxCtorNumObjs; simp,
             by simp [witV2CvObj], by simp [witV2CvObj]⟩, fun _ _ h => by cases h⟩
        · exact ⟨hS0, hSNs, hSAl, by simp [witV2SortObj],
            by dsimp only [live4]
               simp [AllocMap.insert, hCiNeS.symm, hQvNeS.symm, hCvNeS.symm, witV2SortObj],
            ⟨by dsimp only [witV2SortObj]; unfold lkMaxCtorTag; decide,
             by simp [witV2SortObj],
             by unfold lkMaxCtorNumObjs; simp,
             by simp [witV2SortObj, hsc8], by simp [witV2SortObj]⟩, fun _ _ h => by cases h⟩
      · simp [LkHeapMap.empty] at hq,
    fun q => ⟨fun ⟨c, hqc⟩ => by
        by_cases h1 : q = pCi
        · subst h1; exact Or.inl (by simp)
        · by_cases h2 : q = pQv
          · subst h2; exact Or.inl (by simp)
          · by_cases h3 : q = pCv
            · subst h3; exact Or.inl (by simp)
            · by_cases h4 : q = pSort
              · subst h4; exact Or.inl (by simp)
              · dsimp only [live4] at hqc
                simp [AllocMap.insert, AllocMap.empty, h1, h2, h3, h4] at hqc,
      fun hq => by
        rcases hq with hm | hm | ⟨hp, _⟩ | ⟨_, hc⟩ | ⟨_, _, _, hq', hmp⟩
        · simp at hm; rcases hm with rfl | rfl | rfl | rfl
          · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert]⟩
          · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert, hCiNeQv.symm]⟩
          · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert, hCiNeCv.symm, hQvNeCv.symm]⟩
          · exact ⟨32, by dsimp only [live4]
                          simp [AllocMap.insert, hCiNeS.symm, hQvNeS.symm, hCvNeS.symm]⟩
        · cases hm
        · exact absurd hDelCap0 (Nat.ne_of_gt hp)
        · simp [AllocMap.empty] at hc
        · rcases hq' with h1 | h1
          · rcases hH_cases _ _ h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hmp
          · simp [LkHeapMap.empty] at h1⟩, ?_⟩
  simp only [lkHeapObjsMem, hH_ci, hH_qv, hH_cv, hH_s, sep_emp] at hmZ ⊢; fperm hmZ

private theorem v2w_rtMeta_set_live4 {rm : LkRtMeta} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkRtMetaMem sfuWitRt rm ⋆ F) m) :
    ∃ m', (lkRtMetaMem sfuWitRt { rm with liveObjs := 4 } ⋆ F) m' := by
  let rest : Mem 64 → Prop :=
    cell64 (sfuWitRt + 1552#64) rm.delStack ⋆
    cell64 (sfuWitRt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
    cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
    cell64 (sfuWitRt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
    cell64 (sfuWitRt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ F
  have hm1 : (cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆ rest) m := by
    unfold lkRtMetaMem at hm; dsimp only [rest]; fperm hm
  exact ⟨_, by
    have hm2 := (store_cell64 (BitVec.ofNat 64 4) hm1).2
    unfold lkRtMetaMem; dsimp only [rest] at hm2; fperm hm2⟩

private theorem v2w_build_core_heap :
    ∃ (pSort pCv pQv pCi head : BitVec 64) (H_sub : LkHeapMap) (cs : SfTcCaches)
      (R_pin : BitVec 64 → Nat) (mKeep : Mem 64),
      pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧ pSort ≠ 1#64 ∧
      pCv ≠ 0#64 ∧ isTaggedScalar pCv = false ∧ pCv ≠ 1#64 ∧
      pQv ≠ 0#64 ∧ isTaggedScalar pQv = false ∧ pQv ≠ 1#64 ∧
      pCi ≠ 0#64 ∧ isTaggedScalar pCi = false ∧ pCi ≠ 1#64 ∧
      pCv ≠ pSort ∧ pQv ≠ pCv ∧ pQv ≠ pSort ∧ pCi ≠ pQv ∧ pCi ≠ pCv ∧ pCi ≠ pSort ∧
      H_sub pCi = some (witV2CiObj pQv) ∧ H_sub pQv = some (witV2QvObj pCv) ∧
      H_sub pCv = some (witV2CvObj pSort) ∧ H_sub pSort = some witV2SortObj ∧
      (∀ q o, H_sub q = some o →
        (q = pCi ∧ o = witV2CiObj pQv) ∨ (q = pQv ∧ o = witV2QvObj pCv) ∨
        (q = pCv ∧ o = witV2CvObj pSort) ∨ (q = pSort ∧ o = witV2SortObj)) ∧
      (∀ p, rcSupp (fun q => (rcUnit head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull (fun _ => 0) (fun _ => 0) q) p → LkLiveObjAtH LkHeapMap.empty p) ∧
      SfMemSafeCachesWf H_sub R_pin cs ∧
      (∀ q, cs.bufLive q = none) ∧
      lkDecodeModel.den (H_sub, AllocMap.empty) pSort (.expr (.sort .zero)) ∧
      lkDecodeModel.denCinfo (H_sub, AllocMap.empty) pCi witV2QuotCi ∧
      (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
        cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
        cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆
        region witV2Hooks 704 ⋆ region witV2CtxRaw 40 ⋆ region witV2OutErr 4 ⋆
        region witV2Wctx 96 ⋆ region witV2Tc 240) mKeep := by
  obtain ⟨pSort, pCv, pQv, pCi, head, regs4, rm, dsRest, dsCapBytes, cs, R_pin, mPers, m4,
    hS0, hSAl, hSNs, hSNe1, hCv0, hCvAl, hCvNs, hCvNe1,
    hQv0, hQvAl, hQvNs, hQvNe1, hCi0, hCiAl, hCiNs, hCiNe1,
    hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hdl, hdlc, hDelCap0, hDelStk0, hDsRestNil, hDsCap0,
    hLive0, hcsSafeAll, hCsBufNone, hPers, hm4⟩ := v2w_alloc_4regs
  let H_sub : LkHeapMap :=
    (((LkHeapMap.empty.insert pSort witV2SortObj).insert pCv (witV2CvObj pSort)).insert
      pQv (witV2QvObj pCv)).insert pCi (witV2CiObj pQv)
  have hH_ci : H_sub pCi = some (witV2CiObj pQv) := lkHeapMap_insert_self _ _ _
  have hH_qv : H_sub pQv = some (witV2QvObj pCv) := by
    dsimp only [H_sub]; rw [lkHeapMap_insert_ne _ hCiNeQv.symm]; exact lkHeapMap_insert_self _ _ _
  have hH_cv : H_sub pCv = some (witV2CvObj pSort) := by
    dsimp only [H_sub]; rw [lkHeapMap_insert_ne _ hCiNeCv.symm, lkHeapMap_insert_ne _ hQvNeCv.symm]
    exact lkHeapMap_insert_self _ _ _
  have hH_s : H_sub pSort = some witV2SortObj := by
    dsimp only [H_sub]
    rw [lkHeapMap_insert_ne _ hCiNeS.symm, lkHeapMap_insert_ne _ hQvNeS.symm,
      lkHeapMap_insert_ne _ hCvNeS.symm]
    exact lkHeapMap_insert_self _ _ _
  have hH_cases : ∀ q o, H_sub q = some o →
      (q = pCi ∧ o = witV2CiObj pQv) ∨ (q = pQv ∧ o = witV2QvObj pCv) ∨
      (q = pCv ∧ o = witV2CvObj pSort) ∨ (q = pSort ∧ o = witV2SortObj) := fun q o hq => by
    by_cases h1 : q = pCi
    · subst h1; rw [hH_ci] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    · by_cases h2 : q = pQv
      · subst h2; rw [hH_qv] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
      · by_cases h3 : q = pCv
        · subst h3; rw [hH_cv] at hq; injection hq with e
          exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
        · by_cases h4 : q = pSort
          · subst h4; rw [hH_s] at hq; injection hq with e
            exact Or.inr (Or.inr (Or.inr ⟨rfl, e.symm⟩))
          · simp [H_sub, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4] at hq
  -- Populate the 4 concrete Lean objects + nameGen `(1, 0)` + `rm.liveObjs := 4`:
  obtain ⟨mOS, hOS0, hOSR⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := witV2SortObj.hdr) (cap := 32)
    (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data)
    (by simp [scalarToBytes_length, Ty.bytes, Ty.size]) (by decide)
  obtain ⟨mOCv, hOCv0, hOCvR⟩ := ctorObj_mem_bytes_w (p := pCv) (hdr := (witV2CvObj pSort).hdr)
    (cap := 32) (objs := [1#64, 1#64, pSort]) (sc := []) (by simp) (by decide)
  obtain ⟨mOQv, hOQv0, hOQvR⟩ := ctorObj_mem_bytes_w (p := pQv) (hdr := (witV2QvObj pCv).hdr)
    (cap := 32) (objs := [pCv]) (sc := [0]) (by simp) (by decide)
  obtain ⟨mOCi, hOCi0, hOCiR⟩ := ctorObj_mem_bytes_w (p := pCi) (hdr := (witV2CiObj pQv).hdr)
    (cap := 32) (objs := [pQv]) (sc := []) (by simp) (by decide)
  have hOS : witV2SortObj.atPtr pSort mOS := hOS0
  have hOCv : (witV2CvObj pSort).atPtr pCv mOCv := hOCv0
  have hOQv : (witV2QvObj pCv).atPtr pQv mOQv := hOQv0
  have hOCi : (witV2CiObj pQv).atPtr pCi mOCi := hOCi0
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mOS hOS hOSR
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5) mOCv hOCv hOCvR
  obtain ⟨m7, hm7⟩ := region_replace_w (by fperm hm6) mOQv hOQv hOQvR
  obtain ⟨m8, hm8⟩ := region_replace_w (by fperm hm7) mOCi hOCi hOCiR
  have hNgM : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64
      ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) := by
    have h := array64_bytes (sfuWitSt + 24#64) [1#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkNameGenMem; fperm h
  obtain ⟨m9, hm9⟩ := region_replace_w (by fperm hm8)
    ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) hNgM ⟨_, by simp [bytes64_length], rfl⟩
  obtain ⟨m10, hm10⟩ := v2w_rtMeta_set_live4 (by fperm hm9)
  let rm1 : LkRtMeta := { rm with liveObjs := 4 }
  let live4 : AllocMap :=
    (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32
  have hDelEq : lkDelStackMem rm [] dsRest dsCapBytes =
      lkDelStackMem rm1 [] dsRest dsCapBytes := by unfold lkDelStackMem; simp [rm1, hDelCap0]
  have hSortD : lkDecodeModel.den (H_sub, AllocMap.empty) pSort (.expr (.sort .zero)) :=
    ⟨hS0, 1#64, ⟨hS0, hSNs, Or.inl ⟨witV2SortObj, hH_s, rfl, rfl, rfl⟩⟩, rfl,
      by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  have hCiD : lkDecodeModel.denCinfo (H_sub, AllocMap.empty) pCi witV2QuotCi :=
    ⟨hCi0, pQv, ⟨hCi0, hCiNs, Or.inl ⟨witV2CiObj pQv, hH_ci, rfl, rfl, rfl⟩⟩,
      pCv, ⟨hQv0, hQvNs, Or.inl ⟨witV2QvObj pCv, hH_qv, rfl, rfl, rfl⟩⟩,
      1#64, 1#64, pSort, ⟨hCv0, hCvNs, Or.inl ⟨witV2CvObj pSort, hH_cv, rfl, rfl, rfl⟩⟩,
      rfl, rfl, hSortD.2⟩
  have hEnvLift := v2w_envLift H_sub
  have hm10Meta : ((MultiHeapInv sfuWitRt regs4 live4 ⋆ lkRtMetaMem sfuWitRt rm1 ⋆
        lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
        witV2SortObj.atPtr pSort ⋆ (witV2CvObj pSort).atPtr pCv ⋆
        (witV2QvObj pCv).atPtr pQv ⋆ (witV2CiObj pQv).atPtr pCi ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) ⋆
       (region 0x60000#64 1280 ⋆
        cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
        cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty)) m10 := by
    rw [← hDelEq, ← hEnvLift]; dsimp only [rm1, live4]; fperm hm10
  have hTZ := sep_mono (fun _ hc => v2w_make_twozone (regs4 := regs4) (rm1 := rm1)
      (dsRest := dsRest) (dsCapBytes := dsCapBytes) (mPers := mPers)
      hS0 hSAl hSNs hCv0 hCvAl hCvNs hQv0 hQvAl hQvNs hCi0 hCiAl hCiNs
      hCvNeS hQvNeCv hQvNeS hCiNeQv hCiNeCv hCiNeS
      hH_ci hH_qv hH_cv hH_s hH_cases hdl hdlc hDelCap0 rfl hDelStk0 hDsRestNil hDsCap0 hPers hc)
    hm10Meta
  have hSp := v2w_split_1280 (by fperm hTZ)
  obtain ⟨mKeep, _, _, _, hmKeep, _⟩ := sep_iff.mp (by fperm hSp :
    ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      region witV2Hooks 704 ⋆ region witV2CtxRaw 40 ⋆ region witV2OutErr 4 ⋆
      region witV2Wctx 96 ⋆ region witV2Tc 240) ⋆
     (region (witV2OutErr + 4#64) 4 ⋆ region (witV2Tc + 240#64) 192)) m10)
  exact ⟨pSort, pCv, pQv, pCi, head, H_sub, cs, R_pin, mKeep,
    hS0, hSNs, hSNe1, hCv0, hCvNs, hCvNe1, hQv0, hQvNs, hQvNe1, hCi0, hCiNs, hCiNe1,
    hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hH_ci, hH_qv, hH_cv, hH_s, hH_cases, hLive0, hcsSafeAll H_sub, hCsBufNone, hSortD, hCiD,
    hmKeep⟩

private theorem v2w_mdata0 {pSort pCv pQv pCi : BitVec 64} {H_sub : LkHeapMap}
    (hH_cases : ∀ q o, H_sub q = some o →
      (q = pCi ∧ o = witV2CiObj pQv) ∨ (q = pQv ∧ o = witV2QvObj pCv) ∨
      (q = pCv ∧ o = witV2CvObj pSort) ∨ (q = pSort ∧ o = witV2SortObj)) :
    ∀ q e, LiveExprIn H_sub q e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
  have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H_sub LkPersistMap.empty q tag objs sc →
      tag ≠ 0 → tag ≠ 3 → tag ≠ 4 → False := fun {q tag _ _} hc ht0 ht3 ht4 => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ht4 (by simp [witV2CiObj] at ht; omega)
      · exact ht0 (by simp [witV2QvObj] at ht; omega)
      · exact ht0 (by simp [witV2CvObj] at ht; omega)
      · exact ht3 (by simp [witV2SortObj] at ht; omega)
    · simp [LkPersistMap.empty] at hp
  intro q e he
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
  | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact False.elim (hBadTag hc (by decide) (by decide) (by decide))

private theorem v2w_twoZone_to_decodeInv_exact {H' : LkHeapMap} {R' : Bag}
    {addrsR : List (BitVec 64)} {F : Mem 64 → Prop} {m' : Mem 64}
    (hm : (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty AllocMap.empty ⋆ F) m')
    (hndR : addrsR.Nodup)
    (hdomR : ∀ p, (∃ o, H' p = some o) ↔ p ∈ addrsR)
    (hrcR : ∀ p o, H' p = some o →
      o.hdr.rc.toNat = lkInDeg H' addrsR p + R' p ∧
      0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31)
    (hnd : LkHeapNoDanglingH H')
    (hrl : ∀ q, 0 < R' q → LkDecodeLiveAt H' q)
    (hcs : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hmpz : LkDecodeMpzWf H') :
    (lkDecodeModel.inv sfuWitRt (H', AllocMap.empty) R' ⋆ F) m' := by
  obtain ⟨mTZ, mF, hu, hd, ⟨_, hZoneP⟩, hF⟩ := sep_iff.mp hm
  have hPEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext m; apply propext; constructor
    · rintro ⟨pAddrs, _, hdom, _, hmP⟩
      cases pAddrs with
      | nil => exact hmP
      | cons a _ =>
        obtain ⟨_, ho⟩ := (hdom a).mpr List.mem_cons_self; simp [LkPersistMap.empty] at ho
    · intro hmP; exact ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h => by simp [LkPersistMap.empty] at h, hmP⟩
  rw [hPEmp, sep_emp] at hZoneP
  rcases hZoneP with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    hndA, hndQ, hdisjHQ, hdomH, hdomQ, hdelLen, hdelLe, _, hliveObjs,
    hcap0, hcapPos, hrawInLive, hobjWf, hliveDom, hmemTZ⟩
  have hperm : List.Perm addrs addrsR :=
    (List.perm_ext_iff_of_nodup hndA hndR).mpr fun p => (hdomH p).symm.trans (hdomR p)
  have hindEq : ∀ p, internalRefsAux H' p addrs = lkInDeg H' addrsR p := by
    intro p; rw [internalRefsAux_eq_lkInDeg]
    have go : ∀ {l1 l2 : List (BitVec 64)}, List.Perm l1 l2 →
        lkInDeg H' l1 p = lkInDeg H' l2 p := by
      intro l1 l2 hp; induction hp with
      | nil => rfl
      | cons _ _ ih => simp only [lkInDeg, ih]
      | swap _ _ _ => simp only [lkInDeg]; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact go hperm
  have hrcCons : LkDecodeRcCons H' addrs R' := fun p o ho => by
    obtain ⟨heq, hpos, hlt⟩ := hrcR p o ho
    exact Or.inr ⟨by rw [hindEq p]; omega, hpos, hlt⟩
  let w : LkDecodeZoneData sfuWitRt H' LkHeapMap.empty [] AllocMap.empty 0 AllocMap.empty :=
    { regs := regs, live := live, rm := rm, addrs := addrs, dsRest := dsRest
    , dsCapBytes := dsCapBytes, nd := hndA, qnd := hndQ, disjHQ := hdisjHQ
    , domH := hdomH, domQ := hdomQ, delLen := hdelLen, delLe := hdelLe
    , liveObjs := by simpa using hliveObjs, cap0 := hcap0, capPos := hcapPos
    , rawInLive := hrawInLive, popInLive := fun _ _ h => by simp [AllocMap.empty] at h
    , rawDisj := fun _ _ h => by simp [AllocMap.empty] at h
    , rawDisjPop := fun _ _ _ => rfl
    , objWf := fun p o hqo => by
        rcases hqo with hHo | hEo
        · have hw := hobjWf p o (Or.inl hHo)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hcs p o hHo, hw.2.2.2.2.2.2⟩
        · simp [LkHeapMap.empty] at hEo
    , mpzWf := fun p o a s d ls lc hqo hp => by
        rcases hqo with hHo | hEo
        · exact hmpz p o a s d ls lc hHo hp
        · simp [LkHeapMap.empty] at hEo
    , liveDom := fun p => by simpa [AllocMap.empty] using hliveDom p }
  exact sep_iff.mpr ⟨mTZ, mF, hu, hd, ⟨w, hrl, hnd, hrcCons, hmemTZ⟩, hF⟩

private theorem v2w_build_state :
    ∃ (pSort pCi : BitVec 64) (H_sub H : LkHeapMap)
      (mLive mPlain mCb mDisp : Mem 64),
      let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
      let td := LkDecodeTcStateData.init 1#64 0#64
      let v2Ext := SfV2AccelExtInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Hooks witV2AccelCb
        witV2Actx witV2TcSt witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64
        witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp
      pSort ≠ 0#64 ∧ isTaggedScalar pSort = false ∧ pCi ≠ 0#64 ∧
      H = lkHeapMaskTwoZone H_sub ∧
      LiveExprIn H pSort (.sort .zero) ∧
      lkDecodeModel.den (H_sub, AllocMap.empty) pSort (.expr (.sort .zero)) ∧
      (SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt witV2CtxRaw witV2Hooks 16#64 128#64
        0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty v2Ext H (rcUnit pSort)
        AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr 0#32) mLive ∧
      (SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt witV2CtxRaw 0#64 16#64 128#64
        0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty v2Ext H (rcUnit pSort)
        AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr 0#32) mPlain ∧
      (lkDecodeModel.inv sfuWitRt (H_sub, AllocMap.empty)
          (bagAdd td.bag (bagAdd rest (bagSingle pSort))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 128#64
          0#32 0#32 1#32 1#32 0#64 0#64 ⋆
        SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
          witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
          1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
          [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
          (H_sub, AllocMap.empty) td.bag) mCb ∧
      (lkDecodeModel.inv sfuWitRt (H_sub, AllocMap.empty)
          (bagAdd LkDecodeEnvData.empty.bag (bagAdd td.bag (bagAdd rest (bagSingle pSort)))) ⋆
        cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
        cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
        lkKernelDiagMem (witV2Tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
        cell64 (witV2Tc + 104#64) witV2Hooks ⋆
        LkDecodeEnvData.empty.mem (H_sub, AllocMap.empty) witV2DispEnv ⋆
        (fun mH => ∃ hits misses rej,
          lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 hits misses rej mH) ⋆
        SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
          witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
          1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
          [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
          (H_sub, AllocMap.empty) td.bag ⋆
        emp ⋆ (region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
          cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32)) mDisp := by
  obtain ⟨pSort, pCv, pQv, pCi, head, H_sub, cs, R_pin, mKeep,
    hS0, hSNs, hSNe1, hCv0, hCvNs, hCvNe1, hQv0, hQvNs, hQvNe1, hCi0, hCiNs, hCiNe1,
    hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hH_ci, hH_qv, hH_cv, hH_s, hH_cases, hLive0, hcsWf, hCsBufNone, hSortD, hCiD, hmKeep⟩ :=
    v2w_build_core_heap
  have hsc8 : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  obtain ⟨mExt, mCtxL, mCtxP, mOutE, mWctx, mDisp,
    hExtR, hv2Ext, ⟨mH, mC, huHC, hdHC, hmH, hCtxInv⟩,
    hCtxLR, hCtxLM, hCtxPR, hCtxPM, hOutR, hOutM, hWctxR, hWctxM, hDispR, hDispAll⟩ :=
    v2w_ext_block (H_sub, AllocMap.empty) pSort pCi hS0 hCi0 hSortD hCiD
  -- Populate `mKeep` into `mLive`, `mPlain`, `mCb`, `mDisp`:
  obtain ⟨mK1, hmK1⟩ := region_replace_w (by fperm hmKeep) mExt (rfl : Eq mExt mExt) hExtR
  obtain ⟨mK2, hmK2⟩ := region_replace_w (by fperm hmK1) mOutE hOutM hOutR
  obtain ⟨mK3, hmK3⟩ := region_replace_w (by fperm hmK2) mWctx hWctxM hWctxR
  obtain ⟨mK4, hmK4⟩ := region_replace_w (by fperm hmK3) mDisp hDispAll hDispR
  obtain ⟨mLive0, hmLive0⟩ := region_replace_w (by fperm hmK4) mCtxL hCtxLM hCtxLR
  obtain ⟨mPlain0, hmPlain0⟩ := region_replace_w (by fperm hmK4) mCtxP hCtxPM hCtxPR
  obtain ⟨mEnv, mNoEnvL, _, _, hmEnvL, _⟩ := sep_iff.mp (by fperm hmLive0 :
    (lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) mLive0)
  have hDrop : ∀ {P1 P2 : Mem 64 → Prop} {mx}, (P1 ⋆ P2) mx → ∃ m1, P1 m1 :=
    fun h => let ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp h; ⟨m1, h1⟩
  obtain ⟨mLive, hmLive'⟩ := hDrop (by fperm hmLive0 :
    ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      sfCtxMem witV2CtxRaw sfuWitSt witV2Hooks 16#64 128#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      Eq mExt ⋆ cell (t := i32) witV2OutErr 0#32) ⋆ _) mLive0)
  obtain ⟨mPlain, hmPlain'⟩ := hDrop (by fperm hmPlain0 :
    ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      sfCtxMem witV2CtxRaw sfuWitSt 0#64 16#64 128#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      Eq mExt ⋆ cell (t := i32) witV2OutErr 0#32) ⋆ _) mPlain0)
  -- Pure heap invariants on `H_sub` (shared across `SfV2AdPreInv` and `lkDecodeModel.inv`):
  have hMapPin0 : ∀ q, q ∈ [pCi, pQv, pCv, pSort] → sfTcCachesMapRc cs q = 0 ∧ R_pin q = 0 := by
    intro q hq
    have hqNot0 : q ≠ 0#64 ∧ isTaggedScalar q = false := by
      simp at hq; rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨hCi0, hCiNs⟩
      · exact ⟨hQv0, hQvNs⟩
      · exact ⟨hCv0, hCvNs⟩
      · exact ⟨hS0, hSNs⟩
    by_cases h0 : sfTcCachesMapRc cs q = 0 ∧ R_pin q = 0
    · exact h0
    · exfalso
      have hpos : rcSupp (fun x => (rcUnit head x + sfTcCachesMapRc cs x + R_pin x) +
          rcFull (fun _ => 0) (fun _ => 0) x) q := by dsimp only [rcSupp]; omega
      rcases hLive0 q hpos with h0' | hsc | ⟨_, ho⟩
      · exact hqNot0.1 h0'
      · rw [hqNot0.2] at hsc; cases hsc
      · simp [LkHeapMap.empty] at ho
  let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
  let td := LkDecodeTcStateData.init 1#64 0#64
  have hTdBag : td.bag = bagSingle 1#64 := LkDecodeTcStateData.init_bag 1#64 0#64
  have hWf : LkHeapWf H_sub := fun q o hqo => by
    rcases hH_cases q o hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hCi0, hCiNs⟩
    · exact ⟨hQv0, hQvNs⟩
    · exact ⟨hCv0, hCvNs⟩
    · exact ⟨hS0, hSNs⟩
  have hNd : LkHeapNoDanglingH H_sub := fun q o hqo c hc => by
    rcases hH_cases q o hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [witV2CiObj, witV2QvObj, witV2CvObj, witV2SortObj, LkObjPayload.children] at hc
    · subst hc; exact Or.inr (Or.inr ⟨_, hH_qv⟩)
    · subst hc; exact Or.inr (Or.inr ⟨_, hH_cv⟩)
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_s⟩)
    · subst hc; exact Or.inr (Or.inl (by decide))
  have hCsSz : ∀ q o, H_sub q = some o → LkObjCsSzWf o := fun q o hqo _ _ hpay => by
    rcases hH_cases q o hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases hpay <;> simp [witV2CiObj, witV2QvObj, witV2CvObj, witV2SortObj, hsc8]
  have hMpzWf : LkHeapMpzWf H_sub := fun q o _ _ _ _ _ hqo hpay => by
    rcases hH_cases q o hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hpay
  have hMpzLe : LkHeapMpzBoundLe H_sub := fun q o _ _ _ _ _ hqo hpay => by
    rcases hH_cases q o hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hpay
  have hMdata0 := v2w_mdata0 hH_cases
  have hInDeg : lkInDeg H_sub [pCi, pQv, pCv, pSort] pCi = 0 ∧
      lkInDeg H_sub [pCi, pQv, pCv, pSort] pQv = 1 ∧
      lkInDeg H_sub [pCi, pQv, pCv, pSort] pCv = 1 ∧
      lkInDeg H_sub [pCi, pQv, pCv, pSort] pSort = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, witV2CiObj, witV2QvObj, witV2CvObj,
        witV2SortObj, LkObjPayload.children, List.count_cons, List.count_nil,
        beq_eq_false_iff_ne.mpr hCiNeQv.symm, beq_eq_false_iff_ne.mpr hCiNeCv.symm,
        beq_eq_false_iff_ne.mpr hCiNeS.symm, beq_eq_false_iff_ne.mpr hCiNe1.symm]
      rfl
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, witV2CiObj, witV2QvObj, witV2CvObj,
        witV2SortObj, LkObjPayload.children, List.count_cons, List.count_nil,
        beq_self_eq_true, beq_eq_false_iff_ne.mpr hQvNeCv.symm,
        beq_eq_false_iff_ne.mpr hQvNeS.symm, beq_eq_false_iff_ne.mpr hQvNe1.symm]
      rfl
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, witV2CiObj, witV2QvObj, witV2CvObj,
        witV2SortObj, LkObjPayload.children, List.count_cons, List.count_nil,
        beq_self_eq_true, beq_eq_false_iff_ne.mpr hQvNeCv,
        beq_eq_false_iff_ne.mpr hCvNeS.symm, beq_eq_false_iff_ne.mpr hCvNe1.symm]
      rfl
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, witV2CiObj, witV2QvObj, witV2CvObj,
        witV2SortObj, LkObjPayload.children, List.count_cons, List.count_nil,
        beq_self_eq_true, beq_eq_false_iff_ne.mpr hQvNeS,
        beq_eq_false_iff_ne.mpr hCvNeS, beq_eq_false_iff_ne.mpr hSNe1.symm]
      rfl
  let R_tot : BitVec 64 → Nat := fun p =>
    ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit 1#64 p) + bagAdd td.bag rest p) +
      rcFull (rcUnit 1#64) (rcUnit pSort) p
  have hRcPre : LkRcInv H_sub R_tot := by
    refine ⟨[pCi, pQv, pCv, pSort],
      by simp [hCiNeQv, hCiNeCv, hCiNeS, hQvNeCv, hQvNeS, hCvNeS],
      fun q => ⟨fun ⟨o, ho⟩ => by rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
          ⟨rfl, _⟩ <;> simp,
        fun hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl
                     · exact ⟨_, hH_ci⟩
                     · exact ⟨_, hH_qv⟩
                     · exact ⟨_, hH_cv⟩
                     · exact ⟨_, hH_s⟩⟩,
      fun q o hqo => ?_⟩
    rcases hH_cases q o hqo with ⟨hqe, rfl⟩ | ⟨hqe, rfl⟩ | ⟨hqe, rfl⟩ | ⟨hqe, rfl⟩ <;> subst q
    · have ⟨hm, hp⟩ := hMapPin0 pCi (by simp)
      refine Or.inr ⟨?_, by simp [witV2CiObj], by simp [witV2CiObj]⟩
      rw [hInDeg.1]; dsimp only [R_tot, rcFull, rcUnit, rest, bagAdd, bagSingle]
      rw [hTdBag, hm, hp]; simp [witV2CiObj, hCiNe1, hCiNeS, bagSingle]
    · have ⟨hm, hp⟩ := hMapPin0 pQv (by simp)
      refine Or.inr ⟨?_, by simp [witV2QvObj], by simp [witV2QvObj]⟩
      rw [hInDeg.2.1]; dsimp only [R_tot, rcFull, rcUnit, rest, bagAdd, bagSingle]
      rw [hTdBag, hm, hp]; simp [witV2QvObj, hQvNe1, hQvNeS, hCiNeQv.symm, bagSingle]
    · have ⟨hm, hp⟩ := hMapPin0 pCv (by simp)
      refine Or.inr ⟨?_, by simp [witV2CvObj], by simp [witV2CvObj]⟩
      rw [hInDeg.2.2.1]; dsimp only [R_tot, rcFull, rcUnit, rest, bagAdd, bagSingle]
      rw [hTdBag, hm, hp]; simp [witV2CvObj, hCvNe1, hCvNeS, hCiNeCv.symm, bagSingle]
    · have ⟨hm, hp⟩ := hMapPin0 pSort (by simp)
      refine Or.inr ⟨?_, by simp [witV2SortObj], by simp [witV2SortObj]⟩
      rw [hInDeg.2.2.2]; dsimp only [R_tot, rcFull, rcUnit, rest, bagAdd, bagSingle]
      rw [hTdBag, hm, hp]; simp [witV2SortObj, hSNe1, hCiNeS.symm, bagSingle]
  have hRLive : ∀ p, rcSupp R_tot p → LkLiveObjAtH H_sub p := fun p hp => by
    by_cases h1 : p = pSort
    · subst h1; exact Or.inr (Or.inr ⟨_, hH_s⟩)
    · by_cases h2 : p = pCi
      · subst h2; exact Or.inr (Or.inr ⟨_, hH_ci⟩)
      · by_cases h3 : p = 1#64
        · subst h3; exact Or.inr (Or.inl (by decide))
        · have hpos : rcSupp (fun q => (rcUnit head q + sfTcCachesMapRc cs q + R_pin q) +
              rcFull (fun _ => 0) (fun _ => 0) q) p := by
            dsimp only [rcSupp, R_tot, rcFull, rcUnit, rest, bagAdd, bagSingle] at hp ⊢
            rw [hTdBag] at hp; dsimp only [bagSingle] at hp
            simp [h1, h2, h3] at hp; omega
          rcases hLive0 p hpos with h0 | hsc | ⟨_, ho⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hsc)
          · simp [LkHeapMap.empty] at ho
  have hMkPre : ∀ hooks (mT : Mem 64),
      (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
       sfCtxMem witV2CtxRaw sfuWitSt hooks 16#64 128#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
       cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       Eq mExt ⋆ cell (t := i32) witV2OutErr 0#32) mT →
      (SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt witV2CtxRaw hooks 16#64 128#64
        0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty
        (SfV2AccelExtInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Hooks witV2AccelCb
          witV2Actx witV2TcSt witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64
          witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
          [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp)
        (lkHeapMaskTwoZone H_sub) (rcUnit pSort) AllocMap.empty emp ⋆
       cell (t := i32) witV2OutErr 0#32) mT := by
    intro hooks mT hmT
    obtain ⟨mOut, mPre, huO, hdO, hmOut, hmPre⟩ := sep_iff.mp (by fperm hmT :
      (cell (t := i32) witV2OutErr 0#32 ⋆ _) mT)
    obtain ⟨mE, mPre', huE, hdE, hmE, hmPre'⟩ := sep_iff.mp (by fperm hmPre :
      (lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) mPre)
    have hA0 : allocMapUnion
        (allocMapUnion AllocMap.empty (allocMapUnion AllocMap.empty cs.bufLive))
        AllocMap.empty = AllocMap.empty := by
      funext q; simp [allocMapUnion, AllocMap.empty, hCsBufNone q]
    have hEqEmp : emp = Eq (∅ : Mem 64) := funext fun m => propext (emp_iff.trans eq_comm)
    have hmPrePack : (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty
        (allocMapUnion (allocMapUnion AllocMap.empty (allocMapUnion AllocMap.empty cs.bufLive))
          AllocMap.empty) ⋆
        sfCtxMem witV2CtxRaw sfuWitSt hooks 16#64 128#64 0#32 0#32 ⋆
        cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
        cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        Eq mE ⋆ Eq mExt ⋆ Eq ∅) mPre := by
      rw [hA0, ← hEqEmp, sep_emp]
      have h1 := sep_iff.mpr ⟨mE, mPre', huE, hdE, rfl, hmPre'⟩; fperm h1
    rw [sep_comm]; refine sep_iff.mpr ⟨mOut, mPre, huO, hdO, hmOut, ?_⟩
    exact ⟨by decide, by decide, by decide, by decide, Or.inl rfl,
      fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h,
      ∅, mExt, mE, H_sub, H_sub, cs, R_pin, bagAdd td.bag rest, AllocMap.empty, 1#64, 0#64,
      .anonymous, rfl, emp_iff.mpr rfl, fun _ _ h => by simp [AllocMap.empty] at h,
      fun _ _ h => by simp [AllocMap.empty] at h, hv2Ext, hmE,
      fun _ _ h => by simp [AllocMap.empty] at h,
      UnivMpzBoundLeBase.lkHeapStrictSub_refl (fun q o _ _ _ _ _ hqo hpay => by
        rcases hH_cases q o hqo with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpay),
      fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inr rfl,
      hWf, hNd, hMdata0, hMpzWf, hMpzLe, hCsSz, hRcPre, hRLive, hcsWf,
      rfl, by decide, hmPrePack⟩
  -- Build `lkDecodeModel.inv` for `mCb` and `mDisp` directly via `v2w_twoZone_to_decodeInv_exact`:
  let R_cb : Bag := bagAdd td.bag (bagAdd rest (bagSingle pSort))
  have hRcCbEq : ∀ q o, H_sub q = some o →
      o.hdr.rc.toNat = lkInDeg H_sub [pCi, pQv, pCv, pSort] q + R_cb q ∧
      0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31 := fun q o hqo => by
    rcases hH_cases q o hqo with ⟨hqe, rfl⟩ | ⟨hqe, rfl⟩ | ⟨hqe, rfl⟩ | ⟨hqe, rfl⟩ <;> subst q
    · refine ⟨?_, by simp [witV2CiObj], by simp [witV2CiObj]⟩
      rw [hInDeg.1]; dsimp only [R_cb, rest, bagAdd, bagSingle]
      rw [hTdBag]; simp [witV2CiObj, hCiNe1, hCiNeS, bagSingle]
    · refine ⟨?_, by simp [witV2QvObj], by simp [witV2QvObj]⟩
      rw [hInDeg.2.1]; dsimp only [R_cb, rest, bagAdd, bagSingle]
      rw [hTdBag]; simp [witV2QvObj, hQvNe1, hQvNeS, hCiNeQv.symm, bagSingle]
    · refine ⟨?_, by simp [witV2CvObj], by simp [witV2CvObj]⟩
      rw [hInDeg.2.2.1]; dsimp only [R_cb, rest, bagAdd, bagSingle]
      rw [hTdBag]; simp [witV2CvObj, hCvNe1, hCvNeS, hCiNeCv.symm, bagSingle]
    · refine ⟨?_, by simp [witV2SortObj], by simp [witV2SortObj]⟩
      rw [hInDeg.2.2.2]; dsimp only [R_cb, rest, bagAdd, bagSingle]
      rw [hTdBag]; simp [witV2SortObj, hSNe1, hCiNeS.symm, bagSingle]
  have hRcbLive : ∀ q, 0 < R_cb q → LkDecodeLiveAt H_sub q := fun q hq => by
    by_cases h1 : q = pSort
    · subst h1; exact Or.inr (Or.inr ⟨_, hH_s⟩)
    · by_cases h2 : q = pCi
      · subst h2; exact Or.inr (Or.inr ⟨_, hH_ci⟩)
      · by_cases h3 : q = 1#64
        · subst h3; exact Or.inr (Or.inl (by decide))
        · exfalso; dsimp only [R_cb, rest, bagAdd, bagSingle] at hq
          rw [hTdBag] at hq; dsimp only [bagSingle] at hq; simp [h1, h2, h3] at hq
  have hMpzDec : LkDecodeMpzWf H_sub := fun q o _ _ _ _ _ hqo hpay => by
    rcases hH_cases q o hqo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hpay
  obtain ⟨mTZ0, hmSub⟩ :
      ∃ mTZ0,
        (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆ (Eq mExt ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 128#64
           0#32 0#32 1#32 1#32 0#64 0#64 ⋆
         (cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
          cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
          lkKernelDiagMem (witV2Tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
          cell64 (witV2Tc + 104#64) witV2Hooks ⋆
          LkDecodeEnvData.empty.mem (H_sub, AllocMap.empty) witV2DispEnv ⋆
          region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
          cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32))) mTZ0 :=
    hDrop (by fperm hmK4 :
      ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆ (Eq mExt ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 128#64
          0#32 0#32 1#32 1#32 0#64 0#64 ⋆
        (cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
         cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
         lkKernelDiagMem (witV2Tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
         cell64 (witV2Tc + 104#64) witV2Hooks ⋆
         LkDecodeEnvData.empty.mem (H_sub, AllocMap.empty) witV2DispEnv ⋆
         region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
         cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32))) ⋆ _) mK4)
  have hInvEx := v2w_twoZone_to_decodeInv_exact hmSub
    (by simp [hCiNeQv, hCiNeCv, hCiNeS, hQvNeCv, hQvNeS, hCvNeS])
    (fun q => ⟨fun ⟨o, ho⟩ => by rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ <;> simp,
      fun hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl
                   · exact ⟨_, hH_ci⟩
                   · exact ⟨_, hH_qv⟩
                   · exact ⟨_, hH_cv⟩
                   · exact ⟨_, hH_s⟩⟩)
    hRcCbEq hNd hRcbLive hCsSz hMpzDec
  have hmExtSplit : (Eq mExt) mExt →
      ((fun mH => ∃ hits misses rej,
          lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 hits misses rej mH) ⋆
       SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
         witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
         1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
         [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
         (H_sub, AllocMap.empty) td.bag) mExt := fun _ =>
    sep_iff.mpr ⟨mH, mC, huHC.symm, hdHC, ⟨0#64, 0#64, 0#64, hmH⟩, hCtxInv⟩
  have hInvSplit := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtSplit rfl) (by fperm hInvEx)
  obtain ⟨mCb, hmCb⟩ := hDrop (by fperm hInvSplit :
    ((lkDecodeModel.inv sfuWitRt (H_sub, AllocMap.empty) R_cb ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64 128#64
        0#32 0#32 1#32 1#32 0#64 0#64 ⋆
      SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
        witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
        1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
        (H_sub, AllocMap.empty) td.bag) ⋆ _) mTZ0)
  have hEmpBag : LkDecodeEnvData.empty.bag = bagEmpty := rfl
  obtain ⟨mDispOut, hmDispOut⟩ := hDrop (by
    rw [← sep_emp (p := lkDecodeModel.inv sfuWitRt (H_sub, AllocMap.empty) R_cb)] at hInvSplit
    fperm hInvSplit :
    ((lkDecodeModel.inv sfuWitRt (H_sub, AllocMap.empty) R_cb ⋆
      cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
      cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
      lkKernelDiagMem (witV2Tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (witV2Tc + 104#64) witV2Hooks ⋆
      LkDecodeEnvData.empty.mem (H_sub, AllocMap.empty) witV2DispEnv ⋆
      (fun mH => ∃ hits misses rej,
        lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 hits misses rej mH) ⋆
      SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
        witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
        1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
        (H_sub, AllocMap.empty) td.bag ⋆
      emp ⋆ (region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
        cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32)) ⋆ _) mTZ0)
  rw [← bagAdd_empty_left R_cb, ← hEmpBag] at hmDispOut
  exact ⟨pSort, pCi, H_sub, lkHeapMaskTwoZone H_sub, mLive, mPlain, mCb, mDispOut,
    hS0, hSNs, hCi0, rfl, liveExprIn_mask_iff.mpr hSortD.2, hSortD,
    hMkPre witV2Hooks mLive hmLive', hMkPre 0#64 mPlain hmPlain',
    hmCb, hmDispOut⟩

/-! ## 3. Real Compiled V2 Callback Base Environment (`witV2CbBaseΓ`) -/

private def witV2AddSpec {as bs : List Ty} (nm : Sym) (S : Spec as bs) (Γ : Env) : Env :=
  fun f a b xs m Q X =>
    if h : f = nm ∧ a = as ∧ b = bs then
      S (h.2.1 ▸ xs) m (h.2.2 ▸ Q) (fun _ _ _ _ => False)
    else Γ f a b xs m Q X

/-- Concrete X-free base environment supplying the leaf runtime/RO/allocator contracts needed to
lift real compiled `lk_sf_v2_native_bin_cb`, `lk_sf_v2_native_bin5_cb`, `lk_sf_v2_mode_v_cb`,
and `lk_sf_v2_accel_cb` via `sfV2AccelCbEnv_has_*`. -/
public def witV2CbBaseΓ : Env :=
  witV2AddSpec "lk_ro_is_ptr" lkRoIsPtrSpec <|
  witV2AddSpec "lk_ro_obj_tag" lkRoObjTagSpec <|
  witV2AddSpec "lk_ro_ctor_get" lkRoCtorGetSpec <|
  witV2AddSpec "lk_ro_expr_is_ground" lkRoExprIsGroundSpec <|
  witV2AddSpec "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec <|
  witV2AddSpec "lk_ro_nat_to_u64" lkRoNatToU64Spec <|
  witV2AddSpec "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec <|
  witV2AddSpec "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec <|
  witV2AddSpec "lk_name_eq" lkNameEqSpec <|
  witV2AddSpec "c0_mheap_malloc" c0MheapMallocSpec <|
  witV2AddSpec "c0_mheap_free" c0MheapFreeSpec <|
  witV2AddSpec "lk_tc_init" lkTcInitSpec <|
  witV2AddSpec "lk_inc" lkIncSpec <|
  witV2AddSpec "lk_is_scalar" lkIsScalarSpec <|
  witV2AddSpec "lk_nat_from_u64" lkNatFromU64Spec <|
  witV2AddSpec "lk_list_nil" lkSfListNilSpec <|
  witV2AddSpec "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec <|
  witV2AddSpec "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec <|
  witV2AddSpec "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec <|
  (fun _ _ _ _ _ _ _ => False)

private theorem witV2AddSpec_xfree {as bs : List Ty} {nm : Sym} {S : Spec as bs} {Γ : Env}
    (hΓ : EnvXFree Γ) : EnvXFree (witV2AddSpec nm S Γ) := by
  intro f a b xs m Q E E' h; dsimp only [witV2AddSpec] at h ⊢
  by_cases hc : f = nm ∧ a = as ∧ b = bs
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact hΓ f a b xs m Q E E' h

private theorem witV2CbBaseΓ_xfree : EnvXFree witV2CbBaseΓ := by
  unfold witV2CbBaseΓ
  repeat apply witV2AddSpec_xfree
  exact fun _ _ _ _ _ _ _ _ h => h

private theorem witV2AddSpec_here {as bs : List Ty} {nm : Sym} {S : Spec as bs} {Γ : Env}
    (hxf : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    (witV2AddSpec nm S Γ).Has nm S := by
  intro xs m Q X h; dsimp only [witV2AddSpec]
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact hxf xs m Q X h

private theorem witV2AddSpec_there {as bs as' bs' : List Ty} {nm nm' : Sym}
    {S : Spec as bs} {S' : Spec as' bs'} {Γ : Env} (hne : nm' ≠ nm) (h : Γ.Has nm' S') :
    (witV2AddSpec nm S Γ).Has nm' S' := by
  intro xs m Q X hs; dsimp only [witV2AddSpec]
  rw [dite_eq_right (fun hc => hne hc.1)]; exact h xs m Q X hs

private theorem v2w_bot_has {as bs : List Ty} (nm : Sym) :
    witV2CbBaseΓ.Has nm (fun _ _ _ _ => False : Spec as bs) := fun _ _ _ _ h => False.elim h

private theorem v2w_bot_mono {as bs : List Ty} :
    SpecMono (fun _ _ _ _ => False : Spec as bs) := fun _ _ _ _ _ _ h _ => False.elim h

private theorem v2w_missPsi_mono :
    ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') →
      sfMissCodeSpecEnv p a b xs m P1 E1 → sfMissCodeSpecEnv p a b xs m P2 E2 := by
  intro p a b xs m Q1 Q2 _ _ hQ _ h
  dsimp only [sfMissCodeSpecEnv] at h ⊢
  split at h
  · rename_i hb; subst hb; exact hQ _ _ h
  · exact False.elim h

private theorem v2w_missPsi_specMono : ∀ p a b, SpecMono (sfMissCodeSpecEnv p a b) := by
  intro p a b xs m Q1 Q2 _ _ h hQ
  dsimp only [sfMissCodeSpecEnv] at h ⊢
  split at h
  · rename_i hb; subst hb; exact hQ _ _ h
  · exact False.elim h

private theorem v2w_natFromU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt0, n0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n0.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨a, b, c, d, hm0, hk⟩
    exact ⟨a, b, c, d, hm0, fun p m' ho => hi _ _ (hk p m' ho)⟩

private def v2wNullEnvCbSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_, wctx, _, _, ()) m Q _ => (∃ R0, (cell64 wctx 0#64 ⋆ R0) m) ∧ Q (0#64, ()) m

private def v2wNullEnvCb5Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (_, wctx, _, _, _, ()) m Q _ => (∃ R0, (cell64 wctx 0#64 ⋆ R0) m) ∧ Q (0#64, ()) m

private theorem v2wNullEnvCbSpec_mono : SpecMono v2wNullEnvCbSpec :=
  fun _ _ _ _ _ _ ⟨h1, hQ⟩ hi => ⟨h1, hi _ _ hQ⟩

private theorem v2wNullEnvCb5Spec_mono : SpecMono v2wNullEnvCb5Spec :=
  fun _ _ _ _ _ _ ⟨h1, hQ⟩ hi => ⟨h1, hi _ _ hQ⟩

private theorem v2w_whnf_env_cell {wctx envP a1 a2 a3 a4 a5 a6 a7 : BitVec 64}
    {b1 b2 b3 b4 : BitVec 32} {c1 c2 : BitVec 64} {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP a1 a2 a3 a4 a5 a6 a7
      b1 b2 b3 b4 c1 c2 ⋆ B ⋆ C ⋆ D) m) : ∃ R0, (cell64 wctx envP ⋆ R0) m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h
  exact ⟨A ⋆ cell64 (wctx + 8#64) a1 ⋆ cell64 (wctx + 16#64) a2 ⋆ cell64 (wctx + 24#64) a3 ⋆
    cell64 (wctx + 32#64) a4 ⋆ cell64 (wctx + 40#64) a5 ⋆ cell64 (wctx + 48#64) a6 ⋆
    cell64 (wctx + 56#64) a7 ⋆ cell (t := i32) (wctx + 64#64) b1 ⋆
    cell (t := i32) (wctx + 68#64) b2 ⋆ cell (t := i32) (wctx + 72#64) b3 ⋆
    cell (t := i32) (wctx + 76#64) b4 ⋆ cell64 (wctx + 80#64) c1 ⋆
    cell64 (wctx + 88#64) c2 ⋆ B ⋆ C ⋆ D, by fperm h⟩

private theorem v2w_cb_null_has :
    (foldFnEnv witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ lkSfV2CbPreAccel_fns).Has
      "lk_sf_v2_native_bin_cb" v2wNullEnvCbSpec ∧
    (foldFnEnv witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ lkSfV2CbPreAccel_fns).Has
      "lk_sf_v2_native_bin5_cb" v2wNullEnvCb5Spec ∧
    (foldFnEnv witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ lkSfV2CbPreAccel_fns).Has
      "lk_sf_v2_mode_v_cb" v2wNullEnvCbSpec := by
  have hIp : witV2CbBaseΓ.Has "lk_ro_is_ptr" lkRoIsPtrSpec := by
    unfold witV2CbBaseΓ; exact witV2AddSpec_here (fun _ _ _ _ h => h)
  have hTg : witV2CbBaseΓ.Has "lk_ro_obj_tag" lkRoObjTagSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hGt : witV2CbBaseΓ.Has "lk_ro_ctor_get" lkRoCtorGetSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hGd : witV2CbBaseΓ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hEn : witV2CbBaseΓ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hNu : witV2CbBaseΓ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hSl : witV2CbBaseΓ.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hSc : witV2CbBaseΓ.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hNe : witV2CbBaseΓ.Has "lk_name_eq" lkNameEqSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hMal : witV2CbBaseΓ.Has "c0_mheap_malloc" c0MheapMallocSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hFree : witV2CbBaseΓ.Has "c0_mheap_free" c0MheapFreeSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hInit : witV2CbBaseΓ.Has "lk_tc_init" lkTcInitSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hInc : witV2CbBaseΓ.Has "lk_inc" lkIncSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hIsSc : witV2CbBaseΓ.Has "lk_is_scalar" lkIsScalarSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hNat : witV2CbBaseΓ.Has "lk_nat_from_u64" lkNatFromU64Spec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hNil : witV2CbBaseΓ.Has "lk_list_nil" lkSfListNilSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hMkLit : witV2CbBaseΓ.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hMkRes : witV2CbBaseΓ.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hMkProd : witV2CbBaseΓ.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec := by
    unfold witV2CbBaseΓ
    repeat (first | exact witV2AddSpec_here (fun _ _ _ _ h => h)
                  | apply witV2AddSpec_there (by decide))
  have hNb4Has := sfV2AccelCbEnv_has_native_bin_cb witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ
    witV2CbBaseΓ_xfree v2w_missPsi_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono
    v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_natFromU64_mono lkDecMkNatLitSpec_mono
    v2w_bot_mono v2w_natFromU64_mono lkDecMkNatLitSpec_mono v2w_bot_mono
    hIp hTg hGt hGd hEn hNu hSl hSc hIsSc (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _)
    (v2w_bot_has _) hMal hFree hInit (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _)
    hNat hNat hInc (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _) hNil hMkLit hMkLit
  have hNb5Has := sfV2AccelCbEnv_has_native_bin5_cb witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ
    witV2CbBaseΓ_xfree v2w_missPsi_specMono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono
    v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono
    hIp hTg hGt hGd hEn hNu hSl hSc hNe (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _)
    (v2w_bot_has _) hMal hFree hInit (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _)
    hNat hInc (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _) hNil hMkLit
  have hMvHas := sfV2AccelCbEnv_has_mode_v_cb witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ
    witV2CbBaseΓ_xfree v2w_missPsi_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono
    v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_bot_mono v2w_natFromU64_mono
    lkDecMkNatLitSpec_mono v2w_bot_mono (v2w_bot_has _) (v2w_bot_has _) (v2w_bot_has _)
    (v2w_bot_has _) (v2w_bot_has _) hMal hFree hInit (v2w_bot_has _) (v2w_bot_has _)
    (v2w_bot_has _) hInc (v2w_bot_has _) hIsSc hNat (v2w_bot_has _) hNil hMkLit hMkRes hMkProd
  refine ⟨fun (rt, wctx, e, nbCtx, ()) m Q X ⟨⟨R0, hR⟩, hQ⟩ =>
      hNb4Has (rt, wctx, e, nbCtx, ()) m Q X (by
        dsimp only [lkSfV2NativeBinCbSpec]
        by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nbCtx = 0#64 ∨ e = 0#64
        · rw [ite_eq_left h0]; exact hQ
        · rw [ite_eq_right h0]
          exact ⟨0#64, 0#64, R0, by rwa [ite_eq_left rfl, sep_emp],
            by rw [ite_eq_left (Or.inl rfl)]; exact hQ⟩),
    fun (rt, wctx, e, nbCtx, evNm, ()) m Q X ⟨⟨R0, hR⟩, hQ⟩ =>
      hNb5Has (rt, wctx, e, nbCtx, evNm, ()) m Q X (by
        dsimp only [lkSfV2NativeBin5CbSpec]
        by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nbCtx = 0#64 ∨ e = 0#64 ∨ evNm = 0#64
        · rw [ite_eq_left h0]; exact hQ
        · rw [ite_eq_right h0]
          exact ⟨0#64, 0#64, R0, by rwa [ite_eq_left rfl, sep_emp],
            by rw [ite_eq_left (Or.inl rfl)]; exact hQ⟩),
    fun (rt, wctx, e, mctx, ()) m Q X ⟨⟨R0, hR⟩, hQ⟩ =>
      hMvHas (rt, wctx, e, mctx, ()) m Q X (by
        dsimp only [lkSfModeVCbSpec]
        by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ mctx = 0#64 ∨ e = 0#64
        · rw [ite_eq_left h0]; exact hQ
        · rw [ite_eq_right h0]
          exact ⟨0#64, 0#64, R0, by rwa [ite_eq_left rfl, sep_emp],
            by rw [ite_eq_left (Or.inl rfl)]; exact hQ⟩)⟩

/-! ## 4. Master `0`-Hypothesis (`isForall = false`) V2 Accel & TC Adapters Witness -/

/-- **Wave-E6 Master `0`-Hypothesis (`isForall = false`) V2 Accel & TC Adapters Witness:**
zero-hypothesis concrete finite-`Mem 64` non-vacuity certification exercising:
1. ALL `4` V2 TC adapters (`lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`,
   `lk_sf_v2_ad_is_def_eq`) with **LIVE `hooks = 0x60000#64 ≠ 0#64`** &
   **`pAccelCb = 0x80000100#64 ≠ 0#64`** (`Ψ = sfMissCodeSpecEnv`, `outErr = 0x602E8#64 ≠ 0#64`)
   over `sfV2AdTcEnv witV2Ro sfMissCodeSpecEnv (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB)
   (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` (MR 128 `SfL2BudgetApi`, `<= 8 MiB`, `M = 0`,
   `fl = 128`, framing concrete `SfV2AccelExtInv` on `pSort = Sort 0`, `lps = []`, `lkEnvEmpty`);
2. ALL `4` V2 TC adapters in plain-v2Ext mode (`hooks = 0#64`) via `lkSfV2Ad4_budgetApi_plain_v2Ext`
   framing concrete `SfV2AccelExtInv`;
3. Real compiled `lk_sf_v2_accel_cb` (`sfV2AccelCbEnv witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ`) via
   `lkSfV2AccelCb_total_safe` on concrete `SfV2AccelCtxInv` (`e = pSort`, `envP = 0#64` null-env
   miss path exercising compiled `lk_sf_v2_native_bin_cb`, `lk_sf_v2_native_bin5_cb`, and
   `lk_sf_v2_mode_v_cb`);
4. Live-hook `lk_tc_accel_dispatch` (`lkTcAccelDispatch_v2_reachExtEnv_ok` +
   `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok`) on concrete `Mem 64` (`hooks = 0x60000#64 ≠ 0#64`,
   `pAccelCb = 0x80000100#64 ≠ 0#64`, `envP = 0x60400#64 ≠ 0#64`, `e = pSort`,
   `Ψ = sfMissCodeSpecEnv`). -/
public theorem sfV2AccelTcSafe_zero_hyp_witness :
    let witV2Hooks   : BitVec 64 := 0x60000#64; let witV2TcSt    : BitVec 64 := 0x60030#64
    let witV2HkCfg   : BitVec 64 := 0x60108#64; let witV2MvTrig  : BitVec 64 := 0x60128#64
    let witV2Mctx    : BitVec 64 := 0x60158#64; let witV2NbTrig  : BitVec 64 := 0x601C0#64
    let witV2NbCtx   : BitVec 64 := 0x601F8#64; let witV2Actx    : BitVec 64 := 0x60260#64
    let witV2Tbl     : BitVec 64 := 0x60270#64; let witV2SingH   : BitVec 64 := 0x60298#64
    let witV2Pins    : BitVec 64 := 0x602A0#64; let witV2CtxRaw  : BitVec 64 := 0x602C0#64
    let witV2OutErr  : BitVec 64 := 0x602E8#64; let witV2Wctx    : BitVec 64 := 0x602F0#64
    let witV2Tc      : BitVec 64 := 0x60350#64; let witV2DispSt  : BitVec 64 := 0x603C8#64
    let witV2DispEnv : BitVec 64 := 0x60400#64; let witV2AccelCb : BitVec 64 := 0x80000100#64
    let witV2ExecPtr : BitVec 64 := 0x800001B0#64
    let ΓAd := sfV2AdTcEnv witV2Ro sfMissCodeSpecEnv
      (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB) (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    let ΓCb := sfV2AccelCbEnv witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ
    4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ sfBudgetWitM0PlainMaxB ∧
    sfBudgetWitM0PlainMaxB ≤ 8 * 1024 * 1024 ∧
    ∃ (pSort pCi : BitVec 64) (H_sub H : LkHeapMap) (mLive mPlain mCb mDisp : Mem 64),
      let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
      let v2Ext := SfV2AccelExtInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Hooks witV2AccelCb
        witV2Actx witV2TcSt witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64
        witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp
      let preLive := SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt witV2CtxRaw witV2Hooks
        16#64 128#64 0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty v2Ext
      let prePlain := SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt witV2CtxRaw 0#64
        16#64 128#64 0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty v2Ext
      let R0 := rcUnit pSort
      witV2Hooks ≠ 0#64 ∧ witV2AccelCb ≠ 0#64 ∧ witV2OutErr ≠ 0#64 ∧
      pSort ≠ 0#64 ∧ pCi ≠ 0#64 ∧ LiveExprIn H pSort (.sort .zero) ∧
      (preLive H R0 AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr 0#32) mLive ∧
      (prePlain H R0 AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr 0#32) mPlain ∧
      -- (1) Live-hook (`hooks ≠ 0#64`) ALL 4 V2 TC adapters over MR 128 `SfL2BudgetApi`:
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, 1#64, witV2OutErr, ()) mLive
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) ∧
          (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) witV2OutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, 0#64, witV2OutErr, ()) mLive
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) ∧
          (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) witV2OutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, witV2OutErr, ()) mLive
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H',
          MsStep (rcUnit 1#64) R0 H H' ∧
          (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, pSort, witV2OutErr, ()) mLive
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H',
          MsStep (rcUnit 1#64) R0 H H' ∧
          (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      -- (2) Plain-v2Ext (`hooks = 0#64`) ALL 4 V2 TC adapters via `lkSfV2Ad4_budgetApi_plain_v2Ext`
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, 1#64, witV2OutErr, ()) mPlain
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) ∧
          (prePlain H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) witV2OutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, 0#64, witV2OutErr, ()) mPlain
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) ∧
          (prePlain H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) witV2OutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, witV2OutErr, ()) mPlain
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H',
          MsStep (rcUnit 1#64) R0 H H' ∧
          (prePlain H' R0 AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (witV2CtxRaw, sfuWitEnvP, 0#32, pSort, pSort, witV2OutErr, ()) mPlain
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H',
          MsStep (rcUnit 1#64) R0 H H' ∧
          (prePlain H' R0 AllocMap.empty emp ⋆ cell (t := i32) witV2OutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      -- (3) Real compiled `lk_sf_v2_accel_cb` via `lkSfV2AccelCb_total_safe`:
      ΓCb "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
        (sfuWitRt, witV2Wctx, pSort, witV2Actx, ()) mCb
        (fun (rawR, ()) m' => ∃ werr' st' ex' hBag',
          LkDecodePreservesOn (H_sub, AllocMap.empty) st' (bagAdd rest (bagSingle pSort))
            (fun q => q = witV2TcSt ∨ q = witV2Wctx ∨ False ∨ ∀ (mF : Mem 64), emp mF → q ∈ mF) ∧
          (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
            isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) ∧
          (lkDecodeModel.inv sfuWitRt st'
              (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
                (bagAdd hBag' (bagAdd rest (bagSingle pSort))))) ⋆
            TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64
              128#64 werr' 0#32 1#32 1#32 0#64 0#64 ⋆
            SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
              witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
              1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
              [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
              st' hBag') m') (fun _ _ _ _ => False) ∧
      -- (4) Live-hook `lk_tc_accel_dispatch` via `lkTcAccelDispatch_v2_reachExtEnv_ok`:
      lkCps (lkTcAccelDispatchSpec sfMissCodeSpecEnv) (witV2Tc, pSort, ())
        (fun (res, ()) m' =>
          ∃ (curErr' : BitVec 32) (envData' : LkDecodeEnvData) (st' : DecodeSt) (ex' hBag' : Bag),
          (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
            isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) ∧
          (lkDecodeModel.inv sfuWitRt st'
              (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
                (bagAdd envData'.bag (bagAdd hBag' (bagAdd rest (bagSingle pSort)))))) ⋆
            cell64 witV2Tc witV2DispSt ⋆ cell64 witV2DispSt sfuWitRt ⋆
            cell64 (witV2DispSt + 16#64) witV2DispEnv ⋆ cell64 (witV2Tc + 64#64) 128#64 ⋆
            lkKernelDiagMem (witV2Tc + 72#64) curErr' 0#32 0#64 0#64 0#64 ⋆
            cell64 (witV2Tc + 104#64) witV2Hooks ⋆ envData'.mem st' witV2DispEnv ⋆
            (fun mH => ∃ hits' misses' rej',
              lkAccelHooksMem witV2Hooks witV2AccelCb witV2Actx 0#32 1#32 hits' misses' rej' mH) ⋆
            SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
              witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
              1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
              [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
              st' hBag' ⋆
            emp ⋆ (region (witV2Tc + 8#64) 56 ⋆ region (witV2Tc + 112#64) 8 ⋆
              cell64 (witV2DispSt + 8#64) 0#64 ⋆ region (witV2DispSt + 24#64) 32)) m') mDisp := by
  refine ⟨by decide, by decide, ?_⟩
  obtain ⟨pSort, pCi, H_sub, H, mLive, mPlain, mCb, mDisp,
    hS0, hSNs, hCi0, hHmask, hLiveS, hDenS, hmLive, hmPlain, hmCb, hmDisp⟩ := v2w_build_state
  let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
  let v2Ext := SfV2AccelExtInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Hooks witV2AccelCb
    witV2Actx witV2TcSt witV2HkCfg witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64
    witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
    [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp
  have hApi := sfBudgetWitApi (stepCost := 1024) (minFloor := 4096)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  have hReachS : RcReachMs (rcUnit 1#64) (rcUnit pSort) H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcUnit]; simp)
  have hReachLp : HeapReach H (rcSupp (rcUnit 1#64)) 1#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcUnit]; simp)
  have hAccLive : ∀ {safety : BitVec 32} tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr,
      witV2Hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt tcRaw witV2Hooks safety lkEnvEmpty
          (rcUnit 1#64) htc8 hrtNe henvNe hmGe hRecAr)
        sfMissCodeSpecEnv (AllocMap.empty.insert tcRaw tcCap) v2Ext :=
    fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
      sfMemSafeAccelReachExtOk_v2Ext_of_cb witV2Ro [bvSolveVerifiedBin]
        (sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt tcRaw witV2Hooks _ lkEnvEmpty
          (rcUnit 1#64) htc8 hrtNe henvNe hmGe hRecAr)
        sfMissCodeSpecEnv (AllocMap.empty.insert tcRaw tcCap) hHk0 (by decide)
        (fun _ _ _ _ hQ => hQ)
  have hRawOrig : ∀ q c, AllocMap.empty q = some c →
      q = sfuWitSt ∨ ∀ Hx mE, lkEnvLiveMemVerCov Hx (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty mE →
        q ∈ mE := fun _ _ h => by simp [AllocMap.empty] at h
  have hPlain4 := lkSfV2Ad4_budgetApi_plain_v2Ext hApi witV2Ro [bvSolveVerifiedBin]
    sfMissCodeSpecEnv (Env.le_refl _) (by decide) sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt
    witV2CtxRaw 16#64 128#64 witV2Hooks witV2AccelCb witV2Actx witV2TcSt witV2HkCfg witV2MvTrig
    witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH 1#64 1#64 0#64 0#64 0#64
    0#64 pSort pSort pSort witV2ExecPtr [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest
    AllocMap.empty emp 0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty hRawOrig
  -- (3) Lift `lk_sf_v2_{native_bin,native_bin5,mode_v}_cb` on `witV2CbBaseΓ`:
  obtain ⟨hNb4Null, hNb5Null, hMvNull⟩ := v2w_cb_null_has
  let Q_cb : Post [i64] := fun (rawR, ()) m' => ∃ werr' st' ex' hBag',
    LkDecodePreservesOn (H_sub, AllocMap.empty) st' (bagAdd rest (bagSingle pSort))
      (fun q => q = witV2TcSt ∨ q = witV2Wctx ∨ False ∨ ∀ (mF : Mem 64), emp mF → q ∈ mF) ∧
    (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
      isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) ∧
    (lkDecodeModel.inv sfuWitRt st'
        (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
          (bagAdd hBag' (bagAdd rest (bagSingle pSort))))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem witV2Wctx 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        128#64 werr' 0#32 1#32 1#32 0#64 0#64 ⋆
      SfV2AccelCtxInv witV2Ro [bvSolveVerifiedBin] sfuWitRt witV2Actx witV2TcSt witV2HkCfg
        witV2MvTrig witV2Mctx witV2NbTrig witV2NbCtx witV2Pins 1#64 witV2Tbl witV2SingH
        1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort witV2ExecPtr
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] (bagAdd rest (bagSingle pSort))
        st' hBag') m'
  have hCbSafe : sfV2AccelCbEnv witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (sfuWitRt, witV2Wctx, pSort, witV2Actx, ()) mCb Q_cb (fun _ _ _ _ => False) := by
    refine lkSfV2AccelCb_total_safe witV2Ro sfMissCodeSpecEnv witV2CbBaseΓ witV2CbBaseΓ_xfree
      (envP := 0#64) (envData := LkDecodeEnvData.empty) (F := emp)
      v2wNullEnvCbSpec_mono v2wNullEnvCb5Spec_mono v2wNullEnvCbSpec_mono
      hNb4Null hNb5Null hMvNull
      (fun st0 hBag0 envD0 m0 Q0 _ hm0 hK =>
        ⟨v2w_whnf_env_cell hm0,
         hK 0#64 0#32 envD0 st0 bagEmpty hBag0 m0 (LkDecodePreservesOn.refl _ _ _)
           (fun h => absurd rfl h) (Or.inl rfl) (fun h => absurd rfl h)
           (by simpa [bagAdd_empty_left] using hm0)⟩)
      (fun st0 ex0 hBag0 envD0 m0 Q0 _ hm0 hK =>
        ⟨v2w_whnf_env_cell hm0,
         hK 0#64 0#32 envD0 st0 bagEmpty hBag0 m0 (LkDecodePreservesOn.refl _ _ _)
           (fun h => absurd rfl h) (Or.inl rfl) (fun h => absurd rfl h)
           (by simpa [bagAdd_empty_left] using hm0)⟩)
      (fun st0 ex0 hBag0 envD0 m0 Q0 _ hm0 hK =>
        ⟨v2w_whnf_env_cell hm0,
         hK 0#64 0#32 envD0 st0 bagEmpty hBag0 m0 (LkDecodePreservesOn.refl _ _ _)
           (fun h => absurd rfl h) (Or.inl rfl) (fun h => absurd rfl h)
           (by simpa [bagAdd_empty_left] using hm0)⟩)
      (fun h => absurd rfl h)
      (by simp only [↓reduceIte, bagAdd_empty_left, sep_emp]; exact hmCb)
      (fun rawR werr' _ st' ex' hBag' m' hpr _ hRes _ hm' =>
        ⟨werr', st', ex', hBag',
         hpr.mono (fun _ h => h) (fun q hq => by
           rcases hq with h | h | h | h
           · exact Or.inl h
           · exact Or.inr (Or.inl h)
           · exact False.elim h
           · exact Or.inr (Or.inr (Or.inr h))), hRes,
         by simp only [↓reduceIte, bagAdd_empty_left, sep_emp] at hm'; exact hm'⟩)
  -- (4) Live-hook `lk_tc_accel_dispatch` via `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok`:
  have hEnvOk := lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok witV2Ro [bvSolveVerifiedBin]
    sfMissCodeSpecEnv (rt := sfuWitRt) (hooks := witV2Hooks) (pAccelCb := witV2AccelCb)
    (actx := witV2Actx) (tcSt := witV2TcSt) (hkCfg := witV2HkCfg) (mvTrig := witV2MvTrig)
    (mctx := witV2Mctx) (nbTrig := witV2NbTrig) (nbCtx := witV2NbCtx) (pins := witV2Pins)
    (np := 1#64) (tbl := witV2Tbl) (singH := witV2SingH) (rsl := 1#64) (ev := 1#64)
    (roH := 0#64) (pm := 0#64) (cw := 0#64) (cs := 0#64) (sbaH := pSort) (zbaH := pSort)
    (u64H := pSort) (pExec := witV2ExecPtr) (pes := [(1#64, pCi, 0#32, 0#32, 0#64)])
    (mvM := witV2MvBlob) (shWords := [0#64]) (restExt := rest) (rawOuter := AllocMap.empty)
    (F_outer := emp)
    (fun envP _ _ _ _ envData st0 R_rest hBag0 _ m0 Q0 hES hm0 hK =>
      hK 0#64 0#32 envData st0 bagEmpty hBag0 m0 (LkDecodePreservesOn.refl _ _ _)
        (fun h => let ⟨a, b⟩ := hES h; ⟨a, b, rfl⟩) (Or.inl rfl) (fun h => absurd rfl h)
        (by simpa [bagAdd_empty_left] using hm0))
  have hOutNe : (0x602E8#64 : BitVec 64) ≠ 0#64 := by decide
  have hLpNil : UnivHeapDen.LiveLpsIn H 1#64 [] := rfl
  have hmLiveI := sep_mono_r
    (Q' := if (0x602E8#64 : BitVec 64) = 0#64 then emp else cell (t := i32) 0x602E8#64 0#32)
    (fun _ h => by rw [ite_eq_right hOutNe]; exact h) hmLive
  have hmPlainI := sep_mono_r
    (Q' := if (0x602E8#64 : BitVec 64) = 0#64 then emp else cell (t := i32) 0x602E8#64 0#32)
    (fun _ h => by rw [ite_eq_right hOutNe]; exact h) hmPlain
  refine ⟨pSort, pCi, H_sub, H, mLive, mPlain, mCb, mDisp,
    by decide, by decide, by decide, hS0, hCi0, hLiveS, hmLive, hmPlain,
    lkSfV2AdCheck_budgetApi_rawExt (M := 0) (extInv := v2Ext) hApi witV2Ro sfMissCodeSpecEnv
      (Env.le_refl _) (fun hle h => sfV2AccelExtInv_mono h hle)
      (fun h => sfV2AccelExtInv_framed h) (by decide) hAccLive hRawOrig hmLiveI hLiveS hReachS
      hLpNil hReachLp
      (fun r errOut H' m' hst hr hm' =>
        ⟨errOut, H', hst, hr, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    lkSfV2AdEnsureSort_budgetApi_rawExt (M := 0) (extInv := v2Ext) hApi witV2Ro sfMissCodeSpecEnv
      (Env.le_refl _) (fun hle h => sfV2AccelExtInv_mono h hle)
      (fun h => sfV2AccelExtInv_framed h) (by decide) hAccLive hRawOrig hmLiveI hLiveS hReachS
      (Or.inl rfl) (Or.inl rfl)
      (fun r errOut H' m' hst hr hm' =>
        ⟨errOut, H', hst, hr, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    lkSfV2AdIsProp_budgetApi_rawExt (M := 0) (extInv := v2Ext) hApi witV2Ro sfMissCodeSpecEnv
      (Env.le_refl _) (fun hle h => sfV2AccelExtInv_mono h hle)
      (fun h => sfV2AccelExtInv_framed h) (by decide) hAccLive hRawOrig hmLiveI hLiveS hReachS
      (fun ret errOut H' m' hb hst hm' =>
        ⟨hb, errOut, H', hst, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    lkSfV2AdIsDefEq_budgetApi_rawExt (M := 0) (extInv := v2Ext) hApi witV2Ro sfMissCodeSpecEnv
      (Env.le_refl _) (fun hle h => sfV2AccelExtInv_mono h hle)
      (fun h => sfV2AccelExtInv_framed h) (by decide) hAccLive hRawOrig hmLiveI hLiveS hReachS
      hLiveS hReachS
      (fun ret errOut H' m' hb hst hm' =>
        ⟨hb, errOut, H', hst, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    hPlain4.1 hmPlainI hLiveS hReachS hLpNil hReachLp
      (fun r errOut H' m' hst hr hm' =>
        ⟨errOut, H', hst, hr, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    hPlain4.2.1 hmPlainI hLiveS hReachS (Or.inl rfl) (Or.inl rfl)
      (fun r errOut H' m' hst hr hm' =>
        ⟨errOut, H', hst, hr, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    hPlain4.2.2.1 hmPlainI hLiveS hReachS
      (fun ret errOut H' m' hb hst hm' =>
        ⟨hb, errOut, H', hst, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    hPlain4.2.2.2 hmPlainI hLiveS hReachS hLiveS hReachS
      (fun ret errOut H' m' hb hst hm' =>
        ⟨hb, errOut, H', hst, by rw [ite_eq_right hOutNe] at hm'; exact hm'⟩),
    hCbSafe,
    lkTcAccelDispatch_v2_reachExtEnv_ok witV2Ro [bvSolveVerifiedBin] sfMissCodeSpecEnv
      (envP := witV2DispEnv) (envData := LkDecodeEnvData.empty) (R_rest := bagSingle pSort)
      (by decide) (by decide) hEnvOk (fun _ _ => ⟨.sort .zero, hDenS⟩)
      (fun _ => ⟨UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty _ witV2DispEnv (by decide),
        fun h => absurd rfl h⟩)
      (by simp only [show witV2DispEnv ≠ 0#64 by decide, ↓reduceIte]; exact hmDisp)
      (fun res curErr' envData' st' ex' hBag' m' _ _ hRes hm' =>
        ⟨curErr', envData', st', ex', hBag', hRes,
         by simp only [show witV2DispEnv ≠ 0#64 by decide, ↓reduceIte] at hm'; exact hm'⟩)⟩

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfV2AccelTcSafe_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- 100% direct `#assert_std3` on EVERY public declaration:
#assert_std3 witV2Ro
#assert_std3 witV2MvBlob
#assert_std3 witV2CbBaseΓ
#assert_std3 sfV2AccelTcSafe_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeWitness
