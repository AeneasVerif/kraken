/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: Full Aligned Loop, File & Mode-V+JIT Safety
(`SingleFile/UnivV2LoopAlignDriverLoop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2AlignCheckDeclsHooksMvSafe`: walks `lkSfCheckDeclsHooksSpec` (`c0_mheap_malloc` `216` B →
   `lkTwoZoneExt_tcStateInit` → decl loop via `v2AlignMvDeclStepSafe` →
   `lkTwoZoneExt_tcStateDestroy` → `c0_mheap_free`).
2. `v2AlignCheckFileFromEmptyMvSafe`: walks `lkSfCheckFileFromEmptySpec` (`c0_mheap_malloc` `64` B →
   `sfEnvInitSpec` → `v2AlignCheckDeclsHooksMvSafe` → `lkTwoZoneExt_envDestroy` →
   `c0_mheap_free`).
3. `v2AlignCheckFileModeVWithJitSafe`: walks `lkSfV2CheckFileModeVWithJitSpec` (`tblCnt = 1#64`,
   `c0_mheap_malloc` `632` B → `lkTwoZoneExt_tcStateInit` → `lkCpp0AccelHooksInitSpec` →
   `v2AlignCheckFileFromEmptyMvSafe` → `outHits` write → `lkTwoZoneExt_tcStateDestroy` →
   `c0_mheap_free`) preserving `Eq mTbl` and exact `LkTwoZoneExtInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Kernel KernelV2 SimpleInductV2 Wp Wp2 NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpDecode FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2EnvRecArityOk v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivAddIndTotalSafeBase (lkDecodeTcStateData_preserve_on)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep
open UnivV2DriverWpLoop hiding lkSfV2AccelCtxMem
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverLoop leaked arch imports: {arch.toList}"

/-! ## 0. Private Region & `AllocMap` Helpers -/

private theorem lp_cell64_of_region8 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := 1) (by decide)
    (R := emp) (by rw [sep_emp]; simpa using h)
  rcases vs with _ | ⟨v, _ | _⟩ <;> try (simp at hlen)
  simp only [array64_cons, array64_nil, sep_emp] at hm; exact ⟨v, hm⟩

private theorem lp_cell32_of_region4 {a : BitVec 64} {m : Mem 64} (h : region a 4 m) :
    ∃ v : BitVec 32, cell (t := i32) a v m :=
  region_to_cell_bits (b := 4) h

private theorem lp_array64_of_region {a : BitVec 64} (n : Nat) (hfit : n * 8 ≤ 2 ^ 64) {m : Mem 64}
    (h : region a (n * 8) m) : ∃ vs : List (BitVec 64), vs.length = n ∧ array64 a vs m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := n) hfit (R := emp)
    (by rw [sep_emp]; exact h)
  rw [sep_emp] at hm; exact ⟨vs, hlen, hm⟩

private theorem lp_region416_to_mvBlkMid {blk : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (blk + 216#64) 416 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
      (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64)
      (nt0 nt1 nt2 nt3 nt4 nt5 nt6 : BitVec 64)
      (nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 : BitVec 64)
      (a0 a1 sh0 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
       region (blk + 400#64) 48 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64)
         nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
       lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆
       array64 (blk + 624#64) [sh0] ⋆ R) m := by
  have h1 := dl_region_split (p := blk + 216#64) (n1 := 32) (n2 := 384) (n := 416)
    (by decide) (by decide) hm
  rw [show blk + 216#64 + BitVec.ofNat 64 32 = blk + 248#64 by bv_omega] at h1
  have h2 := dl_region_split (p := blk + 248#64) (n1 := 48) (n2 := 336) (n := 384)
    (by decide) (by decide) (by fperm h1)
  rw [show blk + 248#64 + BitVec.ofNat 64 48 = blk + 296#64 by bv_omega] at h2
  have h3 := dl_region_split (p := blk + 296#64) (n1 := 104) (n2 := 232) (n := 336)
    (by decide) (by decide) (by fperm h2)
  rw [show blk + 296#64 + BitVec.ofNat 64 104 = blk + 400#64 by bv_omega] at h3
  have h4 := dl_region_split (p := blk + 400#64) (n1 := 48) (n2 := 184) (n := 232)
    (by decide) (by decide) (by fperm h3)
  rw [show blk + 400#64 + BitVec.ofNat 64 48 = blk + 448#64 by bv_omega] at h4
  have h5 := dl_region_split (p := blk + 448#64) (n1 := 56) (n2 := 128) (n := 184)
    (by decide) (by decide) (by fperm h4)
  rw [show blk + 448#64 + BitVec.ofNat 64 56 = blk + 504#64 by bv_omega] at h5
  have h6 := dl_region_split (p := blk + 504#64) (n1 := 104) (n2 := 24) (n := 128)
    (by decide) (by decide) (by fperm h5)
  rw [show blk + 504#64 + BitVec.ofNat 64 104 = blk + 608#64 by bv_omega] at h6
  have h7 := dl_region_split (p := blk + 608#64) (n1 := 16) (n2 := 8) (n := 24)
    (by decide) (by decide) (by fperm h6)
  rw [show blk + 608#64 + BitVec.ofNat 64 16 = blk + 624#64 by bv_omega] at h7
  -- Split each sub-region into its struct fields!
  obtain ⟨mCfg, mR1, hu1, hd1, hCfg, hR1⟩ := sep_iff.mp (by fperm h7 : (region (blk + 216#64) 32 ⋆
    _) m)
  obtain ⟨vc, hvcL, hvc⟩ := lp_array64_of_region 4 (by decide) hCfg
  rcases vc with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hvcL)
  obtain ⟨mTrg, mR2, hu2, hd2, hTrg, hR2⟩ := sep_iff.mp (by fperm hR1 : (region (blk + 248#64) 48 ⋆
    _) mR1)
  have hTrgSp := dl_region_split (p := blk + 248#64) (n1 := 4) (n2 := 44) (n := 48)
    (by decide) (by decide) (R := emp) (by rw [sep_emp]; exact hTrg)
  rw [show blk + 248#64 + BitVec.ofNat 64 4 = blk + 252#64 by bv_omega] at hTrgSp
  have hTrgSp2 := dl_region_split (p := blk + 252#64) (n1 := 4) (n2 := 40) (n := 44)
    (by decide) (by decide) (by fperm hTrgSp)
  rw [show blk + 252#64 + BitVec.ofNat 64 4 = blk + 256#64 by bv_omega] at hTrgSp2
  obtain ⟨mT0, mT12, huT0, hdT0, hT0, hT12⟩ := sep_iff.mp (by fperm hTrgSp2 :
    (region (blk + 248#64) 4 ⋆ (region (blk + 252#64) 4 ⋆ region (blk + 256#64) 40)) mTrg)
  obtain ⟨mT1, mT2, huT1, hdT1, hT1, hT2⟩ := sep_iff.mp hT12
  obtain ⟨t0, ht0⟩ := lp_cell32_of_region4 hT0; obtain ⟨t1, ht1⟩ := lp_cell32_of_region4 hT1
  obtain ⟨vt, hvtL, hvt⟩ := lp_array64_of_region 5 (by decide) hT2
  rcases vt with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hvtL)
  obtain ⟨mMc, mR3, hu3, hd3, hMc, hR3⟩ := sep_iff.mp (by fperm hR2 : (region (blk + 296#64) 104 ⋆
    _) mR2)
  obtain ⟨vu, hvuL, hvu⟩ := lp_array64_of_region 13 (by decide) hMc
  rcases vu with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8,
    _ |
    ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvuL)
  obtain ⟨mNt, mR4, hu4, hd4, hNt, hR4⟩ := sep_iff.mp (by fperm hR3 : (region (blk + 448#64) 56 ⋆
    _) mR3)
  obtain ⟨vnt, hvntL, hvnt⟩ := lp_array64_of_region 7 (by decide) hNt
  rcases vnt with _ | ⟨nt0, _ | ⟨nt1, _ | ⟨nt2, _ | ⟨nt3, _ | ⟨nt4, _ | ⟨nt5, _ | ⟨nt6,
    _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hvntL)
  obtain ⟨mNc, mR5, hu5, hd5, hNc, hR5⟩ := sep_iff.mp (by fperm hR4 : (region (blk + 504#64) 104 ⋆
    _) mR4)
  obtain ⟨vnc, hvncL, hvnc⟩ := lp_array64_of_region 13 (by decide) hNc
  rcases vnc with _ | ⟨nc0, _ | ⟨nc1, _ | ⟨nc2, _ | ⟨nc3, _ | ⟨nc4, _ | ⟨nc5, _ | ⟨nc6, _ | ⟨nc7,
    _ |
    ⟨nc8, _ | ⟨nc9, _ | ⟨nc10, _ | ⟨nc11, _ | ⟨nc12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvncL)
  obtain ⟨mAc, mR6, hu6, hd6, hAc, hR6⟩ := sep_iff.mp (by fperm hR5 : (region (blk + 608#64) 16 ⋆
    _) mR5)
  obtain ⟨va, hvaL, hva⟩ := lp_array64_of_region 2 (by decide) hAc
  rcases va with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at hvaL)
  obtain ⟨mSh, mR7, hu7, hd7, hSh, hR7⟩ := sep_iff.mp (by fperm hR6 : (region (blk + 624#64) 8 ⋆
    _) mR6)
  obtain ⟨sh0, hsh0⟩ := lp_cell64_of_region8 hSh
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12, a0, a1, sh0, ?_⟩
  have hCfg' : lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 mCfg := by
    unfold lkSfHookCfgMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvc ⊢
    fperm hvc
  have hTrg' : lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 mTrg := by
    have h0 := sep_iff.mpr ⟨mT0, mT12, huT0, hdT0, ht0, sep_iff.mpr ⟨mT1, mT2, huT1, hdT1, ht1,
      hvt⟩⟩
    unfold lkSfWpTriggerMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at h0 ⊢
    fperm h0
  have hMc' : lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 mMc := by
    unfold lkSfModeVCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvu ⊢
    fperm hvu
  have hNt' : lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 mNt := by
    unfold lkSfNativeBinTrigMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvnt ⊢
    fperm hvnt
  have hNc' : lkSfNativeBinCtxMem
    (blk + 504#64) nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 mNc := by
    unfold lkSfNativeBinCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hvnc ⊢
    fperm hvnc
  have hAc' : lkSfV2AccelCtxMem (blk + 608#64) a0 a1 mAc := by
    unfold lkSfV2AccelCtxMem; simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
      BitVec.reduceAdd] at hva ⊢
    fperm hva
  have hSh' : array64 (blk + 624#64) [sh0] mSh := by
    simpa [array64_cons, array64_nil, sep_emp] using hsh0
  have hPack := sep_iff.mpr ⟨mCfg, mR1, hu1, hd1, hCfg',
    sep_iff.mpr ⟨mTrg, mR2, hu2, hd2, hTrg',
      sep_iff.mpr ⟨mMc, mR3, hu3, hd3, hMc',
        sep_iff.mpr ⟨mNt, mR4, hu4, hd4, hNt',
          sep_iff.mpr ⟨mNc, mR5, hu5, hd5, hNc',
            sep_iff.mpr ⟨mAc, mR6, hu6, hd6, hAc',
              sep_iff.mpr ⟨mSh, mR7, hu7, hd7, hSh', hR7⟩⟩⟩⟩⟩⟩⟩
  fperm hPack

private theorem lp_mvBlkMid_to_region416 {blk pCb rsl ev pins np nbTbl csH pExec : BitVec 64}
    {hits misses rej : BitVec 64} {t0 t1 : BitVec 32}
    {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ R) m) :
    (region (blk + 216#64) 416 ⋆ R) m := by
  have h1 := UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184 (by fperm hm)
  have h2 := UnivArenaDriverWpModeV.lkAccelHooksMem_to_region48 (by fperm h1)
  have hArrReg : ∀ (p : BitVec 64) (xs : List (BitVec 64)) (m1 : Mem 64),
      xs.length * 8 ≤ 2 ^ 64 → array64 p xs m1 → region p (xs.length * 8) m1 :=
        fun p xs m1 hfit ha => by
    have := sf_array64_to_region (base := p) (vs := xs) hfit (R := emp) (by rw [sep_emp]; exact ha)
    rwa [sep_emp] at this
  have h3 := sep_mono (P := lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6)
    (fun m1 hx => hArrReg (blk + 448#64) [nb0, nb1, nb2, nb3, nb4, nb5, nb6] m1 (by simp)
      (by unfold lkSfNativeBinTrigMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h2)
  have h4 := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64
      (blk + 448#64) (blk + 624#64) 0#64 0#64 0#64 nbMrd nbFl nbRsv)
    (fun m1 hx => hArrReg (blk + 504#64) [blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64,
      0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv] m1 (by simp)
      (by unfold lkSfNativeBinCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h3)
  have h5 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
    (fun m1 hx => hArrReg (blk + 608#64) [blk + 296#64, blk + 504#64] m1 (by simp)
      (by unfold lkSfV2AccelCtxMem at hx
          simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at hx ⊢
          fperm hx)) (by fperm h4)
  have h6 := sep_mono (P := array64 (blk + 624#64) [csH])
    (fun m1 hx => hArrReg (blk + 624#64) [csH] m1 (by simp) hx) (by fperm h5)
  have m232 := dl_reg_join (a := blk + 216#64) (n1 := 184) (n2 := 48) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 184 = blk + 400#64 by bv_omega]; fperm h6)
  have m288 := dl_reg_join (a := blk + 216#64) (n1 := 232) (n2 := 56) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 232 = blk + 448#64 by bv_omega]; fperm m232)
  have m392 := dl_reg_join (a := blk + 216#64) (n1 := 288) (n2 := 104) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 288 = blk + 504#64 by bv_omega]; fperm m288)
  have m408 := dl_reg_join (a := blk + 216#64) (n1 := 392) (n2 := 16) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 392 = blk + 608#64 by bv_omega]; fperm m392)
  have m416 := dl_reg_join (a := blk + 216#64) (n1 := 408) (n2 := 8) (by decide)
    (by rw [show blk + 216#64 + BitVec.ofNat 64 408 = blk + 624#64 by bv_omega]; fperm m408)
  fperm m416

private theorem lp_array64_get_cell {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base xs ⋆ R) m) :
    ∃ R', (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R') m := by
  induction xs generalizing base i R with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      simp only [array64_cons] at hm; exact ⟨_, by fperm hm⟩
    | succ k =>
      simp only [array64_cons] at hm
      obtain ⟨R', hR'⟩ := ih (base := base + 8#64) (R := cell64 base x ⋆ R)
        (Nat.lt_of_succ_lt_succ hi) (by fperm hm)
      refine ⟨R', ?_⟩
      simpa [show base + 8#64 + BitVec.ofNat 64 (k * 8) = base + BitVec.ofNat 64 ((k + 1) * 8)
        by bv_omega] using hR'

private theorem lp_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hCl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  rcases hCl with ⟨Sok, hReach, hObj, hRoot⟩
  refine ⟨fun p => Sok p ∧ HeapReach H S1 p, fun _ hp => hp.2, fun p hp => ?_, fun r hr => ?_⟩
  · obtain ⟨o, hHo, hMpz, hEd⟩ := hObj p hp.1
    refine ⟨o, hHo, hMpz, fun q hq => ?_⟩
    rcases hEd q hq with rfl | hsc | hSok
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨hSok, TwoZoneReach.step hp.2 hq⟩)
  · rcases hRoot r (hSub r hr) with rfl | hsc | hSok
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨hSok, TwoZoneReach.root hr⟩)

private theorem lp_split_tcBufs {ext : AllocMap} {td : LkDecodeTcStateData} {H : LkHeapMap}
    {rt stRaw envRaw : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ R) m) :
    let extRest : AllocMap := fun q => if (v2TcCacheBufs td q).isSome then none else ext q
    ext = allocMapUnion (v2TcCacheBufs td) extRest ∧
    (∀ p, v2TcCacheBufs td p = none ∨ extRest p = none) := by
  intro extRest
  have hMap : ∀ {c : LkDecodeExprMapData} {ptr : BitVec 64} {Rm : Mem 64 → Prop},
      (c.mem (H, ext) ptr ⋆ Rm) m → c.es ≠ 0#64 → ∀ cx, c.tokEs = some cx → ext c.es = some cx := by
    intro c ptr Rm hcm hne cx htok
    obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hcm
    unfold LkDecodeExprMapData.mem at h1; rw [ite_eq_right hne, htok] at h1
    exact h1.2.2.1.1
  have hPset : ∀ {c : LkDecodeExprPsetData} {ptr : BitVec 64} {Rm : Mem 64 → Prop},
      (c.mem (H, ext) ptr ⋆ Rm) m → c.es ≠ 0#64 → ∀ cx, c.tokEs = some cx → ext c.es = some cx := by
    intro c ptr Rm hcm hne cx htok
    obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hcm
    unfold LkDecodeExprPsetData.mem at h1; rw [ite_eq_right hne, htok] at h1
    exact h1.2.2.1.1
  unfold LkDecodeTcStateData.mem at hm
  have hSub : ∀ q c, v2TcCacheBufs td q = some c → ext q = some c := fun q c hq => by
    have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
        (∀ y cy, am y = some cy → ext y = some cy) →
        (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
        ∀ y cy, (if x = 0#64 then am else
          match tok with
          | some v => AllocMap.insert am x v
          | none => am)
          y = some cy → ext y = some cy := fun am x tok hA hX y cy hy => by
      by_cases hx : x = 0#64
      · simp only [hx, ↓reduceIte] at hy; exact hA y cy hy
      · simp only [hx, ↓reduceIte] at hy; cases ht : tok with
        | none => simp only [ht] at hy; exact hA y cy hy
        | some vx =>
          simp only [ht] at hy; by_cases hyx : y = x
          · subst hyx; rw [AllocMap.insert_self] at hy
            have hEq := Option.some.inj hy; subst hEq; exact hX hx vx ht
          · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
    unfold v2TcCacheBufs at hq
    exact hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _
      (hStep _ _ _ (fun _ _ h => by simp [AllocMap.empty] at h)
        (hMap (by fperm hm : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) m)))
        (hMap (by fperm hm : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) m)))
        (hPset (by fperm hm : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) m)))
        (hPset (by fperm hm : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) m)) q c hq
  refine ⟨?_, fun p => ?_⟩
  · funext q; unfold allocMapUnion; dsimp only [extRest]
    cases hc : v2TcCacheBufs td q with
    | none => simp
    | some c => exact hSub q c hc
  · dsimp only [extRest]; cases v2TcCacheBufs td p <;> simp

private theorem lp_decls_pos {dPtrs : List (BitVec 64)} {i : Nat} (hi : i < dPtrs.length)
    (hne : dPtrs[i]'hi ≠ 0#64) : 0 < bagOfNzList dPtrs (dPtrs[i]'hi) := by
  induction dPtrs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hne ⊢
      unfold bagOfNzList; rw [ite_eq_right hne]; unfold bagAdd bagSingle; simp; omega
    | succ k =>
      simp only [List.getElem_cons_succ] at hne ⊢
      unfold bagOfNzList
      have h1 := ih (Nat.lt_of_succ_lt_succ hi) hne
      by_cases hx : x = 0#64
      · rwa [ite_eq_left hx]
      · rw [ite_eq_right hx]; unfold bagAdd; omega

private theorem lp_blk_add_ne0 {blk : BitVec 64} {blkCap : Nat} (k : Nat)
    (h1 : 0 < k) (hk : k ≤ blkCap) (hfit : blk.toNat + blkCap < 2 ^ 64) :
    blk + BitVec.ofNat 64 k ≠ 0#64 := by
  intro h; have h0 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h0; simp at h0; omega

private theorem lp_env_mem_erase {H : LkHeapMap} {ext : AllocMap} {envRaw p : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hm : ed.mem (H, ext) envRaw m)
    (hne : ed.es ≠ 0#64 → ed.es ≠ p) : ed.mem (H, ext.erase p) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases ht : ed.tokEs with
    | none => rw [ht] at hm; exact False.elim hm
    | some c =>
      rw [ht] at hm; dsimp only at hm ⊢
      refine ⟨hm.1, ⟨?_, hm.2.1.2⟩, hm.2.2⟩
      change (ext.erase p) ed.es = some c
      rw [AllocMap.erase_ne _ (hne hes)]; exact hm.2.1.1

private theorem lp_mvBlk_out_add_slack {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mOut mSl : Mem 64} {H : LkHeapMap} {ext : AllocMap} {hBag : Bag}
    {mH : Mem 64}
    (hdH : mH.inter mSl = ∅)
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH) :
    let ext0' : AllocMap := fun q => if q ∈ mOut then ext0 q else none
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0'
      (mOut.union mSl) (H, ext) hBag (mH.union mSl) := by
  intro ext0'
  rcases hBlk with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, hmH0⟩
  have hdO : mOut.inter mSl = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSl
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mH.inter mSl := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hk⟩
        rw [hdH] at h0; exact ExtHashMap.not_mem_empty h0
      exact ExtHashMap.getElem?_eq_none fun hO => by
        obtain ⟨_, mO, huO, _, _, hOm⟩ := sep_iff.mp hmH0
        subst hOm
        exact hkH (by rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO)
    · rw [ite_eq_right hk]
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, (fun q c _ h0 => by
      dsimp only [ext0'] at h0; split at h0
      · exact a20 q c ‹_› h0
      · cases h0),
    a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, ?_⟩
  have h1 := sep_iff.mpr ⟨mH, mSl, rfl, hdH, hmH0, rfl⟩
  have h2 : (Eq mOut ⋆ Eq mSl) = Eq (mOut.union mSl) := by
    funext mx; apply propext; constructor
    · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
    · intro h; exact sep_iff.mpr ⟨mOut, mSl, h, hdO, rfl, rfl⟩
  rw [← h2]; fperm h1

private theorem lp_mvBlk_out_drop_slack {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mOut mSl : Mem 64} {H : LkHeapMap} {ext : AllocMap} {hBag : Bag}
    {mH2 : Mem 64}
    (hdO : mOut.inter mSl = ∅)
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSl) (H, ext) hBag mH2) :
    ∃ mH', (Eq mH' ⋆ Eq mSl) mH2 ∧
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H, ext) hBag mH' := by
  rcases hBlk with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, hmH0⟩
  have h2 : Eq (mOut.union mSl) = (Eq mOut ⋆ Eq mSl) := by
    funext mx; apply propext; constructor
    · intro h; exact sep_iff.mpr ⟨mOut, mSl, h, hdO, rfl, rfl⟩
    · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
  rw [h2] at hmH0
  obtain ⟨mH', mS', hu', hd', hmH', hEqS⟩ := sep_iff.mp (by fperm hmH0 : (_ ⋆ Eq mSl) mH2)
  subst hEqS
  refine ⟨mH', sep_iff.mpr ⟨mH', mSl, hu', hd', rfl, rfl⟩,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    fun q c hq h0 => a20 q c (by rw [ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]; exact Or.inl hq)
      (by simp [hq, h0]),
    a21, a22, a23,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hB0, hMv0, by fperm hmH'⟩

private theorem lp_env_es_mem {st : DecodeSt} {envRaw : BitVec 64} {ed : LkDecodeEnvData}
    {mE : Mem 64} (hne : ed.es ≠ 0#64) (hE : ed.mem st envRaw mE) : ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hne] at hE
  cases ht : ed.tokEs with
  | none => rw [ht] at hE; exact False.elim hE
  | some cap =>
    rw [ht] at hE; obtain ⟨hsl, hraw, hsp⟩ := hE
    exact sep_mem_of_left (by fperm hsp :
      ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) cap) ⋆ _) _) fun _ hS => by
      cases hs : ed.slots with
      | nil =>
        have hc0 : ed.cap.toNat = 0 := by rw [← hsl, hs]; rfl
        rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
        dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
      | cons s _ =>
        rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
        exact sep_mem_of_left (by fperm hS : (cell64 ed.es s.name ⋆ _) _)
          fun _ hc => dl_cell64_base hc

private theorem lp_tc_not_buf_of {H' : LkHeapMap} {ext' : AllocMap} {stRaw rt envRaw : BitVec 64}
    {td' : LkDecodeTcStateData} {P : Mem 64 → Prop} {m3 : Mem 64} {q : BitVec 64}
    (hTc' : v2AlignTcInv (H', ext') stRaw envRaw td')
    (hmP : (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ P) m3)
    (hqP : ∀ mx, P mx → q ∈ mx) : v2TcCacheBufs td' q = none := by
  cases hb : v2TcCacheBufs td' q with
  | none => rfl
  | some cb =>
    exfalso; obtain ⟨mT, mR, _, hd0, hT, hR⟩ := sep_iff.mp hmP
    have h1 := dl_tc_cacheBufs_mem hTc'.1 hb hT
    have h2 := hqP mR hR
    have hm0 : q ∈ mT.inter mR := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩
    rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0

private theorem lp_tc_base_not_buf {H' : LkHeapMap} {ext' : AllocMap} {stRaw rt envRaw : BitVec 64}
    {td' : LkDecodeTcStateData} {P : Mem 64 → Prop} {m3 : Mem 64}
    (hTc' : v2AlignTcInv (H', ext') stRaw envRaw td')
    (hm : (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ P) m3) :
    v2TcCacheBufs td' stRaw = none := by
  cases hb : v2TcCacheBufs td' stRaw with
  | none => rfl
  | some cb =>
    exfalso; obtain ⟨mT, _, _, _, hT, _⟩ := sep_iff.mp hm
    obtain ⟨hCsW, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc'.1 hT
    have hC := UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsW stRaw cb
      (by rw [hBufEq]; exact hb)
    obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmCs :
      (cell64 stRaw rt ⋆ ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td').mem stRaw ⋆ _)) mT)
    have hm0 : stRaw ∈ mCell.inter mCs := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨dl_cell64_base hCell, sep_mem_of_left hCs hC⟩
    rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0

private theorem lp_out_same_dom {mvPtr rsl ev csH pins np outHits oldHits hitsOut : BitVec 64}
    {pad2 : BitVec 32} {mOutBase mOut mx : Mem 64}
    (hmOut : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) mOut)
    (hmx : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) mx)
    {q : BitVec 64} (hq : q ∈ mOut) : q ∈ mx := by
  obtain ⟨m12, mB1, hu1, _, h12, hB1⟩ := sep_iff.mp hmOut; subst hB1
  obtain ⟨mMv1, mOh1, hu2, _, hMv1, hOh1⟩ := sep_iff.mp h12
  obtain ⟨m12', mB2, hu1', _, h12', hB2⟩ := sep_iff.mp hmx; subst hB2
  obtain ⟨mMv2, mOh2, hu2', _, hMv2, hOh2⟩ := sep_iff.mp h12'
  have hMvEq : mMv2 = mMv1 := by
    have hEqD : ∀ {p : Mem 64} (a b : Mem 64), Eq p a → Eq p b → a = b :=
      fun _ _ ha hb => ha.symm.trans hb
    have hSD : ∀ {P1 P2 : Mem 64 → Prop},
        (∀ a b, P1 a → P1 b → a = b) → (∀ a b, P2 a → P2 b → a = b) →
        ∀ a b, (P1 ⋆ P2) a → (P1 ⋆ P2) b → a = b := by
      intro P1 P2 hp1 hp2 a b ha hb
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      rw [← hua, ← hub, hp1 a1 b1 ha1 hb1, hp2 a2 b2 ha2 hb2]
    unfold lkSfModeVSpecMem cell64 cell at hMv1 hMv2
    exact hSD (hSD (hSD (hSD (hSD (hSD (hSD (hSD (hSD hEqD hEqD) hEqD) hEqD) hEqD) hEqD)
      hEqD) hEqD) hEqD) hEqD mMv2 mMv1 hMv2 hMv1
  rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq
  rw [← hu1', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  rcases hq with hq12 | hqB
  · left; rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq12
    rw [← hu2', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    rcases hq12 with hqMv | hqOh
    · exact Or.inl (hMvEq ▸ hqMv)
    · right; by_cases hoh : outHits = 0#64
      · rw [ite_eq_left hoh] at hOh1 hOh2
        rw [emp_iff.mp hOh1] at hqOh; exact False.elim (ExtHashMap.not_mem_empty hqOh)
      · rw [ite_eq_right hoh] at hOh1 hOh2
        exact (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 8) hOh2) q).mpr
          ((UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 8) hOh1) q).mp hqOh)
  · exact Or.inr hqB

private theorem lp_decls_free_st {rt envRaw stRaw blk pCb pExec nbTbl pins np rsl ev csH :
    BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {mvM : UnivModeVBlob} {ext ext0 : AllocMap} {H : LkHeapMap}
    {rest : Bag} {mOut : Mem 64} {Q : Post [i32]}
    (hStNone : ext stRaw = none) (hStNe : stRaw ≠ 0#64) (h216 : 216 ≤ stCap)
    (hFitSt : stRaw.toNat + stCap < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (mH' m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ Eq mH') m' → Q (rc, ()) m') :
    ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (mH' mX : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      ext' stRaw = some stCap →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (∀ q c, ext' q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw 216 ⋆
        region (stRaw + 216#64) (stCap - 216) ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mH') mX →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mEnd => Q (rc, ()) mEnd) mX := by
  intro rc H' ext' ex' hBag' ed' mH' mX hle' hEnv' hInv' hCl' hBlk' hStE' hEnvK' hSp' hmX
  have hmXReg : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw stCap ⋆
      (ed'.mem (H', ext') envRaw ⋆ Eq mH')) mX := by
    have h0 := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216) (by omega) (by fperm hmX)
    rw [show 216 + (stCap - 216) = stCap by omega] at h0; fperm h0
  have hStNotH : stRaw ∉ mH' := fun hIn => by
    obtain ⟨mR, mH0, _, hd, hR, hH0⟩ := sep_iff.mp (by fperm hmXReg :
      (region stRaw stCap ⋆ (Eq mH' ⋆ _)) mX)
    have h1 := region_mem_base (by omega) hR
    have h2 := sep_mem_of_left hH0 fun _ he => he ▸ hIn
    have h0 : stRaw ∈ mR.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hEsNeSt : ed'.es ≠ 0#64 → ed'.es ≠ stRaw := fun hne he => by
    obtain ⟨mR, mE0, _, hd, hR, hE0⟩ := sep_iff.mp (by fperm hmXReg :
      (region stRaw stCap ⋆ (ed'.mem (H', ext') envRaw ⋆ _)) mX)
    have h1 := region_mem_base (by omega) hR
    have h2 : ed'.es ∈ mE0 := sep_mem_of_left hE0 fun _ hE => lp_env_es_mem hne hE
    have h0 : stRaw ∈ mR.inter mE0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, he ▸ h2⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hFrF : LkExtFramed (ext'.erase stRaw) (ed'.mem (H', ext') envRaw ⋆ Eq mH') := by
    intro q c hq mx hmx
    have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
    have hOld : ext' q = some c := by rw [AllocMap.erase_ne _ hne] at hq; exact hq
    rcases hSp' q c hOld with rfl | rfl | ⟨hneE, rfl⟩ | hH
    · exact absurd rfl hne
    · exact sep_mem_of_left hmx fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left hmx fun _ h => lp_env_es_mem hneE h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH' ⋆ _) mx) fun _ he => he ▸ hH
  refine lkTwoZoneExt_free_buf hStNe (by omega) hStE' hFrF hmXReg fun mEnd hmEnd => ?_
  have hKeepEr : ∀ q c, q ≠ stRaw → ext' q = some c → ext'.erase stRaw q = some c :=
    fun q c hne h => by
    rw [AllocMap.erase_ne _ hne]; exact h
  have hEnvEnd : v2AlignEnvInv (H', ext'.erase stRaw) envRaw ed' :=
    v2AlignEnvInv_mono hEnv' hInv'.1.1 (LkHeapLeOn.refl _ H')
  have hmEnd' : (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext'.erase stRaw) ⋆
      ed'.mem (H', ext'.erase stRaw) envRaw ⋆ Eq mH') mEnd := by
    have hE := sep_mono (P := ed'.mem (H', ext') envRaw)
      (fun _ h => lp_env_mem_erase h hEsNeSt) (by fperm hmEnd)
    fperm hE
  exact hQ rc H' (ext'.erase stRaw) ex' hBag' ed' mH' mEnd hle' hEnvEnd hInv' hCl'
    (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H')
      (fun q c hq => hKeepEr q c (fun he => hStNotH (he ▸ hq))) hBlk')
    (fun q c hq => by
      have hne : q ≠ stRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq
      rcases hSp' q c hq with rfl | h2 | h3 | h4
      · exact absurd rfl hne
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4))
    (fun c hc => by
      have hne : envRaw ≠ stRaw := fun he => by rw [he, hStNone] at hc; cases hc
      exact hKeepEr envRaw c hne (hEnvK' c hc))
    hmEnd'

private theorem lp_decls_after_loop
    {rt envRaw stRaw blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {mvM : UnivModeVBlob} {ext ext0 : AllocMap} {H : LkHeapMap}
    {rest : Bag} {mOut mSlSt : Mem 64} {Q : Post [i32]}
    (h216 : 216 ≤ stCap) (hFitSt : stRaw.toNat + stCap < 2 ^ 64)
    (hmSlSt : region (stRaw + 216#64) (stCap - 216) mSlSt)
    (hdOSl : mOut.inter mSlSt = ∅)
    (hFreeSt : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (mH' mX : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      ext' stRaw = some stCap →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (∀ q c, ext' q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region stRaw 216 ⋆
        region (stRaw + 216#64) (stCap - 216) ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mH') mX →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mEnd => Q (rc, ()) mEnd) mX) :
    ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆
        Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3 := by
  intro rc H' ext' ex' hBag' ed' td' mH' m3 hle' hEnv' hTc' hInv' hCl' hBlk' hSp' hStE' hEnvK' hm3
  obtain ⟨hExtEqD, hDisjD⟩ := lp_split_tcBufs (by fperm hm3)
  let extRest := fun q => if (v2TcCacheBufs td' q).isSome then none else ext' q
  have hKeepD : ∀ q c, v2TcCacheBufs td' q = none → ext' q = some c → extRest q = some c :=
    fun q c hN h => by dsimp only [extRest]; rw [hN]; exact h
  have hStNotBuf : v2TcCacheBufs td' stRaw = none :=
    lp_tc_base_not_buf hTc' (by fperm hm3)
  have hRestSp : ∀ q c, extRest q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH' := by
    intro q c hq; dsimp only [extRest] at hq
    cases hb : v2TcCacheBufs td' q with
    | some _ => rw [hb] at hq; simp at hq
    | none =>
      rw [hb] at hq; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
      rcases hSp' q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hT | hF
      · exact absurd rfl h0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
      · rw [hb] at hT; cases hT
      · exact Or.inr (Or.inr (Or.inr (hF mH' rfl)))
  have hFrD : LkExtFramed extRest (region stRaw 216 ⋆
      (ed'.mem (H', ext') envRaw ⋆ Eq mH')) := by
    intro q c hq mx hmx
    rcases hRestSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmx : (ed'.mem (H', ext') q ⋆ _) mx)
        fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left (by fperm hmx : (ed'.mem (H', ext') envRaw ⋆ _) mx)
        fun _ h => lp_env_es_mem hne h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH' ⋆ _) mx) fun _ he => he ▸ hH
  have hInvD : v2HeapInv H' (bagAdd td'.bag (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv'
  refine lkTwoZoneExt_tcStateDestroy hExtEqD hDisjD hFrD hInvD (by fperm hm3)
    fun H4 m4 hle4 hInv4 hm4 => ?_
  have hleR4 : LkHeapLeOn (HeapReach H' (rcSupp rest)) H' H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleE4 : LkHeapLeOn (HeapReach H' (rcSupp ed'.bag)) H' H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH4 : LkHeapLeOn (HeapReach H' (rcSupp hBag')) H' H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hEsNotBuf : ed'.es ≠ 0#64 → v2TcCacheBufs td' ed'.es = none := fun hne =>
    lp_tc_not_buf_of (m3 := m3) hTc' (P := ed'.mem (H', ext') envRaw ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH')) (by fperm hm3)
      fun _ h => sep_mem_of_left h fun _ hE => lp_env_es_mem hne hE
  have hHNotBuf : ∀ q, q ∈ mH' → v2TcCacheBufs td' q = none := fun q hq =>
    lp_tc_not_buf_of (m3 := m3) hTc' (P := Eq mH' ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw))
      (by fperm hm3) fun _ h => sep_mem_of_left h fun _ he => he ▸ hq
  have hEnv4 : v2AlignEnvInv (H4, extRest) envRaw ed' :=
    v2AlignEnvInv_mono hEnv' hInv4.1.1 hleE4
  have hBlk4 := dl_mvBlkMem_mono hleH4 (fun q c hq => hKeepD q c (hHNotBuf q hq)) hBlk'
  obtain ⟨mH4, hmH4Sp, hBlk4'⟩ := lp_mvBlk_out_drop_slack hdOSl hBlk4
  have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty extRest ⋆ region stRaw 216 ⋆
      region (stRaw + 216#64) (stCap - 216) ⋆ ed'.mem (H4, extRest) envRaw ⋆ Eq mH4) m4 := by
    have hE := LkDecodeEnvData.preserve (st' := (H4, extRest))
      (fun _ tk hes hl => ⟨hKeepD _ tk (hEsNotBuf hes) hl.1, hl.2⟩)
      (by fperm hm4 : (ed'.mem (H', ext') envRaw ⋆ _) m4)
    have hS := sep_mono (P := Eq mH')
      (fun _ he => by
        subst he
        exact sep_mono_r (fun _ (h : mSlSt = _) => by subst h; exact hmSlSt) hmH4Sp)
      (by fperm hE)
    fperm hS
  have hSp4 : ∀ q c, extRest q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH4 := by
    intro q c hq
    rcases hRestSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
    · obtain ⟨mA, mB, hu, _, hA, hB⟩ := sep_iff.mp hmH4Sp; subst hA; subst hB
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hH
      rcases hH with hqH | hqSl
      · exact Or.inr (Or.inr (Or.inr hqH))
      · left
        have hmReg4 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty extRest ⋆ region stRaw stCap ⋆
            (ed'.mem (H4, extRest) envRaw ⋆ Eq mH4)) m4 := by
          have h0 := dl_reg_join (a := stRaw) (n1 := 216) (n2 := stCap - 216)
            (by omega) (by fperm hm4')
          rw [show 216 + (stCap - 216) = stCap by omega] at h0; fperm h0
        obtain ⟨mSt, _, _, _, hStR, _⟩ := sep_iff.mp (by fperm hmReg4 :
          (region stRaw stCap ⋆ _) m4)
        have hqSt : q ∈ mSt := by
          have h0 := dl_region_split (p := stRaw) (n1 := 216) (n2 := stCap - 216) (n := stCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hStR)
          rw [sep_emp] at h0
          obtain ⟨_, mSl', hu', _, _, hSl'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (UnivAddDeclIndWpBase.region_mem_iff hSl' q).mpr
            ((UnivAddDeclIndWpBase.region_mem_iff hmSlSt q).mp hqSl)
        exact (dl_live_in_region_eq (by fperm hmReg4 :
          (LkTwoZoneExtInv rt H4 LkPersistMap.empty extRest ⋆
            (region stRaw stCap ⋆ (ed'.mem (H4, extRest) envRaw ⋆ Eq mH4))) m4)
          (hKeepD stRaw stCap hStNotBuf hStE') hq ⟨mSt, hStR, hqSt⟩).1
  have hEnvNotBuf : v2TcCacheBufs td' envRaw = none :=
    lp_tc_not_buf_of (m3 := m3) hTc' (P := ed'.mem (H', ext') envRaw ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH'))
      (by fperm hm3) fun _ h => sep_mem_of_left h fun _ hE => dl_env_mem_base hE
  exact hFreeSt rc H4 extRest ex' hBag' ed' mH4 m4 (lkHeapLeOn_reach_trans hle' hleR4)
    hEnv4 hInv4 (lkMpzAllocClosedOn_mono hleR4 hCl') hBlk4' (hKeepD stRaw stCap hStNotBuf hStE')
    (fun c hc => hKeepD envRaw c hEnvNotBuf (hEnvK' c hc)) hSp4 hm4'

/-! ## 1. Mode-V Declaration Loop (`v2AlignCheckDeclsHooksMvSafe`) -/

public section

/-- **Mode-V Declaration Loop Aligned Total Safety (`v2AlignCheckDeclsHooksMvSafe`):**
discharges `lkSfCheckDeclsHooksSpec` over arbitrary decoded declaration streams `(dPtrs, ds)`
with **ZERO `hTc4`, ZERO `hInd`, ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hJitExec`**! -/
theorem v2AlignCheckDeclsHooksMvSafe
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mTbl mOut : Mem 64}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest ex hBag : Bag}
    {ed : LkDecodeEnvData} {mH m : Mem 64} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hrtNe : rt ≠ 0#64)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH)
    (hSp : ∀ q c, ext q = some c → q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨ q ∈ mH)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
      Eq mH) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (mH' m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd hBag' rest))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨ q ∈ mH') →
      (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw ⋆
        Eq mH') m' → Q (rc, ()) m') :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      lkTcStateDestroyExtSpec
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad))
      (rt, 0#64, envRaw, declsPtr, nDecls, blk + 400#64, ()) m Q (fun _ _ _ _ => False) := by
  have hClR : LkMpzAllocClosedOn H (rcSupp rest) :=
    lp_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hClAll
  dsimp only [lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hEnv.1.1⟩)]
  obtain ⟨Rup, hmUp⟩ := LkDecodeEnvData.upEnv_zero (by fperm hm : (ed.mem (H, ext) envRaw ⋆ _) m)
  refine ⟨0#64, Rup, hmUp, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hbad : nDecls ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hbad]
    exact hQ 13#32 H ext ex hBag ed mH m (LkHeapLeOn.refl _ H) hEnv hInv hClR hBlk hSp
      (fun _ h => h) hm
  rw [ite_eq_right hbad]
  -- Malloc `stRaw` (`216` B)!
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun stRaw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨stCap, hStNe, _, h216, _, _, _, hFitSt, hStNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext ex hBag ed mH m1 (LkHeapLeOn.refl _ H) hEnv hInv hClR hBlk hSp
      (fun _ h => h) (by fperm hm1)
  dsimp only; rw [ite_eq_right hStNe]
  rw [show (216#64 : BitVec 64).toNat = 216 from rfl] at h216
  let ext1 := ext.insert stRaw stCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ stRaw := fun he => by rw [he, hStNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hEnv1 : v2AlignEnvInv (H, ext1) envRaw ed :=
    v2AlignEnvInv_mono hEnv hInv.1.1 (LkHeapLeOn.refl _ H)
  have hBlk1 := dl_mvBlkMem_mono (LkHeapLeOn.refl _ H) (fun q c _ h => hKeep1 q c h) hBlk
  have hSp1 : ∀ q c, ext1 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨ q ∈ mH := fun q c hq => by
    by_cases hqs : q = stRaw; · exact Or.inl hqs
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqs] at hq
    exact Or.inr (hSp q c hq)
  have hm1a := dl_region_split (p := stRaw) (n1 := 216) (n2 := stCap - 216) (n := stCap)
    (by omega) (by omega) (by fperm hm1 : (region stRaw stCap ⋆ _) m1)
  have hm1b : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ region stRaw 216 ⋆
      (ed.mem (H, ext1) envRaw ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) m1 := by
    have hE := LkDecodeEnvData.preserve (st' := (H, ext1))
      (fun _ tk _ hl => ⟨hKeep1 _ tk hl.1, hl.2⟩)
      (by fperm hm1a : (ed.mem (H, ext) envRaw ⋆ _) m1)
    fperm hE
  -- Extract `cell64 (envRaw + 40#64) ed.ver` from `ed.mem` for `lkTwoZoneExt_tcStateInit`!
  obtain ⟨mEd1, mRest1, huEd1, hdEd1, hmEd1, hmRest1⟩ := sep_iff.mp (by fperm hm1b :
    (ed.mem (H, ext1) envRaw ⋆ _) m1)
  have hEdVer : ∃ mEdRest, (cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) mEd1 := by
    unfold LkDecodeEnvData.mem at hmEd1
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmEd1
      have h0 := hmEd1.2.2; unfold lkEnvFullMem lkEnvStructMem at h0
      obtain ⟨mC, mR, hu, hd, hC, _⟩ := sep_iff.mp (by fperm h0 : (cell64 (envRaw + 40#64) ed.ver ⋆
        _) mEd1)
      exact ⟨mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩⟩
    · rw [ite_eq_right hes] at hmEd1
      cases ht : ed.tokEs with
      | none => rw [ht] at hmEd1; exact False.elim hmEd1
      | some c =>
        rw [ht] at hmEd1; have h0 := hmEd1.2.2; unfold lkEnvFullMem lkEnvStructMem at h0
        obtain ⟨mC, mR, hu, hd, hC, _⟩ :=
          sep_iff.mp (by fperm h0 : (cell64 (envRaw + 40#64) ed.ver ⋆ _) mEd1)
        exact ⟨mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩⟩
  obtain ⟨mEdRest, hmEdVer⟩ := hEdVer
  have hEdRepack : ∀ mx, (cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) mx → mx = mEd1 := by
    intro mx hmx
    obtain ⟨mC1, mR1, hu1, _, hC1, hR1⟩ := sep_iff.mp hmEdVer
    obtain ⟨mC2, mR2, hu2, _, hC2, hR2⟩ := sep_iff.mp hmx
    subst hR1; subst hR2; rw [← hu2, ← hu1, hC2.symm.trans hC1]
  have hm1c : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ region stRaw 216 ⋆
      (cell64 (envRaw + 40#64) ed.ver ⋆ (Eq mEdRest ⋆ region (stRaw + 216#64) (stCap - 216) ⋆
        Eq mH))) m1 := by
    have h0 := sep_iff.mpr ⟨mEd1, mRest1, huEd1, hdEd1, hmEdVer, hmRest1⟩; fperm h0
  have hFr1 : LkExtFramed ext1 (region stRaw 216 ⋆
      (cell64 (envRaw + 40#64) ed.ver ⋆ (Eq mEdRest ⋆ region (stRaw + 216#64) (stCap - 216) ⋆
        Eq mH))) := by
    intro q c hqc mx hmx
    have hmxEd : (region stRaw 216 ⋆ ed.mem (H, ext1) envRaw ⋆ Eq mH ⋆
        region (stRaw + 216#64) (stCap - 216)) mx := by
      obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by fperm hmx :
        ((cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) ⋆
          (region stRaw 216 ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ Eq mH)) mx)
      have hEq := hEdRepack mE' hE'
      have h0 := sep_iff.mpr ⟨mE', mR', hu', hd', hEq ▸ hmEd1, hR'⟩; fperm h0
    rcases hSp1 q c hqc with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmxEd : (ed.mem (H, ext1) q ⋆ _) mx) fun _ h =>
        dl_env_mem_base h
    · exact sep_mem_of_left (by fperm hmxEd : (ed.mem (H, ext1) envRaw ⋆ _) mx)
        fun _ h => lp_env_es_mem hne h
    · exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hH
  -- Call `lkTwoZoneExt_tcStateInit`!
  have hFreeSt := lp_decls_free_st hStNone hStNe h216 hFitSt hQ
  dsimp only [TypeChecker.EngineWpState.lkCps]
  refine lkTwoZoneExt_tcStateInit hStNe (Or.inr ⟨_, rfl⟩) hFr1 hInv hClAll hm1c
    (fun H' m2 hle' hInv' _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hm2' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region stRaw 216 ⋆
          region (stRaw + 216#64) (stCap - 216) ⋆ ed.mem (H', ext1) envRaw ⋆ Eq mH) m2 := by
        obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by fperm hm2 :
          ((cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) ⋆ _) m2)
        have hEq := hEdRepack mE' hE'
        have h1 := LkDecodeEnvData.preserve (st' := (H', ext1)) (fun _ _ _ hl => hl)
          (sep_iff.mpr ⟨mE', mR', hu', hd', hEq ▸ hmEd1, hR'⟩)
        fperm h1
      have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' :=
        hle'.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega
      have hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H' :=
        hle'.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega
      have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' :=
        hle'.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega
      exact hFreeSt 15#32 H' ext1 ex hBag ed mH m2 hleR
        (v2AlignEnvInv_mono hEnv1 hInv'.1.1 hleE) hInv' (lkMpzAllocClosedOn_mono hleR hClR)
        (dl_mvBlkMem_mono hleH (fun _ _ _ h => h) hBlk1) (AllocMap.insert_self _ _ _)
        (fun c hc => hKeep1 envRaw c hc) hSp1 hm2')
    fun nm H2 m2 _ hle2 _ hTc2 hInv2 _ hm2 => ?_
  let td0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw ed.ver)
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
      ed.mem (H2, ext1) envRaw ⋆ td0.mem (H2, ext1) stRaw rt 0#64 envRaw ⋆
      (Eq mH ⋆ region (stRaw + 216#64) (stCap - 216))) m2 := by
    obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by fperm hm2 :
      ((cell64 (envRaw + 40#64) ed.ver ⋆ Eq mEdRest) ⋆ _) m2)
    have hEq := hEdRepack mE' hE'
    have h1 := LkDecodeEnvData.preserve (st' := (H2, ext1)) (fun _ _ _ hl => hl)
      (sep_iff.mpr ⟨mE', mR', hu', hd', hEq ▸ hmEd1, hR'⟩)
    fperm h1
  -- Package `mH` with `region (stRaw + 216#64) (stCap - 216)` into `mOut'` for `v2MvBlkMem`!
  obtain ⟨mSlSt, mRemSl, huSl, hdSl, hmSlSt, hmRemSl⟩ := sep_iff.mp (by fperm hm2' :
    (region (stRaw + 216#64) (stCap - 216) ⋆ _) m2)
  obtain ⟨mH_0, mRemH, huH0, hdH0, hEqH0, hmRemH⟩ := sep_iff.mp (by fperm hmRemSl : (Eq mH ⋆
    _) mRemSl)
  subst hEqH0
  have hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleE2 : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH2 : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hEnv2 : v2AlignEnvInv (H2, ext1) envRaw ed := v2AlignEnvInv_mono hEnv1 hInv2.1.1 hleE2
  have hBlk2 : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H2, ext1) hBag mH := dl_mvBlkMem_mono hleH2 (fun _ _ _ h => h) hBlk1
  have hInv2' : v2HeapInv H2 (bagAdd ex (bagAdd ed.bag (bagAdd td0.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [td0, bagAdd]; omega) hInv2
  -- Wait: keep `region (stRaw + 216#64) (stCap - 216)` OUTSIDE `mH` by combining `Eq mTbl ⋆ Eq
  -- mSlSt`?
  -- NO — `v2AlignMvDeclStepSafe` takes `Eq mTbl`! Better: just include `mSlSt` in `mH'`? No,
  -- `v2MvBlkMem`
  -- fixes `mOut`! Instead, merge `Eq mSlSt` into `mOut`? No, `v2MvBlkMem` ALREADY has `Eq mOut`
  -- inside `mH`!
  -- Look at `mH` in `hBlk2`: `mH = mBlkCore ∪ mOut`. We can split `mOut` out, replace `mOut` with
  -- `mOut' = mOut ∪ mSlSt`, run the loop over `v2MvBlkMem ... mOut'`, and split `mSlSt` back out at
  -- the end!
  have ⟨mHCore, mOut0, huHO, hdHO, hEqO0⟩ : ∃ (mHCore mOut0 : Mem 64),
      mHCore.union mOut0 = mH ∧ mHCore.inter mOut0 = ∅ ∧ mOut = mOut0 := by
    rcases hBlk2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, _, _, hmH0⟩
    obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hmH0
    exact ⟨m1, m2, hu, hd, h2⟩
  subst hEqO0
  -- Even simpler: prove `hLoop` directly with `mOut2 := mOut.union mSlSt`!
  have hdOSl : mOut.inter mSlSt = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlSt
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mSlSt.inter mRemSl := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨hk, by rw [← huH0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h⟩
        rw [hdSl] at h0; exact ExtHashMap.not_mem_empty h0
      have hkO : k ∉ mOut := fun h => hkH (by
        rw [← huHO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr h)
      exact ExtHashMap.getElem?_eq_none hkO
    · rw [ite_eq_right hk]
  let mOut2 : Mem 64 := mOut.union mSlSt
  let mH2 : Mem 64 := mH.union mSlSt
  have hdHSl : mH.inter mSlSt = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlSt
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mSlSt.inter mRemSl := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨hk, by rw [← huH0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h⟩
        rw [hdSl] at h0; exact ExtHashMap.not_mem_empty h0
      exact ExtHashMap.getElem?_eq_none hkH
    · rw [ite_eq_right hk]
  have hBlk2' := lp_mvBlk_out_add_slack hdHSl hBlk2
  let ext0' : AllocMap := fun q => if q ∈ mOut then ext0 q else none
  have hm2Pack : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
      ed.mem (H2, ext1) envRaw ⋆ td0.mem (H2, ext1) stRaw rt 0#64 envRaw ⋆
      Eq mH2) m2 := by
    have hEqH2 : (Eq mH ⋆ Eq mSlSt) = Eq mH2 := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
      · intro h; exact sep_iff.mpr ⟨mH, mSlSt, h, hdHSl, rfl, rfl⟩
    have h0 := sep_iff.mpr ⟨mSlSt, mRemSl, huSl, hdSl, rfl, hmRemSl⟩
    have h1 : ((Eq mH ⋆ Eq mSlSt) ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
        ed.mem (H2, ext1) envRaw ⋆ td0.mem (H2, ext1) stRaw rt 0#64 envRaw)) m2 := by
      fperm h0
    rw [hEqH2] at h1; fperm h1
  have hSp2 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed td0 (Eq mH2) := by
    intro q c hq
    rcases hSp1 q c hq with rfl | rfl | ⟨hne, rfl⟩ | hH
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ he => he ▸ by
        dsimp only [mH2]; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hH))))
  -- Post-loop teardown: destroy `td'`, split `mSlSt` out of `mH'`, and call `hFreeSt`!
  have hAfterLoop := lp_decls_after_loop h216 hFitSt hmSlSt hdOSl hFreeSt
  -- Now run induction on `dPtrs.drop i`!
  refine ⟨dPtrs, hLenP, hFitD, ?_⟩
  suffices hLoop : ∀ (idx : Nat) (rem : List (BitVec 64)),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length →
      ∀ (H_i : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H_i →
        v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
        v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
        LkMpzAllocClosedOn H_i (rcSupp rest) →
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0' mOut2
          (H_i, ext_i) hBag_i mH_i →
        v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
        ext_i stRaw = some stCap →
        (∀ c, ext envRaw = some c → ext_i envRaw = some c) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
          ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
          Eq mH_i) m_i →
        lkSfDeclLoopSpec
          (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad))
          rt 0#64 stRaw declsPtr (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) by
    exact hLoop 0 dPtrs (by simp) (Nat.zero_le _) H2 ext1 ex hBag ed td0 mH2 m2
      hleR2 hEnv2 hTc2 hInv2' (lkMpzAllocClosedOn_mono hleR2 hClR) hBlk2' hSp2
      (AllocMap.insert_self _ _ _) (fun c hc => hKeep1 envRaw c hc) hm2Pack
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro _ _ H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i
      hStE_i hEnvK_i hm_i
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hDrop hIdxLe H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
    have hIdxLt : idx < dPtrs.length :=
      Classical.byContradiction fun hGe =>
        by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hdPEq : dP = dPtrs[idx]'hIdxLt := by
      have h1 := List.drop_eq_getElem_cons hIdxLt
      rw [h1] at hDrop; exact (List.cons.inj hDrop).1
    have hTlEq : tl = dPtrs.drop (idx + 1) := by
      have h1 := List.drop_eq_getElem_cons hIdxLt
      rw [h1] at hDrop; exact (List.cons.inj hDrop).2
    have hNdNe : nDecls ≠ 0#64 := fun h => by
      have : dPtrs.length = 0 := by simpa [h] using hLenP
      omega
    obtain ⟨_, Ra, hmArr⟩ := hArrOut hNdNe
    have hmCell : ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) dP ⋆ Rd) m_i := by
      obtain ⟨Rc, hmC⟩ := lp_array64_get_cell hIdxLt hmArr
      rw [← hdPEq] at hmC
      rcases hBlk_i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hmH_i⟩
      have hO : ∃ Ro, (Eq mOut ⋆ Ro) m_i := by
        have h1 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH_i) (by fperm hm_i)
        have h2 : Eq mOut2 = (Eq mOut ⋆ Eq mSlSt) := by
          funext mx; apply propext; constructor
          · intro h; exact sep_iff.mpr ⟨mOut, mSlSt, h, hdOSl, rfl, rfl⟩
          · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
        dsimp only [mOut2] at h1; rw [h2] at h1; exact ⟨_, by fperm h1⟩
      obtain ⟨Ro, hO⟩ := hO
      have hC := sep_mono (P := Eq mOut) (fun _ he => he ▸ hmC) hO
      exact ⟨_, by fperm hC⟩
    refine ⟨hmCell, ?_⟩
    obtain ⟨hDNe, hDLive0⟩ := hDecls idx hIdxLt
    rw [← hdPEq] at hDNe hDLive0
    have hRootD : 0 < rest dP := hDeclsInRest dP (hdPEq ▸ lp_decls_pos hIdxLt (hdPEq ▸ hDNe))
    have hDLive : LiveDeclIn H_i dP (ds[idx]'(hLenD ▸ hIdxLt)) :=
      liveDeclIn_mono_on hle_i (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hDLive0
    refine v2AlignMvDeclStepSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe
      hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe hDNe
        hEnv_i hTc_i hInv_i hDLive
      hRootD hCl_i hBlk_i hSp_i hm_i
      fun rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j hle_ij hEnv_j hTc_j hInv_j hCl_j hBlk_j
        hSp_j hKeepSE_ij hm_j => ?_
    have hle_0j := lkHeapLeOn_reach_trans hle_i hle_ij
    have hStE_j : ext_j stRaw = some stCap := hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i
    have hEnvK_j : ∀ c, ext envRaw = some c → ext_j envRaw = some c :=
      fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)
    dsimp only
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]
      exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j hle_0j hEnv_j hTc_j hInv_j
        hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j
    · rw [ite_eq_right hrc]
      exact ih (idx + 1) hTlEq (by omega) H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j
        hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j

/-! ## 2. Mode-V Empty-File Wrapper (`v2AlignCheckFileFromEmptyMvSafe`) -/

/-- **Mode-V Empty-File Aligned Total Safety (`v2AlignCheckFileFromEmptyMvSafe`):**
walks `lkSfCheckFileFromEmptySpec` (`c0_mheap_malloc` `64` B → `sfEnvInitSpec` →
`v2AlignCheckDeclsHooksMvSafe` → `lkTwoZoneExt_envDestroy` → `c0_mheap_free`) preserving
`v2MvBlkMem`, `Eq mTbl`, and `LkTwoZoneExtInv` with **ZERO** memory-safety hooks! -/
theorem v2AlignCheckFileFromEmptyMvSafe
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mTbl mOut : Mem 64}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest hBag : Bag} {mH m : Mem 64} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hrtNe : rt ≠ 0#64)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hInv : v2HeapInv H (bagAdd hBag rest))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd hBag rest)))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH)
    (hSp : ∀ q c, ext q = some c → q ∈ mH)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Eq mH) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (mH' m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd hBag' rest)) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      (∀ q c, ext' q = some c → q ∈ mH') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ Eq mH') m' → Q (rc, ()) m') :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec
        (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)))
      (rt, 0#64, declsPtr, nDecls, blk + 400#64, ()) m Q (fun _ _ _ _ => False) := by
  have hClR : LkMpzAllocClosedOn H (rcSupp rest) :=
    lp_mpzClosed_anti (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hClAll
  dsimp only [lkSfCheckFileFromEmptySpec]
  rw [ite_eq_right hrtNe]
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun envRaw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨envCap, hEnvNe, _, h64, _, _, _, hFitE, hEnvNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext bagEmpty hBag mH m1 (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) hClR hBlk hSp (by fperm hm1)
  dsimp only; rw [ite_eq_right hEnvNe]
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at h64
  let ext1 := ext.insert envRaw envCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ envRaw := fun he => by rw [he, hEnvNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm1a := dl_region_split (p := envRaw) (n1 := 64) (n2 := envCap - 64) (n := envCap)
    (by omega) (by omega) (by fperm hm1 : (region envRaw envCap ⋆ _) m1)
  obtain ⟨m64, mRem64, hu64, hd64, hm64, hmRem64⟩ := sep_iff.mp (by fperm hm1a :
    (region envRaw 64 ⋆ (region (envRaw + 64#64) (envCap - 64) ⋆ _)) m1)
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hmFull0⟩ := dl_region64_to_envFull hm64
  refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, Eq mRem64,
    sep_iff.mpr ⟨m64, mRem64, hu64, hd64, hmFull0, rfl⟩, fun m2 hm2 => ?_⟩
  have hm2Ed : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
      LkDecodeEnvData.empty.mem (H, ext1) envRaw ⋆
      (Eq mH ⋆ region (envRaw + 64#64) (envCap - 64))) m2 := by
    have h1 := sep_mono (fun _ h => LkDecodeEnvData.empty_mem (H, ext1) h) hm2
    have h2 := sep_mono_r (fun _ he => he ▸ hmRem64) h1; fperm h2
  obtain ⟨mSlE, mRemSlE, huSlE, hdSlE, hmSlE, hmRemSlE⟩ := sep_iff.mp (by fperm hm2Ed :
    (region (envRaw + 64#64) (envCap - 64) ⋆ _) m2)
  obtain ⟨mH_0, mRemH, huH0, hdH0, hEqH0, hmRemH⟩ := sep_iff.mp (by fperm hmRemSlE : (Eq mH ⋆
    _) mRemSlE)
  subst hEqH0
  have hdHSl : mH.inter mSlE = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlE
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mSlE.inter mRemSlE := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨hk, by rw [← huH0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h⟩
        rw [hdSlE] at h0; exact ExtHashMap.not_mem_empty h0
      exact ExtHashMap.getElem?_eq_none hkH
    · rw [ite_eq_right hk]
  have hdOSl : mOut.inter mSlE = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
      ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlE
    · rw [ite_eq_left hk]
      have hkH : k ∉ mH := fun h => by
        have h0 : k ∈ mH.inter mSlE := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hk⟩
        rw [hdHSl] at h0; exact ExtHashMap.not_mem_empty h0
      rcases hBlk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmH0⟩
      exact ExtHashMap.getElem?_eq_none fun hO => by
        obtain ⟨_, mO, huO, _, _, hOm⟩ := sep_iff.mp hmH0
        subst hOm
        exact hkH (by rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO)
    · rw [ite_eq_right hk]
  let ext0' : AllocMap := fun q => if q ∈ mOut then ext0 q else none
  have hBlk1 := lp_mvBlk_out_add_slack hdHSl (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H) (fun q c _ h =>
    hKeep1 q c h) hBlk)
  have hEnv0 : v2AlignEnvInv (H, ext1) envRaw LkDecodeEnvData.empty :=
    ⟨⟨hEnvNe, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
     fun s _ hs => by simp [LkDecodeEnvData.empty] at hs⟩
  have hBag0 : LkDecodeEnvData.empty.bag = bagEmpty := rfl
  have hInv1 :
    v2HeapInv H (bagAdd bagEmpty (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag rest))) := by
    rw [hBag0, bagAdd_empty_left, bagAdd_empty_left]; exact hInv
  have hCl1 : LkMpzAllocClosedOn H (rcSupp (bagAdd bagEmpty (bagAdd LkDecodeEnvData.empty.bag
    (bagAdd hBag rest)))) := by
    rw [hBag0, bagAdd_empty_left, bagAdd_empty_left]; exact hClAll
  have hm2Pack : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
      LkDecodeEnvData.empty.mem (H, ext1) envRaw ⋆ Eq (mH.union mSlE)) m2 := by
    have hEqH2 : (Eq mH ⋆ Eq mSlE) = Eq (mH.union mSlE) := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
      · intro h; exact sep_iff.mpr ⟨mH, mSlE, h, hdHSl, rfl, rfl⟩
    have h0 := sep_iff.mpr ⟨mSlE, mRemSlE, huSlE, hdSlE, rfl, hmRemSlE⟩
    have h1 : ((Eq mH ⋆ Eq mSlE) ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
        LkDecodeEnvData.empty.mem (H, ext1) envRaw)) m2 := by fperm h0
    rw [hEqH2] at h1; fperm h1
  have hArrOut2 : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆
    Ra) (mOut.union mSlE) := by
    intro hne; obtain ⟨hd, Ra, hRa⟩ := hArrOut hne
    refine ⟨hd, Ra ⋆ Eq mSlE, ?_⟩
    have h0 := sep_iff.mpr ⟨mOut, mSlE, rfl, hdOSl, hRa, rfl⟩; fperm h0
  refine v2AlignCheckDeclsHooksMvSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1
    hΨLe hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe hLenP
      hLenD hFitD hArrOut2 hDecls
    hDeclsInRest hEnv0 hInv1 hCl1 hBlk1
    (fun q c hq => by
      by_cases hqe : q = envRaw; · exact Or.inl hqe
      dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqe] at hq
      exact Or.inr (Or.inr (by rw [ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff]; exact Or.inl (hSp q c hq))))
    hm2Pack
    fun rc H3 ext3 ex3 hBag3 ed3 mH3 m3 hle3 hEnv3 hInv3 hCl3 hBlk3 hSp3 hEnvK3 hm3 => ?_
  -- Destroy `ed3`, drop `mSlE` from `mH3`, and free `envRaw`!
  let ext3d := if ed3.es = 0#64 then ext3 else ext3.erase ed3.es
  have hFrED : LkExtFramed ext3d (region envRaw 64 ⋆ (Eq mH3)) := by
    intro q c hq mx hmx
    have hOld : ext3 q = some c ∧ (ed3.es ≠ 0#64 → q ≠ ed3.es) := by
      dsimp only [ext3d] at hq
      by_cases hes : ed3.es = 0#64
      · rw [ite_eq_left hes] at hq; exact ⟨hq, fun h => absurd hes h⟩
      · rw [ite_eq_right hes] at hq
        have hne : q ≠ ed3.es := fun he => by subst he; simp [AllocMap.erase] at hq
        rw [AllocMap.erase_ne _ hne] at hq; exact ⟨hq, fun _ => hne⟩
    rcases hSp3 q c hOld.1 with rfl | ⟨hne, rfl⟩ | hH
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact absurd rfl (hOld.2 hne)
    · exact sep_mem_of_left (by fperm hmx : (Eq mH3 ⋆ _) mx) fun _ he => he ▸ hH
  have hInvED : v2HeapInv H3 (bagAdd ed3.bag (bagAdd ex3 (bagAdd hBag3 rest))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv3
  refine lkTwoZoneExt_envDestroy hFrED hInvED (by fperm hm3) fun H4 m4 hle4 hInv4 hm4 => ?_
  have hleR4 : LkHeapLeOn (HeapReach H3 (rcSupp rest)) H3 H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH4 : LkHeapLeOn (HeapReach H3 (rcSupp hBag3)) H3 H4 :=
    hle4.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hEsNotH : ed3.es ≠ 0#64 → ed3.es ∉ mH3 := fun hne hIn => by
    obtain ⟨mE, mH0, _, hd, hE, hH0⟩ := sep_iff.mp (by fperm hm3 :
      (ed3.mem (H3, ext3) envRaw ⋆ (Eq mH3 ⋆ _)) m3)
    have h1 : ed3.es ∈ mE := by
      unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hne] at hE
      cases ht : ed3.tokEs with
      | none => rw [ht] at hE; exact False.elim hE
      | some cap =>
        rw [ht] at hE; obtain ⟨hsl, hraw, hsp⟩ := hE
        exact sep_mem_of_left (by fperm hsp :
          ((lkEnvSlots ed3.es ed3.slots ⋆ lkDecodeModel.rawSlack ed3.es (ed3.cap.toNat * 32) cap) ⋆
            _) _)
          fun _ hS => by
          cases hs : ed3.slots with
          | nil =>
            have hc0 : ed3.cap.toNat = 0 := by rw [← hsl, hs]; rfl
            rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
            dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hS
            simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
            exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
          | cons s _ =>
            rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
            exact sep_mem_of_left (by fperm hS : (cell64 ed3.es s.name ⋆ _) _) fun _ hc =>
              dl_cell64_base hc
    have h2 : ed3.es ∈ mH0 := sep_mem_of_left hH0 fun _ he => by subst he; exact hIn
    have h0 : ed3.es ∈ mE.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  have hKeepED : ∀ q c, q ∈ mH3 → ext3 q = some c → ext3d q = some c := fun q c hq hqc => by
    dsimp only [ext3d]; by_cases hes : ed3.es = 0#64
    · rw [ite_eq_left hes]; exact hqc
    · rw [ite_eq_right hes, AllocMap.erase_ne ext3 (fun he =>
        by subst he; exact hEsNotH hes hq)]; exact hqc
  have hBlk4 := dl_mvBlkMem_mono hleH4 hKeepED hBlk3
  obtain ⟨mH4, hmH4Sp, hBlk4'⟩ := lp_mvBlk_out_drop_slack hdOSl hBlk4
  have hm4Reg : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3d ⋆ region envRaw envCap ⋆
      (Eq mH4)) m4 := by
    have h1 := sep_mono (P := Eq mH3)
      (fun _ he => by
        subst he
        exact sep_mono_r (fun _ (h : mSlE = _) => by subst h; exact hmSlE) hmH4Sp)
      (by fperm hm4)
    have h2 := dl_reg_join (a := envRaw) (n1 := 64) (n2 := envCap - 64) (by omega) (by fperm h1)
    rw [show 64 + (envCap - 64) = envCap by omega] at h2; fperm h2
  have hEnvE4 : ext3d envRaw = some envCap := by
    have hEnv3E : ext3 envRaw = some envCap := hEnvK3 envCap (AllocMap.insert_self _ _ _)
    dsimp only [ext3d]
    by_cases hes : ed3.es = 0#64
    · rw [ite_eq_left hes]; exact hEnv3E
    · rw [ite_eq_right hes]
      have hne : envRaw ≠ ed3.es := fun he => by
        obtain ⟨mE, _, _, _, hE, _⟩ := sep_iff.mp (by fperm hm3 : (ed3.mem (H3, ext3) envRaw ⋆
          _) m3)
        unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hes] at hE
        cases ht : ed3.tokEs with
        | none => rw [ht] at hE; exact False.elim hE
        | some cap =>
          rw [ht] at hE; obtain ⟨hsl, hraw, hsp⟩ := hE
          obtain ⟨mFull, mSlots, _, hd0, hFull, hSlots⟩ := sep_iff.mp (by fperm hsp :
            (lkEnvFullMem envRaw ed3.es ed3.cap ed3.len ed3.tombs ed3.qi ed3.tl ed3.ver 0#64
              ed3.upGen ⋆ (lkEnvSlots ed3.es ed3.slots ⋆
                lkDecodeModel.rawSlack ed3.es (ed3.cap.toNat * 32) cap)) mE)
          have h1 : envRaw ∈ mFull := by
            unfold lkEnvFullMem lkEnvStructMem at hFull
            exact sep_mem_of_left (by fperm hFull : (cell64 envRaw ed3.es ⋆ _) mFull)
              fun _ hc => dl_cell64_base hc
          have h2 : ed3.es ∈ mSlots := by
            cases hs : ed3.slots with
            | nil =>
              have hc0 : ed3.cap.toNat = 0 := by rw [← hsl, hs]; rfl
              rw [hs, hc0] at hSlots; simp only [lkEnvSlots, Nat.zero_mul] at hSlots
              dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hSlots
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hSlots
              exact region_mem_base (by have := hraw.2.2.2.1; omega) hSlots
            | cons s _ =>
              rw [hs] at hSlots; unfold lkEnvSlots LkEnvSlot.atPtr at hSlots
              exact sep_mem_of_left (by fperm hSlots : (cell64 ed3.es s.name ⋆ _) _)
                fun _ hc => dl_cell64_base hc
          have h0 : envRaw ∈ mFull.inter mSlots := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, he ▸ h2⟩
          rw [hd0] at h0; exact ExtHashMap.not_mem_empty h0
      rw [AllocMap.erase_ne _ hne]; exact hEnv3E
  have hSp4 : ∀ q c, ext3d q = some c → q = envRaw ∨ q ∈ mH4 := by
    intro q c hq
    have hOld : ext3 q = some c ∧ (ed3.es ≠ 0#64 → q ≠ ed3.es) := by
      dsimp only [ext3d] at hq
      by_cases hes : ed3.es = 0#64
      · rw [ite_eq_left hes] at hq; exact ⟨hq, fun h => absurd hes h⟩
      · rw [ite_eq_right hes] at hq
        have hne : q ≠ ed3.es := fun he => by subst he; simp [AllocMap.erase] at hq
        rw [AllocMap.erase_ne _ hne] at hq; exact ⟨hq, fun _ => hne⟩
    rcases hSp3 q c hOld.1 with rfl | ⟨hne, rfl⟩ | hH
    · exact Or.inl rfl
    · exact absurd rfl (hOld.2 hne)
    · obtain ⟨mA, mB, hu, _, hA, hB⟩ := sep_iff.mp hmH4Sp; subst hA; subst hB
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hH
      rcases hH with hqH | hqSl
      · exact Or.inr hqH
      · left
        obtain ⟨mE, _, _, _, hER, _⟩ := sep_iff.mp (by fperm hm4Reg : (region envRaw envCap ⋆ _) m4)
        have hqE : q ∈ mE := by
          have h0 := dl_region_split (p := envRaw) (n1 := 64) (n2 := envCap - 64) (n := envCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hER)
          rw [sep_emp] at h0; obtain ⟨_, mSl', hu', _, _, hSl'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (UnivAddDeclIndWpBase.region_mem_iff hSl' q).mpr
            ((UnivAddDeclIndWpBase.region_mem_iff hmSlE q).mp hqSl)
        exact (dl_live_in_region_eq (by fperm hm4Reg :
          (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3d ⋆ (region envRaw envCap ⋆ Eq mH4)) m4)
          hEnvE4 hq ⟨mE, hER, hqE⟩).1
  have hFrFreeE : LkExtFramed (ext3d.erase envRaw) (Eq mH4) := by
    intro q c hq mx hmx; subst hmx
    have hne : q ≠ envRaw := fun he => by subst he; simp [AllocMap.erase] at hq
    rw [AllocMap.erase_ne _ hne] at hq
    rcases hSp4 q c hq with rfl | hH
    · exact absurd rfl hne
    · exact hH
  have hEnvNotH4 : envRaw ∉ mH4 := fun hIn => by
    obtain ⟨mR, mH0, _, hd, hR, hH0⟩ := sep_iff.mp (by fperm hm4Reg :
      (region envRaw envCap ⋆ (Eq mH4 ⋆ LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3d)) m4)
    have h0 : envRaw ∈ mR.inter mH0 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hH0 fun _ he => by subst he; exact hIn⟩
    rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
  refine lkTwoZoneExt_free_buf hEnvNe (by omega) hEnvE4 hFrFreeE hm4Reg fun m5 hm5 => ?_
  exact hQ rc H4 (ext3d.erase envRaw) ex3 hBag3 mH4 m5 (lkHeapLeOn_reach_trans hle3 hleR4)
    hInv4 (lkMpzAllocClosedOn_mono hleR4 hCl3)
    (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H4) (fun q c hq hqc => by
      rw [AllocMap.erase_ne ext3d (fun he => by subst he; exact hEnvNotH4 hq)]; exact hqc) hBlk4')
    (fun q c hq => by
      have hne : q ≠ envRaw := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq
      exact (hSp4 q c hq).resolve_left hne)
    (by fperm hm5)

private theorem lp_jit_finish
    {rt mvPtr rsl ev csH pins np outHits oldHits blk : BitVec 64}
    {pad2 : BitVec 32} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple}
    {ext ext5 : AllocMap} {H H2 H5 : LkHeapMap} {ex5 rest : Bag}
    {mvEnv5 : BitVec 64} {mvTc5 : LkDecodeTcStateData}
    {mOutBase mOut : Mem 64} {Q : Post [i32]}
    (h632 : 632 ≤ blkCap) (hFitB : blk.toNat + blkCap < 2 ^ 64)
    (hNp1 : 1 ≤ np.toNat) (hPesL : pes.length = np.toNat)
    (hPinE : ext pins = some pinCap) (hBlkE5 : ext5 blk = some blkCap)
    (hPinE5 : ext5 pins = some pinCap)
    (hOutE5 : ∀ q c, q ∈ mOut → (if q ∈ mOutBase then ext q else none) = some c → ext5 q = some c)
    (hMvTc5 : v2AlignTcInv (H5, ext5) blk mvEnv5 mvTc5)
    (hPart5 : ∀ q c, ext5 q = some c →
      q = blk ∨ q = pins ∨ v2TcCacheBufs mvTc5 q = some c ∨ q ∈ mOut)
    (hmOut : (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) mOut)
    (hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2)
    (hle25 : LkHeapLeOn (HeapReach H2 (rcSupp rest)) H2 H5)
    (hInv5 : v2HeapInv H5 (bagAdd ex5 (bagAdd (bagAdd mvTc5.bag
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) rest)))
    (hFreeBlk : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (hitsOut : BitVec 64) (mX : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      ext' blk = some blkCap →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed (ext'.erase blk)
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        Eq mOutBase) mX →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mEnd => Q (rc, ()) mEnd) mX) :
    ∀ {pCb jitExecFn nbTbl hits5 misses5 rej5 t2' t3' t4' t5' t6'
        u8' u9' u10' u11' u12' nb0' nb1' nb2' nb3' nb4' nb5' nb6' nbMrd' nbFl' nbRsv' : BitVec 64}
      {t0' t1' rc : BitVec 32} (hitsOut : BitVec 64) (m6 : Mem 64),
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
       mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits5 misses5 rej5 ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       array64 (blk + 624#64) [csH] ⋆
       region (blk + 632#64) (blkCap - 632) ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
       Eq mOutBase) m6 →
      lkCps lkTcStateDestroyExtSpec (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rc hitsOut m6 hm6
  have hm6Mid := lp_mvBlkMid_to_region416 (by fperm hm6)
  obtain ⟨hExtEqD, hDisjD⟩ := lp_split_tcBufs (by fperm hm6Mid)
  let extRest := fun q => if (v2TcCacheBufs mvTc5 q).isSome then none else ext5 q
  have hRestSp : ∀ q c, extRest q = some c → q = blk ∨ q = pins ∨ q ∈ mOut := by
    intro q c hq; dsimp only [extRest] at hq
    cases hb : v2TcCacheBufs mvTc5 q with
    | some _ => rw [hb] at hq; simp at hq
    | none =>
      rw [hb] at hq; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
      rcases hPart5 q c hq with rfl | rfl | hM | hO
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hb] at hM; cases hM
      · exact Or.inr (Or.inr hO)
  have hFrD : LkExtFramed extRest (region blk 216 ⋆
      (region (blk + 216#64) 416 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
       Eq mOutBase)) := by
    intro q c hq mx hmx
    rcases hRestSp q c hq with rfl | rfl | hO
    · exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
        fun _ hp => dl_pins_base (by omega) hp
    · exact sep_mem_of_left (by fperm hmx :
        ((lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
          (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) ⋆ _) mx)
        fun _ hx => lp_out_same_dom hmOut hx hO
  have hInvD : v2HeapInv H5 (bagAdd mvTc5.bag (bagAdd ex5
      (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv5
  refine lkTwoZoneExt_tcStateDestroy hExtEqD hDisjD hFrD hInvD (by fperm hm6Mid)
    fun H7 m7 hle57 hInv7 hm7 => ?_
  have hleR57 : LkHeapLeOn (HeapReach H5 (rcSupp rest)) H5 H7 :=
    hle57.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hm7Reg : (LkTwoZoneExtInv rt H7 LkPersistMap.empty extRest ⋆ region blk blkCap ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
      Eq mOutBase) m7 := by
    have h1 := dl_reg_join (a := blk) (n1 := 216) (n2 := 416) (by decide) (by fperm hm7)
    have h2 := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm h1)
    rw [show 632 + (blkCap - 632) = blkCap by omega] at h2; fperm h2
  have hBlkNotBuf : v2TcCacheBufs mvTc5 blk = none :=
    lp_tc_base_not_buf hMvTc5 (by fperm hm6)
  exact hFreeBlk rc H7 extRest ex5 hitsOut m7
    (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hleR2 hle25) hleR57) hInv7
    (by dsimp only [extRest]; rw [hBlkNotBuf]; exact hBlkE5)
    (fun q c hq h0 => by
      dsimp only [extRest]
      rcases hq with rfl | hO
      · have hN := lp_tc_not_buf_of (m3 := m6) hMvTc5
          (P := univPinArrayMem q pes ⋆ _) (by fperm hm6)
          (fun _ h => sep_mem_of_left h fun _ hp => dl_pins_base (by omega) hp)
        rw [hN]; rw [hPinE] at h0; cases h0; exact hPinE5
      · have hN := lp_tc_not_buf_of (m3 := m6) hMvTc5
          (P := Eq mOutBase ⋆ _) (by fperm hm6)
          (fun _ h => sep_mem_of_left h fun _ he => he ▸ hO)
        rw [hN]
        exact hOutE5 q c (by
          obtain ⟨_, mB, huB, _, _, hBm⟩ := sep_iff.mp hmOut; subst hBm
          rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO)
          (by simp [hO, h0]))
    (fun q c hq mx hmx => by
      have hne : q ≠ blk := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hne] at hq
      rcases hRestSp q c hq with rfl | rfl | hO
      · exact absurd rfl hne
      · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
          fun _ hp => dl_pins_base (by omega) hp
      · exact sep_mem_of_left (by fperm hmx :
          ((lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
            (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ Eq mOutBase) ⋆ _) mx)
          fun _ hx => lp_out_same_dom hmOut hx hO)
    hm7Reg

/-! ## 3. Mode-V + Kissat NativeBin Wrapper (`v2AlignCheckFileModeVWithJitSafe`) -/

/-- **Mode-V + Kissat NativeBin Aligned Total Safety (`v2AlignCheckFileModeVWithJitSafe`):**
walks `lkSfV2CheckFileModeVWithJitSpec` (`tblCnt = 1#64`, `c0_mheap_malloc` `632` B →
`lkTwoZoneExt_tcStateInit` → `lkCpp0AccelHooksInitSpec` → `v2AlignCheckFileFromEmptyMvSafe` →
`outHits` write → `lkTwoZoneExt_tcStateDestroy` → `c0_mheap_free`) preserving `Eq mTbl` and
exact `LkTwoZoneExtInv` with **ZERO** memory-safety hooks! -/
theorem v2AlignCheckFileModeVWithJitSafe
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt declsPtr nDecls mvPtr jitExecFn outHits oldHits pCb nbTbl cntPtr pins np rsl ev csH :
      BitVec 64}
    {pad2 : BitVec 32} {pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {mTbl mOutBase m : Mem 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {ext : AllocMap} {rest : Bag} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntVal : loadVal (roLoadMem ro.mem m) i64 cntPtr = some 1#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hrtNe : rt ≠ 0#64) (hMvNe : mvPtr ≠ 0#64)
    (hPinsNe : pins ≠ 0#64) (hNp1 : 1 ≤ np.toNat) (hNpLe : np.toNat ≤ 256)
    (hPesL : pes.length = np.toNat) (hPin32 : np.toNat * 32 ≤ pinCap)
    (hFitP : pins.toNat + pinCap < 2 ^ 64) (hPinE : ext pins = some pinCap)
    (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOutBase)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM)
    (hCsD : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE))
    (hInv : v2HeapInv H (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest))
    (hClAll : LkMpzAllocClosedOn H (rcSupp (bagAdd
      (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)))
    (hSp : ∀ q c, ext q = some c → q = pins ∨ q ∈ mOutBase)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆
      Eq mOutBase) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
        (hitsOut : BitVec 64) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest)) →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed ext'
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
         Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        Eq mOutBase) m' → Q (rc, ()) m') :
    lkSfV2CheckFileModeVWithJitSpec ro (lkSfV2NativeBinTablePtrRoSpec ro)
      (lkSfV2NativeBinTableCountRoSpec ro) c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          lkTcStateDestroyExtSpec
          (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad))))
      (rt, declsPtr, nDecls, mvPtr, jitExecFn, outHits, ()) m Q (fun _ _ _ _ => False) := by
  let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  dsimp only [lkSfV2CheckFileModeVWithJitSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hMvNe⟩)]
  refine ⟨1#32, _, by unfold lkSfModeVSpecMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  dsimp only [lkCps, lkSfV2NativeBinTablePtrRoSpec, lkSfV2NativeBinTableCountRoSpec]
  refine ⟨nbTbl, hTblAddr, cntPtr, 1#64, hCntAddr, hCntVal, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((1024#64 : BitVec 64).ult 1#64 = true))]
  -- Malloc `blk` (`624 + 1 * 8 = 632` B)!
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun blk m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨blkCap, hBlkNe, _, h632, _, _, _, hFitB, hBlkNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H ext bagEmpty oldHits m1 (LkHeapLeOn.refl _ H)
      (by rwa [bagAdd_empty_left]) (fun _ _ _ h => h)
      (fun q c hq mx hmx => by
        rcases hSp q c hq with rfl | hO
        · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
            fun _ hp => dl_pins_base (by omega) hp
        · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
      (by fperm hm1)
  dsimp only; rw [ite_eq_right hBlkNe]
  rw [show (624#64 + 1#64 * 8#64 : BitVec 64).toNat = 632 from rfl] at h632
  let ext1 := ext.insert blk blkCap
  have hKeep1 : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ blk := fun he => by rw [he, hBlkNone] at hq; cases hq
    exact by dsimp only [ext1]; rw [AllocMap.insert_ne _ hne]; exact hq
  have hm1a := dl_region_split (p := blk) (n1 := 216) (n2 := blkCap - 216) (n := blkCap)
    (by omega) (by omega) (by fperm hm1 : (region blk blkCap ⋆ _) m1)
  have hm1b := dl_region_split (p := blk + 216#64) (n1 := 416) (n2 := blkCap - 632) (n :=
    blkCap - 216)
    (by omega) (by omega) (by fperm hm1a : (region (blk + 216#64) (blkCap - 216) ⋆ _) m1)
  rw [show blk + 216#64 + BitVec.ofNat 64 416 = blk + 632#64 by bv_omega] at hm1b
  have hFr1 : LkExtFramed ext1 (region blk 216 ⋆
      (region (blk + 216#64) 416 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
       lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆
       Eq mOutBase)) := by
    intro q c hq mx hmx
    by_cases hqb : q = blk
    · subst hqb; exact sep_mem_of_left hmx fun _ hr => region_mem_base (by decide) hr
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqb] at hq
    rcases hSp q c hq with rfl | hO
    · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
        fun _ hp => dl_pins_base (by omega) hp
    · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO
  -- Free `blk` helper (used on both `tcStateInit` OOM and post-file teardown)!
  have hFreeBlk : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
      (hitsOut : BitVec 64) (mX : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' (bagAdd ex' (bagAdd mvRoots rest)) →
      ext' blk = some blkCap →
      (∀ q c, (q = pins ∨ q ∈ mOutBase) → ext q = some c → ext' q = some c) →
      LkExtFramed (ext'.erase blk)
        (lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
         univPinArrayMem pins pes ⋆
         region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
         (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
         Eq mOutBase) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ region blk blkCap ⋆
        lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
        univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        Eq mOutBase) mX →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mEnd => Q (rc, ()) mEnd) mX := by
    intro rc H' ext' ex' hitsOut mX hle' hInv' hBlkE' hKeep' hFrF hmX
    have hBlkNotPO : blk ≠ pins ∧ blk ∉ mOutBase := by
      refine ⟨fun he => ?_, fun hIn => ?_⟩
      · subst he; obtain ⟨mR, mP, _, hd, hR, hP⟩ := sep_iff.mp (by fperm hmX :
          (region blk blkCap ⋆ (univPinArrayMem blk pes ⋆ _)) mX)
        have h0 : blk ∈ mR.inter mP := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hP fun _ hp =>
            dl_pins_base (by omega) hp⟩
        rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
      · obtain ⟨mR, mO, _, hd, hR, hO⟩ := sep_iff.mp (by fperm hmX :
          (region blk blkCap ⋆ (Eq mOutBase ⋆ _)) mX)
        have h0 : blk ∈ mR.inter mO := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨region_mem_base (by omega) hR, sep_mem_of_left hO fun _ he => he ▸ hIn⟩
        rw [hd] at h0; exact ExtHashMap.not_mem_empty h0
    refine lkTwoZoneExt_free_buf hBlkNe (by omega) hBlkE' hFrF (by fperm hmX) fun mEnd hmEnd => ?_
    exact hQ rc H' (ext'.erase blk) ex' hitsOut mEnd hle' hInv'
      (fun q c hq h0 => by
        have hne : q ≠ blk := hq.elim (fun h => h ▸ hBlkNotPO.1.symm) (fun h he =>
          hBlkNotPO.2 (he ▸ h))
        rw [AllocMap.erase_ne _ hne]; exact hKeep' q c hq h0)
      hFrF (by fperm hmEnd)
  -- Initialize `mvTc` at `blk`!
  refine lkTwoZoneExt_tcStateInit hBlkNe (Or.inl ⟨rfl, rfl⟩) hFr1 hInv hClAll (by fperm hm1b)
    (fun H' m2 hle' hInv' _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hm2Reg : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region blk blkCap ⋆
          lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
          univPinArrayMem pins pes ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
          (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆
          Eq mOutBase) m2 := by
        have h1 := dl_reg_join (a := blk) (n1 := 216) (n2 := 416) (by decide) (by fperm hm2)
        have h2 := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm h1)
        rw [show 632 + (blkCap - 632) = blkCap by omega] at h2; fperm h2
      exact hFreeBlk 15#32 H' ext1 bagEmpty oldHits m2
        (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (by rwa [bagAdd_empty_left]) (AllocMap.insert_self _ _ _)
        (fun q c _ h0 => hKeep1 q c h0)
        (fun q c hq mx hmx => by
          have hne : q ≠ blk := fun he => by subst he; simp [AllocMap.erase] at hq
          rw [AllocMap.erase_ne _ hne] at hq
          dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hne] at hq
          rcases hSp q c hq with rfl | hO
          · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
              fun _ hp => dl_pins_base (by omega) hp
          · exact sep_mem_of_left (by fperm hmx : (Eq mOutBase ⋆ _) mx) fun _ he => he ▸ hO)
        hm2Reg)
    fun nm H2 m2 _ hle2 _ hMvTc2 hInv2 hCl2 hm2 => ?_
  let mvTc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag 0#64 0#64)
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  -- Split `region (blk + 216#64) 416` into the Mode-V/NB5 struct fields!
  obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, sh0, hm2Mid⟩ := lp_region416_to_mvBlkMid (by fperm hm2)
  refine ⟨rsl, ev, 0#64, 0#64, 0#64, csH, pins, np, 1#32, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, [sh0],
    LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
    region (blk + 400#64) 48 ⋆ region (blk + 632#64) (blkCap - 632) ⋆
    univPinArrayMem pins pes ⋆
    region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
    (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase,
    hCbAddr, rfl, by fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem,
      UnivV2DriverWpLoop.lkSfV2AccelCtxMem] hm2Mid, fun m3 hm3 => ?_⟩
  rw [ite_eq_right (by decide : ¬ (1#64 : BitVec 64) = 0#64),
    show List.replicate (1#64 : BitVec 64).toNat csH = [csH] from rfl] at hm3
  -- Initialize `lkAccelHooksMem` at `blk + 400#64`!
  dsimp only [lkCpp0AccelHooksInitSpec]
  refine ⟨_, (by fperm hm3 : (region (blk + 400#64) 48 ⋆ _) m3), fun m4 hm4 => ?_⟩
  -- Pack `mOut` (`lkSfModeVSpecMem ⋆ optOutHits ⋆ Eq mOutBase`) and `mH` (`v2MvBlkMem`)!
  obtain ⟨mOut, mRemO, huO, hdO, hmOut, hmRemO⟩ := sep_iff.mp (by fperm hm4 :
    ((lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆ Eq mOutBase) ⋆ _) m4)
  have hm4Out : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
      (mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 64#64 128#64 0#64 ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       array64 (blk + 624#64) [csH] ⋆
       region (blk + 632#64) (blkCap - 632) ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       Eq mOut)) m4 := by
    have h0 := sep_iff.mpr ⟨mOut, mRemO, huO, hdO, rfl, hmRemO⟩
    fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem, UnivV2DriverWpLoop.lkSfV2AccelCtxMem] h0
  obtain ⟨mH4, mRemH4, huH4, hdH4, hmH4, hmRemH4⟩ := sep_iff.mp (by fperm hm4Out :
    ((mvTc0.mem (H2, ext1) blk rt 0#64 0#64 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      Eq mOut) ⋆ _) m4)
  have hleMv2 : LkHeapLeOn (HeapReach H (rcSupp mvRoots)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega
  have hleR2 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
    hle2.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega
  have hDenMono2 : ∀ q v, 0 < mvRoots q → lkDecodeModel.den (H, AllocMap.empty) q v →
      lkDecodeModel.den (H2, AllocMap.empty) q v := fun q v hq hd =>
    lkDecodeDenNz_mono_on hleMv2 (heapClosed_reach H _) (TwoZoneReach.root hq) hd
  let extOut : AllocMap := fun q => if q ∈ mOutBase then ext q else none
  have hBlk4 : v2MvBlkMem rt blk pCb jitExecFn nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      extOut mOut (H2, ext1) (bagAdd mvTc0.bag mvRoots) mH4 :=
    ⟨hBlkNe, lp_blk_add_ne0 216 (by decide) (by omega) hFitB,
     lp_blk_add_ne0 248 (by decide) (by omega) hFitB,
     lp_blk_add_ne0 296 (by decide) (by omega) hFitB,
     lp_blk_add_ne0 448 (by decide) (by omega) hFitB,
     lp_blk_add_ne0 504 (by decide) (by omega) hFitB,
     lp_blk_add_ne0 608 (by decide) (by omega) hFitB,
     lp_blk_add_ne0 624 (by decide) (by omega) hFitB,
     h632, hFitB, AllocMap.insert_self _ _ _,
     hPinsNe, hNp1, hNpLe, hPesL, hPin32, hFitP, hKeep1 pins pinCap hPinE, hTblNe,
     (fun q c _ h0 => by
       dsimp only [extOut] at h0
       by_cases hmB : q ∈ mOutBase
       · rw [ite_eq_left hmB] at h0; exact hKeep1 q c h0
       · rw [ite_eq_right hmB] at h0; cases h0),
     lp_mpzClosed_anti (fun q hq => by dsimp only [mvRoots, rcSupp, bagAdd] at hq ⊢; omega) hCl2,
     modeVBlobDen_preserve_of_den hDen hDenMono2 (fun _ hx => hx),
     (fun hne => let ⟨shE, hsh⟩ := hCsD hne
       ⟨shE, hDenMono2 csH (.expr shE) (by
         unfold mvRoots sfModeVRootsBag bagOfOpt bagAdd bagSingle
         simp only [hne, ↓reduceIte]; omega) hsh⟩),
     0#64, mvTc0, 0#64, 0#64, 0#64, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 64#64, 128#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     64#64, 128#64, 0#64, rfl, hMvTc2, hmH4⟩
  have hArrOut4 : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut := by
    intro hne; obtain ⟨hd, Ra, hRa⟩ := hArrOut hne
    exact ⟨hd, _, by
      have h := sep_mono (P := Eq mOutBase) (fun _ he => he ▸ hRa) (by fperm hmOut)
      fperm h⟩
  have hDecls2 : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H2 (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)) := fun i hi =>
    let ⟨h1, h2⟩ := hDecls i hi
    ⟨h1, liveDeclIn_mono_on hleR2 (heapClosed_reach _ _)
      (TwoZoneReach.root (hDeclsInRest _ (lp_decls_pos hi h1))) h2⟩
  have hSp4 : ∀ q c, ext1 q = some c → q ∈ mH4 := fun q c hq => by
    by_cases hqb : q = blk
    · subst hqb
      exact sep_mem_of_left (by fperm hmH4 : (mvTc0.mem (H2, ext1) q rt 0#64 0#64 ⋆ _) mH4)
        fun _ hM => dl_tc_mem_base hM
    dsimp only [ext1] at hq; rw [AllocMap.insert_ne _ hqb] at hq
    rcases hSp q c hq with rfl | hO
    · exact sep_mem_of_left (by fperm hmH4 : (univPinArrayMem q pes ⋆ _) mH4)
        fun _ hP => dl_pins_base (by omega) hP
    · exact sep_mem_of_left (by fperm hmH4 : (Eq mOut ⋆ _) mH4)
        fun _ he => he ▸ by
          obtain ⟨_, mB, huB, _, _, hBm⟩ := sep_iff.mp hmOut; subst hBm
          rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hO
  have hInv4 : v2HeapInv H2 (bagAdd (bagAdd mvTc0.bag mvRoots) rest) :=
    v2HeapInv_weaken (fun q => by dsimp only [mvTc0, mvRoots, bagAdd]; omega) hInv2
  have hCl4 : LkMpzAllocClosedOn H2 (rcSupp (bagAdd (bagAdd mvTc0.bag mvRoots) rest)) :=
    lp_mpzClosed_anti (fun q hq => by
      dsimp only [mvTc0, mvRoots, rcSupp, bagAdd] at hq ⊢; omega) hCl2
  -- Call `v2AlignCheckFileFromEmptyMvSafe`!
  refine v2AlignCheckFileFromEmptyMvSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1
    hΨLe hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe hLenP
      hLenD hFitD hArrOut4
    hDecls2 hDeclsInRest hInv4 hCl4 hBlk4 hSp4
    (by have h := sep_iff.mpr ⟨mH4, mRemH4, huH4, hdH4, rfl, hmRemH4⟩; fperm h)
    fun rc H5 ext5 ex5 hBag5 mH5 m5 hle25 hInv5 _ hBlk5 hSp5 hm5 => ?_
  -- Unpack `v2MvBlkMem` on exit, write `outHits`, destroy `mvTc5`, and call `hFreeBlk`!
  rcases hBlk5 with ⟨_, _, _, _, _, _, _, _, _, _, hBlkE5, _, _, _, _, _, _, hPinE5, _, hOutE5,
    _, _, _, mvEnv5, mvTc5, hits5, misses5, rej5, t0', t1', t2', t3', t4', t5', t6',
    u8', u9', u10', u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv',
    rfl, hMvTc5, hmH5⟩
  have hPart5 := dl_mvBlk_ext_partition h632 hFitB hBlkE5 hNpLe hPesL hPin32 hFitP hPinE5
    (by fperm hm5) hmH5
  have hm5Unp : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits5 misses5 rej5 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      (if outHits = 0#64 then emp else cell64 outHits oldHits) ⋆
      Eq mOutBase) m5 := by
    have h1 := sep_mono (P := Eq mH5) (fun _ he => he ▸ hmH5) (by fperm hm5)
    have h2 := sep_mono (P := Eq mOut) (fun _ he => he ▸ hmOut) (by fperm h1)
    fperm [UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem, UnivV2DriverWpLoop.lkSfV2AccelCtxMem] h2
  dsimp only
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh]
    exact lp_jit_finish (mOutBase := mOutBase) h632 hFitB hNp1 hPesL hPinE hBlkE5 hPinE5
      hOutE5 hMvTc5 (fun q c hq => hPart5 q c hq (hSp5 q c hq)) hmOut hleR2 hle25 hInv5 hFreeBlk
      oldHits m5 hm5Unp
  · rw [ite_eq_right hoh]
    rw [ite_eq_right hoh] at hm5Unp
    refine ⟨hits5, oldHits,
      LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      mvTc5.mem (H5, ext5) blk rt 0#64 mvEnv5 ⋆
      cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 400#64 + 8#64) (blk + 608#64) ⋆
      cell (t := i32) (blk + 400#64 + 16#64) 0#32 ⋆ cell (t := i32) (blk + 400#64 + 20#64) 1#32 ⋆
      cell64 (blk + 400#64 + 32#64) misses5 ⋆ cell64 (blk + 400#64 + 40#64) rej5 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH jitExecFn u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      lkSfModeVSpecMem mvPtr rsl ev 0#64 0#64 0#64 csH pins np 1#32 pad2 ⋆
      Eq mOutBase, by
      unfold lkAccelHooksMem at hm5Unp
      rw [show blk + 400#64 + 24#64 = blk + 424#64 by bv_omega] at hm5Unp
      fperm hm5Unp, fun m6 hm6 => ?_⟩
    exact lp_jit_finish (mOutBase := mOutBase) h632 hFitB hNp1 hPesL hPinE hBlkE5 hPinE5
      hOutE5 hMvTc5 (fun q c hq => hPart5 q c hq (hSp5 q c hq)) hmOut hleR2 hle25 hInv5 hFreeBlk
      hits5 m6 (by
        rw [ite_eq_right hoh]; unfold lkAccelHooksMem
        rw [show blk + 400#64 + 24#64 = blk + 424#64 by bv_omega]; fperm hm6)

end

#assert_std3 v2AlignCheckDeclsHooksMvSafe
#assert_std3 v2AlignCheckFileFromEmptyMvSafe
#assert_std3 v2AlignCheckFileModeVWithJitSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop
