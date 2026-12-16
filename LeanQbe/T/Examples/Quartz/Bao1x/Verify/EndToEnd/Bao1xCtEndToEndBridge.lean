/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ICacheCoh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipLockstep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd
import LeanQbe.T.Rv32.CtCompileProof
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualPolicy
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualDatapath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtSpecExBridge
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x CT-3 End-to-End Constant-Time Hardware & Silicon Bridges (Internal)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEndBridge`)

Private proof-wiring module imported exclusively by `Bao1xCtEndToEnd.lean`. Composes:
- CT-3A (`LeanQbe.T.Rv32.CtCompileProof`): `ctMemEqual32_byteIsConstantTimeAt`,
  `addMul32_byteIsConstantTimeAt`,
- CT-2 (`Bao1xCtRefinesKraken`, `Bao1xCtSpecExBridge`): joint-induction constant-time lockstep
  across VexRiscv core, 11,548-FF whole-chip Quartz RTL, and CEC-verified gate-level silicon,
- CT-3 Policies (`Bao1xCtMemEqualPolicy`, `Bao1xCtAddMulPolicy`): unconditional guard &
  speculative-shadow discharge with ZERO `CoreStepGuard`, ZERO `PipeGhost`, ZERO `SpecExLeakAgree`,

exporting 5 completely Kraken-free & compiler-free end-to-end constant-time hardware/silicon
bridges for `Bao1xCtEndToEnd.lean`!
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab Backend Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify SramModel CorrectnessSpec Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

section PrivateCtBridgeHelpers

/-! ## CT-3 `addMul32` Guard Policy & Speculative-Shadow Safety -/

private abbrev AddMulCtExtraInv := AddMulExtraInv

private abbrev addMul32CtGuardPolicy := addMul32GuardPolicy

/-- **Speculative-Shadow Safety for `addMul32Bytes` (`<= std3`):**
Every speculative or post-image `Ex`-stage instruction in `addMul32Bytes` is the `nop`
(`0x00000013`) at `baseAddr + 68`, so `SpecExCtSafe addMul32Bytes baseAddr ra s` holds
unconditionally! -/
private theorem addMul32_specExCtSafe_of_extraInv
    {baseAddr ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv (addMul32Bytes ++ nopPad16) baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hExt : AddMulCtExtraInv baseAddr s env g)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra) :
    SpecExCtSafe addMul32Bytes baseAddr ra s := by
  intro hExV hCond
  obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV)
  have hEs := hFull.pipe.stageSpec.exSpec e hEG
  have hEx68 : e.pc = baseAddr + 68#32 := by
    rcases hCond with ⟨hMemV, hBD | hMemRa⟩ | hNotIn
    · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMemV)
      have hM64 : m.pc = baseAddr + 64#32 :=
        Classical.byContradiction fun hNe => by
          have hm64 := range64_of_range68_ne64 hM2Pad hBase4
            (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) hNe
          have hBD0 := (mem_branchDo_zero_of_range64 hFull hM2Pad hBase4 hMG hm64).1
          exact absurd (hBD0.symm.trans hBD) (by decide)
      have hmP := mem_at64_props hFull hM2Pad hMG hM64
      exact ((hSpec m hMG hBD).1 e hEG).trans hmP.2.2.2
    · exfalso
      obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMemV)
      have hMIn := hExt.2.1 m hMG
      have hMPcEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.pc = m.pc :=
        (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.1
      rw [hMPcEq] at hMemRa
      rw [hMemRa] at hMIn
      rw [addMul32Bytes_size] at hRaOut
      rcases hRaOut with hLt | hGe
      · exact absurd hMIn.1 (by omega)
      · exact absurd hMIn.2 (by omega)
    · rcases hExt.2.2.1 e hEG with hIn68 | ⟨_, h68⟩
      · exfalso
        have hEPcEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.pc = e.pc :=
          hEs.stageMatch.1
        rw [hEPcEq, addMul32Bytes_size] at hNotIn
        exact hNotIn hIn68
      · exact h68
  have hEInst : e.inst = 0x00000013#32 := by
    rw [← hEs.fetchedCode, hEx68]
    exact (word_at_nop hFull.pipe.codeMemHasImg hM2Pad).1
  have hCtrlEq := hEs.stageMatch.2.2.2.1
  have hMem0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.memEn = 0#1 := by
    rw [hCtrlEq, hEInst]; rfl
  have hBrInc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.branchCtrl =
      BranchCtrl.inc.toQ := by
    rw [hCtrlEq, hEInst]; rfl
  exact ⟨hMem0, hBrInc⟩

open Kraken.RISCV
open Kraken.RISCV.CT
open Std

/-- Construct a valid `Rv32SmoothSec CtMemEqual32Sec` for `ctMemEqual32_byteIsConstantTimeAt`. -/
private theorem ctMemEqual32_ct_sec_setup
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat) (xs ys : List (BitVec 32))
    (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen : xs.length = n) (hYLen : ys.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hXMem0 : PhysMemHasWords32 mem0 xPtr xs) (hYMem0 : PhysMemHasWords32 mem0 yPtr ys)
    (hX0 : regs0 ⟨0, by decide⟩ = 0#32) (hRa : regs0 ⟨1, by decide⟩ = ra)
    (hSp : regs0 ⟨2, by decide⟩ = sp0) (hA0 : regs0 ⟨10, by decide⟩ = xPtr)
    (hA1 : regs0 ⟨11, by decide⟩ = yPtr) (hA2 : regs0 ⟨12, by decide⟩ = BitVec.ofNat 32 n) :
    let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
      ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
    ∃ sec : LeanQbe.T.Rv32.Rv32SmoothSec CtMemEqual32Sec,
      sec.srcSec.xs = xs ∧ sec.srcSec.ys = ys ∧ sec.codeMem = ∅ ∧
      sec.s.regs = regFileOfBao1x regs0 ∧
      sec.srcSec.m =
        ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (xPtr.zeroExtend 64)).union
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys).At (yPtr.zeroExtend 64)) ∧
      CtMemEqual32Valid pub.srcPub sec.srcSec ∧
      LeanQbe.T.Rv32.MemEmb sec.m32 sec.srcSec.m ∧
      LeanQbe.T.Rv32.Rv32ArgsIn (as := [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i32])
        sec.s.regs (pub.srcPub.xPtr, pub.srcPub.yPtr, BitVec.ofNat 32 pub.srcPub.n, ()) ∧
      sec.s.regs.get .ra = ra ∧ sec.s.regs.get .sp = pub.sp0 ∧
      pub.sp0.toNat % 16 = 0 ∧ ctMemEqual32StackBound ≤ pub.sp0.toNat ∧
      (sec.s.dmem =⋆
        Eq sec.m32 ⋆ Stack.Reserve ctMemEqual32StackBound pub.sp0 ⋆ Std.ExtHashMap.emp) ∧
      sec.s.dmem.inter sec.codeMem = ∅ ∧
      regsAgree32 regs0 sec.s.regs ∧
      memAgrees32 mem0 (sec.s.dmem.union sec.codeMem) ∧
      KrakenDmemInM2 ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
        Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
  let xBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  have hXBsLen : xBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [xBs, hb, hXLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hYBsLen : yBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [yBs, hb, hYLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) ys
  let xMem32 : _root_.Mem 32 := xBs.At xPtr
  let yMem32 : _root_.Mem 32 := yBs.At yPtr
  let m32 : _root_.Mem 32 := xMem32.union yMem32
  let xMem64 : _root_.Mem 64 := xBs.At (xPtr.zeroExtend 64)
  let yMem64 : _root_.Mem 64 := yBs.At (yPtr.zeroExtend 64)
  let m64 : _root_.Mem 64 := xMem64.union yMem64
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 ctMemEqual32StackBound
  let stackBs : List UInt8 := physMemReadBytes mem0 stackBase ctMemEqual32StackBound
  let stackMem : _root_.Mem 32 := stackBs.At stackBase
  let kdmem : _root_.Mem 32 := m32.union stackMem
  let kregs : RegFile 32 := regFileOfBao1x regs0
  let kdata : MachineData 32 := { regs := kregs, dmem := kdmem }
  let sec : LeanQbe.T.Rv32.Rv32SmoothSec CtMemEqual32Sec :=
    { s := kdata, m32 := m32, codeMem := ∅, srcSec := ⟨xs, ys, m64⟩ }
  have hStackLen : stackBs.length = ctMemEqual32StackBound :=
    physMemReadBytes_length mem0 stackBase ctMemEqual32StackBound
  have hStackBaseNat : stackBase.toNat = sp0.toNat - ctMemEqual32StackBound := by
    dsimp only [stackBase]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  have hXNw := hXM2.no_wrap; have hYNw := hYM2.no_wrap; have hStackNw := hStackM2.no_wrap
  have hDisjX : xMem32.inter stackMem = ∅ :=
    disjoint_At_of_ranges (by rw [hXBsLen]; omega) (by rw [hStackLen]; omega)
      (by rw [hXBsLen, hStackLen, hStackBaseNat]
          exact hXDisj.elim Or.inl (fun h => Or.inr (by omega)))
  have hDisjY : yMem32.inter stackMem = ∅ :=
    disjoint_At_of_ranges (by rw [hYBsLen]; omega) (by rw [hStackLen]; omega)
      (by rw [hYBsLen, hStackLen, hStackBaseNat]
          exact hYDisj.elim Or.inl (fun h => Or.inr (by omega)))
  have hDisj : m32.inter stackMem = ∅ := union_inter_empty hDisjX hDisjY
  have hxMem0 : ∀ (a : BitVec 32) (b : UInt8), xMem32[a]? = some b → mem0 a = b.toBitVec :=
    (physMemHasWords32_iff_bytesOf mem0 xs xPtr (by omega)).mp hXMem0
  have hyMem0 : ∀ (a : BitVec 32) (b : UInt8), yMem32[a]? = some b → mem0 a = b.toBitVec :=
    (physMemHasWords32_iff_bytesOf mem0 ys yPtr (by omega)).mp hYMem0
  have hMem0 : memAgrees32 mem0 kdmem := by
    intro a b hab
    rw [ExtHashMap.get?_eq_getElem?] at hab
    change (m32.union stackMem)[a]? = some b at hab
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
    cases h2 : stackMem[a]? with
    | some b2 =>
      rw [h2, Option.some_or, Option.some.injEq] at hab; subst hab
      exact physMemReadBytes_At_eq mem0 stackBase ctMemEqual32StackBound (by decide) a b2 h2
    | none =>
      rw [h2, Option.none_or] at hab
      change (xMem32.union yMem32)[a]? = some b at hab
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
      cases hy : yMem32[a]? with
      | some by_ =>
        rw [hy, Option.some_or, Option.some.injEq] at hab; subst hab; exact hyMem0 a by_ hy
      | none => rw [hy, Option.none_or] at hab; exact hxMem0 a b hab
  have hDom0 : KrakenDmemInM2 ⟨{ kdata with dmem := kdmem.union ∅ },
      Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
    intro a ha
    rw [mem32_union_empty, ExtHashMap.get?_eq_getElem?] at ha
    change (m32.union stackMem)[a]? ≠ none at ha
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at ha
    cases h2 : stackMem[a]? with
    | some _ =>
      have hm2 : a ∈ stackMem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h2])
      rw [mem_At_iff] at hm2; rcases hm2 with ⟨i, hi, rfl⟩
      rw [hStackLen] at hi; exact hStackM2.offset_inM2 (by change i < 96 at hi; omega)
    | none =>
      rw [h2, Option.none_or] at ha
      change (xMem32.union yMem32)[a]? ≠ none at ha
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at ha
      cases hy : yMem32[a]? with
      | some _ =>
        have hmY : a ∈ yMem32 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hy])
        rw [mem_At_iff] at hmY; rcases hmY with ⟨i, hi, rfl⟩
        rw [hYBsLen] at hi; exact hYM2.offset_inM2 hi
      | none =>
        rw [hy, Option.none_or] at ha
        have hmX : a ∈ xMem32 :=
          ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr ha)
        rw [mem_At_iff] at hmX; rcases hmX with ⟨i, hi, rfl⟩
        rw [hXBsLen] at hi; exact hXM2.offset_inM2 hi
  have hembX := memEmb_At xPtr xBs (by rw [hXBsLen]; omega)
  have hembY := memEmb_At yPtr yBs (by rw [hYBsLen]; omega)
  have hemb0 := memEmb_union hembX hembY
  have hAgree64 : ∀ (k : BitVec 64) (v1 v2 : UInt8),
      xMem64[k]? = some v1 → yMem64[k]? = some v2 → v1 = v2 := by
    intro k v1 v2 h1 h2
    by_cases hk : k.toNat < 2 ^ 32
    · have e1 := LeanQbe.T.Rv32.memEmb_get?_lt hembX hk
      have e2 := LeanQbe.T.Rv32.memEmb_get?_lt hembY hk
      rw [h1] at e1; rw [h2] at e2
      exact UInt8.toBitVec_inj.mp
        ((hxMem0 (k.setWidth 32) v1 e1.symm).symm.trans (hyMem0 (k.setWidth 32) v2 e2.symm))
    · have e1 := hembX k; simp only [hk, ↓reduceIte] at e1; rw [e1] at h1; cases h1
  have hxSep : ∃ Rx, m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (xPtr.zeroExtend 64) xs ⋆ Rx := by
    obtain ⟨Rx, hRx⟩ := union_sep_left_of_agree hAgree64
    obtain ⟨m1, m2, hmEq, hDisjM, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hRx; subst hm1
    exact ⟨Rx, LeanQbe.T.sep_iff.mpr ⟨xMem64, m2, hmEq, hDisjM,
      LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (xPtr.zeroExtend 64) xs (by
        show 4 * xs.length ≤ 2 ^ 64; omega), hm2⟩⟩
  have hySep : ∃ Ry, m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (yPtr.zeroExtend 64) ys ⋆ Ry := by
    obtain ⟨Ry, hRy⟩ := union_sep_right_of_agree hAgree64
    obtain ⟨m1, m2, hmEq, hDisjM, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hRy; subst hm1
    exact ⟨Ry, LeanQbe.T.sep_iff.mpr ⟨yMem64, m2, hmEq, hDisjM,
      LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (yPtr.zeroExtend 64) ys (by
        show 4 * ys.length ≤ 2 ^ 64; omega), hm2⟩⟩
  have hxB64 : (xPtr.zeroExtend 64).toNat + 4 * n < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := xPtr.isLt; omega : xPtr.toNat < 2 ^ 64)]; exact hXNw
  have hyB64 : (yPtr.zeroExtend 64).toNat + 4 * n < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := yPtr.isLt; omega : yPtr.toNat < 2 ^ 64)]; exact hYNw
  refine ⟨sec, rfl, rfl, rfl, rfl, rfl, ⟨hXLen, hYLen, hxB64, hyB64, hxSep, hySep⟩, hemb0,
    ⟨congrArg (fun x : BitVec 32 => x.zeroExtend 64) hA0.symm,
     congrArg (fun x : BitVec 32 => x.zeroExtend 64) hA1.symm, hA2, trivial⟩,
    hRa, hSp, hSp16, hSpBound, ?_, mem32_inter_empty _, regsAgree32_of_regFileOfBao1x hX0,
    by dsimp only [sec, kdata]; rw [mem32_union_empty]; exact hMem0, hDom0⟩
  dsimp only [sec, kdata]; rw [Std.ExtHashMap.sep_emp]
  exact LeanQbe.T.sep_iff.mpr ⟨m32, stackMem, rfl, hDisj, rfl, ⟨stackBs, hStackLen, rfl⟩⟩

private theorem ctMemEqual32_ct_extract_post
    {xPtr yPtr sp0 : BitVec 32} {n : Nat} {xs ys : List (BitVec 32)}
    {regs0 regsT : Fin 32 → BitVec 32} {mem0 memT : PhysMem}
    {ks_f : MachineState 32}
    (hXLen : xs.length = n) (hYLen : ys.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXMem0 : PhysMemHasWords32 mem0 xPtr xs) (hYMem0 : PhysMemHasWords32 mem0 yPtr ys)
    (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hP : ks_f.data.regs.get .a0 = (if xs == ys then 1#32 else 0#32) ∧
      LeanQbe.T.Rv32.Rv32Restored (regFileOfBao1x regs0) ks_f.data.regs ∧
      ∃ d' m32',
        ks_f.data.dmem = d'.union ∅ ∧ d'.inter ∅ = ∅ ∧
        LeanQbe.T.Rv32.MemEmb m32'
          (((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (xPtr.zeroExtend 64)).union
            ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys).At (yPtr.zeroExtend 64))) ∧
        (d' =⋆ Eq m32' ⋆ Stack.Reserve ctMemEqual32StackBound sp0 ⋆ Std.ExtHashMap.emp))
    (hRegsT : regsAgree32 regsT ks_f.data.regs) (hMemT : memAgrees32 memT ks_f.data.dmem) :
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧ PhysMemHasWords32 memT yPtr ys := by
  rcases hP with ⟨ha0K, hrest, d', m32', hdmemEq, _, hemb', hd'⟩
  let xBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  have hXBsLen : xBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [xBs, hb, hXLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hYBsLen : yBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [yBs, hb, hYLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) ys
  have hXNw := hXM2.no_wrap; have hYNw := hYM2.no_wrap
  have hemb0 := memEmb_union
    (memEmb_At xPtr xBs (by rw [hXBsLen]; omega))
    (memEmb_At yPtr yBs (by rw [hYBsLen]; omega))
  have hm32Eq : m32' = (xBs.At xPtr).union (yBs.At yPtr) := memEmb_inj_left hemb' hemb0
  subst hm32Eq
  have hxMem0 := (physMemHasWords32_iff_bytesOf mem0 xs xPtr (by omega)).mp hXMem0
  have hyMem0 := (physMemHasWords32_iff_bytesOf mem0 ys yPtr (by omega)).mp hYMem0
  rw [mem32_union_empty] at hdmemEq; rw [Std.ExtHashMap.sep_emp] at hd'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hRegsT .zero; change 0#32 = regsT ⟨0, by decide⟩ at h; exact h.symm
  · have h := hRegsT .a0; change ks_f.data.regs.get .a0 = regsT ⟨10, by decide⟩ at h
    rw [← h, ha0K]
  · have h := hRegsT .sp; change ks_f.data.regs.get .sp = regsT ⟨2, by decide⟩ at h
    rw [← h, hrest.1]; exact hSp
  · intro r hr
    have hmap : calleeSavedRegs = LeanQbe.T.Rv32.calleeSaved.map Reg.toFin := rfl
    rw [hmap, List.mem_map] at hr; rcases hr with ⟨kr, hkr, rfl⟩
    have h0 : (regFileOfBao1x regs0).get kr = regs0 kr.toFin := by
      cases kr <;> first | rfl | simp [LeanQbe.T.Rv32.calleeSaved] at hkr
    rw [← hRegsT kr, hrest.2 kr hkr, h0]
  · rw [physMemHasWords32_iff_bytesOf memT xs xPtr (by omega)]
    intro a b hab
    have hm : ((xBs.At xPtr).union (yBs.At yPtr))[a]? = some b := by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      cases hy : (yBs.At yPtr)[a]? with
      | none => rw [Option.none_or]; exact hab
      | some by_ =>
        rw [Option.some_or]
        have hEq : by_ = b := UInt8.toBitVec_inj.mp ((hyMem0 a by_ hy).symm.trans (hxMem0 a b hab))
        rw [hEq]
    have hkd : ks_f.data.dmem[a]? = some b := by
      rw [hdmemEq]; exact LeanQbe.T.Rv32.mem32_get?_of_union hm hd'
    rw [← ExtHashMap.get?_eq_getElem?] at hkd; exact hMemT a b hkd
  · rw [physMemHasWords32_iff_bytesOf memT ys yPtr (by omega)]
    intro a b hab
    have hm : ((xBs.At xPtr).union (yBs.At yPtr))[a]? = some b := by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hab, Option.some_or]
    have hkd : ks_f.data.dmem[a]? = some b := by
      rw [hdmemEq]; exact LeanQbe.T.Rv32.mem32_get?_of_union hm hd'
    rw [← ExtHashMap.get?_eq_getElem?] at hkd; exact hMemT a b hkd

private theorem addMul32_ct_sec_setup
    (baseAddr ra sp0 a b c : BitVec 32) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : addMul32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound)
    (hX0 : regs0 ⟨0, by decide⟩ = 0#32) (hRa : regs0 ⟨1, by decide⟩ = ra)
    (hSp : regs0 ⟨2, by decide⟩ = sp0) (hA0 : regs0 ⟨10, by decide⟩ = a)
    (hA1 : regs0 ⟨11, by decide⟩ = b) (hA2 : regs0 ⟨12, by decide⟩ = c) :
    let pub : LeanQbe.T.Rv32.Rv32SmoothPub Unit := ⟨sp0, ()⟩
    ∃ sec : LeanQbe.T.Rv32.Rv32SmoothSec LeanQbe.T.Rv32.AddMul32Sec,
      sec.srcSec.a = a ∧ sec.srcSec.b = b ∧ sec.srcSec.c = c ∧ sec.codeMem = ∅ ∧
      sec.s.regs = regFileOfBao1x regs0 ∧
      LeanQbe.T.Rv32.MemEmb sec.m32 sec.srcSec.m ∧
      LeanQbe.T.Rv32.Rv32ArgsIn (as := [LeanQbe.T.i32, LeanQbe.T.i32, LeanQbe.T.i32])
        sec.s.regs (sec.srcSec.a, sec.srcSec.b, sec.srcSec.c, ()) ∧
      sec.s.regs.get .ra = ra ∧ sec.s.regs.get .sp = pub.sp0 ∧
      pub.sp0.toNat % 16 = 0 ∧ addMul32StackBound ≤ pub.sp0.toNat ∧
      (sec.s.dmem =⋆
        Eq sec.m32 ⋆ Stack.Reserve addMul32StackBound pub.sp0 ⋆ Std.ExtHashMap.emp) ∧
      sec.s.dmem.inter sec.codeMem = ∅ ∧
      regsAgree32 regs0 sec.s.regs ∧
      memAgrees32 mem0 (sec.s.dmem.union sec.codeMem) ∧
      KrakenDmemInM2 ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
        Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 addMul32StackBound
  let stackBs : List UInt8 := physMemReadBytes mem0 stackBase addMul32StackBound
  let kdmem : _root_.Mem 32 := stackBs.At stackBase
  let kregs : RegFile 32 := regFileOfBao1x regs0
  let kdata : MachineData 32 := { regs := kregs, dmem := kdmem }
  let sec : LeanQbe.T.Rv32.Rv32SmoothSec LeanQbe.T.Rv32.AddMul32Sec :=
    { s := kdata, m32 := ∅, codeMem := ∅, srcSec := ⟨a, b, c, ∅⟩ }
  have hStackLen : stackBs.length = addMul32StackBound :=
    physMemReadBytes_length mem0 stackBase addMul32StackBound
  have hMem0 : memAgrees32 mem0 kdmem := fun addr b hab => by
    rw [ExtHashMap.get?_eq_getElem?] at hab
    exact physMemReadBytes_At_eq mem0 stackBase addMul32StackBound (by decide) addr b hab
  have hDom0 : KrakenDmemInM2 ⟨{ kdata with dmem := kdmem.union ∅ },
      Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
    intro addr hne
    rw [mem32_union_empty, ExtHashMap.get?_eq_getElem?] at hne
    have hMem : addr ∈ stackBs.At stackBase :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr hne)
    rw [mem_At_iff] at hMem; rcases hMem with ⟨i, hi, rfl⟩
    rw [hStackLen] at hi; exact hStackM2.offset_inM2 hi
  have heqEmp : (Eq (∅ : _root_.Mem 32)) = Std.ExtHashMap.emp :=
    funext fun m => propext ⟨fun h => LeanQbe.T.emp_iff.mpr h.symm,
      fun h => (LeanQbe.T.emp_iff.mp h).symm⟩
  refine ⟨sec, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [sec],
    ⟨hA0, hA1, hA2, trivial⟩, hRa, hSp, hSp16, hSpBound, ?_, mem32_inter_empty _,
    regsAgree32_of_regFileOfBao1x hX0,
    by dsimp only [sec, kdata]; rw [mem32_union_empty]; exact hMem0, hDom0⟩
  dsimp only [sec, kdata]; rw [Std.ExtHashMap.sep_emp, heqEmp, Std.ExtHashMap.emp_sep]
  exact ⟨stackBs, hStackLen, rfl⟩

private theorem addMul32_ct_extract_post
    {a b c sp0 : BitVec 32} {regs0 regsT : Fin 32 → BitVec 32} {ks_f : MachineState 32}
    (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hP : ks_f.data.regs.get .a0 = a * b + c ∧
      LeanQbe.T.Rv32.Rv32Restored (regFileOfBao1x regs0) ks_f.data.regs)
    (hRegsT : regsAgree32 regsT ks_f.data.regs) :
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hRegsT .zero; change 0#32 = regsT ⟨0, by decide⟩ at h; exact h.symm
  · have h := hRegsT .a0; change ks_f.data.regs.get .a0 = regsT ⟨10, by decide⟩ at h
    rw [← h, hP.1]
  · have h := hRegsT .sp; change ks_f.data.regs.get .sp = regsT ⟨2, by decide⟩ at h
    rw [← h, hP.2.1]; exact hSp
  · intro r hr
    have hmap : calleeSavedRegs = LeanQbe.T.Rv32.calleeSaved.map Reg.toFin := rfl
    rw [hmap, List.mem_map] at hr; rcases hr with ⟨kr, hkr, rfl⟩
    have h0 : (regFileOfBao1x regs0).get kr = regs0 kr.toFin := by
      cases kr <;> first | rfl | simp [LeanQbe.T.Rv32.calleeSaved] at hkr
    rw [← hRegsT kr, hP.2.2 kr hkr, h0]

end PrivateCtBridgeHelpers

/-! ## Exported 100% Kraken-Free End-to-End Constant-Time Hardware & Silicon Bridges -/

public section

theorem ctMemEqual32_ct_vexCore_bridge
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (vs₁ vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen₁ : xs₁.length = n) (hYLen₁ : ys₁.length = n)
    (hXLen₂ : xs₂.length = n) (hYLen₂ : ys₂.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hRun₁ : Bao1xVexCoreRun ctMemEqual32Bytes baseAddr ra vs₁ env₁ inps₁ t₁)
    (hRun₂ : Bao1xVexCoreRun ctMemEqual32Bytes baseAddr ra vs₂ env₂ inps₂ t₂)
    (hPub0 : Bao1xCtVexPubInit (vs₁ 0) (vs₂ 0) (env₁ 0) (env₂ 0))
    (hPubIn : Bao1xCtVexPubInputsEq vs₁ vs₂ env₁ env₂ inps₁ inps₂ (min t₁ t₂))
    (hDbgRstEq : ∀ k < min t₁ t₂, qget((inps₁ k) .debugReset) = qget((inps₂ k) .debugReset))
    (hXMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem) xPtr xs₁)
    (hYMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem) yPtr ys₁)
    (hXMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem) xPtr xs₂)
    (hYMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem) yPtr ys₂)
    (hX0₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n)
    (hX0₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
    let regs₁0 := qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1
    let regs₁T := qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1
    let mem₁T  := applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem
    let regs₂0 := qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1
    let regs₂T := qvecGet (cpuRegFile qget((vs₂ t₂).1 .cpuAclk)).2.2.1
    let mem₂T  := applyPendingDbusWrites (cpuDbusAxi qget((vs₂ t₂).1 .cpuAclk)) (env₂ t₂).extMem
    t₁ = t₂ ∧
    coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
    (∃ (hwCycles : Nat) (hwObs : List CoreTimingObs),
      t₁ = hwCycles ∧ t₂ = hwCycles ∧
      coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ = hwObs ∧
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ = hwObs) ∧
    (DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧ (env₁ t₁).codeMem = (env₁ 0).codeMem ∧
     regs₁T ⟨0, by decide⟩ = 0#32 ∧ regs₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     regs₁T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₁T r = regs₁0 r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget((vs₂ t₂).1 .debugAclk) ∧ (env₂ t₂).codeMem = (env₂ 0).codeMem ∧
     regs₂T ⟨0, by decide⟩ = 0#32 ∧ regs₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     regs₂T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₂T r = regs₂0 r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) := by
  have hFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCode.1
  have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
  have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt baseAddr ra
    (fun _ _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
    ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
  obtain ⟨sec₁, hXs₁, hYs₁, hCm₁, hRg₁, hM64₁, hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ _ _
      hSp16 hSpBound hStackM2 hXLen₁ hYLen₁ hXM2 hYM2 hXDisj hYDisj hXMem₁ hYMem₁
      hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, hXs₂, hYs₂, hCm₂, hRg₂, hM64₂, hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₂ ys₂ _ _
      hSp16 hSpBound hStackM2 hXLen₂ hYLen₂ hXM2 hYM2 hXDisj hYDisj hXMem₂ hYMem₂
      hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := bao1xVexCore_ct_joint_lockstep_specInv Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x
    ctMemEqual32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₁ hKRa₁)
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₂ hKRa₂)
    (CtMemPairSpecInv baseAddr)
    (fun _ _ _ _ _ _ hC₁ _ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂ hR₁ hR₂ =>
      ctMemPairSpecInv_init hC₁ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂
        (by have := (hR₁ .sp).symm.trans (hKSp₁.trans (hKSp₂.symm.trans (hR₂ .sp))); exact this))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂
        hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂ hCm₁ hStt₁
        hCm₂ hStt₂ =>
      ctMemPairSpecInv_preserve hM2P hCode.2.1 hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂
        hSp₁ hSp₂ hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂
        hCm₁ hStt₁ hCm₂ hStt₂)
    (fun _ _ _ _ _ hStg hF₁ hSp₁ _ hPair =>
      ctMemEqual32_specEx_of_pairInv hM2P hCode.2.1 hCode.2.2.2 hStg hF₁ hSp₁ hPair)
    vs₁ vs₂ env₁ env₂ inps₁ inps₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hPubIn hDbgRstEq hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hCd₁, hCd₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, hMmT₁, _, hRgT₂, hMmT₂, _⟩⟩
  rw [hXs₁, hYs₁, hCm₁, hRg₁, hM64₁] at hP₁
  rw [hXs₂, hYs₂, hCm₂, hRg₂, hM64₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩ :=
    ctMemEqual32_ct_extract_post hXLen₁ hYLen₁ hXM2 hYM2 hXMem₁ hYMem₁ hSp₁ hP₁ hRgT₁ hMmT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩ :=
    ctMemEqual32_ct_extract_post hXLen₂ hYLen₂ hXM2 hYM2 hXMem₂ hYMem₂ hSp₂ hP₂ hRgT₂ hMmT₂
  exact ⟨htEq, hObsEq, ⟨t₁, _, rfl, htEq.symm, rfl, hObsEq.symm⟩,
    ⟨hId₁, hCd₁, hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩,
    ⟨hId₂, hCd₂, hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩⟩

theorem ctMemEqual32_ct_quartz_bridge
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (q0₁ q0₂ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen₁ : xs₁.length = n) (hYLen₁ : ys₁.length = n)
    (hXLen₂ : xs₂.length = n) (hYLen₂ : ys₂.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hRun₁ : Bao1xQuartzChipRun ctMemEqual32Bytes baseAddr ra q0₁ inputs₁ ramTrace₁ envTrace₁
      coreEnv₁ t₁)
    (hRun₂ : Bao1xQuartzChipRun ctMemEqual32Bytes baseAddr ra q0₂ inputs₂ ramTrace₂ envTrace₂
      coreEnv₂ t₂)
    (hPub0 : Bao1xCtChipPubInit (q0₁, ramTrace₁ 0) (q0₂, ramTrace₂ 0) (envTrace₁ 0) (envTrace₂ 0))
    (hPubIn : Bao1xCtChipPubInputsEq q0₁ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hXMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem) xPtr xs₁)
    (hYMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem) yPtr ys₁)
    (hXMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem) xPtr xs₂)
    (hYMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem) yPtr ys₂)
    (hX0₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n)
    (hX0₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    let regs₁0 := qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1
    let regs₁T := qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1
    let mem₁T :=
      applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem
    let regs₂0 := qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1
    let regs₂T := qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1
    let mem₂T :=
      applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem
    t₁ = t₂ ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
     qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     regs₁T ⟨0, by decide⟩ = 0#32 ∧ regs₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     regs₁T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₁T r = regs₁0 r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
     qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     regs₂T ⟨0, by decide⟩ = 0#32 ∧ regs₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     regs₂T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₂T r = regs₂0 r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) := by
  have hFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCode.1
  have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
  have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt baseAddr ra
    (fun _ _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
    ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
  obtain ⟨sec₁, hXs₁, hYs₁, hCm₁, hRg₁, hM64₁, hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ _ _
      hSp16 hSpBound hStackM2 hXLen₁ hYLen₁ hXM2 hYM2 hXDisj hYDisj hXMem₁ hYMem₁
      hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, hXs₂, hYs₂, hCm₂, hRg₂, hM64₂, hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₂ ys₂ _ _
      hSp16 hSpBound hStackM2 hXLen₂ hYLen₂ hXM2 hYM2 hXDisj hYDisj hXMem₂ hYMem₂
      hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := baochip1xQuartz_ct_joint_lockstep_specInv
    Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x
    ctMemEqual32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₁ hKRa₁)
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₂ hKRa₂)
    (CtMemPairSpecInv baseAddr)
    (fun _ _ _ _ _ _ hC₁ _ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂ hR₁ hR₂ =>
      ctMemPairSpecInv_init hC₁ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂
        (by have := (hR₁ .sp).symm.trans (hKSp₁.trans (hKSp₂.symm.trans (hR₂ .sp))); exact this))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂
        hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂ hCm₁ hStt₁
        hCm₂ hStt₂ =>
      ctMemPairSpecInv_preserve hM2P hCode.2.1 hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂
        hSp₁ hSp₂ hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂
        hCm₁ hStt₁ hCm₂ hStt₂)
    (fun _ _ _ _ _ hStg hF₁ hSp₁ _ hPair =>
      ctMemEqual32_specEx_of_pairInv hM2P hCode.2.1 hCode.2.2.2 hStg hF₁ hSp₁ hPair)
    q0₁ q0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hPubIn hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, hMmT₁, _, hRgT₂, hMmT₂, _⟩⟩
  rw [hXs₁, hYs₁, hCm₁, hRg₁, hM64₁] at hP₁
  rw [hXs₂, hYs₂, hCm₂, hRg₂, hM64₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩ :=
    ctMemEqual32_ct_extract_post hXLen₁ hYLen₁ hXM2 hYM2 hXMem₁ hYMem₁ hSp₁ hP₁ hRgT₁ hMmT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩ :=
    ctMemEqual32_ct_extract_post hXLen₂ hYLen₂ hXM2 hYM2 hXMem₂ hYMem₂ hSp₂ hP₂ hRgT₂ hMmT₂
  exact ⟨htEq, hObsEq,
    ⟨hId₁, hSy₁, hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩,
    ⟨hId₂, hSy₂, hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩⟩

theorem ctMemEqual32_ct_silicon_bridge
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen₁ : xs₁.length = n) (hYLen₁ : ys₁.length = n)
    (hXLen₂ : xs₂.length = n) (hYLen₂ : ys₂.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hRun₁ : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hRun₂ : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPub0 : Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0))
    (hPubIn : Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hXMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) xPtr xs₁)
    (hYMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) yPtr ys₁)
    (hXMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) xPtr xs₂)
    (hYMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) yPtr ys₂)
    (hX0₁ : siliconAbsReg hBij invBit a0₁ ⟨0, by decide⟩ = 0#32)
    (hRa₁ : siliconAbsReg hBij invBit a0₁ ⟨1, by decide⟩ = ra)
    (hSp₁ : siliconAbsReg hBij invBit a0₁ ⟨2, by decide⟩ = sp0)
    (hA0₁ : siliconAbsReg hBij invBit a0₁ ⟨10, by decide⟩ = xPtr)
    (hA1₁ : siliconAbsReg hBij invBit a0₁ ⟨11, by decide⟩ = yPtr)
    (hA2₁ : siliconAbsReg hBij invBit a0₁ ⟨12, by decide⟩ = BitVec.ofNat 32 n)
    (hX0₂ : siliconAbsReg hBij invBit a0₂ ⟨0, by decide⟩ = 0#32)
    (hRa₂ : siliconAbsReg hBij invBit a0₂ ⟨1, by decide⟩ = ra)
    (hSp₂ : siliconAbsReg hBij invBit a0₂ ⟨2, by decide⟩ = sp0)
    (hA0₂ : siliconAbsReg hBij invBit a0₂ ⟨10, by decide⟩ = xPtr)
    (hA1₂ : siliconAbsReg hBij invBit a0₂ ⟨11, by decide⟩ = yPtr)
    (hA2₂ : siliconAbsReg hBij invBit a0₂ ⟨12, by decide⟩ = BitVec.ofNat 32 n) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    let mem₁T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem
    let mem₂T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) := by
  have hFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCode.1
  have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
  have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt baseAddr ra
    (fun _ _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
    ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
  obtain ⟨sec₁, hXs₁, hYs₁, hCm₁, hRg₁, hM64₁, hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ _ _
      hSp16 hSpBound hStackM2 hXLen₁ hYLen₁ hXM2 hYM2 hXDisj hYDisj hXMem₁ hYMem₁
      hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, hXs₂, hYs₂, hCm₂, hRg₂, hM64₂, hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₂ ys₂ _ _
      hSp16 hSpBound hStackM2 hXLen₂ hYLen₂ hXM2 hYM2 hXDisj hYDisj hXMem₂ hYMem₂
      hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := baochip1xSilicon_ct_joint_lockstep_specInv
    Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x hBij invBit hStep
    ctMemEqual32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₁ hKRa₁)
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₂ hKRa₂)
    (CtMemPairSpecInv baseAddr)
    (fun _ _ _ _ _ _ hC₁ _ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂ hR₁ hR₂ =>
      ctMemPairSpecInv_init hC₁ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂
        (by have := (hR₁ .sp).symm.trans (hKSp₁.trans (hKSp₂.symm.trans (hR₂ .sp))); exact this))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂
        hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂ hCm₁ hStt₁
        hCm₂ hStt₂ =>
      ctMemPairSpecInv_preserve hM2P hCode.2.1 hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂
        hSp₁ hSp₂ hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂
        hCm₁ hStt₁ hCm₂ hStt₂)
    (fun _ _ _ _ _ hStg hF₁ hSp₁ _ hPair =>
      ctMemEqual32_specEx_of_pairInv hM2P hCode.2.1 hCode.2.2.2 hStg hF₁ hSp₁ hPair)
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hPubIn hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, hMmT₁, _, hRgT₂, hMmT₂, _⟩⟩
  rw [hXs₁, hYs₁, hCm₁, hRg₁, hM64₁] at hP₁
  rw [hXs₂, hYs₂, hCm₂, hRg₂, hM64₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩ :=
    ctMemEqual32_ct_extract_post hXLen₁ hYLen₁ hXM2 hYM2 hXMem₁ hYMem₁ hSp₁ hP₁ hRgT₁ hMmT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩ :=
    ctMemEqual32_ct_extract_post hXLen₂ hYLen₂ hXM2 hYM2 hXMem₂ hYMem₂ hSp₂ hP₂ hRgT₂ hMmT₂
  exact ⟨htEq, hObsEq,
    ⟨hId₁, hSy₁, hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩,
    ⟨hId₂, hSy₂, hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩⟩

theorem ctMemEqual32_ct_silicon_cert_bridge
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    let mem₁T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem
    let mem₂T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem
    Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra →
    sp0.toNat % 16 = 0 → ctMemEqual32StackBound ≤ sp0.toNat →
    InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128 →
    xs₁.length = n → ys₁.length = n → xs₂.length = n → ys₂.length = n →
    InM2Aperture xPtr (4 * n) → InM2Aperture yPtr (4 * n) →
    (xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat) →
    (yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat) →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ →
    Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0) →
    Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂) →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) xPtr xs₁ →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) yPtr ys₁ →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) xPtr xs₂ →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) yPtr ys₂ →
    siliconAbsReg hBij invBit a0₁ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₁ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₁ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₁ ⟨10, by decide⟩ = xPtr →
    siliconAbsReg hBij invBit a0₁ ⟨11, by decide⟩ = yPtr →
    siliconAbsReg hBij invBit a0₁ ⟨12, by decide⟩ = BitVec.ofNat 32 n →
    siliconAbsReg hBij invBit a0₂ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₂ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₂ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₂ ⟨10, by decide⟩ = xPtr →
    siliconAbsReg hBij invBit a0₂ ⟨11, by decide⟩ = yPtr →
    siliconAbsReg hBij invBit a0₂ ⟨12, by decide⟩ = BitVec.ofNat 32 n →
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) :=
  ctMemEqual32_ct_silicon_bridge (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ xs₂ ys₂
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂

theorem addMul32_ct_silicon_cert_bridge
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    Bao1xCodeLayout addMul32Bytes baseAddr ra →
    Bao1xStackLayout sp0 addMul32StackBound →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ →
    Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0) →
    Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂) →
    siliconAbsReg hBij invBit a0₁ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₁ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₁ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₁ ⟨10, by decide⟩ = a₁ →
    siliconAbsReg hBij invBit a0₁ ⟨11, by decide⟩ = b₁ →
    siliconAbsReg hBij invBit a0₁ ⟨12, by decide⟩ = c₁ →
    siliconAbsReg hBij invBit a0₂ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₂ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₂ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₂ ⟨10, by decide⟩ = a₂ →
    siliconAbsReg hBij invBit a0₂ ⟨11, by decide⟩ = b₂ →
    siliconAbsReg hBij invBit a0₂ ⟨12, by decide⟩ = c₂ →
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = a₁ * b₁ + c₁ ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r)) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = a₂ * b₂ + c₂ ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r)) := by
  extract_lets hBij eff₁ eff₂ a₁T a₂T _q₁T _q₂T
  intro hCode hStack hRun₁ hRun₂ hPub0 hPubIn
    hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁ hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hFit : baseAddr.toNat + addMul32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM284 : InM2Aperture baseAddr 84 := by simpa [addMul32Bytes_size] using hCode.1
  have hM2Img : InM2Aperture baseAddr addMul32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.addMul32_byteIsConstantTimeAt baseAddr ra
    (fun _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub Unit := ⟨sp0, ()⟩
  obtain ⟨sec₁, ha₁, hb₁, hc₁, hCm₁, hRg₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    addMul32_ct_sec_setup baseAddr ra sp0 a₁ b₁ c₁ _ _
      hStack.1 hStack.2.1 hStack.2.2 hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, ha₂, hb₂, hc₂, hCm₂, hRg₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    addMul32_ct_sec_setup baseAddr ra sp0 a₂ b₂ c₂ _ _
      hStack.1 hStack.2.1 hStack.2.2 hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := baochip1xSilicon_ct_joint_lockstep_specInv
    Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x hBij invBit (siliconStepEquiv_of_cert hCert)
    addMul32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (addMul32CtGuardPolicy baseAddr ra _ _ hM284 hCode.2.1 hCode.2.2.2)
    (addMul32CtGuardPolicy baseAddr ra _ _ hM284 hCode.2.1 hCode.2.2.2)
    (fun _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ => trivial)
    (fun _ _ _ _ _ _ hF₁ hSp₁ hExt₁ _ =>
      specExLeakAgree_of_ctSafe
        (addMul32_specExCtSafe_of_extraInv hF₁ hSp₁
          (by rwa [addMul32GuardPolicy_extraInv] at hExt₁) hM284 hCode.2.1 hCode.2.2.2))
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hPubIn hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, _, _, hRgT₂, _, _⟩⟩
  rw [ha₁, hb₁, hc₁, hRg₁] at hP₁
  rw [ha₂, hb₂, hc₂, hRg₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁⟩ := addMul32_ct_extract_post hSp₁ ⟨hP₁.1, hP₁.2.1⟩ hRgT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂⟩ := addMul32_ct_extract_post hSp₂ ⟨hP₂.1, hP₂.2.1⟩ hRgT₂
  exact ⟨htEq, hObsEq,
    ⟨hId₁, hSy₁, hx0₁, ha0₁, hsp₁, hcs₁⟩,
    ⟨hId₂, hSy₂, hx0₂, ha0₂, hsp₂, hcs₂⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
