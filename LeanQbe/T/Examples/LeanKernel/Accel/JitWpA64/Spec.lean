/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Lower
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Spec
public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode-V Zero-SFI AArch64 Machine-State Invariant & Direct `stepB` Bridge (`JitWpA64.Spec`)

Defines:
1. `WpCodeOk m img`: direct byte-level validity of `lowerWpMod m` (zero `Host`, zero `ImageCheck`).
2. `WpCtx`, `WpCtxOk` (requiring only `headerOk ctx.m = true` — NO `ModuleOk`!), `wpSavedStackWords`
   (only 4 regs `[X19, X22, X29, X30]` = 32 B!), `WpCallStackRel`, `WpMemInv`, `WpStateInv`
   (pinning only `X19 = arenaBase`, `X22 = fp`, `SP` — NO `X20`/`X21`/`X23`/`X24`, `fuel`, or
   `GuardInv`!), and `WpAtOk` (at `wpOkIdx = 33`).
3. Direct `wpStepB_at_idx` and `wpByteStep1_at_idx` connecting `lowerWpMod m` straight to
   `Arm64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open Kraken.AArch64

@[expose] public section

/-! ## 1. Direct Code-Image Invariant (`WpCodeOk`) -/

def WpCodeOk (m : FlatMod0) (img : CodeImage) : Prop :=
  let prog := lowerWpMod m
  img.arch = .aarch64 ∧
  img.entry? jitWpEntrySym = some 0 ∧
  img.text.size = 4 * prog.length ∧
  prog.length < wpMaxInstrs ∧
  ∀ (k : Nat) (hk : k < prog.length),
    ∃ w32,
      encodeJitInstr prog[k] = .ok w32 ∧
      readU32LE img.text (4 * k) = w32 ∧
      noLitAddrInstr prog[k] = true ∧
      opClean prog[k].operation = true ∧
      (∀ {rt bit tgt}, prog[k] ≠ ⟨.W32, .TBZ rt bit tgt⟩) ∧
      (∀ {rt bit tgt}, prog[k] ≠ ⟨.W32, .TBNZ rt bit tgt⟩)

/-! ## 2. Minimal Mode-V Simulation Invariant (`WpCtx`, `WpCallStackRel`, `WpStateInv`) -/

structure WpCtx where
  m : FlatMod0
  img : CodeImage
  baseAddr : Int64
  ra : Int64
  sEntry : MachineData
  inPtr : BitVec 64
  inBs : List UInt8
  arenaBase : BitVec 64
  arenaLen : Nat
  frameBase : BitVec 64
  frameR : Mem 64 → Prop

structure WpCtxOk (ctx : WpCtx) : Prop where
  hdr_ok : headerOk ctx.m = true
  code_ok : WpCodeOk ctx.m ctx.img
  base_align : ctx.baseAddr.toUInt64.toNat % 4 = 0
  base_fit : ctx.baseAddr.toUInt64.toNat + ctx.img.text.size < 2 ^ 64
  sp_align : ctx.sEntry.regs.SP.toNat % 16 = 0
  ra_eq : ctx.sEntry.regs.X30 = ctx.ra.toUInt64
  arena_le : ctx.arenaLen ≤ maxArenaLen
  in_le : ctx.inBs.length ≤ maxBufLen
  in_out_le : ctx.inBs.length + ctx.m.outLen ≤ ctx.arenaLen
  arena_nowrap : ctx.arenaBase.toNat + ctx.arenaLen < 2 ^ 64
  frame_nowrap : ctx.frameBase.toNat + jitWpFrameBufBytes ctx.m.maxDepth < 2 ^ 64

/-- Only four 64-bit registers (`X19, X22, X29, X30`) saved in the 32-byte entry stack frame! -/
def wpSavedStackWords (s : MachineData) : List (BitVec 64) :=
  [ s.regs.X19.toBitVec, s.regs.X22.toBitVec, s.regs.X29.toBitVec, s.regs.X30.toBitVec ]

/-- Inductive call-stack invariant tying `ExecState.frames` to zero-header frame buffer `fw`
(return address for a `call` at `(fnIdx, callPc)` is `wpInstrStartIdx m fnIdx callPc + 12`). -/
inductive WpCallStackRel (m : FlatMod0) (baseAddr : Int64) (fw : List (BitVec 64)) :
    List Frame → Nat → BitVec 64 → Prop
  | nil :
      WpCallStackRel m baseAddr fw [] 0
        (baseAddr + Int64.ofNat (4 * wpOkIdx)).toBitVec
  | cons {fr : Frame} {rest : List Frame} {d : Nat} {callerLr : BitVec 64}
      {fn : FlatFn0} {callPc : Nat} {callIns : Instr0} :
      getFn? m.fns fr.fnIdx = some fn →
      getInstr? fn.code callPc = some callIns →
      opKind callIns.op = .call →
      callIns.dst = fr.dstReg →
      fr.pc = callPc + 1 →
      fr.regs.length = fn.numRegs →
      fn.numRegs ≤ maxRegs →
      fr.dstReg < fn.numRegs →
      (∀ r < fr.regs.length,
        fw[jitWpFrameWords * d + r]? = some (BitVec.ofNat 64 (nthNat fr.regs r))) →
      fw[jitWpFrameWords * d + jitWpFrameLrSlot]? = some callerLr →
      WpCallStackRel m baseAddr fw rest d callerLr →
      WpCallStackRel m baseAddr fw (fr :: rest) (d + 1)
        (baseAddr + Int64.ofNat (4 * (wpInstrStartIdx m fr.fnIdx callPc + 12))).toBitVec

/-- Canonical 5-region separation-logic memory invariant for Mode-V execution. -/
def WpMemInv (ctx : WpCtx) (mem : List Nat) (fw : List (BitVec 64)) (dmem : Mem 64) : Prop :=
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq ((memToBytes mem).At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
      (wpSavedStackWords ctx.sEntry) ⋆
    ctx.frameR) dmem

/-- Minimal Mode-V simulation invariant (zero fuel, zero `GuardInv`, only `X19`, `X22`, `SP`
pinned; `X20, X21, X23..X29` completely untouched throughout execution!). -/
structure WpStateInv (ctx : WpCtx) (st : ExecState) (ms : MachineState) : Prop where
  fn_regs : ∃ fn, getFn? ctx.m.fns st.fnIdx = some fn ∧
    st.regs.length = fn.numRegs ∧ fn.numRegs ≤ maxRegs
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (4 * wpInstrStartIdx ctx.m st.fnIdx st.pc)
  mem_len : st.mem.length = ctx.arenaLen
  x19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase
  x22 : ms.data.regs.X22 =
    UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length))
  sp : ms.data.regs.SP =
    UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
  callee_untouched : ∀ r ∈ [XReg.X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
    ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r
  depth_eq : st.frames.length + st.remDepth = ctx.m.maxDepth
  fw_ex : ∃ (fw : List (BitVec 64)) (curLr : BitVec 64),
    fw.length = jitWpFrameBufWords ctx.m.maxDepth ∧
    (∀ r < st.regs.length,
      fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r))) ∧
    fw[jitWpFrameWords * st.frames.length + jitWpFrameLrSlot]? = some curLr ∧
    WpCallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length curLr ∧
    WpMemInv ctx st.mem fw ms.data.dmem

/-- Machine state positioned at `wpOkIdx = 33` right after `fn0` returns `rc` in `X0`. -/
structure WpAtOk (ctx : WpCtx) (rc : Nat) (mem : List Nat) (ms : MachineState) : Prop where
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (4 * wpOkIdx)
  x0_eq : ms.data.regs.X0 = UInt64.ofNat rc
  rc_lt : rc < u64Mod
  mem_len : mem.length = ctx.arenaLen
  sp : ms.data.regs.SP =
    UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
  callee_untouched : ∀ r ∈ [XReg.X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
    ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r
  fw_ex : ∃ fw : List (BitVec 64),
    fw.length = jitWpFrameBufWords ctx.m.maxDepth ∧
    WpMemInv ctx mem fw ms.data.dmem

end

/-! ## 3. Direct `stepB` / `byteStep1` Bridge & `WpCallStackRel.mono_hi` -/

public section

theorem wpStepB_at_idx {m : FlatMod0} {img : CodeImage}
    (hcode : WpCodeOk m img)
    {baseAddr : Int64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {k : Nat} (hk : k < (lowerWpMod m).length)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat (4 * k)) :
    stepB img baseAddr st .done =
      letI : Kraken.Labels := ⟨fun _ => none⟩
      (lowerWpMod m)[k].interp st.data ⟨st.pc, st.pc + Int64.ofNat 4⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  rcases hcode with ⟨_, _, hsz, _, hall⟩
  obtain ⟨w32, henc, hread, hnoLit, hopClean, hnoTbz, hnoTbnz⟩ := hall k hk
  have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + 4 * k := by
    rw [hpc]; exact pcNat_add_off hfit (by omega)
  have hin : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by omega
  have hoff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = 4 * k := by omega
  obtain ⟨dec, hdec, hmk⟩ := encodeInstr_sound noLabelResolver noPoolResolver (4 * k)
    (fun _ => none) (fun _ => none)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (lowerWpMod m)[k] w32 henc
  obtain ⟨hnormEq, hisSome⟩ := normInstr_eq_decodeToKrakenWith
    (readPool := readPoolWordAt img.text (4 * k))
    hmk hnoLit rfl (fun _ _ h => by cases h)
  have hdecKEx : ∃ ins', decodeToKraken img.text (4 * k) dec = some ins' := by
    unfold decodeToKraken
    cases h : decodeToKrakenWith (readPoolWordAt img.text (4 * k)) dec with
    | none => rw [h] at hisSome; cases hisSome
    | some ins' => exact ⟨ins', rfl⟩
  obtain ⟨ins', hdecK⟩ := hdecKEx
  have hnorm : normInstr (4 * k) (fun _ => none) (lowerWpMod m)[k] = some ins' :=
    hnormEq.trans hdecK
  have hopClean' : opClean ins'.operation = true := by
    rw [opClean_of_normInstr hnorm, hopClean]
  have hinterp := instr_interp_eq_of_normInstr (base := baseAddr) (off := 4 * k)
    (L := ⟨fun _ => none⟩) (dummy := ⟨fun _ => none⟩)
    (fun _ _ h => by cases h) hnorm
    ⟨fun h => absurd h hnoTbz, fun h => absurd h hnoTbnz⟩
    st.data
    (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
    (fun tgt data' => .done ⟨data', tgt⟩)
  dsimp only at hinterp
  have hpc4 : baseAddr + Int64.ofNat (4 * k + 4) = st.pc + Int64.ofNat 4 := by
    rw [hpc, int64_pc_add4]
  rw [← hpc, hpc4] at hinterp
  unfold stepB; dsimp only
  rw [dite_eq_left hin, dite_eq_left hal, hoff, hread, hdec]; dsimp only
  rw [hdecK]; dsimp only
  simp only [hopClean', ↓reduceIte]
  exact hinterp.symm

theorem wpByteStep1_at_idx {m : FlatMod0} {img : CodeImage}
    (hcode : WpCodeOk m img)
    {baseAddr : Int64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {k : Nat} (hk : k < (lowerWpMod m).length)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat (4 * k))
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := ⟨fun _ => none⟩
          (lowerWpMod m)[k].interp st.data ⟨st.pc, st.pc + Int64.ofNat 4⟩
            (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 img baseAddr st P := by
  unfold byteStep1
  rw [wpStepB_at_idx hcode halign hfit hk hpc]
  exact h

theorem WpCallStackRel.mono_hi {m : FlatMod0} {baseAddr : Int64} {fw fw' : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {curLr : BitVec 64}
    (h : WpCallStackRel m baseAddr fw frames d curLr)
    (heq : ∀ i < jitWpFrameWords * d, fw'[i]? = fw[i]?) :
    WpCallStackRel m baseAddr fw' frames d curLr := by
  induction h with
  | nil => exact .nil
  | @cons fr rest d' callerLr fn callPc callIns
      hfn hpc hop hdst hfrpc hrl hmax hdl hregs hlr _ ih =>
    refine .cons (callerLr := callerLr) hfn hpc hop hdst hfrpc hrl hmax hdl ?_ ?_ ?_
    · intro r hr
      rw [heq _ (by dsimp only [jitWpFrameWords, jitFrameWords, maxRegs] at hmax ⊢; omega)]
      exact hregs r hr
    · rw [heq _ (by dsimp only [jitWpFrameWords, jitFrameWords, jitWpFrameLrSlot,
        jitFrameLrSlot] at *; omega)]
      exact hlr
    · exact ih (fun i hi => heq i (by dsimp only [jitWpFrameWords, jitFrameWords] at hi ⊢; omega))

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
