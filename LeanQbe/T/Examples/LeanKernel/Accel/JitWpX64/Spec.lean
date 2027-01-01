/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Lower
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Spec
public import LeanQbe.T.Amd64.Native.ByteSem
public import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode-V Zero-SFI x86-64 Machine-State Invariant & Direct `stepB` Bridge (`JitWpX64.Spec`)

Defines:
1. `WpCodeOk m img`: direct byte-level validity of `lowerWpMod m` (zero `Host`, zero `ImageCheck`).
2. `WpCtx`, `WpCtxOk` (requiring only `headerOk ctx.m = true` — NO `ModuleOk`!),
   `wpSavedStackWords` (only 2 regs `[R15, RBX]` = 16 B!), `WpCallStackRel`, `WpMemInv`,
   `WpStateInv` (pinning only `RBX`, `R15`, `RSP`; keeping `RBP, R12, R13, R14` untouched!), and
   `WpAtOk` (at `wpOkOff = 133`).
3. Direct `wpStepB_at_off` and `wpByteStep1_at_off` connecting `lowerWpMod m` straight to
   `Amd64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open Kraken.X64

@[expose] public section

/-! ## 1. Direct Code-Image Invariant (`WpCodeOk`) -/

def WpCodeOk (m : FlatMod0) (img : CodeImage) : Prop :=
  let prog := lowerWpMod m
  img.arch = .x86_64 ∧
  img.entry? jitWpEntrySym = some 0 ∧
  img.text.size = wpTotalX64Bytes m ∧
  wpTotalX64Bytes m < wpMaxBytes ∧
  ∀ (off : Nat) (ji : JitInstr),
    AtByteOff prog 0 off ji →
    ∃ bs : List UInt8,
      encodeJitInstr off ji = .ok bs ∧
      bs.length = jitInstrBytes ji ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      off + bs.length ≤ img.text.size ∧
      (img.text.extract off (off + bs.length)).data.toList = bs ∧
      noBareRelLabelInstr (jitInstrToKraken ji) = true ∧
      dirClean (.instr (jitInstrToKraken ji)) = true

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
  base_fit : ctx.baseAddr.toUInt64.toNat + ctx.img.text.size < 2 ^ 64
  sp_align : (ctx.sEntry.regs.get64 .rsp + 8#64).toNat % 16 = 0
  arena_le : ctx.arenaLen ≤ maxArenaLen
  in_le : ctx.inBs.length ≤ maxBufLen
  in_out_le : ctx.inBs.length + ctx.m.outLen ≤ ctx.arenaLen
  arena_nowrap : ctx.arenaBase.toNat + ctx.arenaLen < 2 ^ 64
  frame_nowrap : ctx.frameBase.toNat + jitWpFrameBufBytes ctx.m.maxDepth < 2 ^ 64

/-- Only two 64-bit SysV callee-saved registers (`R15, RBX`) saved in the 16-byte stack frame! -/
def wpSavedStackWords (s : MachineData) : List (BitVec 64) :=
  [ s.regs.get64 .r15, s.regs.get64 .rbx ]

abbrev wpUntouchedRegs : List Reg64 := [.rbp, .r12, .r13, .r14]

/-- Post-`CALL` return byte offset inside Mode-V `opCall` at `(fnIdx, callPc)`. -/
def wpCallRetOff (m : FlatMod0) (fnIdx callPc : Nat) (callIns : Instr0) : Nat :=
  wpInstrStartOff m fnIdx callPc + 60 + JitCommon.slotDispBytes callIns.src1

inductive WpCallStackRel (m : FlatMod0) (baseAddr : Int64) (fw : List (BitVec 64)) :
    List Frame → Nat → List (BitVec 64) → Prop
  | nil :
      WpCallStackRel m baseAddr fw [] 0 [(baseAddr + Int64.ofNat wpOkOff).toBitVec]
  | cons {fr : Frame} {rest : List Frame} {d : Nat} {restRa : List (BitVec 64)}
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
      WpCallStackRel m baseAddr fw rest d restRa →
      WpCallStackRel m baseAddr fw (fr :: rest) (d + 1)
        ((baseAddr + Int64.ofNat (wpCallRetOff m fr.fnIdx callPc callIns)).toBitVec :: restRa)

def WpMemInv (ctx : WpCtx) (mem : List Nat) (fw : List (BitVec 64))
    (remDepth : Nat) (raStack : List (BitVec 64)) (dmem : Mem 64) : Prop :=
  let sp0 := ctx.sEntry.regs.get64 .rsp
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
    array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
    array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
    cell64 sp0 ctx.ra.toBitVec ⋆
    ctx.frameR) dmem

/-- Minimal Mode-V x86-64 simulation invariant (zero fuel, zero `GuardInv`, only `RBX, R15, RSP`
pinned; `RBP, R12, R13, R14` completely untouched!). -/
structure WpStateInv (ctx : WpCtx) (st : ExecState) (ms : MachineState) : Prop where
  fn_regs : ∃ fn, getFn? ctx.m.fns st.fnIdx = some fn ∧
    st.regs.length = fn.numRegs ∧ fn.numRegs ≤ maxRegs
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (wpInstrStartOff ctx.m st.fnIdx st.pc)
  mem_len : st.mem.length = ctx.arenaLen
  rbx : ms.data.regs.get64 .rbx = ctx.arenaBase
  r15 : ms.data.regs.get64 .r15 =
    ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)
  rsp : ms.data.regs.get64 .rsp =
    ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (st.frames.length + 1))
  callee_untouched : ∀ r ∈ wpUntouchedRegs, ms.data.regs.get64 r = ctx.sEntry.regs.get64 r
  depth_eq : st.frames.length + st.remDepth = ctx.m.maxDepth
  fw_ex : ∃ (fw : List (BitVec 64)) (raStack : List (BitVec 64)),
    fw.length = jitWpFrameBufWords ctx.m.maxDepth ∧
    (∀ r < st.regs.length,
      fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r))) ∧
    WpCallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length raStack ∧
    WpMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem

/-- Machine state at `wpOkOff = 133` right after `fn0` returns `rc` in `RAX`. -/
structure WpAtOk (ctx : WpCtx) (rc : Nat) (mem : List Nat) (ms : MachineState) : Prop where
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat wpOkOff
  rax_eq : ms.data.regs.get64 .rax = BitVec.ofNat 64 rc
  rc_lt : rc < u64Mod
  mem_len : mem.length = ctx.arenaLen
  rsp : ms.data.regs.get64 .rsp = ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes
  callee_untouched : ∀ r ∈ wpUntouchedRegs, ms.data.regs.get64 r = ctx.sEntry.regs.get64 r
  fw_ex : ∃ fw : List (BitVec 64),
    fw.length = jitWpFrameBufWords ctx.m.maxDepth ∧
    WpMemInv ctx mem fw (ctx.m.maxDepth + 1) [] ms.data.dmem

end

/-! ## 3. Direct `stepB` / `byteStep1` Bridge & `WpCallStackRel` Lemmas -/

public section

private theorem wpInstr_hlbl (baseAddr : Int64) (ji : JitInstr) :
    ∀ sym tpc, jitInstrLookup ji sym = some tpc →
      (jitInstrLabels baseAddr ji).label! sym = baseAddr + Int64.ofNat tpc := by
  intro sym tpc hl
  cases ji with
  | raw _ => cases hl
  | jcc _ tgtOff => cases hl; rfl

theorem wpStepB_at_off {m : FlatMod0} {img : CodeImage}
    (hcode : WpCodeOk m img)
    {baseAddr : Int64}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} {ji : JitInstr}
    (hat : AtByteOff (lowerWpMod m) 0 off ji)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat off) :
    stepB img baseAddr st .done =
      letI : Kraken.Labels := jitInstrLabels baseAddr ji
      let len := jitInstrBytes ji
      (jitInstrToKraken ji).interp st.data ⟨st.pc, st.pc + Int64.ofNat len⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat len⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  rcases hcode with ⟨_, _, _, _, hall⟩
  obtain ⟨bs, henc, hlen, h1, h15, hoffSz, hext, hno, _⟩ := hall off ji hat
  have hencDir : ∃ brIdx',
      encodeDirectiveAt .allRel32 (jitInstrLookup ji) off 0
        (.instr (jitInstrToKraken ji)) = .ok (bs, brIdx') := by
    unfold encodeJitInstr at henc; dsimp only [bind, Except.bind] at henc
    cases hd : encodeDirectiveAt .allRel32 (jitInstrLookup ji) off 0
        (.instr (jitInstrToKraken ji)) with
    | error _ => rw [hd] at henc; cases henc
    | ok pair => rw [hd] at henc; rcases pair with ⟨bs', br'⟩; cases henc; exact ⟨br', rfl⟩
  obtain ⟨brIdx', hdir⟩ := hencDir
  have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
    rw [hpc]; exact pcNat_add_off hfit (by omega)
  have hin : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
  let stop := min (off + 15) img.text.size
  have hstop : off + bs.length ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
  have hsliceEq :=
    byteArray_extract_append img.text (Nat.le_add_right off bs.length) hstop (Nat.min_le_right _ _)
  let tail := (img.text.extract (off + bs.length) stop).data.toList
  have hrel :=
    (encodeDirectiveAt_instr_sound baseAddr (wpInstr_hlbl baseAddr ji) hdir).2 tail
  obtain ⟨x, dec, hdecX, hdecK, hdecLen, hinterp⟩ :=
    decodeToKraken_of_decodeRel (jitInstrLabels baseAddr ji) hno hrel
  rw [← hext] at hdecX; rw [hsliceEq] at hdecX
  have hsliceLen : 1 ≤ dec.len ∧ dec.len ≤ (img.text.extract off stop).size := by
    rw [ByteArray.size_extract]; omega
  have hinterp' := hinterp st.data
    (fun data' => .done ⟨data', st.pc + Int64.ofNat bs.length⟩)
    (fun tgt data' => .done ⟨data', tgt⟩)
  rw [← hpc] at hinterp'
  unfold stepB; dsimp only; rw [dite_eq_left hin, hoffDiff]
  change (match decodeXed? (img.text.extract off stop) with
    | none => _ | some x => match decodeToKraken x with | none => _ | some dec => _) = _
  rw [hdecX]; dsimp only; rw [hdecK]; dsimp only; rw [dite_eq_left hsliceLen]
  simp only [dirClean_of_decodeToKraken hdecK, ↓reduceIte, hdecLen]
  rw [hlen] at hinterp' ⊢; exact hinterp'

theorem wpByteStep1_at_off {m : FlatMod0} {img : CodeImage}
    (hcode : WpCodeOk m img)
    {baseAddr : Int64}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} {ji : JitInstr}
    (hat : AtByteOff (lowerWpMod m) 0 off ji)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat off)
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := jitInstrLabels baseAddr ji
          let len := jitInstrBytes ji
          (jitInstrToKraken ji).interp st.data ⟨st.pc, st.pc + Int64.ofNat len⟩
            (fun data' => .done ⟨data', st.pc + Int64.ofNat len⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 img baseAddr st P := by
  unfold byteStep1; rw [wpStepB_at_off hcode hfit hat hpc]; exact h

theorem WpCallStackRel.length_eq {m : FlatMod0} {baseAddr : Int64} {fw : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {raStack : List (BitVec 64)}
    (h : WpCallStackRel m baseAddr fw frames d raStack) :
    raStack.length = d + 1 := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

theorem WpCallStackRel.mono_hi {m : FlatMod0} {baseAddr : Int64} {fw fw' : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {raStack : List (BitVec 64)}
    (h : WpCallStackRel m baseAddr fw frames d raStack)
    (heq : ∀ i < jitWpFrameWords * d, fw'[i]? = fw[i]?) :
    WpCallStackRel m baseAddr fw' frames d raStack := by
  induction h with
  | nil => exact .nil
  | @cons fr rest d' restRa fn callPc callIns
      hfn hpc hop hdst hfrpc hrl hmax hdl hregs _ ih =>
    refine .cons hfn hpc hop hdst hfrpc hrl hmax hdl ?_ ?_
    · intro r hr
      rw [heq _ (by
        dsimp only [jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at hmax ⊢; omega)]
      exact hregs r hr
    · exact ih (fun i hi => heq i (by
        dsimp only [jitWpFrameWords, JitCommon.jitFrameWords] at hi ⊢; omega))

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
