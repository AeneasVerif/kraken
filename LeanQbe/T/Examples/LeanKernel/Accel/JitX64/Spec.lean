/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Lower
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Amd64.Native.ByteSem
public import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Logic.MemLemmas

/-!
# Specification, Machine-State Invariant, & Direct `stepB` Bridge (`JitX64.Spec`)

Defines:
1. The System V AMD64 `NativeAbi` (`jitAbi`), decidable domain (`jitFuelDom`), and execution
   relation (`JitExecRel`) for Option J-A JIT-compiled `LQB0` modules.
2. The byte-offset instruction membership predicate (`AtByteOff`), self-contained code-image
   validity invariant (`JitCodeOk m img`), and direct `stepB` / `byteStep1` single-instruction
   bridge (`stepB_at_off`, `byteStep1_at_off`) connecting `Amd64.AsmV2.encodeDirectiveAt`
   directly to `Amd64.Native.byteSem` with zero `Host` or `ImageCheck` layers.
3. The simulation invariant (`JitCtx`, `JitCtxOk`, `CallStackRel`, `JitMemInv`, `JitStateInv`)
   relating `Lqb0.InterpSpec.ExecState` (and `SfiWrap.GuardInv`) to live x86-64 `MachineState`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Byte/Word Codecs, `NativeAbi`, Domain, & Postcondition -/

/-- Encode a `List UInt8` into a length-sentineled `SizedBytes` `Nat` via `Lqb0.encodeBytesNat`. -/
def encodeBytesU8 (bs : List UInt8) : Nat :=
  encodeBytesNat (bs.map UInt8.toNat)

/-- Decode a little-endian unsigned `Nat` from a byte list. -/
def decodeU64LE (bs : List UInt8) : Nat :=
  littleEndianNat (bs.map UInt8.toNat)

/-- Canonical byte projection of `InterpSpec`'s `List Nat` linear memory. -/
def memToBytes (mem : List Nat) : List UInt8 :=
  mem.map fun x => UInt8.ofNat (x % 256)

/-- System V AMD64 6-register `NativeAbi` for a JIT-compiled `LQB0` module:
- `RDI`: read-only host input pointer (`ins[0]`)
- `RSI`: input byte length `inLen`
- `RDX`: mutable contiguous linear arena `[in | out | scr]` (`scrBufs[0]`, zero-initialized)
- `RCX`: total arena length `inLen + outLen + scrLen`
- `R8`: mutable frame-stack buffer `[status(8) | reserved(8) | frames...]` (`scrBufs[1]`)
- `R9`: declared `outLen`
Reads back the full arena (`outs[0]`) and the 8-byte status word (`outs[1]`). -/
def jitAbi (inLen outLen scrLen maxDepth : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .imm (UInt64.ofNat outLen)]
    #[inLen + outLen + scrLen, jitFrameBufBytes maxDepth]
    #[(0, inLen + outLen + scrLen), (1, 8)]

/-- Structural arena and input-length domain guard for `jitAbi`. -/
def jitDomBase (inLen outLen scrLen maxDepth : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitAbi inLen outLen scrLen maxDepth) maxNativeArenaBytes ins &&
      decide (ins[0]!.length = inLen)

/-- Decidable fuel-bounded domain guard admitting all inputs `inBs` of length `inLen` whose
`sfiWrap p` execution halts cleanly or traps within `fuel` steps (never `.outOfFuel`). -/
def jitFuelDom (p : FlatMod0) (inLen scrLen fuel : Nat) : NativeDom :=
  let m := sfiWrap p
  fun ins =>
    jitDomBase inLen m.outLen scrLen m.maxDepth ins &&
      decide (inLen ≤ maxBufLen) &&
      decide (inLen + m.outLen + scrLen ≤ maxArenaLen) &&
      match runSafeMod0 m (encodeBytesU8 ins[0]!) scrLen fuel with
      | .outOfFuel => false
      | _ => true

/-- Decode `(rc, outBuf)` from a successful (`status = 0`) JIT `byteSem` observation. -/
def decodeJitOk (inLen outLen : Nat) (obs : NativeObs) : Option (Nat × Nat) :=
  if obs.outs.size == 2 && decodeU64LE obs.outs[1]! == 0 then
    some (obs.rc.toNat, encodeBytesU8 ((obs.outs[0]!.drop inLen).take outLen))
  else
    none

/-- Exact relational agreement between a JIT `byteSem` observation `obs` and
`InterpSpec.runSafeMod0 m` (both normal `.ok (rc, outBuf)` returns with `status = 0` and SFI
traps `.stuck` with `status = 1`). -/
def JitExecRel (m : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
    (obs : NativeObs) : Prop :=
  obs.outs.size = 2 ∧
  obs.outs[0]!.length = inBs.length + m.outLen + scrLen ∧
  obs.outs[1]!.length = 8 ∧
  match runSafeMod0 m (encodeBytesU8 inBs) scrLen fuel with
  | .ok (rc, outBuf) =>
    decodeU64LE obs.outs[1]! = 0 ∧
    obs.rc.toNat = rc ∧
    encodeBytesU8 ((obs.outs[0]!.drop inBs.length).take m.outLen) = outBuf
  | .stuck =>
    decodeU64LE obs.outs[1]! = 1 ∧
    obs.rc = 0#64
  | .outOfFuel => True

/-- `NativePost` wrapper of `JitExecRel` for `sfiWrap p`. -/
def jitFuelPost (p : FlatMod0) (scrLen fuel : Nat) : NativePost :=
  fun ins obs => JitExecRel (sfiWrap p) ins[0]! scrLen fuel obs

/-! ## 2. Byte-Offset Indexing & Direct Code-Image Invariant (`AtByteOff`, `JitCodeOk`) -/

/-- `AtByteOff xs curOff targetOff ji` holds when `ji` sits inside `xs` at byte offset `targetOff`
given that `xs` starts at byte offset `curOff`. -/
def AtByteOff : List JitInstr → Nat → Nat → JitInstr → Prop
  | [], _, _, _ => False
  | x :: rest, curOff, targetOff, ji =>
    (curOff = targetOff ∧ x = ji) ∨ AtByteOff rest (curOff + jitInstrBytes x) targetOff ji

/-- Direct byte-level validity of a JIT-compiled x86-64 `CodeImage` for `m`: every lowered
`JitInstr` at byte offset `off` encodes cleanly via `encodeJitInstr off ji` into `1..15` bytes
present at `img.text.extract off (off + bs.length)`, has no bare relative labels, and passes the
`dirClean` (`opClean`) ABI gate. -/
def JitCodeOk (m : FlatMod0) (img : CodeImage) : Prop :=
  let prog := lowerMod m
  img.arch = .x86_64 ∧
  img.entry? jitEntrySym = some 0 ∧
  img.text.size = totalX64Bytes m ∧
  totalX64Bytes m < jitMaxBytes ∧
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

/-! ## 3. Machine-State Simulation Invariant (`JitCtx`, `CallStackRel`, `JitStateInv`) -/

/-- Fixed runtime environment for a single SysV AMD64 invocation of a JIT-compiled `LQB0` module. -/
structure JitCtx where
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

/-- Well-formedness hypotheses on `JitCtx` guaranteed by `X64ConformingCall` + `jitCompileMod`. -/
structure JitCtxOk (ctx : JitCtx) : Prop where
  mod_ok : ModuleOk ctx.m
  code_ok : JitCodeOk ctx.m ctx.img
  base_fit : ctx.baseAddr.toUInt64.toNat + ctx.img.text.size < 2 ^ 64
  sp_align : (ctx.sEntry.regs.get64 .rsp + 8#64).toNat % 16 = 0
  arena_le : ctx.arenaLen ≤ maxArenaLen
  in_le : ctx.inBs.length ≤ maxBufLen
  in_out_le : ctx.inBs.length + ctx.m.outLen ≤ ctx.arenaLen
  arena_nowrap : ctx.arenaBase.toNat + ctx.arenaLen < 2 ^ 64
  frame_nowrap : ctx.frameBase.toNat + jitFrameBufBytes ctx.m.maxDepth < 2 ^ 64

/-- The six 64-bit SysV callee-saved registers (`R15, R14, R13, R12, RBP, RBX`) in ascending
memory order `[sp0 - 48 .. sp0)` after `push rbx; ...; push r15`. -/
def savedStackWords (s : MachineData) : List (BitVec 64) :=
  [ s.regs.get64 .r15, s.regs.get64 .r14, s.regs.get64 .r13,
    s.regs.get64 .r12, s.regs.get64 .rbp, s.regs.get64 .rbx ]

/-- Post-`CALL` return byte offset inside `opCall` at `(fnIdx, callPc)`. -/
def callRetOff (m : FlatMod0) (fnIdx callPc : Nat) (callIns : Instr0) : Nat :=
  instrStartOff m fnIdx callPc + 64 + slotDispBytes callIns.src1

/-- Inductive representation invariant tying the saved `LQB0` call-frame stack `frames` at depth `d`
to the flat 64-bit frame buffer `fw` and the live hardware return-address stack `raStack`
(length `d + 1`, top-of-stack at index `0`). -/
inductive CallStackRel (m : FlatMod0) (baseAddr : Int64) (fw : List (BitVec 64)) :
    List Frame → Nat → List (BitVec 64) → Prop
  | nil :
      CallStackRel m baseAddr fw [] 0 [(baseAddr + Int64.ofNat jitOkOff).toBitVec]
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
        fw[jitFrameHdrWords + jitFrameWords * d + r]? =
          some (BitVec.ofNat 64 (nthNat fr.regs r))) →
      CallStackRel m baseAddr fw rest d restRa →
      CallStackRel m baseAddr fw (fr :: rest) (d + 1)
        ((baseAddr + Int64.ofNat (callRetOff m fr.fnIdx callPc callIns)).toBitVec :: restRa)

/-- Canonical separation-logic memory invariant during x86-64 `LQB0` JIT execution. -/
def JitMemInv (ctx : JitCtx) (mem : List Nat) (fw : List (BitVec 64))
    (remDepth : Nat) (raStack : List (BitVec 64)) (dmem : Mem 64) : Prop :=
  let sp0 := ctx.sEntry.regs.get64 .rsp
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq ((memToBytes mem).At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
    array64 (sp0 - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * raStack.length)) raStack ⋆
    array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
    cell64 sp0 ctx.ra.toBitVec ⋆
    ctx.frameR) dmem

/-- Full machine-state simulation invariant relating an `LQB0` `ExecState` to a live x86-64
`MachineState` at `instrStartOff ctx.m st.fnIdx st.pc`. -/
structure JitStateInv (ctx : JitCtx) (st : ExecState) (ms : MachineState) : Prop where
  guard : GuardInv ctx.m st
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (instrStartOff ctx.m st.fnIdx st.pc)
  mem_len : st.mem.length = ctx.arenaLen
  rbx : ms.data.regs.get64 .rbx = ctx.arenaBase
  rbp : ms.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen
  r12 : ms.data.regs.get64 .r12 = BitVec.ofNat 64 st.remDepth
  r13 : ms.data.regs.get64 .r13 =
    ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes
  r14 : ms.data.regs.get64 .r14 = ctx.frameBase
  r15 : ms.data.regs.get64 .r15 =
    ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)
  rsp : ms.data.regs.get64 .rsp =
    ctx.sEntry.regs.get64 .rsp -
      BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (st.frames.length + 1))
  depth_eq : st.frames.length + st.remDepth = ctx.m.maxDepth
  fw_ex : ∃ (fw : List (BitVec 64)) (raStack : List (BitVec 64)),
    fw.length = jitFrameBufWords ctx.m.maxDepth ∧
    (∀ r < st.regs.length,
      fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st.regs r))) ∧
    CallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length raStack ∧
    JitMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem

end

/-! ## 4. Direct `stepB` / `byteStep1` Bridge (`stepB_at_off`, `byteStep1_at_off`) -/

public section

/-- `baseAddr + off + len = baseAddr + (off + len)` as `Int64`. -/
theorem int64_pc_add (baseAddr : Int64) (off len : Nat) :
    baseAddr + Int64.ofNat off + Int64.ofNat len = baseAddr + Int64.ofNat (off + len) := by
  apply int64_eq_of_bv_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- PC-relative `Int64` jump/call arithmetic for 5-byte `rel32` instructions:
`base + fromOff + 5 + Int64.ofInt (toOff - (fromOff + 5)) = base + toOff`. -/
theorem int64_pc_rel5 (baseAddr : Int64) (fromOff toOff : Nat) :
    baseAddr + Int64.ofNat fromOff + Int64.ofNat 5 +
      Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int)) =
      baseAddr + Int64.ofNat toOff := by
  apply int64_eq_of_bv_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem jitInstr_hlbl (baseAddr : Int64) (ji : JitInstr) :
    ∀ sym tpc, jitInstrLookup ji sym = some tpc →
      (jitInstrLabels baseAddr ji).label! sym = baseAddr + Int64.ofNat tpc := by
  intro sym tpc hl
  cases ji with
  | raw _ => cases hl
  | jcc _ tgtOff =>
    cases hl
    rfl

/-- **Direct x86-64 `stepB` Bridge (`<= std3`):** at any byte offset `off` hosting `ji` inside
`lowerMod m` of a `JitCodeOk m img` image loaded at `baseAddr`, host-free x86-64 byte-fetching
`stepB img baseAddr st .done` equals Kraken `Instr.interp` of `jitInstrToKraken ji` under
`jitInstrLabels baseAddr ji` with ZERO `Host` or `ImageCheck` indirection! -/
theorem stepB_at_off {m : FlatMod0} {img : CodeImage}
    (hcode : JitCodeOk m img)
    {baseAddr : Int64}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} {ji : JitInstr}
    (hat : AtByteOff (lowerMod m) 0 off ji)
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
    unfold encodeJitInstr at henc
    dsimp only [bind, Except.bind] at henc
    cases hd : encodeDirectiveAt .allRel32 (jitInstrLookup ji) off 0
        (.instr (jitInstrToKraken ji)) with
    | error _ => rw [hd] at henc; cases henc
    | ok pair =>
      rw [hd] at henc
      rcases pair with ⟨bs', br'⟩
      cases henc
      exact ⟨br', rfl⟩
  obtain ⟨brIdx', hdir⟩ := hencDir
  have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
    rw [hpc]
    exact pcNat_add_off hfit (by omega)
  have hin : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
  let stop := min (off + 15) img.text.size
  have hstop : off + bs.length ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
  have hsliceEq :=
    byteArray_extract_append img.text (Nat.le_add_right off bs.length) hstop (Nat.min_le_right _ _)
  let tail := (img.text.extract (off + bs.length) stop).data.toList
  have hrel :=
    (encodeDirectiveAt_instr_sound baseAddr (jitInstr_hlbl baseAddr ji) hdir).2 tail
  obtain ⟨x, dec, hdecX, hdecK, hdecLen, hinterp⟩ :=
    decodeToKraken_of_decodeRel (jitInstrLabels baseAddr ji) hno hrel
  rw [← hext] at hdecX
  rw [hsliceEq] at hdecX
  have hsliceLen : 1 ≤ dec.len ∧ dec.len ≤ (img.text.extract off stop).size := by
    rw [ByteArray.size_extract]; omega
  have hinterp' := hinterp st.data
    (fun data' => .done ⟨data', st.pc + Int64.ofNat bs.length⟩)
    (fun tgt data' => .done ⟨data', tgt⟩)
  rw [← hpc] at hinterp'
  unfold stepB
  dsimp only
  rw [dite_eq_left hin, hoffDiff]
  change (match decodeXed? (img.text.extract off stop) with
    | none => _ | some x => match decodeToKraken x with | none => _ | some dec => _) = _
  rw [hdecX]; dsimp only
  rw [hdecK]; dsimp only
  rw [dite_eq_left hsliceLen]
  simp only [dirClean_of_decodeToKraken hdecK, ↓reduceIte, hdecLen]
  rw [hlen] at hinterp' ⊢
  exact hinterp'

/-- Weakest-precondition corollary of `stepB_at_off` for `byteStep1 img baseAddr`. -/
theorem byteStep1_at_off {m : FlatMod0} {img : CodeImage}
    (hcode : JitCodeOk m img)
    {baseAddr : Int64}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} {ji : JitInstr}
    (hat : AtByteOff (lowerMod m) 0 off ji)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat off)
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := jitInstrLabels baseAddr ji
          let len := jitInstrBytes ji
          (jitInstrToKraken ji).interp st.data ⟨st.pc, st.pc + Int64.ofNat len⟩
            (fun data' => .done ⟨data', st.pc + Int64.ofNat len⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 img baseAddr st P := by
  unfold byteStep1
  rw [stepB_at_off hcode hfit hat hpc]
  exact h

/-- `CallStackRel` guarantees `raStack.length = d + 1`. -/
theorem CallStackRel.length_eq {m : FlatMod0} {baseAddr : Int64} {fw : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {raStack : List (BitVec 64)}
    (h : CallStackRel m baseAddr fw frames d raStack) :
    raStack.length = d + 1 := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

/-- `CallStackRel` is preserved under any update to `fw` strictly above frame `d`
(`idx ≥ 2 + 256 * d`). -/
theorem CallStackRel.mono_hi {m : FlatMod0} {baseAddr : Int64} {fw fw' : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {raStack : List (BitVec 64)}
    (h : CallStackRel m baseAddr fw frames d raStack)
    (heq : ∀ i < jitFrameHdrWords + jitFrameWords * d, fw'[i]? = fw[i]?) :
    CallStackRel m baseAddr fw' frames d raStack := by
  induction h with
  | nil => exact .nil
  | @cons fr rest d' restRa fn callPc callIns
      hfn hpc hop hdst hfrpc hrl hmax hdl hregs _ ih =>
    refine .cons hfn hpc hop hdst hfrpc hrl hmax hdl ?_ ?_
    · intro r hr
      rw [heq _ (by
        dsimp only [jitFrameHdrWords, jitFrameWords, maxRegs] at hmax ⊢; omega)]
      exact hregs r hr
    · exact ih (fun i hi => heq i (by
        dsimp only [jitFrameHdrWords, jitFrameWords] at hi ⊢; omega))

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
