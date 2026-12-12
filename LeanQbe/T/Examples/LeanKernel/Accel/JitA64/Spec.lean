/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Lower
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Logic.MemLemmas

/-!
# Specification, Machine-State Invariant, & Direct `stepB` Bridge (`JitA64.Spec`)

Defines:
1. The AAPCS64 `NativeAbi` (`jitAbi`), decidable domain (`jitFuelDom`), and execution relation
   (`JitExecRel`) for Option J-A JIT-compiled `LQB0` modules.
2. The self-contained code-image validity invariant (`JitCodeOk m img`) and direct `stepB` /
   `byteStep1` single-instruction bridge (`stepB_at_idx`, `byteStep1_at_idx`) connecting
   `Arm64.AsmV2.encodeInstr` directly to `Arm64.Native.byteSem` with zero `Host` or `ImageCheck`
   layers.
3. The simulation invariant (`JitCtx`, `JitCtxOk`, `CallStackRel`, `JitStateInv`) relating
   `Lqb0.InterpSpec.ExecState` (and `SfiWrap.GuardInv`) to live AArch64 `MachineState`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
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

/-- AAPCS64 6-register `NativeAbi` for a JIT-compiled `LQB0` module:
- `X0`: read-only host input pointer (`ins[0]`)
- `X1`: input byte length `inLen`
- `X2`: mutable contiguous linear arena `[in | out | scr]` (`scrBufs[0]`, zero-initialized)
- `X3`: total arena length `inLen + outLen + scrLen`
- `X4`: mutable frame-stack buffer `[status(8) | reserved(8) | frames...]` (`scrBufs[1]`)
- `X5`: declared `outLen`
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

/-! ## 2. Direct Code-Image Invariant (`JitCodeOk`) -/

/-- Direct byte-level validity of a JIT-compiled `CodeImage` for `m`: every lowered instruction at
index `k` encodes cleanly via `Arm64.AsmV2.encodeInstr` into `readU32LE img.text (4 * k)`, is
ABI-clean (`opClean`), has no literal-pool or label references, and emits no 32-bit `TBZ`/`TBNZ`. -/
def JitCodeOk (m : FlatMod0) (img : CodeImage) : Prop :=
  let prog := lowerMod m
  img.arch = .aarch64 ∧
  img.entry? jitEntrySym = some 0 ∧
  img.text.size = 4 * prog.length ∧
  prog.length < jitMaxInstrs ∧
  ∀ (k : Nat) (hk : k < prog.length),
    ∃ w32,
      encodeJitInstr prog[k] = .ok w32 ∧
      readU32LE img.text (4 * k) = w32 ∧
      noLitAddrInstr prog[k] = true ∧
      opClean prog[k].operation = true ∧
      (∀ {rt bit tgt}, prog[k] ≠ ⟨.W32, .TBZ rt bit tgt⟩) ∧
      (∀ {rt bit tgt}, prog[k] ≠ ⟨.W32, .TBNZ rt bit tgt⟩)

/-! ## 3. Machine-State Simulation Invariant (`JitCtx`, `CallStackRel`, `JitStateInv`) -/

/-- Fixed runtime environment for a single AAPCS64 invocation of a JIT-compiled `LQB0` module. -/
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

/-- Well-formedness hypotheses on `JitCtx` guaranteed by `Arm64ConformingCall` + `jitCompileMod`. -/
structure JitCtxOk (ctx : JitCtx) : Prop where
  mod_ok : ModuleOk ctx.m
  code_ok : JitCodeOk ctx.m ctx.img
  base_align : ctx.baseAddr.toUInt64.toNat % 4 = 0
  base_fit : ctx.baseAddr.toUInt64.toNat + ctx.img.text.size < 2 ^ 64
  sp_align : ctx.sEntry.regs.SP.toNat % 16 = 0
  ra_eq : ctx.sEntry.regs.X30 = ctx.ra.toUInt64
  arena_le : ctx.arenaLen ≤ maxArenaLen
  in_le : ctx.inBs.length ≤ maxBufLen
  in_out_le : ctx.inBs.length + ctx.m.outLen ≤ ctx.arenaLen
  arena_nowrap : ctx.arenaBase.toNat + ctx.arenaLen < 2 ^ 64
  frame_nowrap : ctx.frameBase.toNat + jitFrameBufBytes ctx.m.maxDepth < 2 ^ 64

/-- The six 64-bit registers (`X19..X23, X30`) saved in the 48-byte native entry stack frame. -/
def savedStackWords (s : MachineData) : List (BitVec 64) :=
  [ s.regs.X19.toBitVec, s.regs.X20.toBitVec, s.regs.X21.toBitVec,
    s.regs.X22.toBitVec, s.regs.X23.toBitVec, s.regs.X30.toBitVec ]

/-- Inductive representation invariant tying the saved `LQB0` call-frame stack `frames` at depth `d`
to the flat 64-bit frame buffer `fw` and current saved link address `curLr`. -/
inductive CallStackRel (m : FlatMod0) (baseAddr : Int64) (fw : List (BitVec 64)) :
    List Frame → Nat → BitVec 64 → Prop
  | nil :
      CallStackRel m baseAddr fw [] 0
        (baseAddr + Int64.ofNat (4 * jitOkIdx)).toBitVec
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
        fw[jitFrameHdrWords + jitFrameWords * d + r]? =
          some (BitVec.ofNat 64 (nthNat fr.regs r))) →
      fw[jitFrameHdrWords + jitFrameWords * d + jitFrameLrSlot]? = some callerLr →
      CallStackRel m baseAddr fw rest d callerLr →
      CallStackRel m baseAddr fw (fr :: rest) (d + 1)
        (baseAddr + Int64.ofNat (4 * (instrStartIdx m fr.fnIdx callPc + 13))).toBitVec

/-- Canonical 5-region separation-logic memory invariant during `LQB0` JIT execution. -/
def JitMemInv (ctx : JitCtx) (mem : List Nat) (fw : List (BitVec 64)) (dmem : Mem 64) : Prop :=
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq ((memToBytes mem).At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
      (savedStackWords ctx.sEntry) ⋆
    ctx.frameR) dmem

/-- Full machine-state simulation invariant relating an `LQB0` `ExecState` to a live AArch64
`MachineState` at `instrStartIdx ctx.m st.fnIdx st.pc`. -/
structure JitStateInv (ctx : JitCtx) (st : ExecState) (ms : MachineState) : Prop where
  guard : GuardInv ctx.m st
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (4 * instrStartIdx ctx.m st.fnIdx st.pc)
  mem_len : st.mem.length = ctx.arenaLen
  x19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase
  x20 : ms.data.regs.X20 = UInt64.ofNat ctx.arenaLen
  x21 : ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase
  x22 : ms.data.regs.X22 =
    UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length))
  x23 : ms.data.regs.X23 = UInt64.ofNat st.remDepth
  sp : ms.data.regs.SP =
    UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
  callee_hi : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
    ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r
  depth_eq : st.frames.length + st.remDepth = ctx.m.maxDepth
  fw_ex : ∃ (fw : List (BitVec 64)) (curLr : BitVec 64),
    fw.length = jitFrameBufWords ctx.m.maxDepth ∧
    (∀ r < st.regs.length,
      fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st.regs r))) ∧
    fw[jitFrameHdrWords + jitFrameWords * st.frames.length + jitFrameLrSlot]? = some curLr ∧
    CallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length curLr ∧
    JitMemInv ctx st.mem fw ms.data.dmem

end

/-! ## 4. Direct `stepB` / `byteStep1` Bridge (`stepB_at_idx`, `byteStep1_at_idx`) -/

public section

/-- `baseAddr + 4*k + 4 = baseAddr + (4*k + 4)` as `Int64` whenever `base + 4*k + 4 < 2^64`. -/
theorem int64_pc_add4 (baseAddr : Int64) (off : Nat) :
    baseAddr + Int64.ofNat off + Int64.ofNat 4 = baseAddr + Int64.ofNat (off + 4) := by
  apply int64_eq_of_toBitVec_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- PC-relative `Int64` jump arithmetic:
`base + 4*fromIdx + Int64.ofInt (4 * (toIdx - fromIdx)) = base + 4*toIdx`. -/
theorem int64_pc_relDelta (baseAddr : Int64) (fromIdx toIdx : Nat) :
    baseAddr + Int64.ofNat (4 * fromIdx) +
      Int64.ofInt (4 * ((toIdx : Int) - (fromIdx : Int))) =
      baseAddr + Int64.ofNat (4 * toIdx) := by
  apply int64_eq_of_toBitVec_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- Local signed byte-offset PC arithmetic:
`base + 4*fromIdx + Int64.ofInt delta = base + 4*toIdx` when `4 * toIdx = 4 * fromIdx + delta`. -/
theorem int64_pc_relBytes (baseAddr : Int64) (fromIdx toIdx : Nat) (delta : Int)
    (h : (4 * toIdx : Int) = (4 * fromIdx : Int) + delta) :
    baseAddr + Int64.ofNat (4 * fromIdx) + Int64.ofInt delta =
      baseAddr + Int64.ofNat (4 * toIdx) := by
  have hd : delta = 4 * ((toIdx : Int) - (fromIdx : Int)) := by omega
  rw [hd]
  exact int64_pc_relDelta baseAddr fromIdx toIdx

/-- **Direct `stepB` Bridge (`<= std3`):** at any in-bounds instruction index `k` of `lowerMod m`
of a `JitCodeOk m img` image loaded at 4-byte-aligned `baseAddr`, host-free AArch64 byte-fetching
`stepB img baseAddr st .done` equals Kraken `Instr.interp` of `(lowerMod m)[k]` with ZERO `Host`
or `ImageCheck` indirection! -/
theorem stepB_at_idx {m : FlatMod0} {img : CodeImage}
    (hcode : JitCodeOk m img)
    {baseAddr : Int64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {k : Nat} (hk : k < (lowerMod m).length)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat (4 * k)) :
    stepB img baseAddr st .done =
      letI : Kraken.Labels := ⟨fun _ => none⟩
      (lowerMod m)[k].interp st.data ⟨st.pc, st.pc + Int64.ofNat 4⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  rcases hcode with ⟨_, _, hsz, _, hall⟩
  obtain ⟨w32, henc, hread, hnoLit, hopClean, hnoTbz, hnoTbnz⟩ := hall k hk
  have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + 4 * k := by
    rw [hpc]
    exact pcNat_add_off hfit (by omega)
  have hin : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by omega
  have hoff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = 4 * k := by omega
  obtain ⟨dec, hdec, hmk⟩ := encodeInstr_sound noLabelResolver noPoolResolver (4 * k)
    (fun _ => none) (fun _ => none)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (lowerMod m)[k] w32 henc
  obtain ⟨hnormEq, hisSome⟩ := normInstr_eq_decodeToKrakenWith
    (readPool := readPoolWordAt img.text (4 * k))
    hmk hnoLit rfl (fun _ _ h => by cases h)
  have hdecKEx : ∃ ins', decodeToKraken img.text (4 * k) dec = some ins' := by
    unfold decodeToKraken
    cases h : decodeToKrakenWith (readPoolWordAt img.text (4 * k)) dec with
    | none => rw [h] at hisSome; cases hisSome
    | some ins' => exact ⟨ins', rfl⟩
  obtain ⟨ins', hdecK⟩ := hdecKEx
  have hnorm : normInstr (4 * k) (fun _ => none) (lowerMod m)[k] = some ins' :=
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
  unfold stepB
  dsimp only
  rw [dite_eq_left hin, dite_eq_left hal, hoff, hread, hdec]
  dsimp only
  rw [hdecK]
  dsimp only
  simp only [hopClean', ↓reduceIte]
  exact hinterp.symm

/-- Weakest-precondition corollary of `stepB_at_idx` for `byteStep1 img baseAddr`. -/
theorem byteStep1_at_idx {m : FlatMod0} {img : CodeImage}
    (hcode : JitCodeOk m img)
    {baseAddr : Int64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {k : Nat} (hk : k < (lowerMod m).length)
    {st : MachineState} (hpc : st.pc = baseAddr + Int64.ofNat (4 * k))
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := ⟨fun _ => none⟩
          (lowerMod m)[k].interp st.data ⟨st.pc, st.pc + Int64.ofNat 4⟩
            (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 img baseAddr st P := by
  unfold byteStep1
  rw [stepB_at_idx hcode halign hfit hk hpc]
  exact h

/-- `CallStackRel` is preserved under any update to `fw` strictly above frame `d`
(`idx ≥ 2 + 256 * d`). -/
theorem CallStackRel.mono_hi {m : FlatMod0} {baseAddr : Int64} {fw fw' : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {curLr : BitVec 64}
    (h : CallStackRel m baseAddr fw frames d curLr)
    (heq : ∀ i < jitFrameHdrWords + jitFrameWords * d, fw'[i]? = fw[i]?) :
    CallStackRel m baseAddr fw' frames d curLr := by
  induction h with
  | nil => exact .nil
  | @cons fr rest d' callerLr fn callPc callIns
      hfn hpc hop hdst hfrpc hrl hmax hdl hregs hlr _ ih =>
    refine .cons (callerLr := callerLr) hfn hpc hop hdst hfrpc hrl hmax hdl ?_ ?_ ?_
    · intro r hr
      rw [heq _ (by
        dsimp only [jitFrameHdrWords, jitFrameWords, maxRegs] at hmax ⊢; omega)]
      exact hregs r hr
    · rw [heq _ (by dsimp only [jitFrameHdrWords, jitFrameWords, jitFrameLrSlot] at *; omega)]
      exact hlr
    · exact ih (fun i hi => heq i (by
        dsimp only [jitFrameHdrWords, jitFrameWords] at hi ⊢; omega))

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
