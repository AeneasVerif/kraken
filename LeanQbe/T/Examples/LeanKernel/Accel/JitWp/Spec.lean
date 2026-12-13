/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Layout
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Spec

/-!
# Arch-Free Mode-V Zero-SFI, Zero-Fuel `Wp`-Driven JIT Specification (`Accel/JitWp/Spec`)

Architecture-free (`0` `Amd64`/`Arm64` imports, `<= std3`) shared ABI and specification layer for
proven-safe (`CallSafe` / `Lqb0.Wp`) zero-SFI, zero-fuel native execution:

1. **Zero-header frame buffer (`jitWpFrameBufWords`, `jitWpFrameBufBytes`):**
   `(maxDepth + 1)` 256-word frames with NO status word and NO fuel counter — because `Lqb0.Wp`
   already guarantees memory safety, bounded call depth (`≤ maxDepth`), valid jump/call targets,
   and finite termination!
2. **Minimal 5-register `NativeAbi` (`jitWpAbi`):**
   `(in_ptr, in_len, arena_ptr, arena_len, frame_ptr) -> rc` reading back only `outs[0]` (`arena`).
3. **Direct `ModCallSpec` postcondition (`JitWpPost`, `decodeJitWpOk`):**
   Zero fuel parameter, zero `sfiWrap`, zero `status` decoding.
4. **Stage-T2 zero-SFI C0 emitter relation (`JitWpEmitMetaRelOf`):**
   Compiles validated raw `LQBA` modules directly without `SfiWrapC0`, specifying status codes
   `0` (`OK`), `1` (`CODE_TOO_LARGE`), `2` (`OUT_TOO_SMALL`), and `4` (`INVALID_MOD`), with
   `3` (`WORK_TOO_SMALL`) handled by the wrapper `JitWpEmitWorkRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWp

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

@[expose] public section

/-! ## 1. Zero-Header Frame Geometry & 5-Register Mode-V `NativeAbi` -/

abbrev jitWpEntrySym : String := jitEntrySym
abbrev jitWpFrameWords : Nat := jitFrameWords
abbrev jitWpFrameBytes : Nat := jitFrameBytes
abbrev jitWpFrameLrSlot : Nat := jitFrameLrSlot
abbrev jitWpFrameLrOff : Nat := jitFrameLrOff

/-- Total 64-bit word count of the zero-header frame-stack buffer (`(maxDepth + 1) * 256`). -/
def jitWpFrameBufWords (maxDepth : Nat) : Nat :=
  (maxDepth + 1) * jitWpFrameWords

/-- Total byte length of the zero-header frame-stack buffer (`2048 * (maxDepth + 1)`). -/
def jitWpFrameBufBytes (maxDepth : Nat) : Nat :=
  8 * jitWpFrameBufWords maxDepth

/-- Arch-parametric 5-register Mode-V `NativeAbi` for zero-SFI, zero-fuel execution of a
`CallSafe` `LQB0` module:
- Arg 0 (`RDI` / `X0`): read-only input buffer (`ins[0]`)
- Arg 1 (`RSI` / `X1`): input byte length `inLen`
- Arg 2 (`RDX` / `X2`): mutable contiguous arena `[in | out | scr]` (`scrBufs[0]`)
- Arg 3 (`RCX` / `X3`): total arena length `inLen + outLen + scrLen`
- Arg 4 (`R8`  / `X4`): mutable zero-header frame buffer (`scrBufs[1]`)
Returns `rc` directly in `RAX` / `X0` and reads back `outs[0]` (`arena`). -/
def jitWpAbi (inLen outLen scrLen maxDepth : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1]
    #[inLen + outLen + scrLen, jitWpFrameBufBytes maxDepth]
    #[(0, inLen + outLen + scrLen)]

/-- Decidable exact-input structural domain for Mode-V `CodeImage.Spec`. -/
def jitWpDom (m : FlatMod0) (inBs : List UInt8) (scrLen : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) maxNativeArenaBytes ins &&
      decide (ins[0]! = inBs)

/-- Decode `(rc, outBuf)` directly from a Mode-V `byteSem` observation (no status word needed). -/
def decodeJitWpOk (inLen outLen : Nat) (obs : NativeObs) : Nat × Nat :=
  (obs.rc.toNat, encodeBytesU8 ((obs.outs[0]!.drop inLen).take outLen))

/-- Mode-V postcondition tying a native `byteSem` observation directly to `ModCallSpec`'s `Q`. -/
def JitWpPost (m : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (Q : Nat × Nat → Prop) (obs : NativeObs) : Prop :=
  obs.outs.size = 1 ∧
  obs.outs[0]!.length = inBs.length + m.outLen + scrLen ∧
  Q (decodeJitWpOk inBs.length m.outLen obs)

/-! ## 2. Zero-SFI C0 Emitter Metadata Contract -/

/-- Return code for a raw wire stream that fails `lqb0_validate_mod` (cannot be `CallSafe`). -/
def emitStatusInvalidMod : Nat := 4

/-- Stage T2 metadata contract for a zero-SFI Mode-V C0 emitter compiling validated raw `LQB0`
wire bytes directly (without `SfiWrapC0` rewriting):
- valid `headerOk m = true`: emits `compileMod m`, writing `[totalBytes, m.outLen, m.maxDepth, 1]`
  into `work_ptr[0..3]` and returning `0` (`OK`), `1` (`CODE_TOO_LARGE`), or `2` (`OUT_TOO_SMALL`).
- invalid wire stream / header: returns `4` (`INVALID_MOD`) with zeroed metadata. -/
def JitWpEmitMetaRelOf (compileMod : FlatMod0 → Except String CodeImage)
    (progBs : List UInt8) (cap rc : Nat) (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  match decodeMod0 (encodeBytesU8 progBs) with
  | some m =>
    if headerOk m then
      meta_.effOutLen = m.outLen ∧
      meta_.effMaxDepth = m.maxDepth ∧
      meta_.validHeader = true ∧
      match compileMod m with
      | .ok img =>
        meta_.totalBytes = img.text.size ∧
        if img.text.size ≤ cap then
          rc = emitStatusOk ∧ outBs'.take img.text.size = img.text.toList
        else
          rc = emitStatusOutTooSmall
      | .error _ => rc = emitStatusCodeTooLarge
    else
      rc = emitStatusInvalidMod ∧ meta_ = ⟨0, 0, 0, false⟩
  | none =>
    rc = emitStatusInvalidMod ∧ meta_ = ⟨0, 0, 0, false⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWp
