/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Layout

/-!
# Arch-Parametric JIT ABI, Total 3-Way Execution Relation, & `EmitC0` Specs (`Accel/JitCommon/Spec`)

Architecture-free (`0` `Amd64`/`Arm64` imports, `<= std3`) shared specification layer for both
`JitA64` and `JitX64`, incorporating Wave 1 P0-2 (runtime `fuel` + `status = 2` + purely structural
`jitFuelDomTotal` with zero `.outOfFuel => false` loophole) and Wave 3 P0-1/P0-2 (`WsHolds` &
`JitEmitRelOf`):
1. Canonical `SizedBytes` / `memToBytes` / `decodeU64LE` re-exports from `Native.NatBytes`.
2. Fuel-parameterized 6-register `NativeAbi` (`jitAbiFuel`), purely structural domain
   (`jitFuelDomTotal`), 3-way exact relation (`JitExecRel3`), and `decodeJitOk`.
3. Shared `EmitC0` module-materialization specs (`Instr0Fits`, `ModFits`, `JitModOk`, `WsHolds`,
   `emitMod`, `JitEmitRelOf`, `requiredSfiWsWords`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Canonical Byte/Word Codecs (`Native.NatBytes`) -/

export LeanQbe.T.Native.NatBytes (bytesToNats encodeBytesU8 encodeU64LE memToBytes)

/-- Decode a little-endian unsigned `Nat` from a byte list. -/
def decodeU64LE (bs : List UInt8) : Nat :=
  littleEndianNat (bs.map UInt8.toNat)

/-! ## 2. Fuel-Parameterized 6-Register `NativeAbi`, Total Domain, & 3-Way Relation -/

/-- Arch-parametric 6-register `NativeAbi` for a JIT-compiled `LQB0` module with explicit runtime
`fuel` in argument 5 (replacing redundant static `outLen`, which is already embedded in the entry
stub alongside `maxDepth`):
- Arg 0 (`RDI` / `X0`): read-only host input pointer (`ins[0]`)
- Arg 1 (`RSI` / `X1`): input byte length `inLen`
- Arg 2 (`RDX` / `X2`): mutable contiguous linear arena `[in | out | scr]` (`scrBufs[0]`)
- Arg 3 (`RCX` / `X3`): total arena length `inLen + outLen + scrLen`
- Arg 4 (`R8` / `X4`): mutable frame-stack buffer `[status(8) | fuel(8) | frames...]` (`scrBufs[1]`)
- Arg 5 (`R9` / `X5`): runtime execution `fuel : UInt64`
Reads back the full arena (`outs[0]`) and the 8-byte status word (`outs[1]`). -/
def jitAbiFuel (inLen outLen scrLen maxDepth fuel : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .imm (UInt64.ofNat fuel)]
    #[inLen + outLen + scrLen, jitFrameBufBytes maxDepth]
    #[(0, inLen + outLen + scrLen), (1, 8)]

/-- Structural arena and input-length domain guard for `jitAbiFuel`. -/
def jitDomBaseFuel (inLen outLen scrLen maxDepth fuel : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitAbiFuel inLen outLen scrLen maxDepth fuel) maxNativeArenaBytes ins &&
      decide (ins[0]!.length = inLen)

/-- Purely structural fuel-bounded domain guard (Wave 1 P0-2): admits ALL inputs `inBs` of length
`inLen` fitting within `maxBufLen` / `maxArenaLen` with `fuel < 2^64`, with ZERO assumption that
`runSafeMod0 ≠ .outOfFuel`! -/
def jitFuelDomTotal (p : FlatMod0) (inLen scrLen fuel : Nat) : NativeDom :=
  let m := sfiWrap p
  fun ins =>
    jitDomBaseFuel inLen m.outLen scrLen m.maxDepth fuel ins &&
      decide (inLen ≤ maxBufLen) &&
      decide (inLen + m.outLen + scrLen ≤ maxArenaLen) &&
      decide (fuel < u64Mod)

/-- Decode `(rc, outBuf)` from a successful (`status = 0`) JIT `byteSem` observation. -/
def decodeJitOk (inLen outLen : Nat) (obs : NativeObs) : Option (Nat × Nat) :=
  if obs.outs.size == 2 && decodeU64LE obs.outs[1]! == 0 then
    some (obs.rc.toNat, encodeBytesU8 ((obs.outs[0]!.drop inLen).take outLen))
  else
    none

/-- Exact 3-way relational agreement between a JIT `byteSem` observation `obs` and
`InterpSpec.runSafeMod0 m` across ALL three `Res` outcomes:
- `.ok (rc, outBuf)` → `status = 0`, `obs.rc = rc`, output slice equals `outBuf`
- `.stuck` → `status = 1`, `obs.rc = 0`
- `.outOfFuel` → `status = 2`, `obs.rc = 0` (eliminating false-accept on non-termination!). -/
def JitExecRel3 (m : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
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
  | .outOfFuel =>
    decodeU64LE obs.outs[1]! = 2 ∧
    obs.rc = 0#64

/-- `NativePost` wrapper of `JitExecRel3` for `sfiWrap p`. -/
def jitFuelPostTotal (p : FlatMod0) (scrLen fuel : Nat) : NativePost :=
  fun ins obs => JitExecRel3 (sfiWrap p) ins[0]! scrLen fuel obs

/-! ## 3. Shared `EmitC0` Materialized-Module & Output-Buffer Predicates -/

/-- Every packed field of `ins : Instr0` fits in its 64-bit `LQBA` instruction word width. -/
def Instr0Fits (ins : Instr0) : Prop :=
  ins.op < 256 ∧ ins.dst < 256 ∧ ins.src1 < 256 ∧ ins.src2 < 256 ∧ ins.imm < u32Mod

/-- Every header and instruction field of `M` round-trips through `encodeMod0Words`. -/
def ModFits (M : FlatMod0) : Prop :=
  M.outLen < u32Mod ∧ M.maxDepth < u32Mod ∧ M.fns.length < u32Mod ∧
  (encodeMod0Words M).length < u32Mod ∧
  ∀ fn ∈ M.fns, fn.numArgs < 256 ∧ fn.numRegs < 256 ∧ ∀ ins ∈ fn.code, Instr0Fits ins

/-- Modules accepted by the C0 machine-code emit phase (`sfiWrap` outputs of decoded modules). -/
def JitModOk (M : FlatMod0) : Prop :=
  ModuleOk M ∧ ModFits M

/-- The scratch `u64` words `ws` start with the `LQBA` words of `M`. -/
def WsHolds (ws : List (BitVec 64)) (M : FlatMod0) : Prop :=
  (encodeMod0Words M).map (BitVec.ofNat 64) <+: ws

/-- Canonical module materialized by C0 JIT emitters from raw wire bytes `progBs`
(`trapMod0` on malformed wire streams, `sfiWrap p` on decodable modules). -/
def emitMod (progBs : List UInt8) : FlatMod0 :=
  match decodeMod0 (encodeBytesU8 progBs) with
  | none => trapMod0
  | some p => sfiWrap p

/-- Minimum `u64` scratch word count required by `sfi_materialize_mod` for a `progLen`-byte
wire module (`max 4 (3 * (progLen / 8))` covers 4-word `trapMod0` and disjoint `[wsOut | fnOffs |
pcMap]` regions for strictly linear `O(total_words)` `sfiWrap`). -/
def requiredSfiWsWords (progLen : Nat) : Nat :=
  max 4 (3 * (progLen / 8))

/-- Decidable wire-header validity predicate matching `lqb0_validate_mod` (`decodeMod0 = some p`
with `headerOk p = true`). -/
def wireHeaderOk (progBs : List UInt8) : Bool :=
  match decodeMod0 (encodeBytesU8 progBs) with
  | some p => headerOk p
  | none => false

/-- Stage T2 host-safe metadata returned alongside emitted machine bytes (Wave 6 P0-1):
gives `wx_run_6arg` exact `(totalBytes, effOutLen, effMaxDepth, validHeader)` directly from the
verified C0 emitter (returning `0, 0, false` on `trapMod0` fallback so the host never has to
parse raw untrusted `progBs[8..15]` or guess `totalBytes` on `BUF_TOO_SMALL`). -/
structure JitEmitMeta where
  totalBytes : Nat
  effOutLen : Nat
  effMaxDepth : Nat
  validHeader : Bool
  deriving DecidableEq, Repr

/-- Canonical `EmitC0` return status codes shared by both `JitX64` and `JitA64` (Wave 6 P1-2):
- `0`: emitted bytes written to `out_ptr[0..totalBytes)`, metadata in `work_ptr[0..3]`
- `1`: `CODE_TOO_LARGE` (`compileLqb0 = .error _`), `(effOutLen, effMaxDepth, valid)` still set
- `2`: `OUT_TOO_SMALL` (`outCap < totalBytes`), `work_ptr[0] = needed totalBytes` for 1-retry sizing
- `3`: `WORK_TOO_SMALL` (`workWords` below minimum required scratch words) -/
def emitStatusOk : Nat := 0
def emitStatusCodeTooLarge : Nat := 1
def emitStatusOutTooSmall : Nat := 2
def emitStatusWorkTooSmall : Nat := 3

/-- Exact 4-word `work_ptr[0..3]` metadata contract for Stage T2 C0 emitters
(`#[(0, outCap), (1, 32)]`). -/
def JitEmitMetaRelOf (compileLqb0 : Nat → Except String CodeImage)
    (progBs : List UInt8) (cap rc : Nat) (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  let m := emitMod progBs
  meta_.effOutLen = m.outLen ∧
  meta_.effMaxDepth = m.maxDepth ∧
  meta_.validHeader = wireHeaderOk progBs ∧
  match compileLqb0 (encodeBytesU8 progBs) with
  | .ok img =>
    meta_.totalBytes = img.text.size ∧
    if img.text.size ≤ cap then
      rc = emitStatusOk ∧ outBs'.take img.text.size = img.text.toList
    else
      rc = emitStatusOutTooSmall
  | .error _ => rc = emitStatusCodeTooLarge

/-- Arch-parametric end-to-end relation between a C0 JIT byte emitter returning `(r, outBs')`
and a pure Lean reference compiler `compileLqb0 : Nat → Except String CodeImage`. -/
def JitEmitRelOf (compileLqb0 : Nat → Except String CodeImage)
    (progBs : List UInt8) (cap r : Nat) (outBs' : List UInt8) : Prop :=
  match compileLqb0 (encodeBytesU8 progBs) with
  | .ok img =>
    if img.text.size ≤ cap then r = img.text.size ∧ outBs'.take r = img.text.toList
    else r = 0
  | .error _ => r = 0

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
