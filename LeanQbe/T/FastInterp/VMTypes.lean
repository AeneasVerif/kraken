/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame

/-!
# Concrete Fuel-Free Proof-Carrying VM (`LeanQbe.T.FastInterp.VM`)

Pure-Lean concrete flat-frame register VM (`W0i` layout) with:
- Zero runtime bounds checks on instruction fetch (`P.code.uget`), linear memory (`Mem.ld1/2/4/8`
  and `Mem.st1/2/4/8`), or flat frame slots (`Frame.get`/`Frame.set`), supplied by erased
  `SafeStep P s : Prop` proofs.
- Flat `match` in `@[inline] stepSafe` (zero `R16` register-bank switches, zero descriptor
  closures, zero `lean_apply`, zero `lean_box_uint64`, zero `lean_nat_` in the dispatch loop).
- Fuel-free well-founded loop `runSafeLoop` on `{ s : State // SafeHalts P s }` with unboxed
  loop-carried arguments (`pc`, `hi`, `mem`, `stk`, `retCount`), plus backward-compatible
  `@[inline] runSafe` wrapper (erased `_lo : Unit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. VM State, Call Stack, and Step Output -/

/-- Saved caller continuation on the concrete VM call stack. -/
public structure VM.SavedFrame where
  pc : USize
  hi : ByteArray
  retBase : Slot
  retCount : UInt16
  deriving Inhabited

/-- Concrete VM machine state (all virtual slots live in flat `ByteArray` `hi`). -/
public structure VM.State where
  pc : USize
  hi : ByteArray
  mem : ByteArray
  stk : List VM.SavedFrame
  retCount : UInt16
  deriving Inhabited

/-- Backward-compatible erased placeholder projection for legacy `s.lo` callers. -/
@[expose, inline] public def VM.State.lo (_ : VM.State) : Unit := ()

/-- Transition outcome of `stepSafe` (no `.trap` constructor: trapping states are ruled out by
`SafeStep`). -/
public inductive VM.StepOut where
  | done (rs : List UInt64) (mem : ByteArray)
  | next (s : VM.State)

/-- Hot loop call-stack and `ByteArray` frame pool bundle (keeps `runSafeLoop` at `<= 6` C
register args and `0.0%` hot-path overhead). -/
public structure VM.CallStk where
  stk : List VM.SavedFrame
  pool : List ByteArray
  retCount : UInt16
  poolLen : UInt16
  deriving Inhabited

/-- Pool invariant: every pooled `ByteArray` buffer satisfies `b.size < USize.size`. -/
@[expose] public def VM.PoolOk (pool : List ByteArray) : Prop :=
  ∀ b ∈ pool, b.size < USize.size

/-- Internal unboxed transition outcome of `stepSafeAux` / `execCall` / `execRet` / `stepCold`. -/
public inductive VM.LoopOut where
  | done (rs : List UInt64) (mem : ByteArray)
  | next (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)

/-- Erase frame pool state from `LoopOut` back to `VM.StepOut`. -/
@[expose, reducible, inline] public def VM.LoopOut.toStepOut : VM.LoopOut → VM.StepOut
  | .done rs mem => .done rs mem
  | .next pc hi mem ctl => .next ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩

namespace VM

/-! ## 2. Non-Circular Single-Step Safety Predicate (`SafeStep`) -/

/-- Non-circular safety predicate for executing a single instruction `ins` from state `s`. -/
@[expose] public def InstrSafe (P : Prog) (s : State) : Instr → Prop
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv0 d a b | .sdiv0 d a b _ _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a
  | .movI d _ | .stackAddr d _ | .roAddr d _ =>
    Frame.SlotOk s.hi d
  | .select d c a b =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .umulw d0 d1 a b _ _ | .smulw d0 d1 a b _ _ _ =>
    Frame.SlotOk s.hi d0 ∧ Frame.SlotOk s.hi d1 ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ =>
    Frame.SlotOk s.hi d0 ∧ Frame.SlotOk s.hi d1 ∧
      Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c
  | .udiv d a b | .urem d a b =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        Frame.get s.hi b hb hhi ≠ 0
  | .sdiv d a b sh m =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a) (hb : Frame.SlotOk s.hi b),
        (evalSdiv sh m (Frame.get s.hi a ha hhi) (Frame.get s.hi b hb hhi)).isSome
  | .srem d a b sh m =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a) (hb : Frame.SlotOk s.hi b),
        (evalSrem sh m (Frame.get s.hi a ha hhi) (Frame.get s.hi b hb hhi)).isSome
  | .ld1 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size
  | .ld2 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat + 1 < s.mem.size
  | .ld4 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat + 3 < s.mem.size
  | .ld8 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat + 7 < s.mem.size
  | .ldBool d a =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        ∃ h : (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size,
          ld1 s.mem (Frame.get s.hi a ha hhi).toUSize h ≤ 1
  | .st1 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size
  | .st2 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat + 1 < s.mem.size
  | .st4 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat + 3 < s.mem.size
  | .st8 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.hi a ha hhi).toUSize.toNat + 7 < s.mem.size
  | .jmp _ => True
  | .jnz c _ => Frame.SlotOk s.hi c
  | .call fnIdx argBase _ =>
    fnIdx.toNat < P.fns.size ∧
      ∀ (hfn : fnIdx.toNat < P.fns.size),
        let callee := P.fns[fnIdx.toNat]
        Frame.SliceOk s.hi argBase callee.arity ∧ callee.arity.toNat ≤ callee.numSlots.toNat
  | .callTable tblIdx idxSlot argBase _ arity retCount =>
    Frame.SlotOk s.hi idxSlot ∧
      tblIdx.toNat < P.callTables.size ∧
      ∀ (hhi : s.hi.size < USize.size) (hidx : Frame.SlotOk s.hi idxSlot)
        (htbl : tblIdx.toNat < P.callTables.size),
        let vidx := Frame.get s.hi idxSlot hidx hhi
        let tbl := P.callTables[tblIdx.toNat]'htbl
        vidx.toNat < 2 ^ 32 ∧ vidx.toNat < tbl.size ∧
          ∀ (hv : vidx.toNat < tbl.size),
            let fnIdx := tbl[vidx.toNat]'hv
            fnIdx.toNat < P.fns.size ∧
              ∀ (hfn : fnIdx.toNat < P.fns.size),
                let callee := P.fns[fnIdx.toNat]'hfn
                callee.arity = arity ∧ callee.retCount = retCount ∧
                  Frame.SliceOk s.hi argBase callee.arity ∧
                  callee.arity.toNat ≤ callee.numSlots.toNat
  | .callInd ptrSlot argBase _ arity retCount =>
    Frame.SlotOk s.hi ptrSlot ∧
      ∀ (hhi : s.hi.size < USize.size) (hptr : Frame.SlotOk s.hi ptrSlot),
        let vptr := Frame.get s.hi ptrSlot hptr hhi
        let fnIdx := (vptr >>> 3).toUInt32
        decodeFnHandle? vptr = some fnIdx ∧
          fnIdx.toNat < P.fns.size ∧
          ∀ (hfn : fnIdx.toNat < P.fns.size),
            let callee := P.fns[fnIdx.toNat]'hfn
            callee.arity = arity ∧ callee.retCount = retCount ∧
              Frame.SliceOk s.hi argBase callee.arity ∧
              callee.arity.toNat ≤ callee.numSlots.toNat
  | .ret resBase =>
    Frame.SliceOk s.hi resBase s.retCount ∧
      match s.stk with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase s.retCount
  | .trap => False
  | .ld4x d b i disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size
  | .st4x v b i disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size
  | .ld1x d b i disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi + disp).toUSize.toNat <
          s.mem.size
  | .st1x v b i disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi + disp).toUSize.toNat <
          s.mem.size
  | .ld8d d b disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 7 < s.mem.size
  | .st8d v b disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 7 < s.mem.size
  | .ld8x d b i disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 3) +
          disp).toUSize.toNat + 7 < s.mem.size
  | .st8x v b i disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 3) +
          disp).toUSize.toNat + 7 < s.mem.size
  | .ld4d d b disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 3 < s.mem.size
  | .st4d v b disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 3 < s.mem.size
  | .ld1d d b disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.hi b hb hhi + disp).toUSize.toNat < s.mem.size
  | .st1d v b disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.hi b hb hhi + disp).toUSize.toNat < s.mem.size
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _ | .incjlt a b _ =>
    Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .jeqI a _ _ | .jneI a _ _ | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    Frame.SlotOk s.hi a
  | .jvgt b i _ | .jvge b i _ =>
    Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi).toUSize.toNat < s.mem.size

/-- Erased proof bundle witnessing that `s` can safely execute one step in `P`. -/
public structure SafeStep (P : Prog) (s : State) : Prop where
  hpc : s.pc.toNat < P.code.size
  hmem : s.mem.size < USize.size
  hhi : s.hi.size < USize.size
  hins : InstrSafe P s (P.code.uget s.pc hpc)


end VM

end LeanQbe.T.FastInterp
