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
  | .movI d _ =>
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

/-! ## 3. Hot Inline Word Helpers, Cold Call/Ret/Op Helpers & Flat `stepSafeAux` -/

/-- Module-local `@[noinline]` unsigned 64×64→high-64 multiply helper.
Staying `@[noinline]` in `VM.lean`'s `.c` TU prevents Lean LCNF from CSEing the 32-bit halves
across `a * b` and `vmMulHi64 a b`, so `clang -O3` inlines it straight into hardware `mulq`. -/
@[expose, noinline] public def vmMulHi64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

public theorem vmMulHi64_eq_mulHi64 (a b : UInt64) :
    vmMulHi64 a b = mulHi64 a b := rfl

public theorem vmMulHi64_eq_umul64_snd (a b : UInt64) :
    vmMulHi64 a b = (umul64 a b).2 := rfl

/-- Inlined 64-bit sign-extension matching `Descr.sext64` (zero external call in hot loop). -/
@[expose, inline] public def vmSext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

/-- Inlined immediate arithmetic right shift matching `Descr.evalAshrI`. -/
@[expose, inline] public def vmEvalAshrI (amt sh : UInt8) (m a : UInt64) : UInt64 :=
  (((a <<< sh.toUInt64).toInt64) >>> (sh.toUInt64 + amt.toUInt64).toInt64).toUInt64 &&& m

/-- Inlined sign extension matching `Descr.evalSext`. -/
@[expose, inline] public def vmEvalSext (sh : UInt8) (m a : UInt64) : UInt64 :=
  (vmSext64 sh a).toUInt64 &&& m

/-- Inlined branch-light comparison matching `Descr.evalCmp` without a secondary jump table. -/
@[expose, inline] public def vmEvalCmp (o : CmpCode) (sh : UInt8) (a b : UInt64) : UInt64 :=
  if o < 2 then
    (decide (a == b)).toUInt64 ^^^ o.toUInt64
  else if o < 6 then
    let k := o - 2
    let swap := k == 1 || k == 2
    let lhs := if swap then b else a
    let rhs := if swap then a else b
    (decide (lhs < rhs)).toUInt64 ^^^ (o &&& 1).toUInt64
  else if o < 10 then
    let sa := vmSext64 sh a
    let sb := vmSext64 sh b
    let k := o - 6
    let swap := k == 1 || k == 2
    let lhs := if swap then sb else sa
    let rhs := if swap then sa else sb
    (decide (lhs < rhs)).toUInt64 ^^^ (o &&& 1).toUInt64
  else 0

private theorem u64_decide_xor0 (p : Prop) [Decidable p] :
    ((decide p).toUInt64 ^^^ (0 : UInt64)) = if decide p = true then 1 else 0 := by
  by_cases hp : p <;> simp [hp] <;> decide

private theorem u64_decide_xor1_iff {p q : Prop} [Decidable p] [Decidable q] (h : ¬ p ↔ q) :
    ((decide p).toUInt64 ^^^ (1 : UInt64)) = if decide q = true then 1 else 0 := by
  by_cases hp : p
  · have hnq : ¬ q := fun hq => h.mpr hq hp
    simp [hp, hnq]; decide
  · have hq : q := h.mp hp
    simp [hp, hq]; decide

private theorem u64_not_lt_iff_le (x y : UInt64) : ¬ (x < y) ↔ y ≤ x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega

private theorem i64_not_lt_iff_le (x y : Int64) : ¬ (x < y) ↔ y ≤ x := by
  rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega

public theorem vmEvalCmp_eq (o : CmpCode) (sh : UInt8) (a b : UInt64) :
    vmEvalCmp o sh a b = evalCmp o sh a b := by
  by_cases h0 : o = 0
  · subst h0
    simp only [vmEvalCmp, evalCmp, evalCmpBool, show (0 : UInt8) < 2 by decide, ↓reduceIte,
      show (0 : UInt8).toUInt64 = 0 from rfl]
    by_cases he : (a == b) = true <;> simp [he] <;> decide
  · by_cases h1 : o = 1
    · subst h1
      simp only [vmEvalCmp, evalCmp, evalCmpBool, show (1 : UInt8) < 2 by decide, ↓reduceIte,
        show (1 : UInt8).toUInt64 = 1 from rfl, bne]
      by_cases he : (a == b) = true <;> simp [he] <;> decide
    · by_cases h2 : o = 2
      · subst h2
        simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((2 : UInt8) < 2) by decide,
          show (2 : UInt8) < 6 by decide, ↓reduceIte,
          show ((2 : UInt8) - 2 == 1 || (2 : UInt8) - 2 == 2) = false by decide,
          Bool.false_eq_true, show ((2 : UInt8) &&& 1).toUInt64 = 0 by decide]
        exact u64_decide_xor0 (a < b)
      · by_cases h3 : o = 3
        · subst h3
          simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((3 : UInt8) < 2) by decide,
            show (3 : UInt8) < 6 by decide, ↓reduceIte,
            show ((3 : UInt8) - 2 == 1 || (3 : UInt8) - 2 == 2) = true by decide,
            show ((3 : UInt8) &&& 1).toUInt64 = 1 by decide]
          exact u64_decide_xor1_iff (u64_not_lt_iff_le b a)
        · by_cases h4 : o = 4
          · subst h4
            simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((4 : UInt8) < 2) by decide,
              show (4 : UInt8) < 6 by decide, ↓reduceIte,
              show ((4 : UInt8) - 2 == 1 || (4 : UInt8) - 2 == 2) = true by decide,
              show ((4 : UInt8) &&& 1).toUInt64 = 0 by decide]
            exact u64_decide_xor0 (b < a)
          · by_cases h5 : o = 5
            · subst h5
              simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((5 : UInt8) < 2) by decide,
                show (5 : UInt8) < 6 by decide, ↓reduceIte,
                show ((5 : UInt8) - 2 == 1 || (5 : UInt8) - 2 == 2) = false by decide,
                Bool.false_eq_true, show ((5 : UInt8) &&& 1).toUInt64 = 1 by decide]
              exact u64_decide_xor1_iff (u64_not_lt_iff_le a b)
            · by_cases h6 : o = 6
              · subst h6
                simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((6 : UInt8) < 2) by decide,
                  show ¬ ((6 : UInt8) < 6) by decide, show (6 : UInt8) < 10 by decide, ↓reduceIte,
                  show ((6 : UInt8) - 6 == 1 || (6 : UInt8) - 6 == 2) = false by decide,
                  Bool.false_eq_true, show ((6 : UInt8) &&& 1).toUInt64 = 0 by decide]
                exact u64_decide_xor0 (sext64 sh a < sext64 sh b)
              · by_cases h7 : o = 7
                · subst h7
                  simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((7 : UInt8) < 2) by decide,
                    show ¬ ((7 : UInt8) < 6) by decide, show (7 : UInt8) < 10 by decide, ↓reduceIte,
                    show ((7 : UInt8) - 6 == 1 || (7 : UInt8) - 6 == 2) = true by decide,
                    show ((7 : UInt8) &&& 1).toUInt64 = 1 by decide]
                  exact u64_decide_xor1_iff (i64_not_lt_iff_le (sext64 sh b) (sext64 sh a))
                · by_cases h8 : o = 8
                  · subst h8
                    simp only [vmEvalCmp, evalCmp, evalCmpBool,
                      show ¬ ((8 : UInt8) < 2) by decide,
                      show ¬ ((8 : UInt8) < 6) by decide, show (8 : UInt8) < 10 by decide,
                      ↓reduceIte,
                      show ((8 : UInt8) - 6 == 1 || (8 : UInt8) - 6 == 2) = true by decide,
                      show ((8 : UInt8) &&& 1).toUInt64 = 0 by decide]
                    exact u64_decide_xor0 (sext64 sh b < sext64 sh a)
                  · by_cases h9 : o = 9
                    · subst h9
                      simp only [vmEvalCmp, evalCmp, evalCmpBool,
                        show ¬ ((9 : UInt8) < 2) by decide,
                        show ¬ ((9 : UInt8) < 6) by decide, show (9 : UInt8) < 10 by decide,
                        ↓reduceIte,
                        show ((9 : UInt8) - 6 == 1 || (9 : UInt8) - 6 == 2) = false by decide,
                        Bool.false_eq_true, show ((9 : UInt8) &&& 1).toUInt64 = 1 by decide]
                      exact u64_decide_xor1_iff (i64_not_lt_iff_le (sext64 sh a) (sext64 sh b))
                    · have ho_ge : 10 ≤ o.toNat := by
                        have hne : ∀ k : UInt8, o ≠ k → o.toNat ≠ k.toNat := fun k hk hnat =>
                          hk (UInt8.toNat.inj hnat)
                        have c0 : o.toNat ≠ 0 := hne 0 h0
                        have c1 : o.toNat ≠ 1 := hne 1 h1
                        have c2 : o.toNat ≠ 2 := hne 2 h2
                        have c3 : o.toNat ≠ 3 := hne 3 h3
                        have c4 : o.toNat ≠ 4 := hne 4 h4
                        have c5 : o.toNat ≠ 5 := hne 5 h5
                        have c6 : o.toNat ≠ 6 := hne 6 h6
                        have c7 : o.toNat ≠ 7 := hne 7 h7
                        have c8 : o.toNat ≠ 8 := hne 8 h8
                        have c9 : o.toNat ≠ 9 := hne 9 h9
                        omega
                      have ho10 : ¬ (o < 10) := by
                        rw [UInt8.lt_iff_toNat_lt]; change ¬ (o.toNat < 10); omega
                      have ho6 : ¬ (o < 6) := by
                        rw [UInt8.lt_iff_toNat_lt]; change ¬ (o.toNat < 6); omega
                      have ho2 : ¬ (o < 2) := by
                        rw [UInt8.lt_iff_toNat_lt]; change ¬ (o.toNat < 2); omega
                      unfold vmEvalCmp evalCmp evalCmpBool
                      simp only [ho2, ho6, ho10, ↓reduceIte]
                      split <;> first | rfl | contradiction

public theorem u32_toUSize_toNat (x : UInt32) : x.toUSize.toNat = x.toNat :=
  UInt32.toNat_toUSize x

public theorem callee_slice_ok_of_size (hi0 : ByteArray) (callee : FnInfo)
    (hsz : callee.numSlots.toNat * 8 ≤ hi0.size)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat) :
    Frame.SliceOk hi0 0 callee.arity := by
  have hns : callee.numSlots.toNat < 65536 := callee.numSlots.toBitVec.isLt
  have h0 : (0 : UInt16).toNat = 0 := rfl
  refine ⟨by rw [h0]; omega, fun i hi => ?_⟩
  rw [h0, Nat.zero_add]
  omega

public theorem callee_slice_ok (callee : FnInfo)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat) :
    Frame.SliceOk (Frame.initRegs callee.numSlots) 0 callee.arity :=
  callee_slice_ok_of_size (Frame.initRegs callee.numSlots) callee
    (Nat.le_of_eq (Frame.initRegs_size callee.numSlots).symm) har

private theorem allocFromPool_nil_miss (n : UInt16) :
    Frame.allocFromPool [] n = .miss (Frame.initRegs n) [] := by
  unfold Frame.allocFromPool
  split
  · next h0 =>
    have hn : n = 0 := beq_iff_eq.mp h0
    subst hn
    unfold Frame.initRegs
    rfl
  · split <;> rfl

@[expose, inline] public def nextPoolLen (poolLen : UInt16) : Frame.AllocRes → UInt16
  | .hit _ _ => if poolLen == 0 then 0 else poolLen - 1
  | .miss _ _ => poolLen

@[expose, inline] public def finishAlloc (callee : FnInfo)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame)
    (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size)
    (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (res : Frame.AllocRes)
    (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf) : LoopOut :=
  let next (buf : ByteArray) (pool' : List ByteArray) (poolLen' : UInt16)
      (hbp' : Frame.BytePrefix (Frame.initRegs callee.numSlots) buf) : LoopOut :=
    have hmin : callee.numSlots.toNat * 8 ≤ buf.size := by
      rw [← Frame.initRegs_size callee.numSlots]; exact hbp'.1
    have hdst : Frame.SliceOk buf 0 callee.arity :=
      callee_slice_ok_of_size buf callee hmin har
    let hi' := Frame.copyArgsFast hi argBase buf 0 callee.arity harg hdst hhi hbp'.2.1
    let saved : SavedFrame := ⟨pc + 1, hi, retBase, retCount⟩
    .next callee.entry.toUSize hi' mem
      ⟨saved :: stk, pool', callee.retCount, poolLen'⟩
  match hres : res with
  | .hit buf pool' =>
    next buf pool' (if poolLen == 0 then 0 else poolLen - 1)
      (by simp only [Frame.AllocRes.buf] at hbp; exact hbp)
  | .miss buf pool' =>
    next buf pool' poolLen
      (by simp only [Frame.AllocRes.buf] at hbp; exact hbp)

private theorem finishAlloc_eq_of_eq (callee : FnInfo) (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size) (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (r : Frame.AllocRes) (hr : r = .miss (Frame.initRegs callee.numSlots) [])
    (hbp1 : Frame.BytePrefix (Frame.initRegs callee.numSlots) r.buf) :
    finishAlloc callee pc hi mem stk argBase retBase retCount poolLen hhi harg har r hbp1 =
    let hi' := Frame.copyArgsFast hi argBase (Frame.initRegs callee.numSlots) 0 callee.arity
      harg (callee_slice_ok callee har) hhi (Frame.initRegs_lt_usize callee.numSlots)
    .next callee.entry.toUSize hi' mem
      ⟨⟨pc + 1, hi, retBase, retCount⟩ :: stk, [], callee.retCount, poolLen⟩ := by
  subst hr
  rfl

/-- Cold `call` transition helper: recycles a pooled `ByteArray` frame (`size >= numSlots * 8`)
zeroed in-place via `regsZeros.copySlice` (`RC=1` C `memcpy`), specializes fixed-arity `0..4`
arg copies, and falls back to `Frame.initRegs` on pool miss. -/
@[expose, noinline] public def execCall (fns : Array FnInfo)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hpool : PoolOk ctl.pool)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) : LoopOut :=
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  let callee := fns.uget fnIdx.toUSize hfn'
  have hcallee : callee = fns[fnIdx.toNat] := by
    change fns[fnIdx.toUSize.toNat] = fns[fnIdx.toNat]
    congr 1
  let ⟨stk, pool, retCount, poolLen⟩ := ctl
  finishAlloc callee pc hi mem stk argBase retBase retCount poolLen
    hhi (hcallee ▸ harg) (hcallee ▸ har)
    (Frame.allocFromPool pool callee.numSlots)
    (Frame.allocFromPool_spec hpool callee.numSlots).1

private theorem fns_uget_eq (fns : Array FnInfo) (fnIdx : UInt32) (_hfn : fnIdx.toNat < fns.size)
    (hfn' : fnIdx.toUSize.toNat < fns.size) :
    fns.uget fnIdx.toUSize hfn' = fns[fnIdx.toNat] := by
  change fns[fnIdx.toUSize.toNat] = fns[fnIdx.toNat]
  congr 1

public theorem execCall_nil_toStepOut (fns : Array FnInfo)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    (execCall fns pc hi mem ⟨stk, [], retCount, 0⟩ fnIdx argBase retBase
      hhi (fun _ hx => by cases hx) hfn harg har).toStepOut =
    let callee := fns[fnIdx.toNat]
    let hi0 := Frame.initRegs callee.numSlots
    let hi' := Frame.copySlice hi argBase hi0 0 callee.arity
      harg (callee_slice_ok callee har) hhi (Frame.initRegs_lt_usize callee.numSlots)
    let saved : SavedFrame := ⟨pc + 1, hi, retBase, retCount⟩
    .next ⟨callee.entry.toUSize, hi', mem, saved :: stk, callee.retCount⟩ := by
  unfold execCall
  dsimp only
  rw [finishAlloc_eq_of_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (allocFromPool_nil_miss _)]
  simp only [LoopOut.toStepOut, Frame.copyArgsFast_eq]
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hu : fns.uget fnIdx.toUSize hfn' = fns[fnIdx.toNat] := fns_uget_eq fns fnIdx hfn hfn'
  have hcongr : ∀ (c1 c2 : FnInfo) (hc : c1 = c2)
      (ha1 : Frame.SliceOk hi argBase c1.arity) (ha2 : Frame.SliceOk hi argBase c2.arity)
      (hs1 : c1.arity.toNat ≤ c1.numSlots.toNat) (hs2 : c2.arity.toNat ≤ c2.numSlots.toNat),
      StepOut.next ⟨c1.entry.toUSize,
        Frame.copySlice hi argBase (Frame.initRegs c1.numSlots) 0 c1.arity
          ha1 (callee_slice_ok c1 hs1) hhi (Frame.initRegs_lt_usize c1.numSlots),
        mem, ⟨pc + 1, hi, retBase, retCount⟩ :: stk, c1.retCount⟩ =
      StepOut.next ⟨c2.entry.toUSize,
        Frame.copySlice hi argBase (Frame.initRegs c2.numSlots) 0 c2.arity
          ha2 (callee_slice_ok c2 hs2) hhi (Frame.initRegs_lt_usize c2.numSlots),
        mem, ⟨pc + 1, hi, retBase, retCount⟩ :: stk, c2.retCount⟩ := by
    intro c1 c2 hc ha1 ha2 hs1 hs2; subst hc; rfl
  exact hcongr _ _ hu _ harg (fns_uget_eq fns fnIdx hfn hfn' ▸ har) har

/-- Cold `ret` transition helper: specializes fixed-arity `0..1` return copies and pushes the
dead callee frame `hi` back onto `pool` (capped at `poolLen < 64`, `0 < hi.size ≤ 2048`). -/
@[expose, noinline] public def execRet
    (hi mem : ByteArray) (ctl : CallStk) (resBase : Slot)
    (hhi : hi.size < USize.size)
    (_hpool : PoolOk ctl.pool)
    (hres : Frame.SliceOk hi resBase ctl.retCount)
    (hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount) :
    LoopOut :=
  match ctl, hres, hstk with
  | ⟨[], _, retCount, _⟩, hres', _ =>
    .done (Frame.readSlice hi resBase retCount hres' hhi) mem
  | ⟨saved :: rest, pool, retCount, poolLen⟩, hres', hstk' =>
    let hi' := Frame.copyRetFast hi resBase saved.hi saved.retBase retCount
      hres' hstk'.2 hhi hstk'.1
    let push := poolLen < 64 && 0 < hi.usize && hi.usize ≤ 2048
    let pool' := if push then hi :: pool else pool
    let poolLen' := if push then poolLen + 1 else poolLen
    .next saved.pc hi' mem ⟨rest, pool', saved.retCount, poolLen'⟩

public theorem execRet_nil_toStepOut
    (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16) (resBase : Slot)
    (hhi : hi.size < USize.size)
    (hres : Frame.SliceOk hi resBase retCount)
    (hstk : match stk with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount) :
    (execRet hi mem ⟨stk, [], retCount, 0⟩ resBase hhi
        (fun _ hx => by cases hx) hres hstk).toStepOut =
    match hstkEq : stk with
    | [] => .done (Frame.readSlice hi resBase retCount hres hhi) mem
    | saved :: rest =>
      have hs : saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount := by
        simpa [hstkEq] using hstk
      let hi' := Frame.copySlice hi resBase saved.hi saved.retBase retCount hres hs.2 hhi hs.1
      .next ⟨saved.pc, hi', mem, rest, saved.retCount⟩ := by
  cases stk with
  | nil =>
    unfold execRet LoopOut.toStepOut
    rfl
  | cons saved rest =>
    unfold execRet LoopOut.toStepOut
    dsimp only
    congr 2
    exact Frame.copyRetFast_eq ..

/-- Cold instruction handler (`@[noinline]`) taking unboxed state fields so `runSafeLoop` never
allocates a boxed `VM.State` or `LoopOut` on the hot dispatch path. -/
@[expose, noinline] public def stepCold (P : Prog)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (_hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    (ins : Instr) → InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins → LoopOut
  | .ashr d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalAshr n m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotl d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalRotl n m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotr d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalRotr n m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotlI d a amt n m, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalRotlI amt n m va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotrI d a amt n m, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalRotrI amt n m va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .udiv d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (va / vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .sdiv d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (((sext64 sh va / sext64 sh vb).toUInt64) &&& m) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .urem d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (va % vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .srem d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (((sext64 sh va % sext64 sh vb).toUInt64) &&& m) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .udiv0 d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (if vb == 0 then 0 else va / vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .sdiv0 d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalSdiv0 sh m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .clz d a sh, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (clz64 va - sh.toUInt64) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .ctz d a n, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalCtz n va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .popcnt d a, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (popcnt64 va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .bswap d a sh, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (bswap64 va >>> sh.toUInt64) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | _, _ => .next pc hi mem ctl

/-- Flat instruction dispatch on an already-fetched `Instr` (keeps `Instr` non-dependent for proofs
and inlines cleanly into `stepSafe` / `runSafeLoop`, routing rare cold ops through
`@[noinline] stepCold`, keeping `addc`/`subb`/`umulw`/`smulw` hot & unboxed, sharing `set1`/`set2`
and `doSt4`/`doSt8` join points, and applying the 40-bit BasicAA store mask when
`mask40 = true`). -/
@[expose, always_inline] public def stepSafeAux (P : Prog) (fns : Array FnInfo)
    (hfns : fns = P.fns) (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (mask40 : Bool) (h40 : mask40 = true → mem.size < 2 ^ 40)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) : LoopOut :=
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : LoopOut :=
    let hi' := Frame.set hi d v hd hhi
    .next (pc + 1) hi' mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    let hi2 := Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)
    .next (pc + 1) hi2 mem ctl
  let doSt2 (addr v : UInt64) (hm : addr.toUSize.toNat + 1 < mem.size) : LoopOut :=
    let mem' :=
      if h : mask40 = true then st2Mask40 mem addr.toUSize v hm hmem (h40 h)
      else st2 mem addr.toUSize v hm hmem
    .next (pc + 1) hi mem' ctl
  let doSt4 (addr v : UInt64) (hm : addr.toUSize.toNat + 3 < mem.size) : LoopOut :=
    let mem' :=
      if h : mask40 = true then st4Mask40 mem addr.toUSize v hm hmem (h40 h)
      else st4 mem addr.toUSize v hm hmem
    .next (pc + 1) hi mem' ctl
  let doSt8 (addr v : UInt64) (hm : addr.toUSize.toNat + 7 < mem.size) : LoopOut :=
    let mem' :=
      if h : mask40 = true then st8Mask40 mem addr.toUSize v hm hmem (h40 h)
      else st8 mem addr.toUSize v hm hmem
    .next (pc + 1) hi mem' ctl
  match ins, hins with
  | .addM d a b m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va + vb) &&& m) h.1
  | .subM d a b m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va - vb) &&& m) h.1
  | .mulM d a b m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va * vb) &&& m) h.1
  | .negM d a m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((0 - va) &&& m) h.1
  | .and d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va &&& vb) h.1
  | .or d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va ||| vb) h.1
  | .xor d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va ^^^ vb) h.1
  | .notM d a m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((~~~va) &&& m) h.1
  | .shlM d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va <<< (vb % n.toUInt64)) &&& m) h.1
  | .lshr d a b n, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va >>> (vb % n.toUInt64)) h.1
  | .addI d a imm m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va + imm) &&& m) h.1
  | .subI d a imm m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va - imm) &&& m) h.1
  | .mulI d a imm m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va * imm) &&& m) h.1
  | .andI d a imm, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va &&& imm) h.1
  | .orI d a imm, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va ||| imm) h.1
  | .xorI d a imm, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va ^^^ imm) h.1
  | .shlI d a amt m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va <<< amt.toUInt64) &&& m) h.1
  | .lshrI d a amt, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va >>> amt.toUInt64) h.1
  | .ashrI d a amt sh m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (vmEvalAshrI amt sh m va) h.1
  | .mov d a, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d va h.1
  | .movI d imm, h =>
    set1 d imm h
  | .cmp o d a b sh, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (vmEvalCmp o sh va vb) h.1
  | .cmpI o d a imm sh, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (vmEvalCmp o sh va imm) h.1
  | .select d c a b, h =>
    let vc := Frame.get hi c h.2.1 hhi
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    set1 d (if vc != 0 then va else vb) h.1
  | .zext d a, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d va h.1
  | .sext d a sh m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (vmEvalSext sh m va) h.1
  | .trunc d a m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va &&& m) h.1
  | .addc d0 d1 a b c n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let s1 := va + vb
    let s2 := s1 + cin
    let r0 := if n == 64 then s2 else s2 &&& m
    let r1 : UInt64 :=
      if n == 64 then
        (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
      else
        (decide (m < s2)).toUInt64
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .subb d0 d1 a b c m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let r0 := (va - vb - cin) &&& m
    let r1 : UInt64 :=
      (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .umulw d0 d1 a b n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    if n == 64 then
      set2 d0 d1 (va * vb) (vmMulHi64 va vb) h.1 h.2.1
    else if n ≤ 32 then
      let lo64 := va * vb
      set2 d0 d1 (lo64 &&& m) (lo64 >>> n.toUInt64) h.1 h.2.1
    else
      let lo64 := va * vb
      let hi64 := vmMulHi64 va vb
      let nw := n.toUInt64
      set2 d0 d1 (lo64 &&& m) (((hi64 <<< (64 - nw)) ||| (lo64 >>> nw)) &&& m) h.1 h.2.1
  | .smulw d0 d1 a b n sh m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    let sa := (vmSext64 sh va).toUInt64
    let sb := (vmSext64 sh vb).toUInt64
    let lo64 := sa * sb
    let uhi64 := vmMulHi64 sa sb
    let shi64 :=
      uhi64 - (sb &&& ((0 : UInt64) - (sa >>> 63))) - (sa &&& ((0 : UInt64) - (sb >>> 63)))
    let r0 := if n == 64 then lo64 else lo64 &&& m
    let r1 :=
      if n == 64 then shi64
      else ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .ld1 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m
    set1 d v h.1
  | .ld2 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld2 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ld4 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ld8 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ldBool d a, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := ld1 mem addr.toUSize (h.2.2 hhi h.2.1).1
    set1 d v h.1
  | .st1 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    let mem' := st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)
    .next (pc + 1) hi mem' ctl
  | .st2 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    doSt2 addr vv (h.2.2 hhi h.2.1)
  | .st4 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    doSt4 addr vv (h.2.2 hhi h.2.1)
  | .st8 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    doSt8 addr vv (h.2.2 hhi h.2.1)
  | .jmp tgt, _ =>
    .next tgt.toUSize hi mem ctl
  | .jnz c tgt, h =>
    let vc := Frame.get hi c h hhi
    .next (if vc != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .call fnIdx argBase retBase, h =>
    execCall fns pc hi mem ctl fnIdx argBase retBase hhi hpool
      (hfns ▸ h.1) (hfns ▸ (h.2 h.1).1) (hfns ▸ (h.2 h.1).2)
  | .ret resBase, h =>
    execRet hi mem ctl resBase hhi hpool h.1 h.2
  | .trap, h =>
    False.elim h
  | .ld4x d b i disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    let v := (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m
    set1 d v h.1
  | .st4x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    doSt4 addr vv (h.2.2.2 hhi h.2.1 h.2.2.1)
  | .ld1x d b i disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let v := (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) &&& m
    set1 d v h.1
  | .st1x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let mem' := st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)
    .next (pc + 1) hi mem' ctl
  | .ld8d d b disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    let v := (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .st8d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    doSt8 addr vv (h.2.2 hhi h.2.1)
  | .jeq a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if va == vb then tgt.toUSize else pc + 1) hi mem ctl
  | .jne a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if va != vb then tgt.toUSize else pc + 1) hi mem ctl
  | .jult a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if va < vb then tgt.toUSize else pc + 1) hi mem ctl
  | .juge a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if vb ≤ va then tgt.toUSize else pc + 1) hi mem ctl
  | .jeqI a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if va == imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jneI a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if va != imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jtst a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jntst a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& imm) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jvgt b i tgt, h =>
    let vb := Frame.get hi b h.1 hhi
    let vi := Frame.get hi i h.2.1 hhi
    let v := ld1 mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next (if v - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jvge b i tgt, h =>
    let vb := Frame.get hi b h.1 hhi
    let vi := Frame.get hi i h.2.1 hhi
    let v := ld1 mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next (if (v &&& 0x80) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jsgt8 a tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& 0xff) - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jslt8 a tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& 0x80) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .incjlt i lim tgt, h =>
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next (if vi < vlim then tgt.toUSize else pc + 1) hi' mem ctl
  | ins, h => stepCold P pc hi mem ctl hmem hhi ins h

/-- Flat single-step VM transition (`@[noinline]`, used in proofs and the cold `≥ 1 TiB` fallback;
the hot `runSafeLoop` inlines `stepSafeAux` directly with `mask40 := true` and unpacked
`code := P.code`, `fns := P.fns`). -/
@[expose, noinline] public def stepSafe (P : Prog) (s : State) (hs : SafeStep P s) : StepOut :=
  (stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
    (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
    (P.code.uget s.pc hs.hpc) hs.hins).toStepOut

private theorem vm_st2_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) :
    (st2 mem off v h hsz).size = mem.size := by
  unfold st2; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem vm_st4_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (st4 mem off v h hsz).size = mem.size := by
  unfold st4; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem vm_st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    (st8 mem off v h hsz).size = mem.size := by
  unfold st8; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem stepCold_mem_size (P : Prog) (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    match stepCold P pc hi mem ctl hmem hhi ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  cases ins <;> rfl

private theorem finishAlloc_mem_size (callee : FnInfo) (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size) (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (res : Frame.AllocRes) (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf) :
    match finishAlloc callee pc hi mem stk argBase retBase retCount poolLen
        hhi harg har res hbp with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  unfold finishAlloc
  cases res <;> rfl

private theorem execCall_mem_size (fns : Array FnInfo) (pc : USize) (hi mem : ByteArray)
    (ctl : CallStk) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool) (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    match execCall fns pc hi mem ctl fnIdx argBase retBase hhi hpool hfn harg har with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hu := fns_uget_eq fns fnIdx hfn hfn'
  exact finishAlloc_mem_size _ pc hi mem ctl.stk argBase retBase ctl.retCount ctl.poolLen
    hhi (hu ▸ harg) (hu ▸ har) _ _

private theorem execRet_mem_size (hi mem : ByteArray) (ctl : CallStk) (resBase : Slot)
    (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (hres : Frame.SliceOk hi resBase ctl.retCount)
    (hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount) :
    match execRet hi mem ctl resBase hhi hpool hres hstk with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  cases stk <;> rfl

private theorem stepSafeAux_mem_size (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    match stepSafeAux P fns hfns pc hi mem ctl hmem hhi hpool false
        (fun h => Bool.noConfusion h) ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  subst hfns
  cases ins
  case call fnIdx argBase retBase =>
    dsimp only [stepSafeAux]
    exact execCall_mem_size P.fns pc hi mem ctl fnIdx argBase retBase hhi hpool
      hins.1 (hins.2 hins.1).1 (hins.2 hins.1).2
  case ret =>
    dsimp only [stepSafeAux]
    exact execRet_mem_size ..
  case trap => exact False.elim hins
  case st1 => exact Array.size_uset _
  case st2 => exact vm_st2_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st4 => exact vm_st4_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st8 => exact vm_st8_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st4x => exact vm_st4_size _ _ _ (hins.2.2.2 hhi hins.2.1 hins.2.2.1) hmem
  case st1x => exact Array.size_uset _
  case st8d => exact vm_st8_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case umulw d0 d1 a b n m =>
    dsimp only [stepSafeAux]
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
    · by_cases h32 : n ≤ 32 <;> simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
  all_goals
    dsimp only [stepSafeAux] <;>
      first | rfl | exact stepCold_mem_size P pc hi mem ctl hmem hhi _ hins

/-- Every safe concrete VM step (`VM.stepSafe`) preserves linear memory `ByteArray.size`
(covering all hot arms, superinstructions, and `VM.stepCold`). -/
public theorem stepSafe_mem_size (P : Prog) (s : State) (hs : SafeStep P s) :
    match stepSafe P s hs with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size := by
  unfold stepSafe
  have hmem := stepSafeAux_mem_size P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
    hs.hmem hs.hhi (fun _ hx => by cases hx) (P.code.uget s.pc hs.hpc) hs.hins
  cases hres : stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
      hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      (P.code.uget s.pc hs.hpc) hs.hins with
  | done rs mem' => rw [hres] at hmem; exact hmem
  | next pc' hi' mem' ctl' => rw [hres] at hmem; exact hmem

private theorem stepSafeAux_mask40_eq (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (h40 : mem.size < 2 ^ 40)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    stepSafeAux P fns hfns pc hi mem ctl hmem hhi hpool true (fun _ => h40) ins hins =
    stepSafeAux P fns hfns pc hi mem ctl hmem hhi hpool false
      (fun h => Bool.noConfusion h) ins hins := by
  cases ins <;> dsimp only [stepSafeAux] <;>
    simp only [↓reduceDIte, Bool.false_eq_true] <;>
    first
    | rfl
    | exact False.elim hins
    | (rw [st2Mask40_eq_st2])
    | (rw [st4Mask40_eq_st4])
    | (rw [st8Mask40_eq_st8])

/-! ## 4. Constructive Halting Predicate, Pool Equivalence & Fuel-Free `runSafeLoop` / `runSafe` -/

/-- Constructive `n`-step safe halting predicate for `stepSafe`. -/
public inductive SafeHaltsIn (P : Prog) : Nat → State → Prop where
  | zero {s : State} (hs : SafeStep P s)
      (hdone : ∃ rs mem, stepSafe P s hs = .done rs mem) :
      SafeHaltsIn P 0 s
  | succ {n : Nat} {s : State} (hs : SafeStep P s)
      (hnext : ∀ s', stepSafe P s hs = .next s' → SafeHaltsIn P n s') :
      SafeHaltsIn P (n + 1) s

/-- Total termination certificate: `s` safely executes to `.done` in finitely many steps. -/
@[expose] public def SafeHalts (P : Prog) (s : State) : Prop :=
  ∃ n, SafeHaltsIn P n s

/-- Extract the erased single-step safety proof from `SafeHalts P s`. -/
public theorem SafeHalts.safeStep {P : Prog} {s : State} (h : SafeHalts P s) : SafeStep P s := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hs _ => exact hs
  | succ hs _ => exact hs

/-- Step preservation for `SafeHalts`. -/
public theorem SafeHalts.next {P : Prog} {s s' : State} (h : SafeHalts P s)
    (hstep : stepSafe P s h.safeStep = .next s') : SafeHalts P s' := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hs hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    rw [hd] at hstep
    cases hstep
  | succ hs hnext =>
    exact ⟨_, hnext s' hstep⟩

/-- Step relation on halting states `{ s : State // SafeHalts P s }`. -/
@[expose] public def SafeRel (P : Prog) (a b : { s : State // SafeHalts P s }) : Prop :=
  stepSafe P b.1 b.2.safeStep = .next a.1

/-- Constructive well-foundedness of `SafeRel P`. -/
public theorem safeRel_wf (P : Prog) : WellFounded (SafeRel P) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn⟩ := x.2
  induction n generalizing x with
  | zero =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | zero hs hdone =>
      obtain ⟨rs, mem, hd⟩ := hdone
      change stepSafe P x.1 x.2.safeStep = .next y.1 at hy
      rw [hd] at hy
      cases hy
  | succ k ih =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | succ hs hnext =>
      change stepSafe P x.1 x.2.safeStep = .next y.1 at hy
      exact ih y (hnext y.1 hy)

public instance instSafeRelWF {P : Prog} : WellFoundedRelation { s : State // SafeHalts P s } :=
  ⟨SafeRel P, safeRel_wf P⟩

/-- Cold fallback loop for linear memories `≥ 2^40` bytes (`1 TiB`), delegating to
`@[noinline] stepSafe` so `VM.c` stays compact while `VM.runSafe` remains total for all
`< USize.size`. -/
@[expose, noinline] public def runSafeSlow (P : Prog) (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  match hres : stepSafe P ⟨pc, hi, mem, stk, retCount⟩ h.safeStep with
  | .done rs mem' => (rs, mem')
  | .next ⟨pc', hi', mem', stk', retCount'⟩ =>
    runSafeSlow P pc' hi' mem' stk' retCount' (h.next hres)
termination_by (⟨⟨pc, hi, mem, stk, retCount⟩, h⟩ : { s : State // SafeHalts P s })
decreasing_by exact hres

/-- Erased configuration bundle for pool-carrying `runSafeLoop` termination proofs. -/
public structure LoopCfg where
  pc : USize
  hi : ByteArray
  mem : ByteArray
  ctl : CallStk

/-- Erased single-step safety certificate for a pool-carrying loop configuration `c`. -/
public structure PoolSafe (P : Prog) (c : LoopCfg) : Prop where
  hpc : c.pc.toNat < P.code.size
  hmem : c.mem.size < USize.size
  hhi : c.hi.size < USize.size
  hpool : PoolOk c.ctl.pool
  hins : InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩ (P.code.uget c.pc hpc)

@[expose, noinline] public def stepLoop (P : Prog) (c : LoopCfg) (h : PoolSafe P c) : LoopOut :=
  stepSafeAux P P.fns rfl c.pc c.hi c.mem c.ctl h.hmem h.hhi h.hpool false
    (fun hb => Bool.noConfusion hb) (P.code.uget c.pc h.hpc) h.hins

public theorem stepLoop_mem_size (P : Prog) (c : LoopCfg) (hs : PoolSafe P c) :
    match stepLoop P c hs with
    | .done _ mem' => mem'.size = c.mem.size
    | .next _ _ mem' _ => mem'.size = c.mem.size :=
  stepSafeAux_mem_size P P.fns rfl c.pc c.hi c.mem c.ctl hs.hmem hs.hhi hs.hpool
    (P.code.uget c.pc hs.hpc) hs.hins

public theorem stepLoop40_eq_stepLoop (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (fns : Array FnInfo) (hfns : fns = P.fns)
    (c : LoopCfg) (hs : PoolSafe P c) (h40 : c.mem.size < 2 ^ 40)
    (hpc : c.pc.toNat < code.size)
    (hins : InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩ (code.uget c.pc hpc)) :
    stepSafeAux P fns hfns c.pc c.hi c.mem c.ctl hs.hmem hs.hhi hs.hpool true (fun _ => h40)
      (code.uget c.pc hpc) hins =
    stepLoop P c hs := by
  subst hcode
  subst hfns
  exact stepSafeAux_mask40_eq P P.fns rfl c.pc c.hi c.mem c.ctl hs.hmem hs.hhi hs.hpool h40
    (P.code.uget c.pc hs.hpc) hs.hins

public inductive PoolHaltsIn (P : Prog) : Nat → LoopCfg → Prop where
  | zero {c : LoopCfg} (hc : PoolSafe P c)
      (hdone : ∃ rs mem, stepLoop P c hc = .done rs mem) :
      PoolHaltsIn P 0 c
  | succ {n : Nat} {c : LoopCfg} (hc : PoolSafe P c)
      (hnext : ∀ pc' hi' mem' ctl',
        stepLoop P c hc = .next pc' hi' mem' ctl' → PoolHaltsIn P n ⟨pc', hi', mem', ctl'⟩) :
      PoolHaltsIn P (n + 1) c

@[expose] public def PoolHalts (P : Prog) (c : LoopCfg) : Prop :=
  ∃ n, PoolHaltsIn P n c

public theorem PoolHalts.poolSafe {P : Prog} {c : LoopCfg} (h : PoolHalts P c) :
    PoolSafe P c := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hc _ => exact hc
  | succ hc _ => exact hc

public theorem PoolHalts.next {P : Prog} {c : LoopCfg} (h : PoolHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {ctl' : CallStk}
    (hstep : stepLoop P c h.poolSafe = .next pc' hi' mem' ctl') :
    PoolHalts P ⟨pc', hi', mem', ctl'⟩ := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hc hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    rw [hd] at hstep
    cases hstep
  | succ hc hnext =>
    exact ⟨_, hnext pc' hi' mem' ctl' hstep⟩

@[expose] public def PoolRel (P : Prog) (a b : { c : LoopCfg // PoolHalts P c }) : Prop :=
  stepLoop P b.1 b.2.poolSafe = .next a.1.pc a.1.hi a.1.mem a.1.ctl

public theorem poolRel_wf (P : Prog) : WellFounded (PoolRel P) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn⟩ := x.2
  induction n generalizing x with
  | zero =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | zero hc hdone =>
      obtain ⟨rs, mem, hd⟩ := hdone
      change stepLoop P x.1 x.2.poolSafe = .next y.1.pc y.1.hi y.1.mem y.1.ctl at hy
      rw [hd] at hy
      cases hy
  | succ k ih =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | succ hc hnext =>
      change stepLoop P x.1 x.2.poolSafe = .next y.1.pc y.1.hi y.1.mem y.1.ctl at hy
      exact ih y (hnext y.1.pc y.1.hi y.1.mem y.1.ctl hy)

public instance instPoolRelWF {P : Prog} : WellFoundedRelation { c : LoopCfg // PoolHalts P c } :=
  ⟨PoolRel P, poolRel_wf P⟩

/-- Saved stack prefix refinement (`BytePrefix` pointwise on suspended frame buffers). -/
@[expose] public def StackPrefix : List SavedFrame → List SavedFrame → Prop
  | [], [] => True
  | a :: as, b :: bs =>
    a.pc = b.pc ∧ a.retBase = b.retBase ∧ a.retCount = b.retCount ∧
      Frame.BytePrefix a.hi b.hi ∧ StackPrefix as bs
  | _, _ => False

/-- State prefix refinement relating pool-free `State` to pooled `LoopCfg`. -/
@[expose] public def StatePrefix (s : State) (c : LoopCfg) : Prop :=
  c.pc = s.pc ∧ Frame.BytePrefix s.hi c.hi ∧ c.mem = s.mem ∧
    StackPrefix s.stk c.ctl.stk ∧ c.ctl.retCount = s.retCount ∧ PoolOk c.ctl.pool

private theorem bp_get {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (hszA : hiA.size < USize.size) (hszB : hiB.size < USize.size)
    {s : Slot} (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :
    Frame.get hiB s hb hszB = Frame.get hiA s ha hszA :=
  hbp.get_eq ha hb hszA hszB

private theorem instrSafe_of_bytePrefix {P : Prog} {pc : USize}
    {hiA hiB mem : ByteArray} {stkA stkB : List SavedFrame} {retCount : UInt16}
    (hp : Frame.BytePrefix hiA hiB) (hstk : StackPrefix stkA stkB)
    (hszA : hiA.size < USize.size) (ins : Instr) :
    InstrSafe P ⟨pc, hiA, mem, stkA, retCount⟩ ins →
    InstrSafe P ⟨pc, hiB, mem, stkB, retCount⟩ ins :=
  match ins with
  | .addM .. | .subM .. | .mulM .. | .and .. | .or .. | .xor ..
  | .shlM .. | .lshr .. | .ashr .. | .rotl .. | .rotr ..
  | .cmp .. | .udiv0 .. | .sdiv0 .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2⟩
  | .negM .. | .notM .. | .addI .. | .subI .. | .mulI ..
  | .andI .. | .orI .. | .xorI .. | .shlI .. | .lshrI .. | .ashrI ..
  | .rotlI .. | .rotrI .. | .mov .. | .cmpI .. | .zext .. | .sext .. | .trunc ..
  | .clz .. | .ctz .. | .popcnt .. | .bswap ..
  | .jeq .. | .jne .. | .jult .. | .juge .. | .incjlt .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2⟩
  | .movI .. | .jnz .. | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jsgt8 .. | .jslt8 .. => fun h =>
    hp.slotOk h
  | .select .. | .umulw .. | .smulw .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, hp.slotOk h.2.2.2⟩
  | .addc .. | .subb .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, hp.slotOk h.2.2.2.1, hp.slotOk h.2.2.2.2⟩
  | .udiv .. | .urem .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, fun hhiB hbB => by
      rw [bp_get hp hszA hhiB h.2.2.1 hbB]; exact h.2.2.2 hszA h.2.2.1⟩
  | .sdiv .. | .srem .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, fun hhiB haB hbB => by
      rw [bp_get hp hszA hhiB h.2.1 haB, bp_get hp hszA hhiB h.2.2.1 hbB]
      exact h.2.2.2 hszA h.2.1 h.2.2.1⟩
  | .ld1 .. | .ld2 .. | .ld4 .. | .ld8 .. | .ldBool ..
  | .st1 .. | .st2 .. | .st4 .. | .st8 ..
  | .ld8d .. | .st8d .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, fun hhiB haB => by
      rw [bp_get hp hszA hhiB h.2.1 haB]; exact h.2.2 hszA h.2.1⟩
  | .ld4x .. | .st4x .. | .ld1x .. | .st1x .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, fun hhiB hbB hiB => by
      rw [bp_get hp hszA hhiB h.2.1 hbB, bp_get hp hszA hhiB h.2.2.1 hiB]
      exact h.2.2.2 hszA h.2.1 h.2.2.1⟩
  | .jvgt .. | .jvge .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, fun hhiB hbB hiB => by
      rw [bp_get hp hszA hhiB h.1 hbB, bp_get hp hszA hhiB h.2.1 hiB]
      exact h.2.2 hszA h.1 h.2.1⟩
  | .jmp .. => fun _ => trivial
  | .trap => fun h => False.elim h
  | .call .. => fun h =>
    ⟨h.1, fun hfn => ⟨hp.sliceOk (h.2 hfn).1, (h.2 hfn).2⟩⟩
  | .ret _ => fun h =>
    ⟨hp.sliceOk h.1, match stkA, stkB, hstk with
      | [], [], _ => trivial
      | sa :: _, sb :: _, hs =>
        ⟨hs.2.2.2.1.lt_usize, by rw [← hs.2.1]; exact hs.2.2.2.1.sliceOk h.2.2⟩⟩

private theorem stepCold_prefix {P : Prog} {pc : USize} {hiA hiB mem : ByteArray}
    {ctlA ctlB : CallStk} (hmem : mem.size < USize.size)
    (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hstk : StackPrefix ctlA.stk ctlB.stk)
    (hrc : ctlA.retCount = ctlB.retCount) (hpool : PoolOk ctlB.pool)
    (ins : Instr) (hinsA : InstrSafe P ⟨pc, hiA, mem, ctlA.stk, ctlA.retCount⟩ ins)
    (hinsB : InstrSafe P ⟨pc, hiB, mem, ctlB.stk, ctlB.retCount⟩ ins) :
    match stepCold P pc hiA mem ctlA hmem hhiA ins hinsA,
          stepCold P pc hiB mem ctlB hmem hhiB ins hinsB with
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      pcB = pcA ∧ Frame.BytePrefix hiA' hiB' ∧ memB = memA ∧
        StackPrefix ctlA'.stk ctlB'.stk ∧ ctlB'.retCount = ctlA'.retCount ∧ PoolOk ctlB'.pool
    | _, _ => False := by
  have hg (s : Slot) (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :=
    bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [stepCold]
  case ashr | rotl | rotr | udiv0 | sdiv0 =>
    rw [hg _ hinsA.2.1, hg _ hinsA.2.2]
    exact ⟨rfl, hbp.set_pres _ _ _ hhiA hhiB, rfl, hstk, hrc.symm, hpool⟩
  case udiv | sdiv | urem | srem =>
    rw [hg _ hinsA.2.1, hg _ hinsA.2.2.1]
    exact ⟨rfl, hbp.set_pres _ _ _ hhiA hhiB, rfl, hstk, hrc.symm, hpool⟩
  case rotlI | rotrI | clz | ctz | popcnt | bswap =>
    rw [hg _ hinsA.2]
    exact ⟨rfl, hbp.set_pres _ _ _ hhiA hhiB, rfl, hstk, hrc.symm, hpool⟩
  all_goals exact ⟨rfl, hbp, rfl, hstk, hrc.symm, hpool⟩

private theorem execCall_prefix (fns : Array FnInfo) (pc : USize)
    {hiA hiB mem : ByteArray} {stkA stkB : List SavedFrame} {retCount poolLen : UInt16}
    {pool : List ByteArray} {fnIdx : UInt32} {argBase retBase : Slot}
    (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hstk : StackPrefix stkA stkB)
    (hpool : PoolOk pool) (hfn : fnIdx.toNat < fns.size)
    (hargA : Frame.SliceOk hiA argBase (fns[fnIdx.toNat]).arity)
    (hargB : Frame.SliceOk hiB argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    match execCall fns pc hiA mem ⟨stkA, [], retCount, 0⟩ fnIdx argBase retBase
            hhiA (fun _ hx => by cases hx) hfn hargA har,
          execCall fns pc hiB mem ⟨stkB, pool, retCount, poolLen⟩ fnIdx argBase retBase
            hhiB hpool hfn hargB har with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      StatePrefix ⟨pcA, hiA', memA, ctlA'.stk, ctlA'.retCount⟩ ⟨pcB, hiB', memB, ctlB'⟩
    | _, _ => False := by
  unfold execCall
  dsimp only
  rw [finishAlloc_eq_of_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (allocFromPool_nil_miss _)]
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hu := fns_uget_eq fns fnIdx hfn hfn'
  have hspecB := Frame.allocFromPool_spec hpool (fns.uget fnIdx.toUSize hfn').numSlots
  have hfin : ∀ (res : Frame.AllocRes)
      (hbpB : Frame.BytePrefix (Frame.initRegs (fns.uget fnIdx.toUSize hfn').numSlots) res.buf)
      (hpB : PoolOk res.pool),
      match LoopOut.next (fns.uget fnIdx.toUSize hfn').entry.toUSize
              (Frame.copyArgsFast hiA argBase
                (Frame.initRegs (fns.uget fnIdx.toUSize hfn').numSlots)
                0 (fns.uget fnIdx.toUSize hfn').arity (hu ▸ hargA)
                (callee_slice_ok _ (hu ▸ har)) hhiA (Frame.initRegs_lt_usize _))
              mem ⟨⟨pc + 1, hiA, retBase, retCount⟩ :: stkA, [],
                (fns.uget fnIdx.toUSize hfn').retCount, 0⟩,
            finishAlloc (fns.uget fnIdx.toUSize hfn') pc hiB mem stkB argBase retBase retCount
              poolLen hhiB (hu ▸ hargB) (hu ▸ har) res hbpB with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
        StatePrefix ⟨pcA, hiA', memA, ctlA'.stk, ctlA'.retCount⟩ ⟨pcB, hiB', memB, ctlB'⟩
      | _, _ => False := by
    intro res hbpB hpB
    cases res <;>
      refine ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, hbp, hstk⟩, rfl, hpB⟩ <;>
      · simp only [Frame.copyArgsFast_eq]
        exact hbp.copySlice_pres hbpB argBase 0 (fns.uget fnIdx.toUSize hfn').arity
          _ _ _ _ hhiA hhiB (Frame.initRegs_lt_usize _) hbpB.lt_usize
  exact hfin _ hspecB.1 hspecB.2

private theorem execRet_prefix {hiA hiB mem : ByteArray}
    {stkA stkB : List SavedFrame} {retCount poolLen : UInt16} {pool : List ByteArray}
    (resBase : Slot) (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hpool : PoolOk pool)
    (hresA : Frame.SliceOk hiA resBase retCount)
    (hresB : Frame.SliceOk hiB resBase retCount)
    (hsA : match stkA with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount)
    (hsB : match stkB with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount)
    (hstk : StackPrefix stkA stkB) :
    match execRet hiA mem ⟨stkA, [], retCount, 0⟩ resBase hhiA
            (fun _ hx => by cases hx) hresA hsA,
          execRet hiB mem ⟨stkB, pool, retCount, poolLen⟩ resBase hhiB
            hpool hresB hsB with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      pcB = pcA ∧ Frame.BytePrefix hiA' hiB' ∧ memB = memA ∧
        StackPrefix ctlA'.stk ctlB'.stk ∧ ctlB'.retCount = ctlA'.retCount ∧ PoolOk ctlB'.pool
    | _, _ => False := by
  cases stkA with
  | nil =>
    cases stkB with
    | cons _ _ => cases hstk
    | nil =>
      unfold execRet
      exact ⟨hbp.readSlice_eq resBase retCount hresA hresB hhiA hhiB, rfl⟩
  | cons sa restA =>
    cases stkB with
    | nil => cases hstk
    | cons sb restB =>
      obtain ⟨hspc, hsrb, hsrc, hsbp, hrest⟩ := hstk
      unfold execRet
      dsimp only
      have hrb_eq : sb.retBase = sa.retBase := hsrb.symm
      have hcopy : Frame.BytePrefix
          (Frame.copyRetFast hiA resBase sa.hi sa.retBase retCount hresA hsA.2 hhiA hsA.1)
          (Frame.copyRetFast hiB resBase sb.hi sb.retBase retCount hresB hsB.2 hhiB hsB.1) := by
        rw [Frame.copyRetFast_eq, Frame.copyRetFast_eq]
        have hdst_congr : ∀ (rb1 rb2 : Slot) (hr : rb1 = rb2)
            (h1 : Frame.SliceOk sb.hi rb1 retCount) (h2 : Frame.SliceOk sb.hi rb2 retCount),
            Frame.BytePrefix
              (Frame.copySlice hiA resBase sa.hi sa.retBase retCount hresA hsA.2 hhiA hsA.1)
              (Frame.copySlice hiB resBase sb.hi rb2 retCount hresB h2 hhiB hsB.1) →
            Frame.BytePrefix
              (Frame.copySlice hiA resBase sa.hi sa.retBase retCount hresA hsA.2 hhiA hsA.1)
              (Frame.copySlice hiB resBase sb.hi rb1 retCount hresB h1 hhiB hsB.1) := by
          intro rb1 rb2 hr h1 h2 hp; subst hr; exact hp
        exact hdst_congr sb.retBase sa.retBase hrb_eq _ (hsrb ▸ hsB.2)
          (hbp.copySlice_pres hsbp resBase sa.retBase retCount _ _ _ _ _ _ _ _)
      have hpool' : PoolOk (if (poolLen < 64 && 0 < hiB.usize && hiB.usize ≤ 2048) = true
          then hiB :: pool else pool) := by
        split
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hhiB
          · exact hpool x hx'
        · exact hpool
      exact ⟨hspc.symm, hcopy, rfl, hrest, hsrc.symm, hpool'⟩

private theorem ld1_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    ld1 mem off1 h1 = ld1 mem off2 h2 := by subst heq; rfl

private theorem ld2_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 1 < mem.size) (h2 : off2.toNat + 1 < mem.size)
    (hsz : mem.size < USize.size) :
    ld2 mem off1 h1 hsz = ld2 mem off2 h2 hsz := by subst heq; rfl

private theorem ld4_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) :
    ld4 mem off1 h1 hsz = ld4 mem off2 h2 hsz := by subst heq; rfl

private theorem ld8_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    (hsz : mem.size < USize.size) :
    ld8 mem off1 h1 hsz = ld8 mem off2 h2 hsz := by subst heq; rfl

private theorem st1_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    st1 mem off1 v h1 = st1 mem off2 v h2 := by subst heq; rfl

private theorem st2_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 1 < mem.size) (h2 : off2.toNat + 1 < mem.size)
    (hsz : mem.size < USize.size) :
    st2 mem off1 v h1 hsz = st2 mem off2 v h2 hsz := by subst heq; rfl

private theorem st4_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) :
    st4 mem off1 v h1 hsz = st4 mem off2 v h2 hsz := by subst heq; rfl

private theorem st8_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    (hsz : mem.size < USize.size) :
    st8 mem off1 v h1 hsz = st8 mem off2 v h2 hsz := by subst heq; rfl

private theorem bp_set2 {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (ha0 : Frame.SlotOk hiA d0) (ha1 : Frame.SlotOk hiA d1)
    (hb0 : Frame.SlotOk hiB d0) (hb1 : Frame.SlotOk hiB d1)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size) :
    let hiA1 := Frame.set hiA d0 v0 ha0 hza
    let hiB1 := Frame.set hiB d0 v0 hb0 hzb
    have ha1' : Frame.SlotOk hiA1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact ha1
    have hb1' : Frame.SlotOk hiB1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hb1
    Frame.BytePrefix
      (Frame.set hiA1 d1 v1 ha1' (Frame.set_size hiA d0 v0 ha0 hza ▸ hza))
      (Frame.set hiB1 d1 v1 hb1' (Frame.set_size hiB d0 v0 hb0 hzb ▸ hzb)) :=
  (hbp.set_pres v0 ha0 hb0 hza hzb).set_pres v1 _ _ _ _

private theorem incjlt_prefix {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (hszA : hiA.size < USize.size) (hszB : hiB.size < USize.size)
    (i lim : Slot) (ha1 : Frame.SlotOk hiA i) (ha2 : Frame.SlotOk hiA lim)
    (hb1 : Frame.SlotOk hiB i) (hb2 : Frame.SlotOk hiB lim)
    (tgt pc : USize) :
    let viA := Frame.get hiA i ha1 hszA + 1
    let hiA' := Frame.set hiA i viA ha1 hszA
    let hszA' : hiA'.size < USize.size := by rw [Frame.set_size]; exact hszA
    let hlimA : Frame.SlotOk hiA' lim := by unfold Frame.SlotOk; rw [Frame.set_size]; exact ha2
    let vlimA := Frame.get hiA' lim hlimA hszA'
    let viB := Frame.get hiB i hb1 hszB + 1
    let hiB' := Frame.set hiB i viB hb1 hszB
    let hszB' : hiB'.size < USize.size := by rw [Frame.set_size]; exact hszB
    let hlimB : Frame.SlotOk hiB' lim := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hb2
    let vlimB := Frame.get hiB' lim hlimB hszB'
    (if viB < vlimB then tgt else pc + 1) = (if viA < vlimA then tgt else pc + 1) ∧
      Frame.BytePrefix hiA' hiB' := by
  intro viA hiA' hszA' hlimA vlimA viB hiB' hszB' hlimB vlimB
  have hvi : viB = viA := congrArg (· + 1) (bp_get hbp hszA hszB ha1 hb1)
  have hbp' : Frame.BytePrefix hiA' hiB' := by
    dsimp only [hiA', hiB']; rw [hvi]; exact hbp.set_pres viA ha1 hb1 hszA hszB
  have hvlim : vlimB = vlimA := bp_get hbp' hszA' hszB' hlimA hlimB
  exact ⟨by rw [hvi, hvlim], hbp'⟩

private theorem stepSafeAux_prefix {P : Prog} (pc : USize) (hiA hiB mem : ByteArray)
    (stkA stkB : List SavedFrame) (pool : List ByteArray) (rc poolLen : UInt16)
    (hmem : mem.size < USize.size) (hhiA : hiA.size < USize.size)
    (hhiB : hiB.size < USize.size) (hbp : Frame.BytePrefix hiA hiB)
    (hstk : StackPrefix stkA stkB) (hpool : PoolOk pool)
    (ins : Instr) (hinsA : InstrSafe P ⟨pc, hiA, mem, stkA, rc⟩ ins)
    (hinsB : InstrSafe P ⟨pc, hiB, mem, stkB, rc⟩ ins) :
    match stepSafeAux P P.fns rfl pc hiA mem ⟨stkA, [], rc, 0⟩
            hmem hhiA (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA,
          stepSafeAux P P.fns rfl pc hiB mem ⟨stkB, pool, rc, poolLen⟩
            hmem hhiB hpool false (fun h => Bool.noConfusion h) ins hinsB with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      StatePrefix ⟨pcA, hiA', memA, ctlA'.stk, ctlA'.retCount⟩ ⟨pcB, hiB', memB, ctlB'⟩
    | _, _ => False := by
  have hg (s : Slot) (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :=
    bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [stepSafeAux]
  case trap => exact False.elim hinsA
  case call =>
    exact execCall_prefix P.fns pc hhiA hhiB hbp hstk hpool
      hinsA.1 (hinsA.2 hinsA.1).1 (hinsB.2 hinsB.1).1 (hinsA.2 hinsA.1).2
  case ret => exact execRet_prefix _ hhiA hhiB hbp hpool _ _ _ _ hstk
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    exact stepCold_prefix (ctlA := ⟨stkA, [], rc, 0⟩) (ctlB := ⟨stkB, pool, rc, poolLen⟩)
      hmem hhiA hhiB hbp hstk rfl hpool _ hinsA hinsB
  case movI => exact ⟨rfl, hbp.set_pres _ hinsA hinsB hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case jmp => exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case jnz | jeqI | jneI | jtst | jntst | jsgt8 | jslt8 =>
    rw [hg _ hinsA hinsB]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case negM | notM | addI | subI | mulI | andI | orI | xorI
     | shlI | lshrI | ashrI | mov | cmpI | zext | sext | trunc =>
    rw [hg _ hinsA.2 hinsB.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case jeq | jne | jult | juge =>
    rw [hg _ hinsA.1 hinsB.1, hg _ hinsA.2 hinsB.2]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case addM | subM | mulM | and | or | xor | shlM | lshr | cmp =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2 hinsB.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case select =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case addc | subb =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2.1 hinsB.2.2.2.1,
      hg _ hinsA.2.2.2.2 hinsB.2.2.2.2]
    exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
      rfl, hstk, rfl, hpool⟩
  case smulw =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
      rfl, hstk, rfl, hpool⟩
  case umulw d0 d1 a b n m =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
      exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
        rfl, hstk, rfl, hpool⟩
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
          rfl, hstk, rfl, hpool⟩
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
          rfl, hstk, rfl, hpool⟩
  case ld1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ldBool =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1).1 (hinsA.2.2 hhiA hinsA.2.1).1]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld2 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld2_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld4 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld8 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld8d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld4x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld4_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld1x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld1_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case st1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st2 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st2_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st4 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st8 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st8d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st4x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st4_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st1x v b i disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st1_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case jvgt b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hg b hinsA.1 hinsB.1, hg i hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case jvge b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hg b hinsA.1 hinsB.1, hg i hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case incjlt i lim tgt =>
    obtain ⟨hpc_eq, hbp'⟩ := incjlt_prefix hbp hhiA hhiB i lim hinsA.1 hinsA.2
      hinsB.1 hinsB.2 tgt.toUSize pc
    exact ⟨hpc_eq, hbp', rfl, hstk, rfl, hpool⟩

private theorem stepLoop_preserves_prefix {P : Prog} {s : State} {c : LoopCfg}
    (hs : SafeStep P s) (hsp : StatePrefix s c) :
    ∃ (hc : PoolSafe P c),
      match stepSafe P s hs, stepLoop P c hc with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next s', .next pc' hi' mem' ctl' => StatePrefix s' ⟨pc', hi', mem', ctl'⟩
      | _, _ => False := by
  rcases s with ⟨pc, hiA, mem, stkA, rc⟩
  rcases c with ⟨pcB, hiB, memB, ⟨stkB, pool, rcB, poolLen⟩⟩
  rcases hsp with ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  have hpcB : pcB.toNat < P.code.size := hs.hpc
  have hmemB : memB.size < USize.size := hs.hmem
  have hhiB : hiB.size < USize.size := hbp.lt_usize
  have hinsB : InstrSafe P ⟨pcB, hiB, memB, stkB, rcB⟩ (P.code.uget pcB hpcB) :=
    instrSafe_of_bytePrefix hbp hstk hs.hhi _ hs.hins
  refine ⟨⟨hpcB, hmemB, hhiB, hpool, hinsB⟩, ?_⟩
  have hpref := stepSafeAux_prefix pcB hiA hiB memB stkA stkB pool rcB poolLen
    hs.hmem hs.hhi hhiB hbp hstk hpool (P.code.uget pcB hs.hpc) hs.hins hinsB
  unfold stepSafe stepLoop LoopOut.toStepOut
  cases hA : stepSafeAux P P.fns rfl pcB hiA memB ⟨stkA, [], rcB, 0⟩
      hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      (P.code.uget pcB hs.hpc) hs.hins with
  | done rsA memA =>
    rw [hA] at hpref
    cases hB : stepSafeAux P P.fns rfl pcB hiB memB ⟨stkB, pool, rcB, poolLen⟩
        hmemB hhiB hpool false (fun h => Bool.noConfusion h) (P.code.uget pcB hpcB) hinsB with
    | done rsB memB' => rw [hB] at hpref; exact hpref
    | next _ _ _ _ => rw [hB] at hpref; exact hpref
  | next pcA hiA' memA ctlA' =>
    rw [hA] at hpref
    cases hB : stepSafeAux P P.fns rfl pcB hiB memB ⟨stkB, pool, rcB, poolLen⟩
        hmemB hhiB hpool false (fun h => Bool.noConfusion h) (P.code.uget pcB hpcB) hinsB with
    | done _ _ => rw [hB] at hpref; exact hpref
    | next pcB' hiB' memB' ctlB' => rw [hB] at hpref; exact hpref

private theorem stackPrefix_refl {stk : List SavedFrame}
    (hok : ∀ f ∈ stk, f.hi.size < USize.size) : StackPrefix stk stk := by
  induction stk with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨rfl, rfl, rfl, Frame.BytePrefix.refl (hok f (by simp)),
      ih fun g hg => hok g (by simp [hg])⟩

private theorem stepCold_is_next (P : Prog) (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    ∃ pc' hi' mem' ctl', stepCold P pc hi mem ctl hmem hhi ins hins = .next pc' hi' mem' ctl' := by
  cases ins <;> exact ⟨_, _, _, _, rfl⟩

private theorem execRet_done_stk_nil {hi mem : ByteArray} {ctl : CallStk} {resBase : Slot}
    {hhi : hi.size < USize.size} {hpool : PoolOk ctl.pool}
    {hres : Frame.SliceOk hi resBase ctl.retCount}
    {hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount}
    {rs : List UInt64} {mem' : ByteArray}
    (hd : (execRet hi mem ctl resBase hhi hpool hres hstk).toStepOut = .done rs mem') :
    ctl.stk = [] := by
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  cases stk with
  | nil => rfl
  | cons saved rest => cases hd

private theorem execRet_next_stk {hi mem : ByteArray} {ctl : CallStk} {resBase : Slot}
    {hhi : hi.size < USize.size} {hpool : PoolOk ctl.pool}
    {hres : Frame.SliceOk hi resBase ctl.retCount}
    {hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount}
    {s' : State}
    (hnext : (execRet hi mem ctl resBase hhi hpool hres hstk).toStepOut = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ ctl.stk, f.hi.size < USize.size := by
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  cases stk with
  | nil => cases hnext
  | cons saved rest =>
    intro f hf
    simp only [execRet, LoopOut.toStepOut, StepOut.next.injEq] at hnext
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hstk.1
    · rw [← hnext] at hok'; exact hok' f hf'

private theorem finishAlloc_toStepOut_next (callee : FnInfo)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame)
    (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size) (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (res : Frame.AllocRes) (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf) :
    ∃ pc' hi' rc',
      (finishAlloc callee pc hi mem stk argBase retBase retCount poolLen hhi harg har
        res hbp).toStepOut =
        .next ⟨pc', hi', mem, ⟨pc + 1, hi, retBase, retCount⟩ :: stk, rc'⟩ := by
  cases res <;> exact ⟨_, _, _, rfl⟩

private theorem execCall_toStepOut_next (fns : Array FnInfo) (pc : USize) (hi mem : ByteArray)
    (ctl : CallStk) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool) (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    ∃ pc' hi' rc',
      (execCall fns pc hi mem ctl fnIdx argBase retBase hhi hpool hfn harg har).toStepOut =
        .next ⟨pc', hi', mem, ⟨pc + 1, hi, retBase, ctl.retCount⟩ :: ctl.stk, rc'⟩ := by
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hcallee : fns.uget fnIdx.toUSize hfn' = fns[fnIdx.toNat] := fns_uget_eq fns fnIdx hfn hfn'
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  exact finishAlloc_toStepOut_next _ pc hi mem stk argBase retBase retCount poolLen
    hhi (hcallee ▸ harg) (hcallee ▸ har) _ _

private theorem execCall_next_stk {fns : Array FnInfo} {pc : USize} {hi mem : ByteArray}
    {ctl : CallStk} {fnIdx : UInt32} {argBase retBase : Slot}
    {hhi : hi.size < USize.size} {hpool : PoolOk ctl.pool}
    {hfn : fnIdx.toNat < fns.size}
    {harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity}
    {har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat}
    {s' : State}
    (hnext : (execCall fns pc hi mem ctl fnIdx argBase retBase
      hhi hpool hfn harg har).toStepOut = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ ctl.stk, f.hi.size < USize.size := by
  obtain ⟨pc', hi', rc', heq⟩ := execCall_toStepOut_next fns pc hi mem ctl fnIdx argBase retBase
    hhi hpool hfn harg har
  rw [heq, StepOut.next.injEq] at hnext
  rw [← hnext] at hok'
  exact fun f hf => hok' f (List.mem_cons_of_mem _ hf)

private theorem stepSafe_done_stk_nil {P : Prog} {s : State} {hs : SafeStep P s}
    {rs : List UInt64} {mem : ByteArray} (hd : stepSafe P s hs = .done rs mem) :
    s.stk = [] := by
  unfold stepSafe at hd
  have hgen : ∀ (ins : Instr) (hins : InstrSafe P s ins),
      (stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
        .done rs mem → s.stk = [] := by
    intro ins hins heq
    cases ins <;> dsimp only [stepSafeAux] at heq
    case ret => exact execRet_done_stk_nil heq
    case call =>
      obtain ⟨pc', hi', rc', hne⟩ := execCall_toStepOut_next P.fns s.pc s.hi s.mem
        ⟨s.stk, [], s.retCount, 0⟩ _ _ _ hs.hhi (fun _ hx => by cases hx) hins.1
        (hins.2 hins.1).1 (hins.2 hins.1).2
      rw [hne] at heq
      cases heq
    case trap => exact False.elim hins
    case umulw =>
      split at heq
      · cases heq
      · split at heq <;> cases heq
    all_goals
      simp only [LoopOut.toStepOut, Bool.false_eq_true, ↓reduceDIte] at heq
      first
      | cases heq
      | (obtain ⟨_, _, _, _, hc⟩ := stepCold_is_next P s.pc s.hi s.mem
           ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi _ hins
         rw [hc] at heq; cases heq)
  exact hgen _ hs.hins hd

private theorem stepSafe_next_stk {P : Prog} {s s' : State} {hs : SafeStep P s}
    (hnext : stepSafe P s hs = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ s.stk, f.hi.size < USize.size := by
  unfold stepSafe at hnext
  have hgen : ∀ (ins : Instr) (hins : InstrSafe P s ins),
      (stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
        .next s' → ∀ f ∈ s.stk, f.hi.size < USize.size := by
    intro ins hins heq f hf
    cases ins <;> dsimp only [stepSafeAux] at heq
    case ret => exact execRet_next_stk heq hok' f hf
    case call => exact execCall_next_stk heq hok' f hf
    case trap => exact False.elim hins
    case umulw =>
      split at heq
      · simp only [LoopOut.toStepOut, StepOut.next.injEq] at heq
        rw [← heq] at hok'; exact hok' f hf
      · split at heq <;>
          (simp only [LoopOut.toStepOut, StepOut.next.injEq] at heq
           rw [← heq] at hok'; exact hok' f hf)
    all_goals
      simp only [LoopOut.toStepOut, Bool.false_eq_true, ↓reduceDIte] at heq
      first
      | (cases heq; exact hok' f hf)
      | (obtain ⟨_, _, _, _, hc⟩ := stepCold_is_next P s.pc s.hi s.mem
           ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi _ hins
         rw [hc] at heq; cases heq; exact hok' f hf)
  exact hgen _ hs.hins hnext

private theorem safeHaltsIn_stk_lt_usize (P : Prog) :
    ∀ {n : Nat} {s : State}, SafeHaltsIn P n s → ∀ f ∈ s.stk, f.hi.size < USize.size
  | 0, s, .zero hs hdone => by
    obtain ⟨rs, mem, hd⟩ := hdone
    intro f hf
    rw [stepSafe_done_stk_nil hd] at hf
    cases hf
  | n + 1, s, .succ hs hnext => by
    cases hres : stepSafe P s hs with
    | done _ _ =>
      intro f hf
      rw [stepSafe_done_stk_nil hres] at hf
      cases hf
    | next s' =>
      exact stepSafe_next_stk hres (safeHaltsIn_stk_lt_usize P (hnext s' hres))

private theorem poolHaltsIn_of_safeHaltsIn (P : Prog) :
    ∀ {n : Nat} {s : State} {c : LoopCfg},
      SafeHaltsIn P n s → StatePrefix s c → PoolHaltsIn P n c
  | 0, s, c, .zero hs hdone, hsp => by
    obtain ⟨rs, mem, hd⟩ := hdone
    obtain ⟨hc, hmatch⟩ := stepLoop_preserves_prefix hs hsp
    rw [hd] at hmatch
    cases hB : stepLoop P c hc with
    | next _ _ _ _ => rw [hB] at hmatch; exact False.elim hmatch
    | done rsB memB =>
      rw [hB] at hmatch
      exact .zero hc ⟨rsB, memB, hB⟩
  | n + 1, s, c, .succ hs hnext, hsp => by
    obtain ⟨hc, hmatch⟩ := stepLoop_preserves_prefix hs hsp
    refine .succ hc fun pc' hi' mem' ctl' hB => ?_
    rw [hB] at hmatch
    cases hA : stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      exact poolHaltsIn_of_safeHaltsIn P (hnext s' hA) hmatch

public theorem PoolHalts.of_safeHalts {P : Prog} {s : State} (h : SafeHalts P s) :
    PoolHalts P ⟨s.pc, s.hi, s.mem, ⟨s.stk, [], s.retCount, 0⟩⟩ := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, poolHaltsIn_of_safeHaltsIn P hn ?_⟩
  exact ⟨rfl, Frame.BytePrefix.refl (SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
    stackPrefix_refl (safeHaltsIn_stk_lt_usize P hn), rfl, fun _ hx => by cases hx⟩

/-- Fuel-free proof-carrying VM execution loop with unpacked `code := P.code`, `fns := P.fns`,
unboxed loop-carried state + bundled `ctl : CallStk` (`≤ 6` C args in `runSafeLoop___redArg`),
and erased 40-bit BasicAA memory-size invariant `h40 : mem.size < 2 ^ 40`. -/
@[expose] public def runSafeLoop (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (h40 : mem.size < 2 ^ 40)
    (h : PoolHalts P ⟨pc, hi, mem, ctl⟩) : List UInt64 × ByteArray :=
  have hs := h.poolSafe
  have hpc : pc.toNat < code.size := hcode ▸ hs.hpc
  have hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ (code.uget pc hpc) := by
    subst hcode; exact hs.hins
  match hres : stepSafeAux P fns hfns pc hi mem ctl hs.hmem hs.hhi hs.hpool true (fun _ => h40)
      (code.uget pc hpc) hins with
  | .done rs mem' => (rs, mem')
  | .next pc' hi' mem' ctl' =>
    have hres' : stepLoop P ⟨pc, hi, mem, ctl⟩ hs = .next pc' hi' mem' ctl' :=
      (stepLoop40_eq_stepLoop P code hcode fns hfns ⟨pc, hi, mem, ctl⟩ hs h40 hpc hins).symm.trans
        hres
    have h40' : mem'.size < 2 ^ 40 := by
      have hsz := stepLoop_mem_size P ⟨pc, hi, mem, ctl⟩ hs
      rw [hres'] at hsz
      exact hsz.symm ▸ h40
    runSafeLoop P code hcode fns hfns pc' hi' mem' ctl' h40' (h.next hres')
termination_by (⟨⟨pc, hi, mem, ctl⟩, h⟩ : { c : LoopCfg // PoolHalts P c })
decreasing_by exact hres'

private theorem runSafeLoop_eq_slow_in (P : Prog) :
    ∀ {n : Nat} {code : Array Instr} (hcode : code = P.code)
      {fns : Array FnInfo} (hfns : fns = P.fns)
      {s : State} {c : LoopCfg}
      (_hn : SafeHaltsIn P n s) (_ : StatePrefix s c)
      (h40 : c.mem.size < 2 ^ 40) (hc : PoolHalts P c) (h : SafeHalts P s),
      runSafeLoop P code hcode fns hfns c.pc c.hi c.mem c.ctl h40 hc =
      runSafeSlow P s.pc s.hi s.mem s.stk s.retCount h
  | 0, code, hcode, fns, hfns, s, c, .zero hs hdone, hsp, h40, hc, h => by
    subst hcode; subst hfns
    obtain ⟨rs, mem', hd⟩ := hdone
    obtain ⟨hc', hmatch⟩ := stepLoop_preserves_prefix h.safeStep hsp
    have hstepEq := stepLoop40_eq_stepLoop P P.code rfl P.fns rfl c hc.poolSafe h40
      hc.poolSafe.hpc hc.poolSafe.hins
    have hd' : stepSafe P s h.safeStep = .done rs mem' := hd
    rw [runSafeLoop, runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h1L : stepLoop P c hc.poolSafe = .done rs1 mem1 := hstepEq.symm.trans heq1
        have h1L' : stepLoop P c hc' = .done rs1 mem1 := h1L
        rw [heq2, h1L'] at hmatch
        exact Prod.ext hmatch.1 hmatch.2
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have hbad : StepOut.done rs mem' = .next ⟨pc2, hi2, mem2, stk2, rc2⟩ :=
          hd'.symm.trans heq2
        cases hbad
    · next pc1 hi1 mem1 ctl1 heq1 =>
      have h1L' : stepLoop P c hc' = .next pc1 hi1 mem1 ctl1 := hstepEq.symm.trans heq1
      rw [hd', h1L'] at hmatch
      exact False.elim hmatch
  | n + 1, code, hcode, fns, hfns, s, c, .succ hs hnext, hsp, h40, hc, h => by
    subst hcode; subst hfns
    obtain ⟨hc', hmatch⟩ := stepLoop_preserves_prefix h.safeStep hsp
    have hstepEq := stepLoop40_eq_stepLoop P P.code rfl P.fns rfl c hc.poolSafe h40
      hc.poolSafe.hpc hc.poolSafe.hins
    rw [runSafeLoop, runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h1L' : stepLoop P c hc' = .done rs1 mem1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact Prod.ext hmatch.1 hmatch.2
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h1L' : stepLoop P c hc' = .done rs1 mem1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact False.elim hmatch
    · next pc1 hi1 mem1 ctl1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h1L' : stepLoop P c hc' = .next pc1 hi1 mem1 ctl1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact False.elim hmatch
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h1L' : stepLoop P c hc' = .next pc1 hi1 mem1 ctl1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact runSafeLoop_eq_slow_in P rfl rfl (hnext _ heq2) hmatch _ _ (h.next heq2)

/-- `runSafeLoop` agrees identically with `runSafeSlow` (pool + 40-bit mask preserve results). -/
public theorem runSafeLoop_eq_slow (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (h40 : mem.size < 2 ^ 40)
    (hc : PoolHalts P ⟨pc, hi, mem, ⟨stk, [], retCount, 0⟩⟩)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runSafeLoop P code hcode fns hfns pc hi mem ⟨stk, [], retCount, 0⟩ h40 hc =
    runSafeSlow P pc hi mem stk retCount h := by
  obtain ⟨n, hn⟩ := h
  exact runSafeLoop_eq_slow_in P hcode hfns
    (s := ⟨pc, hi, mem, stk, retCount⟩) (c := ⟨pc, hi, mem, ⟨stk, [], retCount, 0⟩⟩) hn
    ⟨rfl, Frame.BytePrefix.refl (SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
      stackPrefix_refl (safeHaltsIn_stk_lt_usize P hn), rfl, fun _ hx => by cases hx⟩
    h40 hc ⟨n, hn⟩

public theorem mem_lt_2p40_of_size_u64 {mem : ByteArray} (hsz : mem.size < USize.size)
    (hlt : mem.size.toUInt64 < (0x10000000000 : UInt64)) : mem.size < 2 ^ 40 := by
  have hlt64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hsz USize.size_le
  rw [UInt64.lt_iff_toNat_lt] at hlt
  have h1 : mem.size.toUInt64.toNat = mem.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
  have h2 : (0x10000000000 : UInt64).toNat = 2 ^ 40 := by decide
  omega

/-- Backward-compatible entry wrapper for `runSafeLoop` (erased `_lo : Unit` argument).
Checks `mem.size < 2^40` (`1 TiB`) once via `UInt64` compare (zero `Nat` bigint allocation,
zero `ByteArray` copy) and dispatches to the hot 6-register-arg `runSafeLoop` with `code := P.code`,
`fns := P.fns`, and an empty initial `ByteArray` frame pool. -/
@[expose, inline] public def runSafe (P : Prog) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  if hlt : mem.size.toUInt64 < (0x10000000000 : UInt64) then
    runSafeLoop P P.code rfl P.fns rfl pc hi mem ⟨stk, [], retCount, 0⟩
      (mem_lt_2p40_of_size_u64 h.safeStep.hmem hlt) (PoolHalts.of_safeHalts h)
  else
    runSafeSlow P pc hi mem stk retCount h

/-- `runSafe` agrees identically with `runSafeSlow` regardless of `mem.size < 2^40`. -/
public theorem runSafe_eq_slow (P : Prog) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runSafe P pc lo hi mem stk retCount h =
    runSafeSlow P pc hi mem stk retCount h := by
  unfold runSafe
  split
  · exact runSafeLoop_eq_slow ..
  · rfl

end VM

end LeanQbe.T.FastInterp
