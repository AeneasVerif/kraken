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

public theorem callee_slice_ok (callee : FnInfo)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat) :
    Frame.SliceOk (Frame.initRegs callee.numSlots) 0 callee.arity := by
  have hsz : (Frame.initRegs callee.numSlots).size = callee.numSlots.toNat * 8 :=
    Frame.initRegs_size callee.numSlots
  have hns : callee.numSlots.toNat < 65536 := callee.numSlots.toBitVec.isLt
  have h0 : (0 : UInt16).toNat = 0 := rfl
  refine ⟨by rw [h0]; omega, fun i hi => ?_⟩
  rw [hsz, h0, Nat.zero_add]
  omega

/-- Cold `call` transition helper (keeps `List` / `initRegs` allocation out of hot loop). -/
@[expose, noinline] public def execCall (P : Prog)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hfn : fnIdx.toNat < P.fns.size)
    (harg : Frame.SliceOk hi argBase (P.fns[fnIdx.toNat]).arity)
    (har : (P.fns[fnIdx.toNat]).arity.toNat ≤ (P.fns[fnIdx.toNat]).numSlots.toNat) : StepOut :=
  have hfn' : fnIdx.toUSize.toNat < P.fns.size := by rw [u32_toUSize_toNat]; exact hfn
  let callee := P.fns.uget fnIdx.toUSize hfn'
  have hcallee : callee = P.fns[fnIdx.toNat] := by
    change P.fns[fnIdx.toUSize.toNat] = P.fns[fnIdx.toNat]
    congr 1
  let hi0 := Frame.initRegs callee.numSlots
  have hdst : Frame.SliceOk hi0 0 callee.arity :=
    callee_slice_ok callee (hcallee ▸ har)
  have hsrc : Frame.SliceOk hi argBase callee.arity := hcallee ▸ harg
  let hi' := Frame.copySlice hi argBase hi0 0 callee.arity
    hsrc hdst hhi (Frame.initRegs_lt_usize callee.numSlots)
  let saved : SavedFrame := ⟨pc + 1, hi, retBase, retCount⟩
  .next ⟨callee.entry.toUSize, hi', mem, saved :: stk, callee.retCount⟩

/-- Cold `ret` transition helper (keeps `List UInt64` boxing out of hot loop). -/
@[expose, noinline] public def execRet
    (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (resBase : Slot)
    (hhi : hi.size < USize.size)
    (hres : Frame.SliceOk hi resBase retCount)
    (hstk : match stk with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount) :
    StepOut :=
  match hstkEq : stk with
  | [] => .done (Frame.readSlice hi resBase retCount hres hhi) mem
  | saved :: rest =>
    have hs : saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount := by
      simpa [hstkEq] using hstk
    let hi' := Frame.copySlice hi resBase saved.hi saved.retBase retCount
      hres hs.2 hhi hs.1
    .next ⟨saved.pc, hi', mem, rest, saved.retCount⟩

/-- Cold instruction handler (`@[noinline]`) taking unboxed state fields so `runSafeLoop` never
allocates a boxed `VM.State` on the hot dispatch path. -/
@[expose, noinline] public def stepCold (P : Prog)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (_hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    (ins : Instr) → InstrSafe P ⟨pc, hi, mem, stk, retCount⟩ ins → StepOut
  | .ashr d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalAshr n m va vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .rotl d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalRotl n m va vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .rotr d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalRotr n m va vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .rotlI d a amt n m, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalRotlI amt n m va) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .rotrI d a amt n m, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalRotrI amt n m va) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .udiv d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (va / vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .sdiv d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (((sext64 sh va / sext64 sh vb).toUInt64) &&& m) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .urem d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (va % vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .srem d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (((sext64 sh va % sext64 sh vb).toUInt64) &&& m) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .udiv0 d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (if vb == 0 then 0 else va / vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .sdiv0 d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalSdiv0 sh m va vb) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .clz d a sh, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (clz64 va - sh.toUInt64) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .ctz d a n, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalCtz n va) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .popcnt d a, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (popcnt64 va) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | .bswap d a sh, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (bswap64 va >>> sh.toUInt64) h.1 hhi
    .next ⟨pc + 1, hi', mem, stk, retCount⟩
  | _, _ => .next ⟨pc, hi, mem, stk, retCount⟩

/-- Flat instruction dispatch on an already-fetched `Instr` (keeps `Instr` non-dependent for proofs
and inlines cleanly into `stepSafe` / `runSafeLoop`, routing rare cold ops through
`@[noinline] stepCold`, keeping `addc`/`subb`/`umulw`/`smulw` hot & unboxed, sharing `set1`/`set2`
and `doSt4`/`doSt8` join points, and applying the 40-bit BasicAA store mask when
`mask40 = true`). -/
@[expose, always_inline] public def stepSafeAux (P : Prog) (s : State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (mask40 : Bool) (h40 : mask40 = true → s.mem.size < 2 ^ 40)
    (ins : Instr) (hins : InstrSafe P s ins) : StepOut :=
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk s.hi d) : StepOut :=
    let hi' := Frame.set s.hi d v hd hhi
    .next ⟨s.pc + 1, hi', s.mem, s.stk, s.retCount⟩
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk s.hi d0) (hd1 : Frame.SlotOk s.hi d1) : StepOut :=
    let hi1 := Frame.set s.hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = s.hi.size := Frame.set_size s.hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    let hi2 := Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)
    .next ⟨s.pc + 1, hi2, s.mem, s.stk, s.retCount⟩
  let doSt2 (addr v : UInt64) (hm : addr.toUSize.toNat + 1 < s.mem.size) : StepOut :=
    let mem' :=
      if h : mask40 = true then st2Mask40 s.mem addr.toUSize v hm hmem (h40 h)
      else st2 s.mem addr.toUSize v hm hmem
    .next ⟨s.pc + 1, s.hi, mem', s.stk, s.retCount⟩
  let doSt4 (addr v : UInt64) (hm : addr.toUSize.toNat + 3 < s.mem.size) : StepOut :=
    let mem' :=
      if h : mask40 = true then st4Mask40 s.mem addr.toUSize v hm hmem (h40 h)
      else st4 s.mem addr.toUSize v hm hmem
    .next ⟨s.pc + 1, s.hi, mem', s.stk, s.retCount⟩
  let doSt8 (addr v : UInt64) (hm : addr.toUSize.toNat + 7 < s.mem.size) : StepOut :=
    let mem' :=
      if h : mask40 = true then st8Mask40 s.mem addr.toUSize v hm hmem (h40 h)
      else st8 s.mem addr.toUSize v hm hmem
    .next ⟨s.pc + 1, s.hi, mem', s.stk, s.retCount⟩
  match ins, hins with
  | .addM d a b m, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d ((va + vb) &&& m) h.1
  | .subM d a b m, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d ((va - vb) &&& m) h.1
  | .mulM d a b m, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d ((va * vb) &&& m) h.1
  | .negM d a m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d ((0 - va) &&& m) h.1
  | .and d a b, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d (va &&& vb) h.1
  | .or d a b, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d (va ||| vb) h.1
  | .xor d a b, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d (va ^^^ vb) h.1
  | .notM d a m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d ((~~~va) &&& m) h.1
  | .shlM d a b n m, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d ((va <<< (vb % n.toUInt64)) &&& m) h.1
  | .lshr d a b n, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d (va >>> (vb % n.toUInt64)) h.1
  | .addI d a imm m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d ((va + imm) &&& m) h.1
  | .subI d a imm m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d ((va - imm) &&& m) h.1
  | .mulI d a imm m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d ((va * imm) &&& m) h.1
  | .andI d a imm, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (va &&& imm) h.1
  | .orI d a imm, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (va ||| imm) h.1
  | .xorI d a imm, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (va ^^^ imm) h.1
  | .shlI d a amt m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d ((va <<< amt.toUInt64) &&& m) h.1
  | .lshrI d a amt, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (va >>> amt.toUInt64) h.1
  | .ashrI d a amt sh m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (vmEvalAshrI amt sh m va) h.1
  | .mov d a, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d va h.1
  | .movI d imm, h =>
    set1 d imm h
  | .cmp o d a b sh, h =>
    let va := Frame.get s.hi a h.2.1 hhi
    let vb := Frame.get s.hi b h.2.2 hhi
    set1 d (vmEvalCmp o sh va vb) h.1
  | .cmpI o d a imm sh, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (vmEvalCmp o sh va imm) h.1
  | .select d c a b, h =>
    let vc := Frame.get s.hi c h.2.1 hhi
    let va := Frame.get s.hi a h.2.2.1 hhi
    let vb := Frame.get s.hi b h.2.2.2 hhi
    set1 d (if vc != 0 then va else vb) h.1
  | .zext d a, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d va h.1
  | .sext d a sh m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (vmEvalSext sh m va) h.1
  | .trunc d a m, h =>
    let va := Frame.get s.hi a h.2 hhi
    set1 d (va &&& m) h.1
  | .addc d0 d1 a b c n m, h =>
    let va := Frame.get s.hi a h.2.2.1 hhi
    let vb := Frame.get s.hi b h.2.2.2.1 hhi
    let vc := Frame.get s.hi c h.2.2.2.2 hhi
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
    let va := Frame.get s.hi a h.2.2.1 hhi
    let vb := Frame.get s.hi b h.2.2.2.1 hhi
    let vc := Frame.get s.hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let r0 := (va - vb - cin) &&& m
    let r1 : UInt64 :=
      (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .umulw d0 d1 a b n m, h =>
    let va := Frame.get s.hi a h.2.2.1 hhi
    let vb := Frame.get s.hi b h.2.2.2 hhi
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
    let va := Frame.get s.hi a h.2.2.1 hhi
    let vb := Frame.get s.hi b h.2.2.2 hhi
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
    let addr := Frame.get s.hi a h.2.1 hhi
    let v := (ld1 s.mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m
    set1 d v h.1
  | .ld2 d a m, h =>
    let addr := Frame.get s.hi a h.2.1 hhi
    let v := (ld2 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ld4 d a m, h =>
    let addr := Frame.get s.hi a h.2.1 hhi
    let v := (ld4 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ld8 d a m, h =>
    let addr := Frame.get s.hi a h.2.1 hhi
    let v := (ld8 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ldBool d a, h =>
    let addr := Frame.get s.hi a h.2.1 hhi
    let v := ld1 s.mem addr.toUSize (h.2.2 hhi h.2.1).1
    set1 d v h.1
  | .st1 v a, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let addr := Frame.get s.hi a h.2.1 hhi
    let mem' := st1 s.mem addr.toUSize vv (h.2.2 hhi h.2.1)
    .next ⟨s.pc + 1, s.hi, mem', s.stk, s.retCount⟩
  | .st2 v a, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let addr := Frame.get s.hi a h.2.1 hhi
    doSt2 addr vv (h.2.2 hhi h.2.1)
  | .st4 v a, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let addr := Frame.get s.hi a h.2.1 hhi
    doSt4 addr vv (h.2.2 hhi h.2.1)
  | .st8 v a, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let addr := Frame.get s.hi a h.2.1 hhi
    doSt8 addr vv (h.2.2 hhi h.2.1)
  | .jmp tgt, _ =>
    .next ⟨tgt.toUSize, s.hi, s.mem, s.stk, s.retCount⟩
  | .jnz c tgt, h =>
    let vc := Frame.get s.hi c h hhi
    .next ⟨if vc != 0 then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .call fnIdx argBase retBase, h =>
    execCall P s.pc s.hi s.mem s.stk s.retCount fnIdx argBase retBase
      hhi h.1 (h.2 h.1).1 (h.2 h.1).2
  | .ret resBase, h =>
    execRet s.hi s.mem s.stk s.retCount resBase hhi h.1 h.2
  | .trap, h =>
    False.elim h
  | .ld4x d b i disp m, h =>
    let vb := Frame.get s.hi b h.2.1 hhi
    let vi := Frame.get s.hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    let v := (ld4 s.mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m
    set1 d v h.1
  | .st4x v b i disp, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let vb := Frame.get s.hi b h.2.1 hhi
    let vi := Frame.get s.hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    doSt4 addr vv (h.2.2.2 hhi h.2.1 h.2.2.1)
  | .ld1x d b i disp m, h =>
    let vb := Frame.get s.hi b h.2.1 hhi
    let vi := Frame.get s.hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let v := (ld1 s.mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) &&& m
    set1 d v h.1
  | .st1x v b i disp, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let vb := Frame.get s.hi b h.2.1 hhi
    let vi := Frame.get s.hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let mem' := st1 s.mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)
    .next ⟨s.pc + 1, s.hi, mem', s.stk, s.retCount⟩
  | .ld8d d b disp m, h =>
    let vb := Frame.get s.hi b h.2.1 hhi
    let addr := vb + disp
    let v := (ld8 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .st8d v b disp, h =>
    let vv := Frame.get s.hi v h.1 hhi
    let vb := Frame.get s.hi b h.2.1 hhi
    let addr := vb + disp
    doSt8 addr vv (h.2.2 hhi h.2.1)
  | .jeq a b tgt, h =>
    let va := Frame.get s.hi a h.1 hhi
    let vb := Frame.get s.hi b h.2 hhi
    .next ⟨if va == vb then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .jne a b tgt, h =>
    let va := Frame.get s.hi a h.1 hhi
    let vb := Frame.get s.hi b h.2 hhi
    .next ⟨if va != vb then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .jult a b tgt, h =>
    let va := Frame.get s.hi a h.1 hhi
    let vb := Frame.get s.hi b h.2 hhi
    .next ⟨if va < vb then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .juge a b tgt, h =>
    let va := Frame.get s.hi a h.1 hhi
    let vb := Frame.get s.hi b h.2 hhi
    .next ⟨if vb ≤ va then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .jeqI a imm tgt, h =>
    let va := Frame.get s.hi a h hhi
    .next ⟨if va == imm then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .jneI a imm tgt, h =>
    let va := Frame.get s.hi a h hhi
    .next ⟨if va != imm then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩
  | .jtst a imm tgt, h =>
    let va := Frame.get s.hi a h hhi
    .next ⟨if (va &&& imm) != 0 then tgt.toUSize else s.pc + 1,
      s.hi, s.mem, s.stk, s.retCount⟩
  | .jntst a imm tgt, h =>
    let va := Frame.get s.hi a h hhi
    .next ⟨if (va &&& imm) == 0 then tgt.toUSize else s.pc + 1,
      s.hi, s.mem, s.stk, s.retCount⟩
  | .jvgt b i tgt, h =>
    let vb := Frame.get s.hi b h.1 hhi
    let vi := Frame.get s.hi i h.2.1 hhi
    let v := ld1 s.mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next ⟨if v - 1 < 0x7f then tgt.toUSize else s.pc + 1,
      s.hi, s.mem, s.stk, s.retCount⟩
  | .jvge b i tgt, h =>
    let vb := Frame.get s.hi b h.1 hhi
    let vi := Frame.get s.hi i h.2.1 hhi
    let v := ld1 s.mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next ⟨if (v &&& 0x80) == 0 then tgt.toUSize else s.pc + 1,
      s.hi, s.mem, s.stk, s.retCount⟩
  | .jsgt8 a tgt, h =>
    let va := Frame.get s.hi a h hhi
    .next ⟨if (va &&& 0xff) - 1 < 0x7f then tgt.toUSize else s.pc + 1,
      s.hi, s.mem, s.stk, s.retCount⟩
  | .jslt8 a tgt, h =>
    let va := Frame.get s.hi a h hhi
    .next ⟨if (va &&& 0x80) != 0 then tgt.toUSize else s.pc + 1,
      s.hi, s.mem, s.stk, s.retCount⟩
  | .incjlt i lim tgt, h =>
    let vi := Frame.get s.hi i h.1 hhi + 1
    let hi' := Frame.set s.hi i vi h.1 hhi
    have hsz' : hi'.size = s.hi.size := Frame.set_size s.hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next ⟨if vi < vlim then tgt.toUSize else s.pc + 1, hi', s.mem, s.stk, s.retCount⟩
  | ins, h => stepCold P s.pc s.hi s.mem s.stk s.retCount hmem hhi ins h

/-- Flat single-step VM transition (`@[noinline]`, used in proofs and the cold `≥ 1 TiB` fallback;
the hot `runSafeLoop` inlines `stepSafeAux` directly with `mask40 := true` and unpacked
`code := P.code`). -/
@[expose, noinline] public def stepSafe (P : Prog) (s : State) (hs : SafeStep P s) : StepOut :=
  stepSafeAux P s hs.hmem hs.hhi false (fun h => Bool.noConfusion h)
    (P.code.uget s.pc hs.hpc) hs.hins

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

private theorem stepCold_mem_size (P : Prog) (s : State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (ins : Instr) (hins : InstrSafe P s ins) :
    match stepCold P s.pc s.hi s.mem s.stk s.retCount hmem hhi ins hins with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size := by
  cases ins <;> rfl

private theorem stepSafeAux_mem_size (P : Prog) (s : State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (ins : Instr) (hins : InstrSafe P s ins) :
    match stepSafeAux P s hmem hhi false (fun h => Bool.noConfusion h) ins hins with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size := by
  cases ins
  case ret =>
    rcases s with ⟨pc, hi, mem, stk, retCount⟩
    cases stk <;> rfl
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
      first | rfl | exact stepCold_mem_size P s hmem hhi _ hins

/-- Every safe concrete VM step (`VM.stepSafe`) preserves linear memory `ByteArray.size`
(covering all hot arms, superinstructions, and `VM.stepCold`). -/
public theorem stepSafe_mem_size (P : Prog) (s : State) (hs : SafeStep P s) :
    match stepSafe P s hs with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size :=
  stepSafeAux_mem_size P s hs.hmem hs.hhi (P.code.uget s.pc hs.hpc) hs.hins

private theorem stepSafeAux_mask40_eq (P : Prog) (s : State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (h40 : s.mem.size < 2 ^ 40) (ins : Instr) (hins : InstrSafe P s ins) :
    stepSafeAux P s hmem hhi true (fun _ => h40) ins hins =
    stepSafeAux P s hmem hhi false (fun h => Bool.noConfusion h) ins hins := by
  cases ins <;> dsimp only [stepSafeAux] <;>
    simp only [↓reduceDIte, Bool.false_eq_true] <;>
    first
    | rfl
    | exact False.elim hins
    | (rw [st2Mask40_eq_st2])
    | (rw [st4Mask40_eq_st4])
    | (rw [st8Mask40_eq_st8])

public theorem stepSafe40_eq_stepSafe (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (s : State) (hs : SafeStep P s) (h40 : s.mem.size < 2 ^ 40)
    (hpc : s.pc.toNat < code.size) (hins : InstrSafe P s (code.uget s.pc hpc)) :
    stepSafeAux P s hs.hmem hs.hhi true (fun _ => h40) (code.uget s.pc hpc) hins =
    stepSafe P s hs := by
  subst hcode
  exact stepSafeAux_mask40_eq P s hs.hmem hs.hhi h40 (P.code.uget s.pc hs.hpc) hs.hins

/-! ## 4. Constructive Halting Predicate & Fuel-Free `runSafeLoop` / `runSafe` -/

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

/-- Fuel-free proof-carrying VM execution loop with unpacked `code := P.code`, unboxed
loop-carried state, hot unboxed `umulw`/`smulw`/`addc`/`subb`, and erased 40-bit BasicAA
memory-size invariant `h40 : mem.size < 2 ^ 40`. -/
@[expose] public def runSafeLoop (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h40 : mem.size < 2 ^ 40)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  have hs := h.safeStep
  have hpc : pc.toNat < code.size := hcode ▸ hs.hpc
  have hins : InstrSafe P ⟨pc, hi, mem, stk, retCount⟩ (code.uget pc hpc) := by
    subst hcode; exact hs.hins
  match hres : stepSafeAux P ⟨pc, hi, mem, stk, retCount⟩ hs.hmem hs.hhi true (fun _ => h40)
      (code.uget pc hpc) hins with
  | .done rs mem' => (rs, mem')
  | .next ⟨pc', hi', mem', stk', retCount'⟩ =>
    have hres' : stepSafe P ⟨pc, hi, mem, stk, retCount⟩ hs =
        .next ⟨pc', hi', mem', stk', retCount'⟩ :=
      (stepSafe40_eq_stepSafe P code hcode ⟨pc, hi, mem, stk, retCount⟩ hs h40 hpc hins).symm.trans
        hres
    have h40' : mem'.size < 2 ^ 40 := by
      have hsz := stepSafe_mem_size P ⟨pc, hi, mem, stk, retCount⟩ hs
      rw [hres'] at hsz
      exact hsz.symm ▸ h40
    runSafeLoop P code hcode pc' hi' mem' stk' retCount' h40' (h.next hres')
termination_by (⟨⟨pc, hi, mem, stk, retCount⟩, h⟩ : { s : State // SafeHalts P s })
decreasing_by exact hres'

private theorem runSafeLoop_eq_slow_in (P : Prog) :
    ∀ {n : Nat} {code : Array Instr} (hcode : code = P.code)
      {pc : USize} {hi mem : ByteArray} {stk : List SavedFrame} {retCount : UInt16}
      (_hn : SafeHaltsIn P n ⟨pc, hi, mem, stk, retCount⟩)
      (h40 : mem.size < 2 ^ 40) (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩),
      runSafeLoop P code hcode pc hi mem stk retCount h40 h =
      runSafeSlow P pc hi mem stk retCount h
  | 0, code, hcode, pc, hi, mem, stk, retCount, .zero hs hdone, h40, h => by
    subst hcode
    obtain ⟨rs, mem', hd⟩ := hdone
    have hstepEq := stepSafe40_eq_stepSafe P P.code rfl ⟨pc, hi, mem, stk, retCount⟩
      h.safeStep h40 h.safeStep.hpc h.safeStep.hins
    have hd' : stepSafe P ⟨pc, hi, mem, stk, retCount⟩ h.safeStep = .done rs mem' := hd
    rw [runSafeLoop, runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h12 : StepOut.done rs1 mem1 = .done rs2 mem2 := heq1.symm.trans (hstepEq.trans heq2)
        cases h12; rfl
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h12 : StepOut.done rs1 mem1 = .next ⟨pc2, hi2, mem2, stk2, rc2⟩ :=
          heq1.symm.trans (hstepEq.trans heq2)
        cases h12
    · next pc1 hi1 mem1 stk1 rc1 heq1 =>
      have hbad : StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs mem' :=
        heq1.symm.trans (hstepEq.trans hd')
      cases hbad
  | n + 1, code, hcode, pc, hi, mem, stk, retCount, .succ hs hnext, h40, h => by
    subst hcode
    have hstepEq := stepSafe40_eq_stepSafe P P.code rfl ⟨pc, hi, mem, stk, retCount⟩
      h.safeStep h40 h.safeStep.hpc h.safeStep.hins
    rw [runSafeLoop, runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h12 : StepOut.done rs1 mem1 = .done rs2 mem2 := heq1.symm.trans (hstepEq.trans heq2)
        cases h12; rfl
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h12 : StepOut.done rs1 mem1 = .next ⟨pc2, hi2, mem2, stk2, rc2⟩ :=
          heq1.symm.trans (hstepEq.trans heq2)
        cases h12
    · next pc1 hi1 mem1 stk1 rc1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h12 : StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs2 mem2 :=
          heq1.symm.trans (hstepEq.trans heq2)
        cases h12
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h12 : StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ =
            .next ⟨pc2, hi2, mem2, stk2, rc2⟩ :=
          heq1.symm.trans (hstepEq.trans heq2)
        cases h12
        exact runSafeLoop_eq_slow_in P rfl (hnext _ heq2) _ (h.next heq2)

/-- `runSafeLoop` agrees identically with `runSafeSlow` (40-bit BasicAA mask is an identity). -/
public theorem runSafeLoop_eq_slow (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (h40 : mem.size < 2 ^ 40) (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runSafeLoop P code hcode pc hi mem stk retCount h40 h =
    runSafeSlow P pc hi mem stk retCount h := by
  obtain ⟨n, hn⟩ := h
  exact runSafeLoop_eq_slow_in P hcode hn h40 ⟨n, hn⟩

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
zero `ByteArray` copy) and dispatches to the hot 40-bit-masked `runSafeLoop` with `code := P.code`
unpacked as a loop arg. -/
@[expose, inline] public def runSafe (P : Prog) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  if hlt : mem.size.toUInt64 < (0x10000000000 : UInt64) then
    runSafeLoop P P.code rfl pc hi mem stk retCount
      (mem_lt_2p40_of_size_u64 h.safeStep.hmem hlt) h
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
