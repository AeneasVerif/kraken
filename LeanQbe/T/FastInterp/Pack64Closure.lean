/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.CallBank

/-!
# Shared Call-Closure, Relocation & Entry Validators (`LeanQbe.T.FastInterp.Pack64Closure`)

M1-clean (0 proof imports, 0 `unsafe`, 0 `@[extern]`, 0 `partial`) helpers shared across
`Pack64`, `Pack64StdKernel`, `Pack64Float64`, and `Pack64Float64RB64`:
* Entry-PC uniqueness & entry-argument liveness validators (`checkFnEntryUnique`,
  `checkEntryArgsLive`).
* Relocation-invariant call-closure matching (`CanonClosureFn`, `relocInstr`, `relocCallInstr`,
  `collectCallClosure`, `checkCodeSegRelocCall`, `checkCodeSegRelocCallEquiv`).
* Proof-only CPS `Option BankOut` eliminators (`optBankOutDispatch`, `bankOut_cases_opt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Function Entry Uniqueness & Argument Liveness -/

/-- Decidable check that no other function `j ≠ fnIdx` in `P.fns` has code range covering
`entryPc` (ensuring unique function identification at `entryPc`). -/
@[expose] public def checkFnEntryUnique (P : Prog) (fnIdx : Nat) (entryPc : Nat) : Bool :=
  rangeAll 0 P.fns.size fun j =>
    if j == fnIdx then true
    else
      match P.fns[j]? with
      | none => true
      | some f =>
        !(decide (f.entry.toNat ≤ entryPc) && decide (entryPc < f.entry.toNat + f.codeLen.toNat))

/-- Decidable check that all `arity` entry argument slots `0 .. arity - 1` are live at function
`fnIdx`'s entry PC and `fnIdx` uniquely owns its entry PC. -/
@[expose] public def checkEntryArgsLive (P : Prog) (fnIdx : Nat) (arity : Nat) : Bool :=
  match P.fns[fnIdx]? with
  | none => false
  | some fn =>
    let slice := extractSlice P.code fn
    let liveBits := computeLiveHintsBits P.fns fn slice
    let row0 := liveBits.getD 0 #[]
    checkFnEntryUnique P fnIdx fn.entry.toNat &&
    rangeAll 0 arity (fun u => liveBitGet row0 u)

/-! ## 2. Call-Closure BFS, Instruction Relocation & Code-Segment Validators -/

/-- Relocate any intra-function jump/branch target in `ins` by adding `entry`. -/
@[expose] public def relocInstr (entry : UInt32) : Instr → Instr
  | .jmp t => .jmp (entry + t)
  | .jnz c t => .jnz c (entry + t)
  | .jeq a b t => .jeq a b (entry + t)
  | .jne a b t => .jne a b (entry + t)
  | .jult a b t => .jult a b (entry + t)
  | .juge a b t => .juge a b (entry + t)
  | .jeqI a v t => .jeqI a v (entry + t)
  | .jneI a v t => .jneI a v (entry + t)
  | .jtst a v t => .jtst a v (entry + t)
  | .jntst a v t => .jntst a v (entry + t)
  | .jvgt b i t => .jvgt b i (entry + t)
  | .jvge b i t => .jvge b i (entry + t)
  | .jsgt8 a t => .jsgt8 a (entry + t)
  | .jslt8 a t => .jslt8 a (entry + t)
  | .incjlt i lim t => .incjlt i lim (entry + t)
  | ins => ins

/-- Relocate intra-function branch targets by `entry` and `.call` indices via `fnMap`. -/
@[expose] public def relocCallInstr (entry : UInt32) (fnMap : Array UInt32) : Instr → Instr
  | .call c ab rb => .call (fnMap.getD c.toNat c) ab rb
  | ins => relocInstr entry ins

/-- Canonical 0-based function metadata and bytecode slice in a closed call graph. -/
public structure CanonClosureFn where
  arity : UInt16
  retCount : UInt16
  numSlots : UInt16
  code : Array Instr
  deriving DecidableEq, Repr, Inhabited

/-- Fuel-bounded pure BFS collecting the transitive call closure of `root` in `P`
(100% total, zero `partial`). -/
@[expose] public def collectCallClosureAux (P : Prog) : Nat → List Nat → Array Nat → Array Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, j :: rest, seen =>
    if seen.contains j then
      collectCallClosureAux P fuel rest seen
    else
      let seen1 := seen.push j
      let callees : List Nat :=
        match P.fns[j]? with
        | none => []
        | some info =>
          (extractSlice P.code info).toList.filterMap fun ins =>
            match ins with
            | .call c _ _ => if seen1.contains c.toNat then none else some c.toNat
            | _ => none
      collectCallClosureAux P fuel (rest ++ callees) seen1

/-- Collect the transitive call closure starting from `root` in `P`. -/
@[expose] public def collectCallClosure (P : Prog) (root : Nat) : Array Nat :=
  collectCallClosureAux P (P.fns.size * P.fns.size + 1) [root] #[]

/-- Decidable check that `code[entry + idx .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg`. -/
@[expose] public def checkCodeSegRelocCallAux (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size)
    (idx : Nat) : Bool :=
  if h : idx < seg.size then
    (code[entry.toNat + idx]'(by omega) == relocCallInstr entry fnMap (seg[idx]'h)) &&
      checkCodeSegRelocCallAux code entry fnMap seg hle (idx + 1)
  else
    true
termination_by seg.size - idx

/-- Decidable check that `code[entry .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg`. -/
@[expose] public def checkCodeSegRelocCall (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) : Bool :=
  if hle : entry.toNat + seg.size ≤ code.size then
    checkCodeSegRelocCallAux code entry fnMap seg hle 0
  else
    false

private theorem checkCodeSegRelocCallAux_sound (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegRelocCallAux code entry fnMap seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) →
        code[entry.toNat + i]'(by omega) = relocCallInstr entry fnMap (seg[i]'hi)
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegRelocCallAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegRelocCallAux_sound code entry fnMap seg hle (idx + 1) hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegRelocCall_sound {code seg : Array Instr} {entry : UInt32}
    {fnMap : Array UInt32} (h : checkCodeSegRelocCall code entry fnMap seg = true) :
    ∃ hle : entry.toNat + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size),
        code[entry.toNat + i]'(by omega) = relocCallInstr entry fnMap (seg[i]'hi) := by
  unfold checkCodeSegRelocCall at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi =>
      checkCodeSegRelocCallAux_sound code entry fnMap seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

/-- Pointwise canonical instruction equivalence accepting exact matches plus semantics-preserving
RB64 canonicalizations (`cmp 2 d b a 0 ↔ cmp 4 d a b 0`,
`addI d a (0 - imm) m64 ↔ subI d a imm m64`). -/
@[expose] public def relocCallInstrEquiv (actual expected : Instr) : Bool :=
  actual == expected ||
  match expected, actual with
  | .cmp 4 d a b 0, .cmp 2 d' b' a' 0 => d' == d && b' == b && a' == a
  | .subI d a imm m, .addI d' a' imm' m' =>
    m == 0xffffffffffffffff && m' == 0xffffffffffffffff &&
    d' == d && a' == a && imm' == (0 - imm)
  | _, _ => false

/-- Decidable check that `code[entry + idx .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg` modulo `relocCallInstrEquiv`. -/
@[expose] public def checkCodeSegRelocCallEquivAux (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size)
    (idx : Nat) : Bool :=
  if h : idx < seg.size then
    relocCallInstrEquiv (code[entry.toNat + idx]'(by omega))
      (relocCallInstr entry fnMap (seg[idx]'h)) &&
      checkCodeSegRelocCallEquivAux code entry fnMap seg hle (idx + 1)
  else
    true
termination_by seg.size - idx

/-- Decidable check that `code[entry .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg` modulo `relocCallInstrEquiv`. -/
@[expose] public def checkCodeSegRelocCallEquiv (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) : Bool :=
  if hle : entry.toNat + seg.size ≤ code.size then
    checkCodeSegRelocCallEquivAux code entry fnMap seg hle 0
  else
    false

private theorem checkCodeSegRelocCallEquivAux_sound (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegRelocCallEquivAux code entry fnMap seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) →
        relocCallInstrEquiv (code[entry.toNat + i]'(by omega))
          (relocCallInstr entry fnMap (seg[i]'hi)) = true
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegRelocCallEquivAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegRelocCallEquivAux_sound code entry fnMap seg hle (idx + 1)
        hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegRelocCallEquiv_sound {code seg : Array Instr} {entry : UInt32}
    {fnMap : Array UInt32} (h : checkCodeSegRelocCallEquiv code entry fnMap seg = true) :
    ∃ hle : entry.toNat + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size),
        relocCallInstrEquiv (code[entry.toNat + i]'(by omega))
          (relocCallInstr entry fnMap (seg[i]'hi)) = true := by
  unfold checkCodeSegRelocCallEquiv at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi =>
      checkCodeSegRelocCallEquivAux_sound code entry fnMap seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

/-! ## 3. CPS `Option BankOut` Eliminators -/

/-- Dependent CPS eliminator over `Option BankOut` (proof-only helper for CPS specs). -/
@[expose] public def optBankOutDispatch {α : Type} (o : Option BankOut)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α) : α :=
  @Option.casesOn BankOut (fun x => o = x → α) o (fun _ => kFail ())
    (fun b => @BankOut.casesOn (fun y => o = some y → α) b
      (fun rs mem' h => kDone rs mem' h)
      (fun pc' hi' mem' bank' h => kNext pc' hi' mem' bank' h)) rfl

public theorem optBankOutDispatch_none {α : Type} {o : Option BankOut}
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    (h : o = none) :
    kFail () = optBankOutDispatch o kFail kDone kNext := by
  subst h; rfl

public theorem optBankOutDispatch_done {α : Type} {o : Option BankOut}
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    {rs : List UInt64} {mem' : ByteArray} (h : o = some (.done rs mem')) :
    kDone rs mem' h = optBankOutDispatch o kFail kDone kNext := by
  subst h; rfl

public theorem optBankOutDispatch_next {α : Type} {o : Option BankOut}
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (h : o = some (.next pc' hi' mem' bank')) :
    kNext pc' hi' mem' bank' h = optBankOutDispatch o kFail kDone kNext := by
  subst h; rfl

public theorem bankOut_cases_opt {α : Type} {o : Option BankOut} {out : BankOut}
    (hEq : o = some out)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      o = some (.next pc' hi' mem' bank') → α)
    (fD : (rs : List UInt64) → (mem' : ByteArray) → out = .done rs mem' → α)
    (fN : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      out = .next pc' hi' mem' bank' → α)
    (hD : ∀ rs mem' h, fD rs mem' h = kDone rs mem' (hEq.trans (congrArg some h)))
    (hN : ∀ pc' hi' mem' bank' h,
      fN pc' hi' mem' bank' h = kNext pc' hi' mem' bank' (hEq.trans (congrArg some h))) :
    @BankOut.casesOn (fun x => out = x → α) out fD fN rfl =
      optBankOutDispatch o kFail kDone kNext := by
  subst hEq
  cases out with
  | done rs mem' => exact (hD rs mem' rfl).trans (optBankOutDispatch_done kFail kDone kNext rfl)
  | next pc' hi' mem' bank' =>
    exact (hN pc' hi' mem' bank' rfl).trans (optBankOutDispatch_next kFail kDone kNext rfl)

end LeanQbe.T.FastInterp
