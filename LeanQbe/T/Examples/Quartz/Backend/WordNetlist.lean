/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack

/-!
# First-Order Flat Word-Level Circuit IR & Trace Semantics (`Quartz.Backend.WordNetlist`)

Defines the flat topological word-level circuit representation (`WordOp`, `WordModule`) linking
flattened `Quartz` hardware specifications directly to binary AIGER 1.0/1.9 and `Cec.Seq`:
- `WordOp`, `WordOp.outWidth`, `WordModule In Reg Out`, `WordCombModule In Out`:
  array-backed topological DAG over input slots `0 .. In.length - 1`, register slots
  `In.length .. In.length + Reg.length - 1`, and statement slots `In.length + Reg.length + k`,
  with per-bit `latchReset : Array LatchReset` and 1-bit safety property `badSlots : Array Nat`.
- `WordModule.checkWf`: total decidable Boolean structural & width validator.
- `WordModule.step`, `evalComb`, `initOk`, `stateAt`, `runTrace`, `evalBad`, `badAt`,
  `BadReachableAt`, `Safe`, and `toSeqCircuit` (+ `toSeqCircuit_stateAt`,
  `toSeqCircuit_runTrace_snd`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. First-Order Word-Level Operators & `WordModule` -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- One word-level DAG operation referencing earlier slots by 0-based index. -/
inductive WordOp where
  | const (w : Nat) (val : BitVec w)
  | not (w : Nat) (a : Nat)
  | and (w : Nat) (a b : Nat)
  | or (w : Nat) (a b : Nat)
  | xor (w : Nat) (a b : Nat)
  | add (w : Nat) (a b : Nat)
  | sub (w : Nat) (a b : Nat)
  | mul (w : Nat) (a b : Nat)
  | shl (w nw : Nat) (a s : Nat)
  | lshr (w nw : Nat) (a s : Nat)
  | ashr (w nw : Nat) (a s : Nat)
  | eq (w : Nat) (a b : Nat)
  | ult (w : Nat) (a b : Nat)
  | slt (w : Nat) (a b : Nat)
  | extract (aw lo len : Nat) (a : Nat)
  | concat (w1 w2 : Nat) (hi lo : Nat)
  | zext (aw w' : Nat) (a : Nat)
  | sext (aw w' : Nat) (a : Nat)
  | rep (ew n : Nat) (a : Nat)
  | ite (w : Nat) (c t f : Nat)

end

/-- Result bit width of a `WordOp`. -/
def WordOp.outWidth (op : WordOp) : Nat :=
  WordOp.casesOn op
    (fun w _ => w)
    (fun w _ => w)
    (fun w _ _ => w)
    (fun w _ _ => w)
    (fun w _ _ => w)
    (fun w _ _ => w)
    (fun w _ _ => w)
    (fun w _ _ => w)
    (fun w _ _ _ => w)
    (fun w _ _ _ => w)
    (fun w _ _ _ => w)
    (fun _ _ _ => 1)
    (fun _ _ _ => 1)
    (fun _ _ _ => 1)
    (fun _ _ len _ => len)
    (fun w1 w2 _ _ => w1 + w2)
    (fun _ w' _ => w')
    (fun _ w' _ => w')
    (fun ew n _ => ew * n)
    (fun w _ _ _ => w)

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- Flat first-order word-level sequential circuit module. -/
structure WordModule (In Reg Out : List Nat) where
  latchReset   : Array LatchReset
  stmts        : Array WordOp
  nextRegSlots : Array Nat
  outSlots     : Array Nat
  badSlots     : Array Nat := #[]

end

/-- Combinational `WordModule` (`Reg = []`). -/
abbrev WordCombModule (In Out : List Nat) : Type := WordModule In [] Out

namespace WordModule

/-- Construct a combinational `WordCombModule`. -/
def ofComb {In Out : List Nat}
    (stmts : Array WordOp) (outSlots : Array Nat) (badSlots : Array Nat := #[]) :
    WordCombModule In Out where
  latchReset := #[]
  stmts := stmts
  nextRegSlots := #[]
  outSlots := outSlots
  badSlots := badSlots

end WordModule

/-! ## 2. Decidable Structural & Width Validator (`WordModule.checkWf`) -/

/-- Check that slot `idx` exists in `widths` with exact bit width `w`. -/
def checkSlotWidth (widths : Array Nat) (idx w : Nat) : Bool :=
  Option.casesOn widths[idx]? false fun w' => w' == w

/-- Check that all operand references of `op` are in-bounds and width-matched in `widths`. -/
def checkWordOpWf (widths : Array Nat) (op : WordOp) : Bool :=
  WordOp.casesOn op
    (fun _ _ => true)
    (fun w a => checkSlotWidth widths a w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w nw a s => checkSlotWidth widths a w && checkSlotWidth widths s nw)
    (fun w nw a s => checkSlotWidth widths a w && checkSlotWidth widths s nw)
    (fun w nw a s => checkSlotWidth widths a w && checkSlotWidth widths s nw)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun w a b => checkSlotWidth widths a w && checkSlotWidth widths b w)
    (fun aw _ _ a => checkSlotWidth widths a aw)
    (fun w1 w2 hi lo => checkSlotWidth widths hi w1 && checkSlotWidth widths lo w2)
    (fun aw _ a => checkSlotWidth widths a aw)
    (fun aw _ a => checkSlotWidth widths a aw)
    (fun ew _ a => checkSlotWidth widths a ew)
    (fun w c t f =>
      checkSlotWidth widths c 1 && checkSlotWidth widths t w && checkSlotWidth widths f w)

/-- Fold `checkWordOpWf` over a statement list, growing the width table. -/
def checkWordOpsWf (widths : Array Nat) : List WordOp → Option (Array Nat)
  | [] => some widths
  | op :: rest =>
    if checkWordOpWf widths op then
      checkWordOpsWf (widths.push op.outWidth) rest
    else
      none

/-- Check that `slots` entries `k ..` match `ws` widths in `widths`. -/
def checkSlotsList (widths : Array Nat) (slots : Array Nat) : List Nat → Nat → Bool
  | [], _ => true
  | w :: ws, k =>
    checkSlotWidth widths (slots.getD k 0) w && checkSlotsList widths slots ws (k + 1)

/-- Check that every bad-state property slot has width `1` in `widths`. -/
def checkBadSlots (widths : Array Nat) : List Nat → Bool
  | [] => true
  | s :: rest => checkSlotWidth widths s 1 && checkBadSlots widths rest

/-- Total decidable structural & width validator for a `WordModule`. -/
def WordModule.checkWf {In Reg Out : List Nat} (m : WordModule In Reg Out) : Bool :=
  (m.latchReset.size == Reg.sum) &&
  Option.casesOn (checkWordOpsWf (In ++ Reg).toArray m.stmts.toList) false fun widths =>
    (m.nextRegSlots.size == Reg.length) &&
    (m.outSlots.size == Out.length) &&
    checkSlotsList widths m.nextRegSlots Reg 0 &&
    checkSlotsList widths m.outSlots Out 0 &&
    checkBadSlots widths m.badSlots.toList

/-! ## 3. Direct First-Order `BitVec` Step, Trace & Safety Semantics -/

/-- Append an `HVec V ws` onto a flat heterogeneous slot array. -/
def pushHVec {V : Nat → Type} :
    {ws : List Nat} → HVec V ws → Array (Σ w : Nat, V w) → Array (Σ w : Nat, V w)
  | [], _, acc => acc
  | w :: _, xs, acc => pushHVec xs.2 (acc.push ⟨w, xs.1⟩)

/-- Look up slot `idx` with expected width `w` as a `BitVec w` (defaulting to `0#w`). -/
def lookupBv (env : Array (Σ w : Nat, BitVec w)) (w idx : Nat) : BitVec w :=
  Option.casesOn env[idx]? 0#w fun p => if h : p.1 = w then h ▸ p.2 else 0#w

/-- Evaluate a single `WordOp` directly on concrete `BitVec`s in `env`. -/
def evalWordOp (env : Array (Σ w : Nat, BitVec w)) (op : WordOp) : BitVec op.outWidth :=
  WordOp.casesOn (motive := fun op => BitVec op.outWidth) op
    (fun _ val => val)
    (fun w a => ~~~(lookupBv env w a))
    (fun w a b => lookupBv env w a &&& lookupBv env w b)
    (fun w a b => lookupBv env w a ||| lookupBv env w b)
    (fun w a b => lookupBv env w a ^^^ lookupBv env w b)
    (fun w a b => lookupBv env w a + lookupBv env w b)
    (fun w a b => lookupBv env w a - lookupBv env w b)
    (fun w a b => lookupBv env w a * lookupBv env w b)
    (fun w nw a s => lookupBv env w a <<< lookupBv env nw s)
    (fun w nw a s => lookupBv env w a >>> lookupBv env nw s)
    (fun w nw a s => BitVec.sshiftRight' (lookupBv env w a) (lookupBv env nw s))
    (fun w a b => if lookupBv env w a == lookupBv env w b then 1#1 else 0#1)
    (fun w a b => if lookupBv env w a < lookupBv env w b then 1#1 else 0#1)
    (fun w a b => if BitVec.slt (lookupBv env w a) (lookupBv env w b) then 1#1 else 0#1)
    (fun aw lo len a => (lookupBv env aw a).extractLsb' lo len)
    (fun w1 w2 hi lo => lookupBv env w1 hi ++ lookupBv env w2 lo)
    (fun aw w' a => (lookupBv env aw a).setWidth w')
    (fun aw w' a => (lookupBv env aw a).signExtend w')
    (fun ew n a => BitVec.replicate n (lookupBv env ew a))
    (fun w c t f => if lookupBv env 1 c == 1#1 then lookupBv env w t else lookupBv env w f)

/-- Fold `evalWordOp` over a list of `WordOp`s on concrete `BitVec` values. -/
def evalWordOps (env : Array (Σ w : Nat, BitVec w)) :
    List WordOp → Array (Σ w : Nat, BitVec w)
  | [] => env
  | op :: rest => evalWordOps (env.push ⟨op.outWidth, evalWordOp env op⟩) rest

/-- Read a `BitVecs ws` tuple from concrete `env` according to `slots`. -/
def readHVecBv (env : Array (Σ w : Nat, BitVec w)) (slots : Array Nat) :
    (ws : List Nat) → Nat → BitVecs ws
  | [], _ => ()
  | w :: ws, k => (lookupBv env w (slots.getD k 0), readHVecBv env slots ws (k + 1))

namespace WordModule

/-- Evaluated slot environment after running all `stmts` on `(ins, regs)`. -/
def evalEnv {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) : Array (Σ w : Nat, BitVec w) :=
  evalWordOps (pushHVec regs (pushHVec ins #[])) m.stmts.toList

/-- Single-cycle `BitVec` step function returning `(nextRegs, outputs)`. -/
def step {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) : BitVecs Reg × BitVecs Out :=
  let env1 := m.evalEnv ins regs
  (readHVecBv env1 m.nextRegSlots Reg 0, readHVecBv env1 m.outSlots Out 0)

/-- Combinational evaluation (`Reg = []`) computing outputs directly from inputs. -/
def evalComb {In Out : List Nat} (m : WordCombModule In Out)
    (ins : BitVecs In) : BitVecs Out :=
  (m.step ins ()).2

/-- Register-reset validity predicate on concrete register values. -/
def initOk {In Reg Out : List Nat} (m : WordModule In Reg Out) (s : BitVecs Reg) : Prop :=
  latchResetsMatch m.latchReset (packBits s)

/-- Register state at cycle `t` starting from `s0` under input stream `tr`. -/
def stateAt {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) : Nat → BitVecs Reg
  | 0 => s0
  | t + 1 => (m.step (tr t) (m.stateAt s0 tr t)).1

/-- Alias for `stateAt`: register state after `k` cycles. -/
abbrev stepN {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (k : Nat) : BitVecs Reg :=
  m.stateAt s0 tr k

/-- Multi-cycle trace execution returning `(state, outputs)` at cycle `t`. -/
def runTrace {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) : BitVecs Reg × BitVecs Out :=
  let st := m.stateAt s0 tr t
  (st, (m.step (tr t) st).2)

/-- Single-cycle evaluation of 1-bit bad-state property `prop`
(`true` iff `badSlots[prop] = 1#1`). -/
def evalBad {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) (prop : Nat) : Bool :=
  lookupBv (m.evalEnv ins regs) 1 (m.badSlots.getD prop 0) == 1#1

/-- Multi-cycle evaluation of 1-bit bad-state property `prop` at cycle `t` along `(s0, tr)`. -/
def badAt {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (prop : Nat) (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) : Bool :=
  m.evalBad (tr t) (m.stateAt s0 tr t) prop

/-- Bad property `prop` fires at cycle `k` from some reset-valid initial state `s0`. -/
def BadReachableAt {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (prop k : Nat) : Prop :=
  prop < m.badSlots.size ∧
  ∃ (s0 : BitVecs Reg) (tr : Nat → BitVecs In),
    m.initOk s0 ∧ m.badAt prop s0 tr k = true

/-- Unbounded safety of property `prop`: `badAt` is `false` at every cycle from reset. -/
def Safe {In Reg Out : List Nat} (m : WordModule In Reg Out) (prop : Nat) : Prop :=
  ∀ (k : Nat) (s0 : BitVecs Reg) (tr : Nat → BitVecs In),
    m.initOk s0 → m.badAt prop s0 tr k = false

/-- Bit-level `Cec.Seq.SeqCircuit` denotation of a `WordModule` (with optional PI constants). -/
def toSeqCircuit {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (piConsts : List (Nat × Bool) := []) : SeqCircuit where
  nIn := In.sum
  nOut := Out.sum
  nReg := Reg.sum
  initOk s := latchResetsMatch m.latchReset s
  assume inp _ := ∀ c ∈ piConsts, (h : c.1 < In.sum) → inp ⟨c.1, h⟩ = c.2
  nextState inp st := packBits (m.step (unpackBits inp) (unpackBits st)).1
  outFn inp st := packBits (m.step (unpackBits inp) (unpackBits st)).2
  blackboxes := []

end WordModule

end

public section

/-! ## 4. Non-Exposed `WordOp` Instances & Trace / `SeqCircuit` Lemmas -/

private def WordOp.toKey (op : WordOp) : Nat × Nat × Nat × Nat × Nat :=
  WordOp.casesOn op
    (fun w v => (0, w, v.toNat, 0, 0))
    (fun w a => (1, w, a, 0, 0))
    (fun w a b => (2, w, a, b, 0))
    (fun w a b => (3, w, a, b, 0))
    (fun w a b => (4, w, a, b, 0))
    (fun w a b => (5, w, a, b, 0))
    (fun w a b => (6, w, a, b, 0))
    (fun w a b => (7, w, a, b, 0))
    (fun w nw a s => (8, w, nw, a, s))
    (fun w nw a s => (9, w, nw, a, s))
    (fun w nw a s => (10, w, nw, a, s))
    (fun w a b => (11, w, a, b, 0))
    (fun w a b => (12, w, a, b, 0))
    (fun w a b => (13, w, a, b, 0))
    (fun aw lo len a => (14, aw, lo, len, a))
    (fun w1 w2 hi lo => (15, w1, w2, hi, lo))
    (fun aw w' a => (16, aw, w', a, 0))
    (fun aw w' a => (17, aw, w', a, 0))
    (fun ew n a => (18, ew, n, a, 0))
    (fun w c t f => (19, w, c, t, f))

private noncomputable def WordOp.ofKey (k : Nat × Nat × Nat × Nat × Nat) : WordOp :=
  let t := k.1; let a := k.2.1; let b := k.2.2.1; let c := k.2.2.2.1; let d := k.2.2.2.2
  if t == 0 then .const a (BitVec.ofNat a b)
  else if t == 1 then .not a b
  else if t == 2 then .and a b c
  else if t == 3 then .or a b c
  else if t == 4 then .xor a b c
  else if t == 5 then .add a b c
  else if t == 6 then .sub a b c
  else if t == 7 then .mul a b c
  else if t == 8 then .shl a b c d
  else if t == 9 then .lshr a b c d
  else if t == 10 then .ashr a b c d
  else if t == 11 then .eq a b c
  else if t == 12 then .ult a b c
  else if t == 13 then .slt a b c
  else if t == 14 then .extract a b c d
  else if t == 15 then .concat a b c d
  else if t == 16 then .zext a b c
  else if t == 17 then .sext a b c
  else if t == 18 then .rep a b c
  else .ite a b c d

private theorem WordOp.ofKey_toKey (op : WordOp) : WordOp.ofKey op.toKey = op := by
  cases op with
  | const w val =>
    dsimp only [toKey, ofKey]
    exact congrArg (WordOp.const w)
      (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt val.isLt)))
  | _ => rfl

private theorem WordOp.eq_of_toKey_eq {a b : WordOp} (h : a.toKey = b.toKey) : a = b := by
  rw [← WordOp.ofKey_toKey a, ← WordOp.ofKey_toKey b, h]

private theorem WordOp.ne_of_toKey_ne {a b : WordOp} (h : a.toKey ≠ b.toKey) : a ≠ b :=
  fun hab => h (congrArg WordOp.toKey hab)

def WordOp.decEq (a b : WordOp) : Decidable (a = b) :=
  if h : a.toKey = b.toKey then isTrue (WordOp.eq_of_toKey_eq h)
  else isFalse (WordOp.ne_of_toKey_ne h)

instance instDecidableEqWordOp : DecidableEq WordOp := WordOp.decEq

private def WordOp.tagName (op : WordOp) : String :=
  WordOp.casesOn op
    (fun _ _ => "const") (fun _ _ => "not") (fun _ _ _ => "and") (fun _ _ _ => "or")
    (fun _ _ _ => "xor") (fun _ _ _ => "add") (fun _ _ _ => "sub") (fun _ _ _ => "mul")
    (fun _ _ _ _ => "shl") (fun _ _ _ _ => "lshr") (fun _ _ _ _ => "ashr")
    (fun _ _ _ => "eq") (fun _ _ _ => "ult") (fun _ _ _ => "slt")
    (fun _ _ _ _ => "extract") (fun _ _ _ _ => "concat") (fun _ _ _ => "zext")
    (fun _ _ _ => "sext") (fun _ _ _ => "rep") (fun _ _ _ _ => "ite")

def WordOp.reprPrec (op : WordOp) (p : Nat) : Std.Format :=
  let (_, a, b, c, d) := op.toKey
  Repr.addAppParen (.text s!"WordOp.{op.tagName} {a} {b} {c} {d}") p

instance instReprWordOp : Repr WordOp := ⟨WordOp.reprPrec⟩

theorem WordOp.const.injEq (w : Nat) (val : BitVec w) (w_1 : Nat) (val_1 : BitVec w_1) :
    (WordOp.const w val = WordOp.const w_1 val_1) = (w = w_1 ∧ val ≍ val_1) :=
  propext ⟨fun h => WordOp.noConfusion h fun h1 h2 => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => by subst h1; cases h2; rfl⟩

namespace WordModule

/-- Construct a `WordModule` from a word-level `ResetSpec Reg`. -/
def ofResetSpec {In Reg Out : List Nat}
    (initRegs : ResetSpec Reg) (stmts : Array WordOp)
    (nextRegSlots outSlots : Array Nat) (badSlots : Array Nat := #[]) :
    WordModule In Reg Out where
  latchReset := initRegs.toLatchResets
  stmts := stmts
  nextRegSlots := nextRegSlots
  outSlots := outSlots
  badSlots := badSlots

@[simp] theorem stateAt_zero {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) :
    m.stateAt s0 tr 0 = s0 := rfl

@[simp] theorem stateAt_succ {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) :
    m.stateAt s0 tr (t + 1) = (m.step (tr t) (m.stateAt s0 tr t)).1 := rfl

@[simp] theorem runTrace_fst {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) :
    (m.runTrace s0 tr t).1 = m.stateAt s0 tr t := rfl

@[simp] theorem runTrace_snd {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) :
    (m.runTrace s0 tr t).2 = (m.step (tr t) (m.stateAt s0 tr t)).2 := rfl

theorem ofResetSpec_initOk {In Reg Out : List Nat}
    (initRegs : ResetSpec Reg) (stmts : Array WordOp)
    (nextRegSlots outSlots badSlots : Array Nat) (s : BitVecs Reg) :
    (ofResetSpec (In := In) (Out := Out) initRegs stmts nextRegSlots outSlots badSlots).initOk s ↔
      ResetSpec.Matches initRegs s := by
  unfold initOk ofResetSpec
  dsimp only
  rw [ResetSpec.toLatchResets_initOk, unpackBits_packBits]

theorem toSeqCircuit_initOk_packBits {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (piConsts : List (Nat × Bool)) (s : BitVecs Reg) :
    (m.toSeqCircuit piConsts).initOk (packBits s) ↔ m.initOk s :=
  Iff.rfl

theorem toSeqCircuit_stateAt {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (piConsts : List (Nat × Bool)) (s0 : BitVecs Reg) (tr : Nat → BitVecs In) :
    ∀ t : Nat,
      Cec.Seq.stateAt (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t =
        packBits (m.stateAt s0 tr t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (m.toSeqCircuit piConsts).nextState (packBits (tr t))
      (Cec.Seq.stateAt (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t) = _
    rw [ih, stateAt_succ]
    dsimp only [toSeqCircuit]
    rw [unpackBits_packBits, unpackBits_packBits]

theorem toSeqCircuit_runTrace_snd {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (piConsts : List (Nat × Bool)) (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) :
    (Cec.Seq.runTrace (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t).2 =
      packBits (m.runTrace s0 tr t).2 := by
  change (m.toSeqCircuit piConsts).outFn (packBits (tr t))
    (Cec.Seq.stateAt (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t) = _
  rw [toSeqCircuit_stateAt, runTrace_snd]
  dsimp only [toSeqCircuit]
  rw [unpackBits_packBits, unpackBits_packBits]

theorem checkWf_latchReset_size {In Reg Out : List Nat} {m : WordModule In Reg Out}
    (hwf : m.checkWf = true) : m.latchReset.size = Reg.sum := by
  unfold checkWf at hwf
  rw [Bool.and_eq_true, beq_iff_eq] at hwf
  exact hwf.1

end WordModule

end

end LeanQbe.T.Examples.Quartz.Backend
