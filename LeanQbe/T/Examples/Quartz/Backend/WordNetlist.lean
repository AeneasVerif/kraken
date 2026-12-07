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

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. First-Order Word-Level Operators & `WordModule` -/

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
  deriving DecidableEq, Repr

/-- Result bit width of a `WordOp`. -/
def WordOp.outWidth : WordOp → Nat
  | .const w _ => w
  | .not w _ => w
  | .and w _ _ => w
  | .or w _ _ => w
  | .xor w _ _ => w
  | .add w _ _ => w
  | .sub w _ _ => w
  | .mul w _ _ => w
  | .shl w _ _ _ => w
  | .lshr w _ _ _ => w
  | .ashr w _ _ _ => w
  | .eq _ _ _ => 1
  | .ult _ _ _ => 1
  | .slt _ _ _ => 1
  | .extract _ _ len _ => len
  | .concat w1 w2 _ _ => w1 + w2
  | .zext _ w' _ => w'
  | .sext _ w' _ => w'
  | .rep ew n _ => ew * n
  | .ite w _ _ _ => w

/-- Flat first-order word-level sequential circuit module. -/
structure WordModule (In Reg Out : List Nat) where
  latchReset   : Array LatchReset
  stmts        : Array WordOp
  nextRegSlots : Array Nat
  outSlots     : Array Nat
  badSlots     : Array Nat := #[]

/-- Combinational `WordModule` (`Reg = []`). -/
abbrev WordCombModule (In Out : List Nat) : Type := WordModule In [] Out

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
  match widths[idx]? with
  | some w' => w' == w
  | none => false

/-- Check that all operand references of `op` are in-bounds and width-matched in `widths`. -/
def checkWordOpWf (widths : Array Nat) : WordOp → Bool
  | .const _ _ => true
  | .not w a => checkSlotWidth widths a w
  | .and w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .or w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .xor w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .add w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .sub w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .mul w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .shl w nw a s => checkSlotWidth widths a w && checkSlotWidth widths s nw
  | .lshr w nw a s => checkSlotWidth widths a w && checkSlotWidth widths s nw
  | .ashr w nw a s => checkSlotWidth widths a w && checkSlotWidth widths s nw
  | .eq w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .ult w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .slt w a b => checkSlotWidth widths a w && checkSlotWidth widths b w
  | .extract aw _ _ a => checkSlotWidth widths a aw
  | .concat w1 w2 hi lo => checkSlotWidth widths hi w1 && checkSlotWidth widths lo w2
  | .zext aw _ a => checkSlotWidth widths a aw
  | .sext aw _ a => checkSlotWidth widths a aw
  | .rep ew _ a => checkSlotWidth widths a ew
  | .ite w c t f =>
    checkSlotWidth widths c 1 && checkSlotWidth widths t w && checkSlotWidth widths f w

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
  match checkWordOpsWf (In ++ Reg).toArray m.stmts.toList with
  | none => false
  | some widths =>
    (m.nextRegSlots.size == Reg.length) &&
    (m.outSlots.size == Out.length) &&
    checkSlotsList widths m.nextRegSlots Reg 0 &&
    checkSlotsList widths m.outSlots Out 0 &&
    checkBadSlots widths m.badSlots.toList

/-! ## 3. Direct First-Order `BitVec` Step, Trace & Safety Semantics -/

/-- Append an `HVec V ws` onto a flat heterogeneous slot array. -/
def pushHVec {V : Nat → Type} :
    {ws : List Nat} → HVec V ws → Array (Σ w : Nat, V w) → Array (Σ w : Nat, V w)
  | [], (), acc => acc
  | w :: _, (x, xs), acc => pushHVec xs (acc.push ⟨w, x⟩)

/-- Look up slot `idx` with expected width `w` as a `BitVec w` (defaulting to `0#w`). -/
def lookupBv (env : Array (Σ w : Nat, BitVec w)) (w idx : Nat) : BitVec w :=
  match env[idx]? with
  | some ⟨w', v⟩ => if h : w' = w then h ▸ v else 0#w
  | none => 0#w

/-- Evaluate a single `WordOp` directly on concrete `BitVec`s in `env`. -/
def evalWordOp (env : Array (Σ w : Nat, BitVec w)) : (op : WordOp) → BitVec op.outWidth
  | .const _ val => val
  | .not w a => ~~~(lookupBv env w a)
  | .and w a b => lookupBv env w a &&& lookupBv env w b
  | .or w a b => lookupBv env w a ||| lookupBv env w b
  | .xor w a b => lookupBv env w a ^^^ lookupBv env w b
  | .add w a b => lookupBv env w a + lookupBv env w b
  | .sub w a b => lookupBv env w a - lookupBv env w b
  | .mul w a b => lookupBv env w a * lookupBv env w b
  | .shl w nw a s => lookupBv env w a <<< lookupBv env nw s
  | .lshr w nw a s => lookupBv env w a >>> lookupBv env nw s
  | .ashr w nw a s => BitVec.sshiftRight' (lookupBv env w a) (lookupBv env nw s)
  | .eq w a b => if lookupBv env w a == lookupBv env w b then 1#1 else 0#1
  | .ult w a b => if lookupBv env w a < lookupBv env w b then 1#1 else 0#1
  | .slt w a b => if BitVec.slt (lookupBv env w a) (lookupBv env w b) then 1#1 else 0#1
  | .extract aw lo len a => (lookupBv env aw a).extractLsb' lo len
  | .concat w1 w2 hi lo => lookupBv env w1 hi ++ lookupBv env w2 lo
  | .zext aw w' a => (lookupBv env aw a).setWidth w'
  | .sext aw w' a => (lookupBv env aw a).signExtend w'
  | .rep ew n a => BitVec.replicate n (lookupBv env ew a)
  | .ite w c t f => if lookupBv env 1 c == 1#1 then lookupBv env w t else lookupBv env w f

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

/-! ## 4. Trace & `SeqCircuit` Correspondence Lemmas -/

namespace WordModule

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
        packBits (m.stateAt s0 tr t)
  | 0 => rfl
  | t + 1 => by
    change (m.toSeqCircuit piConsts).nextState (packBits (tr t))
      (Cec.Seq.stateAt (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t) = _
    rw [toSeqCircuit_stateAt m piConsts s0 tr t, stateAt_succ]
    simp [toSeqCircuit, unpackBits_packBits]

theorem toSeqCircuit_runTrace_snd {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (piConsts : List (Nat × Bool)) (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) :
    (Cec.Seq.runTrace (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t).2 =
      packBits (m.runTrace s0 tr t).2 := by
  change (m.toSeqCircuit piConsts).outFn (packBits (tr t))
    (Cec.Seq.stateAt (m.toSeqCircuit piConsts) (packBits s0) (fun k => packBits (tr k)) t) = _
  rw [toSeqCircuit_stateAt, runTrace_snd]
  simp [toSeqCircuit, unpackBits_packBits]

theorem checkWf_latchReset_size {In Reg Out : List Nat} {m : WordModule In Reg Out}
    (hwf : m.checkWf = true) : m.latchReset.size = Reg.sum := by
  unfold checkWf at hwf
  rw [Bool.and_eq_true, beq_iff_eq] at hwf
  exact hwf.1

end WordModule

end

end LeanQbe.T.Examples.Quartz.Backend
