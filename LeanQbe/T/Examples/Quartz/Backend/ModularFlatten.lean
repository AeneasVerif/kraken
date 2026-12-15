/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# Modular Blackbox-Call Quartz Flattener & `W2AG` v1 Codec (`Quartz.Backend.ModularFlatten`)

Design Q-B Step 1 (`<= std3`, `0` `sorry`, `0` warnings, `0` ISA/Kissat/Attest imports):
flattens modular `QFns` / `QSeqModule` hierarchies into an acyclic first-order word-level
call graph (`ModWordPkg`) **without ever inlining child module bodies or bitblasting in Lean's
kernel**:

1. **Modular Word-Level Call-Graph IR (`ModWordOp`, `ModWordFn`, `ModWordPkg`):**
   Extends `WordOp` with non-recursive acyclic module calls `call calleeIdx inW outW argSlot`
   (`calleeIdx < myIdx`), decidable validator `ModWordPkg.checkWf`, and structurally sound
   evaluator `ModWordPkg.evalFn` / `ModWordPkg.evalFnW`.
2. **Blackbox-Call Flattener (`flattenModQFnsOpt`, `flattenModQFns`, `flattenModQSeq`):**
   - Reuses `Flatten.{canonicalizeSlot, flattenUnop, flattenBinop, flattenGet, flattenUpd}` via
     `liftWordFlat` (`0` duplicated BitVec/QPath/Either proofs).
   - For each `.letFn` bound to `some calleeIdx`, emits `.call calleeIdx fa.size fb.size argSlot`
     without touching the child body.
   - For `none` entries (including unused grandchild `.letFn`s introduced by nested `bindQFns`),
     binds a lazy local inline-memo closure — never evaluated unless called!
3. **O(1) Compositional Soundness (`flattenModQFns_sound`, `flattenModQSeq_sound`,
   `calleesOk_bindQFns`):**
   Proves bit-exact agreement between `pkg.evalFn` and `QFns.interp` / `QSeqModule.stepFn` under
   `QType.pack`, with `calleesOk_bindQFns` discharging nested `bindQFns` glue in `O(1)` per child.
4. **Deterministic `W2AG` v1 Binary Wire Codec (`encodeModWordFnSized`, `encodeModWordFnBA`,
   `encodeModWordPkg`, `parseModWordPkg`):**
   Self-delimiting little-endian `u32` encoding of `ModWordFn` / `ModWordPkg`, enabling
   per-module `.olean`-cached `rfl` certificates concatenated in `O(k)` via
   `FastEncode.sbConcatList`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz

/-! ## 1. Modular Word-Level Call-Graph IR (`ModWordOp`, `ModWordFn`, `ModWordPkg`) -/

@[expose] public section

/-- First-order word-level DAG statement extended with non-recursive acyclic module calls. -/
inductive ModWordOp where
  | prim (op : WordOp)
  | call (calleeIdx inW outW argSlot : Nat)
  deriving DecidableEq, Repr

/-- Result bit width of a `ModWordOp`. -/
def ModWordOp.outWidth : ModWordOp → Nat
  | .prim op => op.outWidth
  | .call _ _ outW _ => outW

/-- One compiled modular function (`slot 0` = packed input `BitVec inW`, `stmts` topological). -/
structure ModWordFn where
  inW     : Nat
  outW    : Nat
  stmts   : Array ModWordOp
  outSlot : Nat
  deriving DecidableEq, Repr

instance : Inhabited ModWordFn where
  default := { inW := 0, outW := 0, stmts := #[], outSlot := 0 }

/-- Acyclic package of modular functions (`calleeIdx < myIdx` for every `call` in `fns[myIdx]`). -/
structure ModWordPkg where
  fns : Array ModWordFn
  deriving DecidableEq, Repr, Inhabited

/-- Check that a single `ModWordOp` in `pkg.fns[myIdx]` is well-formed and acyclic. -/
def checkModWordOpWf (pkg : ModWordPkg) (myIdx : Nat) (widths : Array Nat) : ModWordOp → Bool
  | .prim op => checkWordOpWf widths op
  | .call c inW outW argSlot =>
      decide (c < myIdx) &&
      checkSlotWidth widths argSlot inW &&
      match pkg.fns[c]? with
      | some cf => (cf.inW == inW) && (cf.outW == outW)
      | none => false

/-- Fold `checkModWordOpWf` over a statement list, growing the slot width table. -/
def checkModWordOpsWf (pkg : ModWordPkg) (myIdx : Nat) (widths : Array Nat) :
    List ModWordOp → Option (Array Nat)
  | [] => some widths
  | op :: rest =>
      if checkModWordOpWf pkg myIdx widths op then
        checkModWordOpsWf pkg myIdx (widths.push op.outWidth) rest
      else
        none

/-- Decidable structural & acyclicity validator for `pkg.fns[myIdx]`. -/
def ModWordFn.checkWf (pkg : ModWordPkg) (myIdx : Nat) (f : ModWordFn) : Bool :=
  match checkModWordOpsWf pkg myIdx #[f.inW] f.stmts.toList with
  | none => false
  | some widths => checkSlotWidth widths f.outSlot f.outW

/-- Decidable package-wide validator checking every function `0 .. pkg.fns.size - 1`. -/
def ModWordPkg.checkWf (pkg : ModWordPkg) : Bool :=
  (List.range pkg.fns.size).all fun i =>
    match pkg.fns[i]? with
    | some f => f.checkWf pkg i
    | none => false

/-- Evaluate a list of `ModWordOp`s given a callee evaluator `evalCallee`. -/
def evalModWordOpsWith (pkg : ModWordPkg)
    (evalCallee : (c : Nat) → BitVec (pkg.fns.getD c default).inW →
      BitVec (pkg.fns.getD c default).outW)
    (myIdx : Nat) (env : Array (Σ w : Nat, BitVec w)) :
    List ModWordOp → Array (Σ w : Nat, BitVec w)
  | [] => env
  | .prim op :: rest =>
      evalModWordOpsWith pkg evalCallee myIdx (env.push ⟨op.outWidth, evalWordOp env op⟩) rest
  | .call c inW outW argSlot :: rest =>
      let v : BitVec outW :=
        if c < myIdx then
          let cf := pkg.fns.getD c default
          let argBv : BitVec cf.inW := (lookupBv env inW argSlot).setWidth cf.inW
          (evalCallee c argBv).setWidth outW
        else
          0#outW
      evalModWordOpsWith pkg evalCallee myIdx (env.push ⟨outW, v⟩) rest

/-- Fuel-indexed structural helper for `ModWordPkg.evalFn` (zero `_unsafe_rec`). -/
def ModWordPkg.evalFnAux (pkg : ModWordPkg) :
    Nat → (idx : Nat) → BitVec (pkg.fns.getD idx default).inW →
    BitVec (pkg.fns.getD idx default).outW
  | 0, idx, _ => 0#(pkg.fns.getD idx default).outW
  | fuel + 1, idx, inp =>
    let f := pkg.fns.getD idx default
    let env0 : Array (Σ w : Nat, BitVec w) := #[⟨f.inW, inp⟩]
    let evalC (c : Nat) (v : BitVec (pkg.fns.getD c default).inW) :
        BitVec (pkg.fns.getD c default).outW :=
      if c < idx then pkg.evalFnAux fuel c v else 0#(pkg.fns.getD c default).outW
    let env1 := evalModWordOpsWith pkg evalC idx env0 f.stmts.toList
    lookupBv env1 f.outW f.outSlot

/-- Denotational evaluator of a `ModWordPkg` (structural recursion on fuel `idx + 1`,
since every valid call satisfies `calleeIdx < idx`). -/
def ModWordPkg.evalFn (pkg : ModWordPkg) (idx : Nat)
    (inp : BitVec (pkg.fns.getD idx default).inW) :
    BitVec (pkg.fns.getD idx default).outW :=
  pkg.evalFnAux (idx + 1) idx inp

/-- Width-explicit cast-free wrapper around `ModWordPkg.evalFn` (equals `pkg.evalFn` directly
whenever `(pkg.fns.getD idx default).inW = inW` and `.outW = outW`). -/
def ModWordPkg.evalFnW (pkg : ModWordPkg) (idx inW outW : Nat) (inp : BitVec inW) :
    BitVec outW :=
  (pkg.evalFn idx (inp.setWidth (pkg.fns.getD idx default).inW)).setWidth outW

/-! ## 2. Blackbox-Call Modular Flattener (`flattenModQFnsOpt`, `flattenModQFns`) -/

/-- Append-only SSA builder for `ModWordOp`s with `(fnId, argSlot)` memoization for local
inlined helpers. -/
structure ModFlatBuilder where
  stmtsRev : List ModWordOp := []
  nextSlot : Nat := 0
  nextFnId : Nat := 0
  callMemo : List ((Nat × Nat) × Nat) := []
  deriving DecidableEq, Repr

/-- PHOAS `fn` instantiation for modular flattening. -/
abbrev QModFn (_a _b : QType) : Type := ModFlatBuilder → Nat → ModFlatBuilder × Nat

namespace ModFlatBuilder

def init (numInitialSlots : Nat) : ModFlatBuilder where
  stmtsRev := []
  nextSlot := numInitialSlots
  nextFnId := 0
  callMemo := []

def emit (b : ModFlatBuilder) (op : ModWordOp) : ModFlatBuilder × Nat :=
  ({ b with stmtsRev := op :: b.stmtsRev, nextSlot := b.nextSlot + 1 }, b.nextSlot)

def emitPrim (b : ModFlatBuilder) (op : WordOp) : ModFlatBuilder × Nat :=
  b.emit (.prim op)

def allocFnId (b : ModFlatBuilder) : ModFlatBuilder × Nat :=
  ({ b with nextFnId := b.nextFnId + 1 }, b.nextFnId)

def lookupMemo (b : ModFlatBuilder) (fnId argSlot : Nat) : Option Nat :=
  match b.callMemo.find? (fun entry => entry.1.1 == fnId && entry.1.2 == argSlot) with
  | some (_, resSlot) => some resSlot
  | none => none

def insertMemo (b : ModFlatBuilder) (fnId argSlot resSlot : Nat) : ModFlatBuilder :=
  { b with callMemo := ((fnId, argSlot), resSlot) :: b.callMemo }

def toStmts (b : ModFlatBuilder) : Array ModWordOp :=
  b.stmtsRev.reverse.toArray

end ModFlatBuilder

/-- Lift any pure `WordOp` flattener (`canonicalizeSlot`, `flattenUnop`, `flattenBinop`,
`flattenGet`, `flattenUpd`) into `ModFlatBuilder` with zero code duplication. -/
def liftWordFlat (f : FlatBuilder → FlatBuilder × Nat) (b : ModFlatBuilder) :
    ModFlatBuilder × Nat :=
  let (fb1, resSlot) := f (FlatBuilder.init b.nextSlot)
  ({ b with stmtsRev := fb1.stmtsRev.map ModWordOp.prim ++ b.stmtsRev
          , nextSlot := fb1.nextSlot }, resSlot)

/-- Lower a combinational `QExpr QSlot QModFn t` into `ModFlatBuilder`. -/
def flattenModExpr : {t : QType} → QExpr QSlot QModFn t → ModFlatBuilder → ModFlatBuilder × Nat
  | t, .const c, b => b.emitPrim (.const t.size (t.pack c))
  | _, .var slot, b => (b, slot)
  | t, .get p r idx, b =>
      let (b1, rSlot) := flattenModExpr r b
      let (b2, idxSlot) := flattenModExpr idx b1
      liftWordFlat (fun fb => flattenGet p t fb rSlot idxSlot) b2
  | _, .unop op e1, b =>
      let (b1, s1) := flattenModExpr e1 b
      liftWordFlat (fun fb => flattenUnop op fb s1) b1
  | _, .binop op e1 e2, b =>
      let (b1, s1) := flattenModExpr e1 b
      let (b2, s2) := flattenModExpr e2 b1
      liftWordFlat (fun fb => flattenBinop op fb s1 s2) b2
  | t, .ite cond e1 e2, b =>
      let (b1, cSlot) := flattenModExpr cond b
      let (b2, s1) := flattenModExpr e1 b1
      let (b3, s2) := flattenModExpr e2 b2
      b3.emitPrim (.ite t.size cSlot s1 s2)
  | _, .call f arg, b =>
      let (b1, argSlot) := flattenModExpr arg b
      f b1 argSlot

/-- Lower an extended `QEExpr QSlot QModFn t` into `ModFlatBuilder`. -/
def flattenModEExpr : {t : QType} → QEExpr QSlot QModFn t → ModFlatBuilder → ModFlatBuilder × Nat
  | _, .ret e, b => flattenModExpr e b
  | _, .letE _ a body, b =>
      let (b1, aSlot) := flattenModExpr a b
      flattenModEExpr (body aSlot) b1
  | _, .bind _ a body, b =>
      let (b1, aSlot) := flattenModEExpr a b
      flattenModEExpr (body aSlot) b1
  | t, .ite cond a e2, b =>
      let (b1, cSlot) := flattenModExpr cond b
      let (b2, s1) := flattenModEExpr a b1
      let (b3, s2) := flattenModEExpr e2 b2
      b3.emitPrim (.ite t.size cSlot s1 s2)
  | t, .case (l := l) (r := r) scrut onL onR, b =>
      let s := max l.size r.size
      let totSz := 1 + s
      let (b1, scrutSlot) := flattenModExpr scrut b
      let (b2, tagSlot) := b1.emitPrim (.extract totSz s 1 scrutSlot)
      let (b3, lRawSlot) := b2.emitPrim (.extract totSz 0 l.size scrutSlot)
      let (b4, lSlot) := liftWordFlat (fun fb => canonicalizeSlot l fb lRawSlot) b3
      let (b5, rRawSlot) := b4.emitPrim (.extract totSz 0 r.size scrutSlot)
      let (b6, rSlot) := liftWordFlat (fun fb => canonicalizeSlot r fb rRawSlot) b5
      let (b7, lRes) := flattenModEExpr (onL lSlot) b6
      let (b8, rRes) := flattenModEExpr (onR rSlot) b7
      b8.emitPrim (.ite t.size tagSlot rRes lRes)
  | _, .upd (t := t) p idx s v, b =>
      let (b1, idxSlot) := flattenModExpr idx b
      let (b2, sSlot) := flattenModExpr s b1
      let (b3, vSlot) := flattenModExpr v b2
      liftWordFlat (fun fb => flattenUpd p t fb sSlot idxSlot vSlot) b3

/-- Lower a `QFns QSlot QModFn a b` telescope using optional external callee bindings:
- `some c :: rest`: bind `.letFn` as a blackbox `.call c fa.size fb.size argSlot` (NEVER touches
  the child body!),
- `none :: rest` or `[]`: bind `.letFn` as a lazy local inline-memo closure (never evaluated if
  unused, e.g. grandchild helpers inside nested `bindQFns`!). -/
def flattenModFnsAt {a b : QType} :
    List (Option Nat) → QFns QSlot QModFn a b → ModFlatBuilder → Nat → ModFlatBuilder × Nat
  | some c :: restIds, .letFn (fa := fa) (fb := fb) _ _ _ cont, b0, rootArgSlot =>
      let callFn : QModFn fa fb := fun bCall argSlot =>
        bCall.emit (.call c fa.size fb.size argSlot)
      flattenModFnsAt restIds (cont callFn) b0 rootArgSlot
  | none :: restIds, .letFn _ _ body cont, b0, rootArgSlot =>
      let (b1, fnId) := b0.allocFnId
      let flatFn : QModFn _ _ := fun bCall argSlot =>
        match bCall.lookupMemo fnId argSlot with
        | some resSlot => (bCall, resSlot)
        | none =>
            let (bAfter, resSlot) := flattenModEExpr (body argSlot) bCall
            (bAfter.insertMemo fnId argSlot resSlot, resSlot)
      flattenModFnsAt restIds (cont flatFn) b1 rootArgSlot
  | [], .letFn _ _ body cont, b0, rootArgSlot =>
      let (b1, fnId) := b0.allocFnId
      let flatFn : QModFn _ _ := fun bCall argSlot =>
        match bCall.lookupMemo fnId argSlot with
        | some resSlot => (bCall, resSlot)
        | none =>
            let (bAfter, resSlot) := flattenModEExpr (body argSlot) bCall
            (bAfter.insertMemo fnId argSlot resSlot, resSlot)
      flattenModFnsAt [] (cont flatFn) b1 rootArgSlot
  | _, .retFn _ _ body, b0, rootArgSlot =>
      flattenModEExpr (body rootArgSlot) b0

/-- Blackbox-call flattener for a `QFns` with optional callee mask `callees : List (Option Nat)`.
Slot `0` is packed input `BitVec a.size`; canonicalizes asymmetric `Either` inputs only when
`a.hasNoPadding == false`. -/
def flattenModQFnsOpt {a b : QType} (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b) : ModWordFn :=
  let b0 := ModFlatBuilder.init 1
  let (b1, inSlot) := liftWordFlat (fun fb => canonicalizeSlot a fb 0) b0
  let (b2, outSlot) := flattenModFnsAt callees (fs QSlot QModFn) b1 inSlot
  { inW := a.size, outW := b.size, stmts := b2.toStmts, outSlot := outSlot }

/-- Blackbox-call flattener for a `QFns` whose leading `.letFn`s bind external already-flattened
callees `calleeIds : List Nat` (NEVER unfolds child bodies!). -/
def flattenModQFns {a b : QType} (calleeIds : List Nat)
    (fs : ∀ var fn, QFns var fn a b) : ModWordFn :=
  flattenModQFnsOpt (calleeIds.map some) fs

/-- Blackbox-call flattener for a sequential `QSeqModule In State Out`, flattening `m.step`
(`(State, In) → (State, Out)`) without unfolding child modules. -/
def flattenModQSeq {In State Out : QType} (callees : List (Option Nat))
    (m : QSeqModule In State Out) : ModWordFn :=
  flattenModQFnsOpt callees m.step

/-- Count leading `.letFn` binders of a `QFns` telescope without evaluating any body. -/
def QFns.letFnCount {var : QType → Type} {fn : QType → QType → Type} {a b : QType}
    (dummyFn : ∀ {x y : QType}, fn x y) : QFns var fn a b → Nat
  | .retFn _ _ _ => 0
  | .letFn _ _ _ cont => 1 + QFns.letFnCount dummyFn (cont dummyFn)

/-- Convenience mask for one `bindQFns sub cont` child: skips `sub`'s internal `letFn`s with
`none` (never evaluated!) and binds `sub`'s final entry point to `some calleeIdx`. -/
def bindCallee {fa fb : QType} (sub : ∀ var fn, QFns var fn fa fb) (calleeIdx : Nat) :
    List (Option Nat) :=
  List.replicate (QFns.letFnCount (fun b _ => (b, 0)) (sub QSlot QModFn)) none ++ [some calleeIdx]

/-- Callee-agreement specification walking the `.letFn` spine alongside `callees`:
- `some c :: rest`: `c < myIdx`, `pkg.fns[c]? = some cf` with matching `(inW, outW)`, and
  `pkg.evalFnW c fa.size fb.size (fa.pack v) = fb.pack (body v).interp` for all `v : fa.interp`,
- `none :: rest` / `[]` / `.retFn`: zero callee obligation (inlined locally if ever called). -/
def CalleesOk (pkg : ModWordPkg) (myIdx : Nat) :
    {a b : QType} → List (Option Nat) → QFns QType.interp QType.interpFn a b → Prop
  | _, _, [], _ => True
  | _, _, _ :: _, .retFn _ _ _ => True
  | _, _, none :: rest, .letFn _ _ body cont =>
      CalleesOk pkg myIdx rest (cont fun v => (body v).interp)
  | _, _, some c :: rest, .letFn (fa := fa) (fb := fb) _ _ body cont =>
      c < myIdx ∧
      (∃ cf : ModWordFn, pkg.fns[c]? = some cf ∧ cf.inW = fa.size ∧ cf.outW = fb.size) ∧
      (∀ v : fa.interp,
        pkg.evalFnW c fa.size fb.size (fa.pack v) = fb.pack (body v).interp) ∧
      CalleesOk pkg myIdx rest (cont fun v => (body v).interp)

end

/-! ## 3. Modular Flattening Soundness & Well-Formedness Proofs (`<= std3`) -/

public section

private theorem evalModWordOpsWith_congr_lt (pkg : ModWordPkg)
    (e1 e2 : (c : Nat) → BitVec (pkg.fns.getD c default).inW →
      BitVec (pkg.fns.getD c default).outW)
    (myIdx : Nat) (h : ∀ c, c < myIdx → ∀ v, e1 c v = e2 c v) :
    ∀ (ops : List ModWordOp) (env : Array (Σ w : Nat, BitVec w)),
      evalModWordOpsWith pkg e1 myIdx env ops = evalModWordOpsWith pkg e2 myIdx env ops
  | [], _ => rfl
  | .prim op :: rest, env =>
      evalModWordOpsWith_congr_lt pkg e1 e2 myIdx h rest
        (env.push ⟨op.outWidth, evalWordOp env op⟩)
  | .call c inW outW argSlot :: rest, env => by
      dsimp only [evalModWordOpsWith]
      split
      · rename_i hc
        rw [h c hc]
        exact evalModWordOpsWith_congr_lt pkg e1 e2 myIdx h rest _
      · exact evalModWordOpsWith_congr_lt pkg e1 e2 myIdx h rest _

private theorem evalFnAux_eq_of_lt (pkg : ModWordPkg) :
    ∀ (f1 f2 idx : Nat) (inp : BitVec (pkg.fns.getD idx default).inW),
      idx < f1 → idx < f2 → pkg.evalFnAux f1 idx inp = pkg.evalFnAux f2 idx inp
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | k1 + 1, k2 + 1, idx, inp, h1, h2 => by
      dsimp only [ModWordPkg.evalFnAux]
      congr 1
      apply evalModWordOpsWith_congr_lt
      intro c hc v
      simp only [hc, ↓reduceIte]
      exact evalFnAux_eq_of_lt pkg k1 k2 c v
        (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h1))
        (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h2))

/-- Unfolding equation for `ModWordPkg.evalFn`. -/
theorem ModWordPkg.evalFn_unfold (pkg : ModWordPkg) (idx : Nat)
    (inp : BitVec (pkg.fns.getD idx default).inW) :
    pkg.evalFn idx inp =
      let f := pkg.fns.getD idx default
      let env0 : Array (Σ w : Nat, BitVec w) := #[⟨f.inW, inp⟩]
      let evalC (c : Nat) (v : BitVec (pkg.fns.getD c default).inW) :
          BitVec (pkg.fns.getD c default).outW :=
        if _ : c < idx then pkg.evalFn c v else 0#(pkg.fns.getD c default).outW
      lookupBv (evalModWordOpsWith pkg evalC idx env0 f.stmts.toList) f.outW f.outSlot := by
  conv => lhs; dsimp only [ModWordPkg.evalFn, ModWordPkg.evalFnAux]
  congr 1
  apply evalModWordOpsWith_congr_lt
  intro c hc v
  simp only [hc, ↓reduceIte, ↓reduceDIte]
  exact evalFnAux_eq_of_lt pkg idx (c + 1) c v hc (Nat.lt_succ_self c)

theorem checkModWordOpsWf_append (pkg : ModWordPkg) (myIdx : Nat) :
    ∀ (xs ys : List ModWordOp) (widths : Array Nat),
      checkModWordOpsWf pkg myIdx widths (xs ++ ys) =
        (checkModWordOpsWf pkg myIdx widths xs).bind (fun w1 => checkModWordOpsWf pkg myIdx w1 ys)
  | [], _, _ => rfl
  | op :: xs, ys, widths => by
      dsimp only [List.cons_append, checkModWordOpsWf]
      split
      · exact checkModWordOpsWf_append pkg myIdx xs ys (widths.push op.outWidth)
      · rfl

theorem evalModWordOpsWith_append (pkg : ModWordPkg)
    (evalC : (c : Nat) → BitVec (pkg.fns.getD c default).inW →
      BitVec (pkg.fns.getD c default).outW)
    (myIdx : Nat) :
    ∀ (xs ys : List ModWordOp) (env : Array (Σ w : Nat, BitVec w)),
      evalModWordOpsWith pkg evalC myIdx env (xs ++ ys) =
        evalModWordOpsWith pkg evalC myIdx (evalModWordOpsWith pkg evalC myIdx env xs) ys
  | [], _, _ => rfl
  | .prim op :: xs, ys, env =>
      evalModWordOpsWith_append pkg evalC myIdx xs ys (env.push ⟨op.outWidth, evalWordOp env op⟩)
  | .call _ _ _ _ :: xs, ys, _ =>
      evalModWordOpsWith_append pkg evalC myIdx xs ys _

theorem checkModWordOpsWf_map_prim (pkg : ModWordPkg) (myIdx : Nat) :
    ∀ (ops : List WordOp) (widths : Array Nat),
      checkModWordOpsWf pkg myIdx widths (ops.map ModWordOp.prim) = checkWordOpsWf widths ops
  | [], _ => rfl
  | op :: rest, widths => by
      by_cases h : checkWordOpWf widths op = true <;>
        simp [checkModWordOpsWf, checkModWordOpWf, checkWordOpsWf, ModWordOp.outWidth, h,
          checkModWordOpsWf_map_prim]

theorem evalModWordOpsWith_map_prim (pkg : ModWordPkg)
    (evalC : (c : Nat) → BitVec (pkg.fns.getD c default).inW →
      BitVec (pkg.fns.getD c default).outW)
    (myIdx : Nat) :
    ∀ (ops : List WordOp) (env : Array (Σ w : Nat, BitVec w)),
      evalModWordOpsWith pkg evalC myIdx env (ops.map ModWordOp.prim) = evalWordOps env ops
  | [], _ => rfl
  | op :: rest, env =>
      evalModWordOpsWith_map_prim pkg evalC myIdx rest (env.push ⟨op.outWidth, evalWordOp env op⟩)

private def pkgEvalC (pkg : ModWordPkg) (myIdx : Nat) (c : Nat)
    (v : BitVec (pkg.fns.getD c default).inW) : BitVec (pkg.fns.getD c default).outW :=
  if c < myIdx then pkg.evalFn c v else 0#(pkg.fns.getD c default).outW

private structure ModBuilderOk (pkg : ModWordPkg) (myIdx : Nat)
    (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (b : ModFlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)) : Prop where
  wf : checkModWordOpsWf pkg myIdx widths0 b.stmtsRev.reverse = some widths
  ev : evalModWordOpsWith pkg (pkgEvalC pkg myIdx) myIdx env0 b.stmtsRev.reverse = env
  szW : b.nextSlot = widths.size
  szE : env.size = widths.size
  memoFnBd : ∀ entry ∈ b.callMemo, entry.1.1 < b.nextFnId

private structure ModMemoOk (Γm : List MemoSpec) (b : ModFlatBuilder)
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)) : Prop where
  nodup : (Γm.map MemoSpec.fnId).Nodup
  fnBd : ∀ ms ∈ Γm, ms.fnId < b.nextFnId
  entriesOk : ∀ entry ∈ b.callMemo, ∀ ms ∈ Γm, ms.fnId = entry.1.1 →
    ∃ x0 : ms.fa.interp,
      SlotOk widths env ms.fa entry.1.2 x0 ∧
      SlotOk widths env ms.fb entry.2 (ms.fSem x0)

private structure ModFlatStep (pkg : ModWordPkg) (myIdx : Nat)
    (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (b b' : ModFlatBuilder)
    (widths widths' : Array Nat)
    (env env' : Array (Σ w : Nat, BitVec w)) : Prop where
  bOk : ModBuilderOk pkg myIdx widths0 env0 b' widths' env'
  ext : EnvExt widths env widths' env'
  fnEq : b'.nextFnId = b.nextFnId
  mOk : ModMemoOk Γm b' widths' env'

private def ModFlatOut (pkg : ModWordPkg) (myIdx : Nat)
    (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (b : ModFlatBuilder)
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (t : QType) (val : t.interp) (res : ModFlatBuilder × Nat) : Prop :=
  ∃ widths' env',
    ModFlatStep pkg myIdx widths0 env0 Γm b res.1 widths widths' env env' ∧
    SlotOk widths' env' t res.2 val

private def ModRawFlatOut (pkg : ModWordPkg) (myIdx : Nat)
    (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (b : ModFlatBuilder)
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (w : Nat) (bv : BitVec w) (res : ModFlatBuilder × Nat) : Prop :=
  ∃ widths' env',
    ModFlatStep pkg myIdx widths0 env0 Γm b res.1 widths widths' env env' ∧
    RawSlotOk widths' env' w res.2 bv

private def ModFnOk (pkg : ModWordPkg) (myIdx : Nat)
    (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm0 : List MemoSpec) {fa fb : QType}
    (fSem : fa.interp → fb.interp) (modFn : QModFn fa fb) : Prop :=
  ∀ (Γm : List MemoSpec), (∀ ms ∈ Γm0, ms ∈ Γm) →
    ∀ (b : ModFlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (argSlot : Nat) (x : fa.interp),
      ModBuilderOk pkg myIdx widths0 env0 b widths env → ModMemoOk Γm b widths env →
      SlotOk widths env fa argSlot x →
      ModFlatOut pkg myIdx widths0 env0 Γm b widths env fb (fSem x) (modFn b argSlot)

private def ModFnCtxOk (pkg : ModWordPkg) (myIdx : Nat)
    (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (Γf : QFnCtx QType.interpFn QModFn) : Prop :=
  ∀ p ∈ Γf, ModFnOk pkg myIdx widths0 env0 Γm p.2.1 p.2.2

private theorem ModMemoOk.mono {Γm : List MemoSpec} {b b' : ModFlatBuilder}
    {widths widths' : Array Nat} {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env')
    (hfn : b'.nextFnId = b.nextFnId := by rfl)
    (hcm : b'.callMemo = b.callMemo := by rfl)
    (hm : ModMemoOk Γm b widths env) :
    ModMemoOk Γm b' widths' env' :=
  ⟨hm.nodup, fun ms hms => hfn ▸ hm.fnBd ms hms, fun entry he ms hms hfid =>
    let ⟨x0, ha, hb⟩ := hm.entriesOk entry (hcm ▸ he) ms hms hfid
    ⟨x0, ha.mono hext, hb.mono hext⟩⟩

private theorem ModFlatStep.refl {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 widths : Array Nat} {env0 env : Array (Σ w : Nat, BitVec w)}
    {Γm : List MemoSpec} {b : ModFlatBuilder}
    (hb : ModBuilderOk pkg myIdx widths0 env0 b widths env)
    (hm : ModMemoOk Γm b widths env) :
    ModFlatStep pkg myIdx widths0 env0 Γm b b widths widths env env :=
  ⟨hb, EnvExt.refl hb.szE, rfl, hm⟩

private theorem ModFlatStep.trans {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 w1 w2 w3 : Array Nat} {env0 e1 e2 e3 : Array (Σ w : Nat, BitVec w)}
    {Γm : List MemoSpec} {b1 b2 b3 : ModFlatBuilder}
    (s12 : ModFlatStep pkg myIdx widths0 env0 Γm b1 b2 w1 w2 e1 e2)
    (s23 : ModFlatStep pkg myIdx widths0 env0 Γm b2 b3 w2 w3 e2 e3) :
    ModFlatStep pkg myIdx widths0 env0 Γm b1 b3 w1 w3 e1 e3 :=
  ⟨s23.bOk, s12.ext.trans s23.ext, s23.fnEq.trans s12.fnEq, s23.mOk⟩

private theorem ModFnCtxOk.mono_memo {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)}
    {Γm Γm' : List MemoSpec} (hsub : ∀ ms ∈ Γm, ms ∈ Γm')
    {Γf : QFnCtx QType.interpFn QModFn} (h : ModFnCtxOk pkg myIdx widths0 env0 Γm Γf) :
    ModFnCtxOk pkg myIdx widths0 env0 Γm' Γf :=
  fun p hp Γm'' hsub' => h p hp Γm'' fun ms hms => hsub' ms (hsub ms hms)

/-- Core lifting lemma transferring any pure `WordOp` flattener proof from `FlattenLemmas`
directly into `ModFlatBuilder` (`O(1)` proof reuse!). -/
private theorem liftWordFlat_ok {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 widths : Array Nat} {env0 env : Array (Σ w : Nat, BitVec w)}
    {Γm : List MemoSpec} {b : ModFlatBuilder}
    (hb : ModBuilderOk pkg myIdx widths0 env0 b widths env)
    (hm : ModMemoOk Γm b widths env)
    {t : QType} {val : t.interp}
    (f : FlatBuilder → FlatBuilder × Nat)
    (hf : FlatOut widths env [] (FlatBuilder.init b.nextSlot) widths env t val
      (f (FlatBuilder.init b.nextSlot))) :
    ModFlatOut pkg myIdx widths0 env0 Γm b widths env t val (liftWordFlat f b) := by
  unfold liftWordFlat
  rcases hres : f (FlatBuilder.init b.nextSlot) with ⟨fb1, resSlot⟩
  rw [hres] at hf
  obtain ⟨widths', env', st, hslot⟩ := hf
  have hrev : (fb1.stmtsRev.map ModWordOp.prim ++ b.stmtsRev).reverse =
      b.stmtsRev.reverse ++ fb1.stmtsRev.reverse.map ModWordOp.prim := by
    rw [List.reverse_append, List.map_reverse]
  have hwf' : checkModWordOpsWf pkg myIdx widths0
      (fb1.stmtsRev.map ModWordOp.prim ++ b.stmtsRev).reverse = some widths' := by
    rw [hrev, checkModWordOpsWf_append, hb.wf]
    dsimp only [Option.bind]
    rw [checkModWordOpsWf_map_prim, st.bOk.wf]
  have hev' : evalModWordOpsWith pkg (pkgEvalC pkg myIdx) myIdx env0
      (fb1.stmtsRev.map ModWordOp.prim ++ b.stmtsRev).reverse = env' := by
    rw [hrev, evalModWordOpsWith_append, hb.ev, evalModWordOpsWith_map_prim, st.bOk.ev]
  have hb' : ModBuilderOk pkg myIdx widths0 env0
      { b with stmtsRev := fb1.stmtsRev.map ModWordOp.prim ++ b.stmtsRev
             , nextSlot := fb1.nextSlot } widths' env' :=
    ⟨hwf', hev', st.bOk.szW, st.bOk.szE, hb.memoFnBd⟩
  exact ⟨widths', env', ⟨hb', st.ext, rfl, hm.mono st.ext⟩, hslot⟩

private theorem modEmitPrim_raw {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 widths : Array Nat} {env0 env : Array (Σ w : Nat, BitVec w)}
    {Γm : List MemoSpec} {b : ModFlatBuilder}
    (hb : ModBuilderOk pkg myIdx widths0 env0 b widths env)
    (hm : ModMemoOk Γm b widths env)
    {w : Nat} (bv : BitVec w) (op : WordOp)
    (hop : checkWordOpWf widths op = true) (hw : w = op.outWidth := by rfl)
    (hval : (evalWordOp env op).setWidth w = bv) :
    ModRawFlatOut pkg myIdx widths0 env0 Γm b widths env w bv (b.emitPrim op) := by
  let widths' := widths.push op.outWidth
  let env' := env.push ⟨op.outWidth, evalWordOp env op⟩
  have hext := EnvExt.push hb.szE op.outWidth (evalWordOp env op)
  have hwf' : checkModWordOpsWf pkg myIdx widths0 (ModWordOp.prim op :: b.stmtsRev).reverse =
      some widths' := by
    rw [List.reverse_cons, checkModWordOpsWf_append, hb.wf]
    simp [checkModWordOpsWf, checkModWordOpWf, ModWordOp.outWidth, hop, widths']
  have hev' : evalModWordOpsWith pkg (pkgEvalC pkg myIdx) myIdx env0
      (ModWordOp.prim op :: b.stmtsRev).reverse = env' := by
    rw [List.reverse_cons, evalModWordOpsWith_append, hb.ev]; rfl
  refine ⟨widths', env', ⟨⟨hwf', hev', by simp [ModFlatBuilder.emitPrim, ModFlatBuilder.emit,
    hb.szW, widths'], by simp [hb.szE, widths', env'], hb.memoFnBd⟩, hext, rfl, hm.mono hext⟩,
    ⟨by dsimp only [ModFlatBuilder.emitPrim, ModFlatBuilder.emit, widths']; rw [hb.szW]
        exact checkSlotWidth_iff.mpr ⟨by simp, by simp [hw]⟩, ?_⟩⟩
  dsimp only [ModFlatBuilder.emitPrim, ModFlatBuilder.emit, env']; unfold lookupBv
  rw [show b.nextSlot = env.size by rw [hb.szW, hb.szE], Array.getElem?_eq_getElem (by simp),
    Array.getElem_push_eq]
  subst hw; simpa using hval

private theorem modEmitCall_ok {pkg : ModWordPkg} {myIdx c : Nat}
    {widths0 widths : Array Nat} {env0 env : Array (Σ w : Nat, BitVec w)}
    {Γm : List MemoSpec} {b : ModFlatBuilder}
    {fa fb : QType} {fSem : fa.interp → fb.interp} {argSlot : Nat} {x : fa.interp}
    (hb : ModBuilderOk pkg myIdx widths0 env0 b widths env)
    (hm : ModMemoOk Γm b widths env)
    (hcLt : c < myIdx)
    (hCf : ∃ cf : ModWordFn, pkg.fns[c]? = some cf ∧ cf.inW = fa.size ∧ cf.outW = fb.size)
    (hSem : pkg.evalFnW c fa.size fb.size (fa.pack x) = fb.pack (fSem x))
    (hArg : SlotOk widths env fa argSlot x) :
    ModFlatOut pkg myIdx widths0 env0 Γm b widths env fb (fSem x)
      (b.emit (.call c fa.size fb.size argSlot)) := by
  obtain ⟨cf, hGet, hInW, hOutW⟩ := hCf
  have hOpWf : checkModWordOpWf pkg myIdx widths (.call c fa.size fb.size argSlot) = true := by
    simp [checkModWordOpWf, hcLt, hArg.1, hGet, hInW, hOutW]
  let cfD := pkg.fns.getD c default
  have hVal : (if c < myIdx then
      (pkgEvalC pkg myIdx c ((lookupBv env fa.size argSlot).setWidth cfD.inW)).setWidth fb.size
      else 0#fb.size) = fb.pack (fSem x) := by
    simp only [hcLt, ↓reduceIte, pkgEvalC, hArg.2]
    exact hSem
  let widths' := widths.push fb.size
  let vCall : BitVec fb.size :=
    if c < myIdx then
      (pkgEvalC pkg myIdx c ((lookupBv env fa.size argSlot).setWidth cfD.inW)).setWidth fb.size
    else 0#fb.size
  let env' := env.push ⟨fb.size, vCall⟩
  have hext := EnvExt.push hb.szE fb.size vCall
  have hwf' : checkModWordOpsWf pkg myIdx widths0
      (ModWordOp.call c fa.size fb.size argSlot :: b.stmtsRev).reverse = some widths' := by
    rw [List.reverse_cons, checkModWordOpsWf_append, hb.wf]
    dsimp only [Option.bind, checkModWordOpsWf, ModWordOp.outWidth, widths']
    rw [hOpWf]; rfl
  have hev' : evalModWordOpsWith pkg (pkgEvalC pkg myIdx) myIdx env0
      (ModWordOp.call c fa.size fb.size argSlot :: b.stmtsRev).reverse = env' := by
    rw [List.reverse_cons, evalModWordOpsWith_append, hb.ev]; rfl
  refine ⟨widths', env', ⟨⟨hwf', hev', by simp [ModFlatBuilder.emit, hb.szW, widths'],
    by simp [hb.szE, widths', env'], hb.memoFnBd⟩, hext, rfl, hm.mono hext⟩,
    ⟨by dsimp only [ModFlatBuilder.emit, widths']; rw [hb.szW]
        exact checkSlotWidth_iff.mpr ⟨by simp, by simp⟩, ?_⟩⟩
  dsimp only [ModFlatBuilder.emit, env']; unfold lookupBv
  rw [show b.nextSlot = env.size by rw [hb.szW, hb.szE], Array.getElem?_eq_getElem (by simp),
    Array.getElem_push_eq]
  simpa using hVal

private theorem init_wordBuilderOk {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    {b : ModFlatBuilder} (hszW : b.nextSlot = widths.size) (hszE : env.size = widths.size) :
    BuilderOk widths env (FlatBuilder.init b.nextSlot) widths env :=
  ⟨rfl, rfl, hszW, hszE, fun _ h => nomatch h⟩

private theorem init_wordMemoOk {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    (n : Nat) : MemoOk [] (FlatBuilder.init n) widths env :=
  ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem mod_lookupMemo_mem {b : ModFlatBuilder} {fnId argSlot resSlot : Nat}
    (h : b.lookupMemo fnId argSlot = some resSlot) :
    ((fnId, argSlot), resSlot) ∈ b.callMemo := by
  unfold ModFlatBuilder.lookupMemo at h
  cases hf : b.callMemo.find? (fun entry => entry.1.1 == fnId && entry.1.2 == argSlot) with
  | none => rw [hf] at h; cases h
  | some p =>
      rw [hf] at h
      obtain rfl : p.2 = resSlot := Option.some.inj h
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases p with ⟨⟨k1, k2⟩, v⟩
      dsimp only at hpred ⊢
      rcases hpred with ⟨rfl, rfl⟩
      exact List.mem_of_find?_eq_some hf

private theorem mod_nodup_fnId_eq {Γm : List MemoSpec} (hnd : (Γm.map MemoSpec.fnId).Nodup)
    {ms1 ms2 : MemoSpec} (h1 : ms1 ∈ Γm) (h2 : ms2 ∈ Γm) (heq : ms1.fnId = ms2.fnId) :
    ms1 = ms2 := by
  induction Γm with
  | nil => cases h1
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      cases h1 with
      | head =>
          cases h2 with
          | head => rfl
          | tail _ h2' => exact absurd (List.mem_map.mpr ⟨ms2, h2', heq.symm⟩) hnd.1
      | tail _ h1' =>
          cases h2 with
          | head => exact absurd (List.mem_map.mpr ⟨ms1, h1', heq⟩) hnd.1
          | tail _ h2' => exact ih hnd.2 h1' h2'

private theorem bv1_extract_ite_eq {w : Nat} {α : Type} (bv : BitVec (1 + w)) (a b : α) :
    (if (bv.extractLsb' w 1 == 1#1) = true then a else b) =
      if bv.getLsbD w = true then a else b := by
  cases hb : bv.getLsbD w
  · have h0 : bv.extractLsb' w 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [BitVec.getLsbD_extractLsb'] using hb
    rw [h0]; rfl
  · have h1 : bv.extractLsb' w 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [BitVec.getLsbD_extractLsb'] using hb
    rw [h1]; rfl

private theorem modVarCtxOk_cons {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    {t : QType} {v : t.interp} {s : QSlot t} {Γv : QVarCtx QType.interp QSlot}
    (hv : SlotOk widths env t s v) (hΓ : VarCtxOk widths env Γv) :
    VarCtxOk widths env (⟨t, (v, s)⟩ :: Γv) := fun p hp => by
  cases hp with
  | head => exact hv
  | tail _ hp' => exact hΓ p hp'

private theorem modFnCtxOk_cons {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {fa fb : QType} {f1 : QType.interpFn fa fb} {f2 : QModFn fa fb}
    {Γf : QFnCtx QType.interpFn QModFn}
    (hf : ModFnOk pkg myIdx widths0 env0 Γm f1 f2)
    (hΓ : ModFnCtxOk pkg myIdx widths0 env0 Γm Γf) :
    ModFnCtxOk pkg myIdx widths0 env0 Γm (⟨(fa, fb), (f1, f2)⟩ :: Γf) := fun p hp => by
  cases hp with
  | head => exact hf
  | tail _ hp' => exact hΓ p hp'

private theorem flattenModExpr_ok {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {Γv : QVarCtx QType.interp QSlot} {Γf : QFnCtx QType.interpFn QModFn}
    {t : QType} {e1 : QExpr QType.interp QType.interpFn t} {e2 : QExpr QSlot QModFn t}
    (hrel : QExprRel Γv Γf e1 e2)
    (hΓf : ModFnCtxOk pkg myIdx widths0 env0 Γm Γf) :
    ∀ (b : ModFlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)),
      ModBuilderOk pkg myIdx widths0 env0 b widths env →
      ModMemoOk Γm b widths env →
      VarCtxOk widths env Γv →
      ModFlatOut pkg myIdx widths0 env0 Γm b widths env t e1.interp (flattenModExpr e2 b) := by
  induction hrel with
  | const c =>
      intro b widths env hb hm _
      exact modEmitPrim_raw hb hm (QType.pack _ c) (.const (QType.size _) (QType.pack _ c))
        rfl rfl (by dsimp only [evalWordOp, WordOp.outWidth]; exact BitVec.setWidth_eq _)
  | var hmem =>
      intro b widths env hb hm hΓv
      exact ⟨widths, env, ModFlatStep.refl hb hm, hΓv _ hmem⟩
  | get p _ _ ihr ihi =>
      intro b widths env hb hm hΓv
      dsimp only [flattenModExpr, QExpr.interp]
      obtain ⟨w1, e1', s1, hrOk⟩ := ihr b widths env hb hm hΓv
      obtain ⟨w2, e2', s2, hiOk⟩ := ihi _ w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)
      have hLift := liftWordFlat_ok s2.bOk s2.mOk
        (fun fb => flattenGet p _ fb _ _)
        (flattenGet_ok p _ (FlatBuilder.init _) w2 e2' _ _ _ _
          (init_wordBuilderOk s2.bOk.szW s2.bOk.szE) (init_wordMemoOk _)
          (hrOk.mono s2.ext) hiOk)
      obtain ⟨w3, e3', s3, hres⟩ := hLift
      exact ⟨w3, e3', (s1.trans s2).trans s3, hres⟩
  | unop op _ ih =>
      intro b widths env hb hm hΓv
      dsimp only [flattenModExpr, QExpr.interp]
      obtain ⟨w1, e1', s1, h1Ok⟩ := ih b widths env hb hm hΓv
      have hLift := liftWordFlat_ok s1.bOk s1.mOk
        (fun fb => flattenUnop op fb _)
        (flattenUnop_ok (FlatBuilder.init _) _
          (init_wordBuilderOk s1.bOk.szW s1.bOk.szE) (init_wordMemoOk _) op _ h1Ok)
      obtain ⟨w2, e2', s2, hres⟩ := hLift
      exact ⟨w2, e2', s1.trans s2, hres⟩
  | binop op _ _ ih1 ih2 =>
      intro b widths env hb hm hΓv
      dsimp only [flattenModExpr, QExpr.interp]
      obtain ⟨w1, e1', s1, h1Ok⟩ := ih1 b widths env hb hm hΓv
      obtain ⟨w2, e2', s2, h2Ok⟩ := ih2 _ w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)
      have hLift := liftWordFlat_ok s2.bOk s2.mOk
        (fun fb => flattenBinop op fb _ _)
        (flattenBinop_ok (FlatBuilder.init _) _ _
          (init_wordBuilderOk s2.bOk.szW s2.bOk.szE) (init_wordMemoOk _) op _ _
          (h1Ok.mono s2.ext) h2Ok)
      obtain ⟨w3, e3', s3, hres⟩ := hLift
      exact ⟨w3, e3', (s1.trans s2).trans s3, hres⟩
  | @ite ti c1 c2 a1 a2 b1Expr b2Expr _ _ _ ihc ih1 ih2 =>
      intro b widths env hb hm hΓv
      dsimp only [flattenModExpr, QExpr.interp]
      have h1Raw := ihc b widths env hb hm hΓv
      rcases hp1 : flattenModExpr c2 b with ⟨b1, cSlot⟩
      rw [hp1] at h1Raw; obtain ⟨w1, e1', s1, hcOk⟩ := h1Raw
      have h2Raw := ih1 b1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)
      rcases hp2 : flattenModExpr a2 b1 with ⟨b2, aSlot⟩
      rw [hp2] at h2Raw; obtain ⟨w2, e2', s2, h1Ok⟩ := h2Raw
      have h3Raw := ih2 b2 w2 e2' s2.bOk s2.mOk (hΓv.mono (s1.ext.trans s2.ext))
      rcases hp3 : flattenModExpr b2Expr b2 with ⟨b3, bSlot⟩
      rw [hp3] at h3Raw; obtain ⟨w3, e3', s3, h2Ok⟩ := h3Raw
      have hc3 : RawSlotOk w3 e3' 1 cSlot c1.interp := hcOk.mono (s2.ext.trans s3.ext)
      have h13 : SlotOk w3 e3' ti aSlot a1.interp := h1Ok.mono s3.ext
      have h23 : SlotOk w3 e3' ti bSlot b1Expr.interp := h2Ok
      have hOpWf : checkWordOpWf w3 (.ite ti.size cSlot aSlot bSlot) = true := by
        simp [checkWordOpWf, hc3.1, h13.1, h23.1]
      obtain ⟨w4, e4', s4, hres⟩ := modEmitPrim_raw s3.bOk s3.mOk
        (ti.pack (if c1.interp != 0#1 then a1.interp else b1Expr.interp))
        (.ite ti.size cSlot aSlot bSlot) hOpWf rfl (by
          dsimp only [evalWordOp, WordOp.outWidth]
          rw [BitVec.setWidth_eq, hc3.2, h13.2, h23.2]
          rcases QType.bool_cases c1.interp with h0 | h1
          · rw [h0]; rfl
          · rw [h1]; rfl)
      exact ⟨w4, e4', ((s1.trans s2).trans s3).trans s4, hres⟩
  | call hf _ ih =>
      intro b widths env hb hm hΓv
      dsimp only [flattenModExpr, QExpr.interp]
      obtain ⟨w1, e1', s1, hargOk⟩ := ih b widths env hb hm hΓv
      obtain ⟨w2, e2', s2, hres⟩ := hΓf _ hf Γm (fun _ h => h) _ w1 e1' _ _ s1.bOk s1.mOk hargOk
      exact ⟨w2, e2', s1.trans s2, hres⟩

private theorem flattenModEExpr_ok {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {Γv : QVarCtx QType.interp QSlot} {Γf : QFnCtx QType.interpFn QModFn}
    {t : QType} {e1 : QEExpr QType.interp QType.interpFn t} {e2 : QEExpr QSlot QModFn t}
    (hrel : QEExprRel Γv Γf e1 e2) :
    ModFnCtxOk pkg myIdx widths0 env0 Γm Γf →
    ∀ (b : ModFlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)),
      ModBuilderOk pkg myIdx widths0 env0 b widths env →
      ModMemoOk Γm b widths env →
      VarCtxOk widths env Γv →
      ModFlatOut pkg myIdx widths0 env0 Γm b widths env t e1.interp (flattenModEExpr e2 b) := by
  induction hrel with
  | ret h => intro hΓf; exact flattenModExpr_ok h hΓf
  | letE _ ha _ ihb =>
      intro hΓf b widths env hb hm hΓv
      dsimp only [flattenModEExpr, QEExpr.interp]
      obtain ⟨w1, e1', s1, haOk⟩ := flattenModExpr_ok ha hΓf b widths env hb hm hΓv
      obtain ⟨w2, e2', s2, hres⟩ :=
        ihb _ _ hΓf _ w1 e1' s1.bOk s1.mOk (modVarCtxOk_cons haOk (hΓv.mono s1.ext))
      exact ⟨w2, e2', s1.trans s2, hres⟩
  | bind _ _ _ iha ihb =>
      intro hΓf b widths env hb hm hΓv
      dsimp only [flattenModEExpr, QEExpr.interp]
      obtain ⟨w1, e1', s1, haOk⟩ := iha hΓf b widths env hb hm hΓv
      obtain ⟨w2, e2', s2, hres⟩ :=
        ihb _ _ hΓf _ w1 e1' s1.bOk s1.mOk (modVarCtxOk_cons haOk (hΓv.mono s1.ext))
      exact ⟨w2, e2', s1.trans s2, hres⟩
  | @ite _ _ ti c1 c2 a1 a2 b1Expr b2Expr hc _ _ ih1 ih2 =>
      intro hΓf b widths env hb hm hΓv
      dsimp only [flattenModEExpr, QEExpr.interp]
      have h1Raw := flattenModExpr_ok hc hΓf b widths env hb hm hΓv
      rcases hp1 : flattenModExpr c2 b with ⟨b1, cSlot⟩
      rw [hp1] at h1Raw; obtain ⟨w1, e1', s1, hcOk⟩ := h1Raw
      have h2Raw := ih1 hΓf b1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)
      rcases hp2 : flattenModEExpr a2 b1 with ⟨b2, aSlot⟩
      rw [hp2] at h2Raw; obtain ⟨w2, e2', s2, h1Ok⟩ := h2Raw
      have h3Raw := ih2 hΓf b2 w2 e2' s2.bOk s2.mOk (hΓv.mono (s1.ext.trans s2.ext))
      rcases hp3 : flattenModEExpr b2Expr b2 with ⟨b3, bSlot⟩
      rw [hp3] at h3Raw; obtain ⟨w3, e3', s3, h2Ok⟩ := h3Raw
      have hc3 : RawSlotOk w3 e3' 1 cSlot c1.interp := hcOk.mono (s2.ext.trans s3.ext)
      have h13 : SlotOk w3 e3' ti aSlot a1.interp := h1Ok.mono s3.ext
      have h23 : SlotOk w3 e3' ti bSlot b1Expr.interp := h2Ok
      have hOpWf : checkWordOpWf w3 (.ite ti.size cSlot aSlot bSlot) = true := by
        simp [checkWordOpWf, hc3.1, h13.1, h23.1]
      obtain ⟨w4, e4', s4, hres⟩ := modEmitPrim_raw s3.bOk s3.mOk
        (ti.pack (if c1.interp != 0#1 then a1.interp else b1Expr.interp))
        (.ite ti.size cSlot aSlot bSlot) hOpWf rfl (by
          dsimp only [evalWordOp, WordOp.outWidth]
          rw [BitVec.setWidth_eq, hc3.2, h13.2, h23.2]
          rcases QType.bool_cases c1.interp with h0 | h1
          · rw [h0]; rfl
          · rw [h1]; rfl)
      exact ⟨w4, e4', ((s1.trans s2).trans s3).trans s4, hres⟩
  | @case _ _ l r tc scrut1 scrut2 onL1 onL2 onR1 onR2 hs _ _ ihL ihR =>
      intro hΓf b widths env hb hm hΓv
      dsimp only [flattenModEExpr, QEExpr.interp]
      let sz := max l.size r.size
      let bv : BitVec (1 + sz) := (l.either r).pack scrut1.interp
      have h1Raw := flattenModExpr_ok hs hΓf b widths env hb hm hΓv
      rcases hp1 : flattenModExpr scrut2 b with ⟨b1, sSlot⟩
      rw [hp1] at h1Raw; obtain ⟨w1, e1', s1, hsOk⟩ := h1Raw
      have hsRaw : RawSlotOk w1 e1' (1 + sz) sSlot bv := hsOk
      have h2Raw := modEmitPrim_raw s1.bOk s1.mOk (bv.extractLsb' sz 1)
        (.extract (1 + sz) sz 1 sSlot) (by simp [checkWordOpWf, hsRaw.1]) rfl
        (by dsimp only [evalWordOp, WordOp.outWidth]; rw [BitVec.setWidth_eq, hsRaw.2])
      rcases hp2 : b1.emitPrim (.extract (1 + sz) sz 1 sSlot) with ⟨b2, tagSlot⟩
      rw [hp2] at h2Raw; obtain ⟨w2, e2', s2, hTag⟩ := h2Raw
      have hsRaw2 := hsRaw.mono s2.ext
      have h3Raw := modEmitPrim_raw s2.bOk s2.mOk (bv.extractLsb' 0 l.size)
        (.extract (1 + sz) 0 l.size sSlot) (by simp [checkWordOpWf, hsRaw2.1]) rfl
        (by dsimp only [evalWordOp, WordOp.outWidth]; rw [BitVec.setWidth_eq, hsRaw2.2])
      rcases hp3 : b2.emitPrim (.extract (1 + sz) 0 l.size sSlot) with ⟨b3, lRaw⟩
      rw [hp3] at h3Raw; obtain ⟨w3, e3', s3, hLRaw⟩ := h3Raw
      have h4Raw := liftWordFlat_ok s3.bOk s3.mOk (fun fb => canonicalizeSlot l fb lRaw)
        (canonicalizeSlot_ok l (FlatBuilder.init _) w3 e3' lRaw (bv.extractLsb' 0 l.size)
          (init_wordBuilderOk s3.bOk.szW s3.bOk.szE) (init_wordMemoOk _) hLRaw)
      rcases hp4 : liftWordFlat (fun fb => canonicalizeSlot l fb lRaw) b3 with ⟨b4, lSlot⟩
      rw [hp4] at h4Raw; obtain ⟨w4, e4', s4, hLSlot⟩ := h4Raw
      have hsRaw4 := hsRaw.mono ((s2.ext.trans s3.ext).trans s4.ext)
      have h5Raw := modEmitPrim_raw s4.bOk s4.mOk (bv.extractLsb' 0 r.size)
        (.extract (1 + sz) 0 r.size sSlot) (by simp [checkWordOpWf, hsRaw4.1]) rfl
        (by dsimp only [evalWordOp, WordOp.outWidth]; rw [BitVec.setWidth_eq, hsRaw4.2])
      rcases hp5 : b4.emitPrim (.extract (1 + sz) 0 r.size sSlot) with ⟨b5, rRaw⟩
      rw [hp5] at h5Raw; obtain ⟨w5, e5', s5, hRRaw⟩ := h5Raw
      have h6Raw := liftWordFlat_ok s5.bOk s5.mOk (fun fb => canonicalizeSlot r fb rRaw)
        (canonicalizeSlot_ok r (FlatBuilder.init _) w5 e5' rRaw (bv.extractLsb' 0 r.size)
          (init_wordBuilderOk s5.bOk.szW s5.bOk.szE) (init_wordMemoOk _) hRRaw)
      rcases hp6 : liftWordFlat (fun fb => canonicalizeSlot r fb rRaw) b5 with ⟨b6, rSlot⟩
      rw [hp6] at h6Raw; obtain ⟨w6, e6', s6, hRSlot⟩ := h6Raw
      have h16 := ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6
      have h7Raw := ihL (l.unpack (bv.extractLsb' 0 l.size)) lSlot hΓf b6 w6 e6'
        s6.bOk s6.mOk (modVarCtxOk_cons (hLSlot.mono (s5.ext.trans s6.ext)) (hΓv.mono h16.ext))
      rcases hp7 : flattenModEExpr (onL2 lSlot) b6 with ⟨b7, lRes⟩
      rw [hp7] at h7Raw; obtain ⟨w7, e7', s7, hLRes⟩ := h7Raw
      have h8Raw := ihR (r.unpack (bv.extractLsb' 0 r.size)) rSlot hΓf b7 w7 e7'
        s7.bOk s7.mOk (modVarCtxOk_cons (hRSlot.mono s7.ext) (hΓv.mono (h16.ext.trans s7.ext)))
      rcases hp8 : flattenModEExpr (onR2 rSlot) b7 with ⟨b8, rRes⟩
      rw [hp8] at h8Raw; obtain ⟨w8, e8', s8, hRRes⟩ := h8Raw
      have hTag8 : RawSlotOk w8 e8' 1 tagSlot (bv.extractLsb' sz 1) := hTag.mono
        (((((s3.ext.trans s4.ext).trans s5.ext).trans s6.ext).trans s7.ext).trans s8.ext)
      have hL8 : SlotOk w8 e8' tc lRes (onL1 (l.unpack (bv.extractLsb' 0 l.size))).interp :=
        hLRes.mono s8.ext
      have hR8 : SlotOk w8 e8' tc rRes (onR1 (r.unpack (bv.extractLsb' 0 r.size))).interp := hRRes
      have hOpWf : checkWordOpWf w8 (.ite tc.size tagSlot rRes lRes) = true := by
        simp [checkWordOpWf, hTag8.1, hR8.1, hL8.1]
      obtain ⟨w9, e9', s9, hres⟩ := modEmitPrim_raw s8.bOk s8.mOk
        (tc.pack (QEExpr.case scrut1 onL1 onR1).interp)
        (.ite tc.size tagSlot rRes lRes) hOpWf rfl (by
          dsimp only [evalWordOp, WordOp.outWidth]
          rw [BitVec.setWidth_eq, hTag8.2, hR8.2, hL8.2, bv1_extract_ite_eq, QEExpr.interp.eq_5]
          cases hsc : scrut1.interp with
          | inl v =>
              have hbv : bv = 0#1 ++ (l.pack v).setWidth sz := by
                dsimp only [bv]; rw [hsc]; rfl
              have hgt : bv.getLsbD sz = false := by
                rw [hbv, BitVec.getLsbD_append]
                simp [Nat.lt_irrefl]
              have hex : bv.extractLsb' 0 l.size = l.pack v := by
                rw [hbv]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp [BitVec.getLsbD_append,
                  show i < sz by have := Nat.le_max_left l.size r.size; omega, hi]
              rw [hgt, hex, QType.unpack_pack]; rfl
          | inr v =>
              have hbv : bv = 1#1 ++ (r.pack v).setWidth sz := by
                dsimp only [bv]; rw [hsc]; rfl
              have hgt : bv.getLsbD sz = true := by
                rw [hbv, BitVec.getLsbD_append]
                simp [Nat.lt_irrefl]
              have hex : bv.extractLsb' 0 r.size = r.pack v := by
                rw [hbv]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp [BitVec.getLsbD_append,
                  show i < sz by have := Nat.le_max_right l.size r.size; omega, hi]
              rw [hgt, hex, QType.unpack_pack]; rfl)
      exact ⟨w9, e9', ((h16.trans s7).trans s8).trans s9, hres⟩
  | upd p hi hs hv =>
      intro hΓf b widths env hb hm hΓv
      dsimp only [flattenModEExpr, QEExpr.interp]
      obtain ⟨w1, e1', s1, hiOk⟩ := flattenModExpr_ok hi hΓf b widths env hb hm hΓv
      obtain ⟨w2, e2', s2, hsOk⟩ := flattenModExpr_ok hs hΓf _ w1 e1' s1.bOk s1.mOk
        (hΓv.mono s1.ext)
      obtain ⟨w3, e3', s3, hvOk⟩ := flattenModExpr_ok hv hΓf _ w2 e2' s2.bOk s2.mOk
        (hΓv.mono (s1.ext.trans s2.ext))
      have hLift := liftWordFlat_ok s3.bOk s3.mOk
        (fun fb => flattenUpd p _ fb _ _ _)
        (flattenUpd_ok p _ (FlatBuilder.init _) w3 e3' _ _ _ _ _ _
          (init_wordBuilderOk s3.bOk.szW s3.bOk.szE) (init_wordMemoOk _)
          (hsOk.mono s3.ext) (hiOk.mono (s2.ext.trans s3.ext)) hvOk)
      obtain ⟨w4, e4', s4, hres⟩ := hLift
      exact ⟨w4, e4', ((s1.trans s2).trans s3).trans s4, hres⟩

private theorem localMemoFn_ok {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 widths : Array Nat} {env0 env : Array (Σ w : Nat, BitVec w)}
    {Γm : List MemoSpec} {Γf : QFnCtx QType.interpFn QModFn}
    {fa fb : QType}
    {body1 : fa.interp → QEExpr QType.interp QType.interpFn fb}
    {body2 : QSlot fa → QEExpr QSlot QModFn fb}
    (hbody : ∀ v1 v2, QEExprRel [⟨fa, (v1, v2)⟩] Γf (body1 v1) (body2 v2))
    (b0 : ModFlatBuilder)
    (hb0 : ModBuilderOk pkg myIdx widths0 env0 b0 widths env)
    (hm0 : ModMemoOk Γm b0 widths env)
    (hΓf : ModFnCtxOk pkg myIdx widths0 env0 Γm Γf) :
    let fnId := b0.nextFnId
    let b1 : ModFlatBuilder := { b0 with nextFnId := b0.nextFnId + 1 }
    let fSem : fa.interp → fb.interp := fun v => (body1 v).interp
    let msNew : MemoSpec := { fnId := fnId, fa := fa, fb := fb, fSem := fSem }
    let Γm1 : List MemoSpec := msNew :: Γm
    let flatFn : QModFn fa fb := fun bCall argSlot =>
      match bCall.lookupMemo fnId argSlot with
      | some resSlot => (bCall, resSlot)
      | none =>
          let (bAfter, resSlot) := flattenModEExpr (body2 argSlot) bCall
          (bAfter.insertMemo fnId argSlot resSlot, resSlot)
    ModBuilderOk pkg myIdx widths0 env0 b1 widths env ∧
    ModMemoOk Γm1 b1 widths env ∧
    ModFnOk pkg myIdx widths0 env0 Γm1 fSem flatFn := by
  intro fnId b1 fSem msNew Γm1 flatFn
  have hb1 : ModBuilderOk pkg myIdx widths0 env0 b1 widths env :=
    ⟨hb0.wf, hb0.ev, hb0.szW, hb0.szE, fun e he => Nat.lt_succ_of_lt (hb0.memoFnBd e he)⟩
  have hm1 : ModMemoOk Γm1 b1 widths env := by
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hm0.nodup⟩, fun ms hms => ?_,
      fun entry he ms hms hfeq => ?_⟩
    · rcases List.mem_map.mp hmem with ⟨ms, hms, hfeq⟩
      have := hm0.fnBd ms hms; dsimp only [msNew, fnId] at hfeq; omega
    · rcases List.mem_cons.mp hms with rfl | hms'
      · dsimp only [msNew, fnId, b1]; omega
      · exact Nat.lt_succ_of_lt (hm0.fnBd ms hms')
    · rcases List.mem_cons.mp hms with rfl | hms'
      · have := hb0.memoFnBd entry he; dsimp only [msNew, fnId] at hfeq; omega
      · exact hm0.entriesOk entry he ms hms' hfeq
  refine ⟨hb1, hm1, fun ΓmCall hsubCall bCall wCall eCall argSlot vx hbCall hmCall hvxOk => ?_⟩
  dsimp only [flatFn]
  cases hlook : bCall.lookupMemo fnId argSlot with
  | some resSlot =>
      obtain ⟨x0, hx0Arg, hx0Res⟩ :=
        hmCall.entriesOk _ (mod_lookupMemo_mem hlook) msNew (hsubCall msNew (.head _)) rfl
      cases QType.pack_inj (hvxOk.2.symm.trans hx0Arg.2)
      exact ⟨wCall, eCall, ModFlatStep.refl hbCall hmCall, hx0Res⟩
  | none =>
      have hΓfCall : ModFnCtxOk pkg myIdx widths0 env0 ΓmCall Γf :=
        hΓf.mono_memo (fun ms hms => hsubCall ms (.tail _ hms))
      have hVarCtx : VarCtxOk wCall eCall [⟨fa, (vx, argSlot)⟩] := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h
        · exact hvxOk
        · cases h
      obtain ⟨wAfter, eAfter, sAfter, hresOk⟩ := flattenModEExpr_ok (hbody vx argSlot)
        hΓfCall bCall wCall eCall hbCall hmCall hVarCtx
      let bIns := (flattenModEExpr (body2 argSlot) bCall).1.insertMemo fnId argSlot
        (flattenModEExpr (body2 argSlot) bCall).2
      have hmsMem : msNew ∈ ΓmCall := hsubCall msNew (.head _)
      have hbIns : ModBuilderOk pkg myIdx widths0 env0 bIns wAfter eAfter :=
        ⟨sAfter.bOk.wf, sAfter.bOk.ev, sAfter.bOk.szW, sAfter.bOk.szE, fun _ he => by
          cases he with
          | head => exact sAfter.fnEq ▸ hmCall.fnBd msNew hmsMem
          | tail _ he' => exact sAfter.bOk.memoFnBd _ he'⟩
      have hmIns : ModMemoOk ΓmCall bIns wAfter eAfter :=
        ⟨sAfter.mOk.nodup, sAfter.mOk.fnBd, fun entry he ms hms hfeq => by
          cases he with
          | head =>
              cases mod_nodup_fnId_eq sAfter.mOk.nodup hms hmsMem hfeq
              exact ⟨vx, hvxOk.mono sAfter.ext, hresOk⟩
          | tail _ he' => exact sAfter.mOk.entriesOk entry he' ms hms hfeq⟩
      exact ⟨wAfter, eAfter, ⟨hbIns, sAfter.ext, sAfter.fnEq, hmIns⟩, hresOk⟩

private theorem flattenModFnsAt_retFn {a b : QType} (callees : List (Option Nat))
    (h1 h2 : String) (body : QSlot a → QEExpr QSlot QModFn b) (b0 : ModFlatBuilder) (s : Nat) :
    flattenModFnsAt callees (.retFn h1 h2 body) b0 s = flattenModEExpr (body s) b0 := by
  cases callees with
  | nil => rfl
  | cons oc _ => cases oc <;> rfl

private theorem flattenModFnsAt_ok {pkg : ModWordPkg} {myIdx : Nat}
    {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)}
    {Γf : QFnCtx QType.interpFn QModFn} {a b : QType}
    {fs1 : QFns QType.interp QType.interpFn a b} {fs2 : QFns QSlot QModFn a b}
    (hrel : QFnsRel Γf fs1 fs2) :
    ∀ (callees : List (Option Nat)) (Γm : List MemoSpec) (b0 : ModFlatBuilder)
      (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (rootArgSlot : Nat) (x : a.interp),
      CalleesOk pkg myIdx callees fs1 →
      ModBuilderOk pkg myIdx widths0 env0 b0 widths env →
      ModMemoOk Γm b0 widths env →
      ModFnCtxOk pkg myIdx widths0 env0 Γm Γf →
      SlotOk widths env a rootArgSlot x →
      let (b', outSlot) := flattenModFnsAt callees fs2 b0 rootArgSlot
      ∃ (Γm' : List MemoSpec) (widths' : Array Nat) (env' : Array (Σ w : Nat, BitVec w)),
        (∀ ms ∈ Γm, ms ∈ Γm') ∧ ModBuilderOk pkg myIdx widths0 env0 b' widths' env' ∧
        EnvExt widths env widths' env' ∧ ModMemoOk Γm' b' widths' env' ∧
        SlotOk widths' env' b outSlot (fs1.interp x) := by
  induction hrel with
  | @letFn Γf fa fb _ _ _ _ body1 body2 _ _ hbody _ ihcont =>
      intro callees Γm b0 widths env rootArgSlot x hCal hb0 hm0 hΓf hargOk
      cases callees with
      | nil =>
          dsimp only [flattenModFnsAt, QFns.interp]
          have ⟨hb1, hm1, hfnOk⟩ := localMemoFn_ok hbody b0 hb0 hm0 hΓf
          have hΓf1 := modFnCtxOk_cons hfnOk (hΓf.mono_memo (fun _ h => .tail _ h))
          obtain ⟨Γm', w', e', hsub', hb', hext', hm', hres⟩ :=
            ihcont _ _ [] _ _ widths env rootArgSlot x trivial hb1 hm1 hΓf1 hargOk
          exact ⟨Γm', w', e', fun ms hms => hsub' ms (.tail _ hms), hb', hext', hm', hres⟩
      | cons oc restIds =>
          cases oc with
          | none =>
              dsimp only [flattenModFnsAt, QFns.interp]
              have ⟨hb1, hm1, hfnOk⟩ := localMemoFn_ok hbody b0 hb0 hm0 hΓf
              have hΓf1 := modFnCtxOk_cons hfnOk (hΓf.mono_memo (fun _ h => .tail _ h))
              obtain ⟨Γm', w', e', hsub', hb', hext', hm', hres⟩ :=
                ihcont _ _ restIds _ _ widths env rootArgSlot x hCal hb1 hm1 hΓf1 hargOk
              exact ⟨Γm', w', e', fun ms hms => hsub' ms (.tail _ hms), hb', hext', hm', hres⟩
          | some c =>
              dsimp only [flattenModFnsAt, QFns.interp]
              obtain ⟨hcLt, hCf, hSem, hCalRest⟩ := hCal
              let callFn : QModFn fa fb := fun bCall argSlot =>
                bCall.emit (.call c fa.size fb.size argSlot)
              have hCallOk : ModFnOk pkg myIdx widths0 env0 Γm
                  (fun v => (body1 v).interp) callFn :=
                fun _ _ bCall wCall eCall argSlot vx hbCall hmCall hvxOk =>
                  modEmitCall_ok (fSem := fun v => (body1 v).interp)
                    hbCall hmCall hcLt hCf (hSem vx) hvxOk
              have hΓf1 := modFnCtxOk_cons hCallOk hΓf
              exact ihcont _ callFn restIds Γm b0 widths env rootArgSlot x
                hCalRest hb0 hm0 hΓf1 hargOk
  | @retFn _ _ _ _ _ _ _ hbody =>
      intro callees Γm b0 widths env rootArgSlot x _ hb0 hm0 hΓf hargOk
      rw [flattenModFnsAt_retFn]; dsimp only [QFns.interp]
      obtain ⟨w', e', s', hres⟩ :=
        flattenModEExpr_ok (hbody x rootArgSlot) hΓf b0 widths env hb0 hm0
          (modVarCtxOk_cons hargOk fun _ h => nomatch h)
      exact ⟨Γm, w', e', fun _ h => h, s'.bOk, s'.ext, s'.mOk, hres⟩

/-- `QFns.letFnCount` is invariant across all relational PHOAS instantiations (`QFnsRel`). -/
theorem QFns.letFnCount_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {a b : QType}
    {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b}
    (d1 : ∀ {x y : QType}, fn1 x y) (d2 : ∀ {x y : QType}, fn2 x y)
    (hrel : QFnsRel Γf fs1 fs2) :
    QFns.letFnCount d1 fs1 = QFns.letFnCount d2 fs2 := by
  induction hrel with
  | letFn _ _ _ _ ih =>
      dsimp only [QFns.letFnCount]
      exact congrArg (1 + ·) (ih d1 d2)
  | retFn _ _ _ => rfl

private theorem calleesOk_bindQFns_rel {pkg : ModWordPkg} {myIdx c : Nat}
    {Γs : QFnCtx QType.interpFn QModFn} {fa fb a b : QType}
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (rest : List (Option Nat))
    {sub1 : QFns QType.interp QType.interpFn fa fb} {sub2 : QFns QSlot QModFn fa fb}
    (hrel : QFnsRel Γs sub1 sub2)
    (hcLt : c < myIdx)
    (hCf : ∃ cf : ModWordFn, pkg.fns[c]? = some cf ∧ cf.inW = fa.size ∧ cf.outW = fb.size)
    (hSub : ∀ v : fa.interp,
      pkg.evalFnW c fa.size fb.size (fa.pack v) = fb.pack (sub1.interp v))
    (hCont : CalleesOk pkg myIdx rest (cont sub1.interp)) :
    CalleesOk pkg myIdx
      (List.replicate (QFns.letFnCount (fun {_ _} b _ => (b, 0)) sub2) none ++ some c :: rest)
      (bindQFns sub1 cont) := by
  induction hrel with
  | letFn _ _ _ _ ih =>
      dsimp only [bindQFns, QFns.letFnCount, QFns.interp] at hSub hCont ⊢
      rw [Nat.add_comm 1 _, List.replicate_succ, List.cons_append]
      exact ih _ (fun b _ => (b, 0)) cont hCf hSub hCont
  | retFn _ _ _ =>
      dsimp only [bindQFns, QFns.letFnCount, List.replicate_zero, List.nil_append, CalleesOk]
      exact ⟨hcLt, hCf, hSub, hCont⟩

/-- **O(1) Modular `bindQFns` Callee Composition (`<= std3`):**
For any closed well-formed child module `sub`, `bindCallee sub c ++ rest` satisfies `CalleesOk`
on `bindQFns (sub _ _) cont` using ONLY `sub`'s own `ModWordPkg.evalFnW` soundness theorem —
never unfolding `sub`'s body or inspecting its internal `letFn`s! -/
theorem calleesOk_bindQFns {pkg : ModWordPkg} {myIdx c : Nat} {fa fb a b : QType}
    {sub : ∀ var fn, QFns var fn fa fb} (hSubWf : QFns.Wf sub)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (rest : List (Option Nat))
    (hcLt : c < myIdx)
    (hCf : ∃ cf : ModWordFn, pkg.fns[c]? = some cf ∧ cf.inW = fa.size ∧ cf.outW = fb.size)
    (hSub : ∀ v : fa.interp,
      pkg.evalFnW c fa.size fb.size (fa.pack v) =
        fb.pack ((sub QType.interp QType.interpFn).interp v))
    (hCont : CalleesOk pkg myIdx rest (cont (sub QType.interp QType.interpFn).interp)) :
    CalleesOk pkg myIdx (bindCallee sub c ++ rest)
      (bindQFns (sub QType.interp QType.interpFn) cont) := by
  simpa [bindCallee, List.append_assoc] using
    calleesOk_bindQFns_rel cont rest (hSubWf QType.interp QSlot QType.interpFn QModFn)
      hcLt hCf hSub hCont

private theorem flattenModQFnsOpt_core {a b : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b)
    (hwf : QFns.Wf fs)
    (hCallees : CalleesOk pkg myIdx callees (fs QType.interp QType.interpFn))
    (raw : BitVec a.size) :
    let mf := flattenModQFnsOpt callees fs
    ∃ widths',
      checkModWordOpsWf pkg myIdx #[a.size] mf.stmts.toList = some widths' ∧
      SlotOk widths'
        (evalModWordOpsWith pkg (pkgEvalC pkg myIdx) myIdx #[⟨a.size, raw⟩] mf.stmts.toList)
        b mf.outSlot ((fs QType.interp QType.interpFn).interp (a.unpack raw)) := by
  dsimp only [flattenModQFnsOpt, ModFlatBuilder.toStmts]
  let widths0 : Array Nat := #[a.size]
  let env0 : Array (Σ w : Nat, BitVec w) := #[⟨a.size, raw⟩]
  have hb0 : ModBuilderOk pkg myIdx widths0 env0 (ModFlatBuilder.init 1) widths0 env0 :=
    ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  have hm0 : ModMemoOk [] (ModFlatBuilder.init 1) widths0 env0 :=
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hraw0 : RawSlotOk widths0 env0 a.size 0 raw :=
    ⟨by dsimp only [widths0, checkSlotWidth]; simp, by dsimp only [env0, lookupBv]; simp⟩
  obtain ⟨w1, e1, s1, hinOk⟩ := liftWordFlat_ok hb0 hm0
    (fun fb => canonicalizeSlot a fb 0)
    (canonicalizeSlot_ok a (FlatBuilder.init 1) widths0 env0 0 raw
      (init_wordBuilderOk hb0.szW hb0.szE) (init_wordMemoOk 1) hraw0)
  obtain ⟨_, w2, e2, _, hb2, _, _, houtOk⟩ :=
    flattenModFnsAt_ok (hwf QType.interp QSlot QType.interpFn QModFn)
      callees [] _ w1 e1 _ (a.unpack raw) hCallees s1.bOk s1.mOk (fun _ h => nomatch h) hinOk
  exact ⟨w2, hb2.wf, hb2.ev ▸ houtOk⟩

/-- Every well-formed `QFns` with matching callees flattens to a structurally valid, acyclic
`ModWordFn` (`<= std3`). -/
theorem flattenModQFnsOpt_checkWf {a b : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b)
    (hwf : QFns.Wf fs)
    (hCallees : CalleesOk pkg myIdx callees (fs QType.interp QType.interpFn)) :
    (flattenModQFnsOpt callees fs).checkWf pkg myIdx = true := by
  obtain ⟨widths', hOps, houtOk⟩ :=
    flattenModQFnsOpt_core pkg myIdx callees fs hwf hCallees 0#a.size
  unfold ModWordFn.checkWf
  dsimp only [flattenModQFnsOpt] at hOps houtOk ⊢
  rw [hOps]
  exact houtOk.1

/-- Raw bitvector soundness of `flattenModQFnsOpt` via `ModWordPkg.evalFnW` (`<= std3`, handles
non-canonical `Either` padding via `canonicalizeSlot`). -/
theorem flattenModQFnsOpt_sound_raw {a b : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b)
    (hEntry : pkg.fns[myIdx]? = some (flattenModQFnsOpt callees fs))
    (hwf : QFns.Wf fs)
    (hCallees : CalleesOk pkg myIdx callees (fs QType.interp QType.interpFn))
    (raw : BitVec a.size) :
    pkg.evalFnW myIdx a.size b.size raw =
      b.pack ((fs QType.interp QType.interpFn).interp (a.unpack raw)) := by
  obtain ⟨_, _, houtOk⟩ := flattenModQFnsOpt_core pkg myIdx callees fs hwf hCallees raw
  have hGetD : pkg.fns.getD myIdx default = flattenModQFnsOpt callees fs := by
    rw [Array.getD_eq_getD_getElem?, hEntry, Option.getD_some]
  unfold ModWordPkg.evalFnW
  rw [ModWordPkg.evalFn_unfold]
  dsimp only
  have hInW : (pkg.fns.getD myIdx default).inW = a.size := by rw [hGetD]; rfl
  have hOutW : (pkg.fns.getD myIdx default).outW = b.size := by rw [hGetD]; rfl
  have hStmts : (pkg.fns.getD myIdx default).stmts = (flattenModQFnsOpt callees fs).stmts := by
    rw [hGetD]
  have hOutS : (pkg.fns.getD myIdx default).outSlot = (flattenModQFnsOpt callees fs).outSlot := by
    rw [hGetD]
  have hEvalCEq :
      (fun (c : Nat) (v : BitVec (pkg.fns.getD c default).inW) =>
        if _ : c < myIdx then pkg.evalFn c v else 0#(pkg.fns.getD c default).outW) =
      pkgEvalC pkg myIdx := rfl
  rw [hEvalCEq]
  have hCastEnv :
      (#[⟨(pkg.fns.getD myIdx default).inW, raw.setWidth (pkg.fns.getD myIdx default).inW⟩] :
        Array (Σ w : Nat, BitVec w)) = #[⟨a.size, raw⟩] := by
    generalize (pkg.fns.getD myIdx default).inW = w at hInW ⊢
    subst hInW; simp
  rw [hStmts, hOutS, hCastEnv]
  generalize (pkg.fns.getD myIdx default).outW = ow at hOutW ⊢
  subst hOutW
  simpa using houtOk.2

/-- **Modular Flattening Soundness (`flattenModQFnsOpt_sound`, `<= std3`, O(1) per module):**
If every `some c` in `callees` denotes its child module in `pkg`, then `pkg.evalFnW myIdx` agrees
bit-for-bit with `(fs QType.interp QType.interpFn).interp` under `QType.pack`! -/
theorem flattenModQFnsOpt_sound {a b : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b)
    (hEntry : pkg.fns[myIdx]? = some (flattenModQFnsOpt callees fs))
    (hwf : QFns.Wf fs)
    (hCallees : CalleesOk pkg myIdx callees (fs QType.interp QType.interpFn)) :
    ∀ x : a.interp,
      pkg.evalFnW myIdx a.size b.size (a.pack x) =
        b.pack ((fs QType.interp QType.interpFn).interp x) := fun x => by
  rw [flattenModQFnsOpt_sound_raw pkg myIdx callees fs hEntry hwf hCallees (a.pack x),
      QType.unpack_pack]

/-- Well-formedness of `flattenModQFns` (`List Nat` callee list). -/
theorem flattenModQFns_checkWf {a b : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (calleeIds : List Nat)
    (fs : ∀ var fn, QFns var fn a b)
    (hwf : QFns.Wf fs)
    (hCallees : CalleesOk pkg myIdx (calleeIds.map some) (fs QType.interp QType.interpFn)) :
    (flattenModQFns calleeIds fs).checkWf pkg myIdx = true :=
  flattenModQFnsOpt_checkWf pkg myIdx (calleeIds.map some) fs hwf hCallees

/-- **Modular Flattening Soundness (`flattenModQFns_sound`, `<= std3`):**
For `flattenModQFns calleeIds fs`, `pkg.evalFnW myIdx a.size b.size (a.pack x)` equals
`b.pack ((fs QType.interp QType.interpFn).interp x)` for every `x : a.interp`! -/
theorem flattenModQFns_sound {a b : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (calleeIds : List Nat)
    (fs : ∀ var fn, QFns var fn a b)
    (hEntry : pkg.fns[myIdx]? = some (flattenModQFns calleeIds fs))
    (hwf : QFns.Wf fs)
    (hCallees : CalleesOk pkg myIdx (calleeIds.map some) (fs QType.interp QType.interpFn)) :
    ∀ x : a.interp,
      pkg.evalFnW myIdx a.size b.size (a.pack x) =
        b.pack ((fs QType.interp QType.interpFn).interp x) :=
  flattenModQFnsOpt_sound pkg myIdx (calleeIds.map some) fs hEntry hwf hCallees

/-- Well-formedness of `flattenModQSeq` for any sequential `QSeqModule In State Out`. -/
theorem flattenModQSeq_checkWf {In State Out : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (callees : List (Option Nat))
    (m : QSeqModule In State Out)
    (hwf : m.Wf)
    (hCallees : CalleesOk pkg myIdx callees (m.step QType.interp QType.interpFn)) :
    (flattenModQSeq callees m).checkWf pkg myIdx = true :=
  flattenModQFnsOpt_checkWf pkg myIdx callees m.step hwf.1 hCallees

/-- **Modular Sequential Step Soundness (`flattenModQSeq_sound`, `<= std3`):**
Exact bit-packed single-cycle step equivalence between `m.stepFn st inp` and
`pkg.evalFnW myIdx (State.size + In.size) (State.size + Out.size)` on
`State.pack st ++ In.pack inp`. -/
theorem flattenModQSeq_sound {In State Out : QType}
    (pkg : ModWordPkg) (myIdx : Nat) (callees : List (Option Nat))
    (m : QSeqModule In State Out)
    (hEntry : pkg.fns[myIdx]? = some (flattenModQSeq callees m))
    (hwf : m.Wf)
    (hCallees : CalleesOk pkg myIdx callees (m.step QType.interp QType.interpFn))
    (st : State.interp) (inp : In.interp) :
    let (st', out) := m.stepFn st inp
    pkg.evalFnW myIdx (State.size + In.size) (State.size + Out.size)
        (State.pack st ++ In.pack inp) =
      State.pack st' ++ Out.pack out :=
  flattenModQFnsOpt_sound pkg myIdx callees m.step hEntry hwf.1 hCallees (st, inp)

end

/-! ## 4. Deterministic `W2AG` v1 Binary Wire Codec (`encodeModWordFnBA`, `parseModWordPkg`) -/

@[expose] public section

/-- Little-endian `"W2AG"` magic (`0x47413257`). -/
def w2agMagic : UInt32 := 0x47413257

/-- `W2AG` wire format version (`1`). -/
def w2agVersion : UInt32 := 1

/-- Extract `k` little-endian 32-bit limbs of `n` starting at limb index `off`. -/
def natToU32LimbsAux (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | off, k + 1 => ((n >>> (32 * off)) &&& 0xFFFFFFFF) :: natToU32LimbsAux n (off + 1) k

/-- Reassemble a `Nat` from little-endian 32-bit limbs. -/
def u32LimbsToNat : List UInt32 → Nat
  | [] => 0
  | w :: rest => w.toNat + (u32LimbsToNat rest <<< 32)

/-- Encode one `ModWordOp` into self-delimiting little-endian `u32` words. -/
def encodeModWordOpWords : ModWordOp → List Nat
  | .prim (.const w val) =>
      let nLimbs := (w + 31) / 32
      0 :: w :: nLimbs :: natToU32LimbsAux val.toNat 0 nLimbs
  | .prim (.not w a) => [1, w, a]
  | .prim (.and w a b) => [2, w, a, b]
  | .prim (.or w a b) => [3, w, a, b]
  | .prim (.xor w a b) => [4, w, a, b]
  | .prim (.add w a b) => [5, w, a, b]
  | .prim (.sub w a b) => [6, w, a, b]
  | .prim (.mul w a b) => [7, w, a, b]
  | .prim (.shl w nw a s) => [8, w, nw, a, s]
  | .prim (.lshr w nw a s) => [9, w, nw, a, s]
  | .prim (.ashr w nw a s) => [10, w, nw, a, s]
  | .prim (.eq w a b) => [11, w, a, b]
  | .prim (.ult w a b) => [12, w, a, b]
  | .prim (.slt w a b) => [13, w, a, b]
  | .prim (.extract aw lo len a) => [14, aw, lo, len, a]
  | .prim (.concat w1 w2 hi lo) => [15, w1, w2, hi, lo]
  | .prim (.zext aw w' a) => [16, aw, w', a]
  | .prim (.sext aw w' a) => [17, aw, w', a]
  | .prim (.rep ew n a) => [18, ew, n, a]
  | .prim (.ite w c t f) => [19, w, c, t, f]
  | .call calleeIdx inW outW argSlot => [20, calleeIdx, inW, outW, argSlot]

/-- Encode one `ModWordFn` into self-delimiting little-endian `u32` words:
`[inW, outW, outSlot, stmts.size, op_0..., op_{n-1}...]`. -/
def encodeModWordFnWords (f : ModWordFn) : List Nat :=
  [f.inW, f.outW, f.outSlot, f.stmts.size] ++ f.stmts.toList.flatMap encodeModWordOpWords

/-- Encode one `ModWordFn` into canonical little-endian bytes (`List UInt8`). -/
def encodeModWordFn (f : ModWordFn) : List UInt8 :=
  u32sLE (encodeModWordFnWords f)

/-- Kernel-fast `SizedBytes` encoder for one `ModWordOp` (`≤ 5` words for non-const ops). -/
def encodeModWordOpSized (op : ModWordOp) : SizedBytes :=
  let ws := encodeModWordOpWords op
  ⟨4 * ws.length, packWordsRev 1 (ws.reverse.map (· &&& 0xFFFFFFFF))⟩

/-- Single pairwise `sbConcat` merge pass (halves list length per pass). -/
def sbPairPass : List SizedBytes → List SizedBytes
  | [] => []
  | [a] => [a]
  | a :: b :: rest => sbConcat a b :: sbPairPass rest

/-- Bottom-up balanced `sbConcat` over `List SizedBytes` (`O(log₂ N)` passes, `O(N log N)` GMP
time, zero `Array.getD` indexing; `depth = 20` handles up to `2^20 = 1,048,576` chunks). -/
def sbConcatBalancedAux : Nat → List SizedBytes → SizedBytes
  | _, [] => sbEmpty
  | _, [a] => a
  | 0, a :: rest => sbConcat a (sbConcatList rest)
  | d + 1, xs => sbConcatBalancedAux d (sbPairPass xs)

/-- Kernel-fast `O(N log N)` `SizedBytes` encoder for one `ModWordFn`
(ready for per-module `.olean`-cached `rfl` certs concatenated via `FastEncode.sbConcatList`). -/
def encodeModWordFnSized (f : ModWordFn) : SizedBytes :=
  let hdr : SizedBytes :=
    ⟨16, packWordsRev 1 ([f.stmts.size, f.outSlot, f.outW, f.inW].map (· &&& 0xFFFFFFFF))⟩
  sbConcat hdr (sbConcatBalancedAux 20 (f.stmts.toList.map encodeModWordOpSized))

def pushWord32LE (ba : ByteArray) (w : Nat) : ByteArray :=
  let ba := ba.push (UInt8.ofNat (w &&& 0xFF))
  let ba := ba.push (UInt8.ofNat ((w >>> 8) &&& 0xFF))
  let ba := ba.push (UInt8.ofNat ((w >>> 16) &&& 0xFF))
  ba.push (UInt8.ofNat ((w >>> 24) &&& 0xFF))

/-- Fast runtime `ByteArray` encoder for one `ModWordFn`. -/
def encodeModWordFnBA (f : ModWordFn) : ByteArray := Id.run do
  let ws := encodeModWordFnWords f
  let mut ba := ByteArray.emptyWithCapacity (4 * ws.length)
  for w in ws do ba := pushWord32LE ba w
  return ba

/-- Encode a `ModWordPkg` header `[w2agMagic, w2agVersion, nFns]` as canonical bytes. -/
def encodeModWordPkgHdr (nFns : Nat) : List UInt8 :=
  u32sLE [w2agMagic.toNat, w2agVersion.toNat, nFns]

/-- Encode a complete `ModWordPkg` into canonical `W2AG` v1 bytes (`List UInt8`). -/
def encodeModWordPkg (pkg : ModWordPkg) : List UInt8 :=
  encodeModWordPkgHdr pkg.fns.size ++ (pkg.fns.toList.map encodeModWordFn).flatten

/-- Fast runtime `ByteArray` encoder for a complete `ModWordPkg`. -/
def encodeModWordPkgBA (pkg : ModWordPkg) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity 12
  ba := pushWord32LE ba w2agMagic.toNat
  ba := pushWord32LE ba w2agVersion.toNat
  ba := pushWord32LE ba pkg.fns.size
  for f in pkg.fns do
    for w in encodeModWordFnWords f do
      ba := pushWord32LE ba w
  return ba

def rd32Stream : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let w := b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
               (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      some (w, rest)
  | _ => none

def rdNat32Stream (bs : List UInt8) : Option (Nat × List UInt8) :=
  match rd32Stream bs with
  | some (w, rest) => some (w.toNat, rest)
  | none => none

def rdU32LimbsStream : Nat → List UInt8 → List UInt32 → Option (List UInt32 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | k + 1, bs, acc =>
      match rd32Stream bs with
      | none => none
      | some (w, rest) => rdU32LimbsStream k rest (w :: acc)

/-- Parse one self-delimiting `ModWordOp` in `O(1)` from a byte stream. -/
def parseModWordOp (bs : List UInt8) : Option (ModWordOp × List UInt8) := do
  let (tag, r1) ← rdNat32Stream bs
  match tag with
  | 0 =>
      let (w, r2) ← rdNat32Stream r1
      let (nLimbs, r3) ← rdNat32Stream r2
      if nLimbs != (w + 31) / 32 then none
      else
        let (limbs, r4) ← rdU32LimbsStream nLimbs r3 []
        some (.prim (.const w (BitVec.ofNat w (u32LimbsToNat limbs))), r4)
  | 1 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2
      some (.prim (.not w a), r3)
  | 2 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.and w a b), r4)
  | 3 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.or w a b), r4)
  | 4 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.xor w a b), r4)
  | 5 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.add w a b), r4)
  | 6 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.sub w a b), r4)
  | 7 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.mul w a b), r4)
  | 8 =>
      let (w, r2) ← rdNat32Stream r1; let (nw, r3) ← rdNat32Stream r2
      let (a, r4) ← rdNat32Stream r3; let (s, r5) ← rdNat32Stream r4
      some (.prim (.shl w nw a s), r5)
  | 9 =>
      let (w, r2) ← rdNat32Stream r1; let (nw, r3) ← rdNat32Stream r2
      let (a, r4) ← rdNat32Stream r3; let (s, r5) ← rdNat32Stream r4
      some (.prim (.lshr w nw a s), r5)
  | 10 =>
      let (w, r2) ← rdNat32Stream r1; let (nw, r3) ← rdNat32Stream r2
      let (a, r4) ← rdNat32Stream r3; let (s, r5) ← rdNat32Stream r4
      some (.prim (.ashr w nw a s), r5)
  | 11 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.eq w a b), r4)
  | 12 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.ult w a b), r4)
  | 13 =>
      let (w, r2) ← rdNat32Stream r1; let (a, r3) ← rdNat32Stream r2; let (b, r4) ← rdNat32Stream r3
      some (.prim (.slt w a b), r4)
  | 14 =>
      let (aw, r2) ← rdNat32Stream r1; let (lo, r3) ← rdNat32Stream r2
      let (len, r4) ← rdNat32Stream r3; let (a, r5) ← rdNat32Stream r4
      some (.prim (.extract aw lo len a), r5)
  | 15 =>
      let (w1, r2) ← rdNat32Stream r1; let (w2, r3) ← rdNat32Stream r2
      let (hi, r4) ← rdNat32Stream r3; let (lo, r5) ← rdNat32Stream r4
      some (.prim (.concat w1 w2 hi lo), r5)
  | 16 =>
      let (aw, r2) ← rdNat32Stream r1; let (w', r3) ← rdNat32Stream r2
      let (a, r4) ← rdNat32Stream r3
      some (.prim (.zext aw w' a), r4)
  | 17 =>
      let (aw, r2) ← rdNat32Stream r1; let (w', r3) ← rdNat32Stream r2
      let (a, r4) ← rdNat32Stream r3
      some (.prim (.sext aw w' a), r4)
  | 18 =>
      let (ew, r2) ← rdNat32Stream r1; let (n, r3) ← rdNat32Stream r2
      let (a, r4) ← rdNat32Stream r3
      some (.prim (.rep ew n a), r4)
  | 19 =>
      let (w, r2) ← rdNat32Stream r1; let (c, r3) ← rdNat32Stream r2
      let (t, r4) ← rdNat32Stream r3; let (f, r5) ← rdNat32Stream r4
      some (.prim (.ite w c t f), r5)
  | 20 =>
      let (c, r2) ← rdNat32Stream r1; let (inW, r3) ← rdNat32Stream r2
      let (outW, r4) ← rdNat32Stream r3; let (argS, r5) ← rdNat32Stream r4
      some (.call c inW outW argS, r5)
  | _ => none

def parseModWordOpsAux :
    Nat → List UInt8 → Array ModWordOp → Option (Array ModWordOp × List UInt8)
  | 0, bs, acc => some (acc, bs)
  | k + 1, bs, acc =>
      match parseModWordOp bs with
      | none => none
      | some (op, rest) => parseModWordOpsAux k rest (acc.push op)

/-- Parse one self-delimiting `ModWordFn` in linear time from a byte stream. -/
def parseModWordFn (bs : List UInt8) : Option (ModWordFn × List UInt8) := do
  let (inW, r1) ← rdNat32Stream bs
  let (outW, r2) ← rdNat32Stream r1
  let (outSlot, r3) ← rdNat32Stream r2
  let (nStmts, r4) ← rdNat32Stream r3
  let (stmts, r5) ← parseModWordOpsAux nStmts r4 (Array.mkEmpty nStmts)
  some ({ inW := inW, outW := outW, stmts := stmts, outSlot := outSlot }, r5)

def parseModWordFnsAux :
    Nat → List UInt8 → Array ModWordFn → Option (Array ModWordFn × List UInt8)
  | 0, bs, acc => some (acc, bs)
  | k + 1, bs, acc =>
      match parseModWordFn bs with
      | none => none
      | some (f, rest) => parseModWordFnsAux k rest (acc.push f)

/-- Parse a complete `W2AG` v1 `ModWordPkg` in `O(N)` time (exact EOF check). -/
def parseModWordPkg (bs : List UInt8) : Option ModWordPkg := do
  let (magic, r1) ← rd32Stream bs
  let (ver, r2) ← rd32Stream r1
  let (nFns, r3) ← rdNat32Stream r2
  if magic != w2agMagic || ver != w2agVersion then none
  else
    let (fns, r4) ← parseModWordFnsAux nFns r3 (Array.mkEmpty nFns)
    if r4.isEmpty then some { fns := fns } else none

end

public section

private theorem sbConcat_assoc {a b c : SizedBytes}
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    sbConcat (sbConcat a b) c = sbConcat a (sbConcat b c) := by
  rw [sbConcat_eq_ofList (sbConcat_valid ha hb) hc,
    sbConcat_eq_ofList ha (sbConcat_valid hb hc),
    toList_sbConcat ha hb, toList_sbConcat hb hc, List.append_assoc]

private theorem sbConcat_empty_right {a : SizedBytes} (ha : a.Valid) :
    sbConcat a sbEmpty = a := by
  rw [sbConcat_eq_ofList ha sbEmpty_valid, toList_sbEmpty, List.append_nil,
    SizedBytes.ofList_toList ha]

private theorem sbPairPass_valid : ∀ (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → ∀ y ∈ sbPairPass xs, y.Valid
  | [], _, _, hy => nomatch hy
  | [a], hxs, y, hy => by
    simp only [sbPairPass, List.mem_singleton] at hy
    subst hy
    exact hxs y List.mem_cons_self
  | a :: b :: rest, hxs, y, hy => by
    have ha := hxs a (by simp)
    have hb := hxs b (by simp)
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact sbConcat_valid ha hb
    · exact sbPairPass_valid rest (fun z hz => hxs z (by simp [hz])) y hy'

/-- One pairwise `sbConcat` pass preserves `sbConcatList` on valid chunks (`<= std3`). -/
theorem sbPairPass_eq_concat : ∀ (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → sbConcatList (sbPairPass xs) = sbConcatList xs
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hxs => by
    have ha := hxs a (by simp)
    have hb := hxs b (by simp)
    have hrest : ∀ z ∈ rest, z.Valid := fun z hz => hxs z (by simp [hz])
    dsimp only [sbPairPass, sbConcatList]
    rw [sbPairPass_eq_concat rest hrest,
      sbConcat_assoc ha hb (sbConcatList_valid rest hrest)]

/-- Balanced tree concatenation equals linear `sbConcatList` on valid chunks (`<= std3`). -/
theorem sbConcatBalancedAux_eq_sbConcatList : ∀ (d : Nat) (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → sbConcatBalancedAux d xs = sbConcatList xs
  | d, [], _ => by cases d <;> rfl
  | d, [a], hxs => by
    have ha := hxs a List.mem_cons_self
    cases d <;> exact (sbConcat_empty_right ha).symm
  | 0, _ :: _ :: _, _ => rfl
  | d + 1, a :: b :: rest, hxs => by
    dsimp only [sbConcatBalancedAux]
    rw [sbConcatBalancedAux_eq_sbConcatList d _ (sbPairPass_valid _ hxs),
      sbPairPass_eq_concat _ hxs]

private theorem packWordsRev_add (acc : Nat) : ∀ (ws : List Nat),
    packWordsRev acc ws = packWordsRev 0 ws + acc * 2 ^ (32 * ws.length)
  | [] => by simp [packWordsRev]
  | w :: ws => by
    dsimp only [packWordsRev]
    rw [packWordsRev_add ((acc <<< 32) + w) ws, packWordsRev_add ((0 <<< 32) + w) ws]
    simp only [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add, List.length_cons,
      Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (2 ^ 32) (2 ^ (32 * ws.length))]
    omega

private theorem u8_and_ff (n : Nat) : (UInt8.ofNat (n &&& 0xFF)).toNat = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    UInt8.toNat_ofNat', Nat.mod_mod]

private theorem littleEndian_u32LE (w : Nat) :
    littleEndian (u32LE w) = w &&& 0xFFFFFFFF := by
  rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [u32LE, littleEndian, u8_and_ff, Nat.shiftRight_eq_div_pow]
  omega

private theorem u32sLE_length (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, show (u32LE _).length = 4 from rfl, ih]
    simp only [List.length_cons]
    omega

private theorem packWordsRev_zero_masked : ∀ (rev : List Nat),
    packWordsRev 0 (rev.map (· &&& 0xFFFFFFFF)) = littleEndian (u32sLE rev.reverse)
  | [] => rfl
  | w :: rest => by
    simp only [List.map_cons, packWordsRev, Nat.zero_shiftLeft, Nat.zero_add,
      packWordsRev_add (w &&& 0xFFFFFFFF), packWordsRev_zero_masked rest,
      List.reverse_cons, u32sLE, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, littleEndian_append, littleEndian_u32LE,
      List.length_map]
    rw [← show u32sLE rest.reverse = rest.reverse.flatMap u32LE from rfl,
      u32sLE_length, List.length_reverse,
      show 8 * (4 * rest.length) = 32 * rest.length by omega,
      Nat.mul_comm _ (w &&& 0xFFFFFFFF)]

private theorem packWordsRev_masked_eq_ofList (ws : List Nat) :
    (⟨4 * ws.length, packWordsRev 1 (ws.reverse.map (· &&& 0xFFFFFFFF))⟩ : SizedBytes) =
      SizedBytes.ofList (u32sLE ws) := by
  simp only [SizedBytes.ofList, encodeBytes, SizedBytes.mk.injEq, u32sLE_length, true_and]
  rw [packWordsRev_add 1, packWordsRev_zero_masked, List.reverse_reverse,
    List.length_map, List.length_reverse, Nat.one_mul,
    show 32 * ws.length = 8 * (4 * ws.length) by omega]

/-- Unconditional equivalence between `encodeModWordOpSized` and `u32sLE` bytes (`<= std3`). -/
theorem encodeModWordOpSized_eq_ofList (op : ModWordOp) :
    encodeModWordOpSized op = SizedBytes.ofList (u32sLE (encodeModWordOpWords op)) :=
  packWordsRev_masked_eq_ofList (encodeModWordOpWords op)

private theorem sbConcatList_map_encodeModWordOpSized : ∀ (ops : List ModWordOp),
    sbConcatList (ops.map encodeModWordOpSized) =
      SizedBytes.ofList (u32sLE (ops.flatMap encodeModWordOpWords))
  | [] => rfl
  | op :: rest => by
    simp only [List.map_cons, sbConcatList, List.flatMap_cons, encodeModWordOpSized_eq_ofList,
      sbConcatList_map_encodeModWordOpSized rest,
      sbConcat_eq_ofList (SizedBytes.ofList_valid _) (SizedBytes.ofList_valid _),
      SizedBytes.toList_ofList, u32sLE, List.flatMap_append]

/-- Unconditional equivalence between `encodeModWordFnSized` and `encodeModWordFn` (`<= std3`). -/
theorem encodeModWordFnSized_eq_ofList (f : ModWordFn) :
    encodeModWordFnSized f = SizedBytes.ofList (encodeModWordFn f) := by
  have hopsValid : ∀ x ∈ f.stmts.toList.map encodeModWordOpSized, x.Valid := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨op, _, rfl⟩
    rw [encodeModWordOpSized_eq_ofList]
    exact SizedBytes.ofList_valid _
  have hhdr :
      (⟨16, packWordsRev 1 ([f.stmts.size, f.outSlot, f.outW, f.inW].map
        (· &&& 0xFFFFFFFF))⟩ : SizedBytes) =
      SizedBytes.ofList (u32sLE [f.inW, f.outW, f.outSlot, f.stmts.size]) :=
    packWordsRev_masked_eq_ofList [f.inW, f.outW, f.outSlot, f.stmts.size]
  dsimp only [encodeModWordFnSized, encodeModWordFn, encodeModWordFnWords]
  rw [hhdr, sbConcatBalancedAux_eq_sbConcatList 20 _ hopsValid,
    sbConcatList_map_encodeModWordOpSized,
    sbConcat_eq_ofList (SizedBytes.ofList_valid _) (SizedBytes.ofList_valid _),
    SizedBytes.toList_ofList, SizedBytes.toList_ofList]
  simp only [u32sLE, List.flatMap_append]

/-- Unconditional `SizedBytes.Valid` certificate for `encodeModWordFnSized` (`<= std3`). -/
theorem encodeModWordFnSized_valid (f : ModWordFn) : (encodeModWordFnSized f).Valid := by
  rw [encodeModWordFnSized_eq_ofList]
  exact SizedBytes.ofList_valid _

end

/-! ## 5. Multi-Call Modular Kernel Self-Tests & Axiom Hygiene (`<= std3`) -/

section SelfTest

private def testLeafAdd (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 8) (.bits 8)) (.bits 8) :=
  .retFn "leaf_add" "arg" fun arg =>
    .ret (.binop .add (.get (.pairL .hole (.bits 8)) (.var arg) (.const (t := .unit) 0#0))
                      (.get (.pairR (.bits 8) .hole) (.var arg) (.const (t := .unit) 0#0)))

private def testLeafXor (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 8) (.bits 8)) (.bits 8) :=
  .retFn "leaf_xor" "arg" fun arg =>
    .ret (.binop .xor (.get (.pairL .hole (.bits 8)) (.var arg) (.const (t := .unit) 0#0))
                      (.get (.pairR (.bits 8) .hole) (.var arg) (.const (t := .unit) 0#0)))

private def testParentGlue (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 8) (.bits 8)) (.bits 8) :=
  bindQFns (testLeafAdd var fn) fun fAdd =>
  bindQFns (testLeafXor var fn) fun fXor =>
  .retFn "parent_glue" "arg" fun arg =>
    .letE "s0" (.call fAdd (.var arg)) fun s0 =>
    .letE "s1" (.call fXor (.var arg)) fun s1 =>
    .letE "p1" (.binop .mkPair (.var s0) (.var s1)) fun p1 =>
    .letE "s2" (.call fAdd (.var p1)) fun s2 =>
    .ret (.call fXor (.binop .mkPair (.var s2) (.var s0)))

private def testModFn0 : ModWordFn := flattenModQFns [] testLeafAdd
private def testModFn1 : ModWordFn := flattenModQFns [] testLeafXor
private def testModFn2 : ModWordFn :=
  flattenModQFnsOpt (bindCallee testLeafAdd 0 ++ bindCallee testLeafXor 1) testParentGlue

private def testModPkg : ModWordPkg := { fns := #[testModFn0, testModFn1, testModFn2] }

private theorem testModPkg_wf : testModPkg.checkWf = true := rfl
private theorem testModPkg_roundtrip :
    parseModWordPkg (encodeModWordPkg testModPkg) = some testModPkg := rfl
private theorem testModFn0_sized_len :
    (encodeModWordFnSized testModFn0).len = (encodeModWordFn testModFn0).length := rfl
private theorem testModFn0_sized_valid : (encodeModWordFnSized testModFn0).Valid := rfl
private theorem testModFn2_sized_valid : (encodeModWordFnSized testModFn2).Valid := rfl

private def testModFnLargeField : ModWordFn :=
  { inW := 2 ^ 32 + 5
  , outW := 8
  , stmts := #[.prim (.not (2 ^ 32 + 1) 0)]
  , outSlot := 2 ^ 33 + 3 }

private theorem testModFnLargeField_sized_valid :
    (encodeModWordFnSized testModFnLargeField).Valid := rfl

private theorem testModFnLargeField_sized_eq :
    encodeModWordFnSized testModFnLargeField =
      SizedBytes.ofList (encodeModWordFn testModFnLargeField) := rfl

private theorem testLeafAdd_wf : QFns.Wf testLeafAdd := fun _ _ _ _ =>
  .retFn _ _ fun _ _ => .ret (.binop _ (.get _ (.var (.head _)) (.const _))
                                       (.get _ (.var (.head _)) (.const _)))

private theorem testLeafXor_wf : QFns.Wf testLeafXor := fun _ _ _ _ =>
  .retFn _ _ fun _ _ => .ret (.binop _ (.get _ (.var (.head _)) (.const _))
                                       (.get _ (.var (.head _)) (.const _)))

private theorem testParentGlue_wf : QFns.Wf testParentGlue := fun _ _ _ _ =>
  QFnsRel.bindClosed testLeafAdd_wf fun _ _ =>
  QFnsRel.bindClosed testLeafXor_wf fun _ _ =>
  .retFn _ _ fun _ _ =>
    .letE _ (.call (.tail _ (.head _)) (.var (.head _))) fun _ _ =>
    .letE _ (.call (.head _) (.var (.tail _ (.head _)))) fun _ _ =>
    .letE _ (.binop _ (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
    .letE _ (.call (.tail _ (.head _)) (.var (.head _))) fun _ _ =>
    .ret (.call (.head _)
      (.binop _ (.var (.head _)) (.var (.tail _ (.tail _ (.tail _ (.head _)))))))

private theorem testParentGlue_sound (x : (QType.pair (.bits 8) (.bits 8)).interp) :
    testModPkg.evalFnW 2 16 8 ((QType.pair (.bits 8) (.bits 8)).pack x) =
      (QType.bits 8).pack ((testParentGlue QType.interp QType.interpFn).interp x) := by
  have h0 := flattenModQFns_sound testModPkg 0 [] testLeafAdd rfl testLeafAdd_wf trivial
  have h1 := flattenModQFns_sound testModPkg 1 [] testLeafXor rfl testLeafXor_wf trivial
  have hCal : CalleesOk testModPkg 2 (bindCallee testLeafAdd 0 ++ bindCallee testLeafXor 1)
      (testParentGlue QType.interp QType.interpFn) := by
    refine calleesOk_bindQFns testLeafAdd_wf _ _ (by decide) ⟨testModFn0, rfl, rfl, rfl⟩ h0 ?_
    simpa using calleesOk_bindQFns testLeafXor_wf _ [] (by decide)
      ⟨testModFn1, rfl, rfl, rfl⟩ h1 trivial
  exact flattenModQFnsOpt_sound testModPkg 2 _ testParentGlue rfl testParentGlue_wf hCal x

end SelfTest

public section

/-- info: 'LeanQbe.T.Examples.Quartz.Backend.flattenModQFns_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flattenModQFns_sound

/-- info: 'LeanQbe.T.Examples.Quartz.Backend.flattenModQFnsOpt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flattenModQFnsOpt_sound

/-- info: 'LeanQbe.T.Examples.Quartz.Backend.flattenModQSeq_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flattenModQSeq_sound

/-- info: 'LeanQbe.T.Examples.Quartz.Backend.calleesOk_bindQFns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calleesOk_bindQFns

/-- info: 'LeanQbe.T.Examples.Quartz.Backend.encodeModWordFnSized_eq_ofList' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encodeModWordFnSized_eq_ofList

/-- info: 'LeanQbe.T.Examples.Quartz.Backend.encodeModWordFnSized_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encodeModWordFnSized_valid

end

end LeanQbe.T.Examples.Quartz.Backend
