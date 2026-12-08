/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
import LeanQbe.T.Examples.Cpc.SmtLib2.Value
import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Dag.View
import LeanQbe.T.Examples.Cpc.Dag.Typing
import LeanQbe.T.Examples.Cpc.Dag.Eval
import LeanQbe.T.Examples.Cpc.Dag.Sound
import LeanQbe.T.Examples.Cpc.Rare.Pat
import LeanQbe.T.Examples.Cpc.Rare.Sem
import LeanQbe.T.Examples.Cpc.Rare.Bytecode
import LeanQbe.T.Examples.Cpc.Rare.Rom
import LeanQbe.T.Examples.Cpc.Rare.Match
import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Lib.Bool
import LeanQbe.T.Examples.Cpc.Rare.Lib.Ite
import LeanQbe.T.Examples.Cpc.Rare.Lib.Eq
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.Wf
meta import LeanQbe.T.Examples.Cpc.Dag.View
meta import LeanQbe.T.Examples.Cpc.Dag.Typing
meta import LeanQbe.T.Examples.Cpc.Rare.Pat
meta import LeanQbe.T.Examples.Cpc.Rare.Sem
meta import LeanQbe.T.Examples.Cpc.Rare.Match
meta import LeanQbe.T.Examples.Cpc.Rare.Dsl
meta import LeanQbe.T.Examples.Cpc.Rare.Lib.Bool
meta import LeanQbe.T.Examples.Cpc.Rare.Lib.Ite
meta import LeanQbe.T.Examples.Cpc.Rare.Lib.Eq

/-!
# CPC RARE Library A Leaf Regression Suite (`RareLibATest`)

M6 private-import leaf verification suite for Library A (`Rare/Lib/{Bool,Ite,Eq}.lean`):
1. Verifies exact rule counts (28 Bool + 17 ITE + 5 Eq/Distinct = 50), unique canonical names,
   and deterministic ROM compilation (`boolRareRom?`, `iteRareRom?`, `eqRareRom?`, `libARom?`)
   with kernel-proved `SemRomSound` (`<= std3`).
2. Exercises accepting and rejecting well-formed `CPC1` DAG fixtures for all 50 rules using both
   the combined `libARom` and per-theory ROMs via `rareVmExec` (`eqOp := NodeOp.eq.toUInt16`)
   and `rareVmExecStep`.
3. Proves end-to-end `DagView` semantic soundness (`rareVmExec_dag_sound` /
   `rareVmExecStep_rom_dag_sound`) over well-formed DAGs, and guards all theorems with
   `#assert_std3` and `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareLibATest

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.Bool
open LeanQbe.T.Examples.Cpc.Rare.Lib.Ite
open LeanQbe.T.Examples.Cpc.Rare.Lib.Eq

/-! ## 1. Library A Census, Deterministic ROM Build, and Soundness -/

def libARareRules : List (String × VerifiedRule) :=
  boolRareRules ++ iteRareRules ++ eqRareRules

def libARom? : Option ByteArray :=
  encodeVerifiedRom (libARareRules.map Prod.snd)

def extractRom (opt : Option ByteArray) : ByteArray :=
  opt.getD ByteArray.empty

def boolRom : ByteArray := extractRom boolRareRom?
def iteRom : ByteArray := extractRom iteRareRom?
def eqRom : ByteArray := extractRom eqRareRom?
def libARom : ByteArray := extractRom libARom?

theorem boolRareRules_len : boolRareRules.length = 28 := rfl
theorem iteRareRules_len : iteRareRules.length = 17 := rfl
theorem eqRareRules_len : eqRareRules.length = 5 := rfl
theorem libARareRules_len : libARareRules.length = 50 := rfl

set_option maxRecDepth 8192 in
theorem boolRareRom?_isSome : boolRareRom?.isSome = true := by decide

set_option maxRecDepth 8192 in
theorem iteRareRom?_isSome : iteRareRom?.isSome = true := by decide

theorem eqRareRom?_isSome : eqRareRom?.isSome = true := by decide

set_option maxRecDepth 16384 in
theorem libARom?_isSome : libARom?.isSome = true := by decide

theorem libARareRules_unique_names :
    (libARareRules.map Prod.fst).eraseDups.length = 50 := by decide

theorem boolRom_eq_some : boolRareRom? = some boolRom := by
  cases hopt : boolRareRom? with
  | none =>
      have hsome := boolRareRom?_isSome
      simp [hopt] at hsome
  | some r =>
      simp [boolRom, extractRom, hopt]

theorem iteRom_eq_some : iteRareRom? = some iteRom := by
  cases hopt : iteRareRom? with
  | none =>
      have hsome := iteRareRom?_isSome
      simp [hopt] at hsome
  | some r =>
      simp [iteRom, extractRom, hopt]

theorem eqRom_eq_some : eqRareRom? = some eqRom := by
  cases hopt : eqRareRom? with
  | none =>
      have hsome := eqRareRom?_isSome
      simp [hopt] at hsome
  | some r =>
      simp [eqRom, extractRom, hopt]

theorem libARom_eq_some : libARom? = some libARom := by
  cases hopt : libARom? with
  | none =>
      have hsome := libARom?_isSome
      simp [hopt] at hsome
  | some r =>
      simp [libARom, extractRom, hopt]

theorem boolRom_sound : SemRomSound boolRom :=
  boolRareRom_sound boolRom_eq_some

theorem iteRom_sound : SemRomSound iteRom :=
  iteRareRom_sound iteRom_eq_some

theorem eqRom_sound : SemRomSound eqRom :=
  eqRareRom_sound eqRom_eq_some

theorem libARom_sound : SemRomSound libARom :=
  encodeVerifiedRom_sound (vrs := libARareRules.map Prod.snd) libARom_eq_some

theorem rom_deterministic :
    encodeVerifiedRom (libARareRules.map Prod.snd) = libARom? := rfl

/-! ## 2. Micro-DAG Builder and Fixture Specification for All 50 Rules -/

structure DagBuild where
  nodes : Array NodeRec := #[]
  pool  : Array UInt32  := #[]
  deriving Repr, Inhabited

def baseSorts : Array SortRec :=
  #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩]

def baseSyms : Array SymRec :=
  #[ ⟨0, .funSym, 0, 0, 0⟩
   , ⟨1, .funSym, 0, 0, 0⟩
   , ⟨2, .funSym, 0, 0, 0⟩
   , ⟨3, .funSym, 0, 0, 0⟩
   , ⟨4, .funSym, 0, 1, 0⟩
   , ⟨5, .funSym, 0, 1, 0⟩
   , ⟨6, .funSym, 0, 1, 0⟩
   , ⟨7, .funSym, 0, 1, 0⟩
   ]

def DagBuild.pushNode (b : DagBuild) (r : NodeRec) : Nat × DagBuild :=
  (b.nodes.size, { b with nodes := b.nodes.push r })

def DagBuild.pushPool (b : DagBuild) (args : List Nat) (op : UInt16) (sortId : UInt32) :
    Nat × DagBuild :=
  let off := b.pool.size.toUInt32
  let pool' := args.foldl (fun p a => p.push a.toUInt32) b.pool
  let b' := { b with pool := pool' }
  b'.pushNode ⟨off, args.length.toUInt32, op, .pooled, sortId⟩

def DagBuild.mkSym (b : DagBuild) (symId : Nat) (sortId : UInt32) : Nat × DagBuild :=
  b.pushNode ⟨symId.toUInt32, 0, NodeOp.symRef.toUInt16, .symRef, sortId⟩

def DagBuild.mk0 (b : DagBuild) (op : NodeOp) (sortId : UInt32 := 0) : Nat × DagBuild :=
  b.pushNode ⟨0, 0, op.toUInt16, .inline0, sortId⟩

def DagBuild.mk1 (b : DagBuild) (op : NodeOp) (a0 : Nat) (sortId : UInt32 := 0) :
    Nat × DagBuild :=
  b.pushNode ⟨a0.toUInt32, 0, op.toUInt16, .inline1, sortId⟩

def DagBuild.mk2 (b : DagBuild) (op : NodeOp) (a0 a1 : Nat) (sortId : UInt32 := 0) :
    Nat × DagBuild :=
  b.pushNode ⟨a0.toUInt32, a1.toUInt32, op.toUInt16, .inline2, sortId⟩

def DagBuild.mkApp (b : DagBuild) (op : NodeOp) (args : List Nat) (sortId : UInt32 := 0) :
    Nat × DagBuild :=
  match args with
  | [] => b.mk0 op sortId
  | [a0] => b.mk1 op a0 sortId
  | [a0, a1] => b.mk2 op a0 a1 sortId
  | _ => b.pushPool args op.toUInt16 sortId

def DagBuild.toDagView (b : DagBuild) : LeanQbe.T.Examples.Cpc.Dag.DagView :=
  let h0 : ProbHeader :=
    { nSorts := baseSorts.size.toUInt32
      nSyms := baseSyms.size.toUInt32
      nNodes := b.nodes.size.toUInt32
      nPool := b.pool.size.toUInt32
      nLit := 0, nAsserts := 0, nLemmas := 0, nDt := 0
      probBytes := 0, romBytes := 0 }
  let hdr := { h0 with probBytes := h0.layout.totalBytes.toUInt32 }
  LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb
    { header := hdr
      sorts := baseSorts
      syms := baseSyms
      nodes := b.nodes
      pool := b.pool
      lits := #[], asserts := #[], lemmas := #[], dt := #[] }

structure RuleFixture where
  ruleName : String
  dag      : LeanQbe.T.Examples.Cpc.Dag.DagView
  lhs      : Nat
  rhs      : Nat
  concl    : Nat
  prems    : Array Nat := #[]
  hints    : Array Nat := #[]
  badDag   : LeanQbe.T.Examples.Cpc.Dag.DagView
  badLhs   : Nat
  badRhs   : Nat
  badPrems : Array Nat := #[]
  badHints : Array Nat := #[]

def mkFix (name : String)
    (mkAcc : DagBuild → Nat × Nat × Array Nat × Array Nat × DagBuild)
    (mkRej : DagBuild → Nat × Nat × Array Nat × Array Nat × DagBuild) : RuleFixture :=
  let (lhs, rhs, prems, hints, bAcc0) := mkAcc {}
  let (concl, bAcc) := bAcc0.mk2 .eq lhs rhs
  let (blhs, brhs, bprems, bhints, bRej) := mkRej {}
  { ruleName := name
    dag := bAcc.toDagView
    lhs, rhs, concl, prems, hints
    badDag := bRej.toDagView
    badLhs := blhs, badRhs := brhs, badPrems := bprems, badHints := bhints }

def mkBaseBools (b : DagBuild) : Nat × Nat × Nat × Nat × Nat × Nat × DagBuild :=
  let (b0, b) := b.mkSym 0 0
  let (b1, b) := b.mkSym 1 0
  let (b2, b) := b.mkSym 2 0
  let (b3, b) := b.mkSym 3 0
  let (t, b) := b.mk0 .boolTrue
  let (f, b) := b.mk0 .boolFalse
  (b0, b1, b2, b3, t, f, b)

def mkBaseInts (b : DagBuild) : Nat × Nat × Nat × Nat × Nat × Nat × DagBuild :=
  let (c, b) := b.mkSym 0 0
  let (i0, b) := b.mkSym 4 1
  let (i1, b) := b.mkSym 5 1
  let (i2, b) := b.mkSym 6 1
  let (t, b) := b.mk0 .boolTrue
  let (f, b) := b.mk0 .boolFalse
  (c, i0, i1, i2, t, f, b)

def boolFixtures : List RuleFixture :=
  [ mkFix "bool-not-true"
      (fun b =>
        let (x, _, _, _, t, f, b) := mkBaseBools b
        let (p, b) := b.mk2 .eq x f
        let (l, b) := b.mk1 .not x
        (l, t, #[p], #[], b))
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (p, b) := b.mk2 .eq x t
        let (l, b) := b.mk1 .not x
        (l, t, #[p], #[], b))
  , mkFix "bool-not-false"
      (fun b =>
        let (x, _, _, _, t, f, b) := mkBaseBools b
        let (p, b) := b.mk2 .eq x t
        let (l, b) := b.mk1 .not x
        (l, f, #[p], #[], b))
      (fun b =>
        let (x, _, _, _, _, f, b) := mkBaseBools b
        let (p, b) := b.mk2 .eq x f
        let (l, b) := b.mk1 .not x
        (l, f, #[p], #[], b))
  , mkFix "bool-eq-true"
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .eq x t
        (l, x, #[], #[], b))
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .eq x t
        (l, y, #[], #[], b))
  , mkFix "bool-eq-false"
      (fun b =>
        let (x, _, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .eq x f
        let (r, b) := b.mk1 .not x
        (l, r, #[], #[], b))
      (fun b =>
        let (x, _, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .eq x f
        (l, x, #[], #[], b))
  , mkFix "bool-eq-nrefl"
      (fun b =>
        let (x, _, _, _, _, f, b) := mkBaseBools b
        let (nx, b) := b.mk1 .not x
        let (l, b) := b.mk2 .eq x nx
        (l, f, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (ny, b) := b.mk1 .not y
        let (l, b) := b.mk2 .eq x ny
        (l, f, #[], #[], b))
  , mkFix "bool-impl-elim"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .implies x y
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .or nx y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .implies x y
        let (ny, b) := b.mk1 .not y
        let (r, b) := b.mk2 .or ny x
        (l, r, #[], #[], b))
  , mkFix "bool-impl-false2"
      (fun b =>
        let (x, _, _, _, t, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .implies f x
        (l, t, #[], #[], b))
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .implies t x
        (l, t, #[], #[], b))
  , mkFix "bool-impl-true1"
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .implies x t
        (l, t, #[], #[], b))
      (fun b =>
        let (x, _, _, _, t, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .implies x f
        (l, t, #[], #[], b))
  , mkFix "bool-dual-impl-eq"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (i1, b) := b.mk2 .implies x y
        let (i2, b) := b.mk2 .implies y x
        let (l, b) := b.mk2 .and i1 i2
        let (r, b) := b.mk2 .eq x y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (i1, b) := b.mk2 .implies x y
        let (l, b) := b.mk2 .and i1 i1
        let (r, b) := b.mk2 .eq x y
        (l, r, #[], #[], b))
  , mkFix "bool-and-conf"
      (fun b =>
        let (a, w, c, _, _, f, b) := mkBaseBools b
        let (nw, b) := b.mk1 .not w
        let (l, b) := b.mkApp .and [a, w, c, nw]
        (l, f, #[], #[1, 1, 0], b))
      (fun b =>
        let (a, w, c, _, _, f, b) := mkBaseBools b
        let (nc, b) := b.mk1 .not c
        let (l, b) := b.mkApp .and [a, w, c, nc]
        (l, f, #[], #[1, 1, 0], b))
  , mkFix "bool-and-conf2"
      (fun b =>
        let (a, w, c, _, _, f, b) := mkBaseBools b
        let (nw, b) := b.mk1 .not w
        let (l, b) := b.mkApp .and [a, nw, c, w]
        (l, f, #[], #[1, 1, 0], b))
      (fun b =>
        let (a, w, c, _, _, f, b) := mkBaseBools b
        let (nw, b) := b.mk1 .not w
        let (l, b) := b.mkApp .and [a, nw, c, a]
        (l, f, #[], #[1, 1, 0], b))
  , mkFix "bool-or-taut"
      (fun b =>
        let (a, w, c, _, t, _, b) := mkBaseBools b
        let (nw, b) := b.mk1 .not w
        let (l, b) := b.mkApp .or [a, w, c, nw]
        (l, t, #[], #[1, 1, 0], b))
      (fun b =>
        let (a, w, c, _, t, _, b) := mkBaseBools b
        let (nc, b) := b.mk1 .not c
        let (l, b) := b.mkApp .or [a, w, c, nc]
        (l, t, #[], #[1, 1, 0], b))
  , mkFix "bool-or-taut2"
      (fun b =>
        let (a, w, c, _, t, _, b) := mkBaseBools b
        let (nw, b) := b.mk1 .not w
        let (l, b) := b.mkApp .or [a, nw, c, w]
        (l, t, #[], #[1, 1, 0], b))
      (fun b =>
        let (a, w, c, _, t, _, b) := mkBaseBools b
        let (nw, b) := b.mk1 .not w
        let (l, b) := b.mkApp .or [a, nw, c, a]
        (l, t, #[], #[1, 1, 0], b))
  , mkFix "bool-and-de-morgan"
      (fun b =>
        let (x, y, z, _, _, _, b) := mkBaseBools b
        let (a, b) := b.mkApp .and [x, y, z]
        let (l, b) := b.mk1 .not a
        let (nx, b) := b.mk1 .not x
        let (ayz, b) := b.mk2 .and y z
        let (nayz, b) := b.mk1 .not ayz
        let (r, b) := b.mk2 .or nx nayz
        (l, r, #[], #[1], b))
      (fun b =>
        let (x, y, z, _, _, _, b) := mkBaseBools b
        let (a, b) := b.mkApp .and [x, y, z]
        let (l, b) := b.mk1 .not a
        let (nx, b) := b.mk1 .not x
        let (ayz, b) := b.mk2 .and y z
        let (r, b) := b.mk2 .or nx ayz
        (l, r, #[], #[1], b))
  , mkFix "bool-or-de-morgan"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (o, b) := b.mk2 .or x y
        let (l, b) := b.mk1 .not o
        let (nx, b) := b.mk1 .not x
        let (ny, b) := b.mk1 .not y
        let (r, b) := b.mk2 .and nx ny
        (l, r, #[], #[0], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (o, b) := b.mk2 .or x y
        let (l, b) := b.mk1 .not o
        let (nx, b) := b.mk1 .not x
        let (ny, b) := b.mk1 .not y
        let (r, b) := b.mk2 .or nx ny
        (l, r, #[], #[0], b))
  , mkFix "bool-implies-de-morgan"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (imp, b) := b.mk2 .implies x y
        let (l, b) := b.mk1 .not imp
        let (ny, b) := b.mk1 .not y
        let (r, b) := b.mk2 .and x ny
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (imp, b) := b.mk2 .implies x y
        let (l, b) := b.mk1 .not imp
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .and nx y
        (l, r, #[], #[], b))
  , mkFix "bool-implies-or-distrib"
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (oxy, b) := b.mk2 .or x y
        let (l, b) := b.mk2 .implies oxy f
        let (ix, b) := b.mk2 .implies x f
        let (iy, b) := b.mk2 .implies y f
        let (r, b) := b.mk2 .and ix iy
        (l, r, #[], #[0], b))
      (fun b =>
        let (x, y, _, _, t, f, b) := mkBaseBools b
        let (oxy, b) := b.mk2 .or x y
        let (l, b) := b.mk2 .implies oxy f
        let (ix, b) := b.mk2 .implies x f
        let (iy, b) := b.mk2 .implies y t
        let (r, b) := b.mk2 .and ix iy
        (l, r, #[], #[0], b))
  , mkFix "bool-or-and-distrib"
      (fun b =>
        let (a, y1, y2, z, _, _, b) := mkBaseBools b
        let (ay, b) := b.mk2 .and y1 y2
        let (l, b) := b.mkApp .or [a, ay, z]
        let (o1, b) := b.mkApp .or [a, y1, z]
        let (o2, b) := b.mkApp .or [a, y2, z]
        let (r, b) := b.mk2 .and o1 o2
        (l, r, #[], #[1, 0, 1], b))
      (fun b =>
        let (a, y1, y2, z, _, _, b) := mkBaseBools b
        let (ay, b) := b.mk2 .and y1 y2
        let (l, b) := b.mkApp .or [a, ay, z]
        let (o1, b) := b.mkApp .or [a, y1, z]
        let (o2, b) := b.mk2 .or a y2
        let (r, b) := b.mk2 .and o1 o2
        (l, r, #[], #[1, 0, 1], b))
  , mkFix "bool-not-eq-elim1"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (eqxy, b) := b.mk2 .eq x y
        let (l, b) := b.mk1 .not eqxy
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .eq nx y
        (l, r, #[], #[], b))
      (fun b =>
        let (_, i0, i1, _, _, _, b) := mkBaseInts b
        let (eqi, b) := b.mk2 .eq i0 i1
        let (l, b) := b.mk1 .not eqi
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .eq nx y
        (l, r, #[], #[], b))
  , mkFix "bool-not-eq-elim2"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (eqxy, b) := b.mk2 .eq x y
        let (l, b) := b.mk1 .not eqxy
        let (ny, b) := b.mk1 .not y
        let (r, b) := b.mk2 .eq x ny
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (eqxy, b) := b.mk2 .eq x y
        let (l, b) := b.mk1 .not eqxy
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .eq nx y
        (l, r, #[], #[], b))
  , mkFix "bool-not-xor-elim"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (xxy, b) := b.mk2 .xor x y
        let (l, b) := b.mk1 .not xxy
        let (r, b) := b.mk2 .eq x y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (xxy, b) := b.mk2 .xor x y
        let (l, b) := b.mk1 .not xxy
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .eq nx y
        (l, r, #[], #[], b))
  , mkFix "bool-xor-comm"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x y
        let (r, b) := b.mk2 .xor y x
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x y
        let (r, b) := b.mk2 .xor x y
        (l, r, #[], #[], b))
  , mkFix "bool-xor-elim"
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x y
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .eq nx y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x y
        let (r, b) := b.mk2 .eq x y
        (l, r, #[], #[], b))
  , mkFix "bool-xor-refl"
      (fun b =>
        let (x, _, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x x
        (l, f, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x y
        (l, f, #[], #[], b))
  , mkFix "bool-xor-nrefl"
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (nx, b) := b.mk1 .not x
        let (l, b) := b.mk2 .xor x nx
        (l, t, #[], #[], b))
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (ny, b) := b.mk1 .not y
        let (l, b) := b.mk2 .xor x ny
        (l, t, #[], #[], b))
  , mkFix "bool-xor-false"
      (fun b =>
        let (x, _, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x f
        (l, x, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x f
        (l, y, #[], #[], b))
  , mkFix "bool-xor-true"
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x t
        let (r, b) := b.mk1 .not x
        (l, r, #[], #[], b))
      (fun b =>
        let (x, _, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mk2 .xor x t
        (l, x, #[], #[], b))
  , mkFix "bool-not-ite-elim"
      (fun b =>
        let (c, x, y, _, _, _, b) := mkBaseBools b
        let (it, b) := b.mkApp .ite [c, x, y]
        let (l, b) := b.mk1 .not it
        let (nx, b) := b.mk1 .not x
        let (ny, b) := b.mk1 .not y
        let (r, b) := b.mkApp .ite [c, nx, ny]
        (l, r, #[], #[], b))
      (fun b =>
        let (c, x, y, _, _, _, b) := mkBaseBools b
        let (it, b) := b.mkApp .ite [c, x, y]
        let (l, b) := b.mk1 .not it
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mkApp .ite [c, nx, y]
        (l, r, #[], #[], b))
  ]

def iteFixtures : List RuleFixture :=
  [ mkFix "ite-neg-branch"
      (fun b =>
        let (x, y, z, _, _, _, b) := mkBaseBools b
        let (nz, b) := b.mk1 .not z
        let (p, b) := b.mk2 .eq nz y
        let (l, b) := b.mkApp .ite [x, y, z]
        let (r, b) := b.mk2 .eq x y
        (l, r, #[p], #[], b))
      (fun b =>
        let (x, y, z, _, _, _, b) := mkBaseBools b
        let (p, b) := b.mk2 .eq z y
        let (l, b) := b.mkApp .ite [x, y, z]
        let (r, b) := b.mk2 .eq x y
        (l, r, #[p], #[], b))
  , mkFix "ite-then-true"
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, t, y]
        let (r, b) := b.mk2 .or x y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, t, y]
        let (r, b) := b.mk2 .and x y
        (l, r, #[], #[], b))
  , mkFix "ite-then-false"
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, f, y]
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .and nx y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, f, y]
        let (r, b) := b.mk2 .and x y
        (l, r, #[], #[], b))
  , mkFix "ite-else-true"
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, y, t]
        let (nx, b) := b.mk1 .not x
        let (r, b) := b.mk2 .or nx y
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, y, t]
        let (r, b) := b.mk2 .or x y
        (l, r, #[], #[], b))
  , mkFix "ite-then-lookahead-self"
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, x, y]
        let (r, b) := b.mkApp .ite [x, t, y]
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, z, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, z, y]
        let (r, b) := b.mkApp .ite [x, t, y]
        (l, r, #[], #[], b))
  , mkFix "ite-else-lookahead-self"
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, y, x]
        let (r, b) := b.mkApp .ite [x, y, f]
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, y, x]
        let (r, b) := b.mkApp .ite [x, y, t]
        (l, r, #[], #[], b))
  , mkFix "ite-then-lookahead-not-self"
      (fun b =>
        let (x, y, _, _, _, f, b) := mkBaseBools b
        let (nx, b) := b.mk1 .not x
        let (l, b) := b.mkApp .ite [x, nx, y]
        let (r, b) := b.mkApp .ite [x, f, y]
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, z, _, _, f, b) := mkBaseBools b
        let (nz, b) := b.mk1 .not z
        let (l, b) := b.mkApp .ite [x, nz, y]
        let (r, b) := b.mkApp .ite [x, f, y]
        (l, r, #[], #[], b))
  , mkFix "ite-else-lookahead-not-self"
      (fun b =>
        let (x, y, _, _, t, _, b) := mkBaseBools b
        let (nx, b) := b.mk1 .not x
        let (l, b) := b.mkApp .ite [x, y, nx]
        let (r, b) := b.mkApp .ite [x, y, t]
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, z, _, t, _, b) := mkBaseBools b
        let (nz, b) := b.mk1 .not z
        let (l, b) := b.mkApp .ite [x, y, nz]
        let (r, b) := b.mkApp .ite [x, y, t]
        (l, r, #[], #[], b))
  , mkFix "ite-expand"
      (fun b =>
        let (x, y, z, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, y, z]
        let (nx, b) := b.mk1 .not x
        let (o1, b) := b.mk2 .or nx y
        let (o2, b) := b.mk2 .or x z
        let (r, b) := b.mk2 .and o1 o2
        (l, r, #[], #[], b))
      (fun b =>
        let (x, y, z, _, _, _, b) := mkBaseBools b
        let (l, b) := b.mkApp .ite [x, y, z]
        let (o1, b) := b.mk2 .or x y
        let (o2, b) := b.mk2 .or x z
        let (r, b) := b.mk2 .and o1 o2
        (l, r, #[], #[], b))
  , mkFix "ite-true-cond"
      (fun b =>
        let (_, i0, i1, _, t, _, b) := mkBaseInts b
        let (l, b) := b.mkApp .ite [t, i0, i1] 1
        (l, i0, #[], #[], b))
      (fun b =>
        let (_, i0, i1, _, t, _, b) := mkBaseInts b
        let (l, b) := b.mkApp .ite [t, i0, i1] 1
        (l, i1, #[], #[], b))
  , mkFix "ite-false-cond"
      (fun b =>
        let (_, i0, i1, _, _, f, b) := mkBaseInts b
        let (l, b) := b.mkApp .ite [f, i0, i1] 1
        (l, i1, #[], #[], b))
      (fun b =>
        let (_, i0, i1, _, _, f, b) := mkBaseInts b
        let (l, b) := b.mkApp .ite [f, i0, i1] 1
        (l, i0, #[], #[], b))
  , mkFix "ite-not-cond"
      (fun b =>
        let (c, i0, i1, _, _, _, b) := mkBaseInts b
        let (nc, b) := b.mk1 .not c
        let (l, b) := b.mkApp .ite [nc, i0, i1] 1
        let (r, b) := b.mkApp .ite [c, i1, i0] 1
        (l, r, #[], #[], b))
      (fun b =>
        let (c, i0, i1, _, _, _, b) := mkBaseInts b
        let (nc, b) := b.mk1 .not c
        let (l, b) := b.mkApp .ite [nc, i0, i1] 1
        let (r, b) := b.mkApp .ite [c, i0, i1] 1
        (l, r, #[], #[], b))
  , mkFix "ite-eq-branch"
      (fun b =>
        let (c, i0, _, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mkApp .ite [c, i0, i0] 1
        (l, i0, #[], #[], b))
      (fun b =>
        let (c, i0, i1, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mkApp .ite [c, i0, i1] 1
        (l, i0, #[], #[], b))
  , mkFix "ite-then-lookahead"
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (it1, b) := b.mkApp .ite [c, i0, i1] 1
        let (l, b) := b.mkApp .ite [c, it1, i2] 1
        let (r, b) := b.mkApp .ite [c, i0, i2] 1
        (l, r, #[], #[], b))
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (c2, b) := b.mkSym 1 0
        let (it1, b) := b.mkApp .ite [c2, i0, i1] 1
        let (l, b) := b.mkApp .ite [c, it1, i2] 1
        let (r, b) := b.mkApp .ite [c, i0, i2] 1
        (l, r, #[], #[], b))
  , mkFix "ite-else-lookahead"
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (it1, b) := b.mkApp .ite [c, i1, i2] 1
        let (l, b) := b.mkApp .ite [c, i0, it1] 1
        let (r, b) := b.mkApp .ite [c, i0, i2] 1
        (l, r, #[], #[], b))
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (it1, b) := b.mkApp .ite [c, i1, i2] 1
        let (l, b) := b.mkApp .ite [c, i0, it1] 1
        let (r, b) := b.mkApp .ite [c, i0, i1] 1
        (l, r, #[], #[], b))
  , mkFix "ite-then-neg-lookahead"
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (nc, b) := b.mk1 .not c
        let (it1, b) := b.mkApp .ite [nc, i0, i1] 1
        let (l, b) := b.mkApp .ite [c, it1, i2] 1
        let (r, b) := b.mkApp .ite [c, i1, i2] 1
        (l, r, #[], #[], b))
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (nc, b) := b.mk1 .not c
        let (it1, b) := b.mkApp .ite [nc, i0, i1] 1
        let (l, b) := b.mkApp .ite [c, it1, i2] 1
        let (r, b) := b.mkApp .ite [c, i0, i2] 1
        (l, r, #[], #[], b))
  , mkFix "ite-else-neg-lookahead"
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (nc, b) := b.mk1 .not c
        let (it1, b) := b.mkApp .ite [nc, i1, i2] 1
        let (l, b) := b.mkApp .ite [c, i0, it1] 1
        let (r, b) := b.mkApp .ite [c, i0, i1] 1
        (l, r, #[], #[], b))
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (nc, b) := b.mk1 .not c
        let (it1, b) := b.mkApp .ite [nc, i1, i2] 1
        let (l, b) := b.mkApp .ite [c, i0, it1] 1
        let (r, b) := b.mkApp .ite [c, i0, i2] 1
        (l, r, #[], #[], b))
  ]

def eqFixtures : List RuleFixture :=
  [ mkFix "eq-symm"
      (fun b =>
        let (_, i0, i1, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mk2 .eq i0 i1
        let (r, b) := b.mk2 .eq i1 i0
        (l, r, #[], #[], b))
      (fun b =>
        let (_, i0, i1, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mk2 .eq i0 i1
        (l, l, #[], #[], b))
  , mkFix "eq-cond-deq"
      (fun b =>
        let (_, i0, i1, i2, _, f, b) := mkBaseInts b
        let (eq12, b) := b.mk2 .eq i1 i2
        let (p, b) := b.mk2 .eq eq12 f
        let (eq01, b) := b.mk2 .eq i0 i1
        let (eq02, b) := b.mk2 .eq i0 i2
        let (l, b) := b.mk2 .eq eq01 eq02
        let (n01, b) := b.mk1 .not eq01
        let (n02, b) := b.mk1 .not eq02
        let (r, b) := b.mk2 .and n01 n02
        (l, r, #[p], #[], b))
      (fun b =>
        let (_, i0, i1, i2, t, _, b) := mkBaseInts b
        let (eq12, b) := b.mk2 .eq i1 i2
        let (p, b) := b.mk2 .eq eq12 t
        let (eq01, b) := b.mk2 .eq i0 i1
        let (eq02, b) := b.mk2 .eq i0 i2
        let (l, b) := b.mk2 .eq eq01 eq02
        let (n01, b) := b.mk1 .not eq01
        let (n02, b) := b.mk1 .not eq02
        let (r, b) := b.mk2 .and n01 n02
        (l, r, #[p], #[], b))
  , mkFix "eq-ite-lift"
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (it, b) := b.mkApp .ite [c, i0, i1] 1
        let (l, b) := b.mk2 .eq it i2
        let (e0, b) := b.mk2 .eq i0 i2
        let (e1, b) := b.mk2 .eq i1 i2
        let (r, b) := b.mkApp .ite [c, e0, e1]
        (l, r, #[], #[], b))
      (fun b =>
        let (c, i0, i1, i2, _, _, b) := mkBaseInts b
        let (it, b) := b.mkApp .ite [c, i0, i1] 1
        let (l, b) := b.mk2 .eq it i2
        let (e0, b) := b.mk2 .eq i0 i1
        let (e1, b) := b.mk2 .eq i1 i2
        let (r, b) := b.mkApp .ite [c, e0, e1]
        (l, r, #[], #[], b))
  , mkFix "distinct-elim"
      (fun b =>
        let (_, i0, i1, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mk2 .distinct i0 i1
        let (eq01, b) := b.mk2 .eq i0 i1
        let (r, b) := b.mk1 .not eq01
        (l, r, #[], #[], b))
      (fun b =>
        let (_, i0, i1, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mk2 .distinct i0 i1
        let (r, b) := b.mk2 .eq i0 i1
        (l, r, #[], #[], b))
  , mkFix "distinct-binary-elim"
      (fun b =>
        let (_, i0, i1, _, _, _, b) := mkBaseInts b
        let (l, b) := b.mk2 .distinct i0 i1
        let (eq01, b) := b.mk2 .eq i0 i1
        let (r, b) := b.mk1 .not eq01
        (l, r, #[], #[], b))
      (fun b =>
        let (_, i0, i1, i2, _, _, b) := mkBaseInts b
        let (l, b) := b.mkApp .distinct [i0, i1, i2]
        let (eq01, b) := b.mk2 .eq i0 i1
        let (r, b) := b.mk1 .not eq01
        (l, r, #[], #[], b))
  ]

def allFixtures : List RuleFixture :=
  boolFixtures ++ iteFixtures ++ eqFixtures

def checkFixtureLoop (rom : ByteArray) (offset : Nat) (idx : Nat) :
    List (String × VerifiedRule) → List RuleFixture → IO Unit
  | [], [] => pure ()
  | (ruleName, _) :: rs, fx :: fs => do
      let eqOp := NodeOp.eq.toUInt16
      if fx.ruleName != ruleName then
        throw <| IO.userError s!"name mismatch at {idx}: {fx.ruleName} vs {ruleName}"
      if !fx.dag.checkWf then
        throw <| IO.userError s!"accept dag ill-formed for {fx.ruleName}"
      if !fx.badDag.checkWf then
        throw <| IO.userError s!"reject dag ill-formed for {fx.ruleName}"
      if !rareVmExec (toRareDagView fx.dag) rom idx fx.lhs fx.rhs fx.prems fx.hints eqOp then
        throw <| IO.userError s!"sub-ROM rareVmExec rejected accept fixture for {fx.ruleName}"
      if !rareVmExecStep (toRareDagView fx.dag) rom idx fx.concl fx.prems fx.hints then
        throw <| IO.userError s!"sub-ROM rareVmExecStep rejected accept fixture for {fx.ruleName}"
      if rareVmExec (toRareDagView fx.badDag) rom idx
          fx.badLhs fx.badRhs fx.badPrems fx.badHints eqOp then
        throw <| IO.userError s!"sub-ROM rareVmExec accepted reject fixture for {fx.ruleName}"
      let gIdx := offset + idx
      if !rareVmExec (toRareDagView fx.dag) libARom gIdx fx.lhs fx.rhs fx.prems fx.hints eqOp then
        throw <| IO.userError s!"libARom rareVmExec rejected accept fixture for {fx.ruleName}"
      if !rareVmExecStep (toRareDagView fx.dag) libARom gIdx fx.concl fx.prems fx.hints then
        throw <| IO.userError s!"libARom rareVmExecStep rejected accept fixture for {fx.ruleName}"
      if rareVmExec (toRareDagView fx.badDag) libARom gIdx
          fx.badLhs fx.badRhs fx.badPrems fx.badHints eqOp then
        throw <| IO.userError s!"libARom rareVmExec accepted reject fixture for {fx.ruleName}"
      checkFixtureLoop rom offset (idx + 1) rs fs
  | _, _ => throw <| IO.userError "fixture/rule list length mismatch"

#eval show IO Unit from do
  checkFixtureLoop boolRom 0 0 boolRareRules boolFixtures
  checkFixtureLoop iteRom 28 0 iteRareRules iteFixtures
  checkFixtureLoop eqRom 45 0 eqRareRules eqFixtures
  -- Bonus 2-arg DeMorgan coverage on `bool-and-de-morgan` (idx 13):
  let (l2, r2, d2) :=
    let b : DagBuild := {}
    let (x, y, _, _, _, _, b) := mkBaseBools b
    let (a, b) := b.mk2 .and x y
    let (l, b) := b.mk1 .not a
    let (nx, b) := b.mk1 .not x
    let (ny, b) := b.mk1 .not y
    let (r, b) := b.mk2 .or nx ny
    (l, r, b.toDagView)
  if !d2.checkWf || !rareVmExec (toRareDagView d2) libARom 13 l2 r2 #[] #[0] NodeOp.eq.toUInt16 then
    throw <| IO.userError "2-arg bool-and-de-morgan failed"

/-! ## 3. Kernel End-to-End `DagView` Soundness Theorems (`<= std3`) -/

def repProb : Prob :=
  let h0 : ProbHeader :=
    { nSorts := 2, nSyms := 4, nNodes := 15, nPool := 3, nLit := 0, nAsserts := 0, nLemmas := 0,
      nDt := 0, probBytes := 0, romBytes := 0 }
  let hdr := { h0 with probBytes := h0.layout.totalBytes.toUInt32 }
  { header := hdr
    sorts := #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩]
    syms := #[ ⟨0, .funSym, 0, 0, 0⟩
             , ⟨1, .funSym, 0, 0, 0⟩
             , ⟨2, .funSym, 0, 1, 0⟩
             , ⟨3, .funSym, 0, 1, 0⟩ ]
    nodes := #[ ⟨0, 0, NodeOp.symRef.toUInt16, .symRef, 0⟩
              , ⟨1, 0, NodeOp.symRef.toUInt16, .symRef, 0⟩
              , ⟨2, 0, NodeOp.symRef.toUInt16, .symRef, 1⟩
              , ⟨3, 0, NodeOp.symRef.toUInt16, .symRef, 1⟩
              , ⟨0, 0, NodeOp.boolFalse.toUInt16, .inline0, 0⟩
              , ⟨0, 1, NodeOp.or.toUInt16, .inline2, 0⟩
              , ⟨5, 4, NodeOp.implies.toUInt16, .inline2, 0⟩
              , ⟨0, 4, NodeOp.implies.toUInt16, .inline2, 0⟩
              , ⟨1, 4, NodeOp.implies.toUInt16, .inline2, 0⟩
              , ⟨7, 8, NodeOp.and.toUInt16, .inline2, 0⟩
              , ⟨0, 3, NodeOp.ite.toUInt16, .pooled, 1⟩
              , ⟨2, 3, NodeOp.distinct.toUInt16, .inline2, 0⟩
              , ⟨2, 3, NodeOp.eq.toUInt16, .inline2, 0⟩
              , ⟨12, 0, NodeOp.not.toUInt16, .inline1, 0⟩
              , ⟨11, 13, NodeOp.eq.toUInt16, .inline2, 0⟩ ]
    pool := #[0, 2, 2]
    lits := #[], asserts := #[], lemmas := #[], dt := #[] }

def repDag : LeanQbe.T.Examples.Cpc.Dag.DagView :=
  LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb repProb

def repExecRules : List VerifiedRule :=
  [ toVerifiedRule ruleBoolImpliesOrDistrib
  , toVerifiedRule ruleIteEqBranch
  , toVerifiedRule ruleDistinctElim
  ]

def repExecRom : ByteArray :=
  (encodeVerifiedRom repExecRules).getD ByteArray.empty

theorem repExecRom_eq :
    ∃ rom, encodeVerifiedRom repExecRules = some rom ∧ repExecRom = rom := by
  have hs : (encodeVerifiedRom repExecRules).isSome = true := by decide
  cases h : encodeVerifiedRom repExecRules with
  | none => simp [h] at hs
  | some rom => exact ⟨rom, rfl, by simp [repExecRom, h]⟩

theorem repExecRom_sound : SemRomSound repExecRom := by
  rcases repExecRom_eq with ⟨rom, h, hEq⟩
  rw [hEq]
  exact encodeVerifiedRom_sound h

private theorem validateNodeTable?_nil {pool lits sorts syms acc} :
    validateNodeTable? pool lits sorts syms [] acc = some acc := by
  rw [validateNodeTable?]

private theorem validateNodeTable?_cons_of_some {pool lits sorts syms r rs acc info out}
    (hr : validateNodeRec? pool lits sorts syms acc r = some info)
    (hrs : validateNodeTable? pool lits sorts syms rs (acc.push info) = some out) :
    validateNodeTable? pool lits sorts syms (r :: rs) acc = some out := by
  rw [validateNodeTable?]
  simp [hr, hrs]

private theorem vrec_symRef {pool lits} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {symId sid : UInt32} (s : SmtSort)
    (hSort : sid.toNat < sorts.size) (hs : sorts[sid.toNat] = s)
    (hSym : symId.toNat < syms.size)
    (hAr : (syms[symId.toNat]).2.args.isEmpty = true)
    (hRet : (syms[symId.toNat]).2.ret = s)
    (hNonVar : (syms[symId.toNat]).1 ≠ SymKind.varSym) :
    validateNodeRec? pool lits sorts syms acc
        ⟨symId, 0, NodeOp.symRef.toUInt16, .symRef, sid⟩ =
      some { sort := s } := by
  unfold validateNodeRec?
  have hbeq : ((syms[symId.toNat]).2.ret == s) = true := by
    rw [hRet]; exact beq_self_eq_true s
  have hnv : ((syms[symId.toNat]).1 == SymKind.varSym) = false := by
    cases h : ((syms[symId.toNat]).1 == SymKind.varSym) with
    | false => rfl
    | true =>
        rw [LeanQbe.T.Examples.Cpc.Dag.symKind_beq_iff] at h
        exact False.elim (hNonVar h)
  have hneOp : (NodeOp.symRef != NodeOp.symRef) = false := by decide
  simp only [hSort, ↓reduceDIte, NodeOp.ofUInt16?_toUInt16, bind, Option.bind, hneOp,
    bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hSym, hs, hAr, hbeq,
    Bool.true_and, hnv]

private theorem vrec_inline0 {pool lits} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {op : NodeOp} {sid : UInt32} (s : SmtSort)
    (hSort : sid.toNat < sorts.size) (hs : sorts[sid.toNat] = s)
    (hTag : isNonOpNodeTag op = false) (hBind : isBinderNodeOp op = false)
    (hTy : checkOpTypingB acc op [] s = true) :
    validateNodeRec? pool lits sorts syms acc
        ⟨0, 0, op.toUInt16, .inline0, sid⟩ =
      some { sort := s } := by
  unfold validateNodeRec?
  simp only [hSort, ↓reduceDIte, NodeOp.ofUInt16?_toUInt16, bind, Option.bind, hTag, hBind,
    Bool.false_or, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, hs, hTy]

private theorem vrec_inline1 {pool lits} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {op : NodeOp} {a0 sid : UInt32} (s : SmtSort)
    (hSort : sid.toNat < sorts.size) (hs : sorts[sid.toNat] = s)
    (hTag : isNonOpNodeTag op = false) (hBind : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size)
    (hTy : checkOpTypingB acc op [a0.toNat] s = true) :
    validateNodeRec? pool lits sorts syms acc
        ⟨a0, 0, op.toUInt16, .inline1, sid⟩ =
      some { sort := s } := by
  unfold validateNodeRec?
  have hge : ¬ (a0.toNat ≥ acc.size) := Nat.not_le_of_lt ha0
  simp only [hSort, ↓reduceDIte, NodeOp.ofUInt16?_toUInt16, bind, Option.bind, hTag, hBind,
    Bool.false_or, hge, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs, hTy]

private theorem vrec_inline2 {pool lits} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {op : NodeOp} {a0 a1 sid : UInt32} (s : SmtSort)
    (hSort : sid.toNat < sorts.size) (hs : sorts[sid.toNat] = s)
    (hTag : isNonOpNodeTag op = false) (hBind : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size) (ha1 : a1.toNat < acc.size)
    (hTy : checkOpTypingB acc op [a0.toNat, a1.toNat] s = true) :
    validateNodeRec? pool lits sorts syms acc
        ⟨a0, a1, op.toUInt16, .inline2, sid⟩ =
      some { sort := s } := by
  unfold validateNodeRec?
  have h0 : ¬ (a0.toNat ≥ acc.size) := Nat.not_le_of_lt ha0
  have h1 : ¬ (a1.toNat ≥ acc.size) := Nat.not_le_of_lt ha1
  simp only [hSort, ↓reduceDIte, NodeOp.ofUInt16?_toUInt16, bind, Option.bind, hTag, hBind,
    Bool.false_or, h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte, hs, hTy]

private theorem vrec_ite_pooled {pool : Array UInt32} {lits} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {off sid : UInt32} (s : SmtSort) (c t e : Nat)
    (hSort : sid.toNat < sorts.size) (hs : sorts[sid.toNat] = s)
    (hBounds : off.toNat + 3 ≤ pool.size)
    (hEx : extractPoolChildren? pool acc.size off.toNat 3 = some [c, t, e])
    (hTy : checkOpTypingB acc .ite [c, t, e] s = true) :
    validateNodeRec? pool lits sorts syms acc
        ⟨off, 3, NodeOp.ite.toUInt16, .pooled, sid⟩ =
      some { sort := s } := by
  unfold validateNodeRec?
  have hnot : ¬ (off.toNat + 3 > pool.size) := Nat.not_lt_of_ge hBounds
  have hNonOp : isNonOpNodeTag NodeOp.ite = false := by decide
  have hNonBind : isBinderNodeOp NodeOp.ite = false := by decide
  simp only [hSort, ↓reduceDIte, NodeOp.ofUInt16?_toUInt16, bind, Option.bind, hNonOp, hNonBind,
    show UInt32.toNat 3 = 3 from rfl, show (3 ≥ 3) from by decide, decide_true, Bool.not_true,
    Bool.false_or, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hs, hEx, hTy]

private theorem checkOp_boolFalse {acc : Array ValidNodeInfo} :
    checkOpTypingB acc .boolFalse [] .bool = true := by
  unfold checkOpTypingB
  simp

private theorem checkOp_not {acc : Array ValidNodeInfo} {a : Nat}
    (ha : a < acc.size) (hsa : acc[a].sort = .bool) :
    checkOpTypingB acc .not [a] .bool = true := by
  unfold checkOpTypingB
  simp [ha, hsa]

private theorem checkOp_bool2 {acc : Array ValidNodeInfo} {op : NodeOp} {a b : Nat}
    (hop : op = .and ∨ op = .or ∨ op = .implies)
    (ha : a < acc.size) (hb : b < acc.size)
    (hsa : acc[a].sort = .bool) (hsb : acc[b].sort = .bool) :
    checkOpTypingB acc op [a, b] .bool = true := by
  rcases hop with rfl | rfl | rfl <;>
    (unfold checkOpTypingB; simp [allEqSort, ha, hb, hsa, hsb])

private theorem checkOp_eq2 {acc : Array ValidNodeInfo} {op : NodeOp} {a b : Nat} {s : SmtSort}
    (hop : op = .eq ∨ op = .distinct)
    (ha : a < acc.size) (hb : b < acc.size)
    (hsa : acc[a].sort = s) (hsb : acc[b].sort = s) :
    checkOpTypingB acc op [a, b] .bool = true := by
  rcases hop with rfl | rfl <;>
    (unfold checkOpTypingB; simp [allEqSort, ha, hb, hsa, hsb])

private theorem checkOp_ite {acc : Array ValidNodeInfo} {c t e : Nat} {s : SmtSort}
    (hc : c < acc.size) (ht : t < acc.size) (he : e < acc.size)
    (hsc : acc[c].sort = .bool) (hst : acc[t].sort = s) (hse : acc[e].sort = s) :
    checkOpTypingB acc .ite [c, t, e] s = true := by
  unfold checkOpTypingB
  simp [hc, ht, he, hsc, hst, hse]

theorem repDag_wf : repDag.Wf := by
  unfold repDag
  rw [LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb_wf_iff, ← Prob.checkWf_iff_wf]
  unfold Prob.checkWf validateProbTables?
  have hWell : repProb.wellFramedB = true := by decide
  have hDt : (repProb.header.nDt != 0) = false := by decide
  have hNotBad : (!(repProb.wellFramedB) || (repProb.header.nDt != 0)) = false := by
    simp [hWell, hDt]
  have hSorts : resolveSortTable? repProb.sorts.toList = some #[SmtSort.bool, SmtSort.int] := by
    dsimp only [repProb, Array.toList]
    simp [resolveSortTable?, resolveSortRec?]
  have hSyms : resolveSymTable? repProb.pool #[SmtSort.bool, SmtSort.int] repProb.syms.toList =
      some #[ (.funSym, ⟨[], .bool⟩), (.funSym, ⟨[], .bool⟩),
              (.funSym, ⟨[], .int⟩), (.funSym, ⟨[], .int⟩) ] := by
    have hkf : (SymKind.funSym == SymKind.funSym) = true := (symKind_beq_iff _ _).mpr rfl
    have hkv : (SymKind.funSym == SymKind.varSym) = false := by
      cases h : (SymKind.funSym == SymKind.varSym) with
      | false => rfl
      | true => rw [symKind_beq_iff] at h; cases h
    dsimp only [repProb, Array.toList]
    simp [resolveSymTable?, resolveSymRec?, SymRec.arityValid, resolvePoolSorts?, hkf, hkv]
  have ⟨allN, hN⟩ : ∃ allN, validateNodeTable? repProb.pool repProb.lits
      #[SmtSort.bool, SmtSort.int]
      #[ (.funSym, ⟨[], .bool⟩), (.funSym, ⟨[], .bool⟩),
         (.funSym, ⟨[], .int⟩), (.funSym, ⟨[], .int⟩) ]
      repProb.nodes.toList = some allN := by
    apply Exists.intro
    dsimp only [repProb, Array.toList]
    apply validateNodeTable?_cons_of_some
      (vrec_symRef .bool (by decide) rfl (by decide) rfl rfl (by decide))
    apply validateNodeTable?_cons_of_some
      (vrec_symRef .bool (by decide) rfl (by decide) rfl rfl (by decide))
    apply validateNodeTable?_cons_of_some
      (vrec_symRef .int (by decide) rfl (by decide) rfl rfl (by decide))
    apply validateNodeTable?_cons_of_some
      (vrec_symRef .int (by decide) rfl (by decide) rfl rfl (by decide))
    apply validateNodeTable?_cons_of_some
      (vrec_inline0 .bool (by decide) rfl rfl rfl checkOp_boolFalse)
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_bool2 (.inr (.inl rfl)) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_bool2 (.inr (.inr rfl)) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_bool2 (.inr (.inr rfl)) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_bool2 (.inr (.inr rfl)) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_bool2 (.inl rfl) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_ite_pooled .int 0 2 2 (by decide) rfl (by decide)
        (by unfold extractPoolChildren?; decide)
        (checkOp_ite (by decide) (by decide) (by decide) rfl rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_eq2 (.inr rfl) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_eq2 (.inl rfl) (by decide) (by decide) rfl rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline1 .bool (by decide) rfl rfl rfl (by decide)
        (checkOp_not (by decide) rfl))
    apply validateNodeTable?_cons_of_some
      (vrec_inline2 .bool (by decide) rfl rfl rfl (by decide) (by decide)
        (checkOp_eq2 (.inl rfl) (by decide) (by decide) rfl rfl))
    exact validateNodeTable?_nil
  have hA : allBoolNodeIdsB allN repProb.asserts.toList = true := by
    simp [repProb, allBoolNodeIdsB]
  have hL : allBoolNodeIdsB allN repProb.lemmas.toList = true := by
    simp [repProb, allBoolNodeIdsB]
  simp [hNotBad, hSorts, hSyms, hN, hA, hL]

set_option maxRecDepth 16384 in
theorem rep_boolImpliesOr_sound (M : Model repDag.sig) (env : VarEnv M.R M.U M.D) :
    repDag.evalDagNode M 6 env = repDag.evalDagNode M 9 env := by
  refine rareVmExec_dag_sound repDag_wf M (rom := repExecRom) (ruleId := 0)
    (lhs := 6) (rhs := 9) (prems := #[]) (hints := #[0])
    (rr := ruleBoolImpliesOrDistrib.rw) (by decide) ruleBoolImpliesOrDistrib.theoryWf
    ruleBoolImpliesOrDistrib.sound (by decide) (by decide)
    (fun c hc => by simp at hc) (by decide) env (fun c hc => by simp at hc) ?_
  simp [LeanQbe.T.Examples.Cpc.Dag.DagView.nodeSort,
    LeanQbe.T.Examples.Cpc.Dag.DagView.nodeRec?,
    LeanQbe.T.Examples.Cpc.Dag.DagView.sortOf,
    LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb,
    repDag, repProb, emptyCert]

set_option maxRecDepth 16384 in
theorem rep_iteEqBranch_sound (M : Model repDag.sig) (env : VarEnv M.R M.U M.D) :
    repDag.evalDagNode M 10 env = repDag.evalDagNode M 2 env := by
  refine rareVmExec_dag_sound repDag_wf M (rom := repExecRom) (ruleId := 1)
    (lhs := 10) (rhs := 2) (prems := #[]) (hints := #[])
    (rr := ruleIteEqBranch.rw) (by decide) ruleIteEqBranch.theoryWf ruleIteEqBranch.sound
    (by decide) (by decide) (fun c hc => by simp at hc) (by decide) env
    (fun c hc => by simp at hc) ?_
  simp [LeanQbe.T.Examples.Cpc.Dag.DagView.nodeSort,
    LeanQbe.T.Examples.Cpc.Dag.DagView.nodeRec?,
    LeanQbe.T.Examples.Cpc.Dag.DagView.sortOf,
    LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb,
    repDag, repProb, emptyCert]

set_option maxRecDepth 16384 in
theorem rep_distinctElim_sound (M : Model repDag.sig) (env : VarEnv M.R M.U M.D) :
    repDag.evalDagNode M 11 env = repDag.evalDagNode M 13 env := by
  refine rareVmExec_dag_sound repDag_wf M (rom := repExecRom) (ruleId := 2)
    (lhs := 11) (rhs := 13) (prems := #[]) (hints := #[])
    (rr := ruleDistinctElim.rw) (by decide) ruleDistinctElim.theoryWf ruleDistinctElim.sound
    (by decide) (by decide) (fun c hc => by simp at hc) (by decide) env
    (fun c hc => by simp at hc) ?_
  simp [LeanQbe.T.Examples.Cpc.Dag.DagView.nodeSort,
    LeanQbe.T.Examples.Cpc.Dag.DagView.nodeRec?,
    LeanQbe.T.Examples.Cpc.Dag.DagView.sortOf,
    LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb,
    repDag, repProb, emptyCert]

set_option maxRecDepth 16384 in
theorem rep_distinctElim_step_holds (M : Model repDag.sig) (env : VarEnv M.R M.U M.D) :
    repDag.holdsNode M 14 env := by
  refine rareVmExecStep_rom_dag_sound repDag_wf M repExecRom_sound (ruleId := 2) (concl := 14)
    (prems := #[]) (hints := #[]) (by decide) (by decide) (by decide) env ?_
  intro i hi
  simp at hi

/-! ## 4. `#assert_std3` & `AxiomAudit.checkAllowedAxioms` Purity Gate -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Bool.boolRareRules
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Bool.boolRareRom_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ite.iteRareRules
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ite.iteRareRom_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Eq.eqRareRules
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Eq.eqRareRom_sound
#assert_std3 boolRareRules_len
#assert_std3 iteRareRules_len
#assert_std3 eqRareRules_len
#assert_std3 libARareRules_len
#assert_std3 libARareRules_unique_names
#assert_std3 boolRareRom?_isSome
#assert_std3 iteRareRom?_isSome
#assert_std3 eqRareRom?_isSome
#assert_std3 libARom?_isSome
#assert_std3 boolRom_sound
#assert_std3 iteRom_sound
#assert_std3 eqRom_sound
#assert_std3 libARom_sound
#assert_std3 rom_deterministic
#assert_std3 repExecRom_eq
#assert_std3 repExecRom_sound
#assert_std3 repDag_wf
#assert_std3 rep_boolImpliesOr_sound
#assert_std3 rep_iteEqBranch_sound
#assert_std3 rep_distinctElim_sound
#assert_std3 rep_distinctElim_step_holds

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Bool.boolRareRom_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Ite.iteRareRom_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Eq.eqRareRom_sound,
    ``boolRareRules_len,
    ``iteRareRules_len,
    ``eqRareRules_len,
    ``libARareRules_len,
    ``libARareRules_unique_names,
    ``boolRareRom?_isSome,
    ``iteRareRom?_isSome,
    ``eqRareRom?_isSome,
    ``libARom?_isSome,
    ``boolRom_sound,
    ``iteRom_sound,
    ``eqRom_sound,
    ``libARom_sound,
    ``rom_deterministic,
    ``repExecRom_eq,
    ``repExecRom_sound,
    ``repDag_wf,
    ``rep_boolImpliesOr_sound,
    ``rep_iteEqBranch_sound,
    ``rep_distinctElim_sound,
    ``rep_distinctElim_step_holds
  ]

end

end LeanQbeTest.T.Cpc.RareLibATest
