/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit

/-!
# Bidirectional Bridge `BVProgInit` ↔ `BVProg` (`Bitblast.Proofs.BVProgInitBridge`)

Proves `BVProgInit.parse bs` agrees 1-to-1 with `BVProg.parse bs`, and establishes
`BVProgInit.BVLogicalExpr.Unsat ↔ Std.Tactic.BVDecide.BVLogicalExpr.Unsat`.
Used by `LeanQbe.T.Examples.Native.AriscaWasm` to keep `NativeProc.post` strictly `Init`-only
while delivering standard `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` guarantees outside `NativeProc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Ref.BVProgInit

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. AST & Assignment Conversions -/

@[expose] public def BVBinOp.toStd : BVBinOp → Std.Tactic.BVDecide.BVBinOp
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .add => .add
  | .mul => .mul
  | .udiv => .udiv
  | .umod => .umod

@[expose] public def BVUnOp.toStd : BVUnOp → Std.Tactic.BVDecide.BVUnOp
  | .not => .not
  | .rotateLeft n => .rotateLeft n
  | .rotateRight n => .rotateRight n
  | .arithShiftRightConst n => .arithShiftRightConst n
  | .reverse => .reverse
  | .clz => .clz
  | .cpop => .cpop

@[expose] public def BVExpr.toStd : {w : Nat} → BVExpr w → Std.Tactic.BVDecide.BVExpr w
  | _, .var idx => .var idx
  | _, .const val => .const val
  | _, .extract start len e => .extract start len e.toStd
  | _, .bin lhs op rhs => .bin lhs.toStd op.toStd rhs.toStd
  | _, .un op e => .un op.toStd e.toStd
  | _, .append lhs rhs h => .append lhs.toStd rhs.toStd h
  | _, .replicate n e h => .replicate n e.toStd h
  | _, .shiftLeft lhs rhs => .shiftLeft lhs.toStd rhs.toStd
  | _, .shiftRight lhs rhs => .shiftRight lhs.toStd rhs.toStd
  | _, .arithShiftRight lhs rhs => .arithShiftRight lhs.toStd rhs.toStd

@[expose] public def BVBinPred.toStd : BVBinPred → Std.Tactic.BVDecide.BVBinPred
  | .eq => .eq
  | .ult => .ult

@[expose] public def BVPred.toStd : BVPred → Std.Tactic.BVDecide.BVPred
  | .bin lhs op rhs => .bin lhs.toStd op.toStd rhs.toStd
  | .getLsbD expr idx => .getLsbD expr.toStd idx

@[expose] public def Gate.toStd : Gate → Std.Tactic.BVDecide.Gate
  | .and => .and
  | .xor => .xor
  | .beq => .beq
  | .or => .or

@[expose] public def BVLogicalExpr.toStd : BVLogicalExpr → Std.Tactic.BVDecide.BVLogicalExpr
  | .literal p => .literal p.toStd
  | .const b => .const b
  | .not x => .not x.toStd
  | .gate g l r => .gate g.toStd l.toStd r.toStd
  | .ite d l r => .ite d.toStd l.toStd r.toStd

@[expose] public def PackedBitVec.toStd (p : PackedBitVec) :
    Std.Tactic.BVDecide.BVExpr.PackedBitVec :=
  ⟨p.bv⟩

@[expose] public def PackedBitVec.ofStd (p : Std.Tactic.BVDecide.BVExpr.PackedBitVec) :
    PackedBitVec :=
  ⟨p.bv⟩

@[expose] public def rarrayMap {α β : Type} (f : α → β) : Lean.RArray α → Lean.RArray β
  | .leaf x => .leaf (f x)
  | .branch p l r => .branch p (rarrayMap f l) (rarrayMap f r)

private theorem rarrayMap_get {α β : Type} (f : α → β) (a : Lean.RArray α) (i : Nat) :
    (rarrayMap f a).get i = f (a.get i) := by
  induction a with
  | leaf x => simp [rarrayMap, Lean.RArray.get]
  | branch p l r ihl ihr =>
    simp only [rarrayMap, Lean.RArray.get]
    cases p.ble i <;> simp [ihl, ihr]

@[expose] public def Assignment.toStd (σ : Assignment) :
    Std.Tactic.BVDecide.BVExpr.Assignment :=
  rarrayMap PackedBitVec.toStd σ

@[expose] public def Assignment.ofStd (σ : Std.Tactic.BVDecide.BVExpr.Assignment) :
    Assignment :=
  rarrayMap PackedBitVec.ofStd σ

/-! ## 2. Semantic Equivalence -/

private theorem packedVar_toStd_eval_eq (σ : Assignment) (w idx : Nat) :
    (let packed := (rarrayMap PackedBitVec.toStd σ).get idx
     if h : packed.w = w then h ▸ packed.bv else BitVec.truncate w packed.bv) =
    (let packed := σ.get idx
     if h : packed.w = w then h ▸ packed.bv else BitVec.truncate w packed.bv) := by
  have hr : (rarrayMap PackedBitVec.toStd σ).get idx = PackedBitVec.toStd (σ.get idx) :=
    rarrayMap_get PackedBitVec.toStd σ idx
  cases h1 : (rarrayMap PackedBitVec.toStd σ).get idx with
  | @mk w1 bv1 =>
    rw [h1] at hr
    cases h2 : σ.get idx with
    | @mk w2 bv2 =>
      rw [h2] at hr
      dsimp only [PackedBitVec.toStd] at hr
      injection hr with hw hbv
      subst hw
      cases eq_of_heq hbv
      rfl

private theorem packedVar_ofStd_eval_eq (σ : Std.Tactic.BVDecide.BVExpr.Assignment)
    (w idx : Nat) :
    (let packed := (rarrayMap PackedBitVec.ofStd σ).get idx
     if h : packed.w = w then h ▸ packed.bv else BitVec.truncate w packed.bv) =
    (let packed := σ.get idx
     if h : packed.w = w then h ▸ packed.bv else BitVec.truncate w packed.bv) := by
  have hr : (rarrayMap PackedBitVec.ofStd σ).get idx = PackedBitVec.ofStd (σ.get idx) :=
    rarrayMap_get PackedBitVec.ofStd σ idx
  cases h1 : (rarrayMap PackedBitVec.ofStd σ).get idx with
  | @mk w1 bv1 =>
    rw [h1] at hr
    cases h2 : σ.get idx with
    | @mk w2 bv2 =>
      rw [h2] at hr
      dsimp only [PackedBitVec.ofStd] at hr
      injection hr with hw hbv
      subst hw
      cases eq_of_heq hbv
      rfl

private theorem bvExpr_toStd_eval (σ : Assignment) :
    ∀ {w : Nat} (e : BVExpr w),
      Std.Tactic.BVDecide.BVExpr.eval (Assignment.toStd σ) e.toStd = e.eval σ
  | w, .var idx => packedVar_toStd_eval_eq σ w idx
  | _, .const _ => rfl
  | _, .extract start len e => by
    simp [BVExpr.toStd, BVExpr.eval, bvExpr_toStd_eval σ e]
  | _, .bin lhs op rhs => by
    have hl := bvExpr_toStd_eval σ lhs
    have hr := bvExpr_toStd_eval σ rhs
    cases op <;> simp [BVExpr.toStd, BVBinOp.toStd,
      Std.Tactic.BVDecide.BVBinOp.eval, BVExpr.eval, BVBinOp.eval, hl, hr]
  | _, .un op e => by
    have he := bvExpr_toStd_eval σ e
    cases op <;> simp [BVExpr.toStd, BVUnOp.toStd,
      Std.Tactic.BVDecide.BVUnOp.eval, BVExpr.eval, BVUnOp.eval, he]
  | _, .append lhs rhs h => by
    have hl := bvExpr_toStd_eval σ lhs
    have hr := bvExpr_toStd_eval σ rhs
    subst h
    simp [BVExpr.toStd, BVExpr.eval, hl, hr]
  | _, .replicate n e h => by
    have he := bvExpr_toStd_eval σ e
    subst h
    simp [BVExpr.toStd, BVExpr.eval, he]
  | _, .shiftLeft lhs rhs => by
    simp [BVExpr.toStd, BVExpr.eval,
      bvExpr_toStd_eval σ lhs, bvExpr_toStd_eval σ rhs]
  | _, .shiftRight lhs rhs => by
    simp [BVExpr.toStd, BVExpr.eval,
      bvExpr_toStd_eval σ lhs, bvExpr_toStd_eval σ rhs]
  | _, .arithShiftRight lhs rhs => by
    simp [BVExpr.toStd, BVExpr.eval,
      bvExpr_toStd_eval σ lhs, bvExpr_toStd_eval σ rhs]

private theorem bvExpr_ofStd_eval (σ : Std.Tactic.BVDecide.BVExpr.Assignment) :
    ∀ {w : Nat} (e : BVExpr w),
      e.eval (Assignment.ofStd σ) = Std.Tactic.BVDecide.BVExpr.eval σ e.toStd
  | w, .var idx => packedVar_ofStd_eval_eq σ w idx
  | _, .const _ => rfl
  | _, .extract start len e => by
    simp [BVExpr.toStd, BVExpr.eval, bvExpr_ofStd_eval σ e]
  | _, .bin lhs op rhs => by
    have hl := bvExpr_ofStd_eval σ lhs
    have hr := bvExpr_ofStd_eval σ rhs
    cases op <;> simp [BVExpr.toStd, BVBinOp.toStd,
      Std.Tactic.BVDecide.BVBinOp.eval, BVExpr.eval, BVBinOp.eval, hl, hr]
  | _, .un op e => by
    have he := bvExpr_ofStd_eval σ e
    cases op <;> simp [BVExpr.toStd, BVUnOp.toStd,
      Std.Tactic.BVDecide.BVUnOp.eval, BVExpr.eval, BVUnOp.eval, he]
  | _, .append lhs rhs h => by
    have hl := bvExpr_ofStd_eval σ lhs
    have hr := bvExpr_ofStd_eval σ rhs
    subst h
    simp [BVExpr.toStd, BVExpr.eval, hl, hr]
  | _, .replicate n e h => by
    have he := bvExpr_ofStd_eval σ e
    subst h
    simp [BVExpr.toStd, BVExpr.eval, he]
  | _, .shiftLeft lhs rhs => by
    simp [BVExpr.toStd, BVExpr.eval,
      bvExpr_ofStd_eval σ lhs, bvExpr_ofStd_eval σ rhs]
  | _, .shiftRight lhs rhs => by
    simp [BVExpr.toStd, BVExpr.eval,
      bvExpr_ofStd_eval σ lhs, bvExpr_ofStd_eval σ rhs]
  | _, .arithShiftRight lhs rhs => by
    simp [BVExpr.toStd, BVExpr.eval,
      bvExpr_ofStd_eval σ lhs, bvExpr_ofStd_eval σ rhs]

private theorem bvLogicalExpr_toStd_eval (σ : Assignment) (e : BVLogicalExpr) :
    Std.Tactic.BVDecide.BVLogicalExpr.eval (Assignment.toStd σ) e.toStd = e.eval σ := by
  induction e with
  | literal p =>
    cases p with
    | bin l op r =>
      cases op <;> simp [BVLogicalExpr.toStd, BVPred.toStd, BVBinPred.toStd,
        Std.Tactic.BVDecide.BVPred.eval,
        Std.Tactic.BVDecide.BVBinPred.eval, BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval,
        bvExpr_toStd_eval]
    | getLsbD e idx =>
      simp [BVLogicalExpr.toStd, BVPred.toStd,
        Std.Tactic.BVDecide.BVPred.eval, BVLogicalExpr.eval, BVPred.eval, bvExpr_toStd_eval]
  | const b => rfl
  | not x ih =>
    simp [BVLogicalExpr.toStd, BVLogicalExpr.eval, ih]
  | gate g l r ihl ihr =>
    cases g <;> simp [BVLogicalExpr.toStd, Gate.toStd,
      Std.Tactic.BVDecide.Gate.eval, BVLogicalExpr.eval, Gate.eval, ihl, ihr]
  | ite d l r ihd ihl ihr =>
    simp [BVLogicalExpr.toStd, BVLogicalExpr.eval, ihd, ihl, ihr]

private theorem bvLogicalExpr_ofStd_eval (σ : Std.Tactic.BVDecide.BVExpr.Assignment)
    (e : BVLogicalExpr) :
    e.eval (Assignment.ofStd σ) = Std.Tactic.BVDecide.BVLogicalExpr.eval σ e.toStd := by
  induction e with
  | literal p =>
    cases p with
    | bin l op r =>
      cases op <;> simp [BVLogicalExpr.toStd, BVPred.toStd, BVBinPred.toStd,
        Std.Tactic.BVDecide.BVPred.eval,
        Std.Tactic.BVDecide.BVBinPred.eval, BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval,
        bvExpr_ofStd_eval]
    | getLsbD e idx =>
      simp [BVLogicalExpr.toStd, BVPred.toStd,
        Std.Tactic.BVDecide.BVPred.eval, BVLogicalExpr.eval, BVPred.eval, bvExpr_ofStd_eval]
  | const b => rfl
  | not x ih =>
    simp [BVLogicalExpr.toStd, BVLogicalExpr.eval, ih]
  | gate g l r ihl ihr =>
    cases g <;> simp [BVLogicalExpr.toStd, Gate.toStd,
      Std.Tactic.BVDecide.Gate.eval, BVLogicalExpr.eval, Gate.eval, ihl, ihr]
  | ite d l r ihd ihl ihr =>
    simp [BVLogicalExpr.toStd, BVLogicalExpr.eval, ihd, ihl, ihr]

/-- Bidirectional UNSAT equivalence between `BVProgInit.BVLogicalExpr` and
`BVDecide.BVLogicalExpr`. -/
public theorem bvLogicalExpr_unsat_iff_toStd (e : BVLogicalExpr) :
    e.Unsat ↔ e.toStd.Unsat := by
  constructor
  · intro hu σ
    rw [← bvLogicalExpr_ofStd_eval σ e]
    exact hu (Assignment.ofStd σ)
  · intro hu σ
    rw [← bvLogicalExpr_toStd_eval σ e]
    exact hu (Assignment.toStd σ)

/-! ## 3. Parser Correspondence -/

@[expose] public def VarEntry.toStd (v : VarEntry) : BVProg.VarEntry :=
  ⟨v.bvIdx, v.width⟩

@[expose] public def ProgNode.toStd : ProgNode → BVProg.ProgNode
  | .bv w e => .bv w e.toStd
  | .bool e => .bool e.toStd

@[expose] public def treeMap {α β : Type} (f : α → β) : RadixTree α → BVProg.RadixTree β
  | .empty => .empty
  | .node v c0 c1 c2 c3 =>
    .node (v.map f) (treeMap f c0) (treeMap f c1) (treeMap f c2) (treeMap f c3)

private theorem treeMap_getAux {α β : Type} (f : α → β) :
    ∀ (fuel : Nat) (t : RadixTree α) (idx : Nat),
      BVProg.RadixTree.getAux fuel (treeMap f t) idx = (RadixTree.getAux fuel t idx).map f
  | 0, .empty, _ => rfl
  | _ + 1, .empty, _ => rfl
  | 0, .node _ _ _ _ _, _ => rfl
  | fuel + 1, .node _ c0 c1 c2 c3, idx => by
    simp only [treeMap, BVProg.RadixTree.getAux, RadixTree.getAux]
    cases Nat.beq idx 0 with
    | true => rfl
    | false =>
      simp only
      cases Nat.blt (idx % 4) 2 with
      | true =>
        simp only
        cases Nat.beq (idx % 4) 0 with
        | true => exact treeMap_getAux f fuel c0 (idx / 4)
        | false => exact treeMap_getAux f fuel c1 (idx / 4)
      | false =>
        simp only
        cases Nat.beq (idx % 4) 2 with
        | true => exact treeMap_getAux f fuel c2 (idx / 4)
        | false => exact treeMap_getAux f fuel c3 (idx / 4)

private theorem treeMap_get {α β : Type} (f : α → β) (t : RadixTree α) (idx : Nat) :
    BVProg.RadixTree.get? (treeMap f t) idx = (RadixTree.get? t idx).map f :=
  treeMap_getAux f 16 t idx

private theorem treeMap_insertAux {α β : Type} (f : α → β) :
    ∀ (fuel : Nat) (t : RadixTree α) (idx : Nat) (x : α),
      treeMap f (RadixTree.insertAux fuel t idx x) =
        BVProg.RadixTree.insertAux fuel (treeMap f t) idx (f x)
  | 0, .empty, _, _ => rfl
  | 0, .node _ _ _ _ _, _, _ => rfl
  | fuel + 1, .empty, idx, x => by
    simp only [RadixTree.insertAux, treeMap, BVProg.RadixTree.insertAux]
    cases Nat.beq idx 0 with
    | true => rfl
    | false =>
      simp only
      cases Nat.blt (idx % 4) 2 with
      | true =>
        simp only
        cases Nat.beq (idx % 4) 0 <;> simp [treeMap, treeMap_insertAux f fuel .empty (idx / 4) x]
      | false =>
        simp only
        cases Nat.beq (idx % 4) 2 <;> simp [treeMap, treeMap_insertAux f fuel .empty (idx / 4) x]
  | fuel + 1, .node v c0 c1 c2 c3, idx, x => by
    simp only [RadixTree.insertAux, treeMap, BVProg.RadixTree.insertAux]
    cases Nat.beq idx 0 with
    | true => rfl
    | false =>
      simp only
      cases Nat.blt (idx % 4) 2 with
      | true =>
        simp only
        cases Nat.beq (idx % 4) 0 <;> simp [treeMap, treeMap_insertAux f fuel _ (idx / 4) x]
      | false =>
        simp only
        cases Nat.beq (idx % 4) 2 <;> simp [treeMap, treeMap_insertAux f fuel _ (idx / 4) x]

private theorem treeMap_insert {α β : Type} (f : α → β) (t : RadixTree α) (idx : Nat) (x : α) :
    treeMap f (t.insert idx x) = (treeMap f t).insert idx (f x) :=
  treeMap_insertAux f 16 t idx x

private theorem wordsToBytesLE_eq (ws : List Nat) :
    wordsToBytesLE ws = BVProg.wordsToBytesLE ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordsToBytesLE, BVProg.wordsToBytesLE, ih]

private theorem bytesToWordsLE_eq (bs : List UInt8) :
    bytesToWordsLE bs = BVProg.bytesToWordsLE bs := by
  match bs with
  | [] => rfl
  | [ _ ] => rfl
  | [ _, _ ] => rfl
  | [ _, _, _ ] => rfl
  | b0 :: b1 :: b2 :: b3 :: rest =>
    dsimp only [bytesToWordsLE, BVProg.bytesToWordsLE, u32OfBytesLE, BVProg.u32OfBytesLE]
    rw [bytesToWordsLE_eq rest]
    cases BVProg.bytesToWordsLE rest <;> rfl

private theorem parseVars_eq :
    ∀ (n idx : Nat) (vars : BinTree VarEntry) (ws : List Nat),
      BVProg.parseVars n idx (treeMap VarEntry.toStd vars) ws =
        (parseVars n idx vars ws).map (fun p => (treeMap VarEntry.toStd p.1, p.2))
  | 0, _, _, _ => rfl
  | n + 1, idx, vars, [] => rfl
  | n + 1, idx, vars, [ _ ] => rfl
  | n + 1, idx, vars, bvIdx :: width :: rest => by
    simp only [BVProg.parseVars, parseVars, isU32, BVProg.isU32, u32Bound, BVProg.u32Bound]
    cases Nat.blt bvIdx 4294967296 && Nat.blt width 4294967296 with
    | false => rfl
    | true =>
      dsimp only
      have hins : BVProg.RadixTree.insert (treeMap VarEntry.toStd vars) idx
          { bvIdx := bvIdx, width := width } =
          treeMap VarEntry.toStd (vars.insert idx ⟨bvIdx, width⟩) :=
        (treeMap_insert VarEntry.toStd vars idx ⟨bvIdx, width⟩).symm
      rw [hins]
      exact parseVars_eq n (idx + 1) _ rest

private theorem parseCwords_eq :
    ∀ (n idx : Nat) (cw : BinTree Nat) (ws : List Nat),
      BVProg.parseCwords n idx (treeMap id cw) ws =
        (parseCwords n idx cw ws).map (fun p => (treeMap id p.1, p.2))
  | 0, _, _, _ => rfl
  | n + 1, idx, cw, [] => rfl
  | n + 1, idx, cw, w :: rest => by
    simp only [BVProg.parseCwords, parseCwords, isU32, BVProg.isU32, u32Bound, BVProg.u32Bound]
    cases Nat.blt w 4294967296 with
    | false => rfl
    | true =>
      dsimp only
      have hins : BVProg.RadixTree.insert (treeMap id cw) idx w =
          treeMap id (cw.insert idx w) :=
        (treeMap_insert id cw idx w).symm
      rw [hins]
      exact parseCwords_eq n (idx + 1) _ rest

private theorem readConstNatAux_eq (cw : BinTree Nat) (base : Nat) :
    ∀ (k acc : Nat),
      BVProg.readConstNatAux (treeMap id cw) base k acc = readConstNatAux cw base k acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [BVProg.readConstNatAux, readConstNatAux, treeMap_get]
    cases cw.get? (base + k) with
    | none => rfl
    | some _ => exact readConstNatAux_eq cw base k _

private theorem decodeNode_eq (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (nodes : BinTree ProgNode) (op w a b c : Nat) :
    BVProg.decodeNode (treeMap VarEntry.toStd vars) (treeMap id cwords)
      (treeMap ProgNode.toStd nodes) op w a b c =
      (decodeNode vars cwords nodes op w a b c).map ProgNode.toStd := by
  dsimp only [BVProg.decodeNode, decodeNode]
  have hget : ∀ idx, BVProg.RadixTree.get? (treeMap ProgNode.toStd nodes) idx =
      (RadixTree.get? nodes idx).map ProgNode.toStd := treeMap_get ProgNode.toStd nodes
  have hmkBin : ∀ op' : BVBinOp,
      BVProg.mkBvBin (treeMap ProgNode.toStd nodes) w a b op'.toStd =
        (mkBvBin nodes w a b op').map ProgNode.toStd := by
    intro op'
    simp only [BVProg.mkBvBin, mkBvBin, hget]
    cases nodes.get? a with
    | none => rfl
    | some na => cases nodes.get? b with
      | none => cases na <;> rfl
      | some nb => cases na with
        | bool _ => cases nb <;> rfl
        | bv lw lhs => cases nb with
          | bool _ => simp [Option.map, ProgNode.toStd]
          | bv rw rhs =>
            simp only [Option.map, ProgNode.toStd]
            by_cases hl : lw = w
            · by_cases hr : rw = w
              · subst hl; subst hr; simp [BVExpr.toStd]
              · simp [hl, hr]
            · simp [hl]
  have hmkUn : ∀ op' : BVUnOp,
      BVProg.mkBvUn (treeMap ProgNode.toStd nodes) w a op'.toStd =
        (mkBvUn nodes w a op').map ProgNode.toStd := by
    intro op'
    simp only [BVProg.mkBvUn, mkBvUn, hget]
    cases nodes.get? a with
    | none => rfl
    | some na => cases na with
      | bool _ => rfl
      | bv ew e =>
        simp only [Option.map, ProgNode.toStd]
        by_cases h : ew = w
        · subst h; simp [BVExpr.toStd]
        · simp [h]
  have hmkPred : ∀ op' : BVBinPred,
      BVProg.mkPredBin (treeMap ProgNode.toStd nodes) w a b op'.toStd =
        (mkPredBin nodes w a b op').map ProgNode.toStd := by
    intro op'
    simp only [BVProg.mkPredBin, mkPredBin, hget]
    cases Nat.beq w 1 with
    | false => rfl
    | true =>
      cases nodes.get? a with
      | none => rfl
      | some na => cases nodes.get? b with
        | none => cases na <;> rfl
        | some nb => cases na with
          | bool _ => cases nb <;> rfl
          | bv lw lhs => cases nb with
            | bool _ => simp [Option.map, ProgNode.toStd]
            | bv rw rhs =>
              simp only [Option.map, ProgNode.toStd]
              by_cases h : rw = lw
              · subst h; simp [BVLogicalExpr.toStd, BVPred.toStd]
              · simp [h]
  have hmkGate : ∀ op' : Gate,
      BVProg.mkGateNode (treeMap ProgNode.toStd nodes) w a b op'.toStd =
        (mkGateNode nodes w a b op').map ProgNode.toStd := by
    intro op'
    simp only [BVProg.mkGateNode, mkGateNode, hget]
    cases Nat.beq w 1 with
    | false => rfl
    | true =>
      cases nodes.get? a with
      | none => rfl
      | some na => cases nodes.get? b with
        | none => cases na <;> rfl
        | some nb => cases na <;> cases nb <;> rfl
  cases Nat.blt op 16 with
  | true =>
    simp only
    cases Nat.blt op 8 with
    | true =>
      simp only
      cases Nat.blt op 4 with
      | true =>
        simp only
        cases Nat.blt op 2 with
        | true =>
          simp only
          cases Nat.beq op 0 with
          | true =>
            simp only [treeMap_get]
            cases vars.get? a with
            | none => rfl
            | some ve =>
              simp only [Option.map, VarEntry.toStd]
              cases Nat.beq ve.width w <;> rfl
          | false =>
            simp only [readConstNatAux_eq]
            cases readConstNatAux cwords a ((w + 31) / 32) 0 <;> rfl
        | false =>
          simp only
          cases Nat.beq op 2 with
          | true =>
            simp only [hget]
            cases nodes.get? b with
            | none => rfl
            | some nb => cases nb <;> rfl
          | false => exact hmkBin .and
      | false =>
        simp only
        cases Nat.blt op 6 with
        | true =>
          simp only
          cases Nat.beq op 4 with
          | true => exact hmkBin .or
          | false => exact hmkBin .xor
        | false =>
          simp only
          cases Nat.beq op 6 with
          | true => exact hmkBin .add
          | false => exact hmkBin .mul
    | false =>
      simp only
      cases Nat.blt op 12 with
      | true =>
        simp only
        cases Nat.blt op 10 with
        | true =>
          simp only
          cases Nat.beq op 8 with
          | true => exact hmkBin .udiv
          | false => exact hmkBin .umod
        | false =>
          simp only
          cases Nat.beq op 10 with
          | true => exact hmkUn .not
          | false => exact hmkUn (.rotateLeft b)
      | false =>
        simp only
        cases Nat.blt op 14 with
        | true =>
          simp only
          cases Nat.beq op 12 with
          | true => exact hmkUn (.rotateRight b)
          | false => exact hmkUn (.arithShiftRightConst b)
        | false =>
          simp only
          cases Nat.beq op 14 with
          | true => exact hmkUn .reverse
          | false => exact hmkUn .clz
  | false =>
    simp only
    cases Nat.blt op 24 with
    | true =>
      simp only
      cases Nat.blt op 20 with
      | true =>
        simp only
        cases Nat.blt op 18 with
        | true =>
          simp only
          cases Nat.beq op 16 with
          | true => exact hmkUn .cpop
          | false =>
            simp only [hget]
            cases nodes.get? a with
            | none => rfl
            | some na => cases nodes.get? b with
              | none => cases na <;> rfl
              | some nb => cases na with
                | bool _ => cases nb <;> rfl
                | bv lw lhs => cases nb with
                  | bool _ => simp [Option.map, ProgNode.toStd]
                  | bv rw rhs =>
                    simp only [Option.map, ProgNode.toStd]
                    by_cases h : w = lw + rw
                    · subst h; simp [BVExpr.toStd]
                    · simp [h]
        | false =>
          simp only
          cases Nat.beq op 18 with
          | true =>
            simp only [hget]
            cases nodes.get? a with
            | none => rfl
            | some na => cases na with
              | bool _ => rfl
              | bv ew e =>
                simp only [Option.map, ProgNode.toStd]
                by_cases h : w = ew * b
                · subst h; simp [BVExpr.toStd]
                · simp [h]
          | false =>
            simp only [hget]
            cases nodes.get? a with
            | none => rfl
            | some na => cases nodes.get? b with
              | none => cases na <;> rfl
              | some nb => cases na with
                | bool _ => cases nb <;> rfl
                | bv lw lhs => cases nb with
                  | bool _ => simp [Option.map, ProgNode.toStd]
                  | bv rw rhs =>
                    simp only [Option.map, ProgNode.toStd]
                    by_cases h : lw = w
                    · subst h; simp [BVExpr.toStd]
                    · simp [h]
      | false =>
        simp only
        cases Nat.blt op 22 with
        | true =>
          simp only
          cases Nat.beq op 20 with
          | true =>
            simp only [hget]
            cases nodes.get? a with
            | none => rfl
            | some na => cases nodes.get? b with
              | none => cases na <;> rfl
              | some nb => cases na with
                | bool _ => cases nb <;> rfl
                | bv lw lhs => cases nb with
                  | bool _ => simp [Option.map, ProgNode.toStd]
                  | bv rw rhs =>
                    simp only [Option.map, ProgNode.toStd]
                    by_cases h : lw = w
                    · subst h; simp [BVExpr.toStd]
                    · simp [h]
          | false =>
            simp only [hget]
            cases nodes.get? a with
            | none => rfl
            | some na => cases nodes.get? b with
              | none => cases na <;> rfl
              | some nb => cases na with
                | bool _ => cases nb <;> rfl
                | bv lw lhs => cases nb with
                  | bool _ => simp [Option.map, ProgNode.toStd]
                  | bv rw rhs =>
                    simp only [Option.map, ProgNode.toStd]
                    by_cases h : lw = w
                    · subst h; simp [BVExpr.toStd]
                    · simp [h]
        | false =>
          simp only
          cases Nat.beq op 22 with
          | true => exact hmkPred .eq
          | false => exact hmkPred .ult
    | false =>
      simp only
      cases Nat.blt op 28 with
      | true =>
        simp only
        cases Nat.blt op 26 with
        | true =>
          simp only
          cases Nat.beq op 24 with
          | true =>
            simp only
            cases Nat.beq w 1 with
            | false => rfl
            | true =>
              simp only [hget]
              cases nodes.get? a with
              | none => rfl
              | some na => cases na <;> rfl
          | false =>
            simp only
            cases Nat.beq w 1 && Nat.blt a 2 <;> rfl
        | false =>
          simp only
          cases Nat.beq op 26 with
          | true =>
            simp only
            cases Nat.beq w 1 with
            | false => rfl
            | true =>
              simp only [hget]
              cases nodes.get? a with
              | none => rfl
              | some na => cases na <;> rfl
          | false => exact hmkGate .and
      | false =>
        simp only
        cases Nat.blt op 32 with
        | false => rfl
        | true =>
          simp only
          cases Nat.blt op 30 with
          | true =>
            simp only
            cases Nat.beq op 28 with
            | true => exact hmkGate .xor
            | false => exact hmkGate .beq
          | false =>
            simp only
            cases Nat.beq op 30 with
            | true => exact hmkGate .or
            | false =>
              simp only
              cases Nat.beq w 1 with
              | false => rfl
              | true =>
                simp only [hget]
                cases nodes.get? a with
                | none => rfl
                | some na => cases nodes.get? b with
                  | none => cases na <;> rfl
                  | some nb => cases nodes.get? c with
                    | none => cases na <;> cases nb <;> rfl
                    | some nc => cases na <;> cases nb <;> cases nc <;> rfl

private theorem parseNodes_eq (vars : BinTree VarEntry) (cwords : BinTree Nat) :
    ∀ (n idx : Nat) (nodes : BinTree ProgNode) (ws : List Nat),
      BVProg.parseNodes (treeMap VarEntry.toStd vars) (treeMap id cwords) n idx
          (treeMap ProgNode.toStd nodes) ws =
        (parseNodes vars cwords n idx nodes ws).map (fun p => (treeMap ProgNode.toStd p.1, p.2))
  | 0, _, _, _ => rfl
  | n + 1, idx, nodes, [] => rfl
  | n + 1, idx, nodes, [ _ ] => rfl
  | n + 1, idx, nodes, [ _, _ ] => rfl
  | n + 1, idx, nodes, [ _, _, _ ] => rfl
  | n + 1, idx, nodes, [ _, _, _, _ ] => rfl
  | n + 1, idx, nodes, op :: w :: a :: b :: c :: rest => by
    simp only [BVProg.parseNodes, parseNodes, isU32, BVProg.isU32, u32Bound, BVProg.u32Bound]
    cases Nat.blt op 4294967296 && Nat.blt w 4294967296 && Nat.blt a 4294967296 &&
        Nat.blt b 4294967296 && Nat.blt c 4294967296
    · rfl
    · simp only [decodeNode_eq]
      cases decodeNode vars cwords nodes op w a b c with
      | none => rfl
      | some nd =>
        simp only [Option.map_some]
        rw [← treeMap_insert ProgNode.toStd nodes idx nd]
        exact parseNodes_eq vars cwords n (idx + 1) _ rest

/-- Parser refinement: `BVProg.parseWords ws = (parseWords ws).map BVLogicalExpr.toStd`. -/
public theorem parseWords_eq (ws : List Nat) :
    BVProg.parseWords ws = (parseWords ws).map BVLogicalExpr.toStd := by
  match ws with
  | [] | [ _ ] | [ _, _ ] | [ _, _, _ ] | [ _, _, _, _ ] | [ _, _, _, _, _ ]
  | [ _, _, _, _, _, _ ] | [ _, _, _, _, _, _, _ ] => rfl
  | magic :: ver :: nVars :: nNodes :: nCwords :: root :: r0 :: r1 :: rest =>
    simp only [BVProg.parseWords, parseWords, isU32, BVProg.isU32, u32Bound, BVProg.u32Bound,
      bvpMagic, BVProg.bvpMagic, bvpVersion, BVProg.bvpVersion]
    cases Nat.blt magic 4294967296 && Nat.blt ver 4294967296 && Nat.blt nVars 4294967296 &&
        Nat.blt nNodes 4294967296 && Nat.blt nCwords 4294967296 && Nat.blt root 4294967296 &&
        Nat.blt r0 4294967296 && Nat.blt r1 4294967296 &&
        Nat.beq magic 827348546 && Nat.beq ver 1 && Nat.blt 0 nNodes && Nat.blt root nNodes with
    | false => rfl
    | true =>
      dsimp only
      have hpv := parseVars_eq nVars 0 .empty rest
      have htreeV : treeMap VarEntry.toStd .empty = .empty := rfl
      rw [htreeV] at hpv
      rw [hpv]
      cases parseVars nVars 0 .empty rest with
      | none => rfl
      | some p1 =>
        simp only [Option.map_some]
        have hpc := parseCwords_eq nCwords 0 .empty p1.2
        have htreeC : treeMap (@id Nat) .empty = .empty := rfl
        rw [htreeC] at hpc
        rw [hpc]
        cases parseCwords nCwords 0 .empty p1.2 with
        | none => rfl
        | some p2 =>
          simp only [Option.map_some]
          have hpn := parseNodes_eq p1.1 p2.1 nNodes 0 .empty p2.2
          have htreeN : treeMap ProgNode.toStd .empty = .empty := rfl
          rw [htreeN] at hpn
          rw [hpn]
          cases parseNodes p1.1 p2.1 nNodes 0 .empty p2.2 with
          | none => rfl
          | some p3 =>
            rcases p3 with ⟨nodes, rem⟩
            simp only [Option.map_some]
            cases rem with
            | nil =>
              dsimp only
              rw [treeMap_get]
              cases nodes.get? root with
              | none => rfl
              | some nd => cases nd <;> rfl
            | cons _ _ => rfl

/-- Byte-level parser refinement: `BVProg.parse bs = (parse bs).map BVLogicalExpr.toStd`. -/
public theorem parse_eq (bs : List UInt8) :
    BVProg.parse bs = (parse bs).map BVLogicalExpr.toStd := by
  simp only [BVProg.parse, parse, ← bytesToWordsLE_eq bs]
  cases bytesToWordsLE bs with
  | none => rfl
  | some ws => exact parseWords_eq ws

/-- Lift `BVProg.parse` UNSAT soundness into `BVProgInit.parse` UNSAT soundness. -/
public theorem unsat_init_of_std {bs : List UInt8}
    (h : ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr, BVProg.parse bs = some prog → prog.Unsat) :
    ∀ prog : BVLogicalExpr, parse bs = some prog → prog.Unsat := by
  intro prog hp
  have hstd : BVProg.parse bs = some prog.toStd := by
    rw [parse_eq, hp]; rfl
  exact (bvLogicalExpr_unsat_iff_toStd prog).mpr (h prog.toStd hstd)

/-- Recover `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` from `BVProgInit` UNSAT postcondition. -/
public theorem unsat_std_of_init {bs : List UInt8}
    (h : ∀ prog : BVLogicalExpr, parse bs = some prog → prog.Unsat) :
    ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr, BVProg.parse bs = some prog → prog.Unsat := by
  intro prog hp
  rw [parse_eq] at hp
  cases h0 : parse bs with
  | none => simp [h0] at hp
  | some prog0 =>
    simp [h0] at hp
    subst hp
    exact (bvLogicalExpr_unsat_iff_toStd prog0).mp (h prog0 h0)

end LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
