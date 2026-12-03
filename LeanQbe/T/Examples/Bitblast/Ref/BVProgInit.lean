/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `Init`-Only `BVP1` Bytecode AST, Parser & Semantics (`Bitblast.Ref.BVProgInit`)

Pure `Init`-only (`0` `Std.*` imports, `0` `@[implemented_by]` overrides outside `Init`)
mirror of `Bitblast.Ref.BVProg` for `Std3Guard`-clean `NativeProc.post` contracts.
Bridged to `Std.Tactic.BVDecide.BVLogicalExpr` in `Bitblast.Proofs.BVProgInitBridge`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Ref.BVProgInit

/-! ## 1. `BVP1` Format Constants & Opcodes -/

@[expose] def bvpMagic : Nat := 0x31505642
@[expose] def bvpVersion : Nat := 1
@[expose] def u32Bound : Nat := 4294967296

@[expose] def opVar : Nat := 0
@[expose] def opConst : Nat := 1
@[expose] def opExtract : Nat := 2
@[expose] def opAnd : Nat := 3
@[expose] def opOr : Nat := 4
@[expose] def opXor : Nat := 5
@[expose] def opAdd : Nat := 6
@[expose] def opMul : Nat := 7
@[expose] def opUdiv : Nat := 8
@[expose] def opUmod : Nat := 9
@[expose] def opNot : Nat := 10
@[expose] def opRotL : Nat := 11
@[expose] def opRotR : Nat := 12
@[expose] def opAshrC : Nat := 13
@[expose] def opReverse : Nat := 14
@[expose] def opClz : Nat := 15
@[expose] def opCpop : Nat := 16
@[expose] def opAppend : Nat := 17
@[expose] def opReplicate : Nat := 18
@[expose] def opShl : Nat := 19
@[expose] def opUshr : Nat := 20
@[expose] def opAshr : Nat := 21
@[expose] def opEq : Nat := 22
@[expose] def opUlt : Nat := 23
@[expose] def opGetLsbD : Nat := 24
@[expose] def opBConst : Nat := 25
@[expose] def opBNot : Nat := 26
@[expose] def opGateAnd : Nat := 27
@[expose] def opGateXor : Nat := 28
@[expose] def opGateBeq : Nat := 29
@[expose] def opGateOr : Nat := 30
@[expose] def opIte : Nat := 31

/-! ## 2. `Init`-Only Bitvector Expression & Formula AST -/

inductive BVBinOp where
  | and | or | xor | add | mul | udiv | umod

@[expose] def BVBinOp.eval {w : Nat} : BVBinOp → BitVec w → BitVec w → BitVec w
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)
  | .add => (· + ·)
  | .mul => (· * ·)
  | .udiv => (· / ·)
  | .umod => (· % ·)

inductive BVUnOp where
  | not
  | rotateLeft (n : Nat)
  | rotateRight (n : Nat)
  | arithShiftRightConst (n : Nat)
  | reverse
  | clz
  | cpop

@[expose] def BVUnOp.eval {w : Nat} : BVUnOp → BitVec w → BitVec w
  | .not => fun x => ~~~x
  | .rotateLeft n => fun x => x.rotateLeft n
  | .rotateRight n => fun x => x.rotateRight n
  | .arithShiftRightConst n => fun x => x.sshiftRight n
  | .reverse => BitVec.reverse
  | .clz => BitVec.clz
  | .cpop => BitVec.cpop

inductive BVExpr : Nat → Type where
  | var {w : Nat} (idx : Nat) : BVExpr w
  | const {w : Nat} (val : BitVec w) : BVExpr w
  | extract {w : Nat} (start len : Nat) (expr : BVExpr w) : BVExpr len
  | bin {w : Nat} (lhs : BVExpr w) (op : BVBinOp) (rhs : BVExpr w) : BVExpr w
  | un {w : Nat} (op : BVUnOp) (operand : BVExpr w) : BVExpr w
  | append {l r w : Nat} (lhs : BVExpr l) (rhs : BVExpr r) (h : w = l + r) : BVExpr w
  | replicate {w w' : Nat} (n : Nat) (expr : BVExpr w) (h : w' = w * n) : BVExpr w'
  | shiftLeft {m n : Nat} (lhs : BVExpr m) (rhs : BVExpr n) : BVExpr m
  | shiftRight {m n : Nat} (lhs : BVExpr m) (rhs : BVExpr n) : BVExpr m
  | arithShiftRight {m n : Nat} (lhs : BVExpr m) (rhs : BVExpr n) : BVExpr m

structure PackedBitVec where
  {w : Nat}
  bv : BitVec w

abbrev Assignment := Lean.RArray PackedBitVec

@[expose] def BVExpr.eval (assign : Assignment) : {w : Nat} → BVExpr w → BitVec w
  | w, .var idx =>
    let packed := assign.get idx
    if h : packed.w = w then h ▸ packed.bv else BitVec.truncate w packed.bv
  | _, .const val => val
  | _, .extract start len expr => BitVec.extractLsb' start len (BVExpr.eval assign expr)
  | _, .bin lhs op rhs => op.eval (BVExpr.eval assign lhs) (BVExpr.eval assign rhs)
  | _, .un op operand => op.eval (BVExpr.eval assign operand)
  | _, .append lhs rhs h => h ▸ (BVExpr.eval assign lhs ++ BVExpr.eval assign rhs)
  | _, .replicate n expr h => h ▸ BitVec.replicate n (BVExpr.eval assign expr)
  | _, .shiftLeft lhs rhs => BVExpr.eval assign lhs <<< BVExpr.eval assign rhs
  | _, .shiftRight lhs rhs => BVExpr.eval assign lhs >>> BVExpr.eval assign rhs
  | _, .arithShiftRight lhs rhs =>
    BitVec.sshiftRight' (BVExpr.eval assign lhs) (BVExpr.eval assign rhs)

inductive BVBinPred where
  | eq | ult

@[expose] def BVBinPred.eval {w : Nat} : BVBinPred → BitVec w → BitVec w → Bool
  | .eq => (· == ·)
  | .ult => BitVec.ult

inductive BVPred where
  | bin {w : Nat} (lhs : BVExpr w) (op : BVBinPred) (rhs : BVExpr w) : BVPred
  | getLsbD {w : Nat} (expr : BVExpr w) (idx : Nat) : BVPred

@[expose] def BVPred.eval (assign : Assignment) : BVPred → Bool
  | .bin lhs op rhs => op.eval (BVExpr.eval assign lhs) (BVExpr.eval assign rhs)
  | .getLsbD expr idx => (BVExpr.eval assign expr).getLsbD idx

inductive Gate where
  | and | xor | beq | or

@[expose] def Gate.eval : Gate → Bool → Bool → Bool
  | .and => (· && ·)
  | .xor => (· ^^ ·)
  | .beq => (· == ·)
  | .or => (· || ·)

inductive BVLogicalExpr where
  | literal (pred : BVPred)
  | const (b : Bool)
  | not (x : BVLogicalExpr)
  | gate (g : Gate) (lhs rhs : BVLogicalExpr)
  | ite (disc lhs rhs : BVLogicalExpr)

@[expose] def BVLogicalExpr.eval (assign : Assignment) : BVLogicalExpr → Bool
  | .literal pred => pred.eval assign
  | .const b => b
  | .not x => !BVLogicalExpr.eval assign x
  | .gate g lhs rhs => g.eval (BVLogicalExpr.eval assign lhs) (BVLogicalExpr.eval assign rhs)
  | .ite d l r =>
    if BVLogicalExpr.eval assign d then BVLogicalExpr.eval assign l else BVLogicalExpr.eval assign r

@[expose] def BVLogicalExpr.Unsat (x : BVLogicalExpr) : Prop :=
  ∀ σ : Assignment, x.eval σ = false

/-! ## 3. Little-Endian Word <-> Byte Encoding & RadixTree Parser (`Init`-Only) -/

@[expose] def wordsToBytesLE : List Nat → List UInt8
  | [] => []
  | w :: ws =>
    (w % 256).toUInt8 :: ((w / 256) % 256).toUInt8 ::
    ((w / 65536) % 256).toUInt8 :: ((w / 16777216) % 256).toUInt8 ::
    wordsToBytesLE ws

@[expose] def u32OfBytesLE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))

@[expose] def bytesToWordsLE : List UInt8 → Option (List Nat)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match bytesToWordsLE rest with
    | some ws => some (u32OfBytesLE b0 b1 b2 b3 :: ws)
    | none => none
  | _ => none

inductive RadixTree (α : Type) where
  | empty
  | node (val : Option α) (c0 c1 c2 c3 : RadixTree α)

abbrev BinTree := RadixTree

@[expose] def RadixTree.getAux {α : Type} : Nat → RadixTree α → Nat → Option α
  | _, .empty, _ => none
  | 0, .node v _ _ _ _, _ => v
  | fuel + 1, .node v c0 c1 c2 c3, idx =>
    match Nat.beq idx 0 with
    | true => v
    | false =>
      let r := idx % 4
      let q := idx / 4
      match Nat.blt r 2 with
      | true =>
        match Nat.beq r 0 with
        | true => RadixTree.getAux fuel c0 q
        | false => RadixTree.getAux fuel c1 q
      | false =>
        match Nat.beq r 2 with
        | true => RadixTree.getAux fuel c2 q
        | false => RadixTree.getAux fuel c3 q

@[expose] def RadixTree.get? {α : Type} (t : RadixTree α) (idx : Nat) : Option α :=
  RadixTree.getAux 16 t idx

@[expose] def RadixTree.insertAux {α : Type} :
    Nat → RadixTree α → Nat → α → RadixTree α
  | 0, .empty, _, x => .node (some x) .empty .empty .empty .empty
  | 0, .node _ c0 c1 c2 c3, _, x => .node (some x) c0 c1 c2 c3
  | fuel + 1, .empty, idx, x =>
    match Nat.beq idx 0 with
    | true => .node (some x) .empty .empty .empty .empty
    | false =>
      let r := idx % 4
      let q := idx / 4
      let sub := RadixTree.insertAux fuel .empty q x
      match Nat.blt r 2 with
      | true =>
        match Nat.beq r 0 with
        | true => .node none sub .empty .empty .empty
        | false => .node none .empty sub .empty .empty
      | false =>
        match Nat.beq r 2 with
        | true => .node none .empty .empty sub .empty
        | false => .node none .empty .empty .empty sub
  | fuel + 1, .node v c0 c1 c2 c3, idx, x =>
    match Nat.beq idx 0 with
    | true => .node (some x) c0 c1 c2 c3
    | false =>
      let r := idx % 4
      let q := idx / 4
      match Nat.blt r 2 with
      | true =>
        match Nat.beq r 0 with
        | true => .node v (RadixTree.insertAux fuel c0 q x) c1 c2 c3
        | false => .node v c0 (RadixTree.insertAux fuel c1 q x) c2 c3
      | false =>
        match Nat.beq r 2 with
        | true => .node v c0 c1 (RadixTree.insertAux fuel c2 q x) c3
        | false => .node v c0 c1 c2 (RadixTree.insertAux fuel c3 q x)

@[expose] def RadixTree.insert {α : Type} (t : RadixTree α) (idx : Nat) (x : α) :
    RadixTree α :=
  RadixTree.insertAux 16 t idx x

structure VarEntry where
  bvIdx : Nat
  width : Nat

inductive ProgNode where
  | bv (w : Nat) (expr : BVExpr w)
  | bool (expr : BVLogicalExpr)

@[expose] def isU32 (x : Nat) : Bool :=
  Nat.blt x u32Bound

@[expose] def parseVars :
    Nat → Nat → BinTree VarEntry → List Nat → Option (BinTree VarEntry × List Nat)
  | 0, _, acc, ws => some (acc, ws)
  | n + 1, idx, acc, bvIdx :: width :: rest =>
    match isU32 bvIdx && isU32 width with
    | true => parseVars n (idx + 1) (acc.insert idx ⟨bvIdx, width⟩) rest
    | false => none
  | _ + 1, _, _, _ => none

@[expose] def parseCwords :
    Nat → Nat → BinTree Nat → List Nat → Option (BinTree Nat × List Nat)
  | 0, _, acc, ws => some (acc, ws)
  | n + 1, idx, acc, cw :: rest =>
    match isU32 cw with
    | true => parseCwords n (idx + 1) (acc.insert idx cw) rest
    | false => none
  | _ + 1, _, _, [] => none

@[expose] def readConstNatAux (cwords : BinTree Nat) (base : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | k + 1, acc =>
    match cwords.get? (base + k) with
    | some w => readConstNatAux cwords base k (acc * u32Bound + w)
    | none => none

@[expose] def mkBvBin (nodes : BinTree ProgNode) (w a b : Nat) (bop : BVBinOp) :
    Option ProgNode :=
  match nodes.get? a, nodes.get? b with
  | some (.bv lw lhs), some (.bv rw rhs) =>
    if hl : lw = w then
      if hr : rw = w then
        some (.bv w (.bin (hl ▸ lhs) bop (hr ▸ rhs)))
      else none
    else none
  | _, _ => none

@[expose] def mkBvUn (nodes : BinTree ProgNode) (w a : Nat) (uop : BVUnOp) : Option ProgNode :=
  match nodes.get? a with
  | some (.bv ew e) =>
    if h : ew = w then some (.bv w (.un uop (h ▸ e))) else none
  | _ => none

@[expose] def mkPredBin (nodes : BinTree ProgNode) (w a b : Nat) (pred : BVBinPred) :
    Option ProgNode :=
  match Nat.beq w 1 with
  | true =>
    match nodes.get? a, nodes.get? b with
    | some (.bv lw lhs), some (.bv rw rhs) =>
      if h : rw = lw then some (.bool (.literal (.bin lhs pred (h ▸ rhs)))) else none
    | _, _ => none
  | false => none

@[expose] def mkGateNode (nodes : BinTree ProgNode) (w a b : Nat) (g : Gate) : Option ProgNode :=
  match Nat.beq w 1 with
  | true =>
    match nodes.get? a, nodes.get? b with
    | some (.bool lhs), some (.bool rhs) => some (.bool (.gate g lhs rhs))
    | _, _ => none
  | false => none

@[expose] def decodeNode (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (nodes : BinTree ProgNode) (op w a b c : Nat) : Option ProgNode :=
  match Nat.blt op 16 with
  | true =>
    match Nat.blt op 8 with
    | true =>
      match Nat.blt op 4 with
      | true =>
        match Nat.blt op 2 with
        | true =>
          match Nat.beq op 0 with
          | true =>
            match vars.get? a with
            | some ve =>
              match Nat.beq ve.width w with
              | true => some (.bv w (.var ve.bvIdx))
              | false => none
            | none => none
          | false =>
            let nw := (w + 31) / 32
            match readConstNatAux cwords a nw 0 with
            | some val => some (.bv w (.const (BitVec.ofNat w val)))
            | none => none
        | false =>
          match Nat.beq op 2 with
          | true =>
            match nodes.get? b with
            | some (.bv _ e) => some (.bv w (.extract a w e))
            | _ => none
          | false => mkBvBin nodes w a b .and
      | false =>
        match Nat.blt op 6 with
        | true =>
          match Nat.beq op 4 with
          | true => mkBvBin nodes w a b .or
          | false => mkBvBin nodes w a b .xor
        | false =>
          match Nat.beq op 6 with
          | true => mkBvBin nodes w a b .add
          | false => mkBvBin nodes w a b .mul
    | false =>
      match Nat.blt op 12 with
      | true =>
        match Nat.blt op 10 with
        | true =>
          match Nat.beq op 8 with
          | true => mkBvBin nodes w a b .udiv
          | false => mkBvBin nodes w a b .umod
        | false =>
          match Nat.beq op 10 with
          | true => mkBvUn nodes w a .not
          | false => mkBvUn nodes w a (.rotateLeft b)
      | false =>
        match Nat.blt op 14 with
        | true =>
          match Nat.beq op 12 with
          | true => mkBvUn nodes w a (.rotateRight b)
          | false => mkBvUn nodes w a (.arithShiftRightConst b)
        | false =>
          match Nat.beq op 14 with
          | true => mkBvUn nodes w a .reverse
          | false => mkBvUn nodes w a .clz
  | false =>
    match Nat.blt op 24 with
    | true =>
      match Nat.blt op 20 with
      | true =>
        match Nat.blt op 18 with
        | true =>
          match Nat.beq op 16 with
          | true => mkBvUn nodes w a .cpop
          | false =>
            match nodes.get? a, nodes.get? b with
            | some (.bv _ lhs), some (.bv _ rhs) =>
              if h : w = _ + _ then some (.bv w (.append lhs rhs h)) else none
            | _, _ => none
        | false =>
          match Nat.beq op 18 with
          | true =>
            match nodes.get? a with
            | some (.bv ew e) =>
              if h : w = ew * b then some (.bv w (.replicate b e h)) else none
            | _ => none
          | false =>
            match nodes.get? a, nodes.get? b with
            | some (.bv lw lhs), some (.bv _ rhs) =>
              if h : lw = w then some (.bv w (.shiftLeft (h ▸ lhs) rhs)) else none
            | _, _ => none
      | false =>
        match Nat.blt op 22 with
        | true =>
          match Nat.beq op 20 with
          | true =>
            match nodes.get? a, nodes.get? b with
            | some (.bv lw lhs), some (.bv _ rhs) =>
              if h : lw = w then some (.bv w (.shiftRight (h ▸ lhs) rhs)) else none
            | _, _ => none
          | false =>
            match nodes.get? a, nodes.get? b with
            | some (.bv lw lhs), some (.bv _ rhs) =>
              if h : lw = w then some (.bv w (.arithShiftRight (h ▸ lhs) rhs)) else none
            | _, _ => none
        | false =>
          match Nat.beq op 22 with
          | true => mkPredBin nodes w a b .eq
          | false => mkPredBin nodes w a b .ult
    | false =>
      match Nat.blt op 28 with
      | true =>
        match Nat.blt op 26 with
        | true =>
          match Nat.beq op 24 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match nodes.get? a with
              | some (.bv _ e) => some (.bool (.literal (.getLsbD e b)))
              | _ => none
            | false => none
          | false =>
            match Nat.beq w 1 && Nat.blt a 2 with
            | true => some (.bool (.const (Nat.beq a 1)))
            | false => none
        | false =>
          match Nat.beq op 26 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match nodes.get? a with
              | some (.bool x) => some (.bool (.not x))
              | _ => none
            | false => none
          | false => mkGateNode nodes w a b .and
      | false =>
        match Nat.blt op 32 with
        | true =>
          match Nat.blt op 30 with
          | true =>
            match Nat.beq op 28 with
            | true => mkGateNode nodes w a b .xor
            | false => mkGateNode nodes w a b .beq
          | false =>
            match Nat.beq op 30 with
            | true => mkGateNode nodes w a b .or
            | false =>
              match Nat.beq w 1 with
              | true =>
                match nodes.get? a, nodes.get? b, nodes.get? c with
                | some (.bool d), some (.bool l), some (.bool r) => some (.bool (.ite d l r))
                | _, _, _ => none
              | false => none
        | false => none

@[expose] def parseNodes (vars : BinTree VarEntry) (cwords : BinTree Nat) :
    Nat → Nat → BinTree ProgNode → List Nat → Option (BinTree ProgNode × List Nat)
  | 0, _, nodes, ws => some (nodes, ws)
  | n + 1, idx, nodes, op :: w :: a :: b :: c :: rest =>
    match isU32 op && isU32 w && isU32 a && isU32 b && isU32 c with
    | true =>
      match decodeNode vars cwords nodes op w a b c with
      | some node => parseNodes vars cwords n (idx + 1) (nodes.insert idx node) rest
      | none => none
    | false => none
  | _ + 1, _, _, _ => none

@[expose] def parseWords : List Nat → Option BVLogicalExpr
  | magic :: ver :: nVars :: nNodes :: nCwords :: root :: r0 :: r1 :: rest =>
    match isU32 magic && isU32 ver && isU32 nVars && isU32 nNodes &&
          isU32 nCwords && isU32 root && isU32 r0 && isU32 r1 &&
          Nat.beq magic bvpMagic && Nat.beq ver bvpVersion &&
          Nat.blt 0 nNodes && Nat.blt root nNodes with
    | true =>
      match parseVars nVars 0 .empty rest with
      | some (vars, rest1) =>
        match parseCwords nCwords 0 .empty rest1 with
        | some (cwords, rest2) =>
          match parseNodes vars cwords nNodes 0 .empty rest2 with
          | some (nodes, []) =>
            match nodes.get? root with
            | some (.bool e) => some e
            | _ => none
          | _ => none
        | none => none
      | none => none
    | false => none
  | _ => none

@[expose] def parse (bs : List UInt8) : Option BVLogicalExpr :=
  match bytesToWordsLE bs with
  | some ws => parseWords ws
  | none => none

end LeanQbe.T.Examples.Bitblast.Ref.BVProgInit

end
