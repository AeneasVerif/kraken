module

public import BvDecideQbe.Config
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.RefTheorems

/-!
# Kernel-Fast Packed-`Nat` `BVP1` Parser & Reflection Bridge (`BvDecideQbe.FastParse`)

Eliminates the `T1.5` `List Nat` `Expr` & `Nat.brecOn` thunk-accumulation bottleneck in
`Prover.mkUnsatProof`:
1. Represents an entire `M`-word `BVP1` bytecode stream as two raw `Nat` literals
   `(wordCount, packed)` (`2` `Expr.lit` AST nodes instead of `3 * M + 2` `List.cons` nodes).
2. Evaluates `parsePackedWords wordCount packed` in the Lean 4 kernel via `Nat.rec` / `Bool.rec`,
   `O(M log M)` binary bit-slicing (`Nat.land` / `Nat.shiftRight` / `Nat.sub`), and strict
   constructor forcing (`radixForce`) on `BVProg.BinTree` so thunks never accumulate across nodes.
3. Proves zero-axiom (`≤ std3`, `0 sorry`) refinement `parsePackedWords_sound` and
   `unsat_of_bv_solve_packed` directly against `BVProg.parse` and `BVProg.wordsToBytesLE`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Canonical Linear Unpacker & `O(M log M)` Array Packer -/

/-- Canonical little-endian 32-bit word stream of length `m` unpacked from `packed : Nat`. -/
@[expose] def unpackWordsLinear : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, p => (p % BVProg.u32Bound) :: unpackWordsLinear m (p / BVProg.u32Bound)

/-! ## 2. Strict-Spine `Nat.rec`/`Bool.rec` Kernel Parser (`parsePackedWords`) -/

/-- 32-bit unsigned bitmask (`2^32 - 1`). -/
@[expose] def u32Mask : Nat := 4294967295

/-- Local kernel-primitive `casesOn` for `BVProg.BinTree` via `RadixTree.rec`. -/
@[inline, expose] noncomputable def radixCasesOn {α β : Type} (t : BVProg.BinTree α)
    (onEmpty : β)
    (onNode : Option α → BVProg.BinTree α → BVProg.BinTree α →
      BVProg.BinTree α → BVProg.BinTree α → β) : β :=
  BVProgInit.RadixTree.rec (motive := fun _ => β) onEmpty
    (fun v c0 c1 c2 c3 _ _ _ _ => onNode v c0 c1 c2 c3) t

/-- Force `t : BVProg.BinTree α` to constructor WHNF before passing into continuation `k`. -/
@[expose] noncomputable def radixForce {α β : Type} (t : BVProg.BinTree α)
    (k : BVProg.BinTree α → β) : β :=
  radixCasesOn t (k .empty)
    (fun v c0 c1 c2 c3 => k (.node v c0 c1 c2 c3))

/-- `Nat.rec`/`Bool.rec` 4-way lookup avoiding `Nat.brecOn` and `HMod`/`HDiv` typeclasses. -/
@[expose] noncomputable def fastGetAux {α : Type} (fuel : Nat) :
    BVProg.BinTree α → Nat → Option α :=
  Nat.rec
    (fun t _ =>
      radixCasesOn t none (fun v _ _ _ _ => v))
    (fun _ ih t idx =>
      radixCasesOn t none
        (fun v c0 c1 c2 c3 =>
          Bool.rec
            (let r := Nat.land idx 3
             let q := Nat.shiftRight idx 2
             Bool.rec
               (Bool.rec (ih c3 q) (ih c2 q) (Nat.beq r 2))
               (Bool.rec (ih c1 q) (ih c0 q) (Nat.beq r 0))
               (Nat.blt r 2))
            v
            (Nat.beq idx 0)))
    fuel

@[expose] noncomputable def fastGet? {α : Type} (t : BVProg.BinTree α) (idx : Nat) : Option α :=
  fastGetAux 16 t idx

/-- Strict-spine `Nat.rec`/`Bool.rec` 4-way insertion forcing every modified child along path. -/
@[expose] noncomputable def fastInsertAux {α : Type} (fuel : Nat) :
    BVProg.BinTree α → Nat → α → BVProg.BinTree α :=
  Nat.rec
    (fun t _ x =>
      radixCasesOn t
        (.node (some x) .empty .empty .empty .empty)
        (fun _ c0 c1 c2 c3 => .node (some x) c0 c1 c2 c3))
    (fun _ ih t idx x =>
      radixCasesOn t
        (Bool.rec
          (let r := Nat.land idx 3
           let q := Nat.shiftRight idx 2
           radixForce (ih .empty q x) fun sub =>
             Bool.rec
               (Bool.rec
                 (.node none .empty .empty .empty sub)
                 (.node none .empty .empty sub .empty)
                 (Nat.beq r 2))
               (Bool.rec
                 (.node none .empty sub .empty .empty)
                 (.node none sub .empty .empty .empty)
                 (Nat.beq r 0))
               (Nat.blt r 2))
          (.node (some x) .empty .empty .empty .empty)
          (Nat.beq idx 0))
        (fun v c0 c1 c2 c3 =>
          Bool.rec
            (let r := Nat.land idx 3
             let q := Nat.shiftRight idx 2
             Bool.rec
               (Bool.rec
                 (radixForce (ih c3 q x) fun sub => .node v c0 c1 c2 sub)
                 (radixForce (ih c2 q x) fun sub => .node v c0 c1 sub c3)
                 (Nat.beq r 2))
               (Bool.rec
                 (radixForce (ih c1 q x) fun sub => .node v c0 sub c2 c3)
                 (radixForce (ih c0 q x) fun sub => .node v sub c1 c2 c3)
                 (Nat.beq r 0))
               (Nat.blt r 2))
            (.node (some x) c0 c1 c2 c3)
            (Nat.beq idx 0)))
    fuel

@[expose] noncomputable def fastInsert {α : Type} (t : BVProg.BinTree α) (idx : Nat) (x : α) :
    BVProg.BinTree α :=
  fastInsertAux 16 t idx x

@[expose] noncomputable def fastReadConstAux (cwords : BVProg.BinTree Nat) (base nw : Nat) :
    Nat → Option Nat :=
  Nat.rec
    (fun acc => some acc)
    (fun k ih acc =>
      match fastGet? cwords (Nat.add base k) with
      | some w => ih (Nat.add (Nat.mul acc BVProg.u32Bound) w)
      | none => none)
    nw

@[expose] noncomputable def fastMkBvBin (nodes : BVProg.BinTree BVProg.ProgNode) (w a b : Nat)
    (bop : BVBinOp) : Option BVProg.ProgNode :=
  match fastGet? nodes a, fastGet? nodes b with
  | some (.bv lw lhs), some (.bv rw rhs) =>
    if hl : lw = w then
      if hr : rw = w then
        some (.bv w (.bin (hl ▸ lhs) bop (hr ▸ rhs)))
      else none
    else none
  | _, _ => none

@[expose] noncomputable def fastMkBvUn (nodes : BVProg.BinTree BVProg.ProgNode) (w a : Nat)
    (uop : BVUnOp) : Option BVProg.ProgNode :=
  match fastGet? nodes a with
  | some (.bv ew e) =>
    if h : ew = w then some (.bv w (.un uop (h ▸ e))) else none
  | _ => none

@[expose] noncomputable def fastMkPredBin (nodes : BVProg.BinTree BVProg.ProgNode) (w a b : Nat)
    (pred : BVBinPred) : Option BVProg.ProgNode :=
  Bool.rec none
    (match fastGet? nodes a, fastGet? nodes b with
     | some (.bv lw lhs), some (.bv rw rhs) =>
       if h : rw = lw then some (.bool (.literal (.bin lhs pred (h ▸ rhs)))) else none
     | _, _ => none)
    (Nat.beq w 1)

@[expose] noncomputable def fastMkGateNode (nodes : BVProg.BinTree BVProg.ProgNode) (w a b : Nat)
    (g : Gate) : Option BVProg.ProgNode :=
  Bool.rec none
    (match fastGet? nodes a, fastGet? nodes b with
     | some (.bool lhs), some (.bool rhs) => some (.bool (.gate g lhs rhs))
     | _, _ => none)
    (Nat.beq w 1)

/-- Kernel-fast 32-opcode node decoder matching `BVProg.decodeNode` 1:1. -/
@[expose] noncomputable def fastDecodeNode (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (nodes : BVProg.BinTree BVProg.ProgNode)
    (op w a b c : Nat) : Option BVProg.ProgNode :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec none
          (Bool.rec
            (Bool.rec
              (Bool.rec none
                (match fastGet? nodes a, fastGet? nodes b, fastGet? nodes c with
                 | some (.bool d), some (.bool l), some (.bool r) => some (.bool (.ite d l r))
                 | _, _, _ => none)
                (Nat.beq w 1))
              (fastMkGateNode nodes w a b .or)
              (Nat.beq op 30))
            (Bool.rec
              (fastMkGateNode nodes w a b .beq)
              (fastMkGateNode nodes w a b .xor)
              (Nat.beq op 28))
            (Nat.blt op 30))
          (Nat.blt op 32))
        (Bool.rec
          (Bool.rec
            (fastMkGateNode nodes w a b .and)
            (Bool.rec none
              (match fastGet? nodes a with
               | some (.bool x) => some (.bool (.not x))
               | _ => none)
              (Nat.beq w 1))
            (Nat.beq op 26))
          (Bool.rec
            (Bool.rec none (some (.bool (.const (Nat.beq a 1))))
              (Nat.beq w 1 && Nat.blt a 2))
            (Bool.rec none
              (match fastGet? nodes a with
               | some (.bv _ e) => some (.bool (.literal (.getLsbD e b)))
               | _ => none)
              (Nat.beq w 1))
            (Nat.beq op 24))
          (Nat.blt op 26))
        (Nat.blt op 28))
      (Bool.rec
        (Bool.rec
          (Bool.rec
            (fastMkPredBin nodes w a b .ult)
            (fastMkPredBin nodes w a b .eq)
            (Nat.beq op 22))
          (Bool.rec
            (match fastGet? nodes a, fastGet? nodes b with
             | some (.bv lw lhs), some (.bv _ rhs) =>
               if h : lw = w then some (.bv w (.arithShiftRight (h ▸ lhs) rhs)) else none
             | _, _ => none)
            (match fastGet? nodes a, fastGet? nodes b with
             | some (.bv lw lhs), some (.bv _ rhs) =>
               if h : lw = w then some (.bv w (.shiftRight (h ▸ lhs) rhs)) else none
             | _, _ => none)
            (Nat.beq op 20))
          (Nat.blt op 22))
        (Bool.rec
          (Bool.rec
            (match fastGet? nodes a, fastGet? nodes b with
             | some (.bv lw lhs), some (.bv _ rhs) =>
               if h : lw = w then some (.bv w (.shiftLeft (h ▸ lhs) rhs)) else none
             | _, _ => none)
            (match fastGet? nodes a with
             | some (.bv ew e) =>
               if h : w = ew * b then some (.bv w (.replicate b e h)) else none
             | _ => none)
            (Nat.beq op 18))
          (Bool.rec
            (match fastGet? nodes a, fastGet? nodes b with
             | some (.bv _ lhs), some (.bv _ rhs) =>
               if h : w = _ + _ then some (.bv w (.append lhs rhs h)) else none
             | _, _ => none)
            (fastMkBvUn nodes w a .cpop)
            (Nat.beq op 16))
          (Nat.blt op 18))
        (Nat.blt op 20))
      (Nat.blt op 24))
    (Bool.rec
      (Bool.rec
        (Bool.rec
          (Bool.rec
            (fastMkBvUn nodes w a .clz)
            (fastMkBvUn nodes w a .reverse)
            (Nat.beq op 14))
          (Bool.rec
            (fastMkBvUn nodes w a (.arithShiftRightConst b))
            (fastMkBvUn nodes w a (.rotateRight b))
            (Nat.beq op 12))
          (Nat.blt op 14))
        (Bool.rec
          (Bool.rec
            (fastMkBvUn nodes w a (.rotateLeft b))
            (fastMkBvUn nodes w a .not)
            (Nat.beq op 10))
          (Bool.rec
            (fastMkBvBin nodes w a b .umod)
            (fastMkBvBin nodes w a b .udiv)
            (Nat.beq op 8))
          (Nat.blt op 10))
        (Nat.blt op 12))
      (Bool.rec
        (Bool.rec
          (Bool.rec
            (fastMkBvBin nodes w a b .mul)
            (fastMkBvBin nodes w a b .add)
            (Nat.beq op 6))
          (Bool.rec
            (fastMkBvBin nodes w a b .xor)
            (fastMkBvBin nodes w a b .or)
            (Nat.beq op 4))
          (Nat.blt op 6))
        (Bool.rec
          (Bool.rec
            (fastMkBvBin nodes w a b .and)
            (match fastGet? nodes b with
             | some (.bv _ e) => some (.bv w (.extract a w e))
             | _ => none)
            (Nat.beq op 2))
          (Bool.rec
            (let nw := (w + 31) / 32
             match fastReadConstAux cwords a nw 0 with
             | some val => some (.bv w (.const (BitVec.ofNat w val)))
             | none => none)
            (match fastGet? vars a with
             | some ve =>
               Bool.rec none (some (.bv w (.var ve.bvIdx))) (Nat.beq ve.width w)
             | none => none)
            (Nat.beq op 0))
          (Nat.blt op 2))
        (Nat.blt op 4))
      (Nat.blt op 8))
    (Nat.blt op 16)

@[expose] noncomputable def parseVarsLeafK (n : Nat) :
    Nat → BVProg.BinTree BVProg.VarEntry → Nat → BVProg.BinTree BVProg.VarEntry :=
  Nat.rec
    (fun _ acc _ => acc)
    (fun _ ih idx acc stream =>
      let bvIdx := Nat.land stream u32Mask
      let s1 := Nat.shiftRight stream 32
      let width := Nat.land s1 u32Mask
      radixForce (fastInsert acc idx ⟨bvIdx, width⟩) fun acc' =>
        ih (Nat.add idx 1) acc' (Nat.shiftRight s1 32))
    n

@[expose] noncomputable def parseVarsChunkK (fuel : Nat) :
    Nat → Nat → BVProg.BinTree BVProg.VarEntry → Nat → BVProg.BinTree BVProg.VarEntry :=
  Nat.rec
    (fun n idx acc stream => parseVarsLeafK n idx acc stream)
    (fun _ ih n idx acc stream =>
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let bitOff := Nat.mul 64 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         let acc1 := ih mid idx acc lo
         ih (Nat.sub n mid) (Nat.add idx mid) acc1 hi)
        (parseVarsLeafK n idx acc stream)
        (Nat.ble n 4))
    fuel

@[expose] noncomputable def parseCwLeafK (n : Nat) :
    Nat → BVProg.BinTree Nat → Nat → BVProg.BinTree Nat :=
  Nat.rec
    (fun _ acc _ => acc)
    (fun _ ih idx acc stream =>
      let cw := Nat.land stream u32Mask
      radixForce (fastInsert acc idx cw) fun acc' =>
        ih (Nat.add idx 1) acc' (Nat.shiftRight stream 32))
    n

@[expose] noncomputable def parseCwChunkK (fuel : Nat) :
    Nat → Nat → BVProg.BinTree Nat → Nat → BVProg.BinTree Nat :=
  Nat.rec
    (fun n idx acc stream => parseCwLeafK n idx acc stream)
    (fun _ ih n idx acc stream =>
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let bitOff := Nat.mul 32 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         let acc1 := ih mid idx acc lo
         ih (Nat.sub n mid) (Nat.add idx mid) acc1 hi)
        (parseCwLeafK n idx acc stream)
        (Nat.ble n 4))
    fuel

@[expose] noncomputable def parseNodesLeafK (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (n : Nat) :
    Nat → BVProg.BinTree BVProg.ProgNode → Nat → Option (BVProg.BinTree BVProg.ProgNode) :=
  Nat.rec
    (fun _ nodes _ => some nodes)
    (fun _ ih idx nodes stream =>
      let op := Nat.land stream u32Mask
      let s1 := Nat.shiftRight stream 32
      let w  := Nat.land s1 u32Mask
      let s2 := Nat.shiftRight s1 32
      let a  := Nat.land s2 u32Mask
      let s3 := Nat.shiftRight s2 32
      let b  := Nat.land s3 u32Mask
      let s4 := Nat.shiftRight s3 32
      let c  := Nat.land s4 u32Mask
      let rest := Nat.shiftRight s4 32
      match fastDecodeNode vars cwords nodes op w a b c with
      | none => none
      | some node =>
        radixForce (fastInsert nodes idx node) fun nodes' =>
          ih (Nat.add idx 1) nodes' rest)
    n

@[expose] noncomputable def parseNodesChunkK (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (fuel : Nat) :
    Nat → Nat → BVProg.BinTree BVProg.ProgNode → Nat → Option (BVProg.BinTree BVProg.ProgNode) :=
  Nat.rec
    (fun n idx nodes stream => parseNodesLeafK vars cwords n idx nodes stream)
    (fun _ ih n idx nodes stream =>
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let bitOff := Nat.mul 160 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         match ih mid idx nodes lo with
         | none => none
         | some nodes1 => ih (Nat.sub n mid) (Nat.add idx mid) nodes1 hi)
        (parseNodesLeafK vars cwords n idx nodes stream)
        (Nat.ble n 4))
    fuel

/-- Kernel-fast `BVP1` parser operating directly on `(wordCount, packed)` `Nat` literals. -/
@[expose] noncomputable def parsePackedWords (wordCount packed : Nat) : Option BVLogicalExpr :=
  let magic  := Nat.land packed u32Mask
  let p1     := Nat.shiftRight packed 32
  let ver    := Nat.land p1 u32Mask
  let p2     := Nat.shiftRight p1 32
  let nVars  := Nat.land p2 u32Mask
  let p3     := Nat.shiftRight p2 32
  let nNodes := Nat.land p3 u32Mask
  let p4     := Nat.shiftRight p3 32
  let nCw    := Nat.land p4 u32Mask
  let p5     := Nat.shiftRight p4 32
  let root   := Nat.land p5 u32Mask
  let expected := Nat.add 8 (Nat.add (Nat.mul 2 nVars) (Nat.add nCw (Nat.mul 5 nNodes)))
  Bool.rec none
    (let afterHdr := Nat.shiftRight packed 256
     let varsBits := Nat.mul 64 nVars
     let afterVars := Nat.shiftRight afterHdr varsBits
     let varsPacked := Nat.sub afterHdr (Nat.shiftLeft afterVars varsBits)
     let cwBits := Nat.mul 32 nCw
     let nodesPacked := Nat.shiftRight afterVars cwBits
     let cwPacked := Nat.sub afterVars (Nat.shiftLeft nodesPacked cwBits)
     let vars := parseVarsChunkK 20 nVars 0 .empty varsPacked
     let cwords := parseCwChunkK 20 nCw 0 .empty cwPacked
     match parseNodesChunkK vars cwords 20 nNodes 0 .empty nodesPacked with
     | none => none
     | some nodes =>
       match fastGet? nodes root with
       | some (.bool e) => some e
       | _ => none)
    (Bool.and (Nat.beq magic BVProg.bvpMagic)
      (Bool.and (Nat.beq ver BVProg.bvpVersion)
        (Bool.and (Nat.blt 0 nNodes)
          (Bool.and (Nat.blt root nNodes) (Nat.beq expected wordCount)))))

/-! ## 3. Zero-Axiom Soundness & Packer Round-Trip Proofs (`≤ std3`) -/

private theorem u32Bound_eq_pow : BVProg.u32Bound = 2 ^ 32 := rfl

private theorem u32Pow_eq (k : Nat) : BVProg.u32Bound ^ k = 2 ^ (32 * k) := by
  rw [u32Bound_eq_pow, ← Nat.pow_mul]

private theorem nat_shiftRight_eq_div_pow (x k : Nat) :
    Nat.shiftRight x k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

private theorem nat_shiftLeft_eq_mul_pow (x k : Nat) :
    Nat.shiftLeft x k = x * 2 ^ k :=
  Nat.shiftLeft_eq x k

private theorem nat_land_pow_sub_one (x k : Nat) :
    Nat.land x (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem land_u32Mask_eq_mod (x : Nat) : Nat.land x u32Mask = x % BVProg.u32Bound := by
  have hm : u32Mask = 2 ^ 32 - 1 := rfl
  rw [hm, nat_land_pow_sub_one, u32Bound_eq_pow]

private theorem shiftRight_32_eq_div (x : Nat) :
    Nat.shiftRight x 32 = x / BVProg.u32Bound := by
  rw [nat_shiftRight_eq_div_pow, u32Bound_eq_pow]

private theorem isU32_mod (x : Nat) : BVProg.isU32 (x % BVProg.u32Bound) = true := by
  unfold BVProg.isU32
  exact Nat.blt_eq.mpr (Nat.mod_lt x (by decide))

private theorem unpackWordsLinear_add_pow (m p q : Nat) :
    unpackWordsLinear m (p + BVProg.u32Bound ^ m * q) = unpackWordsLinear m p := by
  induction m generalizing p with
  | zero => rfl
  | succ k ih =>
    have hpow : BVProg.u32Bound ^ (k + 1) * q =
        BVProg.u32Bound * (BVProg.u32Bound ^ k * q) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    simp only [unpackWordsLinear, hpow]
    have hmod : (p + BVProg.u32Bound * (BVProg.u32Bound ^ k * q)) % BVProg.u32Bound =
        p % BVProg.u32Bound := Nat.add_mul_mod_self_left _ _ _
    have hdiv : (p + BVProg.u32Bound * (BVProg.u32Bound ^ k * q)) / BVProg.u32Bound =
        p / BVProg.u32Bound + BVProg.u32Bound ^ k * q :=
      Nat.add_mul_div_left _ _ (by decide)
    rw [hmod, hdiv, ih]

private theorem unpackWordsLinear_mod_pow (m p : Nat) :
    unpackWordsLinear m (p % (BVProg.u32Bound ^ m)) = unpackWordsLinear m p := by
  have hdm := (Nat.div_add_mod p (BVProg.u32Bound ^ m)).symm
  rw [Nat.add_comm] at hdm
  conv => rhs; rw [hdm]
  exact (unpackWordsLinear_add_pow m (p % (BVProg.u32Bound ^ m)) (p / (BVProg.u32Bound ^ m))).symm

private theorem unpackWordsLinear_add (a b p : Nat) :
    unpackWordsLinear (a + b) p =
      unpackWordsLinear a p ++ unpackWordsLinear b (p / BVProg.u32Bound ^ a) := by
  induction a generalizing p with
  | zero => simp [unpackWordsLinear]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [unpackWordsLinear, List.cons_append]
    rw [ih (p / BVProg.u32Bound), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem split_stream_eq (a b stream : Nat) :
    let bitOff := 32 * a
    let hi := Nat.shiftRight stream bitOff
    let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
    unpackWordsLinear (a + b) stream =
      unpackWordsLinear a lo ++ unpackWordsLinear b hi := by
  dsimp only
  have hhi : Nat.shiftRight stream (32 * a) = stream / BVProg.u32Bound ^ a := by
    rw [nat_shiftRight_eq_div_pow, u32Pow_eq]
  have hlo : Nat.sub stream (Nat.shiftLeft (Nat.shiftRight stream (32 * a)) (32 * a)) =
      stream % BVProg.u32Bound ^ a := by
    change stream - Nat.shiftLeft (Nat.shiftRight stream (32 * a)) (32 * a) = _
    rw [hhi, nat_shiftLeft_eq_mul_pow, ← u32Pow_eq]
    have hdm := Nat.div_add_mod stream (BVProg.u32Bound ^ a)
    exact Nat.sub_eq_of_eq_add (by rw [Nat.mul_comm, Nat.add_comm]; exact hdm.symm)
  rw [hlo, hhi, unpackWordsLinear_mod_pow, unpackWordsLinear_add]

private theorem packWordsRange_spec (ws : Array Nat)
    (hall : ∀ w ∈ ws.toList, w < BVProg.u32Bound) :
    ∀ (len off : Nat), off + len ≤ ws.size →
      packWordsRange ws off len < BVProg.u32Bound ^ len ∧
        unpackWordsLinear len (packWordsRange ws off len) =
          (ws.toList.drop off).take len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro off hle
    unfold packWordsRange
    by_cases h0 : len = 0
    · subst h0
      simp [unpackWordsLinear]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1
        simp only [↓reduceIte, Nat.pow_one]
        have hlt : off < ws.size := by omega
        have hget : ws.getD off 0 = ws[off] := by simp [Array.getD, hlt]
        have hmem : ws[off] ∈ ws.toList := Array.getElem_mem_toList hlt
        have hw : ws[off] < BVProg.u32Bound := hall ws[off] hmem
        have hltL : off < ws.toList.length := by rw [Array.length_toList]; exact hlt
        have hdrop : (ws.toList.drop off).take 1 = [ws[off]] := by
          rw [List.drop_eq_getElem_cons hltL]; simp
        rw [hget, hdrop]
        refine ⟨hw, ?_⟩
        simp [unpackWordsLinear, Nat.mod_eq_of_lt hw]
      · simp only [h1, ↓reduceIte]
        let mid := len / 2
        have hmidLt : mid < len := Nat.div_lt_self (by omega) (by decide)
        have hremLt : len - mid < len := by omega
        have ⟨hloLt, hloEq⟩ := ih mid hmidLt off (by omega)
        have ⟨hhiLt, hhiEq⟩ := ih (len - mid) hremLt (off + mid) (by omega)
        let lo := packWordsRange ws off mid
        let hi := packWordsRange ws (off + mid) (len - mid)
        have hsh : Nat.shiftLeft hi (32 * mid) = BVProg.u32Bound ^ mid * hi := by
          rw [nat_shiftLeft_eq_mul_pow, ← u32Pow_eq, Nat.mul_comm]
        change lo + Nat.shiftLeft hi (32 * mid) < BVProg.u32Bound ^ len ∧
          unpackWordsLinear len (lo + Nat.shiftLeft hi (32 * mid)) =
            (ws.toList.drop off).take len
        rw [hsh]
        have hlen : len = mid + (len - mid) := by omega
        have hcombLt : lo + BVProg.u32Bound ^ mid * hi < BVProg.u32Bound ^ len := by
          have hpow : BVProg.u32Bound ^ len =
              BVProg.u32Bound ^ mid * BVProg.u32Bound ^ (len - mid) := by
            conv => lhs; rw [hlen, Nat.pow_add]
          have hhiLe : hi + 1 ≤ BVProg.u32Bound ^ (len - mid) := hhiLt
          have hmulLe := Nat.mul_le_mul_left (BVProg.u32Bound ^ mid) hhiLe
          rw [Nat.mul_add, Nat.mul_one, ← hpow] at hmulLe
          omega
        refine ⟨hcombLt, ?_⟩
        have hunp : unpackWordsLinear len (lo + BVProg.u32Bound ^ mid * hi) =
            unpackWordsLinear (mid + (len - mid)) (lo + BVProg.u32Bound ^ mid * hi) :=
          congrArg (fun k => unpackWordsLinear k (lo + BVProg.u32Bound ^ mid * hi)) hlen
        rw [hunp, unpackWordsLinear_add, unpackWordsLinear_add_pow, hloEq]
        have hdiv : (lo + BVProg.u32Bound ^ mid * hi) / BVProg.u32Bound ^ mid = hi := by
          rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hloLt,
            Nat.zero_add]
        rw [hdiv, hhiEq]
        have htake : (ws.toList.drop off).take len =
            (ws.toList.drop off).take mid ++
              (ws.toList.drop (off + mid)).take (len - mid) := by
          calc (ws.toList.drop off).take len
              = (ws.toList.drop off).take (mid + (len - mid)) := by rw [← hlen]
            _ = (ws.toList.drop off).take mid ++
                  ((ws.toList.drop off).drop mid).take (len - mid) := List.take_add
            _ = (ws.toList.drop off).take mid ++
                  (ws.toList.drop (off + mid)).take (len - mid) := by
                rw [List.drop_drop, Nat.add_comm off mid]
        exact htake.symm

/-- Unpacking `packU32WordsArray ws` recovers `ws.toList` whenever all words are `< 2^32`. -/
theorem unpackWordsLinear_packU32WordsArray (ws : Array Nat)
    (hall : ∀ w ∈ ws.toList, w < BVProg.u32Bound) :
    unpackWordsLinear ws.size (packU32WordsArray ws) = ws.toList := by
  have ⟨_, heq⟩ := packWordsRange_spec ws hall ws.size 0 (by omega)
  have hlen : ws.toList.length = ws.size := Array.length_toList
  unfold packU32WordsArray
  rw [heq, List.drop_zero, ← hlen, List.take_length]

/-- `packU32WordsArray ws` is strictly bounded by `2 ^ (32 * ws.size)` when all words `< 2^32`. -/
theorem packU32WordsArray_lt (ws : Array Nat)
    (hall : ∀ w ∈ ws.toList, w < BVProg.u32Bound) :
    packU32WordsArray ws < 2 ^ (32 * ws.size) := by
  have ⟨hlt, _⟩ := packWordsRange_spec ws hall ws.size 0 (by omega)
  rwa [u32Pow_eq] at hlt

private theorem radixForce_eq {α β : Type} (t : BVProg.BinTree α)
    (k : BVProg.BinTree α → β) : radixForce t k = k t := by
  cases t <;> rfl

private theorem boolRec_eq_ite {α : Type} (f t : α) (b : Bool) :
    Bool.rec f t b = (match b with | true => t | false => f) := by
  cases b <;> rfl

private theorem fastGetAux_succ_node {α : Type} (f : Nat) (v : Option α)
    (c0 c1 c2 c3 : BVProg.BinTree α) (idx : Nat) :
    fastGetAux (f + 1) (.node v c0 c1 c2 c3) idx =
      Bool.rec
        (let r := Nat.land idx 3
         let q := Nat.shiftRight idx 2
         Bool.rec
           (Bool.rec (fastGetAux f c3 q) (fastGetAux f c2 q) (Nat.beq r 2))
           (Bool.rec (fastGetAux f c1 q) (fastGetAux f c0 q) (Nat.beq r 0))
           (Nat.blt r 2))
        v
        (Nat.beq idx 0) := rfl

private theorem fastGetAux_eq {α : Type} (fuel : Nat) (t : BVProg.BinTree α) (idx : Nat) :
    fastGetAux fuel t idx = BVProg.RadixTree.getAux fuel t idx := by
  induction fuel generalizing t idx with
  | zero => cases t <;> rfl
  | succ f ih =>
    cases t with
    | empty => rfl
    | node v c0 c1 c2 c3 =>
      rw [fastGetAux_succ_node]
      unfold BVProg.RadixTree.getAux
      cases Nat.beq idx 0
      · have hr : Nat.land idx 3 = idx % 4 := by
          change Nat.land idx (2 ^ 2 - 1) = idx % 4
          rw [nat_land_pow_sub_one]
        have hq : Nat.shiftRight idx 2 = idx / 4 := by
          rw [nat_shiftRight_eq_div_pow]
        simp only [hr, hq, boolRec_eq_ite, ih]
        rfl
      · rfl

private theorem fastGet?_eq {α : Type} (t : BVProg.BinTree α) (idx : Nat) :
    fastGet? t idx = t.get? idx :=
  fastGetAux_eq 16 t idx

private theorem fastInsertAux_succ_empty {α : Type} (f idx : Nat) (x : α) :
    fastInsertAux (f + 1) .empty idx x =
      Bool.rec
        (let r := Nat.land idx 3
         let q := Nat.shiftRight idx 2
         radixForce (fastInsertAux f .empty q x) fun sub =>
           Bool.rec
             (Bool.rec
               (.node none .empty .empty .empty sub)
               (.node none .empty .empty sub .empty)
               (Nat.beq r 2))
             (Bool.rec
               (.node none .empty sub .empty .empty)
               (.node none sub .empty .empty .empty)
               (Nat.beq r 0))
             (Nat.blt r 2))
        (.node (some x) .empty .empty .empty .empty)
        (Nat.beq idx 0) := rfl

private theorem fastInsertAux_succ_node {α : Type} (f : Nat) (v : Option α)
    (c0 c1 c2 c3 : BVProg.BinTree α) (idx : Nat) (x : α) :
    fastInsertAux (f + 1) (.node v c0 c1 c2 c3) idx x =
      Bool.rec
        (let r := Nat.land idx 3
         let q := Nat.shiftRight idx 2
         Bool.rec
           (Bool.rec
             (radixForce (fastInsertAux f c3 q x) fun sub => .node v c0 c1 c2 sub)
             (radixForce (fastInsertAux f c2 q x) fun sub => .node v c0 c1 sub c3)
             (Nat.beq r 2))
           (Bool.rec
             (radixForce (fastInsertAux f c1 q x) fun sub => .node v c0 sub c2 c3)
             (radixForce (fastInsertAux f c0 q x) fun sub => .node v sub c1 c2 c3)
             (Nat.beq r 0))
           (Nat.blt r 2))
        (.node (some x) c0 c1 c2 c3)
        (Nat.beq idx 0) := rfl

private theorem fastInsertAux_eq {α : Type} (fuel : Nat) (t : BVProg.BinTree α)
    (idx : Nat) (x : α) :
    fastInsertAux fuel t idx x = BVProg.RadixTree.insertAux fuel t idx x := by
  induction fuel generalizing t idx with
  | zero => cases t <;> rfl
  | succ f ih =>
    have hr : Nat.land idx 3 = idx % 4 := by
      change Nat.land idx (2 ^ 2 - 1) = idx % 4
      rw [nat_land_pow_sub_one]
    have hq : Nat.shiftRight idx 2 = idx / 4 := by
      rw [nat_shiftRight_eq_div_pow]
    cases t with
    | empty =>
      rw [fastInsertAux_succ_empty]
      unfold BVProg.RadixTree.insertAux
      cases Nat.beq idx 0
      · simp only [radixForce_eq, hr, hq, boolRec_eq_ite, ih]
        rfl
      · rfl
    | node v c0 c1 c2 c3 =>
      rw [fastInsertAux_succ_node]
      unfold BVProg.RadixTree.insertAux
      cases Nat.beq idx 0
      · simp only [radixForce_eq, hr, hq, boolRec_eq_ite, ih]
        rfl
      · rfl

private theorem fastInsert_eq {α : Type} (t : BVProg.BinTree α) (idx : Nat) (x : α) :
    fastInsert t idx x = t.insert idx x :=
  fastInsertAux_eq 16 t idx x

private theorem fastReadConstAux_eq (cwords : BVProg.BinTree Nat) (base nw acc : Nat) :
    fastReadConstAux cwords base nw acc = BVProg.readConstNatAux cwords base nw acc := by
  induction nw generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (match fastGet? cwords (base + k) with
      | some w => fastReadConstAux cwords base k (acc * BVProg.u32Bound + w)
      | none => none) = BVProg.readConstNatAux cwords base (k + 1) acc
    unfold BVProg.readConstNatAux
    rw [fastGet?_eq]
    cases cwords.get? (base + k) with
    | none => rfl
    | some w => exact ih (acc * BVProg.u32Bound + w)

private theorem fastDecodeNode_eq (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (nodes : BVProg.BinTree BVProg.ProgNode)
    (op w a b c : Nat) :
    fastDecodeNode vars cwords nodes op w a b c =
      BVProg.decodeNode vars cwords nodes op w a b c := by
  unfold fastDecodeNode BVProg.decodeNode
    fastMkBvBin BVProg.mkBvBin
    fastMkBvUn BVProg.mkBvUn
    fastMkPredBin BVProg.mkPredBin
    fastMkGateNode BVProg.mkGateNode
  simp only [boolRec_eq_ite, fastGet?_eq, fastReadConstAux_eq]
  rfl

private theorem parseVarsLeafK_spec (n idx : Nat) (acc : BVProg.BinTree BVProg.VarEntry)
    (stream : Nat) (rest : List Nat) :
    BVProg.parseVars n idx acc (unpackWordsLinear (2 * n) stream ++ rest) =
      some (parseVarsLeafK n idx acc stream, rest) := by
  induction n generalizing idx acc stream with
  | zero => rfl
  | succ k ih =>
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hmul]
    simp only [unpackWordsLinear, List.cons_append, BVProg.parseVars, isU32_mod, Bool.and_self]
    change BVProg.parseVars k (idx + 1) _
        (unpackWordsLinear (2 * k) ((stream / BVProg.u32Bound) / BVProg.u32Bound) ++ rest) =
      some (radixForce (fastInsert acc idx
        ⟨Nat.land stream u32Mask, Nat.land (Nat.shiftRight stream 32) u32Mask⟩)
        (fun acc' => parseVarsLeafK k (idx + 1) acc'
          (Nat.shiftRight (Nat.shiftRight stream 32) 32)), rest)
    rw [radixForce_eq, fastInsert_eq, land_u32Mask_eq_mod, shiftRight_32_eq_div,
      land_u32Mask_eq_mod, shiftRight_32_eq_div]
    exact ih (idx + 1) _ _

private theorem parseVarsChunkK_succ (f n idx : Nat) (acc : BVProg.BinTree BVProg.VarEntry)
    (stream : Nat) :
    parseVarsChunkK (f + 1) n idx acc stream =
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let bitOff := Nat.mul 64 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         let acc1 := parseVarsChunkK f mid idx acc lo
         parseVarsChunkK f (Nat.sub n mid) (Nat.add idx mid) acc1 hi)
        (parseVarsLeafK n idx acc stream)
        (Nat.ble n 4) := rfl

private theorem parseVars_add_seq (a b idx : Nat) (v0 v1 v2 : BVProg.BinTree BVProg.VarEntry)
    (xs ys rest : List Nat)
    (h1 : BVProg.parseVars a idx v0 (xs ++ (ys ++ rest)) = some (v1, ys ++ rest))
    (h2 : BVProg.parseVars b (idx + a) v1 (ys ++ rest) = some (v2, rest)) :
    BVProg.parseVars (a + b) idx v0 (xs ++ (ys ++ rest)) = some (v2, rest) := by
  induction a generalizing idx v0 xs with
  | zero =>
    simp only [BVProg.parseVars, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, hxs⟩
    have hxsNil : xs = [] := by
      have hlen := congrArg List.length hxs
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hxsNil
    simpa [Nat.zero_add] using h2
  | succ k ih =>
    rcases xs with _ | ⟨x0, _ | ⟨x1, xsRest⟩⟩
    · have hlen := len_le h1
      simp only [List.nil_append, List.length_append] at hlen
      omega
    · have hlen := len_le h1
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append] at hlen
      omega
    · rw [Nat.succ_add]
      simp only [List.cons_append, BVProg.parseVars] at h1 ⊢
      split at h1
      · rw [show idx + (k + 1) = (idx + 1) + k by omega] at h2
        exact ih (idx + 1) _ xsRest h1 h2
      · cases h1
where
  len_le {m idx : Nat} {u0 u1 : BVProg.BinTree BVProg.VarEntry} {ws rem : List Nat}
      (hp : BVProg.parseVars m idx u0 ws = some (u1, rem)) :
      rem.length + 2 * m ≤ ws.length := by
    induction m generalizing idx u0 ws with
    | zero =>
      simp only [BVProg.parseVars, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl⟩
      omega
    | succ k ihM =>
      rcases ws with _ | ⟨x0, _ | ⟨x1, wsRest⟩⟩
      · simp [BVProg.parseVars] at hp
      · simp [BVProg.parseVars] at hp
      · simp only [BVProg.parseVars] at hp
        split at hp
        · have hsub := ihM hp
          simp only [List.length_cons]
          omega
        · cases hp

private theorem parseVarsChunkK_spec (fuel n idx : Nat) (acc : BVProg.BinTree BVProg.VarEntry)
    (stream : Nat) (rest : List Nat) :
    BVProg.parseVars n idx acc (unpackWordsLinear (2 * n) stream ++ rest) =
      some (parseVarsChunkK fuel n idx acc stream, rest) := by
  induction fuel generalizing n idx acc stream rest with
  | zero => exact parseVarsLeafK_spec n idx acc stream rest
  | succ f ih =>
    rw [parseVarsChunkK_succ]
    cases Nat.ble n 4
    · dsimp only
      let mid := Nat.shiftRight n 1
      let bitOff := Nat.mul 64 mid
      let hi := Nat.shiftRight stream bitOff
      let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
      have hmid : mid = n / 2 := by
        change Nat.shiftRight n 1 = n / 2
        rw [nat_shiftRight_eq_div_pow]
      have hn1 : n = mid + (n - mid) := by omega
      have hn : 2 * n = 2 * mid + 2 * (n - mid) := by omega
      have hbit : bitOff = 32 * (2 * mid) := by change 64 * mid = 32 * (2 * mid); omega
      have hsplit := split_stream_eq (2 * mid) (2 * (n - mid)) stream
      dsimp only at hsplit
      rw [← hbit, ← hn] at hsplit
      have hsub : Nat.sub n mid = n - mid := rfl
      have hadd : Nat.add idx mid = idx + mid := rfl
      rw [hsplit, List.append_assoc, hsub, hadd]
      have ih1 := ih mid idx acc lo (unpackWordsLinear (2 * (n - mid)) hi ++ rest)
      have ih2 := ih (n - mid) (idx + mid) (parseVarsChunkK f mid idx acc lo) hi rest
      have hcomb := parseVars_add_seq mid (n - mid) idx acc _ _ _ _ rest ih1 ih2
      rwa [← hn1] at hcomb
    · exact parseVarsLeafK_spec n idx acc stream rest

private theorem parseCwLeafK_spec (n idx : Nat) (acc : BVProg.BinTree Nat)
    (stream : Nat) (rest : List Nat) :
    BVProg.parseCwords n idx acc (unpackWordsLinear n stream ++ rest) =
      some (parseCwLeafK n idx acc stream, rest) := by
  induction n generalizing idx acc stream with
  | zero => rfl
  | succ k ih =>
    simp only [unpackWordsLinear, List.cons_append, BVProg.parseCwords, isU32_mod]
    change BVProg.parseCwords k (idx + 1) _
        (unpackWordsLinear k (stream / BVProg.u32Bound) ++ rest) =
      some (radixForce (fastInsert acc idx (Nat.land stream u32Mask))
        (fun acc' => parseCwLeafK k (idx + 1) acc' (Nat.shiftRight stream 32)), rest)
    rw [radixForce_eq, fastInsert_eq, land_u32Mask_eq_mod, shiftRight_32_eq_div]
    exact ih (idx + 1) _ _

private theorem parseCwChunkK_succ (f n idx : Nat) (acc : BVProg.BinTree Nat) (stream : Nat) :
    parseCwChunkK (f + 1) n idx acc stream =
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let bitOff := Nat.mul 32 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         let acc1 := parseCwChunkK f mid idx acc lo
         parseCwChunkK f (Nat.sub n mid) (Nat.add idx mid) acc1 hi)
        (parseCwLeafK n idx acc stream)
        (Nat.ble n 4) := rfl

private theorem parseCw_add_seq (a b idx : Nat) (c0 c1 c2 : BVProg.BinTree Nat)
    (xs ys rest : List Nat)
    (h1 : BVProg.parseCwords a idx c0 (xs ++ (ys ++ rest)) = some (c1, ys ++ rest))
    (h2 : BVProg.parseCwords b (idx + a) c1 (ys ++ rest) = some (c2, rest)) :
    BVProg.parseCwords (a + b) idx c0 (xs ++ (ys ++ rest)) = some (c2, rest) := by
  induction a generalizing idx c0 xs with
  | zero =>
    simp only [BVProg.parseCwords, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, hxs⟩
    have hxsNil : xs = [] := by
      have hlen := congrArg List.length hxs
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hxsNil
    simpa [Nat.zero_add] using h2
  | succ k ih =>
    rcases xs with _ | ⟨x0, xsRest⟩
    · have hlen := len_le h1
      simp only [List.nil_append, List.length_append] at hlen
      omega
    · rw [Nat.succ_add]
      simp only [List.cons_append, BVProg.parseCwords] at h1 ⊢
      split at h1
      · rw [show idx + (k + 1) = (idx + 1) + k by omega] at h2
        exact ih (idx + 1) _ xsRest h1 h2
      · cases h1
where
  len_le {m idx : Nat} {u0 u1 : BVProg.BinTree Nat} {ws rem : List Nat}
      (hp : BVProg.parseCwords m idx u0 ws = some (u1, rem)) :
      rem.length + m ≤ ws.length := by
    induction m generalizing idx u0 ws with
    | zero =>
      simp only [BVProg.parseCwords, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl⟩
      omega
    | succ k ihM =>
      rcases ws with _ | ⟨_, wsRest⟩
      · simp [BVProg.parseCwords] at hp
      · rw [BVProg.parseCwords] at hp
        split at hp
        · have hsub := ihM hp
          simp only [List.length_cons]
          omega
        · cases hp

private theorem parseCwChunkK_spec (fuel n idx : Nat) (acc : BVProg.BinTree Nat)
    (stream : Nat) (rest : List Nat) :
    BVProg.parseCwords n idx acc (unpackWordsLinear n stream ++ rest) =
      some (parseCwChunkK fuel n idx acc stream, rest) := by
  induction fuel generalizing n idx acc stream rest with
  | zero => exact parseCwLeafK_spec n idx acc stream rest
  | succ f ih =>
    rw [parseCwChunkK_succ]
    cases Nat.ble n 4
    · dsimp only
      let mid := Nat.shiftRight n 1
      let bitOff := Nat.mul 32 mid
      let hi := Nat.shiftRight stream bitOff
      let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
      have hmid : mid = n / 2 := by
        change Nat.shiftRight n 1 = n / 2
        rw [nat_shiftRight_eq_div_pow]
      have hn : n = mid + (n - mid) := by omega
      have hbit : bitOff = 32 * mid := rfl
      have hsplit := split_stream_eq mid (n - mid) stream
      dsimp only at hsplit
      rw [← hbit, ← hn] at hsplit
      have hsub : Nat.sub n mid = n - mid := rfl
      have hadd : Nat.add idx mid = idx + mid := rfl
      rw [hsplit, List.append_assoc, hsub, hadd]
      have ih1 := ih mid idx acc lo (unpackWordsLinear (n - mid) hi ++ rest)
      have ih2 := ih (n - mid) (idx + mid) (parseCwChunkK f mid idx acc lo) hi rest
      have hcomb := parseCw_add_seq mid (n - mid) idx acc _ _ _ _ rest ih1 ih2
      rwa [← hn] at hcomb
    · exact parseCwLeafK_spec n idx acc stream rest

private theorem parseNodesLeafK_spec (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (n idx : Nat)
    (nodes nodes' : BVProg.BinTree BVProg.ProgNode) (stream : Nat) (rest : List Nat)
    (h : parseNodesLeafK vars cwords n idx nodes stream = some nodes') :
    BVProg.parseNodes vars cwords n idx nodes (unpackWordsLinear (5 * n) stream ++ rest) =
      some (nodes', rest) := by
  induction n generalizing idx nodes stream with
  | zero =>
    change some nodes = some nodes' at h
    cases h
    rfl
  | succ k ih =>
    have hmul : 5 * (k + 1) = ((((5 * k + 1) + 1) + 1) + 1) + 1 := by omega
    rw [hmul]
    simp only [unpackWordsLinear, List.cons_append, BVProg.parseNodes, isU32_mod, Bool.and_self]
    let s1 := stream / BVProg.u32Bound
    let s2 := s1 / BVProg.u32Bound
    let s3 := s2 / BVProg.u32Bound
    let s4 := s3 / BVProg.u32Bound
    let s5 := s4 / BVProg.u32Bound
    change (match fastDecodeNode vars cwords nodes
          (Nat.land stream u32Mask) (Nat.land (Nat.shiftRight stream 32) u32Mask)
          (Nat.land (Nat.shiftRight (Nat.shiftRight stream 32) 32) u32Mask)
          (Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight stream 32) 32) 32) u32Mask)
          (Nat.land (Nat.shiftRight (Nat.shiftRight
            (Nat.shiftRight (Nat.shiftRight stream 32) 32) 32) 32) u32Mask) with
        | none => none
        | some node =>
          radixForce (fastInsert nodes idx node) fun n' =>
            parseNodesLeafK vars cwords k (idx + 1) n'
              (Nat.shiftRight (Nat.shiftRight
                (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight stream 32) 32) 32) 32) 32)) =
      some nodes' at h
    simp only [land_u32Mask_eq_mod, shiftRight_32_eq_div, fastDecodeNode_eq,
      radixForce_eq, fastInsert_eq] at h
    cases hdec : BVProg.decodeNode vars cwords nodes (stream % BVProg.u32Bound)
        (s1 % BVProg.u32Bound) (s2 % BVProg.u32Bound) (s3 % BVProg.u32Bound)
        (s4 % BVProg.u32Bound) with
    | none =>
      change _ = _ at h
      rw [hdec] at h
      cases h
    | some node =>
      change _ = _ at h
      rw [hdec] at h
      dsimp only at h
      exact ih (idx + 1) (nodes.insert idx node) s5 h

private theorem parseNodesChunkK_succ (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (f n idx : Nat) (nodes : BVProg.BinTree BVProg.ProgNode)
    (stream : Nat) :
    parseNodesChunkK vars cwords (f + 1) n idx nodes stream =
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let bitOff := Nat.mul 160 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         match parseNodesChunkK vars cwords f mid idx nodes lo with
         | none => none
         | some nodes1 =>
           parseNodesChunkK vars cwords f (Nat.sub n mid) (Nat.add idx mid) nodes1 hi)
        (parseNodesLeafK vars cwords n idx nodes stream)
        (Nat.ble n 4) := rfl

private theorem parseNodesChunkK_spec (vars : BVProg.BinTree BVProg.VarEntry)
    (cwords : BVProg.BinTree Nat) (fuel n idx : Nat)
    (nodes nodes' : BVProg.BinTree BVProg.ProgNode) (stream : Nat) (rest : List Nat)
    (h : parseNodesChunkK vars cwords fuel n idx nodes stream = some nodes') :
    BVProg.parseNodes vars cwords n idx nodes (unpackWordsLinear (5 * n) stream ++ rest) =
      some (nodes', rest) := by
  induction fuel generalizing n idx nodes nodes' stream rest with
  | zero => exact parseNodesLeafK_spec vars cwords n idx nodes nodes' stream rest h
  | succ f ih =>
    rw [parseNodesChunkK_succ] at h
    cases hble : Nat.ble n 4
    · rw [hble] at h
      dsimp only at h
      let mid := Nat.shiftRight n 1
      let bitOff := Nat.mul 160 mid
      let hi := Nat.shiftRight stream bitOff
      let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
      have hmid : mid = n / 2 := by
        change Nat.shiftRight n 1 = n / 2
        rw [nat_shiftRight_eq_div_pow]
      have hn1 : n = mid + (n - mid) := by omega
      have hn : 5 * n = 5 * mid + 5 * (n - mid) := by omega
      have hbit : bitOff = 32 * (5 * mid) := by change 160 * mid = 32 * (5 * mid); omega
      have hsplit := split_stream_eq (5 * mid) (5 * (n - mid)) stream
      dsimp only at hsplit
      rw [← hbit, ← hn] at hsplit
      cases h1 : parseNodesChunkK vars cwords f mid idx nodes lo with
      | none => rw [h1] at h; cases h
      | some nodes1 =>
        rw [h1] at h
        dsimp only at h
        have hsub : Nat.sub n mid = n - mid := rfl
        have hadd : Nat.add idx mid = idx + mid := rfl
        rw [hsub, hadd] at h
        rw [hsplit, List.append_assoc]
        have ih1 := ih mid idx nodes nodes1 lo (unpackWordsLinear (5 * (n - mid)) hi ++ rest) h1
        have ih2 := ih (n - mid) (idx + mid) nodes1 nodes' hi rest h
        have hcomb := parseNodes_append vars cwords mid (n - mid) idx nodes nodes1 nodes' _ _ rest
          ih1 ih2
        rwa [← hn1] at hcomb
    · rw [hble] at h
      exact parseNodesLeafK_spec vars cwords n idx nodes nodes' stream rest h
where
  parseNodes_append (vars : BVProg.BinTree BVProg.VarEntry) (cwords : BVProg.BinTree Nat)
      (a b idx : Nat) (n0 n1 n2 : BVProg.BinTree BVProg.ProgNode)
      (xs ys rest : List Nat)
      (h1 : BVProg.parseNodes vars cwords a idx n0 (xs ++ (ys ++ rest)) = some (n1, ys ++ rest))
      (h2 : BVProg.parseNodes vars cwords b (idx + a) n1 (ys ++ rest) = some (n2, rest)) :
      BVProg.parseNodes vars cwords (a + b) idx n0 (xs ++ (ys ++ rest)) = some (n2, rest) := by
    induction a generalizing idx n0 xs with
    | zero =>
      simp only [BVProg.parseNodes, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, hxs⟩
      have hxsNil : xs = [] := by
        have hlen := congrArg List.length hxs
        simp only [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hxsNil
      simpa [Nat.zero_add] using h2
    | succ k ihA =>
      rcases xs with _ | ⟨op, _ | ⟨w, _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, xsRest⟩⟩⟩⟩⟩
      · have hlen := parseNodes_len_le h1
        simp only [List.nil_append, List.length_append] at hlen
        omega
      · have hlen := parseNodes_len_le h1
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append] at hlen
        omega
      · have hlen := parseNodes_len_le h1
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append] at hlen
        omega
      · have hlen := parseNodes_len_le h1
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append] at hlen
        omega
      · have hlen := parseNodes_len_le h1
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append] at hlen
        omega
      · rw [Nat.succ_add]
        simp only [List.cons_append, BVProg.parseNodes] at h1 ⊢
        split at h1
        · split at h1
          · rw [show idx + (k + 1) = (idx + 1) + k by omega] at h2
            exact ihA (idx + 1) _ xsRest h1 h2
          · cases h1
        · cases h1
  parseNodes_len_le {vars : BVProg.BinTree BVProg.VarEntry} {cwords : BVProg.BinTree Nat}
      {m idx : Nat} {n0 n1 : BVProg.BinTree BVProg.ProgNode} {ws rem : List Nat}
      (hp : BVProg.parseNodes vars cwords m idx n0 ws = some (n1, rem)) :
      rem.length + 5 * m ≤ ws.length := by
    induction m generalizing idx n0 ws with
    | zero =>
      simp only [BVProg.parseNodes, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl⟩
      omega
    | succ k ihM =>
      rcases ws with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, wsRest⟩⟩⟩⟩⟩
      · simp [BVProg.parseNodes] at hp
      · simp [BVProg.parseNodes] at hp
      · simp [BVProg.parseNodes] at hp
      · simp [BVProg.parseNodes] at hp
      · simp [BVProg.parseNodes] at hp
      · simp only [BVProg.parseNodes] at hp
        split at hp
        · split at hp
          · have hsub := ihM hp
            simp only [List.length_cons]
            omega
          · cases hp
        · cases hp

/-- `parsePackedWords` refines `BVProg.parseWords (unpackWordsLinear wordCount packed)`. -/
theorem parsePackedWords_eq_parseWords {wordCount packed : Nat} {e : BVLogicalExpr}
    (h : parsePackedWords wordCount packed = some e) :
    BVProg.parseWords (unpackWordsLinear wordCount packed) = some e := by
  unfold parsePackedWords at h
  rw [boolRec_eq_ite] at h
  split at h
  · rename_i hhdr
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hhdr
    rcases hhdr with ⟨hmagic, hver, hnPos, hrootLt, hwc⟩
    subst hwc
    let afterHdr := Nat.shiftRight packed 256
    let nVars := Nat.land (Nat.shiftRight (Nat.shiftRight packed 32) 32) u32Mask
    let nNodes := Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight packed 32) 32) 32)
      u32Mask
    let nCw := Nat.land (Nat.shiftRight
      (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight packed 32) 32) 32) 32) u32Mask
    let root := Nat.land (Nat.shiftRight (Nat.shiftRight
      (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight packed 32) 32) 32) 32) 32) u32Mask
    have hsplit0 := split_stream_eq 8 (2 * nVars + (nCw + 5 * nNodes)) packed
    dsimp only at hsplit0
    have h256 : 32 * 8 = 256 := rfl
    rw [h256] at hsplit0
    have hsplit1 := split_stream_eq (2 * nVars) (nCw + 5 * nNodes) afterHdr
    dsimp only at hsplit1
    have hvBits : 32 * (2 * nVars) = Nat.mul 64 nVars := by
      change 32 * (2 * nVars) = 64 * nVars; omega
    rw [hvBits] at hsplit1
    let afterVars := Nat.shiftRight afterHdr (Nat.mul 64 nVars)
    let varsPacked := Nat.sub afterHdr (Nat.shiftLeft afterVars (Nat.mul 64 nVars))
    have hsplit2 := split_stream_eq nCw (5 * nNodes) afterVars
    dsimp only at hsplit2
    have hcwBits : 32 * nCw = Nat.mul 32 nCw := rfl
    rw [hcwBits] at hsplit2
    let nodesPacked := Nat.shiftRight afterVars (Nat.mul 32 nCw)
    let cwPacked := Nat.sub afterVars (Nat.shiftLeft nodesPacked (Nat.mul 32 nCw))
    have htot : Nat.add 8 (Nat.add (Nat.mul 2 nVars) (Nat.add nCw (Nat.mul 5 nNodes))) =
        8 + (2 * nVars + (nCw + 5 * nNodes)) := by
      change 8 + (2 * nVars + (nCw + 5 * nNodes)) = _; rfl
    rw [htot, hsplit0, hsplit1, hsplit2]
    have hhdr8 : ∀ x : Nat, unpackWordsLinear 8 x =
        [x % BVProg.u32Bound,
         (x / BVProg.u32Bound) % BVProg.u32Bound,
         ((x / BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound,
         (((x / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound,
         ((((x / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) %
           BVProg.u32Bound,
         (((((x / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) /
           BVProg.u32Bound) % BVProg.u32Bound,
         ((((((x / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) /
           BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound,
         (((((((x / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) /
           BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound] :=
      fun _ => rfl
    have hmod8 : unpackWordsLinear 8
        (Nat.sub packed (Nat.shiftLeft (Nat.shiftRight packed 256) 256)) =
        unpackWordsLinear 8 packed := by
      have hlo8 : Nat.sub packed (Nat.shiftLeft (Nat.shiftRight packed 256) 256) =
          packed % BVProg.u32Bound ^ 8 := by
        change packed - Nat.shiftLeft (Nat.shiftRight packed 256) 256 = packed % (2 ^ 256)
        rw [nat_shiftRight_eq_div_pow, nat_shiftLeft_eq_mul_pow]
        have hdm := Nat.div_add_mod packed (2 ^ 256)
        exact Nat.sub_eq_of_eq_add (by rw [Nat.mul_comm, Nat.add_comm]; exact hdm.symm)
      rw [hlo8, unpackWordsLinear_mod_pow]
    rw [hmod8, hhdr8 packed]
    simp only [List.cons_append, List.nil_append, BVProg.parseWords, isU32_mod, Bool.true_and]
    simp only [land_u32Mask_eq_mod, shiftRight_32_eq_div] at hmagic hver hnPos hrootLt
    have hvarsDef : nVars = ((packed / BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound := by
      change Nat.land (Nat.shiftRight (Nat.shiftRight packed 32) 32) u32Mask = _
      simp only [land_u32Mask_eq_mod, shiftRight_32_eq_div]
    have hnodesDef : nNodes =
        (((packed / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound := by
      change Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight packed 32) 32) 32) u32Mask = _
      simp only [land_u32Mask_eq_mod, shiftRight_32_eq_div]
    have hcwDef : nCw = ((((packed / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) /
        BVProg.u32Bound) % BVProg.u32Bound := by
      change Nat.land (Nat.shiftRight (Nat.shiftRight
        (Nat.shiftRight (Nat.shiftRight packed 32) 32) 32) 32) u32Mask = _
      simp only [land_u32Mask_eq_mod, shiftRight_32_eq_div]
    have hrootDef : root = (((((packed / BVProg.u32Bound) / BVProg.u32Bound) / BVProg.u32Bound) /
        BVProg.u32Bound) / BVProg.u32Bound) % BVProg.u32Bound := by
      change Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight
        (Nat.shiftRight (Nat.shiftRight packed 32) 32) 32) 32) 32) u32Mask = _
      simp only [land_u32Mask_eq_mod, shiftRight_32_eq_div]
    rw [← hvarsDef, ← hnodesDef, ← hcwDef, ← hrootDef]
    have hcond : (Nat.beq (packed % BVProg.u32Bound) BVProg.bvpMagic &&
        Nat.beq ((packed / BVProg.u32Bound) % BVProg.u32Bound) BVProg.bvpVersion &&
        Nat.blt 0 nNodes && Nat.blt root nNodes) = true := by
      simp [Nat.blt_eq, hnodesDef, hrootDef, hmagic, hver, hnPos, hrootLt]
    rw [hcond]
    dsimp only
    rw [parseVarsChunkK_spec 20 nVars 0 .empty varsPacked _]
    dsimp only
    rw [parseCwChunkK_spec 20 nCw 0 .empty cwPacked _]
    dsimp only
    let vars := parseVarsChunkK 20 nVars 0 .empty varsPacked
    let cwords := parseCwChunkK 20 nCw 0 .empty cwPacked
    dsimp only at h
    cases hnds : parseNodesChunkK vars cwords 20 nNodes 0 .empty nodesPacked with
    | none => rw [hnds] at h; cases h
    | some nodes =>
      rw [hnds] at h
      dsimp only at h
      have hndsSpec :=
        parseNodesChunkK_spec vars cwords 20 nNodes 0 .empty nodes nodesPacked [] hnds
      rw [List.append_nil] at hndsSpec
      rw [hndsSpec]
      dsimp only
      rwa [fastGet?_eq] at h
  · cases h

/-- Zero-axiom byte-level soundness: `parsePackedWords wordCount packed = some e` implies
`BVProg.parse (BVProg.wordsToBytesLE (unpackWordsLinear wordCount packed)) = some e`. -/
theorem parsePackedWords_sound {wordCount packed : Nat} {e : BVLogicalExpr}
    (h : parsePackedWords wordCount packed = some e) :
    BVProg.parse (BVProg.wordsToBytesLE (unpackWordsLinear wordCount packed)) = some e :=
  BVProg.parse_wordsToBytesLE (parsePackedWords_eq_parseWords h)

/-- Top-level zero-axiom reflection bridge closing `e.Unsat` from a packed `(wordCount, packed)`
`bv_solve_bytes` witness (`≤ std3`). -/
theorem unsat_of_bv_solve_packed (wordCount packed : Nat) (e : BVLogicalExpr)
    (hsolve : ∃ e',
      BVProg.parse (BVProg.wordsToBytesLE (unpackWordsLinear wordCount packed)) = some e' ∧
      e'.Unsat)
    (hparse : parsePackedWords wordCount packed = some e) :
    e.Unsat :=
  BVProg.unsat_of_bv_solve_words (unpackWordsLinear wordCount packed) e hsolve
    (parsePackedWords_eq_parseWords hparse)

end BvDecideQbe
