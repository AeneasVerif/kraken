/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import Std.Tactic.BVDecide.Reflect
public import LeanQbe.T.Examples.Arisca.WasmFull.Proof
public import LeanQbeTest.T.WasmAriscaBVBlast
import Init.Data.BitVec.Bitblast
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# Verified `BVExpr` -> `Bitblast.Ref.Aig` Bitblaster & `O(A)` AIGER Encoder (`WasmAriscaBVCore`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken` imports, `<= std3`, `0` `sorry`, `0` `native_decide`)
verified bitblaster for full `Std.Tactic.BVDecide.BVExpr`, algebraic `dagSizeBound`,
`O(A)` pre-sized `ByteArray` AIGER serializer, and `arisca_wasm_sound_bv_dag_fast`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaBVCore

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbeTest.T.WasmAriscaBVBlast

public section

/-! ## 1. `BVDagProg` AST, Evaluation & Well-Formedness -/

/-- Closed DAG program over `Std.Tactic.BVDecide.BVExpr`. -/
structure BVDagProg where
  varWidths : List Nat
  steps : List (Σ w, BVExpr w)
  width : Nat
  lhs : BVExpr width
  rhs : BVExpr width

/-- Variable valuation reading `w` consecutive 1-based AIG atoms starting at `base`. -/
@[expose] def evalVar (σ : Nat → Bool) (base w : Nat) : BitVec w :=
  (BitVec.ofBoolListLE ((List.range w).map fun i => σ (base + i))).cast (by simp)

/-- Auxiliary helper for mixed-width variable valuation `envBits`. -/
@[expose] def envBitsAux : List (Σ w, BitVec w) → Nat → Bool
  | [], _ => false
  | ⟨w, v⟩ :: rest, k => if k < w then v.getLsbD k else envBitsAux rest (k - w)

/-- Heterogeneous atom valuation packing mixed-width `BitVec` variables sequentially at `1..`. -/
@[expose] def envBits (xs : List (Σ w, BitVec w)) : Nat → Bool
  | 0 => false
  | n + 1 => envBitsAux xs n

/-- Reconstruct mixed-width `BitVec` inputs from AIG valuation `σ` and width list. -/
@[expose] def mkVarVals (σ : Nat → Bool) : Nat → List Nat → List (Σ w, BitVec w)
  | _, [] => []
  | base, w :: ws => ⟨w, evalVar σ base w⟩ :: mkVarVals σ (base + w) ws

/-- Look up primary input (`idx < xs.length`) or DAG step (`idx = xs.length + s`). -/
@[expose] def lookupBVVar (xs env : List (Σ w, BitVec w)) (idx w : Nat) : BitVec w :=
  if idx < xs.length then (xs.getD idx ⟨0, 0#0⟩).2.setWidth w
  else (env.getD (env.length - 1 - (idx - xs.length)) ⟨0, 0#0⟩).2.setWidth w

/-- Pure `BitVec w` evaluation of `Std.Tactic.BVDecide.BVExpr w` over `(xs, env)`. -/
@[expose] def evalBVExpr (xs env : List (Σ w, BitVec w)) : {w : Nat} → BVExpr w → BitVec w
  | w, .var idx => lookupBVVar xs env idx w
  | _, .const val => val
  | _, .extract start len e => BitVec.extractLsb' start len (evalBVExpr xs env e)
  | _, .bin lhs op rhs => op.eval (evalBVExpr xs env lhs) (evalBVExpr xs env rhs)
  | _, .un op e => op.eval (evalBVExpr xs env e)
  | _, .append lhs rhs h => h ▸ (evalBVExpr xs env lhs ++ evalBVExpr xs env rhs)
  | _, .replicate n e h => h ▸ BitVec.replicate n (evalBVExpr xs env e)
  | _, .shiftLeft lhs rhs => evalBVExpr xs env lhs <<< evalBVExpr xs env rhs
  | _, .shiftRight lhs rhs => evalBVExpr xs env lhs >>> evalBVExpr xs env rhs
  | _, .arithShiftRight lhs rhs =>
    BitVec.sshiftRight' (evalBVExpr xs env lhs) (evalBVExpr xs env rhs)

/-- Evaluate reverse-ordered `let`-DAG `steps` (`head` = newest binding) under primary `xs`. -/
@[expose] def evalBVSteps (xs : List (Σ w, BitVec w)) :
    List (Σ w, BVExpr w) → List (Σ w, BitVec w)
  | [] => []
  | ⟨w, e⟩ :: rest => let env := evalBVSteps xs rest; ⟨w, evalBVExpr xs env e⟩ :: env

/-- Width table of reverse-ordered `BVExpr` steps. -/
@[expose] def bvStepsWidths (steps : List (Σ w, BVExpr w)) : List Nat :=
  steps.map Sigma.fst

/-- Check that every `.var` index and width in `e` matches `varWs` or `stepWs`. -/
@[expose] def varsInBVExpr (varWs stepWs : List Nat) : {w : Nat} → BVExpr w → Bool
  | w, .var idx =>
    if idx < varWs.length then varWs.getD idx 0 == w
    else
      let s := idx - varWs.length
      decide (s < stepWs.length ∧ stepWs.getD (stepWs.length - 1 - s) 0 == w)
  | _, .const _ => true
  | _, .extract _ _ e | _, .un _ e | _, .replicate _ e _ => varsInBVExpr varWs stepWs e
  | _, .bin l _ r | _, .append l r _ | _, .shiftLeft l r | _, .shiftRight l r
  | _, .arithShiftRight l r => varsInBVExpr varWs stepWs l && varsInBVExpr varWs stepWs r

/-- Well-formedness check for reverse-ordered `steps`. -/
@[expose] def varsInBVSteps (varWs : List Nat) : List (Σ w, BVExpr w) → Bool
  | [] => true
  | ⟨_, e⟩ :: rest => varsInBVExpr varWs (bvStepsWidths rest) e && varsInBVSteps varWs rest

/-- Full variable/step well-formedness check for `BVDagProg`. -/
@[expose] def BVDagProg.varsIn (p : BVDagProg) : Bool :=
  let stepWs := bvStepsWidths p.steps
  varsInBVSteps p.varWidths p.steps &&
    varsInBVExpr p.varWidths stepWs p.lhs && varsInBVExpr p.varWidths stepWs p.rhs

/-! ## 2. AIG Bitblast Operations & `BVExpr` Lowering -/

/-- Count leading zeros matching `BitVec.clzAuxRec` (`<= 3 * w * w` gates). -/
@[expose] def blastClzAux (w : Nat) (xs : List UInt32) :
    Nat → Aig → List UInt32 → Aig × List UInt32
  | 0, g, acc => (g, acc)
  | k + 1, g, acc =>
    let r0 := blastClzAux w xs k g acc
    blastIte r0.1 (xs.getD k 0) (blastConst w (BitVec.ofNat w (w - 1 - k))) r0.2

@[expose] def blastClz (w : Nat) (g : Aig) (xs : List UInt32) : Aig × List UInt32 :=
  blastClzAux w xs w g (blastConst w (BitVec.ofNat w w))

/-- Population count loop matching `BitVec.cpopNatRec` (`<= 9 * w * w` gates). -/
@[expose] def blastCpopAux (w : Nat) (xs : List UInt32) :
    Nat → Aig → List UInt32 → Aig × List UInt32
  | 0, g, acc => (g, acc)
  | n + 1, g, acc =>
    if w == 0 then (g, [])
    else let rAdd := blastAdd g acc (xs.getD n 0 :: List.replicate (w - 1) 0)
         blastCpopAux w xs n rAdd.1 rAdd.2

@[expose] def blastCpop (w : Nat) (g : Aig) (xs : List UInt32) : Aig × List UInt32 :=
  blastCpopAux w xs w g (List.replicate w 0)

/-- Generic barrel-shifter loop over distance bits `0 .. k-1` (`<= 3 * m * n` gates). -/
@[expose] def blastVarShiftAux (stepConst : Nat → List UInt32 → List UInt32)
    (g : Aig) (acc ys : List UInt32) : Nat → Aig × List UInt32
  | 0 => (g, acc)
  | k + 1 =>
    let r0 := blastVarShiftAux stepConst g acc ys k
    blastIte r0.1 (ys.getD k 0) (stepConst (2 ^ k) r0.2) r0.2

@[expose] def blastVarShift (stepConst : Nat → List UInt32 → List UInt32)
    (g : Aig) (xs ys : List UInt32) : Aig × List UInt32 :=
  blastVarShiftAux stepConst g xs ys ys.length


/-- Primary variable atom slices starting sequentially at `base`. -/
@[expose] def varAtoms (base w : Nat) : List UInt32 :=
  (List.range w).map fun i => UInt32.ofNat (2 * (base + i))

@[expose] def mkVarSlices : Nat → List Nat → List (List UInt32)
  | _, [] => []
  | base, w :: ws => varAtoms base w :: mkVarSlices (base + w) ws

/-- Bitblast `BVBinOp` and `BVUnOp`. -/
@[expose] def blastBVBinOp (w : Nat) (op : BVBinOp) (g : Aig) (xs ys : List UInt32) :
    Aig × List UInt32 :=
  match op with
  | .and => blastZip mkAnd g xs ys | .or => blastZip mkOr g xs ys
  | .xor => blastZip mkXor g xs ys | .add => blastAdd g xs ys
  | .mul => blastMul w g xs ys | .udiv => blastDivMod false w g xs ys
  | .umod => blastDivMod true w g xs ys

@[expose] def blastBVUnOp (w : Nat) (op : BVUnOp) (g : Aig) (xs : List UInt32) :
    Aig × List UInt32 :=
  match op with
  | .not => (g, xs.map (· ^^^ 1)) | .rotateLeft d => (g, blastRotL w d xs)
  | .rotateRight d => (g, blastRotR w d xs)
  | .arithShiftRightConst d => (g, blastAshrConst w d xs)
  | .reverse => (g, xs.reverse) | .clz => blastClz w g xs | .cpop => blastCpop w g xs

/-- Pure AIG bitblaster for `BVExpr w` with primary slices `varSlices` and step slices. -/
@[expose] def blastBVExpr (g : Aig) (varSlices stepSlices : List (List UInt32)) :
    {w : Nat} → BVExpr w → Aig × List UInt32
  | _, .var idx =>
    if idx < varSlices.length then (g, varSlices.getD idx [])
    else (g, stepSlices.getD (stepSlices.length - 1 - (idx - varSlices.length)) [])
  | w, .const val => (g, blastConst w val)
  | _, .extract start len e =>
    let r := blastBVExpr g varSlices stepSlices e; (r.1, blastExtract start len r.2)
  | w, .bin lhs op rhs =>
    match op, rhs with
    | .add, .bin (.un .not rhs') .add (.const val) =>
      let rl := blastBVExpr g varSlices stepSlices lhs
      let rr := blastBVExpr rl.1 varSlices stepSlices rhs'
      if val == 1#w then
        blastSub rr.1 rl.2 rr.2
      else
        let r1 := blastAdd rr.1 (rr.2.map (· ^^^ 1)) (blastConst w val)
        blastAdd r1.1 rl.2 r1.2
    | op, rhs =>
      let rl := blastBVExpr g varSlices stepSlices lhs
      let rr := blastBVExpr rl.1 varSlices stepSlices rhs
      blastBVBinOp w op rr.1 rl.2 rr.2
  | w, .un op e =>
    let r := blastBVExpr g varSlices stepSlices e; blastBVUnOp w op r.1 r.2
  | _, .append lhs rhs _ =>
    let rl := blastBVExpr g varSlices stepSlices lhs
    let rr := blastBVExpr rl.1 varSlices stepSlices rhs; (rr.1, rr.2 ++ rl.2)
  | _, .replicate n e _ =>
    let r := blastBVExpr g varSlices stepSlices e; (r.1, (List.replicate n r.2).flatten)
  | m, .shiftLeft lhs rhs =>
    let rl := blastBVExpr g varSlices stepSlices lhs
    let rr := blastBVExpr rl.1 varSlices stepSlices rhs
    blastVarShift (blastShlConst m) rr.1 rl.2 rr.2
  | m, .shiftRight lhs rhs =>
    let rl := blastBVExpr g varSlices stepSlices lhs
    let rr := blastBVExpr rl.1 varSlices stepSlices rhs
    blastVarShift (blastLshrConst m) rr.1 rl.2 rr.2
  | m, .arithShiftRight lhs rhs =>
    let rl := blastBVExpr g varSlices stepSlices lhs
    let rr := blastBVExpr rl.1 varSlices stepSlices rhs
    blastVarShift (blastAshrConst m) rr.1 rl.2 rr.2

/-- Bitblast reverse-ordered `steps` and top-level `BVDagProg`. -/
@[expose] def blastBVSteps (g : Aig) (varSlices : List (List UInt32)) :
    List (Σ w, BVExpr w) → Aig × List (List UInt32)
  | [] => (g, [])
  | ⟨_, e⟩ :: rest =>
    let rRest := blastBVSteps g varSlices rest
    let rCur := blastBVExpr rRest.1 varSlices rRest.2 e
    (rCur.1, rCur.2 :: rRest.2)

@[expose] def blastBVDag (p : BVDagProg) : Aig × List UInt32 × List UInt32 :=
  let g0 : Aig := { A := p.varWidths.sum, nodes := #[] }
  let varSlices := mkVarSlices 1 p.varWidths
  let rSteps := blastBVSteps g0 varSlices p.steps
  let rl := blastBVExpr rSteps.1 varSlices rSteps.2 p.lhs
  let rr := blastBVExpr rl.1 varSlices rSteps.2 p.rhs
  (rr.1, rl.2, rr.2)

/-! ## 3. Algebraic Node-Count Bounds & `O(A)` `ByteArray` AIGER Encoder -/

@[expose] def bvBinOpNodesBound (w : Nat) : BVBinOp → Nat
  | .and | .or => w | .xor => 3 * w | .add => 9 * w
  | .mul => 10 * w * w | .udiv | .umod => 28 * w * w

@[expose] def bvUnOpNodesBound (w : Nat) : BVUnOp → Nat
  | .not | .rotateLeft _ | .rotateRight _ | .arithShiftRightConst _ | .reverse => 0
  | .clz => 3 * w * w | .cpop => 9 * w * w

@[expose] def bvExprNodesBound : {w : Nat} → BVExpr w → Nat
  | _, .var _ | _, .const _ => 0
  | _, .extract _ _ e | _, .replicate _ e _ => bvExprNodesBound e
  | w, .bin l op r => bvExprNodesBound l + bvExprNodesBound r + bvBinOpNodesBound w op
  | w, .un op e => bvExprNodesBound e + bvUnOpNodesBound w op
  | _, .append l r _ => bvExprNodesBound l + bvExprNodesBound r
  | m, .shiftLeft (n := n) l r | m, .shiftRight (n := n) l r
  | m, .arithShiftRight (n := n) l r => bvExprNodesBound l + bvExprNodesBound r + 3 * m * n

@[expose] def bvStepsNodesBound : List (Σ w, BVExpr w) → Nat
  | [] => 0
  | ⟨_, e⟩ :: rest => bvExprNodesBound e + bvStepsNodesBound rest

@[expose] def BVDagProg.dagSizeBound (p : BVDagProg) : Nat :=
  p.varWidths.sum + 1 + bvStepsNodesBound p.steps + bvExprNodesBound p.lhs + bvExprNodesBound p.rhs

private def pushNatAsciiAux (n : Nat) : List UInt8 → ByteArray → ByteArray
  | acc, ba =>
    let d := UInt8.ofNat (48 + n % 10)
    if h : n < 10 then (d :: acc).foldl ByteArray.push ba
    else pushNatAsciiAux (n / 10) (d :: acc) ba
termination_by n
decreasing_by omega

def pushNatAscii (ba : ByteArray) (n : Nat) : ByteArray := pushNatAsciiAux n [] ba
def pushAsciiStr (ba : ByteArray) (s : String) : ByteArray := s.toUTF8.foldl ByteArray.push ba

def pushVarint (ba : ByteArray) (v : Nat) : ByteArray :=
  if h : v < 128 then ba.push v.toUInt8
  else pushVarint (ba.push (((v % 128) + 128).toUInt8)) (v / 128)
termination_by v
decreasing_by omega

/-- Single-pass `O(O + A)` pre-sized `ByteArray` binary AIGER encoder (`aig M I 0 O A\n`). -/
def aigerOfBitblast (g : Aig) (outs : List UInt32) : ByteArray := Id.run do
  let I := g.A; let A := g.nodes.size; let M := I + A; let O := outs.length
  let mut ba := ByteArray.emptyWithCapacity (64 + O * 12 + A * 4)
  ba := pushAsciiStr ba "aig "; ba := pushNatAscii ba M; ba := ba.push 32
  ba := pushNatAscii ba I; ba := pushAsciiStr ba " 0 "; ba := pushNatAscii ba O
  ba := ba.push 32; ba := pushNatAscii ba A; ba := ba.push 10
  for ol in outs do ba := pushNatAscii ba ol.toNat; ba := ba.push 10
  for j in [0:A] do
    let lhs := 2 * (I + 1 + j); let p := g.nodes[j]!
    let r0 := max p.1.toNat p.2.toNat; let r1 := min p.1.toNat p.2.toNat
    ba := pushVarint ba (lhs - r0); ba := pushVarint ba (r0 - r1)
  return ba

end

/-! ## 4. Bounds, Soundness & Congruence Helpers (`<= std3`, `0` `sorry`) -/

private def SlicesLenLe (slices : List (List UInt32)) (ws : List Nat) : Prop :=
  slices.length = ws.length ∧ ∀ i, i < ws.length → (slices.getD i []).length ≤ ws.getD i 0
private def VarSlicesBound (g : Aig) (slices : List (List UInt32)) (ws : List Nat) : Prop :=
  slices.length = ws.length ∧
    ∀ i (hi : i < ws.length), SliceBound g (slices.getD i []) ∧ (slices.getD i []).length = ws[i]'hi
private def VarSlicesDenotes (g : Aig) (σ : Nat → Bool) (slices : List (List UInt32))
    (vals : List (Σ w, BitVec w)) : Prop :=
  slices.length = vals.length ∧
    ∀ i (hi : i < vals.length), SliceDenotes g σ (slices.getD i []) (vals[i]'hi).2

private theorem varSlicesBound_extend {g g' : Aig} (hext : g ≤ g') {slices : List (List UInt32)}
    {ws : List Nat} (h : VarSlicesBound g slices ws) : VarSlicesBound g' slices ws :=
  ⟨h.1, fun i hi => ⟨sliceBound_extend hext (h.2 i hi).1, (h.2 i hi).2⟩⟩
private theorem varSlicesDenotes_extend {g g' : Aig} (hext : g ≤ g') {σ : Nat → Bool}
    {slices : List (List UInt32)} {vals : List (Σ w, BitVec w)}
    (hb : VarSlicesBound g slices (vals.map Sigma.fst))
    (hd : VarSlicesDenotes g σ slices vals) : VarSlicesDenotes g' σ slices vals :=
  ⟨hd.1, fun i hi => (hd.2 i hi).extend hext (hb.2 i (by simpa using hi)).1⟩

private theorem blastClzAux_bound (w : Nat) (xs : List UInt32) (k : Nat) (g : Aig)
    (acc : List UInt32) (hacc : acc.length ≤ w) :
    g ≤ (blastClzAux w xs k g acc).1 ∧ (blastClzAux w xs k g acc).2.length ≤ w ∧
      (blastClzAux w xs k g acc).1.nodes.size ≤ g.nodes.size + k * (3 * w) := by
  induction k generalizing g acc with
  | zero => exact ⟨aig_le_refl g, hacc, by simp [blastClzAux]⟩
  | succ k ih =>
    dsimp only [blastClzAux]; have r0 := ih g acc hacc
    have hi := blastIte_bound (blastClzAux w xs k g acc).1 (xs.getD k 0)
      (blastConst w (BitVec.ofNat w (w - 1 - k))) (blastClzAux w xs k g acc).2
    simp only [blastConst, List.length_map, List.length_range] at hi ⊢; rw [Nat.succ_mul]
    exact ⟨aig_le_trans r0.1 hi.1, hi.2.1, by omega⟩
private theorem blastCpopAux_bound (w : Nat) (xs : List UInt32) (k : Nat) (g : Aig)
    (acc : List UInt32) (hacc : acc.length ≤ w) :
    g ≤ (blastCpopAux w xs k g acc).1 ∧ (blastCpopAux w xs k g acc).2.length ≤ w ∧
      (blastCpopAux w xs k g acc).1.nodes.size ≤ g.nodes.size + k * (9 * w) := by
  induction k generalizing g acc with
  | zero => exact ⟨aig_le_refl g, hacc, by simp [blastCpopAux]⟩
  | succ k ih =>
    dsimp only [blastCpopAux]; split
    · exact ⟨aig_le_refl g, by simp, by simp⟩
    · have ha := blastAddAux_bound g 0 acc (xs.getD k 0 :: List.replicate (w - 1) 0)
      have hr := ih (blastAddAux g 0 acc (xs.getD k 0 :: List.replicate (w - 1) 0)).1
        (blastAddAux g 0 acc (xs.getD k 0 :: List.replicate (w - 1) 0)).2 (by omega)
      rw [Nat.succ_mul]; dsimp only [blastAdd] at *
      exact ⟨aig_le_trans ha.1 hr.1, hr.2.1, by omega⟩
private theorem blastVarShiftAux_bound {m : Nat} (stepConst : Nat → List UInt32 → List UInt32)
    (hstep : ∀ k ls, ls.length ≤ m → (stepConst k ls).length ≤ m)
    (g : Aig) (acc ys : List UInt32) (k : Nat) (hacc : acc.length ≤ m) :
    g ≤ (blastVarShiftAux stepConst g acc ys k).1 ∧
      (blastVarShiftAux stepConst g acc ys k).2.length ≤ m ∧
      (blastVarShiftAux stepConst g acc ys k).1.nodes.size ≤ g.nodes.size + k * (3 * m) := by
  induction k generalizing g acc with
  | zero => exact ⟨aig_le_refl g, hacc, by simp [blastVarShiftAux]⟩
  | succ k ih =>
    dsimp only [blastVarShiftAux]; have r0 := ih g acc hacc
    have hs := hstep (2 ^ k) (blastVarShiftAux stepConst g acc ys k).2 r0.2.1
    have hi := blastIte_bound (blastVarShiftAux stepConst g acc ys k).1 (ys.getD k 0)
      (stepConst (2 ^ k) (blastVarShiftAux stepConst g acc ys k).2)
      (blastVarShiftAux stepConst g acc ys k).2
    rw [Nat.succ_mul]; exact ⟨aig_le_trans r0.1 hi.1, Nat.le_trans hi.2.1 hs, by omega⟩

private theorem blastBVBinOp_bound (w : Nat) (op : BVBinOp) (g : Aig) (xs ys : List UInt32)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w) : g ≤ (blastBVBinOp w op g xs ys).1 ∧
      (blastBVBinOp w op g xs ys).2.length ≤ w ∧
      (blastBVBinOp w op g xs ys).1.nodes.size ≤ g.nodes.size + bvBinOpNodesBound w op := by
  cases op <;> dsimp only [blastBVBinOp, bvBinOpNodesBound]
  · have h := blastZip_bound mkAnd 1 mkAnd_bound g xs ys
    exact ⟨h.1, Nat.le_trans h.2.1 hx, by omega⟩
  · have h := blastZip_bound mkOr 1 mkOr_bound g xs ys
    exact ⟨h.1, Nat.le_trans h.2.1 hx, by omega⟩
  · have h := blastZip_bound mkXor 3 mkXor_bound g xs ys
    exact ⟨h.1, Nat.le_trans h.2.1 hx, by omega⟩
  · have h := blastAddAux_bound g 0 xs ys
    dsimp only [blastAdd]; exact ⟨h.1, Nat.le_trans h.2.1 hx, by omega⟩
  · exact blastMul_bound w g xs ys hx
  · exact blastDivMod_bound false w g xs ys hx hy
  · exact blastDivMod_bound true w g xs ys hx hy
private theorem blastBVUnOp_bound (w : Nat) (op : BVUnOp) (g : Aig) (xs : List UInt32)
    (hx : xs.length ≤ w) : g ≤ (blastBVUnOp w op g xs).1 ∧
      (blastBVUnOp w op g xs).2.length ≤ w ∧
      (blastBVUnOp w op g xs).1.nodes.size ≤ g.nodes.size + bvUnOpNodesBound w op := by
  cases op <;> dsimp only [blastBVUnOp, bvUnOpNodesBound]
  · exact ⟨aig_le_refl g, by simp [hx], by omega⟩
  · refine ⟨aig_le_refl g, ?_, by omega⟩; cases w <;> simp [blastRotL]; omega
  · refine ⟨aig_le_refl g, ?_, by omega⟩; cases w <;> simp [blastRotR]; omega
  · exact ⟨aig_le_refl g, by simp [blastAshrConst]; omega, by omega⟩
  · exact ⟨aig_le_refl g, by simp [hx], by omega⟩
  · have h := blastClzAux_bound w xs w g (blastConst w (BitVec.ofNat w w)) (by simp [blastConst])
    have hm : w * (3 * w) = 3 * w * w := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [hm] at h; exact h
  · have h := blastCpopAux_bound w xs w g (List.replicate w 0) (by simp)
    have hm : w * (9 * w) = 9 * w * w := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [hm] at h; exact h
private theorem blastVarShift_bound {m n : Nat} (stepConst : Nat → List UInt32 → List UInt32)
    (hst : ∀ k ls, ls.length ≤ m → (stepConst k ls).length ≤ m)
    {varSlices stepSlices : List (List UInt32)} {g : Aig} (l : BVExpr m) (r : BVExpr n)
    (hl : g ≤ (blastBVExpr g varSlices stepSlices l).1 ∧
      (blastBVExpr g varSlices stepSlices l).2.length ≤ m ∧
      (blastBVExpr g varSlices stepSlices l).1.nodes.size ≤ g.nodes.size + bvExprNodesBound l)
    (hr : (blastBVExpr g varSlices stepSlices l).1 ≤
        (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1 ∧
      (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2.length ≤ n ∧
      (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1.nodes.size ≤
        (blastBVExpr g varSlices stepSlices l).1.nodes.size + bvExprNodesBound r) :
    let rr := blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r
    let res := blastVarShift stepConst rr.1 (blastBVExpr g varSlices stepSlices l).2 rr.2
    g ≤ res.1 ∧ res.2.length ≤ m ∧
      res.1.nodes.size ≤ g.nodes.size + (bvExprNodesBound l + bvExprNodesBound r + 3 * m * n) := by
  dsimp only [blastVarShift]
  have hb := blastVarShiftAux_bound stepConst hst
    (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1
    (blastBVExpr g varSlices stepSlices l).2
    (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2
    (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2.length hl.2.1
  have hmul : (blastBVExpr
      (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2.length * (3 * m) ≤
      3 * m * n := by
    rw [Nat.mul_comm _ (3 * m)]
    have : 3 * m * (blastBVExpr
        (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2.length ≤
        3 * m * n := Nat.mul_le_mul_left (3 * m) hr.2.1
    exact this
  exact ⟨aig_le_trans hl.1 (aig_le_trans hr.1 hb.1), hb.2.1, by omega⟩
private theorem blastBVExpr_bound {g : Aig} {varSlices stepSlices : List (List UInt32)}
    {varWs stepWs : List Nat} (hv : SlicesLenLe varSlices varWs)
        (hs : SlicesLenLe stepSlices stepWs)
    {w : Nat} (e : BVExpr w) (hvars : varsInBVExpr varWs stepWs e = true) :
    g ≤ (blastBVExpr g varSlices stepSlices e).1 ∧
        (blastBVExpr g varSlices stepSlices e).2.length ≤ w ∧
      (blastBVExpr g varSlices stepSlices e).1.nodes.size ≤ g.nodes.size + bvExprNodesBound e := by
  match e with
  | .var idx =>
    dsimp only [varsInBVExpr] at hvars; dsimp only [blastBVExpr, bvExprNodesBound]
    by_cases hlt : idx < varWs.length
    · have hltV : idx < varSlices.length := hv.1 ▸ hlt; simp only [hlt, ↓reduceIte,
      beq_iff_eq] at hvars
      simp only [hltV, ↓reduceIte]; have hi := hv.2 idx hlt; rw [hvars] at hi
      exact ⟨aig_le_refl g, hi, by simp⟩
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hvars
      simp only [hv.1, hlt, ↓reduceIte, hs.1]
      have hi := hs.2 (stepWs.length - 1 - (idx - varWs.length)) (by omega); rw [hvars.2] at hi
      exact ⟨aig_le_refl g, hi, by simp⟩
  | .const val => dsimp only [blastBVExpr, bvExprNodesBound]; exact ⟨aig_le_refl g, by
    simp [blastConst], by simp⟩
  | .extract start len e' =>
    have re := blastBVExpr_bound hv hs e' hvars (g := g); dsimp only [blastBVExpr, bvExprNodesBound]
    exact ⟨re.1, by simp [blastExtract]; omega, re.2.2⟩
  | .bin l op r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    have hgen :
        let rl := blastBVExpr g varSlices stepSlices l
        let rr := blastBVExpr rl.1 varSlices stepSlices r
        let rop := blastBVBinOp w op rr.1 rl.2 rr.2
        g ≤ rop.1 ∧ rop.2.length ≤ w ∧
          rop.1.nodes.size ≤ g.nodes.size + bvExprNodesBound (.bin l op r) := by
      have rl := blastBVExpr_bound hv hs l hvars.1 (g := g)
      have rr := blastBVExpr_bound hv hs r hvars.2
        (g := (blastBVExpr g varSlices stepSlices l).1)
      have rop := blastBVBinOp_bound w op
        (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1
        (blastBVExpr g varSlices stepSlices l).2
        (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2
        rl.2.1 rr.2.1
      dsimp only [bvExprNodesBound]
      exact ⟨aig_le_trans rl.1 (aig_le_trans rr.1 rop.1), rop.2.1, by omega⟩
    unfold blastBVExpr; split
    · next r' val =>
      simp only [varsInBVExpr, Bool.and_eq_true] at hvars
      have rl := blastBVExpr_bound hv hs l hvars.1 (g := g)
      have rr := blastBVExpr_bound hv hs r' hvars.2.1
        (g := (blastBVExpr g varSlices stepSlices l).1)
      dsimp only [bvExprNodesBound, bvBinOpNodesBound, bvUnOpNodesBound]
      split
      · have rsub := blastAddAux_bound
          (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r').1 1
          (blastBVExpr g varSlices stepSlices l).2
          ((blastBVExpr (blastBVExpr g varSlices stepSlices l).1
            varSlices stepSlices r').2.map (· ^^^ 1))
        dsimp only [blastSub]
        exact ⟨aig_le_trans rl.1 (aig_le_trans rr.1 rsub.1), Nat.le_trans rsub.2.1 rl.2.1, by omega⟩
      · let rlv := blastBVExpr g varSlices stepSlices l
        let rrv := blastBVExpr rlv.1 varSlices stepSlices r'
        let r1v := blastAdd rrv.1 (rrv.2.map (· ^^^ 1)) (blastConst w val)
        have r1 := blastAddAux_bound rrv.1 0 (rrv.2.map (· ^^^ 1)) (blastConst w val)
        have r2 := blastAddAux_bound r1v.1 0 rlv.2 r1v.2
        dsimp only [blastAdd, rlv, rrv, r1v] at r1 r2 ⊢
        simp only [List.length_map] at r1
        exact ⟨aig_le_trans rl.1 (aig_le_trans rr.1 (aig_le_trans r1.1 r2.1)),
          Nat.le_trans r2.2.1 rl.2.1, by omega⟩
    · exact hgen
  | .un op e' =>
    dsimp only [blastBVExpr, bvExprNodesBound]; have re := blastBVExpr_bound hv hs e' hvars (g := g)
    have rop :=
      blastBVUnOp_bound w op (blastBVExpr g varSlices stepSlices e').1
      (blastBVExpr g varSlices stepSlices e').2 re.2.1
    exact ⟨aig_le_trans re.1 rop.1, rop.2.1, by omega⟩
  | @BVExpr.append lWidth rWidth _ l r h =>
    subst h; simp only [varsInBVExpr, Bool.and_eq_true] at hvars; dsimp only [blastBVExpr,
        bvExprNodesBound]
    have rl := blastBVExpr_bound hv hs l hvars.1 (g := g)
    have rr := blastBVExpr_bound hv hs r hvars.2 (g := (blastBVExpr g varSlices stepSlices l).1)
    exact ⟨aig_le_trans rl.1 rr.1, by simp [List.length_append]; omega, by omega⟩
  | @BVExpr.replicate wSrc _ n e' h =>
    subst h; dsimp only [blastBVExpr, bvExprNodesBound]
    have re := blastBVExpr_bound hv hs e' hvars (g := g)
    have hlen : ((List.replicate n
        (blastBVExpr g varSlices stepSlices e').2).flatten).length ≤ wSrc * n := by
      rw [List.length_flatten, List.map_replicate]
      have hsr : ∀ (k a : Nat), (List.replicate k a).sum = k * a := by
        intro k a; induction k with | zero => simp | succ k ihk => simp [List.replicate_succ, ihk,
            Nat.succ_mul, Nat.add_comm]
      rw [hsr, Nat.mul_comm]; exact Nat.mul_le_mul_right n re.2.1
    exact ⟨re.1, hlen, re.2.2⟩
  | @BVExpr.shiftLeft m _ l r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    exact blastVarShift_bound (blastShlConst m) (fun k ls _ => by simp [blastShlConst]; omega) l r
      (blastBVExpr_bound hv hs l hvars.1) (blastBVExpr_bound hv hs r hvars.2)
  | @BVExpr.shiftRight m _ l r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    exact blastVarShift_bound (blastLshrConst m) (fun k ls _ => by simp [blastLshrConst]; omega) l r
      (blastBVExpr_bound hv hs l hvars.1) (blastBVExpr_bound hv hs r hvars.2)
  | @BVExpr.arithShiftRight m _ l r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    exact blastVarShift_bound (blastAshrConst m) (fun k ls _ => by simp [blastAshrConst]; omega) l r
      (blastBVExpr_bound hv hs l hvars.1) (blastBVExpr_bound hv hs r hvars.2)
private theorem mkVarSlices_len_le (base : Nat) (ws : List Nat) : SlicesLenLe
    (mkVarSlices base ws) ws := by
  induction ws generalizing base with
  | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons w ws ih =>
    refine ⟨by simp [mkVarSlices, (ih (base + w)).1], fun i hi => ?_⟩
    cases i with
    | zero => simp [mkVarSlices, varAtoms]
    | succ j => simpa [mkVarSlices, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ] using (ih (base + w)).2 j (by simpa using hi)
private theorem blastBVSteps_bound (g : Aig) (varSlices : List (List UInt32)) (varWs : List Nat)
    (hv : SlicesLenLe varSlices varWs) (steps : List (Σ w,
        BVExpr w)) (hvars : varsInBVSteps varWs steps = true) :
    g ≤ (blastBVSteps g varSlices steps).1 ∧ SlicesLenLe (blastBVSteps g varSlices steps).2
        (bvStepsWidths steps) ∧
      (blastBVSteps g varSlices steps).1.nodes.size ≤ g.nodes.size + bvStepsNodesBound steps := by
  induction steps generalizing g with
  | nil => exact ⟨aig_le_refl g, ⟨rfl, fun _ hi => by simp [bvStepsWidths] at hi⟩, by
    simp [blastBVSteps, bvStepsNodesBound]⟩
  | cons hd rest ih =>
    rcases hd with ⟨w, e⟩; simp only [varsInBVSteps, Bool.and_eq_true] at hvars
    have rr := ih g hvars.2; have he := blastBVExpr_bound hv rr.2.1 e hvars.1 (g :=
      (blastBVSteps g varSlices rest).1)
    refine ⟨aig_le_trans rr.1 he.1, ⟨by simp [blastBVSteps, bvStepsWidths, rr.2.1.1], fun i hi =>
      ?_⟩,
      by simp only [blastBVSteps, bvStepsNodesBound]; omega⟩
    cases i with
    | zero => simpa [blastBVSteps, bvStepsWidths] using he.2.1
    | succ j => simpa [blastBVSteps, bvStepsWidths, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ] using
        rr.2.1.2 j (by simpa [bvStepsWidths] using hi)
private theorem blastBVDag_size_le (p : BVDagProg) (hvars : p.varsIn = true) :
    (blastBVDag p).1.A + 1 + (blastBVDag p).1.nodes.size ≤ p.dagSizeBound := by
  simp only [BVDagProg.varsIn, Bool.and_eq_true] at hvars; rcases hvars with ⟨⟨hvs, hvl⟩, hvr⟩
  let g0 : Aig := { A := p.varWidths.sum, nodes := #[] }; have hv :=
    mkVarSlices_len_le 1 p.varWidths
  have hs := blastBVSteps_bound g0 (mkVarSlices 1 p.varWidths) p.varWidths hv p.steps hvs
  have hl := blastBVExpr_bound hv hs.2.1 p.lhs hvl (g :=
    (blastBVSteps g0 (mkVarSlices 1 p.varWidths) p.steps).1)
  have hr := blastBVExpr_bound hv hs.2.1 p.rhs hvr
    (g := (blastBVExpr (blastBVSteps g0 (mkVarSlices 1 p.varWidths) p.steps).1
        (mkVarSlices 1 p.varWidths)
      (blastBVSteps g0 (mkVarSlices 1 p.varWidths) p.steps).2 p.lhs).1)
  have hA : (blastBVDag p).1.A = p.varWidths.sum := by dsimp only [blastBVDag]; rw [← hr.1.1,
      ← hl.1.1, ← hs.1.1]
  change (blastBVDag p).1.A + 1 + (blastBVDag p).1.nodes.size ≤
    p.varWidths.sum + 1 + bvStepsNodesBound p.steps + bvExprNodesBound p.lhs + bvExprNodesBound
        p.rhs
  dsimp only [blastBVDag] at hA ⊢; rw [hA]; change _ ≤ _; have hgn0 : g0.nodes.size = 0 := rfl
  dsimp only [g0] at hs hl hr hgn0; omega

private theorem blastClz_spec {w : Nat} {g : Aig} (hwf : g.Wf) {xs : List UInt32} (hxs : SliceBound
    g xs)
    (hxlen : xs.length = w) (hcap : 2 * ((blastClz w g xs).1.A + 1 +
        (blastClz w g xs).1.nodes.size) < 4294967296) :
    let res := blastClz w g xs; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v → SliceDenotes res.1 σ res.2 v.clz := by
  have haux : ∀ k ≤ w,
      2 * ((blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1.A + 1 +
      (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1.nodes.size) < 4294967296 →
      (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1.Wf ∧
      SliceBound (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1
        (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).2 ∧
      (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).2.length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1 σ
          (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).2
          (match k with | 0 => BitVec.ofNat w w | k' + 1 => v.clzAuxRec k') := by
    intro k hk; induction k with
    | zero => intro _; have hc := blastConst_spec g (BitVec.ofNat w w); exact ⟨hwf, hc.1, hc.2.1,
      fun σ _ _ => hc.2.2 σ⟩
    | succ k ih =>
      intro hc0; dsimp only [blastClzAux] at hc0 ⊢
      have hle_rec := (blastClzAux_bound w xs k g (blastConst w (BitVec.ofNat w w)) (by
        simp [blastConst])).1
      have hle_ite :=
        (blastIte_bound (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1 (xs.getD k 0)
        (blastConst w (BitVec.ofNat w (w - 1 - k))) (blastClzAux w xs k g (blastConst w
            (BitVec.ofNat w w))).2).1
      have r0 := ih (by
        omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_ite)) hc0)
      have hlhs :=
        blastConst_spec (blastClzAux w xs k g (blastConst w (BitVec.ofNat w w))).1 (BitVec.ofNat w
        (w - 1 - k))
      have rIte :=
        blastIte_spec r0.1 (litBound_extend hle_rec
        (sliceBound_getD hxs k)) hlhs.1 r0.2.1 hlhs.2.1 r0.2.2.1 hc0
      refine ⟨rIte.1, rIte.2.1, rIte.2.2.1, fun σ v hv => ?_⟩
      have hdIte := rIte.2.2.2 σ (BitVec.ofNat w (w - 1 - k)) _ (hlhs.2.2 σ) (r0.2.2.2 σ v hv)
      rw [Aig.evalLit_extend_node hle_rec (sliceBound_getD hxs k), hv.2 k (by omega)] at hdIte
      cases k with
      | zero => simpa [BitVec.clzAuxRec_zero] using hdIte
      | succ k' => simpa [BitVec.clzAuxRec_succ] using hdIte
  have r := haux w (Nat.le_refl w) (by simpa [blastClz] using hcap)
  refine ⟨r.1, r.2.1, r.2.2.1, fun σ v hv => ?_⟩
  have hd := r.2.2.2 σ v hv
  cases w with
  | zero => exact ⟨r.2.2.1, fun _ h => by omega⟩
  | succ wm => rw [BitVec.clz_eq_clzAuxRec, Nat.add_sub_cancel]; exact hd

private theorem blastCpop_spec {w : Nat} {g : Aig} (hwf : g.Wf) {xs : List UInt32} (hxs :
    SliceBound g xs)
    (hxlen : xs.length = w) (hcap : 2 * ((blastCpop w g xs).1.A + 1 +
        (blastCpop w g xs).1.nodes.size) < 4294967296) :
    let res := blastCpop w g xs; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v → SliceDenotes res.1 σ res.2 v.cpop := by
  have haux : ∀ n ≤ w, ∀ {g0 : Aig} {acc : List UInt32},
      g0.Wf → SliceBound g0 xs → SliceBound g0 acc →
      acc.length = w → 2 * ((blastCpopAux w xs n g0 acc).1.A + 1 +
          (blastCpopAux w xs n g0 acc).1.nodes.size) < 4294967296 →
      (blastCpopAux w xs n g0 acc).1.Wf ∧ SliceBound (blastCpopAux w xs n g0 acc).1
          (blastCpopAux w xs n g0 acc).2 ∧
      (blastCpopAux w xs n g0 acc).2.length = w ∧ ∀ σ (v : BitVec w) (accN : Nat),
        SliceDenotes g0 σ xs v → SliceDenotes g0 σ acc (BitVec.ofNat w accN) →
        SliceDenotes (blastCpopAux w xs n g0 acc).1 σ (blastCpopAux w xs n g0 acc).2
            (BitVec.ofNat w (v.cpopNatRec n accN)) := by
    intro n; induction n with
    | zero => intro _ _ _ hwf0 _ ha hal _; exact ⟨hwf0, ha, hal, fun _ _ _ _ hda => hda⟩
    | succ n ih =>
      intro hn g0 acc hwf0 hxs0 ha hal hc0; dsimp only [blastCpopAux] at hc0 ⊢
      cases w with
      | zero => omega
      | succ wm =>
        simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hc0 ⊢
        let bitS := xs.getD n 0 :: List.replicate wm 0
        have hbitB : SliceBound g0 bitS := fun l hl => by
          simp only [bitS, List.mem_cons, List.mem_replicate] at hl
          rcases hl with rfl | ⟨_, rfl⟩; exact sliceBound_getD hxs0 n; exact litBound_zero g0
        have hle_add := (blastAddAux_bound g0 0 acc bitS).1
        have hle_rec := (blastCpopAux_bound (wm + 1) xs n (blastAdd g0 acc bitS).1
          (blastAdd g0 acc bitS).2 (by dsimp [blastAdd]; have :=
            (blastAddAux_bound g0 0 acc bitS).2.1; omega)).1
        have rAdd := blastAdd_spec hwf0 ha hbitB hal (by simp [bitS])
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_rec)) hc0)
        have rRec := ih (by omega) rAdd.1 (sliceBound_extend hle_add hxs0) rAdd.2.1 rAdd.2.2.1 hc0
        refine ⟨rRec.1, rRec.2.1, rRec.2.2.1, fun σ v accN hv hda => ?_⟩
        have hdb : SliceDenotes g0 σ bitS (BitVec.ofNat (wm + 1) (v.getLsbD n).toNat) := by
          refine ⟨by simp [bitS], fun i hi => ?_⟩
          cases i with
          | zero =>
            have hvn : g0.evalLit σ (xs.getD n 0) = v.getLsbD n := hv.2 n (by omega)
            simp only [bitS, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
            rw [← List.getD_eq_getElem?_getD, hvn]; cases v.getLsbD n <;> simp
          | succ k =>
            have h0 : g0.evalLit σ (bitS.getD (k + 1) 0) = false := by
              simp only [bitS, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                  List.getElem?_replicate]
              split <;> exact Aig.evalLit_zero _ _
            rw [h0]; cases v.getLsbD n
            · simp
            · simp [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
                Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by
                  omega : k + 1 ≠ 0))]
        have hsum := rAdd.2.2.2 σ (BitVec.ofNat (wm + 1) accN) _ hda hdb
        rw [← BitVec.ofNat_add] at hsum
        simpa [bitS, BitVec.cpopNatRec_succ] using
          rRec.2.2.2 σ v (accN + (v.getLsbD n).toNat) (hv.extend hle_add hxs0) hsum
  have hzB : SliceBound g (List.replicate w 0) := fun l hl => by
    simp only [List.mem_replicate] at hl; rcases hl with ⟨_, rfl⟩; exact litBound_zero g
  have r := haux w (Nat.le_refl w) hwf hxs hzB (by simp) (by simpa [blastCpop] using hcap)
  refine ⟨r.1, r.2.1, r.2.2.1, fun σ v hv => ?_⟩
  exact r.2.2.2 σ v 0 hv ⟨by simp, fun i hi => by simp [hi, Aig.evalLit_zero]⟩

private theorem blastVarShiftAux_le (stepConst : Nat → List UInt32 → List UInt32)
    (g : Aig) (acc ys : List UInt32) (k : Nat) : g ≤ (blastVarShiftAux stepConst g acc ys k).1 := by
  induction k generalizing g acc with
  | zero => exact aig_le_refl g
  | succ k ih => exact aig_le_trans (ih g acc) (blastIte_bound _ _ _ _).1

private theorem blastVarShift_spec {m n : Nat} (stepConst : Nat → List UInt32 → List UInt32)
    (bvOp : BitVec m → BitVec n → BitVec m) (bvRec : BitVec m → BitVec n → Nat → BitVec m)
    (hRecZero : ∀ x y, bvRec x y 0 = if y.getLsbD 0 then bvOp x (BitVec.twoPow n 0) else x)
    (hRecSucc : ∀ x y k,
        bvRec x y (k + 1) = if y.getLsbD (k + 1) then bvOp (bvRec x y k) (BitVec.twoPow n
        (k + 1)) else bvRec x y k)
    (hEqRec : n ≠ 0 → ∀ x y, bvOp x y = bvRec x y (n - 1)) (hOpZero : ∀ x : BitVec m,
        bvOp x 0#n = x)
    (hStep : ∀ (k : Nat), k < n → ∀ {g : Aig} {xs : List UInt32}, SliceBound g xs → xs.length = m →
      SliceBound g (stepConst (2 ^ k) xs) ∧ (stepConst (2 ^ k) xs).length = m ∧
        ∀ σ (v : BitVec m),
            SliceDenotes g σ xs v → SliceDenotes g σ (stepConst (2 ^ k) xs) (bvOp v
            (BitVec.twoPow n k)))
    {g : Aig} (hwf : g.Wf) {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys)
    (hxlen : xs.length = m) (hylen : ys.length = n)
    (hcap : 2 * ((blastVarShift stepConst g xs ys).1.A + 1 +
        (blastVarShift stepConst g xs ys).1.nodes.size) < 4294967296) :
    let res := blastVarShift stepConst g xs ys;
      res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = m ∧
      ∀ σ (vx : BitVec m) (vy : BitVec n), SliceDenotes g σ xs vx → SliceDenotes g σ ys vy →
        SliceDenotes res.1 σ res.2 (bvOp vx vy) := by
  have haux : ∀ k ≤ n, 2 * ((blastVarShiftAux stepConst g xs ys k).1.A + 1 +
      (blastVarShiftAux stepConst g xs ys k).1.nodes.size) < 4294967296 →
      (blastVarShiftAux stepConst g xs ys k).1.Wf ∧ SliceBound
          (blastVarShiftAux stepConst g xs ys k).1
        (blastVarShiftAux stepConst g xs ys k).2 ∧
            (blastVarShiftAux stepConst g xs ys k).2.length = m ∧
      ∀ σ (vx : BitVec m) (vy : BitVec n), SliceDenotes g σ xs vx → SliceDenotes g σ ys vy →
        SliceDenotes (blastVarShiftAux stepConst g xs ys k).1 σ
            (blastVarShiftAux stepConst g xs ys k).2
          (match k with | 0 => vx | k' + 1 => bvRec vx vy k') := by
              intro k; induction k with
    | zero => intro _ _; exact ⟨hwf, hxs, hxlen, fun _ _ _ hvx _ => hvx⟩
    | succ k ih =>
      intro hk hc0; dsimp only [blastVarShiftAux] at hc0 ⊢
      have hle0 := blastVarShiftAux_le stepConst g xs ys k
      have hle_ite := (blastIte_bound (blastVarShiftAux stepConst g xs ys k).1 (ys.getD k 0)
        (stepConst (2 ^ k) (blastVarShiftAux stepConst g xs ys k).2)
            (blastVarShiftAux stepConst g xs ys k).2).1
      have r0 := ih (by
        omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_ite)) hc0)
      have hst := hStep k (by omega) r0.2.1 r0.2.2.1
      have rIte :=
        blastIte_spec r0.1 (litBound_extend hle0
        (sliceBound_getD hys k)) hst.1 r0.2.1 hst.2.1 r0.2.2.1 hc0
      refine ⟨rIte.1, rIte.2.1, rIte.2.2.1, fun σ vx vy hvx hvy => ?_⟩
      have hd0 := r0.2.2.2 σ vx vy hvx hvy
      have hdIte := rIte.2.2.2 σ _ _ (hst.2.2 σ _ hd0) hd0
      rw [Aig.evalLit_extend_node hle0 (sliceBound_getD hys k), hvy.2 k (by omega)] at hdIte
      cases k with | zero => rw [hRecZero]; exact hdIte | succ k' => rw [hRecSucc]; exact hdIte
  have r := haux ys.length (by omega) (by simpa [blastVarShift] using hcap)
  refine ⟨r.1, r.2.1, r.2.2.1, fun σ vx vy hvx hvy => ?_⟩
  have hd := r.2.2.2 σ vx vy hvx hvy
  dsimp only [blastVarShift] at ⊢
  cases n with
  | zero =>
    have h0 : ys.length = 0 := hylen
    revert hd; rw [h0]; intro hd
    rw [Subsingleton.elim vy 0#0, hOpZero]; exact hd
  | succ n' =>
    have hln : ys.length = n' + 1 := hylen
    revert hd; rw [hln]; intro hd
    rw [hEqRec (by omega), Nat.add_sub_cancel]; exact hd

private theorem blastBVBinOp_le (w : Nat) (op : BVBinOp) (g : Aig) (xs ys : List UInt32) :
    g ≤ (blastBVBinOp w op g xs ys).1 := by
  cases op with
  | and => exact blastZip_le mkAnd (fun g0 x y => (mkAnd_bound g0 x y).1) g xs ys
  | or => exact blastZip_le mkOr (fun g0 x y => (mkOr_bound g0 x y).1) g xs ys
  | xor => exact blastZip_le mkXor (fun g0 x y => (mkXor_bound g0 x y).1) g xs ys
  | add => exact (blastAddAux_bound g 0 xs ys).1
  | mul => cases w with | zero => exact aig_le_refl g | succ _ => exact blastMulAux_le xs ys _ g
  | udiv =>
    dsimp only [blastBVBinOp, blastDivMod]
    have h1 := (blastEqAux_bound g 1 ys (List.replicate w 0)).1
    have h2 :=
      blastDivRec_le w xs ys w w (blastEq g ys (List.replicate w 0)).1 (List.replicate w 0)
      (List.replicate w 0)
    dsimp only [blastEq] at h2
    exact aig_le_trans h1 (aig_le_trans h2 (blastIte_bound _ _ _ _).1)
  | umod =>
    dsimp only [blastBVBinOp, blastDivMod]
    have h1 := (blastEqAux_bound g 1 ys (List.replicate w 0)).1
    have h2 :=
      blastDivRec_le w xs ys w w (blastEq g ys (List.replicate w 0)).1 (List.replicate w 0)
      (List.replicate w 0)
    dsimp only [blastEq] at h2
    exact aig_le_trans h1 (aig_le_trans h2 (blastIte_bound _ _ _ _).1)

private theorem blastBVUnOp_le (w : Nat) (op : BVUnOp) (g : Aig) (xs : List UInt32) :
    g ≤ (blastBVUnOp w op g xs).1 := by
  cases op with
  | not | rotateLeft _ | rotateRight _ | arithShiftRightConst _ | reverse => exact aig_le_refl g
  | clz => exact (blastClzAux_bound w xs w g (blastConst w (BitVec.ofNat w w)) (by
    simp [blastConst])).1
  | cpop => exact (blastCpopAux_bound w xs w g (List.replicate w 0) (by simp)).1

private theorem blastBVBinOp_spec (w : Nat) (op : BVBinOp) {g : Aig} (hwf : g.Wf)
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys) (hxlen : xs.length = w)
        (hylen : ys.length = w)
    (hcap : 2 * ((blastBVBinOp w op g xs ys).1.A + 1 +
        (blastBVBinOp w op g xs ys).1.nodes.size) < 4294967296) :
    let res := blastBVBinOp w op g xs ys; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (op.eval va vb) := by
  cases op with
  | and =>
    have rz := blastZip_spec (f := mkAnd) (op := fun _ a b => a && b) (gBase := g) (fun g x y =>
      (mkAnd_bound g x y).1)
      (fun {_} _ hwf0 {_ _} ha0 hb0 hc0 => mkAnd_spec hwf0 ha0 hb0
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (mkAnd_bound _ _ _).1)) hc0))
      (aig_le_refl g) hwf hxs hys (hxlen.trans hylen.symm) hcap
    exact ⟨rz.1, rz.2.1, rz.2.2.1.trans hxlen, fun σ va vb hva hvb => ⟨rz.2.2.1.trans hxlen,
        fun i hi => by
      dsimp only [blastBVBinOp]; rw [rz.2.2.2 σ i (by omega), hva.2 i hi, hvb.2 i hi]; simp⟩⟩
  | or =>
    have rz := blastZip_spec (f := mkOr) (op := fun _ a b => a || b) (gBase := g) (fun g x y =>
      (mkOr_bound g x y).1)
      (fun {_} _ hwf0 {_ _} ha0 hb0 hc0 => mkOr_spec hwf0 ha0 hb0
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (mkOr_bound _ _ _).1)) hc0))
      (aig_le_refl g) hwf hxs hys (hxlen.trans hylen.symm) hcap
    exact ⟨rz.1, rz.2.1, rz.2.2.1.trans hxlen, fun σ va vb hva hvb => ⟨rz.2.2.1.trans hxlen,
        fun i hi => by
      dsimp only [blastBVBinOp]; rw [rz.2.2.2 σ i (by omega), hva.2 i hi, hvb.2 i hi]; simp⟩⟩
  | xor =>
    have rz := blastZip_spec (f := mkXor) (op := fun _ a b => a ^^ b) (gBase := g) (fun g x y =>
      (mkXor_bound g x y).1)
      (fun {_} _ hwf0 {_ _} ha0 hb0 hc0 => mkXor_spec hwf0 ha0 hb0 hc0)
      (aig_le_refl g) hwf hxs hys (hxlen.trans hylen.symm) hcap
    exact ⟨rz.1, rz.2.1, rz.2.2.1.trans hxlen, fun σ va vb hva hvb => ⟨rz.2.2.1.trans hxlen,
        fun i hi => by
      dsimp only [blastBVBinOp]; rw [rz.2.2.2 σ i (by omega), hva.2 i hi, hvb.2 i hi]; simp⟩⟩
  | add => exact blastAdd_spec hwf hxs hys hxlen hylen hcap
  | mul => exact blastMul_spec hwf hxs hys hxlen hylen hcap
  | udiv => simpa [blastBVBinOp,
    BVBinOp.eval] using blastDivMod_spec false hwf hxs hys hxlen hylen hcap
  | umod => simpa [blastBVBinOp,
    BVBinOp.eval] using blastDivMod_spec true hwf hxs hys hxlen hylen hcap

private theorem blastBVUnOp_spec (w : Nat) (op : BVUnOp) {g : Aig} (hwf : g.Wf)
    {xs : List UInt32} (hxs : SliceBound g xs) (hxlen : xs.length = w)
    (hcap : 2 * ((blastBVUnOp w op g xs).1.A + 1 +
        (blastBVUnOp w op g xs).1.nodes.size) < 4294967296) :
    let res := blastBVUnOp w op g xs; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v → SliceDenotes res.1 σ res.2 (op.eval v) := by
  cases op with
  | not =>
    refine ⟨hwf, fun l hl => ?_, by simp [blastBVUnOp, hxlen], fun σ v hv => ?_⟩
    · simp only [blastBVUnOp, List.mem_map] at hl; rcases hl with ⟨x, hx, rfl⟩
      exact litBound_xor_one (hxs x hx)
    · simpa [blastBVUnOp] using sliceDenotes_map_not hv
  | rotateLeft d =>
    have r := blastRotL_spec (dist := d) hxs hxlen
    exact ⟨hwf, r.1, r.2.1, fun σ v hv => by simpa [blastBVUnOp, BVUnOp.eval] using r.2.2 σ v hv⟩
  | rotateRight d =>
    have r := blastRotR_spec (dist := d) hxs hxlen
    exact ⟨hwf, r.1, r.2.1, fun σ v hv => by simpa [blastBVUnOp, BVUnOp.eval] using r.2.2 σ v hv⟩
  | arithShiftRightConst d =>
    have r := blastAshrConst_spec (k := d) hxs hxlen
    exact ⟨hwf, r.1, r.2.1, fun σ v hv => by simpa [blastBVUnOp, BVUnOp.eval] using r.2.2 σ v hv⟩
  | reverse =>
    have r := blastReverse_spec hxs hxlen
    exact ⟨hwf, r.1, r.2.1, fun σ v hv => by simpa [blastBVUnOp, BVUnOp.eval] using r.2.2 σ v hv⟩
  | clz => exact blastClz_spec hwf hxs hxlen hcap
  | cpop => exact blastCpop_spec hwf hxs hxlen hcap

private theorem blastBVExpr_le (g : Aig) (varSlices stepSlices : List (List UInt32)) {w : Nat}
    (e : BVExpr w) :
    g ≤ (blastBVExpr g varSlices stepSlices e).1 := by
  match e with
  | .var _ => dsimp only [blastBVExpr]; split <;> exact aig_le_refl g
  | .const _ => exact aig_le_refl g
  | .extract _ _ e' | .replicate _ e' _ => exact blastBVExpr_le g varSlices stepSlices e'
  | .bin l op r =>
    have hgen :
        let rl := blastBVExpr g varSlices stepSlices l
        let rr := blastBVExpr rl.1 varSlices stepSlices r
        g ≤ (blastBVBinOp w op rr.1 rl.2 rr.2).1 :=
      aig_le_trans (blastBVExpr_le g varSlices stepSlices l)
        (aig_le_trans (blastBVExpr_le _ varSlices stepSlices r) (blastBVBinOp_le _ op _ _ _))
    unfold blastBVExpr; split
    · next r' val =>
      split
      · exact aig_le_trans (blastBVExpr_le g varSlices stepSlices l)
          (aig_le_trans (blastBVExpr_le _ varSlices stepSlices r')
            (blastAddAux_bound _ 1 _ _).1)
      · exact aig_le_trans (blastBVExpr_le g varSlices stepSlices l)
          (aig_le_trans (blastBVExpr_le _ varSlices stepSlices r')
            (aig_le_trans (blastAddAux_bound _ 0 _ _).1 (blastAddAux_bound _ 0 _ _).1))
    · exact hgen
  | .un op e' =>
    exact aig_le_trans (blastBVExpr_le g varSlices stepSlices e') (blastBVUnOp_le _ op _ _)
  | .append l r _ =>
    exact aig_le_trans (blastBVExpr_le g varSlices stepSlices l)
      (blastBVExpr_le _ varSlices stepSlices r)
  | .shiftLeft l r | .shiftRight l r | .arithShiftRight l r =>
    exact aig_le_trans (blastBVExpr_le g varSlices stepSlices l)
      (aig_le_trans (blastBVExpr_le _ varSlices stepSlices r) (blastVarShiftAux_le _ _ _ _ _))

private theorem blastBVExpr_spec (σ : Nat → Bool) {g : Aig} (hwf : g.Wf)
    {varSlices stepSlices : List (List UInt32)} {xs env : List (Σ w, BitVec w)}
    (hbV : VarSlicesBound g varSlices (xs.map Sigma.fst)) (hdV : VarSlicesDenotes g σ varSlices xs)
    (hbS : VarSlicesBound g stepSlices (env.map Sigma.fst))
        (hdS : VarSlicesDenotes g σ stepSlices env)
    {w : Nat} (e : BVExpr w) (hvars : varsInBVExpr (xs.map Sigma.fst) (env.map Sigma.fst) e = true)
    (hcap : 2 * ((blastBVExpr g varSlices stepSlices e).1.A + 1 +
        (blastBVExpr g varSlices stepSlices e).1.nodes.size) < 4294967296) :
    let res := blastBVExpr g varSlices stepSlices e
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      SliceDenotes res.1 σ res.2 (evalBVExpr xs env e) := by
  have hsh : ∀ {m n : Nat} (stepConst : Nat → List UInt32 → List UInt32)
      (bvOp : BitVec m → BitVec n → BitVec m)
      (bvRec : BitVec m → BitVec n → Nat → BitVec m)
      (hRZ : ∀ x y, bvRec x y 0 = if y.getLsbD 0 then bvOp x (BitVec.twoPow n 0) else x)
      (hRS : ∀ x y k,
          bvRec x y (k + 1) = if y.getLsbD (k + 1) then bvOp (bvRec x y k) (BitVec.twoPow n
          (k + 1)) else bvRec x y k)
      (hEq : n ≠ 0 → ∀ x y, bvOp x y = bvRec x y (n - 1)) (hZ : ∀ x : BitVec m, bvOp x 0#n = x)
      (hSt : ∀ k < n, ∀ {g0 : Aig} {ls : List UInt32}, SliceBound g0 ls → ls.length = m →
        SliceBound g0 (stepConst (2 ^ k) ls) ∧ (stepConst (2 ^ k) ls).length = m ∧
        ∀ σ' (v : BitVec m),
            SliceDenotes g0 σ' ls v → SliceDenotes g0 σ' (stepConst (2 ^ k) ls) (bvOp v
            (BitVec.twoPow n k)))
      {g0 : Aig} (hwf0 : g0.Wf) (hbV0 : VarSlicesBound g0 varSlices (xs.map Sigma.fst))
          (hdV0 : VarSlicesDenotes g0 σ varSlices xs)
      (hbS0 : VarSlicesBound g0 stepSlices (env.map Sigma.fst))
          (hdS0 : VarSlicesDenotes g0 σ stepSlices env)
      (l : BVExpr m) (r : BVExpr n) (hvL : varsInBVExpr (xs.map Sigma.fst) (env.map Sigma.fst) l =
          true)
      (hvR : varsInBVExpr (xs.map Sigma.fst) (env.map Sigma.fst) r = true)
      (ihL : ∀ {g1 : Aig},
          g1.Wf → VarSlicesBound g1 varSlices (xs.map Sigma.fst) →
          VarSlicesDenotes g1 σ varSlices xs →
        VarSlicesBound g1 stepSlices (env.map Sigma.fst) → VarSlicesDenotes g1 σ stepSlices env →
        varsInBVExpr (xs.map Sigma.fst) (env.map Sigma.fst) l = true →
        2 * ((blastBVExpr g1 varSlices stepSlices l).1.A + 1 +
            (blastBVExpr g1 varSlices stepSlices l).1.nodes.size) < 4294967296 →
        let rl := blastBVExpr g1 varSlices stepSlices l;
          rl.1.Wf ∧ SliceBound rl.1 rl.2 ∧ rl.2.length = m ∧ SliceDenotes rl.1 σ rl.2
          (evalBVExpr xs env l))
      (ihR : ∀ {g1 : Aig},
          g1.Wf → VarSlicesBound g1 varSlices (xs.map Sigma.fst) →
          VarSlicesDenotes g1 σ varSlices xs →
        VarSlicesBound g1 stepSlices (env.map Sigma.fst) → VarSlicesDenotes g1 σ stepSlices env →
        varsInBVExpr (xs.map Sigma.fst) (env.map Sigma.fst) r = true →
        2 * ((blastBVExpr g1 varSlices stepSlices r).1.A + 1 +
            (blastBVExpr g1 varSlices stepSlices r).1.nodes.size) < 4294967296 →
        let rr := blastBVExpr g1 varSlices stepSlices r;
          rr.1.Wf ∧ SliceBound rr.1 rr.2 ∧ rr.2.length = n ∧ SliceDenotes rr.1 σ rr.2
          (evalBVExpr xs env r))
      (hc0 : 2 * ((blastVarShift stepConst (blastBVExpr
          (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).1
        (blastBVExpr g0 varSlices stepSlices l).2 (blastBVExpr
            (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).2).1.A + 1 +
        (blastVarShift stepConst (blastBVExpr
            (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).1
        (blastBVExpr g0 varSlices stepSlices l).2 (blastBVExpr
            (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).2).1.nodes.size) <
            4294967296),
      let rr := blastBVExpr (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r
      let res := blastVarShift stepConst rr.1 (blastBVExpr g0 varSlices stepSlices l).2 rr.2
      res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = m ∧ SliceDenotes res.1 σ res.2 (bvOp
          (evalBVExpr xs env l) (evalBVExpr xs env r)) := by
    intro m n stepConst bvOp bvRec hRZ hRS hEq hZ hSt g0 hwf0 hbV0 hdV0 hbS0 hdS0 l r hvL hvR ihL
      ihR hc0
    have hle_lr := blastBVExpr_le (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r
    have hle_sh :=
      blastVarShiftAux_le stepConst (blastBVExpr
      (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).1
      (blastBVExpr g0 varSlices stepSlices l).2 (blastBVExpr
          (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).2
      (blastBVExpr (blastBVExpr g0 varSlices stepSlices l).1 varSlices stepSlices r).2.length
    have rl :=
      ihL hwf0 hbV0 hdV0 hbS0 hdS0 hvL (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le
      (aig_le_trans hle_lr hle_sh))) hc0)
    have hleL := blastBVExpr_le g0 varSlices stepSlices l
    have rr := ihR rl.1 (varSlicesBound_extend hleL hbV0) (varSlicesDenotes_extend hleL hbV0 hdV0)
      (varSlicesBound_extend hleL hbS0) (varSlicesDenotes_extend hleL hbS0 hdS0) hvR
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_sh)) hc0)
    have rsh :=
      blastVarShift_spec stepConst bvOp bvRec hRZ hRS hEq hZ hSt rr.1
      (sliceBound_extend hle_lr rl.2.1)
      rr.2.1 rl.2.2.1 rr.2.2.1 hc0
    exact ⟨rsh.1, rsh.2.1, rsh.2.2.1, rsh.2.2.2 σ _ _ (rl.2.2.2.extend hle_lr rl.2.1) rr.2.2.2⟩
  match e with
  | .var idx =>
    dsimp only [varsInBVExpr] at hvars; dsimp only [blastBVExpr, evalBVExpr, lookupBVVar]
    by_cases hlt : idx < xs.length
    · have hweq : (xs[idx]'hlt).1 = w := by
        simp only [List.length_map, hlt, ↓reduceIte, beq_iff_eq] at hvars
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
            Option.map_some, Option.getD_some] at hvars; exact hvars
      have hbIdx := hbV.2 idx (by simp [hlt]); have hdIdx := hdV.2 idx hlt
      have hlen : (varSlices.getD idx []).length = w := by
        rw [hbIdx.2, List.getElem_map]; exact hweq
      simp only [hbV.1, List.length_map, hlt, ↓reduceIte]
      refine ⟨hwf, hbIdx.1, hlen, ⟨hlen, fun i hi => ?_⟩⟩
      have hxget : xs.getD idx ⟨0, 0#0⟩ = xs[idx]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hxget, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
      exact hdIdx.2 i (by omega)
    · simp only [List.length_map, hlt, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hvars
      let pos := env.length - 1 - (idx - xs.length); have hpos : pos < env.length := by omega
      have hweq : (env[pos]'hpos).1 = w := by
        simpa [pos, List.getD_eq_getElem?_getD, hpos] using hvars.2
      have hbIdx := hbS.2 pos (by simp [hpos]); have hdIdx := hdS.2 pos hpos
      have hnotV : ¬ idx < varSlices.length := by rw [hbV.1, List.length_map]; exact hlt
      have hpos_eq : stepSlices.length - 1 - (idx - varSlices.length) = pos := by
        rw [hbS.1, List.length_map, hbV.1, List.length_map]
      have hlen : (stepSlices.getD pos []).length = w := by
        rw [hbIdx.2, List.getElem_map]; exact hweq
      simp only [hnotV, ↓reduceIte, hpos_eq]; refine ⟨hwf, hbIdx.1, hlen, ⟨hlen, fun i hi => ?_⟩⟩
      have heget : env.getD pos ⟨0, 0#0⟩ = env[pos]'hpos := by rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hpos, Option.getD_some]
      simp only [hlt, ↓reduceIte]
      change g.evalLit σ ((stepSlices.getD pos []).getD i 0) = ((env.getD pos ⟨0,
          0#0⟩).2.setWidth w).getLsbD i
      have hbit := hdIdx.2 i (by omega)
      rw [heget, BitVec.getLsbD_setWidth]; simp only [hi, decide_true, Bool.true_and]; exact hbit
  | .const val => have hc := blastConst_spec g val; exact ⟨hwf, hc.1, hc.2.1, hc.2.2 σ⟩
  | .extract start len e' =>
    have re := blastBVExpr_spec σ hwf hbV hdV hbS hdS e' hvars (by simpa [blastBVExpr] using hcap)
    have rex := blastExtract_spec start len re.2.1 re.2.2.1; exact ⟨re.1, rex.1, rex.2.1,
        rex.2.2 σ _ re.2.2.2⟩
  | .bin l op r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    have hgen :
        2 * ((blastBVBinOp w op
            (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1
            (blastBVExpr g varSlices stepSlices l).2
            (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2).1.A +
          1 + (blastBVBinOp w op
            (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1
            (blastBVExpr g varSlices stepSlices l).2
            (blastBVExpr (blastBVExpr g varSlices stepSlices l).1
              varSlices stepSlices r).2).1.nodes.size) < 4294967296 →
        let res := blastBVBinOp w op
          (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1
          (blastBVExpr g varSlices stepSlices l).2
          (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2
        res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
          SliceDenotes res.1 σ res.2 (evalBVExpr xs env (.bin l op r)) := by
      intro hcap0
      have hle_lr := blastBVExpr_le (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r
      have hle_op := blastBVBinOp_le w op
        (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).1
        (blastBVExpr g varSlices stepSlices l).2
        (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r).2
      have rl := blastBVExpr_spec σ hwf hbV hdV hbS hdS l hvars.1
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le
          (aig_le_trans hle_lr hle_op))) hcap0)
      have hleL := blastBVExpr_le g varSlices stepSlices l
      have rr := blastBVExpr_spec σ rl.1 (varSlicesBound_extend hleL hbV)
        (varSlicesDenotes_extend hleL hbV hdV) (varSlicesBound_extend hleL hbS)
        (varSlicesDenotes_extend hleL hbS hdS) r hvars.2
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_op)) hcap0)
      have rop := blastBVBinOp_spec w op rr.1 (sliceBound_extend hle_lr rl.2.1)
        rr.2.1 rl.2.2.1 rr.2.2.1 hcap0
      exact ⟨rop.1, rop.2.1, rop.2.2.1,
        rop.2.2.2 σ _ _ (rl.2.2.2.extend hle_lr rl.2.1) rr.2.2.2⟩
    revert hcap; unfold blastBVExpr; split
    · next r' val =>
      intro hcap
      by_cases hval : (val == 1#w) = true
      · simp only [hval, ↓reduceIte] at hcap ⊢
        obtain rfl : val = 1#w := beq_iff_eq.mp hval
        simp only [varsInBVExpr, Bool.and_eq_true] at hvars
        have hle_lr :=
          blastBVExpr_le (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r'
        have hle_sub := (blastAddAux_bound
          (blastBVExpr (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r').1 1
          (blastBVExpr g varSlices stepSlices l).2
          ((blastBVExpr (blastBVExpr g varSlices stepSlices l).1
            varSlices stepSlices r').2.map (· ^^^ 1))).1
        have rl := blastBVExpr_spec σ hwf hbV hdV hbS hdS l hvars.1
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le
            (aig_le_trans hle_lr hle_sub))) hcap)
        have hleL := blastBVExpr_le g varSlices stepSlices l
        have rr := blastBVExpr_spec σ rl.1 (varSlicesBound_extend hleL hbV)
          (varSlicesDenotes_extend hleL hbV hdV) (varSlicesBound_extend hleL hbS)
          (varSlicesDenotes_extend hleL hbS hdS) r' hvars.2.1
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_sub)) hcap)
        have rsub := blastSub_spec rr.1 (sliceBound_extend hle_lr rl.2.1)
          rr.2.1 rl.2.2.1 rr.2.2.1 hcap
        refine ⟨rsub.1, rsub.2.1, rsub.2.2.1, ?_⟩
        have hden := rsub.2.2.2 σ _ _ (rl.2.2.2.extend hle_lr rl.2.1) rr.2.2.2
        have heq : evalBVExpr xs env l - evalBVExpr xs env r' =
            evalBVExpr xs env (.bin l .add (.bin (.un .not r') .add (.const 1#w))) := by
          simp only [evalBVExpr, BVBinOp.eval, BVUnOp.eval]
          rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
        rw [heq] at hden; exact hden
      · simp only [Bool.eq_false_iff.mpr hval, Bool.false_eq_true, ↓reduceIte] at hcap ⊢
        simp only [varsInBVExpr, Bool.and_eq_true] at hvars
        let rlv := blastBVExpr g varSlices stepSlices l
        let rrv := blastBVExpr rlv.1 varSlices stepSlices r'
        let r1v := blastAdd rrv.1 (rrv.2.map (· ^^^ 1)) (blastConst w val)
        have hle_lr := blastBVExpr_le rlv.1 varSlices stepSlices r'
        have hle_a1 := (blastAddAux_bound rrv.1 0 (rrv.2.map (· ^^^ 1)) (blastConst w val)).1
        have hle_a2 := (blastAddAux_bound r1v.1 0 rlv.2 r1v.2).1
        have hle12 := aig_le_trans hle_a1 hle_a2
        have rl := blastBVExpr_spec σ hwf hbV hdV hbS hdS l hvars.1
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le
            (aig_le_trans hle_lr hle12))) hcap)
        have hleL := blastBVExpr_le g varSlices stepSlices l
        have rr := blastBVExpr_spec σ rl.1 (varSlicesBound_extend hleL hbV)
          (varSlicesDenotes_extend hleL hbV hdV) (varSlicesBound_extend hleL hbS)
          (varSlicesDenotes_extend hleL hbS hdS) r' hvars.2.1
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle12)) hcap)
        have hnotB : SliceBound rrv.1 (rrv.2.map (· ^^^ 1)) := by
          intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
          exact litBound_xor_one (rr.2.1 y hy)
        have hc := blastConst_spec rrv.1 val
        have ra1 := blastAdd_spec rr.1 hnotB hc.1
          (by simp only [List.length_map]; exact rr.2.2.1) hc.2.1
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_a2)) hcap)
        have ra2 := blastAdd_spec ra1.1 (sliceBound_extend (aig_le_trans hle_lr hle_a1) rl.2.1)
          ra1.2.1 rl.2.2.1 ra1.2.2.1 hcap
        refine ⟨ra2.1, ra2.2.1, ra2.2.2.1, ?_⟩
        have h1d := ra1.2.2.2 σ _ _ (sliceDenotes_map_not rr.2.2.2) (hc.2.2 σ)
        exact ra2.2.2.2 σ _ _ (rl.2.2.2.extend (aig_le_trans hle_lr hle_a1) rl.2.1) h1d
    · intro hcap; exact hgen hcap
  | .un op e' =>
    dsimp only [blastBVExpr] at hcap ⊢
    have hle_op :=
      blastBVUnOp_le w op (blastBVExpr g varSlices stepSlices e').1
      (blastBVExpr g varSlices stepSlices e').2
    have re :=
      blastBVExpr_spec σ hwf hbV hdV hbS hdS e' hvars (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (aig_size_le hle_op)) hcap)
    have rop := blastBVUnOp_spec w op re.1 re.2.1 re.2.2.1 hcap; exact ⟨rop.1, rop.2.1, rop.2.2.1,
        rop.2.2.2 σ _ re.2.2.2⟩
  | @BVExpr.append lWidth rWidth _ l r h =>
    subst h; simp only [varsInBVExpr, Bool.and_eq_true] at hvars; dsimp only [blastBVExpr] at hcap ⊢
    have hle_lr := blastBVExpr_le (blastBVExpr g varSlices stepSlices l).1 varSlices stepSlices r
    have rl :=
      blastBVExpr_spec σ hwf hbV hdV hbS hdS l hvars.1 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (aig_size_le hle_lr)) hcap)
    have hleL := blastBVExpr_le g varSlices stepSlices l
    have rr := blastBVExpr_spec σ rl.1 (varSlicesBound_extend hleL hbV)
      (varSlicesDenotes_extend hleL hbV hdV) (varSlicesBound_extend hleL hbS)
      (varSlicesDenotes_extend hleL hbS hdS) r hvars.2 hcap
    have hlB := sliceBound_extend hle_lr rl.2.1; have hlD := rl.2.2.2.extend hle_lr rl.2.1
    refine ⟨rr.1, fun x hx => ?_, (by simp [rr.2.2.1, rl.2.2.1]; omega),
      ⟨(by simp [rr.2.2.1, rl.2.2.1]; omega), fun i hi => ?_⟩⟩
    · simp only [List.mem_append] at hx; rcases hx with hx | hx; exact rr.2.1 x hx; exact hlB x hx
    · rw [getD_append, rr.2.2.1]; dsimp only [evalBVExpr]; rw [BitVec.getLsbD_append]
      by_cases hir : i < rWidth
      · simp only [hir, ↓reduceIte, rr.2.2.2.2 i hir]
      · simp only [hir, ↓reduceIte, hlD.2 (i - rWidth) (by omega)]
  | @BVExpr.replicate wSrc _ n e' h =>
    subst h
    have re := blastBVExpr_spec σ hwf hbV hdV hbS hdS e' hvars (by simpa [blastBVExpr] using hcap)
    have hlen : ((List.replicate n (blastBVExpr g varSlices stepSlices e').2).flatten).length =
        wSrc * n := by
      rw [List.length_flatten, List.map_replicate]
      have hsr : ∀ (k a : Nat), (List.replicate k a).sum = k * a := fun k a => by
        induction k with | zero => simp | succ k ihk => simp [List.replicate_succ, ihk,
            Nat.succ_mul, Nat.add_comm]
      rw [hsr, re.2.2.1, Nat.mul_comm]
    refine ⟨re.1, fun l hl => ?_, hlen, ⟨hlen, fun i hi => ?_⟩⟩
    · simp only [blastBVExpr, List.mem_flatten, List.mem_replicate] at hl; rcases hl with ⟨_, ⟨_,
      rfl⟩, hl⟩; exact re.2.1 l hl
    · have hflat : ∀ (k j : Nat), j < k * wSrc →
          ((List.replicate k (blastBVExpr g varSlices stepSlices e').2).flatten).getD j 0 =
            (blastBVExpr g varSlices stepSlices e').2.getD (j % wSrc) 0 := by
                intro k; induction k with
        | zero => intro j hj; simp at hj
        | succ k ihk =>
          intro j hj; simp only [List.replicate_succ, List.flatten_cons, getD_append, re.2.2.1]
          by_cases hjw : j < wSrc
          · simp only [hjw, ↓reduceIte, Nat.mod_eq_of_lt hjw]
          · simp only [hjw, ↓reduceIte]; rw [ihk (j - wSrc) (by rw [Nat.succ_mul] at hj; omega),
              ← Nat.mod_eq_sub_mod (Nat.le_of_not_lt hjw)]
      dsimp only [blastBVExpr, evalBVExpr]; rw [hflat n i (by rw [Nat.mul_comm]; exact hi)]
      have hws : 0 < wSrc := Nat.pos_of_ne_zero fun hw0 => by
        subst hw0; rw [Nat.zero_mul] at hi; exact Nat.not_lt_zero i hi
      rw [re.2.2.2.2 (i % wSrc) (Nat.mod_lt i hws), BitVec.getLsbD_replicate,
        BitVec.getLsbD_eq_getElem (Nat.mod_lt i hws)]
      simp [hi]
  | @BVExpr.shiftLeft m _ l r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    exact hsh (blastShlConst m) (· <<< ·) BitVec.shiftLeftRec
      (fun x y => by
        rw [BitVec.shiftLeftRec_zero]
        by_cases hy : y.getLsbD 0 <;> simp [hy, BitVec.and_twoPow])
      (fun x y k => by
        rw [BitVec.shiftLeftRec_succ]
        by_cases hy : y.getLsbD (k + 1) <;> simp [hy, BitVec.and_twoPow])
      (fun _ => BitVec.shiftLeft_eq_shiftLeftRec) (fun _ => BitVec.shiftLeft_zero _)
      (fun k hk {_ _} hxs hxlen => let rs := blastShlConst_spec (k := 2 ^ k) hxs hxlen
        ⟨rs.1, rs.2.1, fun σ' v hv => by simpa [BitVec.toNat_twoPow_of_lt hk] using rs.2.2 σ' v hv⟩)
      hwf hbV hdV hbS hdS l r hvars.1 hvars.2
      (fun {_} h1 h2 h3 h4 h5 h6 h7 => blastBVExpr_spec σ h1 h2 h3 h4 h5 l h6 h7)
      (fun {_} h1 h2 h3 h4 h5 h6 h7 => blastBVExpr_spec σ h1 h2 h3 h4 h5 r h6 h7)
      (by simpa [blastBVExpr] using hcap)
  | @BVExpr.shiftRight m _ l r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    exact hsh (blastLshrConst m) (· >>> ·) BitVec.ushiftRightRec
      (fun x y => by
        rw [BitVec.ushiftRightRec_zero]
        by_cases hy : y.getLsbD 0 <;> simp [hy, BitVec.and_twoPow])
      (fun x y k => by
        rw [BitVec.ushiftRightRec_succ]
        by_cases hy : y.getLsbD (k + 1) <;> simp [hy, BitVec.and_twoPow])
      (fun _ => BitVec.shiftRight_eq_ushiftRightRec) (fun _ => BitVec.ushiftRight_zero _)
      (fun k hk {_ _} hxs hxlen => let rs := blastLshrConst_spec (k := 2 ^ k) hxs hxlen
        ⟨rs.1, rs.2.1, fun σ' v hv => by simpa [BitVec.toNat_twoPow_of_lt hk] using rs.2.2 σ' v hv⟩)
      hwf hbV hdV hbS hdS l r hvars.1 hvars.2
      (fun {_} h1 h2 h3 h4 h5 h6 h7 => blastBVExpr_spec σ h1 h2 h3 h4 h5 l h6 h7)
      (fun {_} h1 h2 h3 h4 h5 h6 h7 => blastBVExpr_spec σ h1 h2 h3 h4 h5 r h6 h7)
      (by simpa [blastBVExpr] using hcap)
  | @BVExpr.arithShiftRight m _ l r =>
    simp only [varsInBVExpr, Bool.and_eq_true] at hvars
    exact hsh (blastAshrConst m) BitVec.sshiftRight' BitVec.sshiftRightRec
      (fun x y => by
        rw [BitVec.sshiftRightRec_zero_eq]
        by_cases hy : y.getLsbD 0 <;> simp [hy, BitVec.and_twoPow, BitVec.sshiftRight'])
      (fun x y k => by
        rw [BitVec.sshiftRightRec_succ_eq]
        by_cases hy : y.getLsbD (k + 1) <;> simp [hy, BitVec.and_twoPow, BitVec.sshiftRight'])
      (fun _ x y => by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        exact BitVec.sshiftRight_eq_sshiftRightRec x y)
      (fun x => by simp [BitVec.sshiftRight'])
      (fun k hk {_ _} hxs hxlen => let rs := blastAshrConst_spec (k := 2 ^ k) hxs hxlen
        ⟨rs.1, rs.2.1, fun σ' v hv => by
          simpa [BitVec.sshiftRight', BitVec.toNat_twoPow_of_lt hk] using rs.2.2 σ' v hv⟩)
      hwf hbV hdV hbS hdS l r hvars.1 hvars.2
      (fun {_} h1 h2 h3 h4 h5 h6 h7 => blastBVExpr_spec σ h1 h2 h3 h4 h5 l h6 h7)
      (fun {_} h1 h2 h3 h4 h5 h6 h7 => blastBVExpr_spec σ h1 h2 h3 h4 h5 r h6 h7)
      (by simpa [blastBVExpr] using hcap)

private theorem evalBVSteps_widths (xs : List (Σ w, BitVec w)) (steps : List (Σ w, BVExpr w)) :
    (evalBVSteps xs steps).map Sigma.fst = bvStepsWidths steps := by
  induction steps with | nil => rfl | cons _ _ ih => simp [evalBVSteps, bvStepsWidths, ih]

private theorem blastBVSteps_le (g : Aig) (varSlices : List (List UInt32)) (steps : List (Σ w,
    BVExpr w)) :
    g ≤ (blastBVSteps g varSlices steps).1 := by
  induction steps generalizing g with
  | nil => exact aig_le_refl g
  | cons hd rest ih => exact aig_le_trans (ih g) (blastBVExpr_le _ _ _ hd.2)

private theorem blastBVSteps_spec (σ : Nat → Bool) {g : Aig} (hwf : g.Wf)
    {varSlices : List (List UInt32)} {xs : List (Σ w, BitVec w)}
    (hbV : VarSlicesBound g varSlices (xs.map Sigma.fst)) (hdV : VarSlicesDenotes g σ varSlices xs)
    (steps : List (Σ w, BVExpr w)) (hvars : varsInBVSteps (xs.map Sigma.fst) steps = true)
    (hcap : 2 * ((blastBVSteps g varSlices steps).1.A + 1 +
        (blastBVSteps g varSlices steps).1.nodes.size) < 4294967296) :
    let res := blastBVSteps g varSlices steps
    res.1.Wf ∧ VarSlicesBound res.1 res.2 (bvStepsWidths steps) ∧ VarSlicesDenotes res.1 σ res.2
        (evalBVSteps xs steps) := by
  induction steps generalizing g with
  | nil => exact ⟨hwf, ⟨rfl, fun _ hi => by simp [bvStepsWidths] at hi⟩, ⟨rfl, fun _ hi => by
    simp [evalBVSteps] at hi⟩⟩
  | cons hd rest ih =>
    rcases hd with ⟨w, e⟩; simp only [varsInBVSteps, Bool.and_eq_true] at hvars;
      dsimp only [blastBVSteps] at hcap ⊢
    have hle_cur :=
      blastBVExpr_le (blastBVSteps g varSlices rest).1 varSlices (blastBVSteps g varSlices rest).2 e
    have rr :=
      ih hwf hbV hdV hvars.2 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_cur)) hcap)
    have hleR := blastBVSteps_le g varSlices rest
    have hbSR : VarSlicesBound (blastBVSteps g varSlices rest).1 (blastBVSteps g varSlices rest).2
        ((evalBVSteps xs rest).map Sigma.fst) := by rw [evalBVSteps_widths]; exact rr.2.1
    have hvarsE : varsInBVExpr (xs.map Sigma.fst) ((evalBVSteps xs rest).map Sigma.fst) e = true :=
      by
      rw [evalBVSteps_widths]; exact hvars.1
    have re :=
      blastBVExpr_spec σ rr.1 (varSlicesBound_extend hleR hbV)
      (varSlicesDenotes_extend hleR hbV hdV)
      hbSR rr.2.2 e hvarsE hcap
    refine ⟨re.1, ⟨by simp [bvStepsWidths, rr.2.1.1], fun i hi => ?_⟩, ⟨by simp [evalBVSteps,
        rr.2.2.1], fun i hi => ?_⟩⟩
    · cases i with
      | zero => exact ⟨re.2.1, by simpa [bvStepsWidths] using re.2.2.1⟩
      | succ j => simpa [bvStepsWidths, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using
          (varSlicesBound_extend hle_cur rr.2.1).2 j (by simpa [bvStepsWidths] using hi)
    · cases i with
      | zero => exact re.2.2.2
      | succ j => exact (varSlicesDenotes_extend hle_cur hbSR rr.2.2).2 j (by
        simpa [evalBVSteps] using hi)

private theorem mkVarVals_widths (σ : Nat → Bool) (base : Nat) (ws : List Nat) :
    (mkVarVals σ base ws).map Sigma.fst = ws := by
        induction ws generalizing base with | nil => rfl | cons w ws ih => simp [mkVarVals, ih]

private theorem mkVarSlices_spec (σ : Nat → Bool) (g : Aig) (base : Nat) (ws : List Nat)
    (hbase : 1 ≤ base) (hle : base + ws.sum ≤ g.A + 1) (hcap : 2 * g.A < 4294967296) :
    VarSlicesBound g (mkVarSlices base ws) ws ∧ VarSlicesDenotes g σ (mkVarSlices base ws)
        (mkVarVals σ base ws) := by
  induction ws generalizing base with
  | nil => exact ⟨⟨rfl, fun _ hi => by simp at hi⟩, ⟨rfl, fun _ hi => by simp [mkVarVals] at hi⟩⟩
  | cons w ws ih =>
    have hrec := ih (base + w) (by omega) (by simp at hle ⊢; omega)
    have hheadB : SliceBound g (varAtoms base w) ∧ (varAtoms base w).length = w := by
      refine ⟨fun l hl => ?_, by simp [varAtoms]⟩
      simp only [varAtoms, List.mem_map, List.mem_range] at hl; rcases hl with ⟨i, hi, rfl⟩
      have h2 : (UInt32.ofNat (2 * (base + i))).toNat = 2 * (base + i) := by
        simp only [List.sum_cons] at hle; simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by
          omega : 2 * (base + i) < 4294967296)]
      simp only [LitBound]; rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
        show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      simp only [List.sum_cons] at hle; omega
    have hheadD : SliceDenotes g σ (varAtoms base w) (evalVar σ base w) := by
      refine ⟨hheadB.2, fun i hi => ?_⟩
      simp only [varAtoms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some, Aig.evalLit]
      have h2 : (UInt32.ofNat (2 * (base + i))).toNat = 2 * (base + i) := by
        simp only [List.sum_cons] at hle; simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by
          omega : 2 * (base + i) < 4294967296)]
      have hpar : (UInt32.ofNat (2 * (base + i)) &&& 1) = 0 := by
        apply congrArg UInt32.ofBitVec; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofNat (2 * (base + i)) &&& 1).toNat = (0 : UInt32).toNat
        rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl,
            show (0 : UInt32).toNat = 0 from rfl,
          Nat.and_one_is_mod, h2]; omega
      have hsh : (UInt32.ofNat (2 * (base + i)) >>> 1).toNat = base + i := by
        rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
            show 1 % 32 = 1 from rfl,
          Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      simp only [hpar, hsh, evalVar, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
            Option.getD_some]
      cases hbi : base + i with
      | zero => omega
      | succ m =>
        rw [Aig.evalNode_atom g σ (n := m + 1) (by omega)
          (by simp only [List.sum_cons] at hle; omega)]
        simp
    refine ⟨⟨by simp [mkVarSlices, hrec.1.1], fun i hi => ?_⟩, ⟨by simp [mkVarSlices, mkVarVals,
        hrec.2.1], fun i hi => ?_⟩⟩
    · cases i with
      | zero => exact hheadB
      | succ j => simpa [mkVarSlices, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] using hrec.1.2 j (by simpa using hi)
    · cases i with
      | zero => exact hheadD
      | succ j =>
        have hj : j < (mkVarVals σ (base + w) ws).length := by simpa [mkVarVals] using hi
        exact hrec.2.2 j hj

private theorem envBitsAux_slot (pref : List (Σ w, BitVec w)) (w0 : Nat) (v0 : BitVec w0)
    (tl : List (Σ w, BitVec w)) (i : Nat) (hi : i < w0) :
    envBitsAux (pref ++ ⟨w0, v0⟩ :: tl) ((pref.map Sigma.fst).sum + i) = v0.getLsbD i := by
  induction pref with
  | nil => simp [envBitsAux, hi]
  | cons hd rest ih =>
    rcases hd with ⟨w1, v1⟩
    simp only [List.cons_append, List.map_cons, List.sum_cons, envBitsAux, Nat.add_assoc,
      show ¬ (w1 + ((rest.map Sigma.fst).sum + i) < w1) by omega, ↓reduceIte,
      show w1 + ((rest.map Sigma.fst).sum + i) - w1 = (rest.map Sigma.fst).sum + i by omega]
    exact ih

private theorem mkVarVals_envBits (xs pref : List (Σ w, BitVec w)) :
    mkVarVals (envBits (pref ++ xs)) (1 + (pref.map Sigma.fst).sum) (xs.map Sigma.fst) = xs := by
  induction xs generalizing pref with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w0, v0⟩
    have hv : evalVar (envBits (pref ++ ⟨w0, v0⟩ :: tl)) (1 + (pref.map Sigma.fst).sum) w0 = v0 :=
      by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [evalVar, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
          List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
      rw [show 1 + (pref.map Sigma.fst).sum + i = ((pref.map Sigma.fst).sum + i) + 1 by omega,
          envBits]
      exact envBitsAux_slot pref w0 v0 tl i hi
    have hrec := ih (pref ++ [(⟨w0, v0⟩ : Σ w, BitVec w)])
    have hsum : 1 + ((pref ++ [(⟨w0, v0⟩ : Σ w, BitVec w)]).map Sigma.fst).sum =
        1 + (pref.map Sigma.fst).sum + w0 := by
      simp [List.map_append, List.sum_append, Nat.add_assoc]
    rw [hsum] at hrec; rw [List.append_assoc] at hrec
    simp only [List.cons_append, List.nil_append] at hrec
    dsimp only [List.map]; rw [mkVarVals, hv, hrec]

public section

/-- Fast-capacity DAG soundness bridge using algebraic `dagSizeBound` (`0` kernel AIG reduction). -/
theorem arisca_wasm_sound_bv_dag_fast (p : BVDagProg) (hw1 : 1 ≤ p.width) (hw128 : p.width ≤ 128)
    (xs : List (Σ w, BitVec w)) (hxs : xs.map Sigma.fst = p.varWidths) (hvars : p.varsIn = true)
    (hcap : 2 * p.dagSizeBound < 4294967296)
    (hprop : ariscaCircuitProp 2#32
      (ariscaAigOfBitblast (blastBVDag p).1 ((blastBVDag p).2.1 ++ (blastBVDag p).2.2))) :
    evalBVExpr xs (evalBVSteps xs p.steps) p.lhs =
      evalBVExpr xs (evalBVSteps xs p.steps) p.rhs := by
  have hcapAig : 2 * ((blastBVDag p).1.A + 1 + (blastBVDag p).1.nodes.size) < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (blastBVDag_size_le p hvars)) hcap
  have hvars' := hvars; simp only [BVDagProg.varsIn, Bool.and_eq_true] at hvars'
  rcases hvars' with ⟨⟨hvs, hvl⟩, hvr⟩
  let g0 : Aig := { A := p.varWidths.sum, nodes := #[] }; have hwf0 : g0.Wf := fun _ h => by
    simp [g0] at h
  let varSlices := mkVarSlices 1 p.varWidths
  have hleR := blastBVExpr_le (blastBVExpr (blastBVSteps g0 varSlices p.steps).1 varSlices
    (blastBVSteps g0 varSlices p.steps).2 p.lhs).1 varSlices
        (blastBVSteps g0 varSlices p.steps).2 p.rhs
  have hleL :=
    blastBVExpr_le (blastBVSteps g0 varSlices p.steps).1 varSlices
    (blastBVSteps g0 varSlices p.steps).2 p.lhs
  have hcapS := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hleL hleR)))
    (by simpa [blastBVDag, g0, varSlices] using hcapAig)
  have hcapL := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hleR))
    (by simpa [blastBVDag, g0, varSlices] using hcapAig)
  have hcapA : 2 * g0.A < 4294967296 := by
    dsimp only [BVDagProg.dagSizeBound] at hcap; dsimp only [g0]; omega
  have rDag (s : Nat → Bool) : (blastBVDag p).1.Wf ∧
      SliceDenotes (blastBVDag p).1 s (blastBVDag p).2.1
        (evalBVExpr (mkVarVals s 1 p.varWidths) (evalBVSteps
            (mkVarVals s 1 p.varWidths) p.steps) p.lhs) ∧
      SliceDenotes (blastBVDag p).1 s (blastBVDag p).2.2
        (evalBVExpr (mkVarVals s 1 p.varWidths) (evalBVSteps
            (mkVarVals s 1 p.varWidths) p.steps) p.rhs) := by
    have hv := mkVarSlices_spec s g0 1 p.varWidths (Nat.le_refl 1) (by dsimp only [g0]; omega) hcapA
    have hbV : VarSlicesBound g0 varSlices ((mkVarVals s 1 p.varWidths).map Sigma.fst) := by
      rw [mkVarVals_widths]; exact hv.1
    have rs := blastBVSteps_spec s hwf0 hbV hv.2 p.steps (by rw [mkVarVals_widths]; exact hvs) hcapS
    have hleS := blastBVSteps_le g0 varSlices p.steps
    have hbS : VarSlicesBound (blastBVSteps g0 varSlices p.steps).1
        (blastBVSteps g0 varSlices p.steps).2
        ((evalBVSteps (mkVarVals s 1 p.varWidths) p.steps).map Sigma.fst) := by
      rw [evalBVSteps_widths]; exact rs.2.1
    have rl :=
      blastBVExpr_spec s rs.1 (varSlicesBound_extend hleS hbV)
      (varSlicesDenotes_extend hleS hbV hv.2)
      hbS rs.2.2 p.lhs (by rw [mkVarVals_widths, evalBVSteps_widths]; exact hvl) hcapL
    have rr := blastBVExpr_spec s rl.1 (varSlicesBound_extend (aig_le_trans hleS hleL) hbV)
      (varSlicesDenotes_extend (aig_le_trans hleS hleL) hbV hv.2)
      (varSlicesBound_extend hleL hbS) (varSlicesDenotes_extend hleL hbS rs.2.2) p.rhs
      (by rw [mkVarVals_widths, evalBVSteps_widths]; exact hvr)
      (by simpa [blastBVDag, g0, varSlices] using hcapAig)
    exact ⟨rr.1, rl.2.2.2.extend hleR rl.2.1, rr.2.2.2⟩
  have heq := bitblast_to_arisca_full_solve_and_check_sound (rDag (envBits xs)).1 hw1 hw128
    (fun s => (rDag s).2.1) (fun s => (rDag s).2.2) hprop (envBits xs)
  have hmv : mkVarVals (envBits xs) 1 p.varWidths = xs := by
    rw [← hxs]; exact mkVarVals_envBits xs []
  simpa [hmv] using heq

/-- Step congruence for incrementally equating `evalBVSteps xs prog` with a `BitVec` env. -/
theorem evalBVSteps_cons_step {xs : List (Σ w, BitVec w)} {w : Nat} {e : BVExpr w}
    {rest : List (Σ w, BVExpr w)} {env : List (Σ w, BitVec w)} {val : BitVec w}
    (hp : evalBVSteps xs rest = env) (hv : evalBVExpr xs env e = val) :
    evalBVSteps xs (⟨w, e⟩ :: rest) = ⟨w, val⟩ :: env := by simp only [evalBVSteps, hp, hv]

/-- Lookup congruence for primary input `.var idx` (`idx < xs.length`). -/
theorem bvPrimaryVar_evalEnv_eq {xs env : List (Σ w, BitVec w)} {idx w : Nat} {val : BitVec w}
    (hlt : idx < xs.length) (hget : xs.getD idx ⟨0, 0#0⟩ = ⟨w, val⟩) :
    evalBVExpr xs env (.var idx : BVExpr w) = val := by
  simp only [evalBVExpr, lookupBVVar, hlt, ↓reduceIte]; rw [hget]; simp

/-- Lookup congruence for shared DAG step `.var (nVars + s)` (`nVars = xs.length`). -/
theorem bvDagVar_evalEnv_eq {xs env : List (Σ w, BitVec w)} {s nVars w : Nat} {val : BitVec w}
    (hn : nVars = xs.length) (hget : env.getD (env.length - 1 - s) ⟨0, 0#0⟩ = ⟨w, val⟩) :
    evalBVExpr xs env (.var (nVars + s) : BVExpr w) = val := by
  subst hn; simp only [evalBVExpr, lookupBVVar, show ¬ xs.length + s < xs.length by omega,
    ↓reduceIte]
  rw [Nat.add_sub_cancel_left, hget]; simp

/-- Congruence helpers for Option-A `BVExpr` reflection without `bv_normalize`. -/
theorem sub_eq_add_not_add_one (w : Nat) (a b : BitVec w) : a - b = a + (~~~b + 1#w) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]

theorem neg_eq_not_add_one (w : Nat) (a : BitVec w) : -a = ~~~a + 1#w :=
  BitVec.neg_eq_not_add a

theorem setWidth_gt_eq_append (w0 w : Nat) (h : w0 < w) (x : BitVec w0)
    (heq : (w - w0) + w0 = w := by omega) :
    BitVec.setWidth w x = heq ▸ (0#(w - w0) ++ x) := by
  have gen : ∀ m (hm : m + w0 = w), BitVec.setWidth w x = hm ▸ (0#m ++ x) := by
    intro m hm; cases hm; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases hiw : i < w0
    · simp [hi, hiw]
    · simp [hi, hiw, BitVec.getLsbD_of_ge x i (by omega)]
  exact gen (w - w0) heq

theorem signExtend_gt_eq_append (w0 w : Nat) (h0 : 0 < w0) (h : w0 < w) (x : BitVec w0)
    (heq : 1 * (w - w0) + w0 = w := by omega) :
    BitVec.signExtend w x =
      heq ▸ (BitVec.replicate (w - w0) (BitVec.extractLsb' (w0 - 1) 1 x) ++ x) := by
  have gen : ∀ m (hm : 1 * m + w0 = w), m ≠ 0 →
      BitVec.signExtend w x = hm ▸ (BitVec.replicate m (BitVec.extractLsb' (w0 - 1) 1 x) ++ x) := by
    intro m hm hm0; cases hm; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_append]
    by_cases hiw : i < w0
    · simp [hiw]; intro _; omega
    · simp only [hi, decide_true, Bool.true_and, hiw, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_replicate, BitVec.getLsbD_extractLsb']
      simp [Nat.mod_one, show i - w0 < m by omega,
        BitVec.getLsbD_eq_getElem (by omega : w0 - 1 < w0)]
  exact gen (w - w0) heq (by omega)

theorem shiftLeft_nat_eq_bv (w k : Nat) (hk : k < w) (x : BitVec w) :
    x <<< k = x <<< BitVec.ofNat w k := by
  have hpow : k < 2 ^ w := Nat.lt_trans hk Nat.lt_two_pow_self
  rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]

theorem ushiftRight_nat_eq_bv (w k : Nat) (hk : k < w) (x : BitVec w) :
    x >>> k = x >>> BitVec.ofNat w k := by
  have hpow : k < 2 ^ w := Nat.lt_trans hk Nat.lt_two_pow_self
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]

theorem shiftLeft_nat_ge_zero (w k : Nat) (hk : w ≤ k) (x : BitVec w) : x <<< k = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_shiftLeft, show i < k by omega]

theorem ushiftRight_nat_ge_zero (w k : Nat) (hk : w ≤ k) (x : BitVec w) : x >>> k = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge x (k + i) (by omega)

end

#assert_std3 varSlicesBound_extend
#assert_std3 varSlicesDenotes_extend
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``blastClzAux_bound, ``blastCpopAux_bound, ``blastVarShiftAux_bound, ``blastBVBinOp_bound,
  ``blastBVUnOp_bound, ``blastVarShift_bound, ``blastBVExpr_bound, ``mkVarSlices_len_le,
  ``blastBVSteps_bound, ``blastBVDag_size_le, ``blastClz_spec, ``blastCpop_spec,
  ``blastVarShiftAux_le, ``blastVarShift_spec, ``blastBVBinOp_le, ``blastBVUnOp_le,
  ``blastBVBinOp_spec, ``blastBVUnOp_spec, ``blastBVExpr_le, ``blastBVExpr_spec,
  ``evalBVSteps_widths, ``blastBVSteps_le, ``blastBVSteps_spec, ``mkVarVals_widths,
  ``mkVarSlices_spec, ``envBitsAux_slot, ``mkVarVals_envBits, ``arisca_wasm_sound_bv_dag_fast,
  ``evalBVSteps_cons_step, ``bvPrimaryVar_evalEnv_eq, ``bvDagVar_evalEnv_eq,
  ``sub_eq_add_not_add_one, ``neg_eq_not_add_one, ``setWidth_gt_eq_append,
  ``signExtend_gt_eq_append, ``shiftLeft_nat_eq_bv, ``ushiftRight_nat_eq_bv,
  ``shiftLeft_nat_ge_zero, ``ushiftRight_nat_ge_zero]

end LeanQbeTest.T.WasmAriscaBVCore
