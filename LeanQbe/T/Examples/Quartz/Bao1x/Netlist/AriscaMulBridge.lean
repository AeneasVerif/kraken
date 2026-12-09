/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Native.AriscaWasm
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Examples.Native.AriscaWasm
meta import LeanQbe.T.Examples.Native.AriscaWasmShipped
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.StepMiter

/-!
# Arch-Free `shippedAriscaWasmUnit` AIG-Pair & Unconditional `MulStage1` Bridge
(`AriscaMulBridge`)

Zero external CLI binaries, zero Amd64/Arm64 imports, strictly `<= std3` (`0` custom axioms):

1. **Deterministic DAG-Shared AIG-Pair → `BVP1` Encoder (`encodeAigPairToBvp1`):**
   Encodes any combinational (`L = 0`) `AigerSeq` pair `(gA, gB)` with matching `I` and
   `O = ew ∈ [1, 128]` into a canonical `BVP1` program representing `BNot (Eq lhs rhs)` with
   closed-form literal-to-node addressing (literal `l` of `gA` lives at node `l`; literal `l` of
   `gB` lives at `rightLitNode nI gA.A l`).
2. **Symbolic `<= std3` Soundness Bridge (`aigPair_evalComb_eq_of_ariscaWasmPost`):**
   Lifts any `ariscaWasmPost` (`rc = 20#64`) returned by `LeanQbe.Attest.runExec` / `runExecBatch`
   over `shippedAriscaProc` (`shippedAriscaWasmUnit`, `425` fns) directly into
   `∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv` (zero kernel `BVP1` parsing).
3. **Unconditional `132`-FF `MulStage1` Congruence (`mulStage1_uncond_equiv_of_lanes_and_shell`,
   `mulStage1_evalComb_congr_of_lanes_and_shell`):**
   Composes the `4` `16×16` partial-product lane equalities (`ll_32`, `lh_34`, `hl_34`, `hh_32`,
   discharged in `~171.5 ms` total via `shippedAriscaProc` Tier 1) with the unconditional `132`-FF
   clock/enable/reset shell equality (discharged via `cecFdProc`) to obtain unconditional
   `∀ inp st, next_gold = next_impl` across all states without `rs1 = rs2 = 0` or `wb.valid = 0`
   restrictions.
4. **Reusable `runExec` / `runExecBatch` Tactics (`jit_arisca_aig_pair`, `jit_arisca_aig_pairs`):**
   Wrap `LeanQbe.Attest.runExec` / `runExecBatch` on `shippedAriscaProc` (exposing
   `unit := shippedAriscaWasmUnit` directly so `unitConst?` resolves `@[native_realization]
   shippedAriscaRealX64`).
-/

set_option autoImplicit false

namespace AriscaMulBridge

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped

/-! ## 1. Closed Arch-Free `shippedAriscaProc` (Direct `shippedAriscaWasmUnit` Binding) -/

@[expose] public section

/-- Closed `NativeProc` for `shippedAriscaWasmUnit` at arbitrary `(wmemCap, workCap)`, exposing
`unit := shippedAriscaWasmUnit` directly so `LeanQbe.Attest.runExec` discovers
`@[native_realization] shippedAriscaRealX64` (and `@[interp_realization] shippedAriscaInterpReal`).
-/
def shippedAriscaProc (wmemCap workCap : Nat) : NativeProc where
  unit := shippedAriscaWasmUnit
  fn := "bv_solve_bytes_arisca_native"
  abi := ariscaWasmAbi wmemCap workCap
  dom := ariscaWasmDom wmemCap workCap
  post := ariscaWasmPost
  spec := shippedAriscaWasm_callSpec wmemCap workCap

def shippedAriscaProcTier0 : NativeProc := shippedAriscaProc tier0WmemCap tier0WorkCap
def shippedAriscaProcTier1 : NativeProc := shippedAriscaProc tier1WmemCap tier1WorkCap
def shippedAriscaProcTier2 : NativeProc := shippedAriscaProc tier2WmemCap tier2WorkCap

/-! ## 2. Deterministic DAG-Shared AIG-Pair → `BVP1` Word Encoder -/

/-- Shift a literal of the right-hand AIG `gB` (`I = nI`) past `gA`'s `2 * gA.A` gate nodes. -/
def rightLitNode (nI nGA : Nat) (l : UInt32) : Nat :=
  if l.toNat < 2 * (nI + 1) then l.toNat else l.toNat + 2 * nGA

/-- Emit the `2 * nI` variable table words `[0, 1, 1, 1, ..., nI - 1, 1]`. -/
def emitVarTableAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, i => i :: 1 :: emitVarTableAux k (i + 1)

/-- Emit `opVar` + `opNot` node pairs for PIs `i .. i + k - 1` (nodes `2 + 2*i` and `3 + 2*i`). -/
def emitPiNodesAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, i =>
    BVProgInit.opVar :: 1 :: i :: 0 :: 0 ::
    BVProgInit.opNot :: 1 :: (2 + 2 * i) :: 0 :: 0 ::
    emitPiNodesAux k (i + 1)

/-- Emit `opAnd` + `opNot` node pairs for a list of AND gates starting at node index `base`. -/
def emitGateNodesAux (mapLit : UInt32 → Nat) : Nat → List (UInt32 × UInt32) → List Nat
  | _, [] => []
  | base, (la, lb) :: rest =>
    BVProgInit.opAnd :: 1 :: mapLit la :: mapLit lb :: 0 ::
    BVProgInit.opNot :: 1 :: base :: 0 :: 0 ::
    emitGateNodesAux mapLit (base + 2) rest

/-- Emit a left-nested LSB-first `opAppend` chain over output literal nodes `outs` starting at
width `accW` with current accumulator node `accNode` and next fresh node index `nextIdx`.
Returns `(appendedWords, finalNodeIdx, finalNextIdx)`. -/
def emitOutChainAux (mapLit : UInt32 → Nat) :
    Nat → Nat → Nat → List UInt32 → List Nat × Nat × Nat
  | accNode, _, nextIdx, [] => ([], accNode, nextIdx)
  | accNode, accW, nextIdx, l :: rest =>
    let w' := accW + 1
    let ws := [BVProgInit.opAppend, w', mapLit l, accNode, 0]
    let (restWs, finNode, finNext) := emitOutChainAux mapLit nextIdx w' (nextIdx + 1) rest
    (ws ++ restWs, finNode, finNext)

/-- Canonical `BVP1` word stream for combinational AIG pair `(gA, gB)` (`L = 0`, `gA.I = gB.I`,
`gA.O = gB.O = ew ∈ [1, 128]`), encoding `BNot (Eq lhs rhs)` over shared 1-bit variables. -/
def encodeAigPairToBvp1 (gA gB : AigerSeq) : Option (List Nat) :=
  if gA.L != 0 || gB.L != 0 || gA.I != gB.I || gA.O != gB.O ||
     gA.O == 0 || gA.O > 128 ||
     gA.outs.size != gA.O || gB.outs.size != gB.O ||
     gA.ands.size != gA.A || gB.ands.size != gB.A then
    none
  else
    let nI := gA.I
    let baseA := 2 * (nI + 1)
    let baseB := baseA + 2 * gA.A
    let baseOutA := baseB + 2 * gB.A
    let mapA : UInt32 → Nat := fun l => l.toNat
    let mapB : UInt32 → Nat := rightLitNode nI gA.A
    match gA.outs.toList, gB.outs.toList with
    | lA0 :: restA, lB0 :: restB =>
      let (wsOutA, lhsNode, next1) := emitOutChainAux mapA (mapA lA0) 1 baseOutA restA
      let (wsOutB, rhsNode, next2) := emitOutChainAux mapB (mapB lB0) 1 next1 restB
      let eqNode := next2
      let rootNode := next2 + 1
      let nNodes := next2 + 2
      if nNodes ≥ BVProgInit.u32Bound || nI ≥ BVProgInit.u32Bound then none
      else
        let hdr :=
          [ BVProgInit.bvpMagic, BVProgInit.bvpVersion
          , nI, nNodes, 2, rootNode, 0, 0 ]
        let vars := emitVarTableAux nI 0
        let cwords := [0, 1]
        let constNodes :=
          [ BVProgInit.opConst, 1, 0, 0, 0
          , BVProgInit.opConst, 1, 1, 0, 0 ]
        let piNodes := emitPiNodesAux nI 0
        let gateNodesA := emitGateNodesAux mapA baseA gA.ands.toList
        let gateNodesB := emitGateNodesAux mapB baseB gB.ands.toList
        let tailNodes :=
          [ BVProgInit.opEq, 1, lhsNode, rhsNode, 0
          , BVProgInit.opBNot, 1, eqNode, 0, 0 ]
        some (hdr ++ vars ++ cwords ++ constNodes ++ piNodes ++
              gateNodesA ++ gateNodesB ++ wsOutA ++ wsOutB ++ tailNodes)
    | _, _ => none

/-- `SizedBytes` `BVP1` pack for `ws : List Nat` via balanced-split `bvWordsEncodeSplit`. -/
def bvp1WordsSized (ws : List Nat) : SizedBytes :=
  ⟨4 * ws.length, bvWordsEncodeSplit ws⟩

/-- Attested `BVP1` combinational equivalence pack witness extracted directly from
`ariscaWasmPost` (`rc = 20#64`, zero kernel `BVP1` parsing). -/
def AttestedBvp1PairPack (sb : SizedBytes) : Prop :=
  ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse sb.toList = some prog → prog.Unsat

/-- Build a `BVProgInit.Assignment` mapping every variable `i` to 1-bit `BitVec.ofBool (iv i)`. -/
def assignOfBoolEnv (iv : Nat → Bool) (n : Nat) : BVProgInit.Assignment :=
  let rec build (lo len : Nat) : BVProgInit.Assignment :=
    match len with
    | 0 => .leaf ⟨BitVec.ofBool (iv lo)⟩
    | 1 => .leaf ⟨BitVec.ofBool (iv lo)⟩
    | m + 2 =>
      let half := (m + 2) / 2
      .branch (lo + half) (build lo half) (build (lo + half) (m + 2 - half))
  build 0 n

end

/-! ## 3. Symbolic `<= std3` Soundness Proof of `encodeAigPairToBvp1` -/

public section

private theorem assignOfBoolEnv_build_get (iv : Nat → Bool) :
    ∀ (len lo i : Nat), lo ≤ i → i < lo + len →
      (assignOfBoolEnv.build iv lo len).get i = ⟨BitVec.ofBool (iv i)⟩ := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo i hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      have : i = lo := by omega
      subst this
      unfold assignOfBoolEnv.build Lean.RArray.get
      rfl
    | m + 2 =>
      have hhalf : (m + 2) / 2 < m + 2 := by omega
      have hrem : m + 2 - (m + 2) / 2 < m + 2 := by omega
      by_cases hlt : i < lo + (m + 2) / 2
      · have hble : (lo + (m + 2) / 2).ble i = false := by
          cases h : (lo + (m + 2) / 2).ble i
          · rfl
          · have := Nat.ble_eq.mp h; omega
        have hstep : (assignOfBoolEnv.build iv lo (m + 2)).get i =
            (assignOfBoolEnv.build iv lo ((m + 2) / 2)).get i := by
          conv => lhs; unfold assignOfBoolEnv.build; unfold Lean.RArray.get
          dsimp only
          rw [hble]
        rw [hstep]
        exact ih _ hhalf lo i hlo hlt
      · have hble : (lo + (m + 2) / 2).ble i = true := Nat.ble_eq.mpr (by omega)
        have hstep : (assignOfBoolEnv.build iv lo (m + 2)).get i =
            (assignOfBoolEnv.build iv (lo + (m + 2) / 2) (m + 2 - (m + 2) / 2)).get i := by
          conv => lhs; unfold assignOfBoolEnv.build; unfold Lean.RArray.get
          dsimp only
          rw [hble]
        rw [hstep]
        exact ih _ hrem (lo + (m + 2) / 2) i (by omega) (by omega)

private theorem assignOfBoolEnv_get (iv : Nat → Bool) {n i : Nat} (hi : i < n) :
    (assignOfBoolEnv iv n).get i = ⟨BitVec.ofBool (iv i)⟩ :=
  assignOfBoolEnv_build_get iv n 0 i (Nat.zero_le _) (by omega)

private theorem bvExpr_eval_var1 (iv : Nat → Bool) {n i : Nat} (hi : i < n) :
    BVProgInit.BVExpr.eval (assignOfBoolEnv iv n) (BVProgInit.BVExpr.var (w := 1) i) =
      BitVec.ofBool (iv i) := by
  unfold BVProgInit.BVExpr.eval
  rw [assignOfBoolEnv_get iv hi]
  rfl

private theorem u32_and_one_toNat (l : UInt32) : (l &&& 1).toNat = l.toNat % 2 := by
  change (l.toBitVec &&& (1#32 : BitVec 32)).toNat = l.toNat % 2
  rw [BitVec.toNat_and]
  exact Nat.and_one_is_mod l.toNat

private theorem bvExpr_eval_bitVec1_not (b : Bool) :
    (~~~(BitVec.ofBool b)) = BitVec.ofBool (!b) := by
  cases b <;> rfl

private theorem bvExpr_eval_bitVec1_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem radix_beq_false {a : Nat} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hq : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hq) h

private theorem radixTree_getAux_empty {α : Type} :
    ∀ (f idx : Nat), BVProgInit.RadixTree.getAux (α := α) f .empty idx = none
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem radix_blt0 : Nat.blt 0 2 = true := rfl
private theorem radix_blt1 : Nat.blt 1 2 = true := rfl
private theorem radix_blt2 : Nat.blt 2 2 = false := rfl
private theorem radix_blt3 : Nat.blt 3 2 = false := rfl
private theorem radix_beq00 : Nat.beq 0 0 = true := rfl
private theorem radix_beq10 : Nat.beq 1 0 = false := rfl
private theorem radix_beq22 : Nat.beq 2 2 = true := rfl
private theorem radix_beq32 : Nat.beq 3 2 = false := rfl

private theorem radixTree_getAux_insertAux_same {α : Type} :
    ∀ (f : Nat) (t : BVProgInit.RadixTree α) (idx : Nat) (x : α),
      idx < 4 ^ f →
      BVProgInit.RadixTree.getAux f (BVProgInit.RadixTree.insertAux f t idx x) idx = some x
  | 0, t, idx, _, h => by
    have h0 : idx = 0 := by omega
    subst h0; cases t <;> rfl
  | f + 1, t, idx, x, h => by
    by_cases h0 : idx = 0
    · subst h0
      cases t <;> simp [BVProgInit.RadixTree.insertAux, BVProgInit.RadixTree.getAux]
    · have hbeq := radix_beq_false h0
      have hdiv : idx / 4 < 4 ^ f := by
        have hp : 4 ^ (f + 1) = 4 ^ f * 4 := Nat.pow_succ 4 f
        omega
      have hmod : idx % 4 < 4 := Nat.mod_lt idx (by decide)
      cases t with
      | empty =>
        rcases (show idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 by omega) with
          hm | hm | hm | hm
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt0, radix_beq00]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt0, radix_beq00]
          exact radixTree_getAux_insertAux_same f .empty (idx / 4) x hdiv
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt1, radix_beq10]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt1, radix_beq10]
          exact radixTree_getAux_insertAux_same f .empty (idx / 4) x hdiv
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt2, radix_beq22]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt2, radix_beq22]
          exact radixTree_getAux_insertAux_same f .empty (idx / 4) x hdiv
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt3, radix_beq32]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt3, radix_beq32]
          exact radixTree_getAux_insertAux_same f .empty (idx / 4) x hdiv
      | node v c0 c1 c2 c3 =>
        rcases (show idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 by omega) with
          hm | hm | hm | hm
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt0, radix_beq00]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt0, radix_beq00]
          exact radixTree_getAux_insertAux_same f c0 (idx / 4) x hdiv
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt1, radix_beq10]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt1, radix_beq10]
          exact radixTree_getAux_insertAux_same f c1 (idx / 4) x hdiv
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt2, radix_beq22]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt2, radix_beq22]
          exact radixTree_getAux_insertAux_same f c2 (idx / 4) x hdiv
        · unfold BVProgInit.RadixTree.insertAux
          simp only [hbeq, hm, radix_blt3, radix_beq32]
          unfold BVProgInit.RadixTree.getAux
          simp only [hbeq, hm, radix_blt3, radix_beq32]
          exact radixTree_getAux_insertAux_same f c3 (idx / 4) x hdiv

private theorem radixTree_getAux_insertAux_ne {α : Type} :
    ∀ (f : Nat) (t : BVProgInit.RadixTree α) (i j : Nat) (x : α),
      i < 4 ^ f → j < 4 ^ f → i ≠ j →
      BVProgInit.RadixTree.getAux f (BVProgInit.RadixTree.insertAux f t i x) j =
        BVProgInit.RadixTree.getAux f t j
  | 0, _, i, j, _, hi, hj, hne => by omega
  | f + 1, t, i, j, x, hi, hj, hne => by
    have hp : 4 ^ (f + 1) = 4 ^ f * 4 := Nat.pow_succ 4 f
    by_cases hi0 : i = 0
    · subst hi0
      have hj0 : j ≠ 0 := fun h => hne h.symm
      have hbj := radix_beq_false hj0
      cases t with
      | empty =>
        unfold BVProgInit.RadixTree.insertAux
        unfold BVProgInit.RadixTree.getAux
        simp only [hbj]
        rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
          hm | hm | hm | hm <;>
          simp only [hm, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
            radix_beq00, radix_beq10, radix_beq22, radix_beq32, radixTree_getAux_empty]
      | node v c0 c1 c2 c3 =>
        unfold BVProgInit.RadixTree.insertAux
        conv => lhs; unfold BVProgInit.RadixTree.getAux
        conv => rhs; unfold BVProgInit.RadixTree.getAux
        simp only [hbj]
    · have hbi := radix_beq_false hi0
      by_cases hj0 : j = 0
      · subst hj0
        cases t with
        | empty =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hm | hm | hm | hm <;>
          (unfold BVProgInit.RadixTree.insertAux
           simp only [hbi, hm, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
             radix_beq00, radix_beq10, radix_beq22, radix_beq32]
           rfl)
        | node v c0 c1 c2 c3 =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hm | hm | hm | hm <;>
          (unfold BVProgInit.RadixTree.insertAux
           simp only [hbi, hm, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
             radix_beq00, radix_beq10, radix_beq22, radix_beq32]
           rfl)
      · have hbj := radix_beq_false hj0
        have hi4 : i / 4 < 4 ^ f := by omega
        have hj4 : j / 4 < 4 ^ f := by omega
        cases t with
        | empty =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hmi | hmi | hmi | hmi <;>
          rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
            hmj | hmj | hmj | hmj <;>
          (unfold BVProgInit.RadixTree.insertAux
           simp only [hbi, hmi, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
             radix_beq00, radix_beq10, radix_beq22, radix_beq32]
           conv => lhs; unfold BVProgInit.RadixTree.getAux
           simp only [hbj, hmj, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
             radix_beq00, radix_beq10, radix_beq22, radix_beq32, radixTree_getAux_empty])
          · rw [radixTree_getAux_insertAux_ne f .empty (i / 4) (j / 4) x hi4 hj4 (by omega)]
            exact radixTree_getAux_empty f (j / 4)
          · rw [radixTree_getAux_insertAux_ne f .empty (i / 4) (j / 4) x hi4 hj4 (by omega)]
            exact radixTree_getAux_empty f (j / 4)
          · rw [radixTree_getAux_insertAux_ne f .empty (i / 4) (j / 4) x hi4 hj4 (by omega)]
            exact radixTree_getAux_empty f (j / 4)
          · rw [radixTree_getAux_insertAux_ne f .empty (i / 4) (j / 4) x hi4 hj4 (by omega)]
            exact radixTree_getAux_empty f (j / 4)
        | node v c0 c1 c2 c3 =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hmi | hmi | hmi | hmi <;>
          rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
            hmj | hmj | hmj | hmj <;>
          (unfold BVProgInit.RadixTree.insertAux
           simp only [hbi, hmi, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
             radix_beq00, radix_beq10, radix_beq22, radix_beq32]
           conv => lhs; unfold BVProgInit.RadixTree.getAux
           conv => rhs; unfold BVProgInit.RadixTree.getAux
           simp only [hbj, hmj, radix_blt0, radix_blt1, radix_blt2, radix_blt3,
             radix_beq00, radix_beq10, radix_beq22, radix_beq32])
          · exact radixTree_getAux_insertAux_ne f c0 (i / 4) (j / 4) x hi4 hj4 (by omega)
          · exact radixTree_getAux_insertAux_ne f c1 (i / 4) (j / 4) x hi4 hj4 (by omega)
          · exact radixTree_getAux_insertAux_ne f c2 (i / 4) (j / 4) x hi4 hj4 (by omega)
          · exact radixTree_getAux_insertAux_ne f c3 (i / 4) (j / 4) x hi4 hj4 (by omega)

private theorem radixTree_get?_insert_same {α : Type} (t : BVProgInit.RadixTree α)
    {idx : Nat} (h : idx < BVProgInit.u32Bound) (x : α) :
    (t.insert idx x).get? idx = some x :=
  radixTree_getAux_insertAux_same 16 t idx x (by unfold BVProgInit.u32Bound at h; omega)

private theorem radixTree_get?_insert_ne {α : Type} (t : BVProgInit.RadixTree α)
    {i j : Nat} (hi : i < BVProgInit.u32Bound) (hj : j < BVProgInit.u32Bound)
    (hne : i ≠ j) (x : α) :
    (t.insert i x).get? j = t.get? j :=
  radixTree_getAux_insertAux_ne 16 t i j x
    (by unfold BVProgInit.u32Bound at hi; omega)
    (by unfold BVProgInit.u32Bound at hj; omega) hne

private theorem isU32_of_lt {x : Nat} (h : x < BVProgInit.u32Bound) :
    BVProgInit.isU32 x = true := by
  unfold BVProgInit.isU32
  exact Nat.blt_eq.mpr h

private theorem parseVars_emitVarTableAux :
    ∀ (k i : Nat) (acc : BVProgInit.BinTree BVProgInit.VarEntry) (rest : List Nat),
      i + k < BVProgInit.u32Bound →
      (∀ j < i, acc.get? j = some ⟨j, 1⟩) →
      ∃ vars,
        BVProgInit.parseVars k i acc (emitVarTableAux k i ++ rest) = some (vars, rest) ∧
        ∀ j < i + k, vars.get? j = some ⟨j, 1⟩
  | 0, i, acc, rest, _, hacc => ⟨acc, rfl, hacc⟩
  | k + 1, i, acc, rest, hlt, hacc => by
    have hi : i < BVProgInit.u32Bound := by omega
    have h1 : 1 < BVProgInit.u32Bound := by decide
    have hacc' : ∀ j < i + 1, (acc.insert i ⟨i, 1⟩).get? j = some ⟨j, 1⟩ := fun j hj => by
      by_cases heq : j = i
      · subst heq; exact radixTree_get?_insert_same acc hi ⟨j, 1⟩
      · rw [radixTree_get?_insert_ne acc hi (by omega) (Ne.symm heq)]
        exact hacc j (by omega)
    obtain ⟨vars, hp, hv⟩ :=
      parseVars_emitVarTableAux k (i + 1) (acc.insert i ⟨i, 1⟩) rest (by omega) hacc'
    refine ⟨vars, ?_, fun j hj => hv j (by omega)⟩
    simp only [emitVarTableAux, List.cons_append, BVProgInit.parseVars,
      isU32_of_lt hi, isU32_of_lt h1, Bool.and_self]
    exact hp

private theorem parseNodes_add (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) :
    ∀ (m n idx : Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (ws1 ws2 : List Nat)
      (nodes1 : BVProgInit.BinTree BVProgInit.ProgNode),
      BVProgInit.parseNodes vars cwords m idx nodes (ws1 ++ ws2) = some (nodes1, ws2) →
      BVProgInit.parseNodes vars cwords (m + n) idx nodes (ws1 ++ ws2) =
        BVProgInit.parseNodes vars cwords n (idx + m) nodes1 ws2
  | 0, n, idx, nodes, ws1, ws2, nodes1, h => by
    simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hws⟩
    have hws' : ws1 = [] := by
      have hlen := congrArg List.length hws
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hws'
    simp only [Nat.zero_add, Nat.add_zero, List.nil_append]
  | m + 1, n, idx, nodes, ws1, ws2, nodes1, h => by
    cases ws1 with
    | nil =>
      simp only [List.nil_append] at h
      -- Wait: `ws1` cannot be shorter than `5*(m+1)` if `rest = ws2`
      exfalso
      -- Prove length strictly decreases on every `parseNodes` step
      have hlen : ∀ (k ix : Nat) (nd nd' : BVProgInit.BinTree BVProgInit.ProgNode)
          (xs ys : List Nat),
          BVProgInit.parseNodes vars cwords k ix nd xs = some (nd', ys) →
          ys.length + 5 * k = xs.length := by
        intro k
        induction k with
        | zero =>
          intro ix nd nd' xs ys h0
          simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h0
          rcases h0 with ⟨_, rfl⟩; omega
        | succ k ihk =>
          intro ix nd nd' xs ys h0
          match xs with
          | op :: w :: a :: b :: c :: tl =>
            simp only [BVProgInit.parseNodes] at h0
            split at h0
            · split at h0
              · have := ihk _ _ _ _ _ h0; simp only [List.length_cons]; omega
              · cases h0
            · cases h0
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
            simp [BVProgInit.parseNodes] at h0
      have := hlen (m + 1) idx nodes nodes1 ws2 ws2 h
      omega
    | cons op r1 =>
      cases r1 with
      | nil =>
        exfalso
        have hlen : ∀ (k ix : Nat) (nd nd' : BVProgInit.BinTree BVProgInit.ProgNode)
            (xs ys : List Nat),
            BVProgInit.parseNodes vars cwords k ix nd xs = some (nd', ys) →
            ys.length + 5 * k = xs.length := by
          intro k
          induction k with
          | zero =>
            intro ix nd nd' xs ys h0
            simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h0
            rcases h0 with ⟨_, rfl⟩; omega
          | succ k ihk =>
            intro ix nd nd' xs ys h0
            match xs with
            | o :: w :: a :: b :: c :: tl =>
              simp only [BVProgInit.parseNodes] at h0
              split at h0
              · split at h0
                · have := ihk _ _ _ _ _ h0; simp only [List.length_cons]; omega
                · cases h0
              · cases h0
            | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
              simp [BVProgInit.parseNodes] at h0
        have := hlen (m + 1) idx nodes nodes1 (op :: ws2) ws2 h
        simp only [List.length_cons] at this; omega
      | cons w r2 =>
        cases r2 with
        | nil =>
          exfalso
          have hlen : ∀ (k ix : Nat) (nd nd' : BVProgInit.BinTree BVProgInit.ProgNode)
              (xs ys : List Nat),
              BVProgInit.parseNodes vars cwords k ix nd xs = some (nd', ys) →
              ys.length + 5 * k = xs.length := by
            intro k; induction k with
            | zero =>
              intro ix nd nd' xs ys h0
              simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h0
              rcases h0 with ⟨_, rfl⟩; omega
            | succ k ihk =>
              intro ix nd nd' xs ys h0
              match xs with
              | o :: w' :: a :: b :: c :: tl =>
                simp only [BVProgInit.parseNodes] at h0
                split at h0
                · split at h0
                  · have := ihk _ _ _ _ _ h0; simp only [List.length_cons]; omega
                  · cases h0
                · cases h0
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [BVProgInit.parseNodes] at h0
          have := hlen (m + 1) idx nodes nodes1 (op :: w :: ws2) ws2 h
          simp only [List.length_cons] at this; omega
        | cons a r3 =>
          cases r3 with
          | nil =>
            exfalso
            have hlen : ∀ (k ix : Nat) (nd nd' : BVProgInit.BinTree BVProgInit.ProgNode)
                (xs ys : List Nat),
                BVProgInit.parseNodes vars cwords k ix nd xs = some (nd', ys) →
                ys.length + 5 * k = xs.length := by
              intro k; induction k with
              | zero =>
                intro ix nd nd' xs ys h0
                simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h0
                rcases h0 with ⟨_, rfl⟩; omega
              | succ k ihk =>
                intro ix nd nd' xs ys h0
                match xs with
                | o :: w' :: a' :: b :: c :: tl =>
                  simp only [BVProgInit.parseNodes] at h0
                  split at h0
                  · split at h0
                    · have := ihk _ _ _ _ _ h0; simp only [List.length_cons]; omega
                    · cases h0
                  · cases h0
                | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
                  simp [BVProgInit.parseNodes] at h0
            have := hlen (m + 1) idx nodes nodes1 (op :: w :: a :: ws2) ws2 h
            simp only [List.length_cons] at this; omega
          | cons b r4 =>
            cases r4 with
            | nil =>
              exfalso
              have hlen : ∀ (k ix : Nat) (nd nd' : BVProgInit.BinTree BVProgInit.ProgNode)
                  (xs ys : List Nat),
                  BVProgInit.parseNodes vars cwords k ix nd xs = some (nd', ys) →
                  ys.length + 5 * k = xs.length := by
                intro k; induction k with
                | zero =>
                  intro ix nd nd' xs ys h0
                  simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h0
                  rcases h0 with ⟨_, rfl⟩; omega
                | succ k ihk =>
                  intro ix nd nd' xs ys h0
                  match xs with
                  | o :: w' :: a' :: b' :: c :: tl =>
                    simp only [BVProgInit.parseNodes] at h0
                    split at h0
                    · split at h0
                      · have := ihk _ _ _ _ _ h0; simp only [List.length_cons]; omega
                      · cases h0
                    · cases h0
                  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
                    simp [BVProgInit.parseNodes] at h0
              have := hlen (m + 1) idx nodes nodes1 (op :: w :: a :: b :: ws2) ws2 h
              simp only [List.length_cons] at this; omega
            | cons c tl =>
              simp only [List.cons_append, Nat.succ_add] at h ⊢
              unfold BVProgInit.parseNodes at h
              conv => lhs; unfold BVProgInit.parseNodes
              cases hu : (BVProgInit.isU32 op && BVProgInit.isU32 w && BVProgInit.isU32 a &&
                  BVProgInit.isU32 b && BVProgInit.isU32 c)
              · rw [hu] at h; cases h
              · simp only [hu] at h ⊢
                cases hd : BVProgInit.decodeNode vars cwords nodes op w a b c
                · rw [hd] at h; cases h
                · next node =>
                  simp only [hd] at h ⊢
                  have hrec := parseNodes_add vars cwords m n (idx + 1) (nodes.insert idx node)
                    tl ws2 nodes1 h
                  have hix : idx + 1 + m = idx + (m + 1) := by omega
                  rw [hix] at hrec
                  exact hrec

private theorem parseNodes_step_ok (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (idx : Nat)
    (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (op w a b c : Nat) (rest : List Nat) (node : BVProgInit.ProgNode)
    (hop : op < BVProgInit.u32Bound) (hw : w < BVProgInit.u32Bound)
    (ha : a < BVProgInit.u32Bound) (hb : b < BVProgInit.u32Bound) (hc : c < BVProgInit.u32Bound)
    (hdec : BVProgInit.decodeNode vars cwords nodes op w a b c = some node) :
    BVProgInit.parseNodes vars cwords 1 idx nodes ([op, w, a, b, c] ++ rest) =
      some (nodes.insert idx node, rest) := by
  simp only [List.cons_append, List.nil_append, BVProgInit.parseNodes,
    isU32_of_lt hop, isU32_of_lt hw, isU32_of_lt ha, isU32_of_lt hb, isU32_of_lt hc,
    Bool.and_self, hdec]

/-- Valuation predicate: `nodes.get? k` holds a 1-bit `BVExpr` evaluating to `val` under `σ`. -/
private def NodeHasBit (σ : BVProgInit.Assignment)
    (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (k : Nat) (val : Bool) : Prop :=
  ∃ e : BVProgInit.BVExpr 1,
    nodes.get? k = some (.bv 1 e) ∧ BVProgInit.BVExpr.eval σ e = BitVec.ofBool val

private theorem nodeHasBit_insert_ne {σ : BVProgInit.Assignment}
    {nodes : BVProgInit.BinTree BVProgInit.ProgNode}
    {i j : Nat} (hi : i < BVProgInit.u32Bound) (hj : j < BVProgInit.u32Bound) (hne : i ≠ j)
    (x : BVProgInit.ProgNode) {val : Bool} (h : NodeHasBit σ nodes j val) :
    NodeHasBit σ (nodes.insert i x) j val := by
  rcases h with ⟨e, hget, hev⟩
  exact ⟨e, by rw [radixTree_get?_insert_ne nodes hi hj hne]; exact hget, hev⟩

private theorem parseNodes_emitPiNodesAux (σ : BVProgInit.Assignment)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat)
    (iv : Nat → Bool) (nI : Nat) (hσ : σ = assignOfBoolEnv iv nI)
    (hvars : ∀ j < nI, vars.get? j = some ⟨j, 1⟩) :
    ∀ (k i : Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (rest : List Nat),
      i + k ≤ nI →
      2 + 2 * (i + k) < BVProgInit.u32Bound →
      (∀ idx < 2 + 2 * i, ∀ v, NodeHasBit σ nodes idx v →
        NodeHasBit σ nodes idx v) →
      ∃ nodes',
        BVProgInit.parseNodes vars cwords (2 * k) (2 + 2 * i) nodes
          (emitPiNodesAux k i ++ rest) = some (nodes', rest) ∧
        (∀ j < 2 + 2 * i, nodes'.get? j = nodes.get? j) ∧
        (∀ j, i ≤ j → j < i + k →
          NodeHasBit σ nodes' (2 + 2 * j) (iv j) ∧
          NodeHasBit σ nodes' (3 + 2 * j) (!iv j))
  | 0, i, nodes, rest, _, _, _ =>
    ⟨nodes, by simp [emitPiNodesAux, BVProgInit.parseNodes],
      fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | k + 1, i, nodes, rest, hik, hbd, _ => by
    have hi : i < nI := by omega
    have hiU : i < BVProgInit.u32Bound := by omega
    have h1U : 1 < BVProgInit.u32Bound := by decide
    have h0U : 0 < BVProgInit.u32Bound := by decide
    have hVarOp : BVProgInit.opVar < BVProgInit.u32Bound := by decide
    have hNotOp : BVProgInit.opNot < BVProgInit.u32Bound := by decide
    have hPosIdx : 2 + 2 * i < BVProgInit.u32Bound := by omega
    have hNegIdx : 3 + 2 * i < BVProgInit.u32Bound := by omega
    have hDecVar : BVProgInit.decodeNode vars cwords nodes BVProgInit.opVar 1 i 0 0 =
        some (BVProgInit.ProgNode.bv 1 (.var i)) := by
      unfold BVProgInit.decodeNode BVProgInit.opVar
      change (match vars.get? i with
        | some ve =>
          match Nat.beq ve.width 1 with
          | true => some (BVProgInit.ProgNode.bv 1 (.var ve.bvIdx))
          | false => none
        | none => none) = some (BVProgInit.ProgNode.bv 1 (.var i))
      rw [hvars i hi]; rfl
    let nodes1 := nodes.insert (2 + 2 * i) (BVProgInit.ProgNode.bv 1 (.var i))
    have hDecNot : BVProgInit.decodeNode vars cwords nodes1 BVProgInit.opNot 1 (2 + 2 * i) 0 0 =
        some (BVProgInit.ProgNode.bv 1 (.un .not (.var i))) := by
      have hg : nodes1.get? (2 + 2 * i) = some (BVProgInit.ProgNode.bv 1 (.var i)) :=
        radixTree_get?_insert_same nodes hPosIdx _
      unfold BVProgInit.decodeNode BVProgInit.opNot
      change BVProgInit.mkBvUn nodes1 1 (2 + 2 * i) .not =
        some (BVProgInit.ProgNode.bv 1 (.un .not (.var i)))
      unfold BVProgInit.mkBvUn
      rw [hg]; rfl
    let nodes2 := nodes1.insert (3 + 2 * i) (.bv 1 (.un .not (.var i)))
    have hStep2 : BVProgInit.parseNodes vars cwords 2 (2 + 2 * i) nodes
        ([BVProgInit.opVar, 1, i, 0, 0, BVProgInit.opNot, 1, 2 + 2 * i, 0, 0] ++
          (emitPiNodesAux k (i + 1) ++ rest)) =
        some (nodes2, emitPiNodesAux k (i + 1) ++ rest) := by
      simp only [List.cons_append, List.nil_append, BVProgInit.parseNodes,
        isU32_of_lt hVarOp, isU32_of_lt hNotOp, isU32_of_lt h1U, isU32_of_lt hiU,
        isU32_of_lt h0U, isU32_of_lt hPosIdx, Bool.and_self, hDecVar, hDecNot, nodes1, nodes2]
      have h3 : 2 + 2 * i + 1 = 3 + 2 * i := by omega
      rw [h3]
    obtain ⟨nodes', hpTail, hPres, hRec⟩ :=
      parseNodes_emitPiNodesAux σ vars cwords iv nI hσ hvars k (i + 1) nodes2 rest
        (by omega) (by omega) (fun _ _ _ h => h)
    have hStepAll : BVProgInit.parseNodes vars cwords (2 * (k + 1)) (2 + 2 * i) nodes
        (emitPiNodesAux (k + 1) i ++ rest) = some (nodes', rest) := by
      have hEq : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [hEq]
      have hList : emitPiNodesAux (k + 1) i ++ rest =
          [BVProgInit.opVar, 1, i, 0, 0, BVProgInit.opNot, 1, 2 + 2 * i, 0, 0] ++
          (emitPiNodesAux k (i + 1) ++ rest) := rfl
      rw [hList, parseNodes_add vars cwords 2 (2 * k) (2 + 2 * i) nodes _ _ nodes2 hStep2]
      have hIx : 2 + 2 * i + 2 = 2 + 2 * (i + 1) := by omega
      rw [hIx]
      exact hpTail
    refine ⟨nodes', hStepAll, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [hPres j (by omega)]
      dsimp only [nodes2, nodes1]
      rw [radixTree_get?_insert_ne _ hNegIdx (by omega) (by omega),
          radixTree_get?_insert_ne _ hPosIdx (by omega) (by omega)]
    · by_cases hji : j = i
      · subst hji
        constructor
        · refine ⟨.var j, ?_, ?_⟩
          · rw [hPres (2 + 2 * j) (by omega)]
            dsimp only [nodes2, nodes1]
            rw [radixTree_get?_insert_ne _ hNegIdx hPosIdx (by omega)]
            exact radixTree_get?_insert_same nodes hPosIdx _
          · rw [hσ]; exact bvExpr_eval_var1 iv hi
        · refine ⟨.un .not (.var j), ?_, ?_⟩
          · rw [hPres (3 + 2 * j) (by omega)]
            exact radixTree_get?_insert_same nodes1 hNegIdx _
          · rw [hσ]
            change (~~~BVProgInit.BVExpr.eval (assignOfBoolEnv iv nI) (.var j)) =
              BitVec.ofBool (!iv j)
            rw [bvExpr_eval_var1 iv hi]
            exact bvExpr_eval_bitVec1_not (iv j)
      · exact hRec j (by omega) (by omega)

private theorem parseNodes_emitGateNodesAux (σ : BVProgInit.Assignment)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat)
    (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0) (iv : Nat → Bool)
    (mapLit : UInt32 → Nat) (shift : Nat)
    (hMap : ∀ l : UInt32,
      mapLit l = if l.toNat < 2 * (g.I + 1) then l.toNat else l.toNat + shift) :
    ∀ (j : Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (rest : List Nat),
      j ≤ g.ands.size →
      2 * (g.I + 1) + shift + 2 * g.ands.size < BVProgInit.u32Bound →
      (∀ l : UInt32, l.toNat < 2 * (g.I + 1 + j) →
        NodeHasBit σ nodes (mapLit l)
          (g.toAig.evalLit (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l)) →
      ∃ nodes',
        BVProgInit.parseNodes vars cwords (2 * (g.ands.size - j))
          (2 * (g.I + 1 + j) + shift) nodes
          (emitGateNodesAux mapLit (2 * (g.I + 1 + j) + shift) (g.ands.toList.drop j) ++ rest) =
          some (nodes', rest) ∧
        (∀ k < 2 * (g.I + 1 + j) + shift, nodes'.get? k = nodes.get? k) ∧
        (∀ l : UInt32, l.toNat < 2 * (g.I + 1 + g.ands.size) →
          NodeHasBit σ nodes' (mapLit l)
            (g.toAig.evalLit
              (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l)) := by
  intro j
  have hAux : ∀ (rem j : Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (rest : List Nat),
      rem = g.ands.size - j → j ≤ g.ands.size →
      2 * (g.I + 1) + shift + 2 * g.ands.size < BVProgInit.u32Bound →
      (∀ l : UInt32, l.toNat < 2 * (g.I + 1 + j) →
        NodeHasBit σ nodes (mapLit l)
          (g.toAig.evalLit (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l)) →
      ∃ nodes',
        BVProgInit.parseNodes vars cwords (2 * rem)
          (2 * (g.I + 1 + j) + shift) nodes
          (emitGateNodesAux mapLit (2 * (g.I + 1 + j) + shift) (g.ands.toList.drop j) ++ rest) =
          some (nodes', rest) ∧
        (∀ k < 2 * (g.I + 1 + j) + shift, nodes'.get? k = nodes.get? k) ∧
        (∀ l : UInt32, l.toNat < 2 * (g.I + 1 + g.ands.size) →
          NodeHasBit σ nodes' (mapLit l)
            (g.toAig.evalLit
              (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l)) := by
    intro rem
    induction rem with
    | zero =>
      intro j nodes rest hrem hj _ hinv
      have hjeq : j = g.ands.size := by omega
      subst hjeq
      have hdrop : g.ands.toList.drop g.ands.size = [] := List.drop_eq_nil_iff.mpr (by simp)
      refine ⟨nodes, ?_, fun _ _ => rfl, hinv⟩
      simp [hdrop, emitGateNodesAux, BVProgInit.parseNodes]
    | succ rem ih =>
      intro j nodes rest hrem hj hbd hinv
      have hjlt : j < g.ands.size := by omega
      have hdrop : g.ands.toList.drop j = g.ands[j] :: g.ands.toList.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hjlt])]; simp
      let la := g.ands[j].1
      let lb := g.ands[j].2
      have hAndWf := hwf.ands_wf j hjlt
      have hlaDiv : (la >>> 1).toNat = la.toNat / 2 := by
        change (la.toBitVec >>> (1#32 : BitVec 32)).toNat = la.toNat / 2
        simp [Nat.shiftRight_eq_div_pow]
      have hlbDiv : (lb >>> 1).toNat = lb.toNat / 2 := by
        change (lb.toBitVec >>> (1#32 : BitVec 32)).toNat = lb.toNat / 2
        simp [Nat.shiftRight_eq_div_pow]
      have hlaLt : la.toNat < 2 * (g.I + 1 + j) := by
        have := hAndWf.1; rw [hL, hlaDiv] at this; omega
      have hlbLt : lb.toNat < 2 * (g.I + 1 + j) := by
        have := hAndWf.2.1; rw [hL, hlbDiv] at this; omega
      let base := 2 * (g.I + 1 + j) + shift
      have hBaseU : base < BVProgInit.u32Bound := by omega
      have hBase1U : base + 1 < BVProgInit.u32Bound := by omega
      have hMapLaU : mapLit la < BVProgInit.u32Bound := by rw [hMap la]; split <;> omega
      have hMapLbU : mapLit lb < BVProgInit.u32Bound := by rw [hMap lb]; split <;> omega
      obtain ⟨eA, hGetA, hEvA⟩ := hinv la hlaLt
      obtain ⟨eB, hGetB, hEvB⟩ := hinv lb hlbLt
      have hDecAnd : BVProgInit.decodeNode vars cwords nodes BVProgInit.opAnd 1
          (mapLit la) (mapLit lb) 0 = some (BVProgInit.ProgNode.bv 1 (.bin eA .and eB)) := by
        unfold BVProgInit.decodeNode BVProgInit.opAnd
        change BVProgInit.mkBvBin nodes 1 (mapLit la) (mapLit lb) .and =
          some (BVProgInit.ProgNode.bv 1 (.bin eA .and eB))
        unfold BVProgInit.mkBvBin
        rw [hGetA, hGetB]; rfl
      let nodes1 := nodes.insert base (BVProgInit.ProgNode.bv 1 (.bin eA .and eB))
      have hDecNot : BVProgInit.decodeNode vars cwords nodes1 BVProgInit.opNot 1 base 0 0 =
          some (BVProgInit.ProgNode.bv 1 (.un .not (.bin eA .and eB))) := by
        have hg : nodes1.get? base = some (BVProgInit.ProgNode.bv 1 (.bin eA .and eB)) :=
          radixTree_get?_insert_same nodes hBaseU _
        unfold BVProgInit.decodeNode BVProgInit.opNot
        change BVProgInit.mkBvUn nodes1 1 base .not =
          some (BVProgInit.ProgNode.bv 1 (.un .not (.bin eA .and eB)))
        unfold BVProgInit.mkBvUn
        rw [hg]; rfl
      let nodes2 := nodes1.insert (base + 1) (.bv 1 (.un .not (.bin eA .and eB)))
      have h1U : 1 < BVProgInit.u32Bound := by decide
      have h0U : 0 < BVProgInit.u32Bound := by decide
      have hAndOp : BVProgInit.opAnd < BVProgInit.u32Bound := by decide
      have hNotOp : BVProgInit.opNot < BVProgInit.u32Bound := by decide
      let ρ := AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)
      have hStep2 : BVProgInit.parseNodes vars cwords 2 base nodes
          ([BVProgInit.opAnd, 1, mapLit la, mapLit lb, 0,
            BVProgInit.opNot, 1, base, 0, 0] ++
            (emitGateNodesAux mapLit (base + 2) (g.ands.toList.drop (j + 1)) ++ rest)) =
          some (nodes2,
            emitGateNodesAux mapLit (base + 2) (g.ands.toList.drop (j + 1)) ++ rest) := by
        simp only [List.cons_append, List.nil_append, BVProgInit.parseNodes,
          isU32_of_lt hAndOp, isU32_of_lt hNotOp, isU32_of_lt h1U, isU32_of_lt h0U,
          isU32_of_lt hMapLaU, isU32_of_lt hMapLbU, isU32_of_lt hBaseU, Bool.and_self,
          hDecAnd, hDecNot, nodes1, nodes2]
      have hInv2 : ∀ l : UInt32, l.toNat < 2 * (g.I + 1 + (j + 1)) →
          NodeHasBit σ nodes2 (mapLit l) (g.toAig.evalLit ρ l) := by
        intro l hl
        by_cases hOld : l.toNat < 2 * (g.I + 1 + j)
        · have hmlLt : mapLit l < base := by rw [hMap l]; split <;> omega
          have hmlU : mapLit l < BVProgInit.u32Bound := by omega
          exact nodeHasBit_insert_ne hBase1U hmlU (by omega) _
            (nodeHasBit_insert_ne hBaseU hmlU (by omega) _ (hinv l hOld))
        · have hge : 2 * (g.I + 1) ≤ l.toNat := by omega
          have hml : mapLit l = l.toNat + shift := by
            rw [hMap l]; simp [Nat.not_lt.mpr hge]
          have hAigWf : g.toAig.Wf := by
            intro k hk
            have hk' : k < g.ands.size := by simpa [AigerSeq.toAig] using hk
            have hb := hwf.ands_wf k hk'
            simpa [AigerSeq.toAig] using ⟨hb.1, hb.2.1⟩
          have hNodeEq : g.toAig.evalNode ρ (g.I + 1 + j) =
              (g.toAig.evalLit ρ la && g.toAig.evalLit ρ lb) := by
            have hA : g.toAig.A = g.I := by simp [AigerSeq.toAig, hL]
            have hsz : j < g.toAig.nodes.size := by simpa [AigerSeq.toAig] using hjlt
            have hstep := Aig.evalNode_gate hAigWf ρ hsz
            rw [hA] at hstep
            simpa [AigerSeq.toAig, la, lb] using hstep
          have hlDiv : (l >>> 1).toNat = g.I + 1 + j := by
            have hd : (l >>> 1).toNat = l.toNat / 2 := by
              change (l.toBitVec >>> (1#32 : BitVec 32)).toNat = l.toNat / 2
              simp [Nat.shiftRight_eq_div_pow]
            omega
          by_cases hEven : l.toNat = 2 * (g.I + 1 + j)
          · have h0 : l &&& 1 = 0 := by
              have hm := u32_and_one_toNat l
              have : (l &&& 1).toNat = 0 := by omega
              exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
            refine ⟨.bin eA .and eB, ?_, ?_⟩
            · rw [hml, hEven]
              dsimp only [nodes2, nodes1, base]
              rw [radixTree_get?_insert_ne _ hBase1U hBaseU (by omega)]
              exact radixTree_get?_insert_same nodes hBaseU _
            · change (BVProgInit.BVExpr.eval σ eA &&& BVProgInit.BVExpr.eval σ eB) =
                BitVec.ofBool (g.toAig.evalLit ρ l)
              rw [hEvA, hEvB, bvExpr_eval_bitVec1_and]
              conv => rhs; unfold Aig.evalLit
              rw [hlDiv, h0, hNodeEq]
              simp [ρ]
          · have hOdd : l.toNat = 2 * (g.I + 1 + j) + 1 := by omega
            have h1 : l &&& 1 = 1 := by
              have hm := u32_and_one_toNat l
              have : (l &&& 1).toNat = 1 := by omega
              exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
            refine ⟨.un .not (.bin eA .and eB), ?_, ?_⟩
            · rw [hml, hOdd]
              have hidx : 2 * (g.I + 1 + j) + 1 + shift = base + 1 := by omega
              rw [hidx]
              exact radixTree_get?_insert_same nodes1 hBase1U _
            · change (~~~(BVProgInit.BVExpr.eval σ eA &&& BVProgInit.BVExpr.eval σ eB)) =
                BitVec.ofBool (g.toAig.evalLit ρ l)
              rw [hEvA, hEvB, bvExpr_eval_bitVec1_and, bvExpr_eval_bitVec1_not]
              conv => rhs; unfold Aig.evalLit
              rw [hlDiv, h1, hNodeEq]
              simp [ρ]
      obtain ⟨nodes', hpTail, hPres, hFin⟩ :=
        ih (j + 1) nodes2 rest (by omega) (by omega) hbd hInv2
      have hStepAll : BVProgInit.parseNodes vars cwords (2 * (rem + 1)) base nodes
          (emitGateNodesAux mapLit base (g.ands.toList.drop j) ++ rest) = some (nodes', rest) := by
        have hEq : 2 * (rem + 1) = 2 + 2 * rem := by omega
        rw [hEq, hdrop]
        have hList :
            emitGateNodesAux mapLit base (g.ands[j] :: g.ands.toList.drop (j + 1)) ++ rest =
            [BVProgInit.opAnd, 1, mapLit la, mapLit lb, 0,
             BVProgInit.opNot, 1, base, 0, 0] ++
            (emitGateNodesAux mapLit (base + 2) (g.ands.toList.drop (j + 1)) ++ rest) := rfl
        rw [hList, parseNodes_add vars cwords 2 (2 * rem) base nodes _ _ nodes2 hStep2]
        have hIx : base + 2 = 2 * (g.I + 1 + (j + 1)) + shift := by omega
        rw [hIx]
        exact hpTail
      refine ⟨nodes', hStepAll, fun k hk => ?_, hFin⟩
      rw [hPres k (by omega)]
      dsimp only [nodes2, nodes1]
      rw [radixTree_get?_insert_ne _ hBase1U (by omega) (by omega),
          radixTree_get?_insert_ne _ hBaseU (by omega) (by omega)]
  exact fun nodes rest hj hbd hinv => hAux (g.ands.size - j) j nodes rest rfl hj hbd hinv

private theorem progNode_bv_cast {w1 w2 : Nat} (h : w1 = w2) (e : BVProgInit.BVExpr w1) :
    BVProgInit.ProgNode.bv w2 (h ▸ e) = BVProgInit.ProgNode.bv w1 e := by
  subst h; rfl

private theorem bvExpr_eval_cast_getLsbD (σ : BVProgInit.Assignment) {w1 w2 : Nat} (h : w1 = w2)
    (e : BVProgInit.BVExpr w1) (k : Nat) :
    (BVProgInit.BVExpr.eval σ (h ▸ e)).getLsbD k = (BVProgInit.BVExpr.eval σ e).getLsbD k := by
  subst h; rfl

private theorem parseNodes_emitOutChainAux (σ : BVProgInit.Assignment)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat)
    (mapLit : UInt32 → Nat) (litVal : UInt32 → Bool) :
    ∀ (ls : List UInt32) (accNode accW nextIdx : Nat)
      (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (rest : List Nat)
      (accE : BVProgInit.BVExpr accW),
      accNode < nextIdx →
      nextIdx + ls.length < BVProgInit.u32Bound →
      accW + ls.length < BVProgInit.u32Bound →
      nodes.get? accNode = some (.bv accW accE) →
      (∀ l ∈ ls, mapLit l < nextIdx ∧ NodeHasBit σ nodes (mapLit l) (litVal l)) →
      let (ws, finNode, finNext) := emitOutChainAux mapLit accNode accW nextIdx ls
      finNext = nextIdx + ls.length ∧
      finNode < finNext ∧
      ∃ (nodes' : BVProgInit.BinTree BVProgInit.ProgNode)
        (finE : BVProgInit.BVExpr (accW + ls.length)),
        BVProgInit.parseNodes vars cwords ls.length nextIdx nodes (ws ++ rest) =
          some (nodes', rest) ∧
        (∀ k < nextIdx, nodes'.get? k = nodes.get? k) ∧
        nodes'.get? finNode = some (.bv (accW + ls.length) finE) ∧
        (∀ k, k < accW → (BVProgInit.BVExpr.eval σ finE).getLsbD k =
          (BVProgInit.BVExpr.eval σ accE).getLsbD k) ∧
        (∀ (k : Nat) (hk : k < ls.length),
          (BVProgInit.BVExpr.eval σ finE).getLsbD (accW + k) = litVal (ls[k]'hk))
  | [], accNode, accW, nextIdx, nodes, rest, accE, hAccLt, _, _, hGetAcc, _ =>
    ⟨by simp, by simpa using hAccLt,
     nodes, accE, by simp [BVProgInit.parseNodes],
     fun _ _ => rfl, by simpa using hGetAcc,
     fun _ _ => rfl, fun _ hk => by simp at hk⟩
  | l :: ls, accNode, accW, nextIdx, nodes, rest, accE, hAccLt, hNextBd, hWBd, hGetAcc, hLs => by
    have ⟨hlLt, ⟨eL, hGetL, hEvL⟩⟩ := hLs l List.mem_cons_self
    have hNextU : nextIdx < BVProgInit.u32Bound := by omega
    have hW'U : accW + 1 < BVProgInit.u32Bound := by simp only [List.length_cons] at hWBd; omega
    have hAppOp : BVProgInit.opAppend < BVProgInit.u32Bound := by decide
    have h0U : 0 < BVProgInit.u32Bound := by decide
    have hMapLU : mapLit l < BVProgInit.u32Bound := by omega
    have hAccU : accNode < BVProgInit.u32Bound := by omega
    let newE : BVProgInit.BVExpr (accW + 1) :=
      .append eL accE (by omega)
    have hDec : BVProgInit.decodeNode vars cwords nodes BVProgInit.opAppend (accW + 1)
        (mapLit l) accNode 0 = some (BVProgInit.ProgNode.bv (accW + 1) newE) := by
      unfold BVProgInit.decodeNode BVProgInit.opAppend
      change (match nodes.get? (mapLit l), nodes.get? accNode with
        | some (.bv lw lhs), some (.bv rw rhs) =>
          if h : accW + 1 = lw + rw then
            some (BVProgInit.ProgNode.bv (accW + 1) (.append lhs rhs h))
          else none
        | _, _ => none) = some (BVProgInit.ProgNode.bv (accW + 1) newE)
      rw [hGetL, hGetAcc]
      simp [newE, Nat.add_comm]
    let nodes1 := nodes.insert nextIdx (BVProgInit.ProgNode.bv (accW + 1) newE)
    have hGet1 : nodes1.get? nextIdx = some (BVProgInit.ProgNode.bv (accW + 1) newE) :=
      radixTree_get?_insert_same nodes hNextU _
    have hLs1 : ∀ l' ∈ ls, mapLit l' < nextIdx + 1 ∧ NodeHasBit σ nodes1 (mapLit l') (litVal l') :=
      fun l' hl' => by
        have ⟨h1, h2⟩ := hLs l' (List.mem_cons_of_mem l hl')
        exact ⟨by omega, nodeHasBit_insert_ne hNextU (by omega) (by omega) _ h2⟩
    have hRec := parseNodes_emitOutChainAux σ vars cwords mapLit litVal ls
      nextIdx (accW + 1) (nextIdx + 1) nodes1 rest newE
      (by omega) (by simp only [List.length_cons] at hNextBd; omega)
      (by simp only [List.length_cons] at hWBd; omega) hGet1 hLs1
    dsimp only [emitOutChainAux]
    rcases hCh : emitOutChainAux mapLit nextIdx (accW + 1) (nextIdx + 1) ls with
      ⟨restWs, finNode, finNext⟩
    rw [hCh] at hRec
    rcases hRec with ⟨hFinNext, hFinNode, nodes', finE, hParseTail, hPres1, hGetFin, hLow, hHi⟩
    have hWCast : accW + 1 + ls.length = accW + (l :: ls).length := by
      simp only [List.length_cons]; omega
    refine ⟨by simp only [List.length_cons]; omega, hFinNode, nodes', hWCast ▸ finE, ?_,
      fun k hk => ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have hStep1 : BVProgInit.parseNodes vars cwords 1 nextIdx nodes
          ([BVProgInit.opAppend, accW + 1, mapLit l, accNode, 0] ++ (restWs ++ rest)) =
          some (nodes1, restWs ++ rest) :=
        parseNodes_step_ok vars cwords nextIdx nodes BVProgInit.opAppend (accW + 1)
          (mapLit l) accNode 0 (restWs ++ rest) (BVProgInit.ProgNode.bv (accW + 1) newE)
          hAppOp hW'U hMapLU hAccU h0U hDec
      have hLen : (l :: ls).length = 1 + ls.length := by simp only [List.length_cons]; omega
      rw [hLen, List.append_assoc,
          parseNodes_add vars cwords 1 ls.length nextIdx nodes _ _ nodes1 hStep1]
      exact hParseTail
    · rw [hPres1 k (by omega)]
      exact radixTree_get?_insert_ne nodes hNextU (by omega) (by omega) _
    · rw [progNode_bv_cast hWCast finE]
      exact hGetFin
    · rw [bvExpr_eval_cast_getLsbD σ hWCast finE k]
      have h1 := hLow k (by omega)
      rw [h1]
      dsimp only [newE, BVProgInit.BVExpr.eval]
      have hcast : ∀ {w1 w2 : Nat} (heq : w1 = w2) (v : BitVec w1) (idx : Nat),
          (heq ▸ v).getLsbD idx = v.getLsbD idx := by
        intro _ _ heq _ _; subst heq; rfl
      rw [hcast, BitVec.getLsbD_append]
      simp [hk]
    · rw [bvExpr_eval_cast_getLsbD σ hWCast finE (accW + k)]
      match k with
      | 0 =>
        have h1 := hLow accW (by omega)
        change (BVProgInit.BVExpr.eval σ finE).getLsbD accW = litVal l
        rw [h1]
        dsimp only [newE, BVProgInit.BVExpr.eval]
        have hcast : ∀ {w1 w2 : Nat} (heq : w1 = w2) (v : BitVec w1) (idx : Nat),
            (heq ▸ v).getLsbD idx = v.getLsbD idx := by
          intro _ _ heq _ _; subst heq; rfl
        rw [hcast, BitVec.getLsbD_append, hEvL]
        simp [Nat.lt_irrefl]
      | k' + 1 =>
        have hk' : k' < ls.length := by simp only [List.length_cons] at hk; omega
        have h2 := hHi k' hk'
        have hix : accW + (k' + 1) = accW + 1 + k' := by omega
        rw [hix, h2]
        rfl

private theorem baseLiteralBits_of_parsePi (iv : Nat → Bool) (nI : Nat)
    (nodesPi : BVProgInit.BinTree BVProgInit.ProgNode)
    (hPresPi : ∀ j < 2, nodesPi.get? j =
      ((BVProgInit.RadixTree.empty.insert 0 (BVProgInit.ProgNode.bv 1 (.const 0#1))).insert 1
        (BVProgInit.ProgNode.bv 1 (.const 1#1))).get? j)
    (hPiBits : ∀ j, 0 ≤ j → j < 0 + nI →
      NodeHasBit (assignOfBoolEnv iv nI) nodesPi (2 + 2 * j) (iv j) ∧
      NodeHasBit (assignOfBoolEnv iv nI) nodesPi (3 + 2 * j) (!iv j))
    (g : AigerSeq) (hIg : g.I = nI) (hLg : g.L = 0)
    (mp : UInt32 → Nat) (hmp : ∀ l : UInt32, l.toNat < 2 * (g.I + 1) → mp l = l.toNat)
    (l : UInt32) (hl : l.toNat < 2 * (g.I + 1)) :
    NodeHasBit (assignOfBoolEnv iv nI) nodesPi (mp l)
      (g.toAig.evalLit
        (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l) := by
  have h0U : 0 < BVProgInit.u32Bound := by decide
  have h1U : 1 < BVProgInit.u32Bound := by decide
  rw [hmp l hl]
  have hdiv : (l >>> 1).toNat = l.toNat / 2 := by
    change (l.toBitVec >>> (1#32 : BitVec 32)).toNat = l.toNat / 2
    simp [Nat.shiftRight_eq_div_pow]
  have hmod := u32_and_one_toNat l
  by_cases hl0 : l.toNat = 0
  · have h0 : l = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hl0)
    subst h0
    refine ⟨.const 0#1, ?_,
      by simp [BVProgInit.BVExpr.eval, Aig.evalLit, Aig.evalNode_zero]⟩
    change nodesPi.get? 0 = some (.bv 1 (.const 0#1))
    rw [hPresPi 0 (by omega)]
    rw [radixTree_get?_insert_ne _ h1U h0U (by decide)]
    exact radixTree_get?_insert_same .empty h0U _
  · by_cases hl1 : l.toNat = 1
    · have h1 : l = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hl1)
      subst h1
      refine ⟨.const 1#1, ?_,
        by simp [BVProgInit.BVExpr.eval, Aig.evalLit, Aig.evalNode_zero]⟩
      change nodesPi.get? 1 = some (.bv 1 (.const 1#1))
      rw [hPresPi 1 (by omega)]
      exact radixTree_get?_insert_same _ h1U _
    · let v := l.toNat / 2
      have hv1 : 1 ≤ v := by omega
      have hvI : v ≤ g.I := by omega
      have hvLt : v - 1 < 0 + nI := by omega
      have hNodeVal : g.toAig.evalNode
          (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) v =
          iv (v - 1) := by
        have hA : g.toAig.A = g.I := by simp [AigerSeq.toAig, hLg]
        rw [Aig.evalNode_atom g.toAig _ hv1 (by rw [hA]; exact hvI)]
        simp [AigerSeq.aigEnv, hv1, hvI]
      obtain ⟨hPos, hNeg⟩ := hPiBits (v - 1) (Nat.zero_le _) hvLt
      by_cases hEven : l.toNat % 2 = 0
      · have hlEq : l.toNat = 2 + 2 * (v - 1) := by omega
        have h0n : (l &&& 1).toNat = 0 := by omega
        have h0 : l &&& 1 = 0 :=
          UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0n)
        have hLitEq : g.toAig.evalLit
            (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l =
            iv (v - 1) := by
          unfold Aig.evalLit
          rw [hdiv, h0]
          change (g.toAig.evalNode _ v ^^ ((0 : UInt32) != 0)) = iv (v - 1)
          rw [hNodeVal]
          simp
        rw [hlEq, hLitEq]; exact hPos
      · have hlEq : l.toNat = 3 + 2 * (v - 1) := by omega
        have h1n : (l &&& 1).toNat = 1 := by omega
        have h1 : l &&& 1 = 1 :=
          UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1n)
        have hLitEq : g.toAig.evalLit
            (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l =
            !iv (v - 1) := by
          unfold Aig.evalLit
          rw [hdiv, h1]
          change (g.toAig.evalNode _ v ^^ ((1 : UInt32) != 0)) = !iv (v - 1)
          rw [hNodeVal]
          simp
        rw [hlEq, hLitEq]; exact hNeg

private theorem evalOutChainBit_eq_evalComb (σ : BVProgInit.Assignment)
    (g : AigerSeq) (iv : Nat → Bool) (l0 : UInt32) (rest : List UInt32)
    (hOuts : g.outs.toList = l0 :: rest) (hOutSz : g.outs.size = g.O)
    (hW : 1 + rest.length = g.O)
    (e0 : BVProgInit.BVExpr 1) (finE : BVProgInit.BVExpr (1 + rest.length))
    (hEv0 : BVProgInit.BVExpr.eval σ e0 =
      BitVec.ofBool (g.toAig.evalLit
        (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) l0))
    (hLow : ∀ k < 1, (BVProgInit.BVExpr.eval σ finE).getLsbD k =
      (BVProgInit.BVExpr.eval σ e0).getLsbD k)
    (hHi : ∀ (k : Nat) (hk : k < rest.length),
      (BVProgInit.BVExpr.eval σ finE).getLsbD (1 + k) =
        g.toAig.evalLit
          (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) (rest[k]'hk))
    (k : Nat) (hk : k < g.O) :
    (BVProgInit.BVExpr.eval σ (hW ▸ finE)).getLsbD k = (g.evalComb iv).getD k false := by
  let ρ := AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)
  have hCombK : (g.evalComb iv).getD k false = g.toAig.evalLit ρ (g.outs.getD k 0) := by
    have hlen : k < (g.evalComb iv).length := by simp [AigerSeq.evalComb, hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp [AigerSeq.evalComb, AigerSeq.evalLit, ρ]
  rw [hCombK]
  have hkLen : k < (l0 :: rest).length := by simp only [List.length_cons]; omega
  have hOutGet : g.outs.getD k 0 = (l0 :: rest)[k]'hkLen := by
    have hk' : k < g.outs.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
    have := congrArg (fun xs : List UInt32 => xs[k]?) hOuts
    have hL : (g.outs.toList)[k]? = some g.outs[k] := by simp [hk']
    have hR : (l0 :: rest)[k]? = some ((l0 :: rest)[k]'hkLen) := List.getElem?_eq_getElem hkLen
    rw [hL, hR, Option.some.injEq] at this
    exact this
  rw [hOutGet, bvExpr_eval_cast_getLsbD σ hW finE k]
  match k with
  | 0 =>
    rw [hLow 0 (by decide), hEv0]
    simp [ρ]
  | k' + 1 =>
    have hk' : k' < rest.length := by omega
    have h2 := hHi k' hk'
    have hix : k' + 1 = 1 + k' := by omega
    change (BVProgInit.BVExpr.eval σ finE).getLsbD (k' + 1) = g.toAig.evalLit ρ rest[k']
    rw [hix]; exact h2

private theorem outLit_lt_of_wf (g : AigerSeq) (hWf : g.Wf) (hL : g.L = 0)
    (hAndSz : g.ands.size = g.A) :
    ∀ l ∈ g.outs.toList, l.toNat < 2 * (g.I + 1 + g.ands.size) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
  have hk' : k < g.outs.size := by simpa using hk
  have hb := hWf.outs_bd k hk'
  have hM : g.M = g.I + g.A := by simp [AigerSeq.M, hL]
  simp only [Array.getElem_toList]
  omega

private theorem emitOutChainAux_next (f : UInt32 → Nat) (an aw nx : Nat) (ls : List UInt32) :
    (emitOutChainAux f an aw nx ls).2.2 = nx + ls.length := by
  induction ls generalizing an aw nx with
  | nil => simp [emitOutChainAux]
  | cons _ tl ih =>
    simp only [emitOutChainAux, List.length_cons]
    rw [ih]; omega

private theorem parseAigPairToBvp1_at_iv {gA gB : AigerSeq}
    (hWfA : gA.Wf) (hWfB : gB.Wf)
    (hLA : gA.L = 0) (hLB : gB.L = 0) (hI : gA.I = gB.I) (hO : gA.O = gB.O)
    (hOutSzA : gA.outs.size = gA.O) (hOutSzB : gB.outs.size = gB.O)
    (hAndSzA : gA.ands.size = gA.A) (hAndSzB : gB.ands.size = gB.A)
    (lA0 lB0 : UInt32) (restA restB : List UInt32)
    (hOutsA : gA.outs.toList = lA0 :: restA) (hOutsB : gB.outs.toList = lB0 :: restB)
    (wsOutA wsOutB : List Nat) (lhsNode rhsNode next1 next2 : Nat)
    (hChA : emitOutChainAux (fun l => l.toNat) lA0.toNat 1
      (2 * (gA.I + 1) + 2 * gA.A + 2 * gB.A) restA = (wsOutA, lhsNode, next1))
    (hChB : emitOutChainAux (rightLitNode gA.I gA.A) (rightLitNode gA.I gA.A lB0) 1
      next1 restB = (wsOutB, rhsNode, next2))
    (hNodesU : next2 + 2 < BVProgInit.u32Bound) (hIU : gA.I < BVProgInit.u32Bound)
    (iv : Nat → Bool) :
    ∃ (eA eB : BVProgInit.BVExpr gA.O),
      BVProgInit.parseWords
        ([BVProgInit.bvpMagic, BVProgInit.bvpVersion, gA.I, next2 + 2, 2, next2 + 1, 0, 0] ++
          emitVarTableAux gA.I 0 ++ [0, 1] ++
          [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++
          emitPiNodesAux gA.I 0 ++
          emitGateNodesAux (fun l => l.toNat) (2 * (gA.I + 1)) gA.ands.toList ++
          emitGateNodesAux (rightLitNode gA.I gA.A) (2 * (gA.I + 1) + 2 * gA.A) gB.ands.toList ++
          wsOutA ++ wsOutB ++
          [BVProgInit.opEq, 1, lhsNode, rhsNode, 0,
           BVProgInit.opBNot, 1, next2, 0, 0]) =
        some (.not (.literal (.bin eA .eq eB))) ∧
      (∀ k < gA.O,
        (BVProgInit.BVExpr.eval (assignOfBoolEnv iv gA.I) eA).getLsbD k =
          (gA.evalComb iv).getD k false) ∧
      (∀ k < gA.O,
        (BVProgInit.BVExpr.eval (assignOfBoolEnv iv gA.I) eB).getLsbD k =
          (gB.evalComb iv).getD k false) := by
  let nI := gA.I
  let baseA := 2 * (nI + 1)
  let baseB := baseA + 2 * gA.A
  let baseOutA := baseB + 2 * gB.A
  let mapA : UInt32 → Nat := fun l => l.toNat
  let mapB : UInt32 → Nat := rightLitNode nI gA.A
  let σ := assignOfBoolEnv iv nI
  have hRestALen : restA.length + 1 = gA.O := by
    have := congrArg List.length hOutsA
    simp only [Array.length_toList, List.length_cons] at this; omega
  have hRestBLen : restB.length + 1 = gB.O := by
    have := congrArg List.length hOutsB
    simp only [Array.length_toList, List.length_cons] at this; omega
  have h0U : 0 < BVProgInit.u32Bound := by decide
  have h1U : 1 < BVProgInit.u32Bound := by decide
  have h2U : 2 < BVProgInit.u32Bound := by decide
  have hMagicU : BVProgInit.bvpMagic < BVProgInit.u32Bound := by decide
  have hVerU : BVProgInit.bvpVersion < BVProgInit.u32Bound := by decide
  have hConstOp : BVProgInit.opConst < BVProgInit.u32Bound := by decide
  have hEqOp : BVProgInit.opEq < BVProgInit.u32Bound := by decide
  have hBNotOp : BVProgInit.opBNot < BVProgInit.u32Bound := by decide
  have hNext1 : next1 = baseOutA + restA.length := by
    have := emitOutChainAux_next mapA (mapA lA0) 1 baseOutA restA
    rw [hChA] at this; exact this
  have hNext2 : next2 = next1 + restB.length := by
    have := emitOutChainAux_next mapB (mapB lB0) 1 next1 restB
    rw [hChB] at this; exact this
  -- 1. Parse vars & cwords
  let tailAfterVars :=
    [0, 1] ++
    [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++
    emitPiNodesAux nI 0 ++
    emitGateNodesAux mapA baseA gA.ands.toList ++
    emitGateNodesAux mapB baseB gB.ands.toList ++
    wsOutA ++ wsOutB ++
    [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  obtain ⟨vars, hParseVars, hVarsGet⟩ :=
    parseVars_emitVarTableAux nI 0 .empty tailAfterVars (by omega) (fun _ h => by omega)
  let cwords := (BVProgInit.RadixTree.empty.insert 0 0).insert 1 1
  have hCw0 : cwords.get? 0 = some 0 := by
    dsimp only [cwords]
    rw [radixTree_get?_insert_ne _ h1U h0U (by decide)]
    exact radixTree_get?_insert_same .empty h0U 0
  have hCw1 : cwords.get? 1 = some 1 := radixTree_get?_insert_same _ h1U 1
  -- 2. Parse const nodes (0, 1)
  let nodes0 : BVProgInit.BinTree BVProgInit.ProgNode :=
    (BVProgInit.RadixTree.empty.insert 0 (BVProgInit.ProgNode.bv 1 (.const 0#1))).insert 1
      (BVProgInit.ProgNode.bv 1 (.const 1#1))
  have hDecC0 : BVProgInit.decodeNode vars cwords .empty BVProgInit.opConst 1 0 0 0 =
      some (BVProgInit.ProgNode.bv 1 (.const 0#1)) := by
    unfold BVProgInit.decodeNode BVProgInit.opConst
    change (match BVProgInit.readConstNatAux cwords 0 1 0 with
      | some val => some (BVProgInit.ProgNode.bv 1 (.const (BitVec.ofNat 1 val)))
      | none => none) = some (BVProgInit.ProgNode.bv 1 (.const 0#1))
    simp [BVProgInit.readConstNatAux, hCw0]
  have hDecC1 : BVProgInit.decodeNode vars cwords
      (BVProgInit.RadixTree.empty.insert 0 (BVProgInit.ProgNode.bv 1 (.const 0#1)))
      BVProgInit.opConst 1 1 0 0 = some (BVProgInit.ProgNode.bv 1 (.const 1#1)) := by
    unfold BVProgInit.decodeNode BVProgInit.opConst
    change (match BVProgInit.readConstNatAux cwords 1 1 0 with
      | some val => some (BVProgInit.ProgNode.bv 1 (.const (BitVec.ofNat 1 val)))
      | none => none) = some (BVProgInit.ProgNode.bv 1 (.const 1#1))
    simp [BVProgInit.readConstNatAux, hCw1]
  let afterConst :=
    emitPiNodesAux nI 0 ++
    emitGateNodesAux mapA baseA gA.ands.toList ++
    emitGateNodesAux mapB baseB gB.ands.toList ++
    wsOutA ++ wsOutB ++
    [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  have hParseConst : BVProgInit.parseNodes vars cwords 2 0 .empty
      ([BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++ afterConst) =
      some (nodes0, afterConst) := by
    simp only [List.cons_append, List.nil_append, BVProgInit.parseNodes,
      isU32_of_lt hConstOp, isU32_of_lt h1U, isU32_of_lt h0U, Bool.and_self,
      hDecC0, hDecC1, nodes0]
  -- 3. Parse PI nodes (2 .. 2 + 2*nI - 1)
  let afterPi :=
    emitGateNodesAux mapA baseA gA.ands.toList ++
    emitGateNodesAux mapB baseB gB.ands.toList ++
    wsOutA ++ wsOutB ++
    [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  obtain ⟨nodesPi, hParsePi, hPresPi, hPiBits⟩ :=
    parseNodes_emitPiNodesAux σ vars cwords iv nI rfl
      (fun j hj => hVarsGet j (by omega)) nI 0 nodes0 afterPi
      (by omega) (by omega) (fun _ _ _ h => h)
  -- 4. Parse gate nodes of gA (shift = 0)
  let afterGateA :=
    emitGateNodesAux mapB baseB gB.ands.toList ++
    wsOutA ++ wsOutB ++
    [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  obtain ⟨nodesA, hParseGateA, hPresA, hBitsA⟩ :=
    parseNodes_emitGateNodesAux σ vars cwords gA hWfA hLA iv mapA 0
      (fun l => by simp [mapA]) 0 nodesPi afterGateA (Nat.zero_le _) (by omega)
      (fun l hl => baseLiteralBits_of_parsePi iv nI nodesPi hPresPi hPiBits gA rfl hLA
        mapA (fun _ _ => rfl) l hl)
  -- 5. Parse gate nodes of gB (shift = 2 * gA.A)
  let afterGateB :=
    wsOutA ++ wsOutB ++
    [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  have hBaseBInv : ∀ l : UInt32, l.toNat < 2 * (gB.I + 1 + 0) →
      NodeHasBit σ nodesA (mapB l)
        (gB.toAig.evalLit
          (AigerSeq.aigEnv (fun i : Fin gB.I => iv i.val) (Bits.zero gB.L)) l) := by
    intro l hl
    have hl' : l.toNat < 2 * (gB.I + 1) := by omega
    have hml : mapB l = l.toNat := by dsimp only [mapB, rightLitNode, nI]; split; rfl; omega
    obtain ⟨e, hg, hev⟩ := baseLiteralBits_of_parsePi iv nI nodesPi hPresPi hPiBits gB
      hI.symm hLB mapB
      (fun x hx => by dsimp only [mapB, rightLitNode, nI]; split; rfl; omega) l hl'
    exact ⟨e, by rw [hPresA (mapB l) (by omega)]; exact hg, hev⟩
  obtain ⟨nodesB, hParseGateB, hPresB, hBitsB⟩ :=
    parseNodes_emitGateNodesAux σ vars cwords gB hWfB hLB iv mapB (2 * gA.A)
      (fun l => by dsimp only [mapB, rightLitNode, nI]; rw [hI]) 0 nodesA afterGateB
      (Nat.zero_le _) (by omega) hBaseBInv
  -- 6. Parse output append chain of gA
  let ρA := AigerSeq.aigEnv (fun i : Fin gA.I => iv i.val) (Bits.zero gA.L)
  let ρB := AigerSeq.aigEnv (fun i : Fin gB.I => iv i.val) (Bits.zero gB.L)
  have hOutBdA := outLit_lt_of_wf gA hWfA hLA hAndSzA
  have hOutBdB := outLit_lt_of_wf gB hWfB hLB hAndSzB
  have hLA0Bd : lA0.toNat < 2 * (gA.I + 1 + gA.ands.size) :=
    hOutBdA lA0 (by rw [hOutsA]; exact List.mem_cons_self)
  obtain ⟨eA0, hGetA0, hEvA0⟩ := hBitsA lA0 hLA0Bd
  have hGetA0B : nodesB.get? (mapA lA0) = some (.bv 1 eA0) := by
    rw [hPresB (mapA lA0) (by dsimp [mapA]; omega)]; exact hGetA0
  let afterOutA :=
    wsOutB ++ [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  have hRestABits : ∀ l ∈ restA,
      mapA l < baseOutA ∧ NodeHasBit σ nodesB (mapA l) (gA.toAig.evalLit ρA l) := by
    intro l hl
    have hbdl := hOutBdA l (by rw [hOutsA]; exact List.mem_cons_of_mem lA0 hl)
    obtain ⟨el, hgl, hevl⟩ := hBitsA l hbdl
    refine ⟨by dsimp [mapA]; omega, el, ?_, hevl⟩
    rw [hPresB (mapA l) (by dsimp [mapA]; omega)]; exact hgl
  have hChainARes := parseNodes_emitOutChainAux σ vars cwords mapA
    (fun l => gA.toAig.evalLit ρA l) restA (mapA lA0) 1 baseOutA nodesB afterOutA eA0
    (by dsimp [mapA]; omega) (by omega) (by omega) hGetA0B hRestABits
  rw [hChA] at hChainARes
  rcases hChainARes with ⟨_, hLhsLt, nodesOutA, finEA, hParseOutA, hPresOutA,
    hGetLhs, hLhsLow, hLhsHi⟩
  -- 7. Parse output append chain of gB
  have hLB0Bd : lB0.toNat < 2 * (gB.I + 1 + gB.ands.size) :=
    hOutBdB lB0 (by rw [hOutsB]; exact List.mem_cons_self)
  obtain ⟨eB0, hGetB0, hEvB0⟩ := hBitsB lB0 hLB0Bd
  have hMapLB0Lt : mapB lB0 < baseOutA := by simp only [mapB, rightLitNode]; split <;> omega
  have hGetB0A : nodesOutA.get? (mapB lB0) = some (.bv 1 eB0) := by
    rw [hPresOutA (mapB lB0) hMapLB0Lt]; exact hGetB0
  let afterOutB :=
    [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0]
  have hRestBBits : ∀ l ∈ restB,
      mapB l < next1 ∧ NodeHasBit σ nodesOutA (mapB l) (gB.toAig.evalLit ρB l) := by
    intro l hl
    have hbdl := hOutBdB l (by rw [hOutsB]; exact List.mem_cons_of_mem lB0 hl)
    have hmlLt : mapB l < baseOutA := by simp only [mapB, rightLitNode]; split <;> omega
    obtain ⟨el, hgl, hevl⟩ := hBitsB l hbdl
    refine ⟨by omega, el, ?_, hevl⟩
    rw [hPresOutA (mapB l) hmlLt]; exact hgl
  have hChainBRes := parseNodes_emitOutChainAux σ vars cwords mapB
    (fun l => gB.toAig.evalLit ρB l) restB (mapB lB0) 1 next1 nodesOutA afterOutB eB0
    (by omega) (by omega) (by omega) hGetB0A hRestBBits
  rw [hChB] at hChainBRes
  rcases hChainBRes with ⟨_, hRhsLt, nodesOutB, finEB, hParseOutB, hPresOutB,
    hGetRhs, hRhsLow, hRhsHi⟩
  -- 8. Parse final eqNode and rootNode (`BNot (Eq finEA finEB)`)
  have hWidthEq : 1 + restA.length = gA.O := by omega
  have hWidthEqB : 1 + restB.length = gA.O := by omega
  have hWidthEqB' : 1 + restB.length = gB.O := by omega
  let eA : BVProgInit.BVExpr gA.O := hWidthEq ▸ finEA
  let eB : BVProgInit.BVExpr gA.O := hWidthEqB ▸ finEB
  have hGetLhsB : nodesOutB.get? lhsNode = some (.bv gA.O eA) := by
    rw [hPresOutB lhsNode hLhsLt, progNode_bv_cast hWidthEq finEA]; exact hGetLhs
  have hGetRhsB : nodesOutB.get? rhsNode = some (.bv gA.O eB) := by
    rw [progNode_bv_cast hWidthEqB finEB]; exact hGetRhs
  have hDecEq : BVProgInit.decodeNode vars cwords nodesOutB BVProgInit.opEq 1
      lhsNode rhsNode 0 = some (.bool (.literal (.bin eA .eq eB))) := by
    unfold BVProgInit.decodeNode BVProgInit.opEq
    change BVProgInit.mkPredBin nodesOutB 1 lhsNode rhsNode .eq =
      some (.bool (.literal (.bin eA .eq eB)))
    simp [BVProgInit.mkPredBin, hGetLhsB, hGetRhsB]
  let nodesEq := nodesOutB.insert next2 (.bool (.literal (.bin eA .eq eB)))
  have hNext2U : next2 < BVProgInit.u32Bound := by omega
  have hNext21U : next2 + 1 < BVProgInit.u32Bound := by omega
  have hDecRoot : BVProgInit.decodeNode vars cwords nodesEq BVProgInit.opBNot 1
      next2 0 0 = some (.bool (.not (.literal (.bin eA .eq eB)))) := by
    have hg := radixTree_get?_insert_same nodesOutB hNext2U
      (.bool (.literal (.bin eA .eq eB)))
    unfold BVProgInit.decodeNode BVProgInit.opBNot
    change (match nodesEq.get? next2 with
      | some (BVProgInit.ProgNode.bool x) => some (BVProgInit.ProgNode.bool (.not x))
      | _ => none) =
      some (BVProgInit.ProgNode.bool (.not (.literal (.bin eA .eq eB))))
    rw [hg]
  let nodesFin := nodesEq.insert (next2 + 1) (.bool (.not (.literal (.bin eA .eq eB))))
  have hParseTail : BVProgInit.parseNodes vars cwords 2 next2 nodesOutB afterOutB =
      some (nodesFin, []) := by
    have hLhsU : lhsNode < BVProgInit.u32Bound := by omega
    have hRhsU : rhsNode < BVProgInit.u32Bound := by omega
    simp only [afterOutB, BVProgInit.parseNodes, isU32_of_lt hEqOp, isU32_of_lt hBNotOp,
      isU32_of_lt h1U, isU32_of_lt h0U, isU32_of_lt hLhsU, isU32_of_lt hRhsU,
      isU32_of_lt hNext2U, Bool.and_self, hDecEq, hDecRoot, nodesEq, nodesFin]
  -- Stitch all `parseNodes` segments together via `parseNodes_add`
  have hParseAllNodes : BVProgInit.parseNodes vars cwords (next2 + 2) 0 .empty
      ([BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++ afterConst) =
      some (nodesFin, []) := by
    have h1 : next2 + 2 = 2 + next2 := by omega
    rw [h1, parseNodes_add vars cwords 2 next2 0 .empty _ _ nodes0 hParseConst]
    have h2 : next2 = 2 * nI + (next2 - 2 * nI) := by omega
    rw [Nat.zero_add, h2]
    dsimp only [afterConst]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        parseNodes_add vars cwords (2 * nI) (next2 - 2 * nI) 2 nodes0 _ _ nodesPi
          (by simpa [afterPi, List.append_assoc] using hParsePi)]
    have hIxA : 2 + 2 * nI = baseA := by dsimp [baseA]; omega
    rw [hIxA]
    have h3 : next2 - 2 * nI =
        2 * gA.ands.size + (next2 - 2 * nI - 2 * gA.ands.size) := by omega
    rw [h3,
        parseNodes_add vars cwords (2 * gA.ands.size) _ baseA nodesPi _ _ nodesA
          (by simpa [afterGateA, baseA, List.append_assoc] using hParseGateA)]
    have hIxB : baseA + 2 * gA.ands.size = baseB := by dsimp [baseB]; omega
    rw [hIxB]
    have hBaseBEq : baseB = 2 * (gB.I + 1 + 0) + 2 * gA.A := by
      dsimp [baseB, baseA, nI]; omega
    have h4 : next2 - 2 * nI - 2 * gA.ands.size =
        2 * gB.ands.size + (restA.length + (restB.length + 2)) := by omega
    have hParseGateB' : BVProgInit.parseNodes vars cwords (2 * gB.ands.size) baseB
        nodesA (emitGateNodesAux mapB baseB gB.ands.toList ++
          (wsOutA ++ (wsOutB ++ afterOutB))) =
        some (nodesB, wsOutA ++ (wsOutB ++ afterOutB)) := by
      rw [hBaseBEq]
      simpa [afterGateB, afterOutB, List.append_assoc] using hParseGateB
    rw [h4,
        parseNodes_add vars cwords (2 * gB.ands.size) _ baseB nodesA _ _ nodesB hParseGateB']
    have hIxOA : baseB + 2 * gB.ands.size = baseOutA := by dsimp [baseOutA]; omega
    rw [hIxOA,
        parseNodes_add vars cwords restA.length (restB.length + 2) baseOutA nodesB _ _
          nodesOutA (by simpa [afterOutA, List.append_assoc] using hParseOutA)]
    rw [← hNext1,
        parseNodes_add vars cwords restB.length 2 next1 nodesOutA _ _ nodesOutB hParseOutB]
    rw [← hNext2]
    exact hParseTail
  have hGetFinal : nodesFin.get? (next2 + 1) =
      some (.bool (.not (.literal (.bin eA .eq eB)))) :=
    radixTree_get?_insert_same nodesEq hNext21U _
  have hParseWords :
      BVProgInit.parseWords
        ([BVProgInit.bvpMagic, BVProgInit.bvpVersion, gA.I, next2 + 2, 2, next2 + 1, 0, 0] ++
          emitVarTableAux gA.I 0 ++ [0, 1] ++
          [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++
          emitPiNodesAux gA.I 0 ++
          emitGateNodesAux mapA baseA gA.ands.toList ++
          emitGateNodesAux mapB baseB gB.ands.toList ++
          wsOutA ++ wsOutB ++
          [BVProgInit.opEq, 1, lhsNode, rhsNode, 0,
           BVProgInit.opBNot, 1, next2, 0, 0]) =
        some (.not (.literal (.bin eA .eq eB))) := by
    have hAssoc :
        [BVProgInit.bvpMagic, BVProgInit.bvpVersion, gA.I, next2 + 2, 2, next2 + 1, 0, 0] ++
          emitVarTableAux gA.I 0 ++ [0, 1] ++
          [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++
          emitPiNodesAux gA.I 0 ++
          emitGateNodesAux mapA baseA gA.ands.toList ++
          emitGateNodesAux mapB baseB gB.ands.toList ++
          wsOutA ++ wsOutB ++
          [BVProgInit.opEq, 1, lhsNode, rhsNode, 0, BVProgInit.opBNot, 1, next2, 0, 0] =
        BVProgInit.bvpMagic :: BVProgInit.bvpVersion :: nI :: (next2 + 2) :: 2 ::
          (next2 + 1) :: 0 :: 0 :: (emitVarTableAux nI 0 ++ tailAfterVars) := by
      simp only [tailAfterVars, nI, List.cons_append, List.nil_append, List.append_assoc]
    rw [hAssoc]
    unfold BVProgInit.parseWords
    have hPosN : Nat.blt 0 (next2 + 2) = true := Nat.blt_eq.mpr (by omega)
    have hRootLt : Nat.blt (next2 + 1) (next2 + 2) = true := Nat.blt_eq.mpr (by omega)
    have hIU' : nI < BVProgInit.u32Bound := by omega
    simp only [isU32_of_lt hMagicU, isU32_of_lt hVerU, isU32_of_lt hIU',
      isU32_of_lt hNodesU, isU32_of_lt h2U, isU32_of_lt hNext21U, isU32_of_lt h0U,
      Nat.beq_refl, hPosN, hRootLt, Bool.and_self, hParseVars]
    have hParseCw : BVProgInit.parseCwords 2 0 .empty tailAfterVars =
        some (cwords, [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++
          afterConst) := by
      simp only [tailAfterVars, afterConst, List.cons_append, List.nil_append,
        List.append_assoc, BVProgInit.parseCwords, isU32_of_lt h0U, isU32_of_lt h1U, cwords]
    simp only [hParseCw, hParseAllNodes, hGetFinal]
  refine ⟨eA, eB, hParseWords, ?_, ?_⟩
  · exact evalOutChainBit_eq_evalComb σ gA iv lA0 restA hOutsA hOutSzA hWidthEq
      eA0 finEA hEvA0 hLhsLow hLhsHi
  · intro k hk
    have hEvB := evalOutChainBit_eq_evalComb σ gB iv lB0 restB hOutsB hOutSzB hWidthEqB'
      eB0 finEB hEvB0 hRhsLow hRhsHi k (by omega)
    dsimp only [eB]
    rw [bvExpr_eval_cast_getLsbD σ hWidthEqB finEB k,
        ← bvExpr_eval_cast_getLsbD σ hWidthEqB' finEB k]
    exact hEvB

/-- Symbolic parsing & semantic fidelity theorem for `encodeAigPairToBvp1` (`<= std3`):
whenever `encodeAigPairToBvp1 gA gB = some ws` on well-formed combinational (`L = 0`) AIGs
`(gA, gB)`, `BVProgInit.parseWords ws` succeeds with a formula `prog` whose `Unsat` directly
implies `∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv`. -/
theorem evalComb_eq_of_encodeAigPairToBvp1_unsat {gA gB : AigerSeq} {ws : List Nat}
    (hWfA : gA.Wf) (hWfB : gB.Wf)
    (hEnc : encodeAigPairToBvp1 gA gB = some ws) :
    ∃ prog : BVProgInit.BVLogicalExpr,
      BVProgInit.parseWords ws = some prog ∧
      (prog.Unsat → ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv) := by
  unfold encodeAigPairToBvp1 at hEnc
  split at hEnc
  · cases hEnc
  · next hCond =>
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, not_or,
      Decidable.not_not, Nat.not_lt] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hLA, hLB⟩, hI⟩, hO⟩, hOne0⟩, hOle128⟩, hOutSzA⟩, hOutSzB⟩,
      hAndSzA⟩, hAndSzB⟩
    dsimp only at hEnc
    rcases hOutsA : gA.outs.toList with _ | ⟨lA0, restA⟩
    · rw [hOutsA] at hEnc; cases hEnc
    · rcases hOutsB : gB.outs.toList with _ | ⟨lB0, restB⟩
      · rw [hOutsA, hOutsB] at hEnc; cases hEnc
      · rw [hOutsA, hOutsB] at hEnc
        dsimp only at hEnc
        rcases hChA : emitOutChainAux (fun l => l.toNat) lA0.toNat 1
            (2 * (gA.I + 1) + 2 * gA.A + 2 * gB.A) restA with ⟨wsOutA, lhsNode, next1⟩
        rcases hChB : emitOutChainAux (rightLitNode gA.I gA.A)
            (rightLitNode gA.I gA.A lB0) 1 next1 restB with ⟨wsOutB, rhsNode, next2⟩
        rw [hChA, hChB] at hEnc
        dsimp only at hEnc
        split at hEnc
        · cases hEnc
        · next hLim =>
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hLim
          rcases hLim with ⟨hNodesU, hIU⟩
          simp only [Option.some.injEq] at hEnc
          subst hEnc
          have hStepFor := parseAigPairToBvp1_at_iv hWfA hWfB hLA hLB hI hO
            hOutSzA hOutSzB hAndSzA hAndSzB lA0 lB0 restA restB hOutsA hOutsB
            wsOutA wsOutB lhsNode rhsNode next1 next2 hChA hChB hNodesU hIU
          obtain ⟨eA0, eB0, hParse0, _, _⟩ := hStepFor (fun _ => false)
          refine ⟨.not (.literal (.bin eA0 .eq eB0)), hParse0, fun hUnsat iv => ?_⟩
          obtain ⟨eA, eB, hParseIv, hEvA, hEvB⟩ := hStepFor iv
          rw [hParse0, Option.some.injEq] at hParseIv
          have hEvalF := hUnsat (assignOfBoolEnv iv gA.I)
          rw [hParseIv] at hEvalF
          simp only [BVProgInit.BVLogicalExpr.eval, BVProgInit.BVPred.eval,
            BVProgInit.BVBinPred.eval, Bool.not_eq_false', beq_iff_eq] at hEvalF
          apply List.ext_getElem
          · simp [AigerSeq.evalComb, hO]
          · intro k hkA hkB
            have hk : k < gA.O := by simpa [AigerSeq.evalComb] using hkA
            have hbit := congrArg (fun bv : BitVec gA.O => bv.getLsbD k) hEvalF
            rw [hEvA k hk, hEvB k hk] at hbit
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkA, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkB, Option.getD_some] at hbit
            exact hbit

/-- **Main Arch-Free `<= std3` Soundness Bridge (`aigPair_evalComb_eq_of_ariscaWasmPost`):**
Turns any `ariscaWasmPost` (`rc = 20#64`) returned by `LeanQbe.Attest.runExec` / `runExecBatch`
on `shippedAriscaProc` directly into `∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv`
(zero kernel `BVP1` parsing, zero custom axioms). -/
theorem aigPair_evalComb_eq_of_ariscaWasmPost {gA gB : AigerSeq}
    (hWfA : gA.Wf) (hWfB : gB.Wf)
    (ws : List Nat) (n : Nat) {outs : NativeOutputs}
    (hEnc : encodeAigPairToBvp1 gA gB = some ws)
    (hNat : bvWordsEncodeSplit ws = n)
    (hPost : ariscaWasmPost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, outs⟩) :
    ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv := by
  obtain ⟨prog, hParse, hImp⟩ := evalComb_eq_of_encodeAigPairToBvp1_unsat hWfA hWfB hEnc
  have hUnsat : prog.Unsat :=
    unsat_of_arisca_wasm_init_sizedBytes ws prog n
      (fun h20 hpos p hp => hPost h20 hpos p hp) hParse hNat
  exact hImp hUnsat

/-- Extract `AttestedBvp1PairPack sb` directly from `ariscaWasmPost` (`rc = 20#64`, `<= std3`). -/
theorem attestedBvp1PairPack_of_ariscaWasmPost {sb : SizedBytes} {outs : NativeOutputs}
    (hPost : ariscaWasmPost (sizedInputs #[sb]) ⟨20#64, outs⟩) :
    AttestedBvp1PairPack sb := fun prog hParse =>
  hPost rfl (by simp [sizedInputs]) prog (by simpa [sizedInputs] using hParse)

/-! ## 4. Unconditional `132`-FF `MulStage1` Congruence Theorems (`<= std3`) -/

/-- **Unconditional `132`-FF `MulStage1` Equivalence Theorem (`<= std3`):**
Given:
1. Bit-exact equivalence of the `4` pure combinational partial-product lanes (`ll_32`, `lh_34`,
   `hl_34`, `hh_32`, discharged in-process via `shippedAriscaProc` `runExecBatch`),
2. Agreement of the extracted operand wires `(rs1, rs2, mulOp)` across Gold and Silicon, and
3. Unconditional equivalence of the `132`-FF clock/enable/reset shell with the `4` lane outputs
   abstracted as a shared `132`-bit input `m_in` (discharged in-process via `cecFdProc`),

derives **unconditional** `∀ inp st, next_gold = next_impl` across ALL inputs and states
(eliminating `rs1 = rs2 = 0` and `wb.valid = mem.valid = 0` restrictions). -/
theorem mulStage1_uncond_equiv_of_lanes_and_shell {In State Out : Type}
    (rs1Gold rs1Impl rs2Gold rs2Impl : In → State → BitVec 32)
    (opGold opImpl : In → State → BitVec 2)
    (llGold llImpl : BitVec 16 → BitVec 16 → BitVec 32)
    (lhGold lhImpl : BitVec 16 → BitVec 16 → BitVec 2 → BitVec 34)
    (hlGold hlImpl : BitVec 16 → BitVec 16 → BitVec 2 → BitVec 34)
    (hhGold hhImpl : BitVec 16 → BitVec 16 → BitVec 2 → BitVec 32)
    (shellGold shellImpl :
      In → State → (BitVec 32 × BitVec 34 × BitVec 34 × BitVec 32) → Out)
    (hLL : ∀ a b, llGold a b = llImpl a b)
    (hLH : ∀ a b op, lhGold a b op = lhImpl a b op)
    (hHL : ∀ a b op, hlGold a b op = hlImpl a b op)
    (hHH : ∀ a b op, hhGold a b op = hhImpl a b op)
    (hOps : ∀ inp st,
      rs1Gold inp st = rs1Impl inp st ∧
      rs2Gold inp st = rs2Impl inp st ∧
      opGold inp st = opImpl inp st)
    (hShell : ∀ inp st mIn, shellGold inp st mIn = shellImpl inp st mIn) :
    ∀ inp st,
      let aLoG := BitVec.extractLsb' 0 16 (rs1Gold inp st)
      let aHiG := BitVec.extractLsb' 16 16 (rs1Gold inp st)
      let bLoG := BitVec.extractLsb' 0 16 (rs2Gold inp st)
      let bHiG := BitVec.extractLsb' 16 16 (rs2Gold inp st)
      let opG  := opGold inp st
      let aLoI := BitVec.extractLsb' 0 16 (rs1Impl inp st)
      let aHiI := BitVec.extractLsb' 16 16 (rs1Impl inp st)
      let bLoI := BitVec.extractLsb' 0 16 (rs2Impl inp st)
      let bHiI := BitVec.extractLsb' 16 16 (rs2Impl inp st)
      let opI  := opImpl inp st
      shellGold inp st
        (llGold aLoG bLoG, lhGold aLoG bHiG opG, hlGold aHiG bLoG opG, hhGold aHiG bHiG opG) =
      shellImpl inp st
        (llImpl aLoI bLoI, lhImpl aLoI bHiI opI, hlImpl aHiI bLoI opI, hhImpl aHiI bHiI opI) := by
  intro inp st
  obtain ⟨hR1, hR2, hOp⟩ := hOps inp st
  dsimp only
  rw [hR1, hR2, hOp, hLL, hLH, hHL, hHH]
  exact hShell inp st _

/-- Bit-level `AigerSeq.evalComb` specialization of `mulStage1_uncond_equiv_of_lanes_and_shell`:
combines `4` `shippedAriscaProc`-proved combinational AIG lane equalities with a `cecFdProc`-proved
shell equality into full `132`-FF next-state agreement (`<= std3`). -/
theorem mulStage1_evalComb_congr_of_lanes_and_shell {α β : Type}
    (gLL_G gLL_I gLH_G gLH_I gHL_G gHL_I gHH_G gHH_I : AigerSeq)
    (envLL envLH envHL envHH : α → Nat → Bool)
    (shellG shellI : α → List Bool → List Bool → List Bool → List Bool → β)
    (hLL : ∀ iv, gLL_G.evalComb iv = gLL_I.evalComb iv)
    (hLH : ∀ iv, gLH_G.evalComb iv = gLH_I.evalComb iv)
    (hHL : ∀ iv, gHL_G.evalComb iv = gHL_I.evalComb iv)
    (hHH : ∀ iv, gHH_G.evalComb iv = gHH_I.evalComb iv)
    (hShell : ∀ x mLL mLH mHL mHH, shellG x mLL mLH mHL mHH = shellI x mLL mLH mHL mHH) :
    ∀ x,
      shellG x (gLL_G.evalComb (envLL x)) (gLH_G.evalComb (envLH x))
               (gHL_G.evalComb (envHL x)) (gHH_G.evalComb (envHH x)) =
      shellI x (gLL_I.evalComb (envLL x)) (gLH_I.evalComb (envLH x))
               (gHL_I.evalComb (envHL x)) (gHH_I.evalComb (envHH x)) := by
  intro x
  rw [hLL (envLL x), hLH (envLH x), hHL (envHL x), hHH (envHH x)]
  exact hShell x _ _ _ _

private theorem mem_cons_elim {α : Type} {x a : α} {xs : List α}
    (h : x ∈ a :: xs) : x = a ∨ x ∈ xs :=
  List.mem_cons.mp h

end

/-! ## 5. Reusable `runExec` / `runExecBatch` Meta Combinators & Tactics -/

meta section

/-- Fast `O(N)` `ByteArray` encoder matching `BVProgInit.wordsToBytesLE` byte-for-byte (for
`LeanQbe.Attest.runExec` / `runExecBatch` dispatch in `MetaM`). -/
public def wordsToByteArrayLE (ws : List Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (4 * ws.length)
  for w in ws do
    ba := ba.push (UInt8.ofNat (w &&& 0xFF))
    ba := ba.push (UInt8.ofNat ((w >>> 8) &&& 0xFF))
    ba := ba.push (UInt8.ofNat ((w >>> 16) &&& 0xFF))
    ba := ba.push (UInt8.ofNat ((w >>> 24) &&& 0xFF))
  return ba

/-- Extract `(sb, outsE)` from an `ariscaWasmPost (sizedInputs #[sb]) ⟨rc, outsE⟩` proof. -/
public def destructAriscaWasmPost (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post _ insE obsE := hPostTy
    | throwError "bao1x_arisca: unexpected post type{indentExpr hPostTy}"
  let_expr sizedInputs arrE := insE.consumeMData
    | throwError "bao1x_arisca: expected sizedInputs{indentExpr insE}"
  let_expr List.toArray _ listE := arrE.consumeMData
    | throwError "bao1x_arisca: expected array literal{indentExpr arrE}"
  let sb := listE.getArg! 1
  let outsE := obsE.consumeMData.getArg! 1
  return (sb, outsE)

/-- Run a parallel batch of `BVP1` ByteArrays through `LeanQbe.Attest.runExecBatch` on
`shippedAriscaProc wmemCap workCap`, asserting every call achieves `expectedRcs[i]` (default `20`).
-/
public def runExecBatchArisca (wmemCap workCap : Nat) (batch : Array ByteArray)
    (expectedRcs : Array UInt64 := Array.replicate batch.size 20)
    (cfg : ExecConfig := {}) : MetaM (Array (ExecResult × Lean.Expr)) := do
  let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wmemCap) (mkNatLit workCap)
  let rawBatch := batch.map fun bvp => #[bvp]
  let outs ← LeanQbe.Attest.runExecBatch procE rawBatch cfg
  for i in [0:outs.size] do
    let (res, _) := outs[i]!
    let want := expectedRcs.getD i 20
    unless res.rc == want do
      throwError "bao1x_arisca: batch lane #{i} returned rc={res.rc}, expected rc={want}"
  return outs

/-- Run a single `BVP1` ByteArray through `LeanQbe.Attest.runExec` on `shippedAriscaProc`. -/
public def runExecAriscaSingle (wmemCap workCap : Nat) (bvpBA : ByteArray)
    (wantRc : UInt64 := 20) (cfg : ExecConfig := {}) : MetaM (ExecResult × Lean.Expr) := do
  let res ← runExecBatchArisca wmemCap workCap #[bvpBA] #[wantRc] cfg
  return res[0]!

private def evalOptNatK (stx? : Option Syntax) (defaultVal : Nat) : TacticM Nat := do
  match stx? with
  | none => return defaultVal
  | some stx =>
    let e ← Elab.Term.elabTerm stx (some (mkConst ``Nat))
    if let some n := e.consumeMData.rawNatLit? then return n
    match Kernel.whnf (← getEnv) {} e with
    | .ok w =>
      let some n := w.consumeMData.rawNatLit?
        | throwError "bao1x_arisca: expected Nat literal, got{indentExpr w}"
      return n
    | .error _ => throwError "bao1x_arisca: kernel reduction failed on{indentExpr e}"

private partial def evalWordListK (e : Lean.Expr) : MetaM (List Nat) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, hd, tl]) =>
    let some n := (← whnf hd).consumeMData.rawNatLit?
      | throwError "bao1x_arisca: expected Nat literal word, got{indentExpr hd}"
    return n :: (← evalWordListK tl)
  | _ => throwError "bao1x_arisca: expected concrete `List Nat`, got{indentExpr w}"

private partial def unpackPairListExpr (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← unpackPairListExpr tl)
  | _ => throwError "bao1x_arisca: expected concrete list of pairs, got{indentExpr w}"

private def mkAriscaPairProof (gAE gBE hWfA hWfB wsE hPost : Lean.Expr) : MetaM Lean.Expr := do
  let (sbE, outsE) ← destructAriscaWasmPost hPost
  let_expr SizedBytes.mk _ nE := sbE.consumeMData
    | throwError "bao1x_arisca: expected SizedBytes.mk, got{indentExpr sbE}"
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let optListTy := mkApp (mkConst ``Option [.zero]) listNatTy
  let someWs := mkApp2 (mkConst ``Option.some [.zero]) listNatTy wsE
  let hEnc := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) optListTy
      (mkApp2 (mkConst ``encodeAigPairToBvp1) gAE gBE) someWs)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) optListTy someWs)
  let hNat := mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat)
      (mkApp (mkConst ``bvWordsEncodeSplit) wsE) nE)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) nE)
  return mkAppN (mkConst ``aigPair_evalComb_eq_of_ariscaWasmPost)
    #[gAE, gBE, hWfA, hWfB, wsE, nE, outsE, hEnc, hNat, hPost]

private partial def mkListMemAt (elemTy hd : Lean.Expr) (k : Nat) (lst : Lean.Expr) :
    MetaM Lean.Expr := do
  let lw ← whnf lst
  match lw.consumeMData.getAppFnArgs with
  | (``List.cons, #[_, h0, t0]) =>
    if k == 0 then mkAppOptM ``List.mem_cons_self #[some elemTy, some h0, some t0]
    else
      let sub ← mkListMemAt elemTy hd (k - 1) t0
      mkAppOptM ``List.mem_cons_of_mem #[some elemTy, some h0, some hd, some t0, some sub]
  | _ => throwError "jit_arisca_aig_pairs: internal list mismatch"

end

public section

/-- Prove `∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv` for well-formed combinational
(`L = 0`) AIGs `(gA, gB)` via `LeanQbe.Attest.runExec (shippedAriscaProc wmemCap workCap)`. -/
syntax "jit_arisca_aig_pair" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max ppSpace term:max)? : tactic

/-- Prove `∀ p ∈ pairs, ∀ iv : Nat → Bool, p.1.evalComb iv = p.2.evalComb iv` by dispatching all
combinational AIG pairs concurrently in one `LeanQbe.Attest.runExecBatch` call over
`shippedAriscaProc wmemCap workCap`. -/
syntax "jit_arisca_aig_pairs" ppSpace term:max ppSpace term:max
  (ppSpace term:max ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| jit_arisca_aig_pair $gAS $gBS $hWfAS $hWfBS $[$wmS? $wkS?]?) => withMainContext do
    let gAE ← Elab.Term.elabTerm gAS (some (mkConst ``AigerSeq))
    let gBE ← Elab.Term.elabTerm gBS (some (mkConst ``AigerSeq))
    let hWfA ← Elab.Term.elabTerm hWfAS none
    let hWfB ← Elab.Term.elabTerm hWfBS none
    let wmemCap ← evalOptNatK wmS? tier1WmemCap
    let workCap ← evalOptNatK wkS? tier1WorkCap
    let encE := mkApp2 (mkConst ``encodeAigPairToBvp1) gAE gBE
    let encW ← whnf encE
    let_expr Option.some _ wsE := encW.consumeMData
      | throwError "jit_arisca_aig_pair: `encodeAigPairToBvp1` returned `none`"
    let ws ← evalWordListK wsE
    let bvpBA := wordsToByteArrayLE ws
    let (_, hPost) ← runExecAriscaSingle wmemCap workCap bvpBA 20
    let prf ← mkAriscaPairProof gAE gBE hWfA hWfB wsE hPost
    (← getMainGoal).assign prf

  | `(tactic| jit_arisca_aig_pairs $pairsS $hWfsS $[$wmS? $wkS?]?) => withMainContext do
    let pairTy ← mkAppM ``Prod #[mkConst ``AigerSeq, mkConst ``AigerSeq]
    let pairsE ← Elab.Term.elabTerm pairsS (some (mkApp (mkConst ``List [.zero]) pairTy))
    let hWfs ← Elab.Term.elabTerm hWfsS none
    let wmemCap ← evalOptNatK wmS? tier1WmemCap
    let workCap ← evalOptNatK wkS? tier1WorkCap
    let elemExprs ← unpackPairListExpr pairsE
    if elemExprs.isEmpty then throwError "jit_arisca_aig_pairs: empty pair list"
    let mut info : Array (Lean.Expr × Lean.Expr × Lean.Expr) := Array.mkEmpty elemExprs.size
    let mut batch : Array ByteArray := Array.mkEmpty elemExprs.size
    for pE in elemExprs do
      let gAE ← mkAppM ``Prod.fst #[pE]
      let gBE ← mkAppM ``Prod.snd #[pE]
      let encW ← whnf (mkApp2 (mkConst ``encodeAigPairToBvp1) gAE gBE)
      let_expr Option.some _ wsE := encW.consumeMData
        | throwError "jit_arisca_aig_pairs: `encodeAigPairToBvp1` returned `none`"
      let ws ← evalWordListK wsE
      info := info.push (gAE, gBE, wsE)
      batch := batch.push (wordsToByteArrayLE ws)
    let results ← runExecBatchArisca wmemCap workCap batch (Array.replicate elemExprs.size 20)
    let rec buildAll (idx : Nat) (rem : Lean.Expr) : MetaM Lean.Expr := do
      if h : idx < elemExprs.size then
        let hd := elemExprs[idx]
        let w ← whnf rem
        let tl := w.consumeMData.getArg! 2
        let tailP ← buildAll (idx + 1) tl
        let (gAE, gBE, wsE) := info[idx]!
        let (_, hPost) := results[idx]!
        let hMem ← mkListMemAt pairTy hd idx pairsE
        let wfAt ← mkAppM ``And.left #[mkApp2 hWfs hd hMem]
        let wfBt ← mkAppM ``And.right #[mkApp2 hWfs hd hMem]
        let prfI ← mkAriscaPairProof gAE gBE wfAt wfBt wsE hPost
        withLocalDeclD `p pairTy fun pF => do
          let memTy ← mkAppM ``Membership.mem #[rem, pF]
          withLocalDeclD `hp memTy fun hpF => do
            let orP ← mkAppM ``mem_cons_elim #[hpF]
            let leftCase ← withLocalDeclD `heq (← mkEq pF hd) fun heqF => do
              let predLam ← withLocalDeclD `q pairTy fun qF => do
                let q1 ← mkAppM ``Prod.fst #[qF]
                let q2 ← mkAppM ``Prod.snd #[qF]
                let ivTy ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
                let prop ← withLocalDeclD `iv ivTy fun ivF => do
                  mkForallFVars #[ivF] (← mkEq (mkApp2 (mkConst ``AigerSeq.evalComb) q1 ivF)
                    (mkApp2 (mkConst ``AigerSeq.evalComb) q2 ivF))
                mkLambdaFVars #[qF] prop
              let body ← mkEqMPR (← mkCongrArg predLam heqF) prfI
              mkLambdaFVars #[heqF] body
            let rightCase ← withLocalDeclD `htl (← mkAppM ``Membership.mem #[tl, pF]) fun htlF =>
              mkLambdaFVars #[htlF] (mkApp2 tailP pF htlF)
            mkLambdaFVars #[pF, hpF] (← mkAppM ``Or.elim #[orP, leftCase, rightCase])
      else
        withLocalDeclD `p pairTy fun pF => do
          let memTy ← mkAppM ``Membership.mem #[rem, pF]
          withLocalDeclD `hp memTy fun hpF => do
            let p1 ← mkAppM ``Prod.fst #[pF]
            let p2 ← mkAppM ``Prod.snd #[pF]
            let ivTy ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
            let goalTy ← withLocalDeclD `iv ivTy fun ivF => do
              mkForallFVars #[ivF] (← mkEq (mkApp2 (mkConst ``AigerSeq.evalComb) p1 ivF)
                (mkApp2 (mkConst ``AigerSeq.evalComb) p2 ivF))
            let falseP ← mkAppM ``List.not_mem_nil #[hpF]
            mkLambdaFVars #[pF, hpF] (← mkAppOptM ``False.elim #[some goalTy, some falseP])
    (← getMainGoal).assign (← buildAll 0 pairsE)

/-! ## 6. Axiom Hygiene Self-Check (`<= std3`, `0` Custom Axioms) -/

/-- info: 'AriscaMulBridge.aigPair_evalComb_eq_of_ariscaWasmPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms aigPair_evalComb_eq_of_ariscaWasmPost

/-- info: 'AriscaMulBridge.mulStage1_uncond_equiv_of_lanes_and_shell' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in #print axioms mulStage1_uncond_equiv_of_lanes_and_shell

/-- info: 'AriscaMulBridge.mulStage1_evalComb_congr_of_lanes_and_shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mulStage1_evalComb_congr_of_lanes_and_shell

end AriscaMulBridge
