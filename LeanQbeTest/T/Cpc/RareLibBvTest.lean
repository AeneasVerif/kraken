/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Lib.BvAll
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Dag.View
import LeanQbe.T.Examples.Cpc.Dag.Typing
import LeanQbe.T.Examples.Cpc.Dag.Eval
import LeanQbe.T.Examples.Cpc.Dag.Sound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.Rare.Lib.BvAll

/-!
# `Cpc.RareLibBvTest`: BitVec RARE Library ROM, 171/171 VM & `DagView` Soundness Tests (`<= std3`)

Standalone leaf verification suite (`[M6]` private imports only) for CPC Phase 2 PR 2.6
(`Rare/Lib/Bv*.lean`, Gate G2.2):

1. **Registry & `"CPCR"` ROM Sanity**: verifies all 171 BitVec RARE rules have pairwise-distinct
   canonical names, compile deterministically into a single `"CPCR"` ROM (`bvRomBytes`), and
   satisfy `bvRom_encode_sound : SemRomSound`.
2. **171/171 Accepting & Rejecting VM Execution Suite**: executes `rareVmExecStep` against the
   full 171-rule `"CPCR"` ROM on concrete hash-consed `Rare.DagView` fixtures for EVERY rule
   (accepting + wrong-RHS rejecting + wrong-premise rejecting + guard-violation rejecting), plus
   hand-crafted explicit concrete fixtures across all 5 modules.
3. **End-to-End `Dag.DagView` Kernel Soundness**: proves `bvTestDag.Wf`, `SemRomSound` on a
   5-rule cross-module ROM (`BvBasic`, `BvBitwise`, `BvArith`, `BvShift`, `BvExtract`), and
   transfers truth directly to any `Model bvTestDag.sig` via `rareVmExecStep_rom_dag_sound`.
4. **Axiom & Module-Import Firewall Audit**: `#assert_std3` + `AxiomAudit.checkAllowedAxioms`
   (`<= std3`, `0` unsafe) and module-import hygiene across all 8 `Rare.Lib.Bv*` modules.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareLibBvTest

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib

/-! ## 1. Registry & Full 171-Rule `"CPCR"` ROM Sanity -/

private def allUnique (xs : List String) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !rest.contains x && allUnique rest

private def bvRomBytes : ByteArray :=
  bvRomBytes?.getD ByteArray.empty

#guard bvRuleCount == 171
#guard bvVerifiedRules.length == 171
#guard allUnique (bvNamedRules.map Prod.fst)
#guard bvRomBytes?.isSome
#guard bvRomBytes? == encodeVerifiedRom bvVerifiedRules
#guard bvDeferredRules.length == 5

/-! ## 2. Hash-Consed `FTerm` DAG Builder & 171/171 Accepting/Rejecting VM Suite -/

private inductive FTerm where
  | sym (id : Nat) (st : SortTag) (bw : Nat)
  | constOp (op : UInt16)
  | intLit (v : Int)
  | bvLit (w : Nat) (v : Int)
  | app (op : UInt16) (args : List FTerm) (st : SortTag) (bw : Nat)
  deriving BEq, Repr, Inhabited

private structure FNode where
  op : UInt16
  args : Array Nat
  bw : Nat
  constVal : Option Int
  sort : SortTag
  deriving BEq, Repr, Inhabited

private def internFNode (nodes : Array FNode) (nd : FNode) : Array FNode × Nat :=
  match nodes.findIdx? (· == nd) with
  | some i => (nodes, i)
  | none => (nodes.push nd, nodes.size)

private def compileFTerm (nodes : Array FNode) : FTerm → Array FNode × Nat
  | .sym id st bw =>
    -- Encode distinct symbolic leaves via distinct synthetic opcodes >= 0xF000.
    internFNode nodes
      { op := UInt16.ofNat (0xF000 + id), args := #[], bw := bw, constVal := none, sort := st }
  | .constOp op =>
    internFNode nodes
      { op := op, args := #[], bw := 0, constVal := none, sort := .bool }
  | .intLit v =>
    internFNode nodes
      { op := NodeOp.intPos.toUInt16, args := #[], bw := 0, constVal := some v, sort := .int }
  | .bvLit w v =>
    internFNode nodes
      { op := NodeOp.bvLit.toUInt16, args := #[], bw := w, constVal := some v, sort := .bv }
  | .app op args st bw =>
    let (nodes1, argIds) := args.foldl (fun (acc, ids) t =>
      let (acc', id) := compileFTerm acc t
      (acc', ids.push id)) (nodes, #[])
    internFNode nodes1
      { op := op, args := argIds, bw := bw, constVal := none, sort := st }

private def mkRareDag (nodes : Array FNode) : Rare.DagView :=
  let dflt : FNode := { op := 0, args := #[], bw := 0, constVal := none, sort := .bool }
  { nodeOp := fun i => (nodes[i]?.getD dflt).op
    nodeArgs := fun i => (nodes[i]?.getD dflt).args
    nodeBitWidth := fun i => (nodes[i]?.getD dflt).bw
    nodeConst := fun i => (nodes[i]?.getD dflt).constVal
    nodeSort := fun i => (nodes[i]?.getD dflt).sort
    nodeIsNil := fun _ _ => false }

private def compileStep (concl : FTerm) (prems : List FTerm) :
    Rare.DagView × Nat × Array Nat :=
  let (nodes1, cid) := compileFTerm #[] concl
  let (nodes2, pids) := prems.foldl (fun (acc, ids) t =>
    let (acc', id) := compileFTerm acc t
    (acc', ids.push id)) (nodes1, #[])
  (mkRareDag nodes2, cid, pids)

private structure InstEnv where
  termWidths : List (Nat × Nat) := []
  numVals : List (Nat × Nat) := []
  bvLits : List (Nat × Nat × Nat) := []
  hints : Array Nat := #[1, 1, 1]
  defaultW : Nat := 8
  deriving Repr, Inhabited

private def InstEnv.widthOf (e : InstEnv) (r : Nat) : Nat :=
  (e.termWidths.find? (fun p => p.1 == r)).map Prod.snd |>.getD e.defaultW

private def InstEnv.numOf (e : InstEnv) (r : Nat) : Nat :=
  (e.numVals.find? (fun p => p.1 == r)).map Prod.snd |>.getD 2

private def InstEnv.bvLitOf (e : InstEnv) (r : Nat) : Nat × Nat :=
  (e.bvLits.find? (fun p => p.1 == r)).map Prod.snd |>.getD (e.defaultW, 0)

private def setNum (nums : Nat → Option Nat) (rn val : Nat) : Nat → Option Nat :=
  fun k => if k == rn then some val else nums k

private def applyGuardNum (env : InstEnv) (nums : Nat → Option Nat) (g : Guard) :
    Nat → Option Nat :=
  match g with
  | .width rn r => setNum nums rn (env.widthOf r)
  | .sort r (.bv rw) => setNum nums rw (env.widthOf r)
  | .numv rn r =>
    match env.bvLits.find? (fun p => p.1 == r) with
    | some (_, _, z) => setNum nums rn z
    | none => setNum nums rn (env.numOf r)
  | _ => nums

private def instPat (env : InstEnv) (nums : Nat → Option Nat) :
    Pat → Option (FTerm × (Nat → Option Nat))
  | .var r =>
    match env.bvLits.find? (fun p => p.1 == r) with
    | some (_, w, z) => some (.bvLit w (Int.ofNat z), nums)
    | none =>
      match env.numVals.find? (fun p => p.1 == r) with
      | some (_, n) => some (.intLit (Int.ofNat n), nums)
      | none => some (.sym r .bv (env.widthOf r), nums)
  | .wild w => some (.sym (100 + w) .bv env.defaultW, nums)
  | .list _ => none
  | .const c => some (.constOp c, nums)
  | .num r => some (.intLit (Int.ofNat (env.numOf r)), nums)
  | .numx expr =>
    match evalExpr nums expr with
    | some v => some (.intLit (Int.ofNat v), nums)
    | none => none
  | .bvlit rv rw =>
    let (w, z) := env.bvLitOf rv
    some (.bvLit w (Int.ofNat z), setNum nums rw w)
  | .bvx k e1 e2 =>
    match evalBvx nums k e1 e2 with
    | some (w, z) => some (.bvLit w z, nums)
    | none => none
  | .withGuard g body =>
    instPat env (applyGuardNum env nums g) body
  | .app op args =>
    let rec go (ns : Nat → Option Nat) (acc : List FTerm) :
        List Pat → Option (List FTerm × (Nat → Option Nat))
      | [] => some (acc.reverse, ns)
      | p :: ps => do
        let (t, ns') ← instPat env ns p
        go ns' (t :: acc) ps
    do
      let (ts, ns') ← go nums [] args
      some (.app op ts .bv env.defaultW, ns')
  | .appv op se items =>
    let rec goV (ns : Nat → Option Nat) (acc : List FTerm) :
        List Pat → Option (List FTerm × (Nat → Option Nat))
      | [] => some (acc.reverse, ns)
      | .list l :: ps =>
        let len := env.hints[l]?.getD 1
        let elts := (List.range len).map (fun j => .sym (200 + 16 * l + j) .bv env.defaultW)
        goV ns (elts.reverse ++ acc) ps
      | p :: ps => do
        let (t, ns') ← instPat env ns p
        goV ns' (t :: acc) ps
    do
      let (ts, ns') ← goV nums [] items
      if ts.length == 1 && se then
        match ts with
        | [single] => some (single, ns')
        | _ => none
      else
        some (.app op ts .bv env.defaultW, ns')

private def instRule (env : InstEnv) (r : Rule) : Option (FTerm × List FTerm) := do
  let (concl, ns1) ← instPat env (fun _ => none) r.concl
  let rec goPrems (ns : Nat → Option Nat) (acc : List FTerm) :
      List Pat → Option (List FTerm)
    | [] => some acc.reverse
    | p :: ps => do
      let (t, ns') ← instPat env ns p
      goPrems ns' (t :: acc) ps
  let prems ← goPrems ns1 [] r.prems
  some (concl, prems)

/-- Rule-specific valuation overrides for guarded, indexed, or 1-bit rules. -/
private def ruleInstOverrides : List (String × InstEnv) := [
  -- BvBasic: 1-bit ITE & ArithBvConv
  ("bv_ite_equal_children", { termWidths := [(0, 1)] }),
  ("bv_ite_equal_cond_1", { termWidths := [(0, 1)] }),
  ("bv_ite_equal_cond_2", { termWidths := [(0, 1)] }),
  ("bv_ite_equal_cond_3", { termWidths := [(0, 1)] }),
  ("bv_ite_merge_then_if", { termWidths := [(0, 1), (1, 1)] }),
  ("bv_ite_merge_else_if", { termWidths := [(0, 1), (1, 1)] }),
  ("bv_ite_merge_then_else", { termWidths := [(0, 1), (1, 1)] }),
  ("bv_ite_merge_else_else", { termWidths := [(0, 1), (1, 1)] }),
  ("bv_ite_const_children_1", { termWidths := [(0, 1)] }),
  ("bv_ite_const_children_2", { termWidths := [(0, 1)] }),
  ("bv_ite_width_one", { termWidths := [(0, 1)] }),
  ("bv_ite_width_one_not", { termWidths := [(0, 1)] }),
  ("uf_bv2nat_int2bv", { termWidths := [(0, 8)], numVals := [(1, 8)] }),
  ("uf_bv2nat_int2bv_extend", { termWidths := [(0, 8)], numVals := [(1, 12)] }),
  ("uf_bv2nat_int2bv_extract", { termWidths := [(0, 8)], numVals := [(1, 4)] }),
  -- BvBitwise: allOnes constants & concat pullups
  ("bv_not_ones", { bvLits := [(0, 8, 255)] }),
  ("bv_xor_ones", { bvLits := [(0, 8, 255)] }),
  ("bv_and_concat_pullup2", { termWidths := [(0, 8), (1, 5), (2, 3)] }),
  ("bv_and_concat_pullup3", { termWidths := [(0, 8), (1, 5), (2, 3)] }),
  ("bv_or_concat_pullup2", { termWidths := [(0, 8), (1, 5), (2, 3)] }),
  ("bv_or_concat_pullup3", { termWidths := [(0, 8), (1, 5), (2, 3)] }),
  ("bv_xor_concat_pullup2", { termWidths := [(0, 8), (1, 5), (2, 3)] }),
  ("bv_xor_concat_pullup3", { termWidths := [(0, 8), (1, 5), (2, 3)] }),
  -- BvArith: pow2 division/remainder/multiplication
  ("bv_udiv_pow2_not_one", { bvLits := [(1, 8, 4), (2, 2, 0)] }),
  ("bv_urem_pow2_not_one", { bvLits := [(1, 8, 4), (2, 6, 0)] }),
  ("bv_mult_pow2_1", { bvLits := [(1, 8, 4), (3, 2, 0)], numVals := [(2, 5)] }),
  ("bv_mult_pow2_2", { bvLits := [(1, 8, 252), (3, 2, 0)], numVals := [(2, 5)] }),
  ("bv_mult_pow2_2b", { bvLits := [(1, 8, 252), (3, 2, 0)], numVals := [(2, 5)] }),
  -- BvShift: constant shifts & rotations
  ("bv_shl_by_const_1", { bvLits := [(1, 8, 3)] }),
  ("bv_shl_by_const_2", { bvLits := [(1, 8, 8)] }),
  ("bv_lshr_by_const_1", { bvLits := [(1, 8, 3)] }),
  ("bv_lshr_by_const_2", { bvLits := [(1, 8, 8)] }),
  ("bv_ashr_by_const_1", { bvLits := [(1, 8, 3)] }),
  ("bv_ashr_by_const_2", { bvLits := [(1, 8, 8)] }),
  ("bv_rotate_left_eliminate_1", { numVals := [(1, 3)] }),
  ("bv_rotate_left_eliminate_2", { numVals := [(1, 8)] }),
  ("bv_rotate_right_eliminate_1", { numVals := [(1, 3)] }),
  ("bv_rotate_right_eliminate_2", { numVals := [(1, 8)] }),
  -- BvExtract: extract/concat/extend bounds
  ("bv_extract_whole", { termWidths := [(0, 8)], numVals := [(1, 7)] }),
  ("bv_extract_extract", { numVals := [(1, 3), (2, 1), (3, 6), (4, 2)] }),
  ("bv_extract_not", { numVals := [(1, 5), (2, 2)] }),
  ("bv_extract_concat_1", { termWidths := [(0, 4), (1, 4)], numVals := [(2, 3), (3, 1)] }),
  ("bv_extract_concat_2", { termWidths := [(0, 4), (1, 4)], numVals := [(2, 6), (3, 2)] }),
  ("bv_extract_concat_3", { termWidths := [(0, 4), (1, 4)], numVals := [(2, 7), (3, 4)] }),
  ("bv_extract_concat_4",
    { termWidths := [(0, 4), (1, 4), (2, 4)], numVals := [(3, 7), (4, 4)] }),
  ("bv_concat_extract_merge", { numVals := [(1, 7), (2, 4), (3, 3), (4, 1)] }),
  ("bv_eq_extract_elim1", { termWidths := [(0, 8), (1, 3)], numVals := [(2, 5), (3, 3)] }),
  ("bv_eq_extract_elim2", { termWidths := [(0, 8), (1, 4)], numVals := [(2, 3)] }),
  ("bv_eq_extract_elim3", { termWidths := [(0, 8), (1, 5)], numVals := [(2, 7), (3, 3)] }),
  ("bv_zero_extend_eliminate", { numVals := [(1, 4)] }),
  ("bv_merge_sign_extend_1", { numVals := [(1, 3), (2, 4)] }),
  ("bv_merge_sign_extend_2", { numVals := [(1, 3), (2, 4)] }),
  ("bv_merge_zero_extend", { numVals := [(1, 3), (2, 4)] }),
  ("bv_extract_sign_extend_1", { termWidths := [(0, 4)], numVals := [(1, 3), (2, 1), (3, 4)] }),
  ("bv_extract_sign_extend_2", { termWidths := [(0, 4)], numVals := [(1, 6), (2, 2), (3, 4)] }),
  ("bv_extract_sign_extend_3", { termWidths := [(0, 4)], numVals := [(1, 7), (2, 4), (3, 4)] }),
  ("bv_zero_extend_eq_const_1", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_zero_extend_eq_const_2", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_sign_extend_eq_const_1", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_sign_extend_eq_const_2", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_zero_extend_ult_const_1", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_zero_extend_ult_const_2", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_sign_extend_ult_const_1", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_sign_extend_ult_const_2", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_sign_extend_ult_const_3", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] }),
  ("bv_sign_extend_ult_const_4", { termWidths := [(0, 4), (1, 8)], numVals := [(2, 4)] })
]

private def envForRule (name : String) : InstEnv :=
  (ruleInstOverrides.find? (fun p => p.1 == name)).map Prod.snd |>.getD {}

private def corruptConcl (concl : FTerm) : FTerm :=
  match concl with
  | .app op [lhs, _] st bw =>
    .app op [lhs, .sym 999 .bv 8] st bw
  | _ => .sym 999 .bool 0

private def checkSingleRule (idx : Nat) (name : String) (vr : VerifiedRule) : Bool :=
  let env := envForRule name
  let hints := Array.replicate vr.rule.nList 1
  match instRule env vr.rule with
  | none => false
  | some (concl, prems) =>
    let (dagOk, cidOk, pidsOk) := compileStep concl prems
    let accOk := rareVmExecStep dagOk bvRomBytes idx cidOk pidsOk hints
    let (dagBadRhs, cidBadRhs, pidsBadRhs) := compileStep (corruptConcl concl) prems
    let rejRhs := !rareVmExecStep dagBadRhs bvRomBytes idx cidBadRhs pidsBadRhs hints
    let rejPrem :=
      if prems.isEmpty then true
      else
        let badPrems := (.sym 998 .bool 0) :: prems.tail
        let (dagBadP, cidBadP, pidsBadP) := compileStep concl badPrems
        !rareVmExecStep dagBadP bvRomBytes idx cidBadP pidsBadP hints
    accOk && rejRhs && rejPrem

private def failingRuleNames : List String :=
  (bvNamedRules.zipIdx).filterMap fun ((name, vr), idx) =>
    if checkSingleRule idx name vr then none else some name

#guard failingRuleNames.isEmpty

/-- Explicit guard-violation rejecting tests across key guarded BV rules. -/
private def guardViolationCases : List (String × InstEnv) := [
  ("bv_ult_zero_1", { bvLits := [(1, 8, 3)] }),            -- violates gLitZero
  ("bv_not_ones", { bvLits := [(0, 8, 7)] }),              -- violates gLitOnes
  ("bv_udiv_pow2_not_one", { bvLits := [(1, 8, 6), (2, 2, 0)] }), -- violates gLitPow2
  ("bv_shl_by_const_1", { bvLits := [(1, 8, 0)] }),        -- violates 0 < c
  ("bv_shl_by_const_2", { bvLits := [(1, 8, 3)] }),        -- violates w <= c
  ("bv_rotate_left_eliminate_1", { numVals := [(1, 8)] }), -- violates k % w != 0
  ("bv_rotate_left_eliminate_2", { numVals := [(1, 3)] }), -- violates k % w == 0
  ("bv_extract_whole", { termWidths := [(0, 8)], numVals := [(1, 6)] }), -- violates hi+1 == w
  ("bv_zero_extend_eliminate", { numVals := [(1, 0)] }),   -- violates 0 < k
  ("uf_bv2nat_int2bv", { termWidths := [(0, 8)], numVals := [(1, 4)] }) -- violates n == w
]

private def checkGuardViolation (name : String) (badEnv : InstEnv) : Bool :=
  match bvRuleIndex? name, bvRuleByName? name with
  | some idx, some vr =>
    match instRule badEnv vr.rule with
    | none => true
    | some (concl, prems) =>
      let (dag, cid, pids) := compileStep concl prems
      !rareVmExecStep dag bvRomBytes idx cid pids (Array.replicate vr.rule.nList 1)
  | _, _ => false

#guard guardViolationCases.all (fun (name, env) => checkGuardViolation name env)

/-! ### Hand-Crafted Explicit Concrete Fixtures (Independent of `Pat` ASTs) -/

private def mkBvSym (id w : Nat) : FTerm := .sym id .bv w
private def mkEq (a b : FTerm) : FTerm := .app NodeOp.eq.toUInt16 [a, b] .bool 0
private def mkNot (a : FTerm) : FTerm := .app NodeOp.not.toUInt16 [a] .bool 0
private def mkBvOp (op : NodeOp) (args : List FTerm) (w : Nat) : FTerm :=
  .app op.toUInt16 args .bv w
private def mkBoolOp (op : NodeOp) (args : List FTerm) : FTerm :=
  .app op.toUInt16 args .bool 0

private def runExplicit (name : String) (concl : FTerm) (prems : List FTerm := [])
    (hints : Array Nat := #[]) : Bool :=
  match bvRuleIndex? name with
  | none => false
  | some idx =>
    let (dag, cid, pids) := compileStep concl prems
    rareVmExecStep dag bvRomBytes idx cid pids hints

-- Accepting explicit fixtures across all 5 modules
#guard runExplicit "bv_ult_zero_1"
  (mkEq (mkBoolOp .bvult [.bvLit 8 0, mkBvSym 0 8])
    (mkNot (mkEq (mkBvSym 0 8) (.bvLit 8 0))))
#guard runExplicit "bv_nand_eliminate"
  (mkEq (mkBvOp .bvnand [mkBvSym 0 8, mkBvSym 1 8] 8)
    (mkBvOp .bvnot [mkBvOp .bvand [mkBvSym 0 8, mkBvSym 1 8] 8] 8))
#guard runExplicit "bv_xor_simplify_1"
  (mkEq (mkBvOp .bvxor [mkBvSym 10 8, mkBvSym 0 8, mkBvSym 11 8, mkBvSym 0 8, mkBvSym 12 8] 8)
    (mkBvOp .bvxor [mkBvSym 10 8, mkBvSym 11 8, mkBvSym 12 8] 8))
  [] #[1, 1, 1]
#guard runExplicit "bv_udiv_pow2_not_one"
  (mkEq (mkBvOp .bvudiv [mkBvSym 0 8, .bvLit 8 4] 8)
    (mkBvOp .bvconcat [.bvLit 2 0, mkBvOp .bvextract [.intLit 7, .intLit 2, mkBvSym 0 8] 6] 8))
#guard runExplicit "bv_shl_by_const_1"
  (mkEq (mkBvOp .bvshl [mkBvSym 0 8, .bvLit 8 3] 8)
    (mkBvOp .bvconcat [mkBvOp .bvextract [.intLit 4, .intLit 0, mkBvSym 0 8] 5, .bvLit 3 0] 8))
#guard runExplicit "bv_rotate_left_eliminate_1"
  (mkEq (mkBvOp .bvRotateLeft [.intLit 3, mkBvSym 0 8] 8)
    (mkBvOp .bvconcat
      [mkBvOp .bvextract [.intLit 4, .intLit 0, mkBvSym 0 8] 5,
       mkBvOp .bvextract [.intLit 7, .intLit 5, mkBvSym 0 8] 3] 8))
#guard runExplicit "bv_extract_concat_2"
  (mkEq (mkBvOp .bvextract [.intLit 6, .intLit 2,
      mkBvOp .bvconcat [mkBvSym 1 4, mkBvSym 0 4] 8] 5)
    (mkBvOp .bvconcat
      [mkBvOp .bvextract [.intLit 2, .intLit 0, mkBvSym 1 4] 3,
       mkBvOp .bvextract [.intLit 3, .intLit 2, mkBvSym 0 4] 2] 5))
#guard runExplicit "bv_zero_extend_eq_const_1"
  (mkEq (mkEq (mkBvOp .bvZeroExtend [.intLit 4, mkBvSym 0 4] 8) (mkBvSym 1 8))
    (mkEq (mkBvSym 0 4) (mkBvOp .bvextract [.intLit 3, .intLit 0, mkBvSym 1 8] 4)))
  [mkBoolOp .bvult [mkBvSym 1 8, .bvLit 8 16]]

-- Rejecting explicit fixtures (wrong constant, wrong extract bound, missing/bad premise)
#guard !runExplicit "bv_ult_zero_1"
  (mkEq (mkBoolOp .bvult [.bvLit 8 1, mkBvSym 0 8])
    (mkNot (mkEq (mkBvSym 0 8) (.bvLit 8 0))))
#guard !runExplicit "bv_udiv_pow2_not_one"
  (mkEq (mkBvOp .bvudiv [mkBvSym 0 8, .bvLit 8 6] 8)
    (mkBvOp .bvconcat [.bvLit 2 0, mkBvOp .bvextract [.intLit 7, .intLit 2, mkBvSym 0 8] 6] 8))
#guard !runExplicit "bv_shl_by_const_1"
  (mkEq (mkBvOp .bvshl [mkBvSym 0 8, .bvLit 8 3] 8)
    (mkBvOp .bvconcat [mkBvOp .bvextract [.intLit 5, .intLit 0, mkBvSym 0 8] 6, .bvLit 3 0] 8))
#guard !runExplicit "bv_zero_extend_eq_const_1"
  (mkEq (mkEq (mkBvOp .bvZeroExtend [.intLit 4, mkBvSym 0 4] 8) (mkBvSym 1 8))
    (mkEq (mkBvSym 0 4) (mkBvOp .bvextract [.intLit 3, .intLit 0, mkBvSym 1 8] 4)))
  [mkBoolOp .bvult [mkBvSym 1 8, .bvLit 8 8]]

/-! ## 3. End-to-End Kernel-Verified `Dag.DagView` (`Wf` + `SemRomSound`) -/

private def bvExecRomRules : List VerifiedRule :=
  [ toVerifiedRule BvBasic.bv_ult_zero_2
  , toVerifiedRule BvBitwise.bv_xor_duplicate
  , toVerifiedRule BvArith.bv_add_zero
  , toVerifiedRule BvShift.bv_shl_zero
  , toVerifiedRule BvExtract.bv_zero_extend_eliminate_0
  ]

private def bvExecRomBytes : ByteArray :=
  (encodeVerifiedRom bvExecRomRules).getD ByteArray.empty

private theorem bvExecRom_eq_some :
    ∃ rom, encodeVerifiedRom bvExecRomRules = some rom ∧ bvExecRomBytes = rom := by
  have hsome : (encodeVerifiedRom bvExecRomRules).isSome = true := by decide
  cases h : encodeVerifiedRom bvExecRomRules with
  | none => simp [h] at hsome
  | some rom => exact ⟨rom, rfl, by simp [bvExecRomBytes, h]⟩

private theorem bvExecRom_sound : SemRomSound bvExecRomBytes := by
  rcases bvExecRom_eq_some with ⟨rom, henc, hrom⟩
  rw [hrom]
  exact encodeVerifiedRom_sound henc

private def finalizeBvProb (sorts : Array SortRec) (syms : Array SymRec)
    (nodes : Array NodeRec) (lits : Array UInt64) (asserts : Array TermId) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := 0,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := 0, nDt := 0, probBytes := 0, romBytes := 0 }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool := #[], lits, asserts, lemmas := #[], dt := #[] }

private def emptyBvCert : Cert :=
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
      nSteps := 0, stepWords := 0, maxDepth := 0, auxBytes := 0, scratchBytes := 0 }
  { header := hdr, sortsX := #[], symsX := #[], nodesX := #[], poolX := #[],
    litsX := #[], steps := #[], aux := [] }

-- Nodes (0..13):
--  0: symRef a : BV8
--  1: bvLit 0#8 : BV8
--  2: boolFalse : Bool
--  3: intPos 0 : Int
--  4: bvult(0, 1) : Bool
--  5: eq(4, 2) : Bool           -- Rule 0 (`BvBasic.bv_ult_zero_2`)
--  6: bvxor(0, 0) : BV8
--  7: eq(6, 1) : Bool           -- Rule 1 (`BvBitwise.bv_xor_self`)
--  8: bvadd(0, 1) : BV8
--  9: eq(8, 0) : Bool           -- Rule 2 (`BvArith.bv_add_zero`)
-- 10: bvshl(1, 0) : BV8
-- 11: eq(10, 1) : Bool          -- Rule 3 (`BvShift.bv_shl_zero`)
-- 12: bvZeroExtend(3, 0) : BV8
-- 13: eq(12, 0) : Bool          -- Rule 4 (`BvExtract.bv_zero_extend_eliminate_0`)
private def bvTestDag : Dag.DagView :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 }
     , { self := 2, kind := .bv,   a := 8, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 } ]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 2 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16,        ar := .literal, sortId := 2 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16,    ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16,       ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvult.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 4, a1 := 2, op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.bvxor.toUInt16,        ar := .inline2, sortId := 2 }
     , { a0 := 6, a1 := 1, op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvadd.toUInt16,        ar := .inline2, sortId := 2 }
     , { a0 := 8, a1 := 0, op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.bvshl.toUInt16,        ar := .inline2, sortId := 2 }
     , { a0 := 10, a1 := 1, op := NodeOp.eq.toUInt16,          ar := .inline2, sortId := 0 }
     , { a0 := 3, a1 := 0, op := NodeOp.bvZeroExtend.toUInt16, ar := .inline2, sortId := 2 }
     , { a0 := 12, a1 := 0, op := NodeOp.eq.toUInt16,          ar := .inline2, sortId := 0 } ]
  let prob := finalizeBvProb sorts syms nodes #[0] #[]
  { prob, cert := emptyBvCert }

#guard bvTestDag.checkWf
#guard rareVmExecStep (toRareDagView bvTestDag) bvExecRomBytes 0 5 #[] #[]
#guard rareVmExecStep (toRareDagView bvTestDag) bvExecRomBytes 1 7 #[] #[]
#guard rareVmExecStep (toRareDagView bvTestDag) bvExecRomBytes 2 9 #[] #[]
#guard rareVmExecStep (toRareDagView bvTestDag) bvExecRomBytes 3 11 #[] #[]
#guard rareVmExecStep (toRareDagView bvTestDag) bvExecRomBytes 4 13 #[] #[]

private theorem checkDagWf_emptyBvCert {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hpFr : p.wellFramedB = true) (hpDt : (p.header.nDt != 0) = false)
    (hpS : resolveSortTable? p.sorts.toList #[] = some pSorts)
    (hpSy : resolveSymTable? p.pool pSorts p.syms.toList #[] = some pSyms)
    (hpN : validateNodeTable? p.pool p.lits pSorts pSyms p.nodes.toList #[] = some pNodes)
    (hAss : allBoolNodeIdsB pNodes p.asserts.toList = true)
    (hLem : allBoolNodeIdsB pNodes p.lemmas.toList = true) :
    DagWf p emptyBvCert := by
  have hvp : validateProbTables? p = some (pSorts, pSyms, pNodes) := by
    unfold validateProbTables?
    simp only [hpFr, hpDt, hpS, hpSy, hpN, hAss, hLem, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bind.bind, Option.bind]
  have hcFr : emptyBvCert.wellFramedB = true := by decide
  have hcS : resolveSortTable? emptyBvCert.sortsX.toList pSorts = some pSorts := rfl
  have hcSy : resolveSymTable? emptyBvCert.poolX pSorts emptyBvCert.symsX.toList pSyms =
      some pSyms := rfl
  have hcN : validateNodeTable? emptyBvCert.poolX emptyBvCert.litsX pSorts pSyms
      emptyBvCert.nodesX.toList pNodes = some pNodes := rfl
  have hSt : validateCertStepsLoop p emptyBvCert pNodes 0 #[] []
      emptyBvCert.steps.toList = true := rfl
  unfold DagWf checkDagWf
  simp only [hcFr, hvp, hcS, hcSy, hcN, hSt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem vCons {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {r : NodeRec} {rs : List NodeRec} {acc out : Array ValidNodeInfo} {info : ValidNodeInfo}
    (h1 : validateNodeRec? pool lits sorts syms acc r = some info)
    (h2 : validateNodeTable? pool lits sorts syms rs (acc.push info) = some out) :
    validateNodeTable? pool lits sorts syms (r :: rs) acc = some out := by
  simp only [validateNodeTable?, h1, h2]

private theorem vSymRef {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 sid : UInt32} {skind : SymKind} {ret : SmtSort}
    (hsid : sorts[sid.toNat]? = some ret)
    (hsym : syms[a0.toNat]? = some (skind, { args := [], ret := ret })) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := sid } =
      some { sort := ret, varSymId? := if skind == .varSym then some a0.toNat else none } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hsym with ⟨hltSy, hgetSy⟩
  have hneOp : (NodeOp.symRef != NodeOp.symRef) = false := rfl
  unfold validateNodeRec?
  simp only [hltS, hltSy, ↓reduceDIte, hgetS, hgetSy, NodeOp.ofUInt16?_toUInt16, hneOp,
    bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    beq_self_eq_true, Bool.and_self, Bind.bind, Option.bind]

private theorem vInline0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (htyp : checkOpTypingB acc op [] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 0, op := op.toUInt16, ar := .inline0, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, htyp]

private theorem vInline2 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 a1 sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size) (ha1 : a1.toNat < acc.size)
    (htyp : checkOpTypingB acc op [a0.toNat, a1.toNat] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1, op := op.toUInt16, ar := .inline2, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  have h0 : ¬ a0.toNat ≥ acc.size := by omega
  have h1 : ¬ a1.toNat ≥ acc.size := by omega
  unfold validateNodeRec?
  simp only [hltS, ↓reduceDIte, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, h0, h1, htyp,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]

private theorem vIntPos0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} (hsid : sorts[sid.toNat]? = some .int) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .int, natLit? := some 0 } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, extractLitLimbs?, nonZeroTopLimbB, limbsToNat]

private theorem vBvLit0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} {w : Nat} (hsid : sorts[sid.toNat]? = some (.bv w))
    (hlit0 : lits[0]? = some 0) (hcan : bvLitCanonicalB w [0] = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .bv w } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hlit0 with ⟨hltL, hgetL⟩
  have hnotgt : ¬ (0 + 1 > lits.size) := by omega
  have hlimbs : extractLitLimbs? lits 0 1 = some [0] := by
    simp [extractLitLimbs?, hltL, hgetL]
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hnotgt, hlimbs, hcan]

private abbrev bvTestSorts : Array SmtSort := #[.bool, .int, .bv 8]
private abbrev bvTestSyms : Array (SymKind × FunSig) := #[(.funSym, { args := [], ret := .bv 8 })]
private abbrev bvTestNodes : Array ValidNodeInfo :=
  #[ { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bool }, { sort := .int, natLit? := some 0 }
   , { sort := .bool }, { sort := .bool }
   , { sort := .bv 8 }, { sort := .bool }
   , { sort := .bv 8 }, { sort := .bool }
   , { sort := .bv 8 }, { sort := .bool }
   , { sort := .bv 8 }, { sort := .bool } ]

private theorem bvTestDag_wf : bvTestDag.Wf := by
  have hpN : validateNodeTable? bvTestDag.prob.pool bvTestDag.prob.lits
      bvTestSorts bvTestSyms bvTestDag.prob.nodes.toList #[] = some bvTestNodes := by
    apply vCons (vSymRef rfl rfl)
    apply vCons (vBvLit0 (w := 8) rfl rfl (by decide))
    apply vCons (vInline0 (declSort := .bool) rfl rfl rfl
      (by dsimp only [checkOpTypingB]; simp))
    apply vCons (vIntPos0 rfl)
    apply vCons (vInline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp))
    apply vCons (vInline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vCons (vInline2 (declSort := .bv 8) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vCons (vInline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vCons (vInline2 (declSort := .bv 8) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vCons (vInline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vCons (vInline2 (declSort := .bv 8) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp))
    apply vCons (vInline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vCons (vInline2 (declSort := .bv 8) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp; decide))
    apply vCons (vInline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
      (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    rfl
  exact checkDagWf_emptyBvCert (by decide) (by decide) rfl rfl hpN rfl rfl

private theorem bvTestDag_resolvedSorts :
    bvTestDag.resolvedSorts = #[.bool, .int, .bv 8] := rfl

private theorem bvTestDag_sortOf (i : Nat) :
    bvTestDag.sortOf i = (#[.bool, .int, .bv 8][i]?).getD .bool := by
  simp [Dag.DagView.sortOf, bvTestDag_resolvedSorts]

private theorem bvTestDag_nodeSort (n : Nat) :
    bvTestDag.nodeSort n =
      if n == 0 || n == 1 || n == 6 || n == 8 || n == 10 || n == 12 then .bv 8
      else if n == 3 then .int
      else .bool := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
    unfold Dag.DagView.nodeSort
    simp only [bvTestDag_sortOf]
    simp [Dag.DagView.nodeRec?, bvTestDag, finalizeBvProb, emptyBvCert]
  | n + 14 =>
    have h1 : ¬ (n + 14 < 14) := by omega
    unfold Dag.DagView.nodeSort Dag.DagView.nodeRec?
    simp [bvTestDag, finalizeBvProb, emptyBvCert, h1]

private theorem toRareDagView_bvTestDag :
    toRareDagView bvTestDag =
      { nodeOp := bvTestDag.nodeOpCode
        nodeArgs := fun nid =>
          match bvTestDag.nodeChildren? nid with | some cs => cs.toArray | none => #[]
        nodeBitWidth := fun n =>
          if n == 0 || n == 1 || n == 6 || n == 8 || n == 10 || n == 12 then 8 else 0
        nodeConst := fun n => if n == 1 || n == 3 then some 0 else none
        nodeSort := fun n =>
          if n == 0 || n == 1 || n == 6 || n == 8 || n == 10 || n == 12 then .bv
          else if n == 3 then .int
          else .bool
        nodeSortId := bvTestDag.nodeSortId
        nodeIsNil := rareNodeIsNil bvTestDag } := by
  simp only [toRareDagView]
  congr 1
  · funext n
    unfold Dag.DagView.nodeBitWidth
    rw [bvTestDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => decide
    | n + 14 => simp
  · funext n
    unfold rareNodeConst rareBvLitConst? Dag.DagView.intLitAt?
    simp only [Bind.bind, Option.bind, bvTestDag_nodeSort, bvTestDag_sortOf]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp [Dag.DagView.nodeRec?, Dag.DagView.litsForNode, bvTestDag, finalizeBvProb,
        emptyBvCert, extractLitLimbs?, nonZeroTopLimbB, limbsToNat, bvLitCanonicalB]
      try rfl
    | n + 14 =>
      have h1 : ¬ (n + 14 < 14) := by omega
      simp [Dag.DagView.nodeRec?, bvTestDag, finalizeBvProb, emptyBvCert, h1]
  · funext n
    rw [bvTestDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => decide
    | n + 14 => simp [sortTagOfSmtSort]

private theorem dag_step_bvBasic_ultZero2 (M : Model bvTestDag.sig) (env : VarEnv M.R M.U M.D) :
    bvTestDag.holdsNode M 5 env :=
  rareVmExecStep_rom_dag_sound bvTestDag_wf M bvExecRom_sound
    (ruleId := 0) (concl := 5) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc) (by rw [toRareDagView_bvTestDag]; decide)
    env (by intro _ hc; cases hc)

private theorem dag_step_bvBitwise_xorSelf (M : Model bvTestDag.sig) (env : VarEnv M.R M.U M.D) :
    bvTestDag.holdsNode M 7 env :=
  rareVmExecStep_rom_dag_sound bvTestDag_wf M bvExecRom_sound
    (ruleId := 1) (concl := 7) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc) (by rw [toRareDagView_bvTestDag]; decide)
    env (by intro _ hc; cases hc)

private theorem dag_step_bvArith_addZero (M : Model bvTestDag.sig) (env : VarEnv M.R M.U M.D) :
    bvTestDag.holdsNode M 9 env :=
  rareVmExecStep_rom_dag_sound bvTestDag_wf M bvExecRom_sound
    (ruleId := 2) (concl := 9) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc) (by rw [toRareDagView_bvTestDag]; decide)
    env (by intro _ hc; cases hc)

private theorem dag_step_bvShift_shlZero (M : Model bvTestDag.sig) (env : VarEnv M.R M.U M.D) :
    bvTestDag.holdsNode M 11 env :=
  rareVmExecStep_rom_dag_sound bvTestDag_wf M bvExecRom_sound
    (ruleId := 3) (concl := 11) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc) (by rw [toRareDagView_bvTestDag]; decide)
    env (by intro _ hc; cases hc)

private theorem dag_step_bvExtract_zext0 (M : Model bvTestDag.sig) (env : VarEnv M.R M.U M.D) :
    bvTestDag.holdsNode M 13 env :=
  rareVmExecStep_rom_dag_sound bvTestDag_wf M bvExecRom_sound
    (ruleId := 4) (concl := 13) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc) (by rw [toRareDagView_bvTestDag]; decide)
    env (by intro _ hc; cases hc)

/-! ## 4. Strict `<= std3` Axiom & Module-Import Firewall Audits -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.bvRom_encode_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.bvNamedRules
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic.bv_ult_add_one
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic.bv_ite_merge_then_if
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic.uf_bv2nat_int2bv_extend
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise.bv_xor_simplify_3
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise.bv_and_concat_pullup2
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith.bv_mult_pow2_2b
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith.bv_smod_eliminate
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift.bv_ashr_by_const_1
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift.bv_rotate_right_eliminate_1
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract.bv_eq_extract_elim1
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract.bv_sign_extend_ult_const_4
#assert_std3 LeanQbeTest.T.Cpc.RareLibBvTest.bvExecRom_sound
#assert_std3 LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvBasic_ultZero2
#assert_std3 LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvBitwise_xorSelf
#assert_std3 LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvArith_addZero
#assert_std3 LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvShift_shlZero
#assert_std3 LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvExtract_zext0

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.bvNamedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.bvVerifiedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.bvRom_encode_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic.bvBasicNamedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise.bvBitwiseNamedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith.bvArithNamedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift.bvShiftNamedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract.bvExtractNamedRules,
    ``LeanQbeTest.T.Cpc.RareLibBvTest.bvExecRom_sound,
    ``LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvBasic_ultZero2,
    ``LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvBitwise_xorSelf,
    ``LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvArith_addZero,
    ``LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvShift_shlZero,
    ``LeanQbeTest.T.Cpc.RareLibBvTest.dag_step_bvExtract_zext0
  ]

run_cmd do
  let env ← getEnv
  for modNm in
      [ `LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.BvAll ] do
    let some idx := env.getModuleIdx? modNm
      | throwError "Missing module {modNm}"
    let imps := env.header.moduleData[idx.toNat]!.imports
    for imp in imps do
      let modStr := imp.module.toString
      if imp.isMeta && imp.isExported && modStr != "Init" && !modStr.startsWith "Init." then
        throwError "{modNm} exposes public meta import {imp.module}"
      if imp.isExported && (modStr.endsWith "Tactics" || imp.module == `Lean) then
        throwError "{modNm} publicly imports forbidden meta/tactic module {imp.module}"

end

end LeanQbeTest.T.Cpc.RareLibBvTest
