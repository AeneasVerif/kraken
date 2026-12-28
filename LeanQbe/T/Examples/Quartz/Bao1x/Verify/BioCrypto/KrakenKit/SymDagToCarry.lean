/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioSymExec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.LimbPolyCert
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.LimbGrindExt

/-!
# Direct `BioSymExec` ↔ `LimbPolyCert` Carry-Elimination Bridge (`KrakenKit.SymDagToCarry`)

Bridges `BioSymTree.SymDag` (`BitVec 32` flat let-DAGs produced by `BioSymExec`) directly to
`LimbPolyCert.CarryEq` (`Int` carry-chain polynomial certificates) with zero manual transcription:

1. **Integer Environment & Node Lookup (`dagIntEnv`, `SymDag.nodeAt?`, `SymDag.validNode?`):**
   maps every DAG node ID `i` to `Int.ofNat (dag.eval env i).toNat` and connects `validNode?`
   unconditionally to `evalSymNode` under `dag.Wf`.
2. **O(1) Per-Equation DAG Certificate Verifier (`checkDagCarryEq`, `checkDagCarryElim`):**
   certifies `mul32`, `addc32` (1-stage & 2-stage ADC), `subb32` (1-stage & 2-stage SBB),
   `wmac32` (`wmac0` + both 2-stage WMAC shapes), `splitBit` (`srl`/`and`), and safe `linEq`
   patterns (`lit`, zero-add/sub alias, `sltu _ 0`, no-overflow carry sums) against `SymDag`.
3. **Automatic Single-Pass Extractor (`extractCarryEqs`, `extractCarryEqs_holds`):**
   extracts all matching hardware `CarryEq`s from `SymDag` in one topological pass and certifies
   `CarryEqsHold (dagIntEnv dag env) (extractCarryEqs dag)`.
4. **Master One-Shot Soundness (`bioSymExec_carryElim_sound`):**
   composes `bioExecBundle_of_execBioBlockImg` + `extractCarryEqs_holds` +
   `evalPoly_eq_of_checkCarryElim`, validated end-to-end on the real 45-instruction
   `x25519_3core_c1` `fe_mul_bfifo` block (`BioSymExec.c1FeMulResult`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.LimbGrindExt
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `dagIntEnv` & Structural `SymDag` Node Lookup -/

/-- Lift a `SymDag` `BitVec 32` evaluation into `Nat → Int` for `LimbPolyCert`. -/
noncomputable def dagIntEnv (dag : SymDag) (env : Nat → BitVec 32) (i : Nat) : Int :=
  Int.ofNat (dag.eval env i).toNat

/-- Structurally recursive list index lookup (zero `GetElem?` overhead in kernel reduction). -/
noncomputable def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => listGet? as n

/-- Lookup node `idx` in `dag` (`revNodes` is newest-first, so node `idx` sits at
`dag.size - 1 - idx`). -/
noncomputable def SymDag.nodeAt? (dag : SymDag) (idx : Nat) : Option SymNode :=
  if idx < dag.size then listGet? dag.revNodes (dag.size - 1 - idx) else none

/-- Check that every child index referenced by `SymNode` is strictly less than `idx`. -/
noncomputable def SymNode.refsLt (idx : Nat) : SymNode → Bool
  | .lit _ | .var _ => true
  | .add a b | .sub a b | .xor a b | .and a b | .or a b | .sltu a b | .slt a b
  | .sll a b | .srl a b | .sra a b | .mul a b | .mulh a b | .mulhsu a b | .mulhu a b =>
    a < idx && b < idx

/-- Acyclic node lookup: returns `some n` iff `dag.nodeAt? idx = some n` and all children of `n`
are strictly `< idx`. -/
noncomputable def SymDag.validNode? (dag : SymDag) (idx : Nat) : Option SymNode :=
  match dag.nodeAt? idx with
  | some n => if n.refsLt idx then some n else none
  | none => none

private theorem evalSymNode_congr {env g1 g2 : Nat → BitVec 32} {idx : Nat} {n : SymNode}
    (hlt : n.refsLt idx = true) (heq : ∀ j, j < idx → g1 j = g2 j) :
    evalSymNode env g1 n = evalSymNode env g2 n := by
  cases n <;> simp only [SymNode.refsLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
  all_goals dsimp only [evalSymNode]
  all_goals first | rfl | rw [heq _ hlt.1, heq _ hlt.2]

private noncomputable def evalPrefix (env : Nat → BitVec 32) (ns : List SymNode)
    (idx : Nat) : BitVec 32 :=
  let (vals, len) := evalRevNodes env ns
  if idx < len then vals.getD (len - 1 - idx) 0#32 else 0#32

private theorem evalPrefix_cons_lt (env : Nat → BitVec 32) (op : SymNode) (rest : List SymNode)
    {idx : Nat} (hlt : idx < rest.length) :
    evalPrefix env (op :: rest) idx = evalPrefix env rest idx := by
  have hlen := evalRevNodes_snd env rest
  unfold evalPrefix
  dsimp only [evalRevNodes]
  rcases hev : evalRevNodes env rest with ⟨vals, len⟩
  rw [hev] at hlen
  dsimp only at hlen ⊢
  subst hlen
  simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte,
    show rest.length + 1 - 1 - idx = (rest.length - 1 - idx) + 1 by omega, List.getD_cons_succ]

private theorem evalPrefix_cons_eq (env : Nat → BitVec 32) (op : SymNode) (rest : List SymNode) :
    evalPrefix env (op :: rest) rest.length = evalSymNode env (evalPrefix env rest) op := by
  have hlen := evalRevNodes_snd env rest
  unfold evalPrefix
  dsimp only [evalRevNodes]
  rcases hev : evalRevNodes env rest with ⟨vals, len⟩
  rw [hev] at hlen
  dsimp only at hlen ⊢
  subst hlen
  simp only [Nat.lt_succ_self, ↓reduceIte,
    show rest.length + 1 - 1 - rest.length = 0 by omega, List.getD_cons_zero]

private theorem evalPrefix_of_listGet? (env : Nat → BitVec 32) :
    ∀ (ns : List SymNode) (idx : Nat) (n : SymNode),
      idx < ns.length → listGet? ns (ns.length - 1 - idx) = some n → n.refsLt idx = true →
      evalPrefix env ns idx = evalSymNode env (evalPrefix env ns) n
  | [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | op :: rest, idx, n, hlt, hget, href => by
    by_cases he : idx = rest.length
    · subst he
      rw [show (op :: rest).length - 1 - rest.length = 0 by simp] at hget
      cases hget
      rw [evalPrefix_cons_eq]
      exact evalSymNode_congr href fun j hj => (evalPrefix_cons_lt env op rest hj).symm
    · have hltR : idx < rest.length := by
        simp only [List.length_cons] at hlt
        omega
      rw [show (op :: rest).length - 1 - idx = (rest.length - 1 - idx) + 1 by
        simp only [List.length_cons]
        omega] at hget
      rw [evalPrefix_cons_lt env op rest hltR,
        evalPrefix_of_listGet? env rest idx n hltR hget href]
      exact evalSymNode_congr href fun j hj =>
        (evalPrefix_cons_lt env op rest (Nat.lt_trans hj hltR)).symm

/-- Exact evaluation semantics of `SymDag.validNode?` under `dag.Wf`. -/
theorem SymDag.eval_of_validNode? {dag : SymDag} (env : Nat → BitVec 32) {idx : Nat} {n : SymNode}
    (hwf : dag.Wf) (hv : dag.validNode? idx = some n) :
    dag.eval env idx = evalSymNode env (dag.eval env) n := by
  unfold SymDag.validNode? SymDag.nodeAt? at hv
  split at hv
  · rename_i m hm
    split at hv
    · rename_i href
      cases hv
      split at hm
      · rename_i hlt
        rw [← hwf] at hlt hm
        exact evalPrefix_of_listGet? env dag.revNodes idx n hlt hm href
      · cases hm
    · cases hv
  · cases hv

/-- Out-of-bounds indices (`dag.size ≤ idx`) always evaluate to `0#32`. -/
theorem SymDag.eval_of_ge {dag : SymDag} (env : Nat → BitVec 32) {idx : Nat}
    (hwf : dag.Wf) (hge : dag.size ≤ idx) :
    dag.eval env idx = 0#32 := by
  have hlen : (evalRevNodes env dag.revNodes).2 = dag.size :=
    (evalRevNodes_snd env dag.revNodes).trans hwf
  unfold SymDag.eval
  rcases hev : evalRevNodes env dag.revNodes with ⟨vals, len⟩
  rw [hev] at hlen
  dsimp only at hlen ⊢
  subst hlen
  simp [show ¬ idx < dag.size by omega]

/-- Connecting `LimbPolyCert.evalLimbs32 (dagIntEnv dag env)` directly to `evalWords32`. -/
theorem evalLimbs32_dagIntEnv (dag : SymDag) (env : Nat → BitVec 32) :
    ∀ idxs : List Nat,
      evalLimbs32 (dagIntEnv dag env) idxs = Int.ofNat (evalWords32 (idxs.map (dag.eval env)))
  | [] => rfl
  | i :: rest => by
    simp only [evalLimbs32, List.map_cons, evalLimbs32_dagIntEnv dag env rest, dagIntEnv,
      evalWords32_cons]
    exact_mod_cast rfl

/-! ## 2. Single-Constructor Node Extractors & O(1) DAG Checker (`checkDagCarryEq`) -/

/-- Single-constructor node extractors (avoids 16×16 quadratic `SymNode` matchers). -/
noncomputable def SymDag.litVal? (dag : SymDag) (i : Nat) : Option (BitVec 32) :=
  match dag.validNode? i with | some (.lit v) => some v | _ => none

noncomputable def SymDag.asAdd? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.add a b) => some (a, b) | _ => none

noncomputable def SymDag.asSub? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.sub a b) => some (a, b) | _ => none

noncomputable def SymDag.asSltu? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.sltu a b) => some (a, b) | _ => none

noncomputable def SymDag.asMul? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.mul a b) => some (a, b) | _ => none

noncomputable def SymDag.asMulhu? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.mulhu a b) => some (a, b) | _ => none

noncomputable def SymDag.asSrl? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.srl a b) => some (a, b) | _ => none

noncomputable def SymDag.asAnd? (dag : SymDag) (i : Nat) : Option (Nat × Nat) :=
  match dag.validNode? i with | some (.and a b) => some (a, b) | _ => none

/-- Check if `i` is guaranteed to evaluate to `0#32` (out-of-bounds sentinel or `.lit 0#32`). -/
noncomputable def isZeroNode (dag : SymDag) (i : Nat) : Bool :=
  decide (dag.size ≤ i) || (dag.litVal? i == some 0#32)

/-- Check if nodes `i` and `j` are equal indices or both equal `.lit` constants. -/
noncomputable def sameNode (dag : SymDag) (i j : Nat) : Bool :=
  (i == j) ||
  match dag.litVal? i, dag.litVal? j with
  | some v1, some v2 => v1 == v2
  | _, _ => false

/-- Check if unordered pair `(x, y)` matches `(a, b)` modulo `sameNode`. -/
noncomputable def sameUnordPair (dag : SymDag) (x y a b : Nat) : Bool :=
  (sameNode dag x a && sameNode dag y b) || (sameNode dag x b && sameNode dag y a)

/-- Check if `s` is `add a b` (either operand order). -/
noncomputable def isAddPair (dag : SymDag) (s a b : Nat) : Bool :=
  match dag.asAdd? s with | some (x, y) => sameUnordPair dag x y a b | none => false

/-- Check if `c` is `sltu s a` or `sltu s b` (RV32I unsigned carry-out of `s = a + b`). -/
noncomputable def isAddCarry (dag : SymDag) (c s a b : Nat) : Bool :=
  match dag.asSltu? c with
  | some (s', x) => sameNode dag s' s && (sameNode dag x a || sameNode dag x b)
  | none => false

/-- Check if `d` is `sub a b`. -/
noncomputable def isSubPair (dag : SymDag) (d a b : Nat) : Bool :=
  match dag.asSub? d with | some (x, y) => sameNode dag x a && sameNode dag y b | none => false

/-- Check if `brw` is `sltu a b` (RV32I unsigned borrow-out of `d = a - b`). -/
noncomputable def isSubBorrow (dag : SymDag) (brw a b : Nat) : Bool :=
  match dag.asSltu? brw with | some (x, y) => sameNode dag x a && sameNode dag y b | none => false

/-- Check if `i` is a `.sltu` node (hence bounded by `≤ 1`). -/
noncomputable def isSltuNode (dag : SymDag) (i : Nat) : Bool := (dag.asSltu? i).isSome

/-- Check if `i` is a `.mulhu` node (hence bounded by `≤ 2^32 - 2`). -/
noncomputable def isMulhuNode (dag : SymDag) (i : Nat) : Bool := (dag.asMulhu? i).isSome

/-- Check if `(lo, hi)` is a widening multiply pair `(mul a b, mulhu a b)` (either order). -/
noncomputable def isMulPair (dag : SymDag) (lo hi a b : Nat) : Bool :=
  match dag.asMul? lo, dag.asMulhu? hi with
  | some (x1, y1), some (x2, y2) =>
    sameUnordPair dag x1 y1 a b && sameUnordPair dag x2 y2 a b
  | _, _ => false

/-- Check 2-stage RV32I add-with-carry (`t = a + b`, `s = t + cin`, `c = c1 + c2`). -/
noncomputable def checkAdc2 (dag : SymDag) (s c a b cin : Nat) : Bool :=
  match dag.asAdd? s, dag.asAdd? c with
  | some (u, v), some (c1, c2) =>
    let checkMid (t : Nat) : Bool :=
      isAddPair dag t a b &&
      ((isAddCarry dag c1 t a b && isAddCarry dag c2 s t cin) ||
       (isAddCarry dag c2 t a b && isAddCarry dag c1 s t cin))
    (sameNode dag v cin && checkMid u) || (sameNode dag u cin && checkMid v)
  | _, _ => false

/-- Check 2-stage RV32I subtract-with-borrow (`t = a - b`, `d = t - bin`, `brw = b1 + b2`). -/
noncomputable def checkSbb2 (dag : SymDag) (d brw a b bin : Nat) : Bool :=
  match dag.asSub? d, dag.asAdd? brw with
  | some (t, bin'), some (b1, b2) =>
    sameNode dag bin' bin && isSubPair dag t a b &&
    ((isSubBorrow dag b1 a b && isSubBorrow dag b2 t bin) ||
     (isSubBorrow dag b2 a b && isSubBorrow dag b1 t bin))
  | _, _ => false

/-- Check 1-stage widening MAC (`lo = x + pLo`, `hi = pHi + k`). -/
noncomputable def checkWmac0 (dag : SymDag) (lo hi a b x : Nat) : Bool :=
  match dag.asAdd? lo, dag.asAdd? hi with
  | some (u, v), some (h1, h2) =>
    let checkOne (pLo pHi k : Nat) : Bool :=
      isMulPair dag pLo pHi a b && isAddCarry dag k lo x pLo
    let checkHi (pLo : Nat) : Bool := checkOne pLo h1 h2 || checkOne pLo h2 h1
    (sameNode dag u x && checkHi v) || (sameNode dag v x && checkHi u)
  | _, _ => false

/-- Inner 2-stage WMAC triple check (`s1 = pLo + y`, `(pLo, pHi) = mul(a, b)`, carries `k1, k2`). -/
noncomputable def checkWmacTriple (dag : SymDag) (lo a b x y s1 pHi k1 k2 : Nat) : Bool :=
  let checkStep (pLo : Nat) : Bool :=
    isMulPair dag pLo pHi a b && isAddPair dag s1 pLo y &&
    ((isAddCarry dag k1 s1 pLo y && isAddCarry dag k2 lo x s1) ||
     (isAddCarry dag k2 s1 pLo y && isAddCarry dag k1 lo x s1))
  match dag.asAdd? s1 with
  | some (p, q) => (sameNode dag q y && checkStep p) || (sameNode dag p y && checkStep q)
  | none => false

/-- Check `hi = hmid + kOut` where `hmid = pHi + kIn` against `checkWmacTriple`. -/
noncomputable def checkWmacHiArm (dag : SymDag) (lo a b x y s1 hmid kOut : Nat) : Bool :=
  match dag.asAdd? hmid with
  | some (h1, h2) =>
    checkWmacTriple dag lo a b x y s1 h1 h2 kOut || checkWmacTriple dag lo a b x y s1 h2 h1 kOut
  | none => false

/-- Check 2-stage RV32M widening MAC (`s1 = pLo + y`, `lo = x + s1`, `hi = pHi + k1 + k2`)
in all operand/carry permutations. -/
noncomputable def checkWmacOrdered (dag : SymDag) (lo hi a b x y : Nat) : Bool :=
  match dag.asAdd? lo, dag.asAdd? hi with
  | some (u, v), some (ha, hb) =>
    let checkHi (s1 : Nat) : Bool :=
      checkWmacHiArm dag lo a b x y s1 ha hb || checkWmacHiArm dag lo a b x y s1 hb ha
    (sameNode dag u x && checkHi v) || (sameNode dag v x && checkHi u)
  | _, _ => false

/-- Check bit-split (`hi = srl x k`, `lo = and x (2^k - 1)`, `k < 32`). -/
noncomputable def checkSplitBit (dag : SymDag) (x lo hi k : Nat) : Bool :=
  decide (k < 32) &&
  (match dag.asSrl? hi with
   | some (x1, sh) => sameNode dag x1 x && (dag.litVal? sh == some (BitVec.ofNat 32 k))
   | none => false) &&
  (match dag.asAnd? lo with
   | some (u, v) =>
     let m := some (BitVec.ofNat 32 (2 ^ k - 1))
     (sameNode dag u x && (dag.litVal? v == m)) || (sameNode dag v x && (dag.litVal? u == m))
   | none => false)

/-- Check unconditionally non-overflowing 32-bit sum (`a + b < 2^32`). -/
noncomputable def isNoOverflowAdd (dag : SymDag) (a b : Nat) : Bool :=
  (isMulhuNode dag a && isSltuNode dag b) ||
  (isSltuNode dag a && isMulhuNode dag b) ||
  (isSltuNode dag a && isSltuNode dag b) ||
  match dag.litVal? a, dag.litVal? b with
  | some va, some vb => decide (va.toNat + vb.toNat < 2 ^ 32)
  | some va, none => isSltuNode dag b && decide (va.toNat + 1 < 2 ^ 32)
  | none, some vb => isSltuNode dag a && decide (vb.toNat + 1 < 2 ^ 32)
  | none, none => false

/-- Check safe linear identities in `SymDag` (constants, zero aliases, `sltu _ 0`,
and no-overflow carry sums). -/
noncomputable def checkLinEq (dag : SymDag) : SparsePoly → SparsePoly → Bool
  | [(1, [i])], [] =>
    isZeroNode dag i ||
    match dag.asSltu? i with | some (_, z) => isZeroNode dag z | none => false
  | [(1, [i])], [(c, [])] =>
    match dag.litVal? i with | some v => c == Int.ofNat v.toNat | none => false
  | [(1, [i])], [(1, [j])] =>
    sameNode dag i j ||
    (match dag.asAdd? i with
     | some (u, v) =>
       (sameNode dag u j && isZeroNode dag v) || (sameNode dag v j && isZeroNode dag u)
     | none => false) ||
    (match dag.asSub? i with
     | some (u, v) => sameNode dag u j && isZeroNode dag v
     | none => false)
  | [(1, [i])], [(1, [a]), (1, [b])] =>
    isAddPair dag i a b && isNoOverflowAdd dag a b
  | _, _ => false

/-- **O(1) Per-Equation DAG Certificate Checker:** verifies that a `LimbPolyCert.CarryEq` is
witnessed structurally by `dag`. -/
noncomputable def checkDagCarryEq (dag : SymDag) : CarryEq → Bool
  | .mul32 lo hi a b => isMulPair dag lo hi a b
  | .addc32 s c a b cin =>
    (isZeroNode dag cin && isAddPair dag s a b && isAddCarry dag c s a b) ||
    checkAdc2 dag s c a b cin
  | .subb32 d brw a b bin =>
    (isZeroNode dag bin && isSubPair dag d a b && isSubBorrow dag brw a b) ||
    checkSbb2 dag d brw a b bin
  | .wmac32 lo hi a b w cin =>
    checkWmacOrdered dag lo hi a b w cin ||
    checkWmacOrdered dag lo hi a b cin w ||
    (isZeroNode dag cin && checkWmac0 dag lo hi a b w) ||
    (isZeroNode dag w && checkWmac0 dag lo hi a b cin)
  | .splitBit x lo hi k => checkSplitBit dag x lo hi k
  | .linEq lhs rhs => checkLinEq dag lhs rhs

/-! ## 3. Soundness Proofs for `checkDagCarryEq` -/

private theorem litVal?_sound {dag : SymDag} {env : Nat → BitVec 32} {i : Nat} {v : BitVec 32}
    (hwf : dag.Wf) (h : dag.litVal? i = some v) : dag.eval env i = v := by
  unfold SymDag.litVal? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asAdd?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asAdd? i = some (a, b)) :
    dag.eval env i = dag.eval env a + dag.eval env b := by
  unfold SymDag.asAdd? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asSub?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asSub? i = some (a, b)) :
    dag.eval env i = dag.eval env a - dag.eval env b := by
  unfold SymDag.asSub? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asSltu?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asSltu? i = some (a, b)) :
    dag.eval env i = if (dag.eval env a).ult (dag.eval env b) then 1#32 else 0#32 := by
  unfold SymDag.asSltu? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asMul?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asMul? i = some (a, b)) :
    dag.eval env i = dag.eval env a * dag.eval env b := by
  unfold SymDag.asMul? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asMulhu?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asMulhu? i = some (a, b)) :
    dag.eval env i = rvMulhu (dag.eval env a) (dag.eval env b) := by
  unfold SymDag.asMulhu? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asSrl?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asSrl? i = some (a, b)) :
    dag.eval env i = (dag.eval env a).ushiftRight ((dag.eval env b).toNat % 32) := by
  unfold SymDag.asSrl? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem asAnd?_sound {dag : SymDag} {env : Nat → BitVec 32} {i a b : Nat}
    (hwf : dag.Wf) (h : dag.asAnd? i = some (a, b)) :
    dag.eval env i = dag.eval env a &&& dag.eval env b := by
  unfold SymDag.asAnd? at h
  split at h <;> cases h
  exact dag.eval_of_validNode? env hwf ‹_›

private theorem isZeroNode_sound {dag : SymDag} {env : Nat → BitVec 32} {i : Nat}
    (hwf : dag.Wf) (h : isZeroNode dag i = true) : dag.eval env i = 0#32 := by
  unfold isZeroNode at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.elim (dag.eval_of_ge env hwf) (litVal?_sound hwf)

private theorem sameNode_sound {dag : SymDag} {env : Nat → BitVec 32} {i j : Nat}
    (hwf : dag.Wf) (h : sameNode dag i j = true) : dag.eval env i = dag.eval env j := by
  unfold sameNode at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hlit
  · rfl
  · split at hlit <;> try cases hlit
    rename_i h1 h2
    rw [litVal?_sound hwf h1, litVal?_sound hwf h2, beq_iff_eq.mp hlit]

private theorem rvMulhu_comm (a b : BitVec 32) : rvMulhu a b = rvMulhu b a :=
  BitVec.eq_of_toNat_eq (by rw [bv32_mulhu_exact, bv32_mulhu_exact, Nat.mul_comm])

private theorem isAddPair_sound {dag : SymDag} {env : Nat → BitVec 32} {s a b : Nat}
    (hwf : dag.Wf) (h : isAddPair dag s a b = true) :
    dag.eval env s = dag.eval env a + dag.eval env b := by
  unfold isAddPair sameUnordPair at h
  split at h <;> try cases h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [asAdd?_sound hwf ‹_›, sameNode_sound hwf h1, sameNode_sound hwf h2]
  · rw [asAdd?_sound hwf ‹_›, sameNode_sound hwf h1, sameNode_sound hwf h2, BitVec.add_comm]

private theorem isAddCarry_sound {dag : SymDag} {env : Nat → BitVec 32} {c s a b : Nat}
    (hwf : dag.Wf) (hs : dag.eval env s = dag.eval env a + dag.eval env b)
    (hc : isAddCarry dag c s a b = true) :
    (dag.eval env s).toNat + 2 ^ 32 * (dag.eval env c).toNat =
      (dag.eval env a).toNat + (dag.eval env b).toNat ∧
    (dag.eval env c).toNat ≤ 1 := by
  unfold isAddCarry at hc
  split at hc <;> try cases hc
  rename_i hsltu
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  rw [asSltu?_sound hwf hsltu, sameNode_sound hwf hc.1]
  rcases hc.2 with h1 | h2
  · rw [sameNode_sound hwf h1, hs]
    simpa only [Bool.cond_eq_ite] using bv32_add_carry_nat_left (dag.eval env a) (dag.eval env b)
  · rw [sameNode_sound hwf h2, hs]
    simpa only [Bool.cond_eq_ite] using bv32_add_carry_nat (dag.eval env a) (dag.eval env b)

private theorem isSubPair_sound {dag : SymDag} {env : Nat → BitVec 32} {d a b : Nat}
    (hwf : dag.Wf) (h : isSubPair dag d a b = true) :
    dag.eval env d = dag.eval env a - dag.eval env b := by
  unfold isSubPair at h
  split at h <;> try cases h
  simp only [Bool.and_eq_true] at h
  rw [asSub?_sound hwf ‹_›, sameNode_sound hwf h.1, sameNode_sound hwf h.2]

private theorem isSubBorrow_sound {dag : SymDag} {env : Nat → BitVec 32} {brw a b : Nat}
    (hwf : dag.Wf) (h : isSubBorrow dag brw a b = true) :
    (dag.eval env a - dag.eval env b).toNat + (dag.eval env b).toNat =
      (dag.eval env a).toNat + 2 ^ 32 * (dag.eval env brw).toNat ∧
    (dag.eval env brw).toNat ≤ 1 := by
  unfold isSubBorrow at h
  split at h <;> try cases h
  rename_i hsltu
  simp only [Bool.and_eq_true] at h
  rw [asSltu?_sound hwf hsltu, sameNode_sound hwf h.1, sameNode_sound hwf h.2]
  simpa only [Bool.cond_eq_ite] using bv32_sub_borrow_nat (dag.eval env a) (dag.eval env b)

private theorem isSltuNode_sound {dag : SymDag} {env : Nat → BitVec 32} {i : Nat}
    (hwf : dag.Wf) (h : isSltuNode dag i = true) : (dag.eval env i).toNat ≤ 1 := by
  cases hv : dag.asSltu? i with
  | none => simp [isSltuNode, hv] at h
  | some _ =>
    rw [asSltu?_sound hwf hv]
    split <;> decide

private theorem isMulhuNode_sound {dag : SymDag} {env : Nat → BitVec 32} {i : Nat}
    (hwf : dag.Wf) (h : isMulhuNode dag i = true) : (dag.eval env i).toNat ≤ 2 ^ 32 - 2 := by
  cases hv : dag.asMulhu? i with
  | none => simp [isMulhuNode, hv] at h
  | some _ =>
    rw [asMulhu?_sound hwf hv]
    exact bv32_mulhu_le _ _

private theorem isMulPair_sound {dag : SymDag} {env : Nat → BitVec 32} {lo hi a b : Nat}
    (hwf : dag.Wf) (h : isMulPair dag lo hi a b = true) :
    (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
      (dag.eval env a).toNat * (dag.eval env b).toNat ∧
    (dag.eval env hi).toNat ≤ 2 ^ 32 - 2 := by
  unfold isMulPair sameUnordPair at h
  split at h <;> try cases h
  rename_i hlo hhi
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hloEq : dag.eval env lo = dag.eval env a * dag.eval env b := by
    rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [asMul?_sound hwf hlo, sameNode_sound hwf h1, sameNode_sound hwf h2]
    · rw [asMul?_sound hwf hlo, sameNode_sound hwf h1, sameNode_sound hwf h2, BitVec.mul_comm]
  have hhiEq : dag.eval env hi = rvMulhu (dag.eval env a) (dag.eval env b) := by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [asMulhu?_sound hwf hhi, sameNode_sound hwf h1, sameNode_sound hwf h2]
    · rw [asMulhu?_sound hwf hhi, sameNode_sound hwf h1, sameNode_sound hwf h2, rvMulhu_comm]
  rw [hloEq, hhiEq]
  exact ⟨bv32_mul_exact _ _, bv32_mulhu_le _ _⟩

private theorem checkAdc2_sound {dag : SymDag} {env : Nat → BitVec 32} {s c a b cin : Nat}
    (hwf : dag.Wf) (h : checkAdc2 dag s c a b cin = true) :
    (dag.eval env s).toNat + 2 ^ 32 * (dag.eval env c).toNat =
      (dag.eval env a).toNat + (dag.eval env b).toNat + (dag.eval env cin).toNat := by
  unfold checkAdc2 at h
  split at h <;> try cases h
  rename_i hs hc
  have es := asAdd?_sound (env := env) hwf hs
  have ec := asAdd?_sound (env := env) hwf hc
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  have hOne : ∀ t k1 k2, dag.eval env s = dag.eval env t + dag.eval env cin →
      dag.eval env c = dag.eval env k1 + dag.eval env k2 →
      isAddPair dag t a b = true → isAddCarry dag k1 t a b = true →
      isAddCarry dag k2 s t cin = true →
      (dag.eval env s).toNat + 2 ^ 32 * (dag.eval env c).toNat =
        (dag.eval env a).toNat + (dag.eval env b).toNat + (dag.eval env cin).toNat := by
    intro t k1 k2 hst hck htab hk1 hk2
    obtain ⟨h1, hb1⟩ := isAddCarry_sound hwf (isAddPair_sound (env := env) hwf htab) hk1
    obtain ⟨h2, hb2⟩ := isAddCarry_sound hwf hst hk2
    rw [hck, bv32_add_toNat_of_lt (by omega)]
    omega
  rcases h with ⟨hv, htab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hu, htab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hOne _ _ _ (by rw [es, sameNode_sound hwf hv]) ec htab h1 h2
  · exact hOne _ _ _ (by rw [es, sameNode_sound hwf hv]) (by rw [ec, BitVec.add_comm]) htab h1 h2
  · exact hOne _ _ _ (by rw [es, sameNode_sound hwf hu, BitVec.add_comm]) ec htab h1 h2
  · exact hOne _ _ _ (by rw [es, sameNode_sound hwf hu, BitVec.add_comm])
      (by rw [ec, BitVec.add_comm]) htab h1 h2

private theorem checkSbb2_sound {dag : SymDag} {env : Nat → BitVec 32} {d brw a b bin : Nat}
    (hwf : dag.Wf) (h : checkSbb2 dag d brw a b bin = true) :
    (dag.eval env d).toNat + (dag.eval env b).toNat + (dag.eval env bin).toNat =
      (dag.eval env a).toNat + 2 ^ 32 * (dag.eval env brw).toNat := by
  unfold checkSbb2 at h
  split at h <;> try cases h
  rename_i t bin' b1 b2 hd hb
  have ed := asSub?_sound (env := env) hwf hd
  have eb := asAdd?_sound (env := env) hwf hb
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨⟨hbin, htab⟩, hcs⟩
  have et := isSubPair_sound (env := env) hwf htab
  have ed' : dag.eval env d = dag.eval env t - dag.eval env bin := by
    rw [ed, sameNode_sound hwf hbin]
  have hOne : ∀ k1 k2, dag.eval env brw = dag.eval env k1 + dag.eval env k2 →
      isSubBorrow dag k1 a b = true → isSubBorrow dag k2 t bin = true →
      (dag.eval env d).toNat + (dag.eval env b).toNat + (dag.eval env bin).toNat =
        (dag.eval env a).toNat + 2 ^ 32 * (dag.eval env brw).toNat := by
    intro k1 k2 hbk hk1 hk2
    obtain ⟨h1, hb1⟩ := isSubBorrow_sound (env := env) hwf hk1
    obtain ⟨h2, hb2⟩ := isSubBorrow_sound (env := env) hwf hk2
    rw [← et] at h1
    rw [← ed'] at h2
    rw [hbk, bv32_add_toNat_of_lt (by omega)]
    omega
  rcases hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hOne b1 b2 eb h1 h2
  · exact hOne b2 b1 (by rw [eb, BitVec.add_comm]) h1 h2

private theorem checkWmac0_sound {dag : SymDag} {env : Nat → BitVec 32} {lo hi a b x : Nat}
    (hwf : dag.Wf) (h : checkWmac0 dag lo hi a b x = true) :
    (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
      (dag.eval env a).toNat * (dag.eval env b).toNat + (dag.eval env x).toNat := by
  unfold checkWmac0 at h
  split at h <;> try cases h
  rename_i hlo hhi
  have elo := asAdd?_sound (env := env) hwf hlo
  have ehi := asAdd?_sound (env := env) hwf hhi
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  have hOne : ∀ pLo pHi k, dag.eval env lo = dag.eval env x + dag.eval env pLo →
      dag.eval env hi = dag.eval env pHi + dag.eval env k →
      isMulPair dag pLo pHi a b = true → isAddCarry dag k lo x pLo = true →
      (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
        (dag.eval env a).toNat * (dag.eval env b).toNat + (dag.eval env x).toNat := by
    intro pLo pHi k hloEq hhiEq hmp hk
    obtain ⟨hm, hhiLe⟩ := isMulPair_sound (env := env) hwf hmp
    obtain ⟨hc, hkb⟩ := isAddCarry_sound hwf hloEq hk
    rw [hhiEq, bv32_add_toNat_of_lt (by omega)]
    omega
  rcases h with ⟨hu, ⟨hm, hk⟩ | ⟨hm, hk⟩⟩ | ⟨hv, ⟨hm, hk⟩ | ⟨hm, hk⟩⟩
  · exact hOne _ _ _ (by rw [elo, sameNode_sound hwf hu]) ehi hm hk
  · exact hOne _ _ _ (by rw [elo, sameNode_sound hwf hu]) (by rw [ehi, BitVec.add_comm]) hm hk
  · exact hOne _ _ _ (by rw [elo, sameNode_sound hwf hv, BitVec.add_comm]) ehi hm hk
  · exact hOne _ _ _ (by rw [elo, sameNode_sound hwf hv, BitVec.add_comm])
      (by rw [ehi, BitVec.add_comm]) hm hk

private theorem wmac2_arith_nat {a b x y pLo pHi s1 lo k1 k2 hmid hi : BitVec 32}
    (hmul : pLo.toNat + 2 ^ 32 * pHi.toNat = a.toNat * b.toNat)
    (hc1 : s1.toNat + 2 ^ 32 * k1.toNat = pLo.toNat + y.toNat)
    (hc2 : lo.toNat + 2 ^ 32 * k2.toNat = x.toNat + s1.toNat)
    (hsum : (hmid = pHi + k1 ∧ hi = hmid + k2) ∨ (hmid = pHi + k2 ∧ hi = hmid + k1)) :
    lo.toNat + 2 ^ 32 * hi.toNat = a.toNat * b.toNat + x.toNat + y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hlo := lo.isLt
  have hprod := bv32_prod_le a b
  rcases hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := bv32_add_toNat_of_lt (a := pHi) (b := k1) (by omega)
    have := bv32_add_toNat_of_lt (a := pHi + k1) (b := k2) (by omega)
    omega
  · have := bv32_add_toNat_of_lt (a := pHi) (b := k2) (by omega)
    have := bv32_add_toNat_of_lt (a := pHi + k2) (b := k1) (by omega)
    omega

private theorem checkWmacTriple_sound {dag : SymDag} {env : Nat → BitVec 32}
    {lo hi a b x y s1 pHi hmid k1 k2 : Nat} (hwf : dag.Wf)
    (hloEq : dag.eval env lo = dag.eval env x + dag.eval env s1)
    (hmidEq : dag.eval env hmid = dag.eval env pHi + dag.eval env k1)
    (hhiEq : dag.eval env hi = dag.eval env hmid + dag.eval env k2)
    (ht : checkWmacTriple dag lo a b x y s1 pHi k1 k2 = true) :
    (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
      (dag.eval env a).toNat * (dag.eval env b).toNat +
        (dag.eval env x).toNat + (dag.eval env y).toNat := by
  unfold checkWmacTriple at ht
  split at ht <;> try cases ht
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ht
  have hFin : ∀ pLo, isMulPair dag pLo pHi a b = true → isAddPair dag s1 pLo y = true →
      ((isAddCarry dag k1 s1 pLo y = true ∧ isAddCarry dag k2 lo x s1 = true) ∨
       (isAddCarry dag k2 s1 pLo y = true ∧ isAddCarry dag k1 lo x s1 = true)) →
      (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
        (dag.eval env a).toNat * (dag.eval env b).toNat +
          (dag.eval env x).toNat + (dag.eval env y).toNat := by
    intro pLo hmp hs1p hcs
    obtain ⟨hm, _⟩ := isMulPair_sound (env := env) hwf hmp
    have es1 := isAddPair_sound (env := env) hwf hs1p
    rcases hcs with ⟨hc1, hc2⟩ | ⟨hc2, hc1⟩
    · exact wmac2_arith_nat hm (isAddCarry_sound hwf es1 hc1).1
        (isAddCarry_sound hwf hloEq hc2).1 (Or.inl ⟨hmidEq, hhiEq⟩)
    · exact wmac2_arith_nat hm (isAddCarry_sound hwf es1 hc2).1
        (isAddCarry_sound hwf hloEq hc1).1 (Or.inr ⟨hmidEq, hhiEq⟩)
  rcases ht with ⟨_, ⟨hmp, hs1p⟩, hcs⟩ | ⟨_, ⟨hmp, hs1p⟩, hcs⟩
  · exact hFin _ hmp hs1p hcs
  · exact hFin _ hmp hs1p hcs

private theorem checkWmacHiArm_sound {dag : SymDag} {env : Nat → BitVec 32}
    {lo hi a b x y s1 hmid kOut : Nat} (hwf : dag.Wf)
    (hloEq : dag.eval env lo = dag.eval env x + dag.eval env s1)
    (hhiEq : dag.eval env hi = dag.eval env hmid + dag.eval env kOut)
    (h : checkWmacHiArm dag lo a b x y s1 hmid kOut = true) :
    (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
      (dag.eval env a).toNat * (dag.eval env b).toNat +
        (dag.eval env x).toNat + (dag.eval env y).toNat := by
  unfold checkWmacHiArm at h
  split at h <;> try cases h
  have ehm := asAdd?_sound (env := env) hwf ‹_›
  rcases Bool.or_eq_true _ _ |>.mp h with h12 | h21
  · exact checkWmacTriple_sound hwf hloEq ehm hhiEq h12
  · exact checkWmacTriple_sound hwf hloEq (by rw [ehm, BitVec.add_comm]) hhiEq h21

private theorem checkWmacOrdered_sound {dag : SymDag} {env : Nat → BitVec 32}
    {lo hi a b x y : Nat} (hwf : dag.Wf) (h : checkWmacOrdered dag lo hi a b x y = true) :
    (dag.eval env lo).toNat + 2 ^ 32 * (dag.eval env hi).toNat =
      (dag.eval env a).toNat * (dag.eval env b).toNat +
        (dag.eval env x).toNat + (dag.eval env y).toNat := by
  unfold checkWmacOrdered at h
  split at h <;> try cases h
  rename_i hlo hhi
  have elo := asAdd?_sound (env := env) hwf hlo
  have ehi := asAdd?_sound (env := env) hwf hhi
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hu, hL | hR⟩ | ⟨hv, hL | hR⟩
  · exact checkWmacHiArm_sound hwf (by rw [elo, sameNode_sound hwf hu]) ehi hL
  · exact checkWmacHiArm_sound hwf (by rw [elo, sameNode_sound hwf hu])
      (by rw [ehi, BitVec.add_comm]) hR
  · exact checkWmacHiArm_sound hwf (by rw [elo, sameNode_sound hwf hv, BitVec.add_comm]) ehi hL
  · exact checkWmacHiArm_sound hwf (by rw [elo, sameNode_sound hwf hv, BitVec.add_comm])
      (by rw [ehi, BitVec.add_comm]) hR

private theorem checkSplitBit_sound {dag : SymDag} {env : Nat → BitVec 32} {x lo hi k : Nat}
    (hwf : dag.Wf) (h : checkSplitBit dag x lo hi k = true) :
    (dag.eval env x).toNat = (dag.eval env lo).toNat + 2 ^ k * (dag.eval env hi).toNat := by
  unfold checkSplitBit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hk, hhi⟩, hlo⟩
  have hpowLt : 2 ^ k - 1 < 2 ^ 32 := by
    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hhiEq : (dag.eval env hi).toNat = (dag.eval env x).toNat / 2 ^ k := by
    split at hhi <;> try cases hhi
    simp only [Bool.and_eq_true, beq_iff_eq] at hhi
    rw [asSrl?_sound hwf ‹_›, sameNode_sound hwf hhi.1, litVal?_sound hwf hhi.2,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloEq : (dag.eval env lo).toNat = (dag.eval env x).toNat % 2 ^ k := by
    split at hlo <;> try cases hlo
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlo
    have hAnd : dag.eval env lo = dag.eval env x &&& BitVec.ofNat 32 (2 ^ k - 1) := by
      rcases hlo with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [asAnd?_sound hwf ‹_›, sameNode_sound hwf hu, litVal?_sound hwf hv]
      · rw [asAnd?_sound hwf ‹_›, sameNode_sound hwf hv, litVal?_sound hwf hu, BitVec.and_comm]
    rw [hAnd, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [hhiEq, hloEq, Nat.mod_add_div]

private theorem isNoOverflowAdd_sound {dag : SymDag} {env : Nat → BitVec 32} {a b : Nat}
    (hwf : dag.Wf) (h : isNoOverflowAdd dag a b = true) :
    (dag.eval env a).toNat + (dag.eval env b).toNat < 2 ^ 32 := by
  unfold isNoOverflowAdd at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | hlit
  · have := isMulhuNode_sound (env := env) hwf ha
    have := isSltuNode_sound (env := env) hwf hb
    omega
  · have := isSltuNode_sound (env := env) hwf ha
    have := isMulhuNode_sound (env := env) hwf hb
    omega
  · have := isSltuNode_sound (env := env) hwf ha
    have := isSltuNode_sound (env := env) hwf hb
    omega
  · split at hlit <;> try cases hlit
    · rename_i ha hb
      rw [litVal?_sound hwf ha, litVal?_sound hwf hb]
      exact of_decide_eq_true hlit
    · rename_i ha _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlit
      rw [litVal?_sound hwf ha]
      have := isSltuNode_sound (env := env) hwf hlit.1
      omega
    · rename_i _ hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlit
      rw [litVal?_sound hwf hb]
      have := isSltuNode_sound (env := env) hwf hlit.1
      omega

private theorem checkLinEq_sound {dag : SymDag} {env : Nat → BitVec 32} {lhs rhs : SparsePoly}
    (hwf : dag.Wf) (h : checkLinEq dag lhs rhs = true) :
    evalPoly (dagIntEnv dag env) lhs = evalPoly (dagIntEnv dag env) rhs := by
  unfold checkLinEq at h
  split at h
  · rcases Bool.or_eq_true _ _ |>.mp h with hz | hsltu
    · simp [evalPoly, evalMono, dagIntEnv, isZeroNode_sound hwf hz]
    · split at hsltu <;> try cases hsltu
      rename_i x z hv
      have hult : (dag.eval env x).ult 0#32 = false := by simp [BitVec.ult]
      simp [evalPoly, evalMono, dagIntEnv, asSltu?_sound hwf hv,
        isZeroNode_sound hwf hsltu, hult]
  · split at h <;> try cases h
    simp [evalPoly, evalMono, dagIntEnv, litVal?_sound hwf ‹_›, beq_iff_eq.mp h]
  · simp only [Bool.or_eq_true] at h
    rcases h with (hsame | hadd) | hsub
    · simp [evalPoly, evalMono, dagIntEnv, sameNode_sound hwf hsame]
    · split at hadd <;> try cases hadd
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hadd
      rcases hadd with ⟨hu, hzv⟩ | ⟨hv', hzu⟩
      · simp [evalPoly, evalMono, dagIntEnv, asAdd?_sound hwf ‹_›,
          sameNode_sound hwf hu, isZeroNode_sound hwf hzv]
      · simp [evalPoly, evalMono, dagIntEnv, asAdd?_sound hwf ‹_›,
          sameNode_sound hwf hv', isZeroNode_sound hwf hzu]
    · split at hsub <;> try cases hsub
      simp only [Bool.and_eq_true] at hsub
      simp [evalPoly, evalMono, dagIntEnv, asSub?_sound hwf ‹_›,
        sameNode_sound hwf hsub.1, isZeroNode_sound hwf hsub.2]
  · rename_i i a b
    simp only [Bool.and_eq_true] at h
    have hNat : (dag.eval env i).toNat = (dag.eval env a).toNat + (dag.eval env b).toNat := by
      rw [isAddPair_sound hwf h.1, bv32_add_toNat_of_lt (isNoOverflowAdd_sound hwf h.2)]
    simp only [evalPoly, evalMono, dagIntEnv, Int.one_mul, Int.mul_one, Int.add_zero]
    exact congrArg Int.ofNat hNat
  · cases h

/-- **Soundness of `checkDagCarryEq`:** every `CarryEq` accepted by `checkDagCarryEq dag eq`
holds under `dagIntEnv dag env` for ANY `env : Nat → BitVec 32`. -/
theorem carryEq_holds_of_checkDagCarryEq {dag : SymDag} {env : Nat → BitVec 32} {eq : CarryEq}
    (hwf : dag.Wf) (hchk : checkDagCarryEq dag eq = true) :
    eq.Holds (dagIntEnv dag env) := by
  cases eq with
  | mul32 lo hi a b => exact CarryEq.holds_mul32_nat (isMulPair_sound hwf hchk).1
  | addc32 s c a b cin =>
    unfold checkDagCarryEq at hchk
    rcases Bool.or_eq_true _ _ |>.mp hchk with h1 | h2
    · simp only [Bool.and_eq_true] at h1
      have hz := isZeroNode_sound (env := env) hwf h1.1.1
      have hc := (isAddCarry_sound (env := env) hwf (isAddPair_sound hwf h1.1.2) h1.2).1
      refine CarryEq.holds_addc32_nat ?_
      rw [hz]
      simpa using hc
    · exact CarryEq.holds_addc32_nat (checkAdc2_sound hwf h2)
  | subb32 d brw a b bin =>
    unfold checkDagCarryEq at hchk
    rcases Bool.or_eq_true _ _ |>.mp hchk with h1 | h2
    · simp only [Bool.and_eq_true] at h1
      have hz := isZeroNode_sound (env := env) hwf h1.1.1
      have hb := (isSubBorrow_sound (env := env) hwf h1.2).1
      rw [← isSubPair_sound (env := env) hwf h1.1.2] at hb
      refine CarryEq.holds_subb32_nat ?_
      rw [hz]
      simpa using hb
    · exact CarryEq.holds_subb32_nat (checkSbb2_sound hwf h2)
  | wmac32 lo hi a b w cin =>
    unfold checkDagCarryEq at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ((h1 | h2) | ⟨hzc, hw0⟩) | ⟨hzw, hw0⟩
    · exact CarryEq.holds_wmac32_nat (checkWmacOrdered_sound hwf h1)
    · have hw := checkWmacOrdered_sound (env := env) hwf h2
      exact CarryEq.holds_wmac32_nat (by omega)
    · have hz := isZeroNode_sound (env := env) hwf hzc
      have hw := checkWmac0_sound (env := env) hwf hw0
      refine CarryEq.holds_wmac32_nat ?_
      rw [hz]
      simpa using hw
    · have hz := isZeroNode_sound (env := env) hwf hzw
      have hw := checkWmac0_sound (env := env) hwf hw0
      refine CarryEq.holds_wmac32_nat ?_
      rw [hz]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      omega
  | splitBit x lo hi k => exact CarryEq.holds_splitBit_nat (checkSplitBit_sound hwf hchk)
  | linEq lhs rhs => exact checkLinEq_sound hwf hchk

/-- Verify a list of `CarryEq`s against `dag` and run `LimbPolyCert.checkCarryElim`. -/
noncomputable def checkDagCarryElim (dag : SymDag) (eqs : List CarryEq)
    (weights : List (Int × Nat)) (lhs rhs : SparsePoly) : Bool :=
  eqs.all (checkDagCarryEq dag) && checkCarryElim eqs weights lhs rhs

/-- Soundness of `checkDagCarryElim`. -/
theorem evalPoly_eq_of_checkDagCarryElim {dag : SymDag} (env : Nat → BitVec 32)
    {eqs : List CarryEq} {weights : List (Int × Nat)} {lhs rhs : SparsePoly}
    (hwf : dag.Wf) (hchk : checkDagCarryElim dag eqs weights lhs rhs = true) :
    evalPoly (dagIntEnv dag env) lhs = evalPoly (dagIntEnv dag env) rhs := by
  unfold checkDagCarryElim at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  exact evalPoly_eq_of_checkCarryElim (dagIntEnv dag env) eqs weights lhs rhs
    (fun eq hm => carryEq_holds_of_checkDagCarryEq hwf (hchk.1 eq hm)) hchk.2

/-! ## 4. Single-Pass Automatic Extractor (`extractCarryEqs`) -/

/-- Structural search for `k < 32` with `n = 2^k - 1`. -/
noncomputable def maskBitsAux (n : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | k, fuel + 1 => if Nat.beq n (2 ^ k - 1) then some k else maskBitsAux n (k + 1) fuel

/-- If `v = 2^k - 1` for some `k < 32`, return `some k`. -/
noncomputable def maskBits? (v : BitVec 32) : Option Nat := maskBitsAux v.toNat 0 32

set_option genSizeOf false in
/-- Single-pass accumulator tracking seen arithmetic nodes while scanning `SymDag`. -/
structure ExtractAcc where
  muls : List (Nat × Nat × Nat)
  subs : List (Nat × Nat × Nat)
  sltus : List (Nat × Nat × Nat)
  ands : List (Nat × Nat × Nat)
  srls : List (Nat × Nat × Nat)
  eqs : List CarryEq

noncomputable def tryWmac2From (dag : SymDag) (idx pHi k1 k2 : Nat) : List CarryEq :=
  match dag.asMulhu? pHi, dag.asSltu? k1, dag.asSltu? k2 with
  | some (ma, mb), some (sA, _), some (sB, _) =>
    let mkFor (lo s1 : Nat) : List CarryEq :=
      match dag.asAdd? lo, dag.asAdd? s1 with
      | some (u, v), some (p, q) =>
        let wOpt := if sameNode dag v s1 then some u else if sameNode dag u s1 then some v else none
        match wOpt with
        | none => []
        | some w =>
          (if isMulPair dag p pHi ma mb then [.wmac32 lo idx ma mb w q] else []) ++
          (if isMulPair dag q pHi ma mb then [.wmac32 lo idx ma mb w p] else [])
      | _, _ => []
    mkFor sB sA ++ mkFor sA sB
  | _, _, _ => []

noncomputable def tryWmac0From (dag : SymDag) (idx pHi k : Nat) : List CarryEq :=
  match dag.asMulhu? pHi, dag.asSltu? k with
  | some (ma, mb), some (lo, _) =>
    match dag.asAdd? lo with
    | some (u, v) =>
      (if isMulPair dag v pHi ma mb then [.wmac32 lo idx ma mb u dag.size] else []) ++
      (if isMulPair dag u pHi ma mb then [.wmac32 lo idx ma mb v dag.size] else [])
    | none => []
  | _, _ => []

noncomputable def tryAdc2From (dag : SymDag) (idx a b : Nat) : List CarryEq :=
  match dag.asSltu? a, dag.asSltu? b with
  | some (s1, _), some (s2, _) =>
    let mkFor (sHi sLo : Nat) : List CarryEq :=
      match dag.asAdd? sHi, dag.asAdd? sLo with
      | some (u, v), some (x, y) =>
        if sameNode dag u sLo then [.addc32 sHi idx x y v]
        else if sameNode dag v sLo then [.addc32 sHi idx x y u]
        else []
      | _, _ => []
    mkFor s2 s1 ++ mkFor s1 s2
  | _, _ => []

noncomputable def trySbb2From (dag : SymDag) (subs : List (Nat × Nat × Nat))
    (idx a b : Nat) : List CarryEq :=
  match dag.asSltu? a, dag.asSltu? b with
  | some (u1, v1), some (u2, v2) =>
    let mkFor (x y t bin : Nat) : List CarryEq :=
      if isSubPair dag t x y then
        (subs.filter fun p => sameNode dag p.2.1 t && sameNode dag p.2.2 bin).map fun p =>
          .subb32 p.1 idx x y bin
      else []
    mkFor u1 v1 u2 v2 ++ mkFor u2 v2 u1 v1
  | _, _ => []

noncomputable def extractNode (dag : SymDag) (idx : Nat) (acc : ExtractAcc) :
    SymNode → ExtractAcc
  | .lit v =>
    let eq :=
      if v == 0#32 then .linEq [(1, [idx])] []
      else .linEq [(1, [idx])] [(Int.ofNat v.toNat, [])]
    { acc with eqs := eq :: acc.eqs }
  | .mul a b => { acc with muls := (idx, a, b) :: acc.muls }
  | .mulhu a b =>
    let hits := (acc.muls.filter fun m => sameUnordPair dag m.2.1 m.2.2 a b).map fun m =>
      .mul32 m.1 idx a b
    { acc with eqs := hits ++ acc.eqs }
  | .sub a b =>
    let zEq := if isZeroNode dag b then [.linEq [(1, [idx])] [(1, [a])]] else []
    let brws := (acc.sltus.filter fun s =>
      sameNode dag s.2.1 a && sameNode dag s.2.2 b).map fun s => .subb32 idx s.1 a b dag.size
    { acc with subs := (idx, a, b) :: acc.subs, eqs := zEq ++ brws ++ acc.eqs }
  | .sltu a b =>
    let zEq := if isZeroNode dag b then [.linEq [(1, [idx])] []] else []
    let addEq :=
      match dag.asAdd? a with
      | some (x, y) =>
        if sameNode dag b x || sameNode dag b y then [.addc32 a idx x y dag.size] else []
      | none => []
    let subEqs := (acc.subs.filter fun s =>
      sameNode dag s.2.1 a && sameNode dag s.2.2 b).map fun s => .subb32 s.1 idx a b dag.size
    { acc with sltus := (idx, a, b) :: acc.sltus, eqs := zEq ++ addEq ++ subEqs ++ acc.eqs }
  | .and a b =>
    let mkSplit (x m : Nat) : List (Nat × Nat × Nat) × List CarryEq :=
      match dag.litVal? m with
      | some mv =>
        match maskBits? mv with
        | some k =>
          let hits := (acc.srls.filter fun s => sameNode dag s.2.1 x && s.2.2 == k).map fun s =>
            .splitBit x idx s.1 k
          ([(idx, x, k)], hits)
        | none => ([], [])
      | none => ([], [])
    let (a1, e1) := mkSplit a b
    let (a2, e2) := mkSplit b a
    { acc with ands := a1 ++ a2 ++ acc.ands, eqs := e1 ++ e2 ++ acc.eqs }
  | .srl a b =>
    match dag.litVal? b with
    | some sh =>
      let k := sh.toNat
      if k < 32 then
        let hits := (acc.ands.filter fun p => sameNode dag p.2.1 a && p.2.2 == k).map fun p =>
          .splitBit a p.1 idx k
        { acc with srls := (idx, a, k) :: acc.srls, eqs := hits ++ acc.eqs }
      else acc
    | none => acc
  | .add a b =>
    let zEq :=
      if isZeroNode dag b then [.linEq [(1, [idx])] [(1, [a])]]
      else if isZeroNode dag a then [.linEq [(1, [idx])] [(1, [b])]]
      else []
    let noOvEq :=
      if isNoOverflowAdd dag a b then [.linEq [(1, [idx])] [(1, [a]), (1, [b])]] else []
    let w2L :=
      match dag.asAdd? a with
      | some (h1, h2) => tryWmac2From dag idx h1 h2 b ++ tryWmac2From dag idx h2 h1 b
      | none => []
    let w2R :=
      match dag.asAdd? b with
      | some (h1, h2) => tryWmac2From dag idx h1 h2 a ++ tryWmac2From dag idx h2 h1 a
      | none => []
    { acc with
      eqs := zEq ++ noOvEq ++ tryAdc2From dag idx a b ++ trySbb2From dag acc.subs idx a b ++
        tryWmac0From dag idx a b ++ tryWmac0From dag idx b a ++ w2L ++ w2R ++ acc.eqs }
  | _ => acc

noncomputable def extractPass (dag : SymDag) : Nat → List SymNode → ExtractAcc → ExtractAcc
  | _, [], acc => acc
  | idx, n :: rest, acc => extractPass dag (idx + 1) rest (extractNode dag idx acc n)

/-- **Single-Pass Automatic `SymDag` → `List CarryEq` Extractor:**
Scans `dag` once in topological order, emitting verified `mul32`, `addc32`, `subb32`, `wmac32`,
`splitBit`, and safe `linEq` equations (including a sentinel zero anchor for `dag.size`). -/
noncomputable def extractCarryEqs (dag : SymDag) : List CarryEq :=
  let init : ExtractAcc := ⟨[], [], [], [], [], [.linEq [(1, [dag.size])] []]⟩
  (extractPass dag 0 dag.revNodes.reverse init).eqs.reverse.filter (checkDagCarryEq dag)

/-- Every equation produced by `extractCarryEqs dag` passes `checkDagCarryEq dag`. -/
theorem extractCarryEqs_check (dag : SymDag) :
    ∀ eq ∈ extractCarryEqs dag, checkDagCarryEq dag eq = true :=
  fun _ hm => (List.mem_filter.mp hm).2

/-- **Soundness of `extractCarryEqs`:** every extracted `CarryEq` holds under `dagIntEnv dag env`
for ANY `env : Nat → BitVec 32`. -/
theorem extractCarryEqs_holds {dag : SymDag} (env : Nat → BitVec 32) (hwf : dag.Wf) :
    CarryEqsHold (dagIntEnv dag env) (extractCarryEqs dag) :=
  fun eq hm => carryEq_holds_of_checkDagCarryEq hwf (extractCarryEqs_check dag eq hm)

/-- Convenience checker assigning weights via `weightFn : CarryEq → Int × Nat` to every equation
produced by `extractCarryEqs dag`. -/
noncomputable def checkExtractedCarryElim (dag : SymDag) (weightFn : CarryEq → Int × Nat)
    (lhs rhs : SparsePoly) : Bool :=
  let eqs := extractCarryEqs dag
  checkCarryElim eqs (eqs.map weightFn) lhs rhs

theorem evalPoly_eq_of_checkExtractedCarryElim {dag : SymDag} (env : Nat → BitVec 32)
    {weightFn : CarryEq → Int × Nat} {lhs rhs : SparsePoly}
    (hwf : dag.Wf) (hchk : checkExtractedCarryElim dag weightFn lhs rhs = true) :
    evalPoly (dagIntEnv dag env) lhs = evalPoly (dagIntEnv dag env) rhs :=
  evalPoly_eq_of_checkCarryElim (dagIntEnv dag env) (extractCarryEqs dag)
    ((extractCarryEqs dag).map weightFn) lhs rhs (extractCarryEqs_holds env hwf) hchk

/-! ## 5. Master One-Shot Theorem (`bioSymExec_carryElim_sound`) -/

private theorem intern_dagWf {dag dag' : SymDag} {v : SymVal} {i : Nat}
    (hwf : dag.Wf) (h : dag.intern v = some (dag', i)) : dag'.Wf := by
  unfold SymDag.intern at h
  split at h
  · cases h
    exact hwf
  · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ SymDag.wf_push hwf (.lit _)
  · cases h

private theorem internBinOp_dagWf {dag dag' : SymDag} {op : SymBinOp} {a b r : SymVal}
    (hwf : dag.Wf) (h : dag.internBinOp op a b = some (dag', r)) : dag'.Wf := by
  unfold SymDag.internBinOp at h
  split at h
  · cases h
  · rename_i d1 ia h1
    split at h
    · cases h
    · rename_i d2 ib h2
      simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ SymDag.wf_push (intern_dagWf (intern_dagWf hwf h1) h2) _

private theorem applyBinOp_dagWf {dag dag' : SymDag} {op : SymBinOp} {a b r : SymVal}
    (hwf : dag.Wf) (h : dag.applyBinOp op a b = some (dag', r)) : dag'.Wf := by
  unfold SymDag.applyBinOp at h
  split at h
  · cases h
    exact hwf
  · split at h <;> cases h
    all_goals exact hwf
  · split at h <;> cases h
    exact hwf
  · exact internBinOp_dagWf hwf h

private theorem readSymOne_dagWf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r : Reg} {v : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (h : readSymOne dag nv regs r = some (dag', nv', v, ops)) : dag'.Wf := by
  unfold readSymOne at h
  split at h
  · cases h
    exact hwf
  · split at h
    · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ SymDag.wf_push hwf (.var nv)
    · split at h
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ SymDag.wf_push hwf (.var nv)
      · cases h

private theorem readSymTwo_dagWf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r1 r2 : Reg} {v1 v2 : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (h : readSymTwo dag nv regs r1 r2 = some (dag', nv', v1, v2, ops)) :
    dag'.Wf := by
  have hOrd : ∀ {d d' : SymDag} {n n' : Nat} {x y : SymVal} {os : List SymIoOp},
      d.Wf → readSymTwoOrd d n regs r1 r2 = some (d', n', x, y, os) → d'.Wf := by
    intro d d' n n' x y os hd ho
    unfold readSymTwoOrd at ho
    split at ho
    · split at ho
      · cases ho
      · rename_i d1 n1 _ _ h1
        split at ho
        · cases ho
        · rename_i d2 _ _ _ h2
          cases ho
          exact readSymOne_dagWf (readSymOne_dagWf hd h1) h2
    · split at ho
      · cases ho
      · rename_i d1 n1 _ _ h1
        split at ho
        · cases ho
        · rename_i d2 _ _ _ h2
          cases ho
          exact readSymOne_dagWf (readSymOne_dagWf hd h1) h2
  unfold readSymTwo at h
  split at h
  · split at h
    · cases h
    · rename_i d1 _ _ _ h1
      cases h
      exact readSymOne_dagWf hwf h1
  · split at h
    · have hw2 := SymDag.wf_push (SymDag.wf_push hwf (.var nv)) (.var (nv + 1))
      dsimp only at h
      split at h
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ hw2
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ hw2
    · exact hOrd hwf h

private theorem execClassifiedOp_dagWf {st st1 : BioSymState} {lo16 hi16 : BitVec 16}
    {d : DecodedBioInstr} {sop : DecodedStepOp} {ops : List SymIoOp} {obs : SymObs}
    (hwf : st.dag.Wf) (h : execClassifiedOp st lo16 hi16 d sop = some (st1, ops, obs)) :
    st1.dag.Wf := by
  unfold execClassifiedOp at h
  cases sop with
  | alu1 _ _ _ =>
    dsimp only at h
    split at h
    · split at h <;> cases h
      exact hwf
    · cases h
  | aluImm _ _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i d1 _ _ _ hr
        split at h
        · cases h
        · rename_i d2 _ ha
          split at h <;> cases h
          exact applyBinOp_dagWf (readSymOne_dagWf hwf hr) ha
    · cases h
  | aluReg _ _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i d1 _ _ _ _ hr
        split at h
        · cases h
        · rename_i d2 _ ha
          split at h <;> cases h
          exact applyBinOp_dagWf (readSymTwo_dagWf hwf hr) ha
    · cases h
  | lw _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h <;> cases h
          exact hwf
        · cases h
      · cases h
    · cases h
  | sw _ _ _ =>
    dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · rename_i d1 _ _ _ hr
            rw [WordTree4.withSet_eq] at h
            cases h
            exact readSymOne_dagWf hwf hr
        · cases h
      · cases h
    · cases h

private theorem execBioStep_dagWf {st st1 : BioSymState} {hws restHws : List (BitVec 16)}
    {ops : List SymIoOp} {obs : SymObs}
    (hwf : st.dag.Wf) (h : execBioStep st hws = some (st1, restHws, ops, obs)) : st1.dag.Wf := by
  unfold execBioStep at h
  split at h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i hex
              cases h
              exact execClassifiedOp_dagWf hwf hex
      · cases h
  · cases h

/-- `execBioBlock` preserves `SymDag.Wf`. -/
theorem execBioBlock_dagWf {st : BioSymState} {hws : List (BitVec 16)} {nSteps : Nat}
    {res : BioBlockResult}
    (hwf : st.dag.Wf) (h : execBioBlock st hws nSteps = some res) : res.endState.dag.Wf := by
  induction nSteps generalizing st hws res with
  | zero =>
    simp only [execBioBlock, Option.some.injEq] at h
    exact h ▸ hwf
  | succ m ih =>
    unfold execBioBlock at h
    split at h
    · cases h
    · rename_i st1 restHws _ _ hs
      split at h
      · cases h
      · rename_i res' hr
        cases h
        exact ih (res := res') (execBioStep_dagWf hwf hs) hr

/-- **Master One-Shot Soundness (`bioSymExec_carryElim_sound`):**
Composes `BioSymExec.bioExecBundle_of_execBioBlockImg`, `extractCarryEqs_holds`, and
`LimbPolyCert.evalPoly_eq_of_checkCarryElim` in a single call, certifying BOTH the full
`BioExecBundle` (`CoreIoExec` + CT + RTL) AND the verified multi-limb integer polynomial identity
`evalPoly (dagIntEnv res.endState.dag env) lhs = evalPoly (dagIntEnv res.endState.dag env) rhs`. -/
theorem bioSymExec_carryElim_sound
    {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {weights : List (Int × Nat)} {lhs rhs : SparsePoly}
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (heven : st₀.pc.toNat % 2 = 0)
    (hclks : clks.length = nSteps)
    (hpc : c₀.pc = st₀.pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlockImg img st₀ nSteps = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ res.ioOps)
    (hchk : checkCarryElim (extractCarryEqs res.endState.dag) weights lhs rhs = true) :
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res.pcs
        (res.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ ∧
      evalPoly (dagIntEnv res.endState.dag env) lhs =
        evalPoly (dagIntEnv res.endState.dag env) rhs := by
  obtain ⟨c₁, sh₁, hB, hPc1, hTr1, hPw1, hIm1, hRegs1, hMem1, hFr1⟩ :=
    bioExecBundle_of_execBioBlockImg hwin hwf heven hclks hpc hnt hnp him0 hregs hmem hrun hio
  exact ⟨c₁, sh₁, hB, hPc1, hTr1, hPw1, hIm1, hRegs1, hMem1, hFr1,
    evalPoly_eq_of_checkCarryElim (dagIntEnv res.endState.dag env)
      (extractCarryEqs res.endState.dag) weights lhs rhs
      (extractCarryEqs_holds env (execBioBlock_dagWf hwf.1 hrun)) hchk⟩

/-! ## 6. Live End-to-End Validation Tests -/

/-- Weight selector for the 4×1 widening multiply-accumulate chain extracted from
`BioSymExec.c1FeMulResult.endState.dag` (real 45-instruction `x25519_3core_c1` `fe_mul_bfifo`). -/
noncomputable def c1FeMulWeightFn : CarryEq → Int × Nat
  | .linEq [(1, [20])] [(1, [17])] => (1, 0)
  | .mul32 17 18 4 16 => (1, 0)
  | .linEq [(1, [23])] [(1, [18]), (1, [22])] => (1, 1)
  | .linEq [(1, [22])] [] => (1, 1)
  | .wmac32 28 32 7 16 27 23 => (1, 1)
  | .linEq [(1, [27])] [] => (1, 1)
  | .wmac32 37 41 10 16 36 32 => (1, 2)
  | .linEq [(1, [36])] [] => (1, 2)
  | .wmac32 46 50 13 16 45 41 => (1, 3)
  | .linEq [(1, [45])] [] => (1, 3)
  | _ => (0, 0)

/-- Single-evaluation certificate bundling `extractCarryEqs` + `checkCarryElim` with
input/output slot checks for `BioSymExec.c1FeMulResult`. -/
noncomputable def checkC1FeMulCert (res : BioBlockResult) : Bool :=
  let d := res.endState.dag
  let eqs := extractCarryEqs d
  checkCarryElim eqs (eqs.map c1FeMulWeightFn)
    (limbsPoly32 [20, 28, 37, 46, 50] 0) (prodLimbsPoly32 [4, 7, 10, 13] [16] 0) &&
  checkDagCarryEq d (.linEq [(1, [4])] [(1, [2])]) &&
  checkDagCarryEq d (.linEq [(1, [7])] [(1, [5])]) &&
  checkDagCarryEq d (.linEq [(1, [10])] [(1, [8])]) &&
  checkDagCarryEq d (.linEq [(1, [13])] [(1, [11])]) &&
  checkDagCarryEq d (.linEq [(1, [16])] [(1, [14])]) &&
  (d.validNode? 2 == some (.var 2)) &&
  (d.validNode? 5 == some (.var 3)) &&
  (d.validNode? 8 == some (.var 4)) &&
  (d.validNode? 11 == some (.var 5)) &&
  (d.validNode? 14 == some (.var 6)) &&
  (res.endState.mem.get c1FeMulInit.depth 0 == .node 20) &&
  (res.endState.regs.get .x6 == .node 28) &&
  (res.endState.regs.get .x7 == .node 37) &&
  (res.endState.regs.get .x26 == .node 46) &&
  (res.endState.regs.get .x5 == .node 50)

private theorem c1FeMul_win_wf :
    StackWindowOk x25519_3core_c1 0x0f70#32 3 24 ∧ c1FeMulInit.Wf := by
  have hwin : StackWindowOk x25519_3core_c1 0x0f70#32 3 24 := by
    have hLen : (imemWordsOfImage x25519_3core_c1).length = 983 := by decide +kernel
    refine ⟨by decide, ?_, by decide, by decide⟩
    rw [hLen]
    decide
  refine ⟨hwin, SymDag.withVars_wf 2, fun r => ?_, fun _ _ => trivial⟩
  have h0 : 0 < c1FeMulInit.dag.size := (SymDag.withVars_size 2).symm ▸ Nat.zero_lt_two
  have h1 : 1 < c1FeMulInit.dag.size := (SymDag.withVars_size 2).symm ▸ Nat.one_lt_two
  cases r <;> first | exact True.intro | exact h0 | exact h1

private theorem dag_eval_alias_var {dag : SymDag} (env : Nat → BitVec 32) {a b v : Nat}
    (hwf : dag.Wf) (hc : checkDagCarryEq dag (.linEq [(1, [a])] [(1, [b])]) = true)
    (hv : dag.validNode? b = some (.var v)) : dag.eval env a = env v := by
  have he := carryEq_holds_of_checkDagCarryEq (env := env) hwf hc
  simp only [CarryEq.Holds, evalPoly, evalMono, dagIntEnv, Int.one_mul, Int.mul_one,
    Int.add_zero] at he
  exact (BitVec.eq_of_toNat_eq (Int.ofNat.inj he)).trans (dag.eval_of_validNode? env hwf hv)

/-- **Live End-to-End Validation Test 1 (`x25519_3core_c1` `fe_mul_bfifo`, 45 instructions):**
Composes `bioSymExec_carryElim_sound` + `extractCarryEqs` + `LimbPolyCert.checkCarryElim` (`by rfl`)
directly on the real 45-instruction `x25519_3core_c1` binary in `< 20` lines to prove BOTH the full
`BioExecBundle` (`CoreIoExec` + CT + RTL) AND the exact 160-bit 4×1 multi-limb product identity
`evalWords32 [out0, out1, out2, out3, out4] = evalWords32 [a0, a1, a2, a3] * b`! -/
theorem validate_x25519_c1_fe_mul_bfifo_carryElim
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {env : Nat → BitVec 32}
    (hclks : clks.length = 45)
    (hpc : c₀.pc = 0x0008#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get 1) x25519_3core_c1)
    (hregs : SymRegsMatch 0x0f70#32 env c1FeMulInit.dag c1FeMulInit.regs c₀)
    (hmem : SymMemMatch 1 0x0f70#32 env c1FeMulInit.dag 3 24 c1FeMulInit.mem sh₀)
    (hio : SymIoReady 0x0f70#32 env c1FeMulResult.endState.dag sh₀ c1FeMulResult.ioOps) :
    ∃ c₁ sh₁,
      BioExecBundle 1 x25519_3core_c1 c₀ sh₀ clks c₁ sh₁
        (c1FeMulResult.ioOps.map (SymIoOp.eval 0x0f70#32 env c1FeMulResult.endState.dag))
        c1FeMulResult.pcs
        (c1FeMulResult.obs.map (SymObs.eval 0x0f70#32)) ∧
      evalWords32 [bioReadWord32 1 sh₁ 0x0f70#32, c₁.regs.get .x6, c₁.regs.get .x7,
          c₁.gpioMask, c₁.regs.get .x5] =
        evalWords32 [env 2, env 3, env 4, env 5] * (env 6).toNat := by
  have hcert : checkC1FeMulCert c1FeMulResult = true := by rfl
  simp only [checkC1FeMulCert, Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, ha4⟩, ha7⟩, ha10⟩, ha13⟩, ha16⟩,
    hv2⟩, hv5⟩, hv8⟩, hv11⟩, hv14⟩, hm20⟩, hr6⟩, hr7⟩, hr26⟩, hr5⟩
  obtain ⟨hwin, hwf⟩ := c1FeMul_win_wf
  obtain ⟨c₁, sh₁, hB, _, _, _, _, hR1, hM1, _, hpoly⟩ :=
    bioSymExec_carryElim_sound hwin hwf (by decide) hclks hpc hnt hnp him0 hregs hmem
      c1FeMul_exec_ok hio hchk
  have hdw := execBioBlock_dagWf hwf.1 c1FeMul_exec_ok
  simp only [evalPoly_limbsPoly32, evalPoly_prodLimbsPoly32, evalLimbs32_dagIntEnv, Nat.mul_zero,
    Int.pow_zero, Int.one_mul, List.map_cons, List.map_nil, evalWords32_singleton] at hpoly
  refine ⟨c₁, sh₁, hB, ?_⟩
  rw [show bioReadWord32 1 sh₁ 0x0f70#32 = _ by simpa [hm20, SymVal.eval] using hM1 0 (by decide),
    show c₁.regs.get .x6 = _ by simpa [hr6, SymVal.eval] using hR1.1 .x6 (by decide),
    show c₁.regs.get .x7 = _ by simpa [hr7, SymVal.eval] using hR1.1 .x7 (by decide),
    show c₁.gpioMask = _ by simpa [hr26, SymVal.eval] using hR1.2.1,
    show c₁.regs.get .x5 = _ by simpa [hr5, SymVal.eval] using hR1.1 .x5 (by decide),
    ← dag_eval_alias_var env hdw ha4 hv2, ← dag_eval_alias_var env hdw ha7 hv5,
    ← dag_eval_alias_var env hdw ha10 hv8, ← dag_eval_alias_var env hdw ha13 hv11,
    ← dag_eval_alias_var env hdw ha16 hv14]
  exact Int.ofNat.inj (by simpa [Int.ofNat_eq_natCast, Int.natCast_mul] using hpoly)

/-- Synthetic `SymDag` exercising 2-stage ADC, 2-stage SBB, and `splitBit` (`srl`/`and`)
extraction + reflective `checkCarryElim`. -/
noncomputable def synthAdcSbbSplitDag : SymDag :=
  let d := SymDag.withVars 5               -- 0: a, 1: b, 2: cin, 3: x, 4: y
  let (d, tAdd)  := d.push (.add 0 1)      -- 5: a + b
  let (d, c1)    := d.push (.sltu tAdd 0)  -- 6: carry(a + b)
  let (d, sAdd)  := d.push (.add tAdd 2)   -- 7: a + b + cin
  let (d, c2)    := d.push (.sltu sAdd tAdd) -- 8: carry(tAdd + cin)
  let (d, _cOut) := d.push (.add c1 c2)    -- 9: total carry
  let (d, tSub)  := d.push (.sub 3 4)      -- 10: x - y
  let (d, b1)    := d.push (.sltu 3 4)     -- 11: borrow(x - y)
  let (d, _dSub) := d.push (.sub tSub 2)   -- 12: x - y - cin
  let (d, b2)    := d.push (.sltu tSub 2)  -- 13: borrow(tSub - cin)
  let (d, _bOut) := d.push (.add b1 b2)    -- 14: total borrow
  let (d, k16)   := d.push (.lit 16#32)    -- 15: 16
  let (d, m16)   := d.push (.lit 0xffff#32) -- 16: 2^16 - 1
  let (d, _hi16) := d.push (.srl sAdd k16) -- 17: sAdd >>> 16
  let (d, _lo16) := d.push (.and sAdd m16) -- 18: sAdd &&& 0xffff
  d

noncomputable def synthWeightFn : CarryEq → Int × Nat
  | .addc32 7 9 0 1 2 => (1, 0)
  | .subb32 12 14 3 4 2 => (1, 0)
  | .splitBit 7 18 17 16 => (-1, 0)
  | _ => (0, 0)

/-- **Live Validation Test 2 (`addc32` 2-stage + `subb32` 2-stage + `splitBit`):**
Automatically extracts 2-stage ADC, 2-stage SBB, and 16-bit `srl`/`and` split from
`synthAdcSbbSplitDag` and closes the combined integer identity in 1 `by rfl`. -/
theorem live_test_extract_adc_sbb_split (env : Nat → BitVec 32) :
    let e := dagIntEnv synthAdcSbbSplitDag env
    e 18 + (2 ^ 16 : Int) * e 17 + (2 ^ 32 : Int) * e 9 + e 12 - (2 ^ 32 : Int) * e 14 =
      e 0 + e 1 + e 3 - e 4 := by
  have h := evalPoly_eq_of_checkExtractedCarryElim (dag := synthAdcSbbSplitDag) env
    (weightFn := synthWeightFn)
    (lhs := [(1, [18]), (65536, [17]), (4294967296, [9]), (1, [12]), (-4294967296, [14])])
    (rhs := [(1, [0]), (1, [1]), (1, [3]), (-1, [4])])
    (by rfl) (by rfl)
  simp only [evalPoly, evalMono] at h
  grind

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
