/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound
public import LeanQbe.T.Examples.Sundance.Tactic.DatatypeSound
public import LeanQbe.T.Examples.Sundance.Tactic.Extends
public import LeanQbe.T.Examples.Sundance.Tactic.ExtendsDecode
public import LeanQbe.T.Examples.Sundance.Tactic.RefuteWireBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Encoder Well-Formedness & Signature Agreement for `CheckCoreExt` (`RefuteCheckCoreExtBase.lean`)

Proves `TacticProbWf` for `encode g = some p` (`encode_tacticWf`) and sort-table/signature
agreement (`q.toProb.sigExt = probToSig p`, `sigExt_eq_probToSig`) for `RefuteCheckCoreExt.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

/-! ## 1. Semantic Transfer from `Prob.UnsatDt` to `SundanceUnsat` on Encoded Goals -/

/-- Unary `NodeOp`s emitted by `encode g` (`ArityCode.inline1`). -/
@[expose] public def isTacticUnaryOp : NodeOp → Bool
  | .not | .intNegOp | .bvnot | .bvneg => true
  | _ => false

/-- Binary non-indexed `NodeOp`s emitted by `encode g` (`ArityCode.inline2`). -/
@[expose] public def isTacticBinaryOp : NodeOp → Bool
  | .and | .or | .implies | .eq
  | .intAdd | .intSub | .intMul | .intLe | .intLt
  | .bvand | .bvor | .bvxor | .bvadd | .bvsub | .bvmul
  | .bvudiv | .bvurem | .bvsdiv | .bvsrem | .bvsmod
  | .bvshl | .bvlshr | .bvashr | .bvconcat
  | .bvult | .bvule | .bvslt | .bvsle => true
  | _ => false

/-- Literal `NodeOp`s emitted by `encode g` (`ArityCode.literal`). -/
@[expose] public def isTacticLitOp : NodeOp → Bool
  | .intPos | .intNeg | .bvLit => true
  | _ => false

/-- Pooled `NodeOp`s emitted by `encode g` (`ArityCode.pooled`). -/
@[expose] public def isTacticPooledOp : NodeOp → Bool
  | .ite => true
  | _ => false

/-- Node-level structural invariant for every node emitted by `encode g`. -/
@[expose] public def TacticNodeOk (r : NodeRec) : Prop :=
  (r.ar = .pooled → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticPooledOp op = true) ∧
  (r.ar = .symApp → NodeOp.ofUInt16? r.op = some .symApp ∧ 2 ≤ r.a1.toNat) ∧
  (r.ar = .inline1 → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticUnaryOp op = true) ∧
  (r.ar = .inline2 → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticBinaryOp op = true) ∧
  (r.ar = .literal → ∃ op, NodeOp.ofUInt16? r.op = some op ∧ isTacticLitOp op = true)

public theorem tacticBinaryOp_not_dt_or_idx {op : NodeOp} (h : isTacticBinaryOp op = true) :
    (op == .dtTester) = false ∧ isIndexedInline2Op op = false := by
  cases op <;> first | contradiction | decide

/-- The `forall` node `r` at index `j` of `p` (children `[x₁, …, xₙ, body]`) has earlier children
and is asserted. -/
@[expose] public def TacticForallAt (p : SundanceProb) (j : Nat) (r : NodeRec) : Prop :=
  2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ p.pool.size ∧
    (∀ t < r.a1.toNat, ((p.pool[r.a0.toNat + t]?).getD 0).toNat < j) ∧
    ∃ a ∈ p.asserts.toList, a.toNat = j

/-- Structural invariants satisfied by every `SundanceProb` produced by `encode g`. -/
public structure TacticProbWf (nU : Nat) (bvs ds : List Nat) (p : SundanceProb) : Prop where
  tab : BvTabOk nU bvs
  sorts : p.sorts = mkSorts nU bvs ds
  nodesOk : ∀ r ∈ p.nodes.toList,
    TacticNodeOk r ∨ (r.ar = .pooled ∧ NodeOp.ofUInt16? r.op = some .forallOp)
  forallOk : ∀ j r, p.nodes[j]? = some r → r.ar = .pooled →
    NodeOp.ofUInt16? r.op = some .forallOp → TacticForallAt p j r

private theorem tacticNodeOk_inline0 (op : NodeOp) (s : Srt) (nU : Nat := 0)
    (bvs : List Nat := []) : TacticNodeOk (mkNodeRec op .inline0 0 0 s nU bvs) :=
  ⟨nofun, nofun, nofun, nofun, nofun⟩

private theorem tacticNodeOk_symRef (a0 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec .symRef .symRef a0 0 s nU bvs) :=
  ⟨nofun, nofun, nofun, nofun, nofun⟩

private theorem tacticNodeOk_symApp (a0 n : Nat) (hn : 2 ≤ n) (h32 : n < 2 ^ 32) (s : Srt)
    (nU : Nat) (bvs : List Nat) : TacticNodeOk (mkNodeRec .symApp .symApp a0 n s nU bvs) :=
  ⟨nofun, fun _ => ⟨NodeOp.ofUInt16?_toUInt16 .symApp,
    by dsimp only [mkNodeRec]; rw [toNat_ofNat32 h32]; exact hn⟩,
    nofun, nofun, nofun⟩

private theorem tacticNodeOk_lit {op : NodeOp} (hop : isTacticLitOp op = true)
    (a0 a1 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec op .literal a0 a1 s nU bvs) :=
  ⟨nofun, nofun, nofun, nofun, fun _ => ⟨op, NodeOp.ofUInt16?_toUInt16 op, hop⟩⟩

private theorem tacticNodeOk_inline1 {op : NodeOp} (hop : isTacticUnaryOp op = true)
    (a0 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec op .inline1 a0 0 s nU bvs) :=
  ⟨nofun, nofun, fun _ => ⟨op, NodeOp.ofUInt16?_toUInt16 op, hop⟩, nofun, nofun⟩

private theorem tacticNodeOk_inline2 {op : NodeOp} (hop : isTacticBinaryOp op = true)
    (a0 a1 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec op .inline2 a0 a1 s nU bvs) :=
  ⟨nofun, nofun, nofun, fun _ => ⟨op, NodeOp.ofUInt16?_toUInt16 op, hop⟩, nofun⟩

private theorem tacticNodeOk_ite (a0 : Nat) (s : Srt) (nU : Nat) (bvs : List Nat) :
    TacticNodeOk (mkNodeRec .ite .pooled a0 3 s nU bvs) :=
  ⟨fun _ => ⟨.ite, NodeOp.ofUInt16?_toUInt16 .ite, rfl⟩, nofun, nofun, nofun, nofun⟩

/-! ### Sort-table & signature agreement (`q.toProb.sigExt = probToSig p`) -/

private theorem resolveSortsTotalMode_append :
    ∀ (xs ys : List SortRec) (acc : Array SmtSort),
      resolveSortsTotalMode .fullDtQuant (xs ++ ys) acc =
        resolveSortsTotalMode .fullDtQuant ys (resolveSortsTotalMode .fullDtQuant xs acc)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => resolveSortsTotalMode_append xs ys _

private def slotSort (ds : List Nat) (j : Nat) : SmtSort :=
  if ds.contains j then .dt j else .usort j

private theorem slotRec_eq (ds : List Nat) {k : Nat} {acc : Array SmtSort}
    (hsz : acc.size = k + 3) (h32 : k + 3 < 2 ^ 32) :
    resolveSortRecMode? .fullDtQuant acc
      ⟨UInt32.ofNat (k + 3), slotKind ds k, UInt32.ofNat k, 0⟩ = some (slotSort ds k) := by
  have h32k0 : k < 2 ^ 32 := by omega
  unfold slotKind slotSort
  split <;>
  simp only [resolveSortRecMode?, resolveSortRec?, hsz,
    UInt32.toNat_ofNat_of_lt' h32, UInt32.toNat_ofNat_of_lt' h32k0,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem bvRec_eq {base w : Nat} {acc : Array SmtSort} (hsz : acc.size = base)
    (hbase32 : base < 2 ^ 32) (hwPos : 0 < w) (hwMax : w < maxBvWidth) :
    resolveSortRecMode? .fullDtQuant acc ⟨UInt32.ofNat base, .bv, UInt32.ofNat w, 0⟩ =
      some (.bv w) := by
  have hw32 : w < 2 ^ 32 := by unfold maxBvWidth at hwMax; omega
  simp only [resolveSortRecMode?, resolveSortRec?, hsz,
    UInt32.toNat_ofNat_of_lt' hbase32, UInt32.toNat_ofNat_of_lt' hw32,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    show 1 ≤ w by omega, hwMax, decide_true, Bool.and_self]

private theorem resolveSortsTotalMode_usorts (nU : Nat) (ds : List Nat) (hnU : nU < sizeBound) :
    ∀ (k : Nat), k ≤ nU →
      resolveSortsTotalMode .fullDtQuant
        ((List.range k).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec))
        #[.bool, .int, .real] =
      #[.bool, .int, .real] ++ ((List.range k).map (slotSort ds)).toArray := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, resolveSortsTotalMode_append,
      ih (by omega)]
    have hsz : (#[SmtSort.bool, .int, .real] ++
        ((List.range k).map (slotSort ds)).toArray).size = k + 3 := by
      simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
      show 3 + k = k + 3; omega
    have h32k : k + 3 < 2 ^ 32 := by unfold sizeBound at hnU; omega
    simp only [resolveSortsTotalMode, slotRec_eq ds hsz h32k, Option.getD_some]
    exact Array.toList_inj.mp (by simp)

private theorem resolveSortsTotalMode_bvs :
    ∀ (bvs : List Nat) (base : Nat) (acc : Array SmtSort),
      acc.size = base →
      base + bvs.length < sizeBound →
      (∀ w ∈ bvs, 0 < w ∧ w < maxBvWidth) →
      resolveSortsTotalMode .fullDtQuant (mkBvSorts base bvs) acc =
        acc ++ (bvs.map SmtSort.bv).toArray
  | [], _, acc, _, _, _ => by simp [mkBvSorts, resolveSortsTotalMode]
  | w :: ws, base, acc, hsz, hlt, hwOk => by
    obtain ⟨hwPos, hwMax⟩ := hwOk w List.mem_cons_self
    have hbase32 : base < 2 ^ 32 := by
      dsimp only [List.length] at hlt; unfold sizeBound at hlt; omega
    simp only [mkBvSorts, resolveSortsTotalMode, bvRec_eq hsz hbase32 hwPos hwMax, Option.getD_some]
    rw [resolveSortsTotalMode_bvs ws (base + 1) (acc.push (.bv w))
      (by simp [hsz]) (by dsimp only [List.length] at hlt; omega)
      (fun w' hw' => hwOk w' (List.mem_cons_of_mem _ hw'))]
    exact Array.toList_inj.mp (by simp)

private theorem resolvedSortsExt_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[] =
      #[.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray ++
        (bvs.map SmtSort.bv).toArray := by
  have hnU : nU < sizeBound := by have := ht.1; omega
  have hlist : (mkSorts nU bvs ds).toList =
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) ++
      mkBvSorts (nU + 3) bvs := by simp [mkSorts]
  rw [hlist, resolveSortsTotalMode_append]
  have hus : resolveSortsTotalMode .fullDtQuant
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) #[] =
      #[.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray :=
    resolveSortsTotalMode_usorts nU ds hnU nU (Nat.le_refl _)
  rw [hus]
  exact resolveSortsTotalMode_bvs bvs (nU + 3) _
    (by simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
        show 3 + nU = nU + 3; omega) ht.1 ht.2

public theorem resolvedSortsExt_mkSorts_getElem? {nU : Nat} {bvs ds : List Nat}
    (ht : BvTabOk nU bvs) (sid : Nat) :
    (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[])[sid]? =
      resolveSort (mkSorts nU bvs ds) sid := by
  rw [resolvedSortsExt_mkSorts ht]
  match sid with
  | 0 | 1 | 2 =>
    unfold resolveSort
    rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
      mkSorts, Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
    simp
  | j + 3 =>
    by_cases hj : j < nU
    · have h32 : j < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
      have h1 : ((#[SmtSort.bool, .int, .real] ++
          ((List.range nU).map (slotSort ds)).toArray) ++
          (bvs.map SmtSort.bv).toArray)[j + 3]? = some (slotSort ds j) := by
        rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
        simp [List.getElem?_range hj]
      have h2 : (mkSorts nU bvs ds)[j + 3]? =
          some ⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ := by
        rw [mkSorts, Array.getElem?_append_left (by simp; omega),
          Array.getElem?_append_right (by simp)]
        simp [List.getElem?_range hj]
      rw [h1]; unfold resolveSort; simp only [h2]
      unfold slotKind slotSort
      split <;> simp [UInt32.toNat_ofNat_of_lt' h32]
    · by_cases hjbv : j - nU < bvs.length
      · let i := j - nU
        have hjEq : j + 3 = nU + 3 + i := by dsimp [i]; omega
        have hiLt : i < bvs.length := hjbv
        let w := bvs[i]
        have hbi : bvs[i]? = some w := List.getElem?_eq_getElem hiLt
        obtain ⟨hwPos, hwMax⟩ := ht.2 w (List.getElem_mem hiLt)
        have hw32 : w < 2 ^ 32 := by unfold maxBvWidth at hwMax; omega
        have h1 : ((#[SmtSort.bool, .int, .real] ++
            ((List.range nU).map (slotSort ds)).toArray) ++
            (bvs.map SmtSort.bv).toArray)[j + 3]? = some (.bv w) := by
          let pre1 : Array SmtSort :=
            #[SmtSort.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray
          have hpre1 : pre1.size = 3 + nU := by
            simp only [pre1, Array.size_append, List.size_toArray, List.length_map,
              List.length_range]; rfl
          change (pre1 ++ (bvs.map SmtSort.bv).toArray)[j + 3]? = _
          rw [hjEq, Array.getElem?_append_right (by rw [hpre1]; omega)]
          simp [hpre1, show nU + 3 + i - (3 + nU) = i by omega, hbi]
        have h2 : (mkSorts nU bvs ds)[j + 3]? =
            some ⟨UInt32.ofNat (nU + 3 + i), .bv, UInt32.ofNat w, 0⟩ := by
          let pre2 : Array SortRec :=
            #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩, ⟨2, .real, 0, 0⟩] ++
              ((List.range nU).map fun j =>
                (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).toArray
          have hpre2 : pre2.size = 3 + nU := by
            simp only [pre2, Array.size_append, List.size_toArray, List.length_map,
              List.length_range]; rfl
          change (pre2 ++ (mkBvSorts (nU + 3) bvs).toArray)[j + 3]? = _
          rw [hjEq, Array.getElem?_append_right (by rw [hpre2]; omega)]
          simp [hpre2, show nU + 3 + i - (3 + nU) = i by omega, mkBvSorts_getElem?, hbi]
        rw [h1]; unfold resolveSort
        simp [h2, UInt32.toNat_ofNat_of_lt' hw32, hwPos]
      · rw [Array.getElem?_eq_none (by simp; omega)]; unfold resolveSort
        rw [Array.getElem?_eq_none (by simp [mkSorts, mkBvSorts_length]; omega)]

private theorem tableMode_append : ∀ (xs ys : List SortRec) (acc : Array SmtSort),
    resolveSortTableMode? .fullDtQuant (xs ++ ys) acc =
      (resolveSortTableMode? .fullDtQuant xs acc).bind (resolveSortTableMode? .fullDtQuant ys ·)
  | [], _, _ => rfl
  | r :: xs, ys, acc => by
    dsimp only [List.cons_append, resolveSortTableMode?]
    cases resolveSortRecMode? .fullDtQuant acc r with
    | none => rfl
    | some _ => exact tableMode_append xs ys _

private theorem tableMode_slots (nU : Nat) (ds : List Nat) (hnU : nU < sizeBound) :
    ∀ (k : Nat), k ≤ nU →
      resolveSortTableMode? .fullDtQuant
        ((List.range k).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec))
        #[.bool, .int, .real] =
      some (#[.bool, .int, .real] ++ ((List.range k).map (slotSort ds)).toArray) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, tableMode_append, ih (by omega)]
    have hsz : (#[SmtSort.bool, .int, .real] ++
        ((List.range k).map (slotSort ds)).toArray).size = k + 3 := by
      simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
      show 3 + k = k + 3; omega
    have h32k : k + 3 < 2 ^ 32 := by unfold sizeBound at hnU; omega
    simp only [Option.bind_some, resolveSortTableMode?, slotRec_eq ds hsz h32k]
    exact congrArg some (Array.toList_inj.mp (by simp))

private theorem tableMode_bvs :
    ∀ (bvs : List Nat) (base : Nat) (acc : Array SmtSort),
      acc.size = base →
      base + bvs.length < sizeBound →
      (∀ w ∈ bvs, 0 < w ∧ w < maxBvWidth) →
      resolveSortTableMode? .fullDtQuant (mkBvSorts base bvs) acc =
        some (acc ++ (bvs.map SmtSort.bv).toArray)
  | [], _, acc, _, _, _ => by simp [mkBvSorts, resolveSortTableMode?]
  | w :: ws, base, acc, hsz, hlt, hwOk => by
    obtain ⟨hwPos, hwMax⟩ := hwOk w List.mem_cons_self
    have hbase32 : base < 2 ^ 32 := by
      dsimp only [List.length] at hlt; unfold sizeBound at hlt; omega
    simp only [mkBvSorts, resolveSortTableMode?, bvRec_eq hsz hbase32 hwPos hwMax]
    rw [tableMode_bvs ws (base + 1) (acc.push (.bv w))
      (by simp [hsz]) (by dsimp only [List.length] at hlt; omega)
      (fun w' hw' => hwOk w' (List.mem_cons_of_mem _ hw'))]
    exact congrArg some (Array.toList_inj.mp (by simp))

/-- The sort table of `mkSorts nU bvs ds` validates under `.fullDtQuant`. -/
public theorem tableMode_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    resolveSortTableMode? .fullDtQuant (mkSorts nU bvs ds).toList #[] =
      some (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]) := by
  have hnU : nU < sizeBound := by have := ht.1; omega
  rw [resolvedSortsExt_mkSorts ht]
  have hlist : (mkSorts nU bvs ds).toList =
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) ++
      mkBvSorts (nU + 3) bvs := by simp [mkSorts]
  rw [hlist, tableMode_append]
  have hus : resolveSortTableMode? .fullDtQuant
      (⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
        (List.range nU).map fun j =>
          (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)) #[] =
      some (#[.bool, .int, .real] ++ ((List.range nU).map (slotSort ds)).toArray) :=
    tableMode_slots nU ds hnU nU (Nat.le_refl _)
  rw [hus, Option.bind_some]
  exact tableMode_bvs bvs (nU + 3) _
    (by simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
        show 3 + nU = nU + 3; omega) ht.1 ht.2

private theorem foldl_sortBound_bvs (f : SmtSort → Nat) (hf : ∀ w, f (.bv w) = 0) :
    ∀ (bvs : List Nat) (acc : Nat),
      (bvs.map SmtSort.bv).foldl (fun a s => max a (f s)) acc = acc
  | [], _ => rfl
  | w :: ws, acc => by simp [List.foldl_cons, hf w, foldl_sortBound_bvs f hf ws acc]

private theorem foldl_sortKind_mkBvSorts (k : SortKind) (hk : (SortKind.bv == k) = false) :
    ∀ (bvs : List Nat) (base acc : Nat),
      (mkBvSorts base bvs).foldl
        (fun a r => if r.kind == k then Nat.max a (r.a.toNat + 1) else a) acc = acc
  | [], _, _ => rfl
  | _ :: ws, base, acc => by
    simp [mkBvSorts, List.foldl_cons, hk, foldl_sortKind_mkBvSorts k hk ws (base + 1) acc]

private theorem foldl_slots {nU : Nat} {ds : List Nat} (hnU : nU < 2 ^ 32) (f : SmtSort → Nat)
    (kk : SortKind) (hf : ∀ j, f (slotSort ds j) = if slotKind ds j == kk then j + 1 else 0) :
    ∀ k ≤ nU, ((List.range k).map (slotSort ds)).foldl (fun acc s => max acc (f s)) 0 =
      ((List.range k).map fun j =>
        (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).foldl
        (fun acc r => if r.kind == kk then Nat.max acc (r.a.toNat + 1) else acc) 0 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have h32 : k < 2 ^ 32 := by omega
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, hf, UInt32.toNat_ofNat_of_lt' h32]
    split
    · rfl
    · exact Nat.max_zero _

private theorem maxUsortBound_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    maxUsortBound (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]).toList =
      countSortKindMax (mkSorts nU bvs ds) .usort := by
  have h32 : nU < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
  rw [resolvedSortsExt_mkSorts ht, countSortKindMax, ← Array.foldl_toList]
  simp only [maxUsortBound, mkSorts, Array.toList_append, List.foldl_append]
  change (bvs.map SmtSort.bv).foldl _ (((List.range nU).map (slotSort ds)).foldl _ 0) =
    (mkBvSorts (nU + 3) bvs).foldl _ (((List.range nU).map fun j =>
      (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).foldl _ 0)
  rw [foldl_sortBound_bvs sortUsortBound (fun _ => rfl), foldl_sortKind_mkBvSorts .usort rfl]
  exact foldl_slots h32 sortUsortBound .usort
    (fun j => by unfold slotSort slotKind; split <;> rfl) nU (Nat.le_refl _)

private theorem maxDtBound_mkSorts {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    maxDtBound (resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]).toList =
      countSortKindMax (mkSorts nU bvs ds) .dt := by
  have h32 : nU < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
  rw [resolvedSortsExt_mkSorts ht, countSortKindMax, ← Array.foldl_toList]
  simp only [maxDtBound, mkSorts, Array.toList_append, List.foldl_append]
  change (bvs.map SmtSort.bv).foldl _ (((List.range nU).map (slotSort ds)).foldl _ 0) =
    (mkBvSorts (nU + 3) bvs).foldl _ (((List.range nU).map fun j =>
      (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).foldl _ 0)
  rw [foldl_sortBound_bvs sortDtBound (fun _ => rfl), foldl_sortKind_mkBvSorts .dt rfl]
  exact foldl_slots h32 sortDtBound .dt
    (fun j => by unfold slotSort slotKind; split <;> rfl) nU (Nat.le_refl _)

private theorem resolveSortList_isSome {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs)
    {pool : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      (∀ j < k, ((pool[off + j]?).getD 0).toNat < nU + 3 + bvs.length) →
      ∃ rs, resolveSortList (mkSorts nU bvs ds) pool off k = some rs
  | _, 0, _, _ => ⟨[], rfl⟩
  | off, k + 1, hle, hlt => by
    have h0 : off < pool.size := by omega
    have hsid : pool[off].toNat < nU + 3 + bvs.length := by simpa [h0] using hlt 0 (by omega)
    have hres : ∃ s, resolveSort (mkSorts nU bvs ds) pool[off].toNat = some s := by
      rw [← resolvedSortsExt_mkSorts_getElem? ht, resolvedSortsExt_mkSorts ht]
      exact ⟨_, Array.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨s, hs⟩ := hres
    obtain ⟨rs, hrs⟩ := resolveSortList_isSome (ds := ds) ht (pool := pool) (off := off + 1)
      (k := k) (by omega) (fun j hj => by
        have := hlt (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    exact ⟨s :: rs, by simp [resolveSortList, h0, hs, hrs]⟩

private theorem resolveSortList_eq_map_range {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs)
    {pool : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      (∀ j < k, ((pool[off + j]?).getD 0).toNat < nU + 3 + bvs.length) →
      (resolveSortList (mkSorts nU bvs ds) pool off k).getD [] =
        let rs := resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[]
        (List.range k).map fun j => (rs[((pool[off + j]?).getD 0).toNat]?).getD .bool := by
  intro off k
  induction k generalizing off with
  | zero => intro _ _; simp [resolveSortList]
  | succ k ih =>
    intro hle hlt
    have h0 : off < pool.size := by omega
    have hsid : pool[off].toNat < nU + 3 + bvs.length := by simpa [h0] using hlt 0 (by omega)
    have hres : ∃ s, resolveSort (mkSorts nU bvs ds) pool[off].toNat = some s := by
      rw [← resolvedSortsExt_mkSorts_getElem? ht, resolvedSortsExt_mkSorts ht]
      exact ⟨_, Array.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨s, hs⟩ := hres
    have hltRest : ∀ j < k, ((pool[off + 1 + j]?).getD 0).toNat < nU + 3 + bvs.length :=
      fun j hj => by
        have := hlt (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this
    have hih := ih (off := off + 1) (by omega) hltRest
    obtain ⟨rs, hrs⟩ := resolveSortList_isSome (ds := ds) ht (off := off + 1) (k := k) (by omega)
      hltRest
    rw [hrs] at hih; simp only [Option.getD_some] at hih; dsimp only at hih ⊢
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [resolveSortList, Array.getElem?_eq_getElem h0, hs, hrs, bind, Option.bind,
      Option.getD_some, Nat.add_zero, resolvedSortsExt_mkSorts_getElem? ht]
    congr 1; rw [hih]
    refine List.map_congr_left fun j _ => ?_
    rw [resolvedSortsExt_mkSorts_getElem? ht, show off + 1 + j = off + (j + 1) by omega]; rfl

/-! ### Unified `PoolSymInv` & `QWf` across initial, node, and quantifier passes -/

private def PoolSymInv (st : EncState) : Prop :=
  st.nPool = st.pool.size ∧
  ∀ e ∈ st.symsR,
    e.symRec.argPoolOff.toNat + e.symRec.arity.toNat ≤ st.pool.size ∧
    ∀ j < e.symRec.arity.toNat,
      ((st.pool[e.symRec.argPoolOff.toNat + j]?).getD 0).toNat < st.nU + 3 + st.bvs.length

private theorem poolSymInv_mono {st st' : EncState} (hp : PoolSymInv st)
    (hsrEq : st.symsR = st'.symsR) (hnEq : st.nU = st'.nU) (hbvEq : st.bvs = st'.bvs)
    (hpfx : st.pool.toList <+: st'.pool.toList) (hnp' : st'.nPool = st'.pool.size) :
    PoolSymInv st' := by
  refine ⟨hnp', fun e he => ?_⟩
  rw [← hsrEq] at he
  obtain ⟨hb, hj⟩ := hp.2 e he
  obtain ⟨t, ht⟩ := hpfx
  have hsz : st.pool.size ≤ st'.pool.size := by
    have := congrArg List.length ht; simp at this; omega
  refine ⟨by omega, fun j' hj' => ?_⟩
  have hlt : e.symRec.argPoolOff.toNat + j' < st.pool.size := by omega
  have hget : st'.pool[e.symRec.argPoolOff.toNat + j']? =
      st.pool[e.symRec.argPoolOff.toNat + j']? := by
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← ht,
      List.getElem?_append_left (by simpa using hlt)]
  rw [hget, ← hnEq, ← hbvEq]; exact hj j' hj'

private theorem poolSymInv_push {st st' : EncState} {r : NodeRec}
    (hpu : st.push r = some st') (hp : PoolSymInv st) : PoolSymInv st' := by
  obtain ⟨_, rfl⟩ := EncState.push_eq_some hpu; exact hp

private theorem poolSymInv_pushLit {st st' : EncState} {z : Int}
    (hp : PoolSymInv st) (hpl : st.pushLit z = some st') : PoolSymInv st' := by
  cases st; dsimp only [EncState.pushLit] at hpl
  cases hl : limbsOf maxLimbs z.natAbs with
  | none => rw [hl] at hpl; cases hpl
  | some ls =>
    rw [hl] at hpl; dsimp only at hpl; rw [withNat_eq] at hpl
    obtain ⟨_, hp'⟩ := ite_none_eq_some hpl
    exact poolSymInv_push hp' hp

private theorem poolSymInv_pushBvLit {st st' : EncState} {w val : Nat}
    (hp : PoolSymInv st) (hpl : st.pushBvLit w val = some st') : PoolSymInv st' := by
  cases st; dsimp only [EncState.pushBvLit] at hpl
  obtain ⟨_, hpl⟩ := ite_none_eq_some hpl; rw [withNat_eq] at hpl
  obtain ⟨_, hp'⟩ := ite_none_eq_some hpl
  exact poolSymInv_push hp' hp

private theorem poolSymInv_pushApp {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (hp : PoolSymInv st) (hpa : st.pushApp m ids s = some st') : PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU bvs mls mi =>
  dsimp only [EncState.pushApp] at hpa; rw [withNat_eq] at hpa
  obtain ⟨_, hpa⟩ := ite_none_eq_some hpa
  let po' := ids.foldl (fun po i => UInt32.ofNat i :: po) (UInt32.ofNat m :: po)
  have hrev : po'.reverse = po.reverse ++ UInt32.ofNat m :: ids.map UInt32.ofNat := by
    dsimp only [po']; rw [foldl_cons_reverse]; simp
  have hpfx : (EncState.mk sy nsy ns nn po np li nl nU bvs mls mi).pool.toList <+:
      (EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU bvs mls mi).pool.toList := by
    simp only [EncState.pool, List.toList_toArray, hrev]; exact List.prefix_append _ _
  have hnp' : np + (ids.length + 1) =
      (EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU bvs mls mi).pool.size := by
    have hnp0 := hp.1
    simp only [EncState.pool, List.size_toArray] at hnp0 ⊢
    rw [hrev, List.length_append, List.length_cons, List.length_map, ← hnp0]
  exact poolSymInv_push hpa (poolSymInv_mono hp rfl rfl rfl hpfx hnp')

private theorem poolSymInv_pushPooled {st st' : EncState} {op : NodeOp} {ids : List Nat}
    {s : Srt} (hp : PoolSymInv st) (hpa : st.pushPooled op ids s = some st') :
    PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU bvs mls mi =>
  dsimp only [EncState.pushPooled] at hpa; rw [withNat_eq] at hpa
  obtain ⟨_, hpa⟩ := ite_none_eq_some hpa
  let po' := ids.foldl (fun po i => UInt32.ofNat i :: po) po
  have hrev : po'.reverse = po.reverse ++ ids.map UInt32.ofNat := foldl_cons_reverse _ _ _
  have hpfx : (EncState.mk sy nsy ns nn po np li nl nU bvs mls mi).pool.toList <+:
      (EncState.mk sy nsy ns nn po' (np + ids.length) li nl nU bvs mls mi).pool.toList := by
    simp only [EncState.pool, List.toList_toArray, hrev]; exact List.prefix_append _ _
  have hnp' : np + ids.length =
      (EncState.mk sy nsy ns nn po' (np + ids.length) li nl nU bvs mls mi).pool.size := by
    have hnp0 := hp.1
    simp only [EncState.pool, List.size_toArray] at hnp0 ⊢
    rw [hrev, List.length_append, List.length_map, ← hnp0]
  exact poolSymInv_push hpa (poolSymInv_mono hp rfl rfl rfl hpfx hnp')

private theorem poolSymInv_addSym {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (hp : PoolSymInv st) (hdecl : FnSig.DeclOk st.nU st.bvs sig) (ht : BvTabOk st.nU st.bvs)
    (ha : st.addSym src sig = some st') : PoolSymInv st' := by
  obtain ⟨hlt, rfl⟩ := EncState.addSym_eq_some ha
  have hnp0 := hp.1
  simp only [EncState.pool, List.size_toArray, List.length_reverse] at hnp0
  let po' := sig.args.foldl (fun po s => UInt32.ofNat (s.sid st.nU st.bvs) :: po) st.poolR
  have hrev : po'.reverse =
      st.poolR.reverse ++ sig.args.map (fun s => UInt32.ofNat (s.sid st.nU st.bvs)) :=
    foldl_cons_reverse _ _ _
  have hsz' : po'.reverse.toArray.size = st.nPool + sig.args.length := by simp [hrev, hnp0]
  refine ⟨by simpa [EncState.pool, po'] using hsz'.symm, fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | he
  · have h32np : st.nPool < 2 ^ 32 := by unfold sizeBound at hlt; omega
    have h32ar : sig.args.length < 2 ^ 32 := by unfold sizeBound at hlt; omega
    simp only [UInt32.toNat_ofNat_of_lt' h32np, UInt32.toNat_ofNat_of_lt' h32ar, EncState.pool]
    refine ⟨by change st.nPool + sig.args.length ≤ po'.reverse.toArray.size; rw [hsz']; omega,
      fun j hj => ?_⟩
    have hget : po'.reverse.toArray[st.nPool + j]? =
        some (UInt32.ofNat ((sig.args[j]'hj).sid st.nU st.bvs)) := by
      rw [← Array.getElem?_toList, List.toList_toArray, hrev,
        List.getElem?_append_right (by rw [List.length_reverse, hnp0]; exact Nat.le_add_right _ _),
        List.length_reverse, hnp0, Nat.add_sub_cancel_left]
      simp [hj]
    change ((po'.reverse.toArray[st.nPool + j]?).getD 0).toNat < st.nU + 3 + st.bvs.length
    rw [hget]
    have hsDecl := FnSig.declOk_arg hdecl (List.getElem_mem hj)
    rw [Option.getD_some, UInt32.toNat_ofNat_of_lt' (Srt.sid_lt hsDecl ht)]
    exact Srt.sid_lt_size hsDecl
  · obtain ⟨hb, hj⟩ := hp.2 e he
    refine ⟨?_, fun j hj' => ?_⟩
    · change e.symRec.argPoolOff.toNat + e.symRec.arity.toNat ≤ po'.reverse.toArray.size
      rw [hsz']; simp only [EncState.pool, List.size_toArray, List.length_reverse] at hb; omega
    · have hlt' : e.symRec.argPoolOff.toNat + j < st.poolR.reverse.length := by
        simp only [EncState.pool, List.size_toArray] at hb; omega
      have hget : po'.reverse.toArray[e.symRec.argPoolOff.toNat + j]? =
          st.pool[e.symRec.argPoolOff.toNat + j]? := by
        rw [← Array.getElem?_toList, ← Array.getElem?_toList, List.toList_toArray,
          EncState.pool, List.toList_toArray, hrev, List.getElem?_append_left hlt']
      change ((po'.reverse.toArray[e.symRec.argPoolOff.toNat + j]?).getD 0).toNat <
        st.nU + 3 + st.bvs.length
      rw [hget]; exact hj j hj'

private def IsForallRec (r : NodeRec) : Prop :=
  r.ar = .pooled ∧ NodeOp.ofUInt16? r.op = some .forallOp

private theorem TacticNodeOk.not_forall {r : NodeRec} (h : TacticNodeOk r) (hfa : IsForallRec r) :
    False := by
  obtain ⟨op, hop, hp⟩ := h.1 hfa.1
  rw [hfa.2] at hop; cases hop; cases hp

private def ForallSt (st : EncState) (j : Nat) (r : NodeRec) : Prop :=
  2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ st.pool.size ∧
    ∀ t < r.a1.toNat, ((st.pool[r.a0.toNat + t]?).getD 0).toNat < j

private structure QWf (σ : QSt) : Prop where
  inv : σ.1.Inv
  nodes : ∀ (j : Nat) (r : NodeRec), σ.1.nodes[j]? = some r → TacticNodeOk r ∨ IsForallRec r
  fa : ∀ (j : Nat) (r : NodeRec), σ.1.nodes[j]? = some r → IsForallRec r →
    ForallSt σ.1 j r ∧ j ∈ σ.2
  pool : PoolSymInv σ.1
  tab : BvTabOk σ.1.nU σ.1.bvs

private theorem ForallSt.mono {st st' : EncState} {j : Nat} {r : NodeRec}
    (h : ForallSt st j r) (hp : st.pool.toList <+: st'.pool.toList) : ForallSt st' j r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, Nat.le_trans h2 (size_le hp), fun t ht => ?_⟩
  have hlt : r.a0.toNat + t < st.pool.size := by omega
  have h0 := h3 t ht
  rw [Array.getElem?_eq_getElem hlt] at h0
  rw [getElem?_of_prefix hp (Array.getElem?_eq_getElem hlt)]; exact h0

private theorem qwf_ext {σ : QSt} {st' : EncState} {qs' : List Nat} (h : QWf σ) (hi : st'.Inv)
    (hl : σ.1.Le st') (hp : PoolSymInv st') (hqs : ∀ {x}, x ∈ σ.2 → x ∈ qs')
    (hnew : ∀ j r, σ.1.nodes.size ≤ j → st'.nodes[j]? = some r →
      TacticNodeOk r ∨ (IsForallRec r ∧ ForallSt st' j r ∧ j ∈ qs')) :
    QWf (st', qs') := by
  have hold : ∀ j r, st'.nodes[j]? = some r → j < σ.1.nodes.size → σ.1.nodes[j]? = some r := by
    intro j r hj hlt
    have h0 := getElem?_of_prefix hl.nodes (Array.getElem?_eq_getElem hlt)
    rw [hj] at h0; rw [Array.getElem?_eq_getElem hlt, Option.some.inj h0]
  refine ⟨hi, fun j r hj => ?_, fun j r hj hfa => ?_, hp, by rw [← hl.nU, ← hl.bvs]; exact h.tab⟩
  · by_cases hlt : j < σ.1.nodes.size
    · exact h.nodes j r (hold j r hj hlt)
    · rcases hnew j r (by omega) hj with h1 | h1
      · exact .inl h1
      · exact .inr h1.1
  · by_cases hlt : j < σ.1.nodes.size
    · obtain ⟨h1, h2⟩ := h.fa j r (hold j r hj hlt) hfa
      exact ⟨h1.mono hl.pool, hqs h2⟩
    · rcases hnew j r (by omega) hj with h1 | h1
      · exact (h1.not_forall hfa).elim
      · exact h1.2

private theorem qwf_cons {σ : QSt} (h : QWf σ) (a : Nat) : QWf (σ.1, a :: σ.2) :=
  qwf_ext h h.inv (.refl _) h.pool (List.mem_cons_of_mem _) fun _ _ _ hr =>
    absurd (lt_of_getElem? hr) (by omega)

private theorem qwf_push {σ : QSt} {st' : EncState} {r : NodeRec} (h : QWf σ)
    (hp : σ.1.push r = some st') (hr : TacticNodeOk r) : QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, -, hnode, hsz, -⟩ := push_spec h.inv hp
  refine ⟨qwf_ext h i1 l1 (poolSymInv_push hp h.pool) id fun j r' hj hr' => .inl ?_, l1⟩
  have : j = σ.1.nodes.size := by have := lt_of_getElem? hr'; omega
  subst this; rw [hnode] at hr'; cases hr'; exact hr

private theorem qwf_addSym {σ : QSt} {st' : EncState} {src : SymSrc} {sig : FnSig} (h : QWf σ)
    (hd : FnSig.DeclOk σ.1.nU σ.1.bvs sig) (ha : σ.1.addSym src sig = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, hn, -⟩ := addSym_spec h.inv hd ha
  refine ⟨qwf_ext h i1 l1 (poolSymInv_addSym h.pool hd h.tab ha) id fun j _ _ hr => ?_, l1⟩
  rw [hn] at hr; have := lt_of_getElem? hr; omega

private theorem qwf_pushApp {σ : QSt} {st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (h : QWf σ) (hne : 1 ≤ ids.length) (hp : σ.1.pushApp m ids s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, -, hnode, hseg, hsz, -⟩ := pushApp_spec h.inv hp
  have h32 : (UInt32.ofNat m :: ids.map UInt32.ofNat).length < 2 ^ 32 :=
    hseg.len_lt (by rw [EncState.size_pool, ← i1.nPool]; exact i1.poolB)
  simp only [List.length_cons, List.length_map] at h32
  refine ⟨qwf_ext h i1 l1 (poolSymInv_pushApp h.pool hp) id fun j _ _ hr' => .inl ?_, l1⟩
  have : j = σ.1.nodes.size := by have := lt_of_getElem? hr'; omega
  subst this; rw [hnode] at hr'; cases hr'
  exact tacticNodeOk_symApp _ _ (by omega) h32 _ _ _

private theorem qwf_pushPooled_ite {σ : QSt} {st' : EncState} {ids : List Nat} {s : Srt}
    (h : QWf σ) (h3 : ids.length = 3) (hp : σ.1.pushPooled .ite ids s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' := by
  obtain ⟨i1, l1, -, hnode, -, hsz, -⟩ := pushPooled_spec h.inv hp
  refine ⟨qwf_ext h i1 l1 (poolSymInv_pushPooled h.pool hp) id fun j _ _ hr' => .inl ?_, l1⟩
  have : j = σ.1.nodes.size := by have := lt_of_getElem? hr'; omega
  subst this; rw [hnode, h3] at hr'; cases hr'; exact tacticNodeOk_ite _ s _ _

private theorem qwf_pushLit {σ : QSt} {st' : EncState} {z : Int} (h : QWf σ)
    (hp : σ.1.pushLit z = some st') : QWf (st', σ.2) ∧ σ.1.Le st' := by
  rcases σ with ⟨⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, qs⟩
  obtain ⟨i1, l1, -, hsz, -⟩ := pushLit_spec (dts := []) h.inv hp
  obtain ⟨r, hr, hn⟩ : ∃ r, TacticNodeOk r ∧ st'.nodesR = r :: ns := by
    dsimp only [EncState.pushLit] at hp
    rcases hl : limbsOf maxLimbs z.natAbs with _ | ls
    · rw [hl] at hp; cases hp
    rw [hl] at hp; dsimp only at hp; rw [withNat_eq] at hp
    obtain ⟨_, hp'⟩ := ite_none_eq_some hp
    obtain ⟨_, rfl⟩ := EncState.push_eq_some hp'
    exact ⟨_, tacticNodeOk_lit (op := if z < 0 then .intNeg else .intPos)
      (by split <;> rfl) _ _ .int _ _, rfl⟩
  refine ⟨qwf_ext h i1 l1 (poolSymInv_pushLit h.pool hp) id fun j _ hj hr' => .inl ?_, l1⟩
  have hsz' : st'.nodes.size = ns.reverse.toArray.size + 1 := by simp [EncState.nodes, hn]
  have : j = ns.reverse.toArray.size := by
    dsimp only [EncState.nodes] at hj ⊢; have := lt_of_getElem? hr'; omega
  subst this
  have hnode : st'.nodes[ns.reverse.toArray.size]? = some r := by simp [EncState.nodes, hn]
  rw [hnode] at hr'; cases hr'; exact hr

private theorem qwf_pushBvLit {σ : QSt} {st' : EncState} {w val : Nat} (h : QWf σ)
    (hs : Srt.DeclOk σ.1.nU σ.1.bvs (.bv w)) (hp : σ.1.pushBvLit w val = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' := by
  rcases σ with ⟨⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, qs⟩
  obtain ⟨i1, l1, -, hsz, -⟩ := pushBvLit_spec (dts := []) h.inv hs hp
  obtain ⟨r, hr, hn⟩ : ∃ r, TacticNodeOk r ∧ st'.nodesR = r :: ns := by
    dsimp only [EncState.pushBvLit] at hp
    obtain ⟨_, hp'⟩ := ite_none_eq_some hp; rw [withNat_eq] at hp'
    obtain ⟨_, hp''⟩ := ite_none_eq_some hp'
    obtain ⟨_, rfl⟩ := EncState.push_eq_some hp''
    exact ⟨_, tacticNodeOk_lit (op := .bvLit) rfl _ _ (.bv w) _ _, rfl⟩
  refine ⟨qwf_ext h i1 l1 (poolSymInv_pushBvLit h.pool hp) id fun j _ hj hr' => .inl ?_, l1⟩
  have hsz' : st'.nodes.size = ns.reverse.toArray.size + 1 := by simp [EncState.nodes, hn]
  have : j = ns.reverse.toArray.size := by
    dsimp only [EncState.nodes] at hj ⊢; have := lt_of_getElem? hr'; omega
  subst this
  have hnode : st'.nodes[ns.reverse.toArray.size]? = some r := by simp [EncState.nodes, hn]
  rw [hnode] at hr'; cases hr'; exact hr

private theorem qwf_push1 {σ : QSt} {st' : EncState} {op : NodeOp} {a : Nat} {s : Srt}
    (hop : isTacticUnaryOp op = true) (h : QWf σ) (hp : σ.1.push1 op a s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' :=
  qwf_push h hp (tacticNodeOk_inline1 hop _ _ _ _)

private theorem qwf_push2 {σ : QSt} {st' : EncState} {op : NodeOp} {a b : Nat} {s : Srt}
    (hop : isTacticBinaryOp op = true) (h : QWf σ) (hp : σ.1.push2 op a b s = some st') :
    QWf (st', σ.2) ∧ σ.1.Le st' :=
  qwf_push h hp (tacticNodeOk_inline2 hop _ _ _ _ _)

private theorem qwf_pushSymApp {σ : QSt} {st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (h : QWf σ) (hp : σ.1.pushSymApp m ids s = some st') : QWf (st', σ.2) ∧ σ.1.Le st' := by
  cases ids with
  | nil => exact qwf_push h hp (tacticNodeOk_symRef _ _ _ _)
  | cons _ _ => exact qwf_pushApp h (by simp) hp

private theorem qwf_addFuns :
    ∀ {fs : List FnSig} {st st' : EncState} {f : Nat},
      QWf (st, []) → (∀ sig ∈ fs, FnSig.DeclOk st.nU st.bvs sig) →
      st.addFuns f fs = some st' → QWf (st', []) ∧ st.Le st'
  | [], _, _, _, hq, _, ha => by cases ha; exact ⟨hq, .refl _⟩
  | sig :: _, st, _, f, hq, hall, ha => by
    dsimp only [EncState.addFuns] at ha
    cases h1 : st.addSym (.fn f) sig with
    | none => rw [h1] at ha; cases ha
    | some st1 =>
      rw [h1] at ha; dsimp only at ha
      obtain ⟨q1, l1⟩ := qwf_addSym hq (hall sig List.mem_cons_self) h1
      obtain ⟨q2, l2⟩ := qwf_addFuns q1
        (fun s hs => by rw [← l1.nU, ← l1.bvs]; exact hall s (List.mem_cons_of_mem _ hs)) ha
      exact ⟨q2, l1.trans l2⟩

private theorem qwf_addLits :
    ∀ {zs : List Int} {st st' : EncState},
      QWf (st, []) → st.addLits zs = some st' → QWf (st', []) ∧ st.Le st'
  | [], _, _, hq, ha => by cases ha; exact ⟨hq, .refl _⟩
  | z :: _, st, _, hq, ha => by
    dsimp only [EncState.addLits] at ha
    cases h1 : st.pushLit z with
    | none => rw [h1] at ha; cases ha
    | some st1 =>
      rw [h1] at ha
      obtain ⟨q1, l1⟩ := qwf_pushLit hq h1
      obtain ⟨q2, l2⟩ := qwf_addLits q1 ha
      exact ⟨q2, l1.trans l2⟩

private theorem declOk_srt {g : Goal} {st : EncState} {k : Nat} {s : Srt}
    (hnEq : st.nU = g.nU) (hbvEq : st.bvs = g.bvWidths)
    (hbvSrt : srtsBvOk g.bvWidths g.srts = true) (hsEq : g.srts.get k = s) :
    Srt.DeclOk st.nU st.bvs s :=
  ⟨by rw [hnEq, ← hsEq]; exact g.need_srt k, by rw [hbvEq, ← hsEq]; exact srtsBvOk_get hbvSrt k⟩

private theorem qwf_encNode {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (hq : QWf (st, [])) (hnEq : st.nU = g.nU) (hbvEq : st.bvs = g.bvWidths)
    (hbvSrt : srtsBvOk g.bvWidths g.srts = true)
    (h : encNode g L st k nd = some st') : QWf (st', []) ∧ st.Le st' := by
  cases nd with
  | atom s | qall _ _ _ _ | qex _ _ _ _ =>
    dsimp only [encNode] at h
    obtain ⟨hsEq, h⟩ := ite_none_eq_some h
    cases h1 : st.addSym _ _ with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      obtain ⟨q1, l1⟩ := qwf_addSym hq
        (FnSig.declOk_of (by simp) (declOk_srt hnEq hbvEq hbvSrt hsEq)) h1
      obtain ⟨q2, l2⟩ := qwf_push q1 h (tacticNodeOk_symRef _ _ _ _)
      exact ⟨q2, l1.trans l2⟩
  | app f args =>
    dsimp only [encNode] at h
    cases hf : g.funs[f]? with
    | none => rw [hf] at h; cases h
    | some sig =>
      rw [hf] at h; obtain ⟨_, h'⟩ := ite_none_eq_some h
      cases args with
      | nil => exact qwf_push hq h' (tacticNodeOk_symRef _ _ _ _)
      | cons _ _ => exact qwf_pushApp hq (by simp) h'
  | tt | ff => cases h
  | not _ | neg _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_push1 rfl hq h
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ | bvconcat _ _ _ _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_push2 rfl hq h
  | intLit _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_pushLit hq h
  | mulLit _ _ =>
    rcases st with ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, _ | ⟨z', mls⟩, mi⟩
    · cases h
    · dsimp only [encNode] at h; rw [withNat_eq] at h
      obtain ⟨_, h⟩ := ite_none_eq_some h
      let st1 : EncState := ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi + 1⟩
      have hq1 : QWf (st1, []) :=
        ⟨⟨hq.inv.1, hq.inv.2, hq.inv.3, hq.inv.4, hq.inv.5, hq.inv.6, hq.inv.7, hq.inv.8,
          hq.inv.9, hq.inv.10⟩, hq.nodes, hq.fa, hq.pool, hq.tab⟩
      have l0 : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, z' :: mls, mi⟩ st1 :=
        ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, rfl⟩
      obtain ⟨q2, l2⟩ := qwf_push2 (σ := (st1, [])) rfl hq1 h
      exact ⟨q2, l0.trans l2⟩
  | bvLit _ _ =>
    obtain ⟨hsEq, h⟩ := ite_none_eq_some h
    exact qwf_pushBvLit hq (declOk_srt hnEq hbvEq hbvSrt hsEq) h
  | bvnot _ _ | bvneg _ _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_push1 rfl hq h
  | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _ | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _
  | bvudiv _ _ _ | bvurem _ _ _ | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _
  | bvshl _ _ _ | bvlshr _ _ _ | bvashr _ _ _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_push2 rfl hq h
  | bvult _ _ _ | bvule _ _ _ | bvslt _ _ _ | bvsle _ _ _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_push2 rfl hq h
  | ite _ _ _ _ =>
    obtain ⟨_, h⟩ := ite_none_eq_some h; exact qwf_pushPooled_ite hq rfl h

private theorem qwf_encNodes {g : Goal} :
    ∀ {L k n' : Nat} {ns : List Node} {st st' : EncState},
      QWf (st, []) → st.nU = g.nU → st.bvs = g.bvWidths → srtsBvOk g.bvWidths g.srts = true →
      encNodes g L st k ns = some (st', n') → QWf (st', []) ∧ st.Le st'
  | _, _, _, [], _, _, hq, _, _, _, he => by cases he; exact ⟨hq, .refl _⟩
  | _, _, _, nd :: _, st, _, hq, hnEq, hbvEq, hbvSrt, he => by
    dsimp only [encNodes] at he
    cases h1 : encNode g _ st _ nd with
    | none => rw [h1] at he; cases he
    | some st1 =>
      rw [h1] at he; dsimp only at he
      obtain ⟨q1, l1⟩ := qwf_encNode hq hnEq hbvEq hbvSrt h1
      obtain ⟨q2, l2⟩ := qwf_encNodes q1 (l1.nU.symm.trans hnEq) (l1.bvs.symm.trans hbvEq) hbvSrt he
      exact ⟨q2, l1.trans l2⟩

private theorem seg_getElem? {α : Type} {pool : Array α} :
    ∀ {off : Nat} {seg : List α}, Seg pool off seg →
      ∀ (t : Nat) (ht : t < seg.length), pool[off + t]? = some seg[t]
  | _, [], _, _, ht => absurd ht (by simp)
  | _, _ :: _, ⟨h1, _⟩, 0, _ => by simpa using h1
  | off, _ :: _, ⟨_, h2⟩, t + 1, ht => by
    have := seg_getElem? h2 t (by simpa using ht)
    rw [show off + (t + 1) = off + 1 + t by omega]; simpa using this

private theorem qwf_forallOver {σ : QSt} {xs : List Nat} {b : Nat} {st' : EncState} {a : Nat}
    (hq : QWf σ) (h : σ.1.forallOver xs b = some (st', a)) :
    QWf (st', a :: σ.2) ∧ σ.1.Le st' := by
  cases xs with
  | nil => cases h; exact ⟨qwf_cons hq _, .refl _⟩
  | cons y ys =>
    dsimp only [EncState.forallOver] at h
    obtain ⟨hall, h⟩ := ite_none_eq_some h
    obtain ⟨st₁, h₁, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨i1, l1, -, hnode, hseg, hsz, -⟩ := pushPooled_spec hq.inv h₁
    have hnn : σ.1.nNodes = σ.1.nodes.size := by rw [hq.inv.nNodes, ← EncState.size_nodes]
    have h32 : ((y :: ys ++ [b]).map UInt32.ofNat).length < 2 ^ 32 :=
      hseg.len_lt (by rw [EncState.size_pool, ← i1.nPool]; exact i1.poolB)
    have hp32 : σ.1.pool.size < 2 ^ 32 := by
      have := hq.inv.poolB; rw [hq.inv.nPool, ← EncState.size_pool] at this
      unfold sizeBound at this; omega
    have hn32 : σ.1.nodes.size < 2 ^ 31 := by
      have := hq.inv.nodesB; rw [hnn] at this; unfold sizeBound at this; exact this
    simp only [List.length_map] at h32
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    refine ⟨qwf_ext hq i1 l1 (poolSymInv_pushPooled hq.pool h₁) (List.mem_cons_of_mem _)
      fun j r _ hr => .inr ?_, l1⟩
    have : j = σ.1.nodes.size := by have := lt_of_getElem? hr; omega
    subst this; rw [hnode] at hr; cases hr
    refine ⟨⟨rfl, NodeOp.ofUInt16?_toUInt16 .forallOp⟩, ⟨?_, ?_, fun t ht => ?_⟩,
      by rw [hnn]; exact .head _⟩
    · show 2 ≤ (UInt32.ofNat (y :: ys ++ [b]).length).toNat; rw [toNat_ofNat32 h32]; simp
    · show (UInt32.ofNat σ.1.pool.size).toNat + (UInt32.ofNat (y :: ys ++ [b]).length).toNat ≤
        st₁.pool.size
      rw [toNat_ofNat32 h32, toNat_ofNat32 hp32]
      rcases hseg.bound with h0 | h0
      · simp at h0
      · simpa using h0
    · change t < (UInt32.ofNat (y :: ys ++ [b]).length).toNat at ht
      show ((st₁.pool[(UInt32.ofNat σ.1.pool.size).toNat + t]?).getD 0).toNat < σ.1.nodes.size
      rw [toNat_ofNat32 h32] at ht; rw [toNat_ofNat32 hp32]
      rw [seg_getElem? hseg t (by simpa using ht), Option.getD_some, List.getElem_map]
      have hmem := hall _ (List.getElem_mem ht); rw [hnn] at hmem
      rw [toNat_ofNat32 (by omega)]; exact hmem

private def EnvOk (st : EncState) (env : List (Nat × Srt)) : Prop :=
  ∀ p ∈ env, Srt.DeclOk st.nU st.bvs p.2

private theorem EnvOk.mono {st st' : EncState} {env : List (Nat × Srt)} (h : EnvOk st env)
    (hl : st.Le st') : EnvOk st' env := fun p hp => by
  rw [← hl.nU, ← hl.bvs]; exact h p hp

private theorem qwf_addVars : ∀ (ss : List Srt) (σ : QSt) (st' : EncState) (vs : List (Nat × Srt)),
    QWf σ → (∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s) → σ.1.addVars ss = some (st', vs) →
    QWf (st', σ.2) ∧ σ.1.Le st' ∧ vs.map (·.2) = ss
  | [], _, _, _, h, _, ha => by cases ha; exact ⟨h, .refl _, rfl⟩
  | s :: ss, σ, _, _, h, hd, ha => by
    dsimp only [EncState.addVars] at ha
    peel1 ha => st₁ h₁
    peel1 ha => st₂ h₂
    peel1 ha => ⟨st₃, vs₃⟩ h₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
    obtain ⟨q1, l1⟩ := qwf_addSym h (FnSig.declOk_of (by simp) (hd s List.mem_cons_self)) h₁
    obtain ⟨q2, l2⟩ := qwf_push (σ := (st₁, σ.2)) q1 h₂ (tacticNodeOk_symRef _ _ _ _)
    obtain ⟨q3, l3, hm⟩ := qwf_addVars ss (st₂, σ.2) st₃ vs₃ q2
      (fun t ht => by
        rw [← (l1.trans l2).nU, ← (l1.trans l2).bvs]; exact hd t (List.mem_cons_of_mem _ ht)) h₃
    exact ⟨q3, l1.trans (l2.trans l3), by simp [hm]⟩

private theorem qwf_addSkolems (funs : List FnSig) (all : Bool) (ss : List Srt) (b : QTerm)
    (ts : List Srt) (xs : List Nat) :
    ∀ (rs : List Srt) (i : Nat) (σ : QSt) (st' : EncState) (sks : List (Nat × Srt)), QWf σ →
      (∀ t ∈ ts, Srt.DeclOk σ.1.nU σ.1.bvs t) → (∀ s ∈ rs, Srt.DeclOk σ.1.nU σ.1.bvs s) →
      σ.1.addSkolems funs all ss b ts xs i rs = some (st', sks) →
      QWf (st', σ.2) ∧ σ.1.Le st' ∧ sks.map (·.2) = rs
  | [], _, _, _, _, h, _, _, ha => by cases ha; exact ⟨h, .refl _, rfl⟩
  | s :: rs, i, σ, _, _, h, ht, hd, ha => by
    dsimp only [EncState.addSkolems] at ha
    peel1 ha => st₁ h₁
    peel1 ha => st₂ h₂
    peel1 ha => ⟨st₃, sks₃⟩ h₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
    obtain ⟨q1, l1⟩ := qwf_addSym h (FnSig.declOk_of ht (hd s List.mem_cons_self)) h₁
    obtain ⟨q2, l2⟩ := qwf_pushSymApp (σ := (st₁, σ.2)) q1 h₂
    have l12 := l1.trans l2
    obtain ⟨q3, l3, hm⟩ := qwf_addSkolems funs all ss b ts xs rs (i + 1) (st₂, σ.2) st₃
      sks₃ q2 (fun t ht' => by rw [← l12.nU, ← l12.bvs]; exact ht t ht')
      (fun t ht' => by rw [← l12.nU, ← l12.bvs]; exact hd t (List.mem_cons_of_mem _ ht')) h₃
    exact ⟨q3, l12.trans l3, by simp [hm]⟩

private def QSpec (env : List (Nat × Srt)) (e : QSt → Option (QSt × Nat × Srt)) : Prop :=
  ∀ σ σ' a s, QWf σ → EnvOk σ.1 env → e σ = some (σ', a, s) → QWf σ' ∧ σ.1.Le σ'.1

private theorem qwf_encQBin {env : List (Nat × Srt)} {op : NodeOp} {sa s : Srt}
    {ea eb : QSt → Option (QSt × Nat × Srt)} (hop : isTacticBinaryOp op = true)
    (ha : QSpec env ea) (hb : QSpec env eb) : QSpec env fun σ => encQBin σ op sa s ea eb := by
  intro σ σ' x s' hq he h
  dsimp only [encQBin] at h
  peel1 h => ⟨σ₁, a', sa'⟩ h₁
  obtain ⟨_, h⟩ := ite_none_eq_some h
  obtain ⟨q1, l1⟩ := ha σ σ₁ a' sa' hq he h₁
  peel1 h => ⟨σ₂, b', sb'⟩ h₂
  obtain ⟨_, h⟩ := ite_none_eq_some h
  obtain ⟨q2, l2⟩ := hb σ₁ σ₂ b' sb' q1 (he.mono l1) h₂
  obtain ⟨st₃, h₃, he'⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ he'
  obtain ⟨q3, l3⟩ := qwf_push2 hop q2 h₃
  exact ⟨q3, l1.trans (l2.trans l3)⟩

private theorem qwf_encQA1 {all : Bool} {ss : List Srt} {xs : List (Nat × Srt)} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) {σ σ' : QSt} (hq : QWf σ)
    (hx : EnvOk σ.1 xs) (hss : ∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s)
    (he : encQA1 all ss xs h eb σ = some σ') : QWf σ' ∧ σ.1.Le σ'.1 := by
  dsimp only [encQA1] at he
  rcases h₁ : σ.1.addVars ss with _ | ⟨st₁, ys⟩
  · rw [h₁] at he; cases he
  rw [h₁] at he; dsimp only at he
  obtain ⟨q1, l1, hm⟩ := qwf_addVars ss σ st₁ ys hq hss h₁
  rcases h₂ : eb all (!all) (xs ++ ys) (st₁, σ.2) with _ | ⟨⟨st₂, as₂⟩, φ, sφ⟩
  · rw [h₂] at he; cases he
  rw [h₂] at he
  cases sφ <;> try (cases he; done)
  dsimp only at he
  have hxy : EnvOk st₁ (xs ++ ys) := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact hx.mono l1 p hp
    · have : p.2 ∈ ss := by rw [← hm]; exact List.mem_map_of_mem hp
      rw [← l1.nU, ← l1.bvs]; exact hss _ this
  obtain ⟨q2, l2⟩ := heb all (!all) (xs ++ ys) (st₁, σ.2) (st₂, as₂) φ .bool q1 hxy h₂
  rcases h₃ : (if all then (st₂.push2 .implies h φ .bool).map fun st => (st, st₂.nNodes)
      else (st₂.push1 .not φ .bool).bind fun st =>
        (st.push2 .or h st₂.nNodes .bool).map fun st' => (st', st.nNodes)) with _ | ⟨st₃, c₁⟩
  · rw [h₃] at he; cases he
  rw [h₃] at he; dsimp only at he
  obtain ⟨q3, l3⟩ : QWf (st₃, as₂) ∧ st₂.Le st₃ := by
    cases all with
    | true =>
      obtain ⟨st₃', h₃', he₃⟩ := Option.map_eq_some_iff.mp h₃
      obtain ⟨rfl, -⟩ := Prod.mk.inj he₃
      exact qwf_push2 (σ := (st₂, as₂)) rfl q2 h₃'
    | false =>
      obtain ⟨st₃a, h₃a, h₃b⟩ := Option.bind_eq_some_iff.mp h₃
      obtain ⟨st₃', h₃', he₃⟩ := Option.map_eq_some_iff.mp h₃b
      obtain ⟨rfl, -⟩ := Prod.mk.inj he₃
      obtain ⟨qa, la⟩ := qwf_push1 (σ := (st₂, as₂)) rfl q2 h₃a
      obtain ⟨qb, lb⟩ := qwf_push2 (σ := (st₃a, as₂)) rfl qa h₃'
      exact ⟨qb, la.trans lb⟩
  obtain ⟨⟨st₄, a₁⟩, h₄, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨q4, l4⟩ := qwf_forallOver (σ := (st₃, as₂)) q3 h₄
  exact ⟨q4, l1.trans (l2.trans (l3.trans l4))⟩

private theorem qwf_encQA2 {funs : List FnSig} {all : Bool} {ss : List Srt} {b : QTerm}
    {xs : List (Nat × Srt)} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) {σ σ' : QSt} (hq : QWf σ)
    (hx : EnvOk σ.1 xs) (hss : ∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s)
    (he : encQA2 funs all ss b xs h eb σ = some σ') : QWf σ' ∧ σ.1.Le σ'.1 := by
  dsimp only [encQA2] at he
  peel1 he => ⟨st₁, sks⟩ h₁
  obtain ⟨q1, l1, hm⟩ := qwf_addSkolems funs all ss b (xs.map (·.2)) (xs.map (·.1)) ss 0 σ
    st₁ sks hq (fun t ht => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact hx p hp) hss h₁
  peel1 he => ⟨⟨st₂, as₂⟩, φ, sφ⟩ h₂
  cases sφ <;> try (cases he; done)
  dsimp only at he
  have hxy : EnvOk st₁ (xs ++ sks) := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact hx.mono l1 p hp
    · have : p.2 ∈ ss := by rw [← hm]; exact List.mem_map_of_mem hp
      rw [← l1.nU, ← l1.bvs]; exact hss _ this
  obtain ⟨q2, l2⟩ := heb (!all) all (xs ++ sks) (st₁, σ.2) (st₂, as₂) φ .bool q1 hxy h₂
  rcases h₃ : (if all then st₂.push2 .implies φ h .bool else st₂.push2 .implies h φ .bool) with
    _ | st₃
  · rw [h₃] at he; cases he
  rw [h₃] at he; dsimp only at he
  obtain ⟨q3, l3⟩ : QWf (st₃, as₂) ∧ st₂.Le st₃ := by
    cases all <;> exact qwf_push2 (σ := (st₂, as₂)) rfl q2 h₃
  obtain ⟨⟨st₄, a₂⟩, h₄, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨q4, l4⟩ := qwf_forallOver (σ := (st₃, as₂)) q3 h₄
  exact ⟨q4, l1.trans (l2.trans (l3.trans l4))⟩

private theorem qwf_encQJob {funs : List FnSig} {all pos neg : Bool} {ss : List Srt} {b : QTerm}
    {xs : List (Nat × Srt)} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) {σ σ' : QSt} (hq : QWf σ)
    (hx : EnvOk σ.1 xs) (he : encQJob funs all pos neg ss b xs h eb σ = some σ') :
    QWf σ' ∧ σ.1.Le σ'.1 := by
  dsimp only [encQJob] at he
  obtain ⟨hc, he⟩ := cond_false_none_eq_some he
  rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hc
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  generalize (if all then pos else neg) = e₁ at he
  generalize (if all then neg else pos) = e₂ at he
  rcases h₁ : (if e₁ then encQA1 all ss xs h eb σ else some σ) with _ | σ₁
  · rw [h₁] at he; cases he
  rw [h₁] at he; dsimp only at he
  obtain ⟨q1, l1⟩ : QWf σ₁ ∧ σ.1.Le σ₁.1 := by
    cases e₁
    · cases h₁; exact ⟨hq, .refl _⟩
    · exact qwf_encQA1 heb hq hx hc.2 h₁
  cases e₂
  · cases he; exact ⟨q1, l1⟩
  · obtain ⟨q2, l2⟩ := qwf_encQA2 heb q1 (hx.mono l1)
      (fun s hs => by rw [← l1.nU, ← l1.bvs]; exact hc.2 s hs) he
    exact ⟨q2, l1.trans l2⟩

private theorem qwf_encQNest {funs : List FnSig} {pos neg all : Bool} {ss : List Srt} {b : QTerm}
    {env : List (Nat × Srt)}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)}
    (heb : ∀ pos neg env, QSpec env (eb pos neg env)) :
    QSpec env (encQNest funs pos neg env all ss b eb) := by
  intro σ σ' x s hq hv he
  dsimp only [encQNest] at he
  peel1 he => st₁ h₁
  peel1 he => st₂ h₂
  peel1 he => ⟨st₃, zs⟩ h₃
  peel1 he => st₄ h₄
  obtain ⟨σ'', h₅, he'⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ he'
  have hdecl : FnSig.DeclOk σ.1.nU σ.1.bvs ⟨env.map (·.2), .bool⟩ :=
    FnSig.declOk_of (fun t ht => by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht; exact hv p hp') (declOk_bool _ _)
  obtain ⟨q1, l1⟩ := qwf_addSym hq hdecl h₁
  obtain ⟨q2, l2⟩ := qwf_pushSymApp (σ := (st₁, σ.2)) q1 h₂
  have l12 := l1.trans l2
  obtain ⟨q3, l3, hzs⟩ := qwf_addVars (env.map (·.2)) (st₂, σ.2) st₃ zs q2
    (fun t ht => by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht
      rw [← l12.nU, ← l12.bvs]; exact hv p hp') h₃
  obtain ⟨q4, l4⟩ := qwf_pushSymApp (σ := (st₃, σ.2)) q3 h₄
  have hz : EnvOk st₄ zs := fun p hp' => by
    have : p.2 ∈ env.map (·.2) := by rw [← hzs]; exact List.mem_map_of_mem hp'
    obtain ⟨q, hq', heq⟩ := List.mem_map.mp this
    have l14 := l12.trans (l3.trans l4)
    rw [← heq, ← l14.nU, ← l14.bvs]; exact hv q hq'
  obtain ⟨q5, l5⟩ := qwf_encQJob (σ := (st₄, σ.2)) heb q4 hz h₅
  exact ⟨q5, l12.trans (l3.trans (l4.trans l5))⟩

mutual

private theorem qwf_encQ {g : Goal} {L n : Nat} :
    ∀ (t : QTerm) (pos neg : Bool) (env : List (Nat × Srt)),
      QSpec env (fun σ => encQ g L n pos neg env σ t)
  | .gnd _, _, _, _ => by
    intro σ σ' _ _ hq _ h
    obtain ⟨_, heq⟩ := ite_some_none_eq_some h
    obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ heq
    exact ⟨hq, .refl _⟩
  | .bvar i, _, _, env => by
    intro σ σ' _ _ hq _ h
    dsimp only [encQ] at h
    cases hi : env[i]? with
    | none => rw [hi] at h; cases h
    | some p => rw [hi] at h; cases h; exact ⟨hq, .refl _⟩
  | .app f args, pos, neg, env => by
    intro σ σ' _ _ hq hv h
    dsimp only [encQ] at h
    cases hf : g.funs[f]? with
    | none => rw [hf] at h; cases h
    | some sig =>
      rw [hf] at h; dsimp only at h
      peel1 h => ⟨σ₁, ids⟩ h₁
      obtain ⟨q1, l1⟩ :=
        qwf_encQArgs args (pos || neg) (pos || neg) env sig.args σ σ₁ ids hq hv h₁
      obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ he
      obtain ⟨q2, l2⟩ := qwf_pushSymApp q1 h₂
      exact ⟨q2, l1.trans l2⟩
  | .not a, pos, neg, env => by
    intro σ σ' _ _ hq hv h
    dsimp only [encQ] at h
    peel1 h => ⟨σ₁, a', s'⟩ h₁
    cases s' <;> try (cases h; done)
    dsimp only at h
    obtain ⟨q1, l1⟩ := qwf_encQ a neg pos env σ σ₁ a' .bool hq hv h₁
    obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ he
    obtain ⟨q2, l2⟩ := qwf_push1 rfl q1 h₂
    exact ⟨q2, l1.trans l2⟩
  | .neg a, pos, neg, env => by
    intro σ σ' _ _ hq hv h
    dsimp only [encQ] at h
    peel1 h => ⟨σ₁, a', s'⟩ h₁
    cases s' <;> try (cases h; done)
    dsimp only at h
    obtain ⟨q1, l1⟩ := qwf_encQ a pos neg env σ σ₁ a' .int hq hv h₁
    obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ he
    obtain ⟨q2, l2⟩ := qwf_push1 rfl q1 h₂
    exact ⟨q2, l1.trans l2⟩
  | .mulLit _ a, pos, neg, env => by
    intro σ σ' _ _ hq hv h
    dsimp only [encQ] at h
    peel1 h => ⟨σ₁, a', s'⟩ h₁
    cases s' <;> try (cases h; done)
    dsimp only at h
    obtain ⟨q1, l1⟩ := qwf_encQ a pos neg env σ σ₁ a' .int hq hv h₁
    peel1 h => st₂ h₂
    obtain ⟨q2, l2⟩ := qwf_pushLit q1 h₂
    obtain ⟨st₃, h₃, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, -, -⟩ := Prod.mk.injEq .. ▸ he
    obtain ⟨q3, l3⟩ := qwf_push2 (σ := (st₂, σ₁.2)) rfl q2 h₃
    exact ⟨q3, l1.trans (l2.trans l3)⟩
  | .and a b, pos, neg, env | .or a b, pos, neg, env
  | .add a b, pos, neg, env | .sub a b, pos, neg, env
  | .le a b, pos, neg, env | .lt a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a pos neg env) (qwf_encQ b pos neg env)
  | .imp a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a neg pos env) (qwf_encQ b pos neg env)
  | .iff a b, pos, neg, env | .eq _ a b, pos, neg, env =>
    qwf_encQBin rfl (qwf_encQ a (pos || neg) (pos || neg) env)
      (qwf_encQ b (pos || neg) (pos || neg) env)
  | .qall _ b, _, _, _ | .qex _ b, _, _, _ =>
    qwf_encQNest fun pos neg env => qwf_encQ b pos neg env
  termination_by structural t => t

private theorem qwf_encQArgs {g : Goal} {L n : Nat} :
    ∀ (as : QArgs) (pos neg : Bool) (env : List (Nat × Srt)) (ss : List Srt) (σ σ' : QSt)
      (ids : List Nat), QWf σ → EnvOk σ.1 env →
      encQArgs g L n pos neg env σ ss as = some (σ', ids) → QWf σ' ∧ σ.1.Le σ'.1
  | .nil, _, _, _, [], _, _, _, hq, _, h => by cases h; exact ⟨hq, .refl _⟩
  | .cons a as, pos, neg, env, _ :: ss, σ, _, _, hq, hv, h => by
    dsimp only [encQArgs] at h
    peel1 h => ⟨σ₁, a', sa⟩ h₁
    obtain ⟨_, h⟩ := ite_none_eq_some h
    peel1 h => ⟨σ₂, ids₂⟩ h₂
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨q1, l1⟩ := qwf_encQ a pos neg env σ σ₁ a' sa hq hv h₁
    obtain ⟨q2, l2⟩ := qwf_encQArgs as pos neg env ss σ₁ σ₂ ids₂ q1 (hv.mono l1) h₂
    exact ⟨q2, l1.trans l2⟩
  | .nil, _, _, _, _ :: _, _, _, _, _, _, h | .cons _ _, _, _, _, [], _, _, _, _, _, h => by cases h
  termination_by structural as => as

end

private theorem qwf_encQuants {g : Goal} {L n : Nat} :
    ∀ (qs : List QItem) (σ σ' : QSt), QWf σ → encQuants g L n σ qs = some σ' →
      QWf σ' ∧ σ.1.Le σ'.1
  | [], _, _, hq, h => by cases h; exact ⟨hq, .refl _⟩
  | q :: qs, σ, σ', hq, h => by
    dsimp only [encQuants] at h
    obtain ⟨_, h⟩ := ite_none_eq_some h
    peel1 h => σ₁ h₁
    obtain ⟨q1, l1⟩ := qwf_encQJob (fun pos neg env => qwf_encQ q.b pos neg env) hq
      (fun _ hp => absurd hp List.not_mem_nil) h₁
    obtain ⟨q2, l2⟩ := qwf_encQuants qs σ₁ σ' q1 h
    exact ⟨q2, l1.trans l2⟩

private theorem encode_qwf {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    ∃ (st : EncState) (qas : List Nat) (L : Nat), QWf (st, qas) ∧ st.nU = g.nU ∧
      st.bvs = g.bvWidths ∧
      p = mkSundanceProb (mkSorts st.nU st.bvs g.ds)
        (st.symsR.reverse.map (·.wireRec g.dts)).toArray
        st.nodes st.pool st.lits
        ((g.roots.map fun r => UInt32.ofNat (Goal.nid L r)) ++ qas.reverse.map UInt32.ofNat).toArray
        #[] (g.dts.map DtSpec.toWire).toArray := by
  unfold encode at h
  rcases hnodes : g.nodes with _ | ⟨n0, _ | ⟨n1, rest⟩⟩ <;> rw [hnodes] at h
  · cases h
  · cases n0 <;> cases h
  cases n0 <;> try (cases h; done)
  cases n1 <;> try (cases h; done)
  dsimp only at h
  cases hstart : EncState.start g.nU g.funs (mulLits rest) g.bvWidths with
  | none => rw [hstart] at h; cases h
  | some st0 =>
    rw [hstart] at h; dsimp only at h
    cases hF : encNodes g (st0.nNodes - 2) st0 2 rest with
    | none => rw [hF] at h; cases h
    | some fnPair =>
      rw [hF] at h; rcases fnPair with ⟨F, n⟩; dsimp only at h
      cases hQ : encQuants g (st0.nNodes - 2) n (F, []) (quantNodes 2 rest) with
      | none => rw [hQ] at h; cases h
      | some fqPair =>
        rw [hQ] at h; rcases fqPair with ⟨st, qas⟩; dsimp only at h
        obtain ⟨hok, rfl⟩ := ite_some_none_eq_some h
        rw [Bool.and_eq_true, Bool.and_eq_true] at hok
        obtain ⟨⟨hok, _⟩, -⟩ := hok
        simp only [Goal.finalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
        obtain ⟨⟨⟨⟨_, hbvW⟩, hbvSrt⟩, hbvFun⟩, hsz⟩ := hok
        have ht : BvTabOk g.nU g.bvWidths := ⟨hsz, hbvW⟩
        let initSt : EncState :=
          ⟨[], 0, initNodes.reverse, 2, [], 0, [], 0, g.nU, g.bvWidths, mulLits rest, 2⟩
        have hinitQ : QWf (initSt, []) :=
          ⟨⟨fun _ _ he => by simp [initSt, EncState.syms] at he,
              by simp [initSt, EncState.nodes], rfl, rfl, rfl, rfl,
              by simp [initSt, sizeBound], by simp [initSt, sizeBound],
              by simp [initSt, sizeBound], by simp [initSt, sizeBound]⟩,
            fun j r hj => .inl (by
              have hm := List.mem_of_getElem? (Array.getElem?_toList ▸ hj)
              simp only [initSt, EncState.nodes, initNodes, List.toList_toArray,
                List.reverse_reverse, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> exact tacticNodeOk_inline0 _ .bool),
            fun j r hj hfa => (by
              have hm := List.mem_of_getElem? (Array.getElem?_toList ▸ hj)
              simp only [initSt, EncState.nodes, initNodes, List.toList_toArray,
                List.reverse_reverse, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;>
                exact ((tacticNodeOk_inline0 _ .bool).not_forall hfa).elim),
            ⟨rfl, by simp [initSt]⟩, ht⟩
        obtain ⟨hq0, l0⟩ : QWf (st0, []) ∧ initSt.Le st0 := by
          dsimp only [EncState.start] at hstart
          cases h1 : initSt.addFuns 0 g.funs with
          | none => rw [h1] at hstart; cases hstart
          | some st1 =>
            rw [h1] at hstart
            obtain ⟨qa, la⟩ := qwf_addFuns hinitQ
              (fun sig hs => ⟨g.need_fun hs, hbvFun sig hs⟩) h1
            obtain ⟨qb, lb⟩ := qwf_addLits qa hstart
            exact ⟨qb, la.trans lb⟩
        obtain ⟨hqF, lF⟩ := qwf_encNodes hq0 l0.nU.symm l0.bvs.symm hbvSrt hF
        obtain ⟨hq, lQ⟩ := qwf_encQuants _ (F, []) (st, qas) hqF hQ
        have lAll := l0.trans (lF.trans lQ)
        exact ⟨st, qas, _, hq, lAll.nU.symm, lAll.bvs.symm, rfl⟩

/-- Every problem returned by `encode g` satisfies `TacticProbWf g.nU g.bvWidths`. -/
public theorem encode_tacticWf {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    TacticProbWf g.nU g.bvWidths g.ds p := by
  obtain ⟨st, qas, L, hq, hnU, hbvs, rfl⟩ := encode_qwf h
  have hn32 : st.nodes.size < 2 ^ 32 := by
    have h1 : st.nNodes < sizeBound := hq.inv.nodesB
    have h2 : st.nNodes = st.nodesR.length := hq.inv.nNodes
    rw [EncState.size_nodes]; unfold sizeBound at h1; omega
  refine ⟨by rw [← hnU, ← hbvs]; exact hq.tab, by simp [mkSundanceProb, hnU, hbvs], ?_, ?_⟩
  · intro r hr
    simp only [mkSundanceProb] at hr
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    exact hq.nodes j r (Array.getElem?_toList ▸ hj)
  · intro j r hj har hop
    simp only [mkSundanceProb] at hj ⊢
    obtain ⟨⟨h1, h2, h3⟩, hmem⟩ := hq.fa j r hj ⟨har, hop⟩
    have hjlt : j < 2 ^ 32 := by have := lt_of_getElem? hj; omega
    refine ⟨h1, h2, h3, UInt32.ofNat j, ?_, UInt32.toNat_ofNat_of_lt' hjlt⟩
    simp only [List.mem_append, List.mem_map, List.mem_reverse]
    exact .inr ⟨j, hmem, rfl⟩

public theorem encode_syms_argSorts_lt {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    ∀ sr ∈ p.syms.toList, ∀ j < sr.arity.toNat,
      ((p.pool[sr.argPoolOff.toNat + j]?).getD 0).toNat < g.nU + 3 + g.bvWidths.length := by
  obtain ⟨st, qas, L, hq, hnU, hbvs, rfl⟩ := encode_qwf h
  intro sr hsr j hj
  simp only [mkSundanceProb, List.toList_toArray, List.mem_map, List.mem_reverse] at hsr
  obtain ⟨e, he, rfl⟩ := hsr
  simpa [mkSundanceProb, hnU, hbvs, SymEntry.wireRec] using (hq.pool.2 e he).2 j hj

public theorem sigExt_eq_probToSig {nU : Nat} {bvs ds : List Nat} {p q : SundanceProb}
    (hwf : TacticProbWf nU bvs ds p) (hf : ProbExtendsFacts p q)
    (hargLt : ∀ sr ∈ p.syms.toList, ∀ j < sr.arity.toNat,
      ((p.pool[sr.argPoolOff.toNat + j]?).getD 0).toNat < nU + 3 + bvs.length) :
    q.toProb.sigExt = probToSig p := by
  obtain ⟨xp, hxp⟩ := hf.pool
  have hresEq : q.toProb.resolvedSortsExt =
      resolveSortsTotalMode .fullDtQuant (mkSorts nU bvs ds).toList #[] := by
    simp [Prob.resolvedSortsExt, SundanceProb.toProb, hf.sorts, hwf.sorts]
  unfold Prob.sigExt probToSig dagToSig probToDag; dsimp only
  rw [hresEq, maxUsortBound_mkSorts hwf.tab, maxDtBound_mkSorts hwf.tab, hwf.sorts]
  congr 1
  simp only [SundanceProb.toProb, hf.syms]
  refine List.map_congr_left fun sr hsr => ?_
  unfold Prob.symFunSigExt decodeSymFunSig; dsimp only
  simp only [Prob.resolvedSortsExt, hf.sorts, hwf.sorts]
  have hso := hf.symsOk sr hsr
  congr 1
  · rw [resolveSortList_eq_map_range hwf.tab (pool := p.pool) hso (hargLt sr hsr)]
    dsimp only
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < sr.arity.toNat := List.mem_range.mp hj
    rw [hxp, Array.getElem?_append_left (by omega)]
  · rw [resolvedSortsExt_mkSorts_getElem? hwf.tab]

#assert_std3 encode_tacticWf

end LeanQbe.T.Examples.Sundance.Tactic
