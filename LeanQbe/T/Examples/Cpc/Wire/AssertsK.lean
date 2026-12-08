/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Cpc.Wire.KModel
import Init.Omega

/-!
# Kernel-Fast `assertsK`, `lemmasK`, `assertsK_iff`, & `cpc_refute` Bridge (`Cpc.Wire.AssertsK`)

Implements Ruling 2's top-level kernel-fast problem denotations (`Wire.assertsK`, `Wire.lemmasK`),
soundness theorem (`Wire.assertsK_iff`), and `cpcPost` / `cpc_refute` tactic refutation bridge
(`<= std3`, `0` sorry, `0` `Stage1` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-! ## 1. `assertsK`, `lemmasK`, and `emptyRom` Definitions -/

/-- Extract a Lean-shaped `Prop` from an `evalNodesK` slot (`False` if missing or non-`Bool`). -/
def entryHoldsK (M : KModel) {prob : Nat} :
    Option (Σ s : Nat, ValK M prob s) → Prop
  | some ⟨sid, v⟩ => valAsProp (M.sorts.get sid) v
  | none => False

/-- Right-to-left conjunction step over 32-bit `TermId` words: produces `P₀` for a single formula
and right-associated `P₀ ∧ P₁ ∧ ... ∧ P_{k-1}` (with zero trailing `∧ True`) for `k ≥ 2`. -/
noncomputable def conjStepK (M : KModel) {prob : Nat}
    (vals : BinTrie (Option (Σ s : Nat, ValK M prob s)))
    (_idx word : Nat) (acc : Option Prop) : Option Prop :=
  let P := entryHoldsK M (vals.getK none word)
  Option.rec (some P) (fun tail => some (P ∧ tail)) acc

/-- Ruling 2 `Wire.assertsK`: Lean-shaped conjunction of all `PROB.ASSERT` formulas in `prob`. -/
noncomputable def assertsK (M : KModel) (prob : Nat) : Prop :=
  let hdr := probHdrBitsK prob
  let nAsserts := hdrWordK hdr 7
  condK (Nat.beq nAsserts 0) True
    (let vals := evalNodesK M prob
     let assertStream := Nat.shiftRight prob (Nat.mul 8 (assertOffBytesOfHdrK hdr))
     Option.rec True (fun P => P)
       (dacFoldRightK (conjStepK M vals) 32 4294967295 nAsserts assertStream none))

/-- Ruling 2 `Wire.lemmasK`: Lean-shaped conjunction of all `PROB.LEMMA` formulas in `prob`
(reduces in `O(1)` to `True` whenever `n_lemmas = 0` without re-evaluating `evalNodesK`). -/
noncomputable def lemmasK (M : KModel) (prob : Nat) : Prop :=
  let hdr := probHdrBitsK prob
  let nLemmas := hdrWordK hdr 8
  condK (Nat.beq nLemmas 0) True
    (let vals := evalNodesK M prob
     let lemmaStream := Nat.shiftRight prob (Nat.mul 8 (lemmaOffBytesOfHdrK hdr))
     Option.rec True (fun P => P)
       (dacFoldRightK (conjStepK M vals) 32 4294967295 nLemmas lemmaStream none))

/-- Canonical empty ROM (`SizedBytes.ofList []`) for zero-ROM / Phase-1 problems. -/
def emptyRom : SizedBytes := SizedBytes.ofList []

/-- Partition predicate (`false` for `0x00..0x4F`, `true` for `0x50..`) for `evalPureOpK` proofs. -/
private def isHiNodeOp : NodeOp → Bool
  | .symRef | .symApp | .boolTrue | .boolFalse | .intPos | .intNeg | .bvLit | .strLit
  | .not | .and | .or | .xor | .implies | .eq | .distinct | .ite
  | .intNegOp | .intAbs | .intAdd | .intSub | .intMul | .intDiv | .intMod
  | .intDivTotal | .intModTotal | .intLe | .intLt | .intGe | .intGt | .intPow2 | .intLog2
  | .intIsPow2 | .toReal | .toInt | .isInt | .realNegOp | .realAbs | .realAdd | .realSub | .realMul
  | .realDiv | .realDivTotal | .realLe | .realLt | .realGe | .realGt | .realLit
  | .bvnot | .bvneg | .bvnego | .bvand | .bvor | .bvxor | .bvnand | .bvnor | .bvxnor
  | .bvadd | .bvsub | .bvmul | .bvudiv | .bvurem | .bvsdiv | .bvsrem => false
  | _ => true

/-- Bounded range checker for `NodeOp.ofUInt16?` round-trip verification (`<= std3`). -/
private def checkNodeOpRange (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => let c := UInt16.ofNat (base + k)
    (match NodeOp.ofUInt16? c with | none => true | some op => op.toUInt16 == c) &&
      checkNodeOpRange base k

end
end LeanQbe.T.Examples.Cpc.Wire

namespace LeanQbe.T.Examples.Cpc
open LeanQbe.T.Native
@[expose] public section
export LeanQbe.T.Native (SizedBytes)

/-- Ruling 2 `cpcPost` C0 contract (`canon3BufNoOutAbi workLen`): returns `0` or `1`, and `1`
certifies that `ins[0] = PROB ‖ ROM` splits into a `Wf` problem `p` and `rom` whose `Unsat` follows
from `romSound rom`. -/
def cpcPost (romSound : List UInt8 → Prop) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → ∃ (_ : 0 < ins.size) (p : Wire.Prob) (rom : List UInt8),
      Wire.splitIn0 ins[0] = some (p, rom) ∧ p.Wf ∧ (romSound rom → p.Unsat))

end
end LeanQbe.T.Examples.Cpc

/-! ## 2. Supporting Trie, `fitsK`, Operator, and DAG Evaluation Lemmas (`<= std3`) -/

namespace LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.SmtLib2
public section

/-! ### `buildU32TrieK`, `buildU64TrieK`, and Boolean Fold Specifications -/

private theorem ite_none_eq_some {P : Prop} [Decidable P] {α : Type} {x : Option α} {y : α}
    (h : (if P then none else x) = some y) : ¬ P ∧ x = some y := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩
private theorem ite_some_eq_some {P : Prop} [Decidable P] {α : Type} {a y : α}
    (h : (if P then some a else none) = some y) : P ∧ a = y := by
  by_cases hP : P <;> simp [hP] at h; exact ⟨hP, h⟩

private theorem seqFold_chunk_get {α : Type} (enc : α → List UInt8) (toN : α → Nat)
    (elemBytes : Nat) (hLen : ∀ x, (enc x).length = elemBytes)
    (hVal : ∀ x, littleEndian (enc x) = toN x) :
    ∀ (xs : List α) (tail : List UInt8) (idx : Nat) (tbl : BinTrie Nat),
      idx + xs.length < 2 ^ 32 →
      ∀ k : Nat,
        (seqFoldK (fun i word t => BinTrie.setK 0 word i t) (8 * elemBytes)
          (2 ^ (8 * elemBytes) - 1) xs.length idx
          (encodeBytes (encodeChunks enc xs ++ tail)) tbl).getK 0 k =
          match if idx ≤ k then xs[k - idx]? else none with
          | some x => toN x
          | none => tbl.getK 0 k := by
  intro xs
  induction xs with
  | nil =>
    intro tail idx tbl _ k
    dsimp only [List.length_nil]; rw [seqFoldK_zero]
    by_cases hle : idx ≤ k <;> simp [hle]
  | cons x xs ih =>
    intro tail idx tbl hbound k
    have hhead : encodeChunks enc (x :: xs) ++ tail =
        enc x ++ (encodeChunks enc xs ++ tail) := by
      rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc]
    dsimp only [List.length_cons]
    rw [seqFoldK_succ, hhead]
    have hsh : Nat.shiftRight (encodeBytes (enc x ++ (encodeChunks enc xs ++ tail)))
        (8 * elemBytes) = encodeBytes (encodeChunks enc xs ++ tail) := by
      simpa [hLen x] using shiftRight_encodeBytes_append (enc x) (encodeChunks enc xs ++ tail)
    have hland : Nat.land (encodeBytes (enc x ++ (encodeChunks enc xs ++ tail)))
        (2 ^ (8 * elemBytes) - 1) = toN x := by
      simpa [hLen x, hVal x] using land_encodeBytes_append (enc x) (encodeChunks enc xs ++ tail)
    rw [hsh, hland]
    have hidxLt : idx < 2 ^ 32 := by simp at hbound; omega
    rw [ih tail (idx + 1) (BinTrie.setK 0 (toN x) idx tbl) (by simp at hbound; omega) k,
        BinTrie.getK_setK 0 (toN x) hidxLt k tbl]
    by_cases hk1 : idx + 1 ≤ k
    · have hk0 : idx ≤ k := by omega
      have hne : k ≠ idx := by omega
      simp [hk1, hk0, hne, show k - idx = (k - (idx + 1)) + 1 by omega]
    · by_cases hkeq : k = idx
      · subst hkeq; simp [hk1]
      · simp [hk1, hkeq, show ¬ (idx ≤ k) by omega]

theorem buildU32TrieK_get (ws : Array UInt32) (tail : List UInt8)
    (hbound : ws.size < 2 ^ 32) {i : Nat} (hi : i < ws.size) :
    (buildU32TrieK ws.size
      (encodeBytes (encodeAlignedChunks 4 u32ToBytesLE ws.toList ++ tail))).getK 0 i =
      (ws[i]).toNat := by
  unfold buildU32TrieK encodeAlignedChunks
  rw [List.append_assoc, dacFoldK_eq_seqFoldK _ 32 4294967295 rfl (by decide) rfl (by omega)]
  have hsz : ws.size = ws.toList.length := by simp
  simpa [← hsz, Nat.zero_le, Array.getElem?_eq_getElem hi] using
    seqFold_chunk_get u32ToBytesLE UInt32.toNat 4 (fun _ => u32ToBytesLE_length _)
      littleEndian_u32ToBytesLE ws.toList (zeroPadBytes (ws.toList.length * 4) ++ tail) 0 .empty
      (by simpa [← hsz] using hbound) i

theorem buildU64TrieK_get (ls : Array UInt64) (tail : List UInt8)
    (hbound : ls.size < 2 ^ 32) {i : Nat} (hi : i < ls.size) :
    (buildU64TrieK ls.size
      (encodeBytes (encodeAlignedChunks 8 u64ToBytesLE ls.toList ++ tail))).getK 0 i =
      (ls[i]).toNat := by
  unfold buildU64TrieK encodeAlignedChunks
  rw [List.append_assoc,
      dacFoldK_eq_seqFoldK _ 64 18446744073709551615 rfl (by decide) rfl (by omega)]
  have hsz : ls.size = ls.toList.length := by simp
  simpa [← hsz, Nat.zero_le, Array.getElem?_eq_getElem hi] using
    seqFold_chunk_get u64ToBytesLE UInt64.toNat 8 (fun _ => u64ToBytesLE_length _)
      littleEndian_u64ToBytesLE ls.toList (zeroPadBytes (ls.toList.length * 8) ++ tail) 0 .empty
      (by simpa [← hsz] using hbound) i

private theorem seqFold_false_absorbing {step : Nat → Nat → Bool → Bool}
    (hfalse : ∀ idx r, step idx r false = false) (elemBits baseMask n idx s : Nat) :
    seqFoldK step elemBits baseMask n idx s false = false := by
  induction n generalizing idx s with
  | zero => rfl
  | succ n ih => rw [seqFoldK_succ, hfalse, ih]

private theorem seqFold_bool_true_iff {step : Nat → Nat → Bool → Bool}
    (hfalse : ∀ idx r, step idx r false = false) (elemBits : Nat) :
    ∀ (n idx s : Nat),
      seqFoldK step elemBits (2 ^ elemBits - 1) n idx s true = true ↔
        ∀ j < n,
          step (idx + j)
            (Nat.land (Nat.shiftRight s (elemBits * j)) (2 ^ elemBits - 1)) true = true := by
  intro n; induction n with
  | zero => intro idx s; rw [seqFoldK_zero]; simp
  | succ n ih =>
    intro idx s; rw [seqFoldK_succ]
    cases h0 : step idx (Nat.land s (2 ^ elemBits - 1)) true with
    | false =>
      rw [seqFold_false_absorbing hfalse]; simp only [Bool.false_eq_true, false_iff]; intro hall
      have hfirst := hall 0 (Nat.zero_lt_succ n)
      dsimp only [Nat.add_zero, Nat.mul_zero, Nat.shiftRight] at hfirst; rw [h0] at hfirst
      cases hfirst
    | true =>
      have hsh (j' : Nat) : Nat.shiftRight (Nat.shiftRight s elemBits) (elemBits * j') =
          Nat.shiftRight s (elemBits * (j' + 1)) := by
        rw [shiftRight_add_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [ih (idx + 1) (Nat.shiftRight s elemBits)]
      refine ⟨fun hrest j hj => ?_, fun hall j' hj' => ?_⟩
      · cases j with
        | zero => dsimp only [Nat.add_zero, Nat.mul_zero, Nat.shiftRight]; exact h0
        | succ j' =>
          have h1 := hrest j' (Nat.lt_of_succ_lt_succ hj)
          rwa [show idx + 1 + j' = idx + (j' + 1) by omega, hsh j'] at h1
      · have h1 := hall (j' + 1) (Nat.succ_lt_succ hj')
        rwa [show idx + 1 + j' = idx + (j' + 1) by omega, hsh j']

/-! ### `validateProbTables?` Decomposition (`Prob.Wf`) -/

private theorem resolveSortTable?_eq_total :
    ∀ (rs : List SortRec) (acc out : Array SmtSort),
      resolveSortTable? rs acc = some out → resolveSortsTotal rs acc = out := by
  intro rs; induction rs with
  | nil => intro acc out h; simp only [resolveSortTable?, Option.some.injEq] at h; exact h
  | cons r rs ih =>
    intro acc out h; simp only [resolveSortTable?] at h
    cases hr : resolveSortRec? acc r with
    | none => simp [hr] at h
    | some s =>
      simp only [hr] at h; simp only [resolveSortsTotal, resolveSortRecTotal, hr, Option.getD_some]
      exact ih (acc.push s) out h

private theorem resolvePoolSorts?_spec (pool : Array UInt32) (sorts : Array SmtSort) :
    ∀ (cnt off : Nat) (out : List SmtSort), resolvePoolSorts? pool sorts off cnt = some out →
      (∀ j, j < cnt → ((pool[off + j]?).getD 0).toNat < sorts.size) ∧
      out = (List.range cnt).map
        (fun j => (sorts[((pool[off + j]?).getD 0).toNat]?).getD .bool) := by
  intro cnt; induction cnt with
  | zero =>
    intro off out h; simp [resolvePoolSorts?] at h; subst h; exact ⟨fun _ hj => by omega, rfl⟩
  | succ c ih =>
    intro off out h; unfold resolvePoolSorts? at h
    by_cases hp1 : off < pool.size
    · simp only [hp1, ↓reduceDIte] at h
      by_cases hp2 : (pool[off]'hp1).toNat < sorts.size
      · simp only [hp2, ↓reduceDIte] at h
        cases hp3 : resolvePoolSorts? pool sorts (off + 1) c with
        | none => rw [hp3] at h; simp at h
        | some rest =>
          rw [hp3] at h; simp only [Option.some.injEq] at h; subst h
          rcases ih (off + 1) rest hp3 with ⟨hall, hmap⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · cases j with
            | zero => simpa [Array.getElem?_eq_getElem hp1] using hp2
            | succ j' =>
              simpa [show off + 1 + j' = off + (j' + 1) by omega] using
                hall j' (Nat.lt_of_succ_lt_succ hj)
          · rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map, hmap]
            simp only [Array.getElem?_eq_getElem hp1, Option.getD_some,
              Array.getElem?_eq_getElem hp2]
            congr 1; apply List.map_congr_left; intro j _; dsimp [Function.comp]
            rw [show off + 1 + j = off + (j + 1) by omega]
      · simp [hp2] at h
    · simp [hp1] at h

private theorem resolveSymTable?_spec (p : Prob) (symsOut : Array (SymKind × FunSig)) :
    ∀ (rs : List SymRec) (acc : Array (SymKind × FunSig)),
      resolveSymTable? p.pool p.resolvedSorts rs acc = some symsOut →
      ArrayPrefix acc symsOut ∧ symsOut.size = acc.size + rs.length ∧
      ∀ idx (h : idx < rs.length), let r := rs[idx]
        r.self.toNat = acc.size + idx ∧ SymRec.arityValid r.arity = true ∧
        r.retSort.toNat < p.resolvedSorts.size ∧ r.argPoolOff.toNat + r.arity.toNat ≤ p.pool.size ∧
        (∀ j, j < r.arity.toNat →
          ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat < p.resolvedSorts.size) ∧
        symsOut[acc.size + idx]? = some (r.kind, p.symFunSig r) := by
  intro rs; induction rs with
  | nil =>
    intro acc h; simp [resolveSymTable?] at h; subst h
    exact ⟨arrayPrefix_refl _, by simp, fun _ hk => by simp at hk⟩
  | cons r rs ih =>
    intro acc h; simp [resolveSymTable?] at h
    cases hr : resolveSymRec? p.pool p.resolvedSorts acc r with
    | none => simp [hr] at h
    | some e =>
      rw [hr] at h
      have heSpec : r.self.toNat = acc.size ∧ SymRec.arityValid r.arity = true ∧
          r.retSort.toNat < p.resolvedSorts.size ∧
          r.argPoolOff.toNat + r.arity.toNat ≤ p.pool.size ∧
          (∀ j, j < r.arity.toNat →
            ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat < p.resolvedSorts.size) ∧
          e = (r.kind, p.symFunSig r) := by
        unfold resolveSymRec? at hr
        rcases ite_none_eq_some hr with ⟨c1, hr1⟩; rcases ite_none_eq_some hr1 with ⟨_, hr2⟩
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
          Bool.not_eq_false] at c1
        by_cases hretB : r.retSort.toNat < p.resolvedSorts.size
        · simp only [hretB, ↓reduceDIte] at hr2
          by_cases hpoolB : r.argPoolOff.toNat + r.arity.toNat ≤ p.pool.size
          · simp only [hpoolB, ↓reduceIte] at hr2
            cases hps :
                resolvePoolSorts? p.pool p.resolvedSorts r.argPoolOff.toNat r.arity.toNat with
            | none => rw [hps] at hr2; simp at hr2
            | some argS =>
              rw [hps] at hr2; simp only [Option.some.injEq] at hr2
              rcases resolvePoolSorts?_spec p.pool p.resolvedSorts _ _ _ hps with ⟨hallS, hargEq⟩
              refine ⟨Classical.not_not.mp c1.1, c1.2, hretB, hpoolB, hallS, ?_⟩
              rw [← hr2, hargEq]; simp [Prob.symFunSig, Array.getElem?_eq_getElem hretB]
          · simp [hpoolB] at hr2
        · simp [hretB] at hr2
      rcases ih (acc.push e) h with ⟨hpfx', hsz', hstep⟩
      have hpfx : ArrayPrefix acc symsOut := arrayPrefix_trans (arrayPrefix_push acc e) hpfx'
      refine ⟨hpfx, by simp only [Array.size_push, List.length_cons] at hsz' ⊢; omega, ?_⟩
      intro idx hidx; cases idx with
      | zero =>
        rcases heSpec with ⟨h1, h2, h3, h4, h5, heEq⟩
        simp only [Nat.add_zero, List.getElem_cons_zero]
        exact ⟨h1, h2, h3, h4, h5, by simpa [heEq] using hpfx'.2 acc.size (by simp)⟩
      | succ idx' =>
        have hsub := hstep idx' (Nat.lt_of_succ_lt_succ hidx)
        simp only [Array.size_push, List.getElem_cons_succ] at hsub ⊢
        rwa [show acc.size + 1 + idx' = acc.size + (idx' + 1) by omega] at hsub

private theorem validateProbTables?_of_wf {p : Prob} (hwf : p.Wf) :
    ∃ (symsV : Array (SymKind × FunSig)) (nodesV : Array ValidNodeInfo),
      p.WellFramed ∧ p.header.nDt = 0 ∧
      resolveSortTable? p.sorts.toList #[] = some p.resolvedSorts ∧
      p.resolvedSorts.size = p.sorts.size ∧
      resolveSymTable? p.pool p.resolvedSorts p.syms.toList #[] = some symsV ∧
      symsV.size = p.syms.size ∧
      (∀ idx (h : idx < p.syms.size), let r := p.syms[idx]
        r.self.toNat = idx ∧ SymRec.arityValid r.arity = true ∧ r.retSort.toNat < p.sorts.size ∧
        r.argPoolOff.toNat + r.arity.toNat ≤ p.pool.size ∧
        (∀ j, j < r.arity.toNat → ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat < p.sorts.size) ∧
        symsV[idx]? = some (r.kind, p.symFunSig r)) ∧
      validateNodeTable? p.pool p.lits p.resolvedSorts symsV p.nodes.toList #[] = some nodesV ∧
      allBoolNodeIdsB nodesV p.asserts.toList = true ∧
      allBoolNodeIdsB nodesV p.lemmas.toList = true := by
  unfold Prob.Wf Prob.checkWf at hwf
  cases hv : validateProbTables? p with
  | none => simp [hv] at hwf
  | some triple =>
    rcases triple with ⟨sorts, syms, nodes⟩; unfold validateProbTables? at hv
    rcases ite_none_eq_some hv with ⟨hbad, hv⟩; dsimp only [bind, Option.bind] at hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
      Bool.not_eq_false] at hbad
    have hnDt : p.header.nDt = 0 := Classical.not_not.mp hbad.2
    cases hs : resolveSortTable? p.sorts.toList #[] with
    | none => rw [hs] at hv; simp at hv
    | some sorts' =>
      have hs0 := hs; rw [hs] at hv; dsimp only at hv
      obtain rfl : sorts' = p.resolvedSorts := (resolveSortTable?_eq_total _ _ _ hs0).symm
      have hresSz : p.resolvedSorts.size = p.sorts.size := by
        simpa [Prob.resolvedSorts] using (resolveSortsTotal_step p.sorts.toList #[]).2
      cases hsym : resolveSymTable? p.pool p.resolvedSorts p.syms.toList #[] with
      | none => rw [hsym] at hv; simp at hv
      | some syms' =>
        have hsym0 := hsym; rw [hsym] at hv; dsimp only at hv
        cases hnod : validateNodeTable? p.pool p.lits p.resolvedSorts syms' p.nodes.toList #[] with
        | none => rw [hnod] at hv; simp at hv
        | some nodes' =>
          have hnod0 := hnod; rw [hnod] at hv; dsimp only at hv
          rcases ite_some_eq_some hv with ⟨hb, hv⟩
          rcases Prod.mk.inj hv with ⟨_, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true] at hb
          rcases resolveSymTable?_spec p syms' p.syms.toList #[] hsym0 with ⟨_, hsymSz, hsymEach⟩
          simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hsymSz hsymEach
          refine ⟨syms', nodes', hbad.1, hnDt, rfl, hresSz, rfl, hsymSz, ?_, hnod0, hb.1, hb.2⟩
          intro idx hidx; have h1 := hsymEach idx hidx
          simp only [Array.getElem_toList, hresSz] at h1; exact h1

/-! ### `fitsK` Soundness & Completeness -/

private theorem checkSortRecFitK_eq_iff (M : KModel) (idx : Nat) (r : SortRec) :
    checkSortRecFitK M idx (littleEndian r.toBytesLE) true = true ↔
      r.self.toNat = idx ∧
      match r.kind with
      | .bool => r.a = 0 ∧ r.b = 0 ∧ M.sorts.get idx = .bool
      | .int  => r.a = 0 ∧ r.b = 0 ∧ M.sorts.get idx = .int
      | .real => r.a = 0 ∧ r.b = 0 ∧ M.sorts.get idx = .real
      | .bv   => 1 ≤ r.a.toNat ∧ r.a.toNat < maxBvWidth ∧ r.b = 0 ∧
                   M.sorts.get idx = .bv r.a.toNat
      | .array => r.a.toNat < idx ∧ r.b.toNat < idx ∧
                    M.sorts.get idx = .array (M.sorts.get r.a.toNat) (M.sorts.get r.b.toNat)
      | .usort => r.b = 0 ∧ M.sorts.get idx = .usort r.a.toNat
      | .seq   => r.a.toNat < idx ∧ r.b = 0 ∧ M.sorts.get idx = .seq (M.sorts.get r.a.toNat)
      | .char  => r.a = 0 ∧ r.b = 0 ∧ M.sorts.get idx = .char
      | .reglan | .dt => False := by
  rcases rawRecord_fields_of_littleEndian r.toRaw with ⟨hw0, hw1, hw2, hw3⟩
  unfold SortRec.toBytesLE checkSortRecFitK
  rw [condK_true, hw0, hw1, hw2, hw3]; dsimp only [SortRec.toRaw]
  have u32Zero (x : UInt32) : x.toNat = 0 ↔ x = 0 :=
    ⟨fun h => UInt32.toNat_inj.mp h, fun h => by subst h; rfl⟩
  cases r.kind
  case bool | int | real | char =>
    change andK (Nat.beq r.self.toNat idx) (andK (andK (Nat.beq r.a.toNat 0) (Nat.beq r.b.toNat 0))
      (smtSortBeq (M.sorts.get idx) _)) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff, u32Zero]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩
  case bv =>
    change andK (Nat.beq r.self.toNat idx)
      (andK (andK (natLeK 1 r.a.toNat) (natLtK r.a.toNat 268435456))
        (andK (Nat.beq r.b.toNat 0) (smtSortBeq (M.sorts.get idx) (.bv r.a.toNat)))) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff,
      maxBvWidth, u32Zero]
    change (r.self.toNat = idx ∧ (1 - r.a.toNat = 0 ∧ (r.a.toNat + 1) - 268435456 = 0) ∧ _) ↔ _
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ⟨h1, by omega, by omega, h4, h5⟩,
           fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, ⟨by omega, by omega⟩, h4, h5⟩⟩
  case array =>
    change andK (Nat.beq r.self.toNat idx)
      (andK (andK (natLtK r.a.toNat idx) (natLtK r.b.toNat idx))
        (smtSortBeq (M.sorts.get idx) (.array (M.sorts.get r.a.toNat) (M.sorts.get r.b.toNat)))) =
      true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff]
    change (r.self.toNat = idx ∧ ((r.a.toNat + 1) - idx = 0 ∧ (r.b.toNat + 1) - idx = 0) ∧ _) ↔ _
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, by omega, by omega, h4⟩,
           fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨by omega, by omega⟩, h4⟩⟩
  case usort =>
    change andK (Nat.beq r.self.toNat idx)
      (andK (Nat.beq r.b.toNat 0) (smtSortBeq (M.sorts.get idx) (.usort r.a.toNat))) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff, u32Zero]
  case seq =>
    change andK (Nat.beq r.self.toNat idx) (andK (andK (natLtK r.a.toNat idx) (Nat.beq r.b.toNat 0))
      (smtSortBeq (M.sorts.get idx) (.seq (M.sorts.get r.a.toNat)))) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff, u32Zero]
    change (r.self.toNat = idx ∧ ((r.a.toNat + 1) - idx = 0 ∧ r.b = 0) ∧ _) ↔ _
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, by omega, h3, h4⟩,
           fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨by omega, h3⟩, h4⟩⟩
  case reglan | dt => change andK (Nat.beq r.self.toNat idx) false = true ↔ _; simp [andK_eq_and]

private theorem sym_w1_unpack (r : SymRec) (har : SymRec.arityValid r.arity = true) :
    let w1 := (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toNat
    w8 w1 = r.kind.toUInt8.toNat ∧ Nat.shiftRight w1 8 = r.arity.toNat := by
  have hraw : SymRec.ofRaw? r.toRaw = some r := SymRec.ofRaw?_toRaw r har
  unfold SymRec.ofRaw? SymRec.toRaw at hraw
  dsimp only [bind, Option.bind] at hraw
  cases h1 : SymKind.ofUInt8? (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toUInt8 with
  | none => rw [h1] at hraw; simp at hraw
  | some k' =>
    rw [h1] at hraw; simp only [Option.some.injEq] at hraw
    have hkEq : k' = r.kind := congrArg SymRec.kind hraw
    have harEq : (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)) >>> 8 = r.arity :=
      congrArg SymRec.arity hraw
    subst hkEq
    have hlo : (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toUInt8 = r.kind.toUInt8 :=
      (toUInt8_of_symKindOfUInt8? h1).symm
    refine ⟨?_, ?_⟩
    · change (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toNat &&& 255 = r.kind.toUInt8.toNat
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact congrArg UInt8.toNat hlo
    · change (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toNat >>> 8 = r.arity.toNat
      simpa [UInt32.toNat_shiftRight] using congrArg UInt32.toNat harEq

private theorem checkSymArgSortsFitK_iff (M : KModel) (p : Prob) (tail : List UInt8)
    (hsortsEq : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (hSortsSz : p.header.nSorts.toNat = p.sorts.size)
    (arity off : Nat) (dom : List SmtSort)
    (hpoolBound : off + arity ≤ p.pool.size) :
    checkSymArgSortsFitK M p.header.nSorts.toNat
      (encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++ tail))
      arity off dom = true ↔
      (∀ j, j < arity → ((p.pool[off + j]?).getD 0).toNat < p.sorts.size) ∧
      dom = (List.range arity).map (fun j =>
        p.sortOf ((p.pool[off + j]?).getD 0).toNat) := by
  induction arity generalizing off dom with
  | zero =>
    change (match dom with | [] => true | _ :: _ => false) = true ↔ _
    cases dom <;> simp
  | succ k ih =>
    cases dom with
    | nil =>
      change false = true ↔ _
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ hnil; rw [List.range_succ_eq_map] at hnil; simp at hnil
    | cons s ss =>
      have hoff : off < p.pool.size := by omega
      have hchunk :
          w32 (Nat.shiftRight
            (encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++ tail))
            (Nat.mul 32 off)) = (p.pool[off]'hoff).toNat := by
        unfold encodeAlignedChunks; rw [List.append_assoc]
        have hc := chunk_at_encodeBytes 4 u32ToBytesLE p.pool.toList
          (zeroPadBytes (p.pool.toList.length * 4) ++ tail) (fun _ _ => rfl)
          (i := off) (by simp; omega)
        rw [littleEndian_u32ToBytesLE] at hc
        simpa [w32] using hc
      change andK (natLtK (w32 _) p.header.nSorts.toNat)
        (andK (smtSortBeq s (M.sorts.get (w32 _)))
          (checkSymArgSortsFitK M p.header.nSorts.toNat _ k (off + 1) ss)) = true ↔ _
      rw [andK_eq_and, andK_eq_and, Bool.and_eq_true, Bool.and_eq_true,
          ih (off + 1) ss (by omega), hchunk, natLtK_eq_true_iff, hSortsSz,
          smtSortBeq_eq_true_iff, List.range_succ_eq_map]
      simp only [List.map_cons, Nat.add_zero, List.map_map]
      have hoffOpt : (p.pool[off]?).getD 0 = p.pool[off]'hoff := by
        rw [Array.getElem?_eq_getElem hoff, Option.getD_some]
      rw [hoffOpt]
      constructor
      · rintro ⟨h0lt, hsEq, hallRest, hssEq⟩; rw [hsortsEq _ h0lt] at hsEq
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [hoffOpt] using h0lt
          | succ j' =>
            simpa [show off + 1 + j' = off + (j' + 1) by omega] using
              hallRest j' (Nat.lt_of_succ_lt_succ hj)
        · rw [hsEq, hssEq]; congr 1; apply List.map_congr_left; intro j _; dsimp [Function.comp]
          rw [show off + 1 + j = off + (j + 1) by omega]
      · rintro ⟨hall, hconsEq⟩; simp only [List.cons.injEq] at hconsEq
        have h0lt : (p.pool[off]'hoff).toNat < p.sorts.size := by
          simpa [hoffOpt] using hall 0 (Nat.zero_lt_succ k)
        refine ⟨h0lt, by rw [hsortsEq _ h0lt, hconsEq.1], fun j' hj' => ?_, ?_⟩
        · simpa [show off + (j' + 1) = off + 1 + j' by omega] using
            hall (j' + 1) (Nat.succ_lt_succ hj')
        · rw [hconsEq.2]; apply List.map_congr_left; intro j _; dsimp [Function.comp]
          rw [show off + 1 + j = off + (j + 1) by omega]

private theorem sortOf_induction (M : KModel) (p : Prob)
    (hfitSorts : ∀ i (hi : i < p.sorts.size),
      checkSortRecFitK M i (littleEndian (p.sorts[i]).toBytesLE) true = true) :
    ∀ i < p.sorts.size, M.sorts.get i = p.sortOf i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hrec := (checkSortRecFitK_eq_iff M i p.sorts[i]).mp (hfitSorts i hi)
    let pre := resolveSortsTotal (p.sorts.toList.take i) #[]
    have hsplit : p.sorts.toList = p.sorts.toList.take i ++ p.sorts.toList.drop i :=
      (List.take_append_drop i p.sorts.toList).symm
    have hpfx : ArrayPrefix pre p.resolvedSorts := by
      have htot : p.resolvedSorts = resolveSortsTotal (p.sorts.toList.drop i) pre := by
        unfold Prob.resolvedSorts; conv => lhs; rw [hsplit, resolveSortsTotal_append]
      rw [htot]; exact (resolveSortsTotal_step (p.sorts.toList.drop i) pre).1
    have hpreSz : pre.size = i := by
      have h1 := (resolveSortsTotal_step (p.sorts.toList.take i) #[]).2
      have hlen : (p.sorts.toList.take i).length = i := by rw [List.length_take]; simp; omega
      simpa [pre, hlen] using h1
    have hdrop : p.sorts.toList.drop i = p.sorts[i] :: p.sorts.toList.drop (i + 1) := by
      have hiL : i < p.sorts.toList.length := by simpa using hi
      have hd := List.drop_eq_getElem_cons hiL
      simpa [Array.getElem_toList] using hd
    have hstepAtI : p.sortOf i = resolveSortRecTotal pre p.sorts[i] := by
      have htot : p.resolvedSorts =
          resolveSortsTotal (p.sorts.toList.drop (i + 1))
            (pre.push (resolveSortRecTotal pre p.sorts[i])) := by
        unfold Prob.resolvedSorts
        conv => lhs; rw [hsplit, hdrop, resolveSortsTotal_append]
        rfl
      unfold Prob.sortOf; rw [htot]
      rcases resolveSortsTotal_step (p.sorts.toList.drop (i + 1))
        (pre.push (resolveSortRecTotal pre p.sorts[i])) with ⟨hp2, _⟩
      have hiPush : i < (pre.push (resolveSortRecTotal pre p.sorts[i])).size := by simp [hpreSz]
      rw [hp2.2 i hiPush, Option.getD_some]
      simp [← hpreSz]
    have hpreGet : ∀ c (hc : c < pre.size), pre[c]'hc = M.sorts.get c := by
      intro c hc
      have hci : c < i := by omega
      have h1 := hpfx.2 c hc
      have h2 : p.sortOf c = pre[c]'hc := by unfold Prob.sortOf; rw [h1, Option.getD_some]
      rw [← h2, ← ih c hci (Nat.lt_trans hci hi)]
    rw [hstepAtI]
    unfold resolveSortRecTotal resolveSortRec?
    rcases hrec with ⟨hself, hkindSpec⟩
    have hselfF : ((p.sorts[i]).self.toNat != pre.size) = false := by simp [hpreSz, hself]
    simp only [hselfF, Bool.false_eq_true, ↓reduceIte]
    cases hk : (p.sorts[i]).kind <;> rw [hk] at hkindSpec
    case bool | int | real | char => rcases hkindSpec with ⟨ha, hb, hm⟩; simp [ha, hb, hm]
    case bv => rcases hkindSpec with ⟨ha1, ha2, hb, hm⟩; simp [ha1, ha2, hb, hm]
    case array =>
      rcases hkindSpec with ⟨ha, hb, hm⟩
      have haP : (p.sorts[i]).a.toNat < pre.size := by omega
      have hbP : (p.sorts[i]).b.toNat < pre.size := by omega
      simp only [haP, hbP, ↓reduceDIte, Option.getD_some, hm]; rw [hpreGet _ haP, hpreGet _ hbP]
    case usort => rcases hkindSpec with ⟨hb, hm⟩; simp [hb, hm]
    case seq =>
      rcases hkindSpec with ⟨ha, hb, hm⟩; have haP : (p.sorts[i]).a.toNat < pre.size := by omega
      simp only [haP, ↓reduceDIte, hb, beq_self_eq_true, ↓reduceIte, Option.getD_some, hm]
      rw [hpreGet _ haP]
    case reglan | dt => exact hkindSpec.elim

/-- **Soundness of `fitsK`**: when `b.Valid`, `splitIn0 b.toList = some (p, rom)`, and
`fitsK M b.n = true`, `M.sorts` agrees with `p.sortOf`, every symbol in `PROB.SYM` is a `.funSym`
(`kind = 0`), and `M.syms` agrees with `p.sig.funs`. -/
theorem fitsK_sound (b : SizedBytes) (hv : b.Valid) {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom))
    (M : KModel) (hfit : fitsK M b.n = true) :
    (∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid) ∧
    (∀ j (hj : j < p.syms.size),
      (p.syms[j]).kind = .funSym ∧
      (M.syms.get j).dom = (p.symFunSig p.syms[j]).args ∧
      (M.syms.get j).ret = (p.symFunSig p.syms[j]).ret) := by
  rcases eq_append_of_splitIn0 hd with ⟨hwfFrame, _, hcat⟩
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    have h1 := congrArg SizedBytes.n (SizedBytes.ofList_toList hv)
    simpa [SizedBytes.ofList, ← hcat] using h1.symm
  rw [hbn] at hfit
  rcases prob_sections_encodeBytes hwfFrame rom with
    ⟨_, _, _, hwords, hSortS, hSymS, _, hPoolS, _, _, _⟩
  rcases hdr_offsets_eq_layout hwfFrame rom with ⟨hSymOff, _, hPoolOff, _, _, _, _, _⟩
  have hwfB := hwfFrame
  unfold Prob.WellFramed Prob.wellFramedB at hwfB
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwfB
  rcases hwfB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSortsSz⟩, hSymsSz⟩, _⟩, hPoolSz⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hSymAr⟩
  unfold fitsK at hfit; dsimp only at hfit
  revert hfit
  generalize (andK (Nat.beq (w32 (probHdrBitsK (encodeBytes (p.toBytes ++ rom)))) 0x31435043) _) =
    hdrOkB
  cases hdrOkB
  · intro hfit; rw [condK_false] at hfit; cases hfit
  · intro hfit; rw [condK_true] at hfit
    have hw2 : hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ rom))) 2 = p.sorts.size :=
      (hwords 2 (by decide)).trans hSortsSz.symm
    have hw3 : hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ rom))) 3 = p.syms.size :=
      (hwords 3 (by decide)).trans hSymsSz.symm
    have hw5 : hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ rom))) 5 = p.pool.size :=
      (hwords 5 (by decide)).trans hPoolSz.symm
    have hSortsLt : p.sorts.size ≤ 2 ^ 33 := by
      rw [hSortsSz]; exact Nat.le_of_lt (Nat.lt_trans p.header.nSorts.toBitVec.isLt (by decide))
    have hSymsLt : p.syms.size ≤ 2 ^ 33 := by
      rw [hSymsSz]; exact Nat.le_of_lt (Nat.lt_trans p.header.nSyms.toBitVec.isLt (by decide))
    rw [hw2, hw3, hw5] at hfit
    have hSortStreamEq : Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) 512 =
        Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.sortOff) := rfl
    rw [hSortStreamEq, hSortS] at hfit
    cases hsOk : dacFoldK (checkSortRecFitK M) 128 mask128K p.sorts.size
        (encodeBytes (encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList ++
          encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
          encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
          encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
          encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
          encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
          encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
          encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom)) true
    · rw [hsOk, condK_false] at hfit; cases hfit
    · rw [hsOk, condK_true] at hfit
      have hmask128 : mask128K = 2 ^ 128 - 1 := rfl
      rw [dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) hmask128 hSortsLt, hmask128] at hsOk
      have hsAll := (seqFold_bool_true_iff (fun _ _ => rfl) 128 p.sorts.size 0 _).mp hsOk
      have hfitEachSort : ∀ i (hi : i < p.sorts.size),
          checkSortRecFitK M i (littleEndian (p.sorts[i]).toBytesLE) true = true := by
        intro i hi
        have h1 := hsAll i hi; rw [Nat.zero_add] at h1
        unfold encodeAlignedChunks at h1; simp only [List.append_assoc] at h1
        have hiL : i < p.sorts.toList.length := by simpa using hi
        rw [chunk_at_encodeBytes 16 SortRec.toBytesLE p.sorts.toList _ (fun _ _ => rfl) hiL] at h1
        simpa only [Array.getElem_toList] using h1
      have hsortsAgree := sortOf_induction M p hfitEachSort
      refine ⟨hsortsAgree, ?_⟩
      intro j hj
      rw [(nat_beq_false_iff _ _).mpr (by omega : p.syms.size ≠ 0), condK_false,
          hSymOff, hPoolOff] at hfit
      change dacFoldK _ 128 mask128K p.syms.size
        (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.symOff)) true =
          true at hfit
      rw [hSymS, dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) hmask128 hSymsLt,
          hmask128] at hfit
      have hj1 := (seqFold_bool_true_iff (fun _ _ => rfl) 128 p.syms.size 0 _).mp hfit j hj
      rw [Nat.zero_add] at hj1
      unfold encodeAlignedChunks at hj1; simp only [List.append_assoc] at hj1
      have hjL : j < p.syms.toList.length := by simpa using hj
      have hjFit : checkSymRecFitK M p.sorts.size p.pool.size
          (condK (Nat.beq p.pool.size 0) 0
            (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.poolOff)))
          j (littleEndian (p.syms[j]).toBytesLE) true = true := by
        rw [chunk_at_encodeBytes 16 SymRec.toBytesLE p.syms.toList _ (fun _ _ => rfl) hjL,
            Array.getElem_toList] at hj1
        exact hj1
      unfold checkSymRecFitK SymRec.toBytesLE at hjFit; rw [condK_true] at hjFit
      rcases rawRecord_fields_of_littleEndian (p.syms[j]).toRaw with ⟨hw0, hw1, hw2', hw3r⟩
      rw [hw0, hw1, hw2', hw3r] at hjFit; dsimp only [SymRec.toRaw] at hjFit
      rcases sym_w1_unpack p.syms[j] (hSymAr p.syms[j] (Array.getElem_mem_toList hj)) with
        ⟨hkUnp, harUnp⟩
      rw [hkUnp, harUnp] at hjFit
      simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff] at hjFit
      rcases hjFit with ⟨_, hk0, _, hretSub, hretEq, hpoolSub, hargFit⟩
      have hretLt : (p.syms[j]).retSort.toNat < p.sorts.size := by
        change ((p.syms[j]).retSort.toNat + 1) - p.sorts.size = 0 at hretSub; omega
      have hpoolBound : (p.syms[j]).argPoolOff.toNat + (p.syms[j]).arity.toNat ≤ p.pool.size := by
        have hpSub : ((p.syms[j]).argPoolOff.toNat + (p.syms[j]).arity.toNat) - p.pool.size = 0 :=
          hpoolSub
        omega
      have hkindEq : (p.syms[j]).kind = .funSym := by
        cases hkk : (p.syms[j]).kind <;> simp [hkk, SymKind.toUInt8] at hk0; rfl
      rw [hsortsAgree _ hretLt] at hretEq
      refine ⟨hkindEq, ?_, by simpa [Prob.symFunSig, Prob.sortOf] using hretEq⟩
      by_cases hpool0 : p.pool.size = 0
      · have har0 : (p.syms[j]).arity.toNat = 0 := by omega
        rw [har0] at hargFit
        cases hdom : (M.syms.get j).dom with
        | nil => simp [Prob.symFunSig, har0]
        | cons _ _ => rw [hdom] at hargFit; simp [checkSymArgSortsFitK] at hargFit
      · rw [(nat_beq_false_iff _ _).mpr hpool0, condK_false, hPoolS] at hargFit
        have hSortsHdr : p.header.nSorts.toNat = p.sorts.size := hSortsSz.symm
        rw [← hSortsHdr] at hargFit
        have hiff := (checkSymArgSortsFitK_iff M p _ hsortsAgree hSortsHdr
          (p.syms[j]).arity.toNat (p.syms[j]).argPoolOff.toNat
          (M.syms.get j).dom hpoolBound).mp (by simpa only [List.append_assoc] using hargFit)
        simpa [Prob.symFunSig, Prob.sortOf] using hiff.2

/-! ### Literal Limb Extraction Lemmas -/

private theorem extractLitLimbs?_length {lits : Array UInt64} :
    ∀ {cnt off : Nat} {ls : List UInt64},
      extractLitLimbs? lits off cnt = some ls → ls.length = cnt
  | 0, _, ls, h => by simp [extractLitLimbs?] at h; subst h; rfl
  | c + 1, off, ls, h => by
    unfold extractLitLimbs? at h
    by_cases hoff : off < lits.size
    · simp only [hoff, ↓reduceDIte] at h
      cases hr : extractLitLimbs? lits (off + 1) c with
      | none => rw [hr] at h; simp at h
      | some rest =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        simp [extractLitLimbs?_length hr]
    · simp [hoff] at h

private theorem limbsToNatK_and_extract_eq (litTrie : BinTrie Nat) (lits : Array UInt64)
    (htrie : ∀ i (hi : i < lits.size), litTrie.getK 0 i = (lits[i]).toNat) :
    ∀ {cnt off : Nat} {ls : List UInt64},
      extractLitLimbs? lits off cnt = some ls →
      limbsToNatK litTrie cnt off = limbsToNat ls ∧
      extractLimbsK litTrie cnt off = ls ∧
      nonZeroTopLimbK litTrie off cnt = nonZeroTopLimbB ls := by
  intro cnt; induction cnt with
  | zero =>
    intro off ls h; simp only [extractLitLimbs?, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl⟩
  | succ c ih =>
    intro off ls h; unfold extractLitLimbs? at h
    by_cases hoff : off < lits.size
    · simp only [hoff, ↓reduceDIte] at h
      cases hrest : extractLitLimbs? lits (off + 1) c with
      | none => rw [hrest] at h; simp at h
      | some rest =>
        rw [hrest] at h; simp only [Option.some.injEq] at h; subst h
        rcases ih hrest with ⟨hnat, hextr, htop⟩
        have h0 : litTrie.getK 0 off = (lits[off]'hoff).toNat := htrie off hoff
        refine ⟨?_, ?_, ?_⟩
        · change Nat.add (litTrie.getK 0 off)
            (Nat.mul (limbsToNatK litTrie c (off + 1)) 18446744073709551616) =
            (lits[off]'hoff).toNat + limbsToNat rest * (2 ^ 64)
          rw [h0, hnat]; rfl
        · change UInt64.ofNat (litTrie.getK 0 off) :: extractLimbsK litTrie c (off + 1) =
            (lits[off]'hoff) :: rest
          rw [h0, UInt64.ofNat_toNat, hextr]
        · cases c with
          | zero =>
            simp only [extractLitLimbs?, Option.some.injEq] at hrest; subst hrest
            unfold nonZeroTopLimbK nonZeroTopLimbB
            have hb0 : Nat.beq 1 0 = false := rfl
            rw [hb0, condK_false]
            change notK (Nat.beq (litTrie.getK 0 (off + 0)) 0) = ((lits[off]'hoff) != 0)
            rw [Nat.add_zero, h0, notK_eq_not]
            cases hzero : (lits[off]'hoff == 0) with
            | true =>
              have hz : lits[off]'hoff = 0 := beq_iff_eq.mp hzero
              rw [hz]; rfl
            | false =>
              have hnz : (lits[off]'hoff).toNat ≠ 0 := by
                intro hn0
                have hz : lits[off]'hoff = 0 :=
                  UInt64.toNat_inj.mp (show (lits[off]'hoff).toNat = (0 : UInt64).toNat from hn0)
                rw [hz] at hzero; cases hzero
              rw [(nat_beq_false_iff _ _).mpr hnz]
              simpa [bne] using congrArg Bool.not hzero
          | succ c' =>
            have hrl := extractLitLimbs?_length hrest
            cases hrc : rest with
            | nil => rw [hrc] at hrl; simp at hrl
            | cons r0 rs =>
              rw [hrc] at htop
              unfold nonZeroTopLimbK at htop ⊢
              have hb1 : Nat.beq (c' + 1 + 1) 0 = false := rfl
              have hb2 : Nat.beq (c' + 1) 0 = false := rfl
              rw [hb1, condK_false]; rw [hb2, condK_false] at htop
              have hidx : Nat.add off (Nat.sub (c' + 1 + 1) 1) =
                  Nat.add (off + 1) (Nat.sub (c' + 1) 1) := by
                change off + ((c' + 1 + 1) - 1) = (off + 1) + ((c' + 1) - 1); omega
              rw [hidx, htop]; rfl
    · simp [hoff] at h

/-! ### Operator Equivalence (`evalPureOpK` = `evalPureOp?`) & Typing Soundness -/

private theorem nat_shr_eq  (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_add_eq  (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_beq_sz  (n : Nat)   : Nat.beq (n + 1) 0 = false := rfl
private theorem nat_beq_zs  (n : Nat)   : Nat.beq 0 (n + 1) = false := rfl
private theorem nat_beq_ss  (a b : Nat) : Nat.beq (a + 1) (b + 1) = Nat.beq a b := rfl
section
variable {α : Sort _} (a b c d e f g h i j k l m n o q : α)
private theorem mux16K_0  : mux16K 0  a b c d e f g h i j k l m n o q = a := rfl
private theorem mux16K_1  : mux16K 1  a b c d e f g h i j k l m n o q = b := rfl
private theorem mux16K_2  : mux16K 2  a b c d e f g h i j k l m n o q = c := rfl
private theorem mux16K_3  : mux16K 3  a b c d e f g h i j k l m n o q = d := rfl
private theorem mux16K_4  : mux16K 4  a b c d e f g h i j k l m n o q = e := rfl
private theorem mux16K_5  : mux16K 5  a b c d e f g h i j k l m n o q = f := rfl
private theorem mux16K_6  : mux16K 6  a b c d e f g h i j k l m n o q = g := rfl
private theorem mux16K_7  : mux16K 7  a b c d e f g h i j k l m n o q = h := rfl
private theorem mux16K_8  : mux16K 8  a b c d e f g h i j k l m n o q = i := rfl
private theorem mux16K_9  : mux16K 9  a b c d e f g h i j k l m n o q = j := rfl
private theorem mux16K_10 : mux16K 10 a b c d e f g h i j k l m n o q = k := rfl
private theorem mux16K_11 : mux16K 11 a b c d e f g h i j k l m n o q = l := rfl
private theorem mux16K_12 : mux16K 12 a b c d e f g h i j k l m n o q = m := rfl
private theorem mux16K_13 : mux16K 13 a b c d e f g h i j k l m n o q = n := rfl
private theorem mux16K_14 : mux16K 14 a b c d e f g h i j k l m n o q = o := rfl
private theorem mux16K_15 : mux16K 15 a b c d e f g h i j k l m n o q = q := rfl
end

private theorem evalPureOpK_lo {sig : Sig} (p : Prob) (M₀ : Model sig)
    (natTrie : BinTrie (Option Nat))
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M₀.R M₀.U M₀.D)) (hlo : isHiNodeOp op = false) :
    evalPureOpK (toTheoryModel M₀) natTrie op.toUInt16.toNat declSort children vals =
      evalPureOp? p M₀ op declSort children vals := by
  cases op with
  | symRef | symApp | intPos | intNeg | bvLit | strLit | realLit => rfl
  | boolTrue | boolFalse | not | implies | and | or | xor
  | intAdd | intMul | intNegOp | intAbs | intSub | intDiv | intMod | intDivTotal | intModTotal
  | intLe | intLt | intGe | intGt | intPow2 | intLog2 | intIsPow2
  | realAdd | realMul | toReal | toInt | isInt | realNegOp | realAbs | realSub
  | realDiv | realDivTotal | realLe | realLt | realGe | realGt | bvnot | bvneg | bvnego =>
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq, nat_land_eq,
      Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_0, mux16K_2, mux16K_3,
      mux16K_4]
    simp only [evalBlock0K_eq_mux16K, evalBlock2K, evalBlock3K, evalBlock4K, mux16K_0, mux16K_1,
      mux16K_2, mux16K_3, mux16K_4, mux16K_5, mux16K_6, mux16K_7, mux16K_8, mux16K_9, mux16K_10,
      mux16K_11, mux16K_12, mux16K_13, mux16K_14, mux16K_15, castDynListFast?_eq_castDynList?,
      foldLeft1K_eq_foldLeft1]
    try (cases castDynList? .bool vals <;> rfl)
    try (cases castDynList? .int vals <;> rfl)
    try (cases castDynList? .real vals <;> rfl)
  | eq =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, tail⟩ <;> try rfl
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, evalBlock0K_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat,
      nat_shr_eq, nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true,
      mux16K_0, mux16K_13, castDynListFast?_eq_castDynList?]
    cases castDynList? σ0 (⟨σ0, v0⟩ :: tail) with
    | none => rfl | some xs => rcases xs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | distinct =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, tail⟩ <;> try rfl
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, evalBlock0K_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat,
      nat_shr_eq, nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true,
      mux16K_0, mux16K_14, castDynListFast?_eq_castDynList?]
    cases castDynList? σ0 (⟨σ0, v0⟩ :: tail) <;> rfl
  | ite =>
    rcases vals with _ | ⟨dvC, _ | ⟨⟨σ, t⟩, _ | ⟨dvE, _ | _⟩⟩⟩ <;> try rfl
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, evalBlock0K_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat,
      nat_shr_eq, nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true,
      mux16K_0, mux16K_15, castDynToSort?_eq_castDynVal?]
    cases castDynVal? .bool dvC <;> cases castDynVal? σ dvE <;> rfl
  | bvand | bvor | bvxor | bvadd | bvmul =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, tail⟩ <;> try rfl
    cases σ0 with
    | bv w =>
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, evalBlock4K, NodeOp.toUInt16, UInt16.reduceToNat,
        nat_shr_eq, nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true,
        mux16K_3, mux16K_4, mux16K_5, mux16K_9, mux16K_11, castDynListFast?_eq_castDynList?,
        foldLeft1K_eq_foldLeft1]
      cases castDynList? (.bv w) (⟨.bv w, v0⟩ :: tail) <;> rfl
    | _ => rfl
  | bvnand | bvnor | bvxnor | bvsub | bvudiv | bvurem | bvsdiv | bvsrem =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨dv2, _ | _⟩⟩ <;>
      try (first | rfl | (cases σ0 <;> rfl); done)
    cases σ0 with
    | bv w =>
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, evalBlock4K, NodeOp.toUInt16, UInt16.reduceToNat,
        nat_shr_eq, nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true,
        mux16K_4, mux16K_6, mux16K_7, mux16K_8, mux16K_10, mux16K_12, mux16K_13, mux16K_14,
        mux16K_15, castDynToSort?_eq_castDynVal?]
      cases castDynVal? (.bv w) dv2 <;> rfl
    | _ => rfl
  | _ => cases hlo

private theorem evalPureOpK_hi {sig : Sig} (p : Prob) (M₀ : Model sig)
    (natTrie : BinTrie (Option Nat)) (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (hnatCh : ∀ c ∈ children, natTrie.getK none c = p.natLitAt? c)
    (vals : List (DynVal M₀.R M₀.U M₀.D)) (hhi : isHiNodeOp op = true) :
    evalPureOpK (toTheoryModel M₀) natTrie op.toUInt16.toNat declSort children vals =
      evalPureOp? p M₀ op declSort children vals := by
  cases op with
  | symRef | symApp | boolTrue | boolFalse | intPos | intNeg | bvLit | strLit
  | not | and | or | xor | implies | eq | distinct | ite
  | intNegOp | intAbs | intAdd | intSub | intMul | intDiv | intMod | intDivTotal | intModTotal
  | intLe | intLt | intGe | intGt | intPow2 | intLog2 | intIsPow2
  | toReal | toInt | isInt | realNegOp | realAbs | realAdd | realSub | realMul
  | realDiv | realDivTotal | realLe | realLt | realGe | realGt | realLit
  | bvnot | bvneg | bvnego | bvand | bvor | bvxor | bvnand | bvnor | bvxnor
  | bvadd | bvsub | bvmul | bvudiv | bvurem | bvsdiv | bvsrem => cases hhi
  | bvsmod | bvshl | bvlshr | bvashr | bvcomp | bvult | bvule | bvugt | bvuge
  | bvslt | bvsle | bvsgt | bvsge
  | bvuaddo | bvsaddo | bvumulo | bvsmulo | bvusubo | bvssubo | bvsdivo =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨dv2, _ | _⟩⟩ <;>
      try (first | rfl | (cases σ0 <;> rfl); done)
    cases σ0 with
    | bv w =>
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_5,
        mux16K_6]
      simp only [evalBlock5K, evalBlock6K, mux16K_0, mux16K_1, mux16K_2, mux16K_3, mux16K_4,
        mux16K_5, mux16K_6, mux16K_7, mux16K_8, mux16K_9, mux16K_10, mux16K_12, mux16K_13,
        mux16K_14, mux16K_15, castDynToSort?_eq_castDynVal?]
      cases castDynVal? (.bv w) dv2 <;> rfl
    | _ => rfl
  | bvconcat =>
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq, nat_land_eq,
      Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_5]
    simp only [evalBlock5K, mux16K_5]; cases evalBvConcat? vals <;> rfl
  | bvextract =>
    rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨_, _ | _⟩⟩⟩ <;>
    rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨⟨σx, _⟩, _ | _⟩⟩⟩ <;>
      try (first | rfl | (cases σx <;> rfl); done)
    cases σx with
    | bv w =>
      dsimp only [evalPureOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_5]
      simp only [evalBlock5K, mux16K_6, hnatCh cHi (List.mem_cons_self ..),
        hnatCh cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
      cases p.natLitAt? cHi <;> cases p.natLitAt? cLo <;> rfl
    | _ => rfl
  | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight =>
    rcases children with _ | ⟨cK, _ | ⟨_, _ | _⟩⟩ <;>
    rcases vals with _ | ⟨_, _ | ⟨⟨σx, _⟩, _ | _⟩⟩ <;>
      try (first | rfl | (cases σx <;> rfl); done)
    cases σx with
    | bv w =>
      dsimp only [evalPureOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_5]
      simp only [evalBlock5K, mux16K_7, mux16K_8, mux16K_9, mux16K_10, mux16K_11,
        hnatCh cK (List.mem_cons_self ..)]
      cases p.natLitAt? cK <;> rfl
    | _ => rfl
  | intToBv =>
    rcases children with _ | ⟨cW, _ | ⟨_, _ | _⟩⟩ <;>
    rcases vals with _ | ⟨_, _ | ⟨⟨σx, _⟩, _ | _⟩⟩ <;>
      try (first | rfl | (cases σx <;> rfl); done)
    cases σx with
    | int =>
      dsimp only [evalPureOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_6]
      simp only [evalBlock6K, mux16K_11, hnatCh cW (List.mem_cons_self ..)]
      cases p.natLitAt? cW <;> rfl
    | _ => rfl
  | ubvToInt | sbvToInt | bvSize =>
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq, nat_land_eq,
      Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_6]
    simp only [evalBlock6K, mux16K_12, mux16K_13, mux16K_14]; rfl
  | purify | intDivByZero | modByZero | realDivByZero =>
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq, nat_land_eq,
      Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_9]
    unfold evalBlock89BK
    try rw [castDynListFast?_eq_castDynList?, castDynListFast?_eq_castDynList?]
    rfl
  | seqEmpty | seqUnit | seqLen =>
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
    simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq, nat_land_eq,
      Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_11]
    unfold evalBlock89BK; rfl
  | arraySelect | arrayDeqDiff =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨dv2, _ | _⟩⟩ <;>
      try (first | rfl | (cases σ0 <;> rfl); done)
    cases σ0 with
    | array idx elem =>
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_8,
        mux16K_9]
      unfold evalBlock89BK; simp only [castDynToSort?_eq_castDynVal?]
      cases castDynVal? idx dv2 <;> cases castDynVal? (.array idx elem) dv2 <;> rfl
    | _ => rfl
  | arrayStore =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨dvI, _ | ⟨dvE, _ | _⟩⟩⟩ <;>
      try (first | rfl | (cases σ0 <;> rfl); done)
    cases σ0 with
    | array idx elem =>
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_8]
      unfold evalBlock89BK; simp only [castDynToSort?_eq_castDynVal?]
      cases castDynVal? idx dvI <;> cases castDynVal? elem dvE <;> rfl
    | _ => rfl
  | arrayConst =>
    cases declSort with
    | array idx elem =>
      rcases vals with _ | ⟨dvE, _ | _⟩ <;> try rfl
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_8]
      unfold evalBlock89BK; simp only [castDynToSort?_eq_castDynVal?]
      cases castDynVal? elem dvE <;> rfl
    | _ => rfl
  | seqConcat =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, tail⟩ <;> try rfl
    cases σ0 with
    | seq elem =>
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]
      simp only [evalPureOpK_eq_mux16K, NodeOp.toUInt16, UInt16.reduceToNat, nat_shr_eq,
        nat_land_eq, Nat.reduceShiftRight, Nat.reduceAnd, Nat.beq_refl, condK_true, mux16K_11]
      unfold evalBlock89BK; simp only [castDynListFast?_eq_castDynList?]
      cases castDynList? (.seq elem) (⟨.seq elem, v0⟩ :: tail) <;> rfl
    | _ => rfl
  | _ => rfl

theorem evalPureOpK_eq_evalPureOp? {sig : Sig} (p : Prob) (M₀ : Model sig)
    (natTrie : BinTrie (Option Nat))
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (hnatCh : ∀ c ∈ children, natTrie.getK none c = p.natLitAt? c)
    (vals : List (DynVal M₀.R M₀.U M₀.D)) :
    evalPureOpK (toTheoryModel M₀) natTrie op.toUInt16.toNat declSort children vals =
      evalPureOp? p M₀ op declSort children vals := by
  cases h : isHiNodeOp op with
  | false => exact evalPureOpK_lo p M₀ natTrie op declSort children vals h
  | true => exact evalPureOpK_hi p M₀ natTrie op declSort children hnatCh vals h

private theorem castDynVal?_self {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (v : Value R U D σ) : castDynVal? σ ⟨σ, v⟩ = some v := by simp [castDynVal?]
private theorem castDynList?_unary {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (a : Value R U D σ) : castDynList? σ [⟨σ, a⟩] = some [a] := by simp [castDynList?, castDynVal?]
private theorem castDynList?_binary {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (a b : Value R U D σ) : castDynList? σ [⟨σ, a⟩, ⟨σ, b⟩] = some [a, b] := by
  simp [castDynList?, castDynVal?]

private theorem castDynList?_of_allEqSort {R : Type} {U D : Nat → Type} (s0 : SmtSort) :
    ∀ (dvs : List (DynVal R U D)),
      allEqSort s0 (dvs.map Sigma.fst) = true →
      ∃ xs : List (Value R U D s0), xs.length = dvs.length ∧ castDynList? s0 dvs = some xs := by
  intro dvs; induction dvs with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons dv rest ih =>
    rcases dv with ⟨σ, v⟩; intro h
    simp only [List.map_cons, allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hσ, hrest⟩; subst hσ
    rcases ih hrest with ⟨xs, hlen, hxs⟩
    exact ⟨v :: xs, by simp [hlen], by simp [castDynList?, castDynVal?, hxs]⟩

private theorem sumBvWidths?_loop_eval {R : Type} {U D : Nat → Type} :
    ∀ (dvs : List (DynVal R U D)) (wAcc : Nat) (acc : BitVec wAcc) (tw : Nat),
      sumBvWidths?.loop wAcc (dvs.map Sigma.fst) = some tw →
      ∃ x : BitVec tw, evalBvConcatLoop wAcc acc dvs = some ⟨tw, x⟩
  | [], _, acc, _, h => by
    simp only [List.map_nil, sumBvWidths?.loop, Option.some.injEq] at h; subst h; exact ⟨acc, rfl⟩
  | ⟨.bv w, v⟩ :: rest, wAcc, acc, tw, h => by
    simp only [List.map_cons, sumBvWidths?.loop] at h
    exact sumBvWidths?_loop_eval rest (wAcc + w) (Ops.Bv.bvconcat acc v) tw h
  | ⟨.bool, _⟩ :: _, _, _, _, h | ⟨.int, _⟩ :: _, _, _, _, h | ⟨.real, _⟩ :: _, _, _, _, h
  | ⟨.array _ _, _⟩ :: _, _, _, _, h | ⟨.usort _, _⟩ :: _, _, _, _, h
  | ⟨.seq _, _⟩ :: _, _, _, _, h | ⟨.char, _⟩ :: _, _, _, _, h | ⟨.regLan, _⟩ :: _, _, _, _, h
  | ⟨.dt _, _⟩ :: _, _, _, _, h => by simp [sumBvWidths?.loop] at h

private theorem sumBvWidths?_evalBvConcat? {R : Type} {U D : Nat → Type}
    (dvs : List (DynVal R U D)) {tw : Nat}
    (h : sumBvWidths? (dvs.map Sigma.fst) = some tw) :
    ∃ x : BitVec tw, evalBvConcat? dvs = some ⟨tw, x⟩ := by
  rcases dvs with _ | ⟨⟨σ0, v0⟩, rest⟩ <;> try (simp [sumBvWidths?] at h; done)
  cases σ0 <;> try (simp [sumBvWidths?] at h; done)
  exact sumBvWidths?_loop_eval rest _ v0 tw (by simpa [sumBvWidths?] using h)

private theorem allVarSymNodesB_false_of_noVar (acc : Array ValidNodeInfo)
    (hno : ∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none) :
    ∀ (cs : List Nat), cs ≠ [] → allVarSymNodesB acc cs = false
  | [], hne => (hne rfl).elim
  | c :: _, _ => by
    unfold allVarSymNodesB
    by_cases hc : c < acc.size
    · simp [hc, hno c hc]
    · simp [hc]

private theorem checkOpTypingB_evalPureOp?_some {sig : Sig} (p : Prob) (M₀ : Model sig)
    (acc : Array ValidNodeInfo)
    (hnatAcc : ∀ c (hc : c < acc.size), (acc[c]'hc).natLit? = p.natLitAt? c)
    (hnoVar : ∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none)
    (op : NodeOp) (children : List Nat) (declSort : SmtSort)
    (hchAcc : ∀ c ∈ children, c < acc.size)
    (vals : List (DynVal M₀.R M₀.U M₀.D))
    (hvalsSorts : vals.map Sigma.fst =
      children.map (fun c => if h : c < acc.size then acc[c].sort else .bool))
    (htyp : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value M₀.R M₀.U M₀.D declSort,
      evalPureOp? p M₀ op declSort children vals = some ⟨declSort, v⟩ := by
  have hlenEq : vals.length = children.length := by
    simpa using congrArg List.length hvalsSorts
  have hbinSort {sA sB : SmtSort} (hs : vals.map Sigma.fst = [sA, sB]) :
      ∃ (a : Value M₀.R M₀.U M₀.D sA) (b : Value M₀.R M₀.U M₀.D sB),
        vals = [⟨sA, a⟩, ⟨sB, b⟩] := by
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨⟨σ1, v1⟩, _ | _⟩⟩ <;> simp at hs
    rcases hs with ⟨rfl, rfl⟩; exact ⟨v0, v1, rfl⟩
  have hunSort {sA : SmtSort} (hs : vals.map Sigma.fst = [sA]) :
      ∃ a : Value M₀.R M₀.U M₀.D sA, vals = [⟨sA, a⟩] := by
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | _⟩ <;> simp at hs
    subst hs; exact ⟨v0, rfl⟩
  unfold checkOpTypingB at htyp
  rw [← hvalsSorts] at htyp
  cases op with
  | boolTrue | boolFalse =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at htyp
    rcases htyp with ⟨_, rfl⟩; exact ⟨_, rfl⟩
  | not | intIsPow2 | isInt | intNegOp | intAbs | intPow2 | intLog2 | intDivByZero | modByZero
  | toReal | toInt | realNegOp | realAbs | realDivByZero =>
    simp only [Bool.and_eq_true, beq_iff_eq] at htyp
    rcases htyp with ⟨hs, rfl⟩; rcases hunSort hs with ⟨a, rfl⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]; rw [castDynList?_unary]; exact ⟨_, rfl⟩
  | implies | intSub | intDiv | intMod | intDivTotal | intModTotal
  | intLe | intLt | intGe | intGt
  | realSub | realDiv | realDivTotal | realLe | realLt | realGe | realGt =>
    simp only [Bool.and_eq_true, beq_iff_eq] at htyp
    rcases htyp with ⟨hs, rfl⟩; rcases hbinSort hs with ⟨a, b, rfl⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel]; rw [castDynList?_binary]; exact ⟨_, rfl⟩
  | and | or | xor | intAdd | intMul | realAdd | realMul =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htyp
    rcases htyp with ⟨⟨_, hall⟩, rfl⟩
    rcases castDynList?_of_allEqSort _ vals hall with ⟨xs, _, hxs⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [hxs]; exact ⟨_, rfl⟩
  | eq | distinct =>
    rcases vals with _ | ⟨⟨s0, v0⟩, _ | ⟨dv1, rs⟩⟩ <;> simp at htyp; rcases htyp with ⟨hall, rfl⟩
    have hallFull : allEqSort s0 ((⟨s0, v0⟩ :: dv1 :: rs).map Sigma.fst) = true := by
      simp only [List.map_cons, allEqSort, beq_self_eq_true, Bool.true_and]; exact hall
    rcases castDynList?_of_allEqSort s0 _ hallFull with ⟨xs, hxl, hxs⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]; rw [hxs]
    first
    | exact ⟨_, rfl⟩
    | (rcases xs with _ | ⟨x0, _ | ⟨x1, xs2⟩⟩ <;>
        first | (simp at hxl; done) | (cases xs2 <;> exact ⟨_, rfl⟩))
  | ite =>
    rcases vals with _ | ⟨⟨σc, vc⟩, _ | ⟨⟨σ1, v1⟩, _ | ⟨⟨σ2, v2⟩, _ | _⟩⟩⟩ <;>
      try (simp at htyp; done)
    cases σc <;> simp at htyp; rcases htyp with ⟨h12, rfl⟩; subst h12
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [castDynVal?_self, castDynVal?_self]; exact ⟨_, rfl⟩
  | bvnot | bvneg | bvnego | ubvToInt | sbvToInt | bvSize | purify | seqUnit =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | _⟩ <;> simp at htyp
    try (cases σ0 <;> simp at htyp)
    subst htyp; exact ⟨_, rfl⟩
  | bvand | bvor | bvxor | bvadd | bvmul =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨dv1, rs⟩⟩ <;> simp at htyp
    cases σ0 with
    | bv w =>
      simp at htyp; rcases htyp with ⟨hall, rfl⟩
      have hallFull : allEqSort (.bv w) ((⟨.bv w, v0⟩ :: dv1 :: rs).map Sigma.fst) = true := by
        simp only [List.map_cons, allEqSort, beq_self_eq_true, Bool.true_and]; exact hall
      rcases castDynList?_of_allEqSort _ _ hallFull with ⟨xs, _, hxs⟩
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
      rw [hxs]; exact ⟨_, rfl⟩
    | _ => simp at htyp
  | bvnand | bvnor | bvxnor | bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod
  | bvshl | bvlshr | bvashr | bvcomp | bvult | bvule | bvugt | bvuge | bvslt | bvsle | bvsgt | bvsge
  | bvuaddo | bvsaddo | bvumulo | bvsmulo | bvusubo | bvssubo | bvsdivo =>
    rcases vals with _ | ⟨⟨σ0, v0⟩, _ | ⟨⟨σ1, v1⟩, _ | _⟩⟩ <;> simp at htyp
    cases σ0 <;> cases σ1 <;> simp at htyp; rcases htyp with ⟨rfl, rfl⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [castDynVal?_self]; exact ⟨_, rfl⟩
  | bvconcat =>
    by_cases hlt2 : children.length < 2
    · simp [hlt2] at htyp
    · simp only [hlt2, ↓reduceIte] at htyp
      cases hsum : sumBvWidths? (vals.map Sigma.fst) with
      | none => rw [hsum] at htyp; simp at htyp
      | some tw =>
        rw [hsum] at htyp; simp only [Bool.and_eq_true, beq_iff_eq] at htyp
        rcases htyp with ⟨_, rfl⟩; rcases sumBvWidths?_evalBvConcat? vals hsum with ⟨x, hx⟩
        dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
        rw [hx]; exact ⟨x, rfl⟩
  | bvextract =>
    rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;>
    rcases vals with _ | ⟨⟨s0, _⟩, _ | ⟨⟨s1, _⟩, _ | ⟨⟨s2, vx⟩, _ | _⟩⟩⟩ <;>
      try (simp at hlenEq htyp; done)
    cases s0 <;> cases s1 <;> cases s2 <;> simp at htyp
    have hHiLt := hchAcc cHi (List.mem_cons_self ..)
    have hLoLt := hchAcc cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [hHiLt, hLoLt, ↓reduceDIte, hnatAcc cHi hHiLt, hnatAcc cLo hLoLt] at htyp
    cases hHi : p.natLitAt? cHi <;> cases hLo : p.natLitAt? cLo <;> simp [hHi, hLo] at htyp
    rcases htyp with ⟨_, rfl⟩; dsimp only [evalPureOp?]; rw [hHi, hLo]; exact ⟨_, rfl⟩
  | bvZeroExtend | bvSignExtend | bvRepeat | intToBv | bvRotateLeft | bvRotateRight =>
    rcases children with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
    rcases vals with _ | ⟨⟨s0, _⟩, _ | ⟨⟨s1, vx⟩, _ | _⟩⟩ <;> try (simp at hlenEq htyp; done)
    cases s0 <;> cases s1 <;> simp at htyp
    have hKLt := hchAcc cK (List.mem_cons_self ..)
    simp only [hKLt, ↓reduceDIte, hnatAcc cK hKLt] at htyp
    cases hK : p.natLitAt? cK <;> simp [hK] at htyp
    first | (rcases htyp with ⟨_, rfl⟩) | subst htyp
    dsimp only [evalPureOp?]; rw [hK]; exact ⟨_, rfl⟩
  | arraySelect =>
    rcases vals with _ | ⟨⟨s0, arr⟩, _ | ⟨⟨s1, i⟩, _ | _⟩⟩ <;> simp at htyp
    cases s0 <;> simp at htyp; rcases htyp with ⟨rfl, rfl⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [castDynVal?_self]; exact ⟨_, rfl⟩
  | arrayStore =>
    rcases vals with _ | ⟨⟨s0, arr⟩, _ | ⟨⟨s1, i⟩, _ | ⟨⟨s2, e⟩, _ | _⟩⟩⟩ <;> simp at htyp
    cases s0 <;> simp at htyp; rcases htyp with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [castDynVal?_self, castDynVal?_self]; exact ⟨_, rfl⟩
  | arrayConst =>
    rcases vals with _ | ⟨⟨s0, e⟩, _ | _⟩ <;> cases declSort <;> simp at htyp; subst htyp
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [castDynVal?_self]; exact ⟨_, rfl⟩
  | arrayDeqDiff =>
    rcases vals with _ | ⟨⟨s0, a⟩, _ | ⟨⟨s1, b⟩, _ | _⟩⟩ <;> simp at htyp
    cases s0 <;> cases s1 <;> simp at htyp; rcases htyp with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
    rw [castDynVal?_self]; exact ⟨_, rfl⟩
  | forallOp | existsOp =>
    by_cases hlt2 : children.length < 2
    · simp [hlt2] at htyp
    · simp only [hlt2, ↓reduceIte] at htyp
      cases hsp : splitInitLast? children with
      | none => rw [hsp] at htyp; simp at htyp
      | some sp =>
        rcases sp with ⟨vns, bn⟩; rw [hsp] at htyp; dsimp only at htyp
        cases hne : vns.isEmpty with
        | true => simp [hne] at htyp
        | false =>
          rw [allVarSymNodesB_false_of_noVar acc hnoVar vns
                (List.isEmpty_eq_false_iff.mp hne)] at htyp; simp at htyp
  | seqEmpty =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at htyp
    cases declSort <;> simp [SmtSort.isSeq] at htyp; exact ⟨[], rfl⟩
  | seqConcat =>
    rcases vals with _ | ⟨⟨s0, v0⟩, _ | ⟨dv1, rs⟩⟩ <;> simp at htyp
    cases s0 with
    | seq elem =>
      simp at htyp; rcases htyp with ⟨hall, rfl⟩
      have hallFull : allEqSort (.seq elem)
          ((⟨.seq elem, v0⟩ :: dv1 :: rs).map Sigma.fst) = true := by
        simp only [List.map_cons, allEqSort, beq_self_eq_true, Bool.true_and]; exact hall
      rcases castDynList?_of_allEqSort _ _ hallFull with ⟨xs, _, hxs⟩
      dsimp only [evalPureOp?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
      rw [hxs]; exact ⟨_, rfl⟩
    | _ => simp at htyp
  | seqLen =>
    rcases vals with _ | ⟨⟨s0, xs⟩, _ | _⟩ <;> simp at htyp
    cases s0 <;> simp at htyp; subst htyp; exact ⟨_, rfl⟩
  | _ => simp at htyp

/-! ### Full Bottom-Up `evalNodesK` Simulation (`evalNodesK_get_eq_evalNode`) -/

private theorem dite_true_eq {P : Prop} [inst : Decidable P] {α : Sort _}
    (hp : P) (t : P → α) (e : ¬ P → α) : dite P t e = t hp := by
  cases inst with | isTrue _ => rfl | isFalse hnp => exact (hnp hp).elim
private theorem dite_false_eq {P : Prop} [inst : Decidable P] {α : Sort _}
    (hnp : ¬ P) (t : P → α) (e : ¬ P → α) : dite P t e = e hnp := by
  cases inst with | isTrue hp => exact (hnp hp).elim | isFalse _ => rfl

private theorem checkNodeOpRange_spec (base : Nat) :
    ∀ n, checkNodeOpRange base n = true → ∀ k < n,
      let c := UInt16.ofNat (base + k)
      (match NodeOp.ofUInt16? c with | none => true | some op => op.toUInt16 == c) = true
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
    simp only [checkNodeOpRange, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact checkNodeOpRange_spec base n h.2 k (by omega)

private theorem toUInt16_of_nodeOpOfUInt16? {c : UInt16} {op : NodeOp}
    (h : NodeOp.ofUInt16? c = some op) : op.toUInt16 = c := by
  have hchk (base n : Nat) (hok : checkNodeOpRange base n = true)
      (hlo : base ≤ c.toNat) (hhi : c.toNat < base + n) : op.toUInt16 = c := by
    have hk := checkNodeOpRange_spec base n hok (c.toNat - base) (by omega)
    have hadd : base + (c.toNat - base) = c.toNat := by omega
    dsimp only at hk; rw [hadd, UInt16.ofNat_toNat, h] at hk; exact beq_iff_eq.mp hk
  by_cases h1 : c.toNat < 64
  · exact hchk 0 64 rfl (Nat.zero_le _) h1
  · by_cases h2 : c.toNat < 128
    · exact hchk 64 64 rfl (by omega) h2
    · by_cases h3 : c.toNat < 192
      · exact hchk 128 64 rfl (by omega) h3
      · by_cases h4 : c.toNat < 214
        · exact hchk 192 22 rfl (by omega) h4
        · have hne : ∀ (k : UInt16), k.toNat < 214 → ¬ (c = k) :=
            fun k hk heq => by subst heq; omega
          unfold NodeOp.ofUInt16? NodeOp.ofUInt16?.match_1 at h; dsimp only at h
          repeat rw [dite_false_eq (hne _ (by decide))] at h
          cases h

private theorem node_w2_unpack (r : NodeRec) :
    let w2 := (r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)).toNat
    w16 w2 = r.op.toNat ∧ Nat.shiftRight w2 16 = r.ar.toUInt16.toNat := by
  have hraw : NodeRec.ofRaw? r.toRaw = some r := NodeRec.ofRaw?_toRaw r
  unfold NodeRec.ofRaw? NodeRec.toRaw at hraw
  dsimp only [bind, Option.bind] at hraw
  cases h1 : ArityCode.ofUInt16?
      ((r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)) >>> 16).toUInt16 with
  | none => rw [h1] at hraw; simp at hraw
  | some ar' =>
    rw [h1] at hraw; simp only [Option.some.injEq] at hraw
    have hopEq : (r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)).toUInt16 = r.op :=
      congrArg NodeRec.op hraw
    have harEq : ar' = r.ar := congrArg NodeRec.ar hraw
    subst harEq
    have hhiU16 : ((r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)) >>> 16).toUInt16 =
        r.ar.toUInt16 := (toUInt16_of_arityCodeOfUInt16? h1).symm
    refine ⟨?_, ?_⟩
    · change (r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)).toNat &&& 65535 = r.op.toNat
      rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact congrArg UInt16.toNat hopEq
    · let w : UInt32 := r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)
      have hwLt : w.toNat < 4294967296 := w.toBitVec.isLt
      have hw16 : (w >>> 16).toNat < 65536 := by
        rw [UInt32.toNat_shiftRight]; change w.toNat >>> 16 < 65536
        rw [Nat.shiftRight_eq_div_pow]; change w.toNat / 65536 < 65536; omega
      have hhiNat : (w >>> 16).toUInt16.toNat = r.ar.toUInt16.toNat := congrArg UInt16.toNat hhiU16
      have hmod : (w >>> 16).toUInt16.toNat = (w >>> 16).toNat := by
        change (w >>> 16).toNat % 65536 = (w >>> 16).toNat; exact Nat.mod_eq_of_lt hw16
      rw [hmod, UInt32.toNat_shiftRight] at hhiNat
      exact hhiNat

private theorem toModel_symApply_eq (M : KModel) {b : SizedBytes} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) (hfit : fitsK M b.n = true)
    {symId : Nat} (hSym : symId < p.syms.size)
    (hdomEq : (M.syms.get symId).dom = (p.symFunSig p.syms[symId]).args)
    (hretEq : (M.syms.get symId).ret = (p.symFunSig p.syms[symId]).ret)
    (vals : List (DynVal M.R M.U M.D)) {argsVal : ArgsVal M.R M.U M.D (M.syms.get symId).dom}
    (hargsVal : castDynArgs? (M.syms.get symId).dom vals = some argsVal) :
    let hFin : symId < p.sig.funs.length := by simp [Prob.sig, hSym]
    let fIdx : Fin p.sig.funs.length := ⟨symId, hFin⟩
    Option.bind (castDynArgs? (p.sig.funs.get fIdx).args vals)
      (fun av => some (⟨(p.sig.funs.get fIdx).ret, (M.toModel hd hfit).symApply fIdx av⟩ :
        DynVal M.R M.U M.D)) =
    some (⟨(M.syms.get symId).ret, FunVal.apply (M.syms.get symId).interp argsVal⟩ :
      DynVal M.R M.U M.D) := by
  intro hFin fIdx
  have hcast {d1 d2 : List SmtSort} {r1 r2 : SmtSort} (hd0 : d1 = d2) (hr0 : r1 = r2)
      (f1 : FunVal M.R M.U M.D d1 r1) (f2 : FunVal M.R M.U M.D d2 r2) (hf : f2 = hr0 ▸ hd0 ▸ f1) :
      Option.bind (castDynArgs? d1 vals) (fun av => some (⟨r1, FunVal.apply f1 av⟩ : DynVal _ _ _))
        = Option.bind (castDynArgs? d2 vals) (fun av => some ⟨r2, FunVal.apply f2 av⟩) := by
    subst hd0; subst hr0; subst hf; rfl
  have hfEq : p.sig.funs.get fIdx = p.symFunSig p.syms[symId] := by simp [fIdx, Prob.sig]
  have hd' : (M.syms.get symId).dom = (p.sig.funs.get fIdx).args :=
    hdomEq.trans (congrArg FunSig.args hfEq).symm
  have hr' : (M.syms.get symId).ret = (p.sig.funs.get fIdx).ret :=
    hretEq.trans (congrArg FunSig.ret hfEq).symm
  have h1 := (hcast hd' hr' (M.syms.get symId).interp ((M.toModel hd hfit).sym fIdx)
    (by dsimp only [KModel.toModel]; exact dite_true_eq ⟨hd', hr'⟩ _ _)).symm
  rwa [hargsVal] at h1

private theorem validateNodeRec?_noVar {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    (hAllFun : ∀ k : Nat, syms[k]? = (syms[k]?).map fun (e : SymKind × FunSig) => (.funSym, e.2))
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (hv : validateNodeRec? pool lits sorts syms acc r = some info) :
    r.sortId.toNat < sorts.size ∧ info.varSymId? = none := by
  unfold validateNodeRec? at hv
  by_cases hs : r.sortId.toNat < sorts.size
  · refine ⟨hs, ?_⟩; simp only [hs, ↓reduceDIte, bind, Option.bind] at hv
    cases hop : NodeOp.ofUInt16? r.op with
    | none => rw [hop] at hv; cases hv
    | some op =>
      rw [hop] at hv; dsimp only at hv
      cases har : r.ar <;> (rw [har] at hv; dsimp only at hv)
      case inline0 | inline1 | inline2 => rw [← (ite_some_eq_some (ite_none_eq_some hv).2).2]
      case pooled =>
        have hv1 := (ite_none_eq_some hv).2
        cases hc : extractPoolChildren? pool acc.size r.a0.toNat r.a1.toNat with
        | none => rw [hc] at hv1; cases hv1
        | some _ => rw [hc] at hv1; rw [← (ite_some_eq_some hv1).2]
      case literal =>
        have hv1 := (ite_none_eq_some hv).2
        cases hl : extractLitLimbs? lits r.a0.toNat r.a1.toNat with
        | none => rw [hl] at hv1; cases hv1
        | some _ =>
          rw [hl] at hv1; dsimp only at hv1
          cases op <;> try cases hv1
          case bvLit =>
            cases hsB : sorts[r.sortId.toNat]'hs <;> rw [hsB] at hv1 <;> try cases hv1
            rw [← (ite_some_eq_some hv1).2]
          all_goals rw [← (ite_some_eq_some hv1).2]
      case symRef =>
        have hv1 := (ite_none_eq_some hv).2
        by_cases hSym : r.a0.toNat < syms.size
        · simp only [hSym, ↓reduceDIte] at hv1
          have hfk := hAllFun r.a0.toNat; rw [Array.getElem?_eq_getElem hSym] at hfk
          simp only [Option.map_some, Option.some.injEq] at hfk
          rcases hse : syms[r.a0.toNat]'hSym with ⟨sk, fs⟩
          rw [hse] at hfk hv1; rcases Prod.mk.inj hfk with ⟨rfl, _⟩; dsimp only at hv1
          rw [← (ite_some_eq_some hv1).2]; rfl
        · simp [hSym] at hv1
      case symApp =>
        have hv1 := (ite_none_eq_some hv).2
        by_cases hOff : r.a0.toNat < pool.size
        · simp only [hOff, ↓reduceDIte] at hv1
          by_cases hSym : (pool[r.a0.toNat]'hOff).toNat < syms.size
          · simp only [hSym, ↓reduceDIte] at hv1
            rcases hse : syms[(pool[r.a0.toNat]'hOff).toNat]'hSym with ⟨sk, fs⟩
            rw [hse] at hv1; dsimp only at hv1; have hv2 := (ite_none_eq_some hv1).2
            cases hc : extractPoolChildren? pool acc.size (r.a0.toNat + 1) (r.a1.toNat - 1) with
            | none => rw [hc] at hv2; cases hv2
            | some _ => rw [hc] at hv2; rw [← (ite_some_eq_some hv2).2]
          · simp [hSym] at hv1
        · simp [hOff] at hv1
  · simp [hs] at hv

private theorem validateNodeTable?_size {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {nodesOut : Array ValidNodeInfo} :
    ∀ (rs : List NodeRec) (acc : Array ValidNodeInfo),
      validateNodeTable? pool lits sorts syms rs acc = some nodesOut →
      nodesOut.size = acc.size + rs.length
  | [], acc, h => by simp [validateNodeTable?] at h; subst h; simp
  | r :: rs, acc, h => by
    simp [validateNodeTable?] at h
    cases hv : validateNodeRec? pool lits sorts syms acc r with
    | none => simp [hv] at h
    | some _ => rw [hv] at h; rw [validateNodeTable?_size rs _ h, Array.size_push]; simp; omega

private theorem validateNodeTable?_step_inv {p : Prob}
    (syms : Array (SymKind × FunSig))
    (hAllFun : ∀ k : Nat, syms[k]? = (syms[k]?).map fun (e : SymKind × FunSig) => (.funSym, e.2))
    (nodesOut : Array ValidNodeInfo) :
    ∀ (rs : List NodeRec) (acc : Array ValidNodeInfo),
      validateNodeTable? p.pool p.lits p.resolvedSorts syms rs acc = some nodesOut →
      (∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none) →
      ArrayPrefix acc nodesOut ∧ nodesOut.size = acc.size + rs.length ∧
      (∀ c (hc : c < nodesOut.size), (nodesOut[c]'hc).varSymId? = none) ∧
      ∀ k (hk : k < rs.length),
        validateNodeRec? p.pool p.lits p.resolvedSorts syms
          (Array.extract nodesOut 0 (acc.size + k)) rs[k] = nodesOut[acc.size + k]? := by
  intro rs; induction rs with
  | nil =>
    intro acc h hno; simp [validateNodeTable?] at h; subst h
    exact ⟨arrayPrefix_refl _, by simp, hno, fun _ hk => by simp at hk⟩
  | cons r rs ih =>
    intro acc h hno; simp [validateNodeTable?] at h
    cases hvr : validateNodeRec? p.pool p.lits p.resolvedSorts syms acc r with
    | none => simp [hvr] at h
    | some info =>
      rw [hvr] at h; have hinfoNoVar := (validateNodeRec?_noVar hAllFun hvr).2
      have hno' : ∀ c (hc : c < (acc.push info).size),
          ((acc.push info)[c]'hc).varSymId? = none := by
        intro c hc; by_cases hlt : c < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hno c hlt
        · obtain rfl : c = acc.size := by rw [Array.size_push] at hc; omega
          simp [hinfoNoVar]
      rcases ih (acc.push info) h hno' with ⟨hpfx', hsz', hnoAll, hstepRest⟩
      have hpfx : ArrayPrefix acc nodesOut := arrayPrefix_trans (arrayPrefix_push acc info) hpfx'
      have hextrAcc : Array.extract nodesOut 0 acc.size = acc := by
        apply Array.ext
        · simp [Nat.min_eq_left hpfx.1]
        · intro j _ hj2; have h1 := hpfx.2 j hj2
          rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj2 hpfx.1)] at h1
          simpa [Array.getElem_extract] using Option.some.inj h1
      refine ⟨hpfx, by simp only [Array.size_push, List.length_cons] at hsz' ⊢; omega, hnoAll, ?_⟩
      intro k hk; cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero, hextrAcc, hvr]
        simpa using (hpfx'.2 acc.size (by simp)).symm
      | succ k' =>
        have h1 := hstepRest k' (Nat.lt_of_succ_lt_succ hk)
        simp only [Array.size_push, List.getElem_cons_succ] at h1 ⊢
        rwa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega] at h1

private theorem collectPoolChildrenK_eq (M : KModel) {b : SizedBytes} {p : Prob}
    {rom : List UInt8} (hd : splitIn0 b.toList = some (p, rom)) (hfit : fitsK M b.n = true)
    (poolTrie : BinTrie Nat)
    (hpoolTrie : ∀ idx (hi : idx < p.pool.size), poolTrie.getK 0 idx = (p.pool[idx]).toNat)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M b.n s))))
    (selfId : Nat) (hselfLe : selfId ≤ p.nodes.size)
    (htbl : ∀ c (hc : c < selfId),
      let sid := (p.nodes[c]'(Nat.lt_of_lt_of_le hc hselfLe)).sortId.toNat
      ∃ v : ValK M b.n sid,
        pagedLookup8K none (Nat.shiftRight (Nat.sub selfId 1) 3) st c = some ⟨sid, v⟩ ∧
        (⟨M.sorts.get sid, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode (M.toModel hd hfit) c VarEnv.empty) :
    ∀ (cnt off : Nat) (rawIds : List Nat),
      off + cnt ≤ p.pool.size →
      extractPoolChildren? p.pool selfId off cnt = some rawIds →
      ∃ bcs : List { c : Nat // c < selfId },
        extractBoundedPoolChildren? p.pool selfId off cnt = some bcs ∧
        bcs.map Subtype.val = rawIds ∧
        (∀ c ∈ rawIds, c < selfId) ∧
        collectPoolChildrenK M poolTrie st (Nat.shiftRight (Nat.sub selfId 1) 3) selfId cnt off =
          some (rawIds, bcs.map fun ⟨c, _⟩ => p.evalNode (M.toModel hd hfit) c VarEnv.empty) := by
  intro cnt; induction cnt with
  | zero =>
    intro off rawIds _ hextr; simp only [extractPoolChildren?, Option.some.injEq] at hextr
    subst hextr; exact ⟨[], rfl, rfl, fun _ h => by simp at h, rfl⟩
  | succ k ih =>
    intro off rawIds hbound hextr; have hoff : off < p.pool.size := by omega
    unfold extractPoolChildren? at hextr; simp only [hoff, ↓reduceDIte] at hextr
    by_cases hc0 : (p.pool[off]'hoff).toNat < selfId
    · simp only [hc0, ↓reduceIte] at hextr
      cases hrest : extractPoolChildren? p.pool selfId (off + 1) k with
      | none => rw [hrest] at hextr; simp at hextr
      | some restIds =>
        rw [hrest] at hextr; simp only [Option.some.injEq] at hextr; subst hextr
        rcases ih (off + 1) restIds (by omega) hrest with
          ⟨bRest, hbRest, hmapRest, hallRest, hcolRest⟩
        refine ⟨⟨(p.pool[off]'hoff).toNat, hc0⟩ :: bRest, ?_, by simp [hmapRest], ?_, ?_⟩
        · unfold extractBoundedPoolChildren?; simp only [hoff, hc0, ↓reduceDIte, hbRest]
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hmem
          · exact hc0
          · exact hallRest c hmem
        · let curHi := Nat.shiftRight (Nat.sub selfId 1) 3
          have hstepC : collectPoolChildrenK M poolTrie st curHi selfId (k + 1) off =
            condK (natLtK (poolTrie.getK 0 off) selfId)
              (Option.rec none
                (fun entry =>
                  Option.rec none
                    (fun rest => some (poolTrie.getK 0 off :: rest.1,
                      ⟨M.sorts.get entry.1, entry.2⟩ :: rest.2))
                    (collectPoolChildrenK M poolTrie st curHi selfId k (off + 1)))
                (pagedLookup8K none curHi st (poolTrie.getK 0 off))) none := rfl
          rw [hstepC, hpoolTrie off hoff, (natLtK_eq_true_iff _ _).mpr hc0, condK_true]
          rcases htbl (p.pool[off]'hoff).toNat hc0 with ⟨v0, htbl0, hval0⟩
          rw [htbl0]; dsimp only; rw [hcolRest]; dsimp only; rw [hval0]; rfl
    · simp [hc0] at hextr

private theorem packNodeResultK_self (M : KModel) (prob sid : Nat)
    (v : Value M.R M.U M.D (M.sorts.get sid)) :
    packNodeResultK M (prob := prob) sid (some ⟨M.sorts.get sid, v⟩) = some ⟨sid, v⟩ := by
  unfold packNodeResultK; dsimp only; rw [castDynToSort?_eq_castDynVal?]; simp [castDynVal?]
private theorem dynVal_cast_symm {R : Type} {U D : Nat → Type} {σ1 σ2 : SmtSort}
    (h : σ1 = σ2) (v : Value R U D σ2) : (⟨σ1, h.symm ▸ v⟩ : DynVal R U D) = ⟨σ2, v⟩ := by
  subst h; rfl
private theorem pack_cast_eq (M : KModel) (prob sid : Nat) {σ : SmtSort}
    (h : M.sorts.get sid = σ) (v : Value M.R M.U M.D σ) :
    packNodeResultK M (prob := prob) sid (some ⟨σ, v⟩) =
      some ⟨sid, (h.symm ▸ v : Value M.R M.U M.D (M.sorts.get sid))⟩ ∧
    (⟨M.sorts.get sid, (h.symm ▸ v : Value M.R M.U M.D (M.sorts.get sid))⟩ :
      DynVal M.R M.U M.D) = ⟨σ, v⟩ := by
  refine ⟨?_, dynVal_cast_symm h v⟩
  rw [← dynVal_cast_symm h v]; exact packNodeResultK_self M prob sid (h.symm ▸ v)
private theorem evalNodeStepK_pure_helper (M : KModel) {b : SizedBytes} {p : Prob}
    {rom : List UInt8} (hd : splitIn0 b.toList = some (p, rom)) (hfit : fitsK M b.n = true)
    (hsortsAgree : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (hNodeSortLt : ∀ c (hc : c < p.nodes.size), (p.nodes[c]).sortId.toNat < p.sorts.size)
    (k : Nat) (hkLt : k < p.nodes.size)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M b.n s)))) (natTrie : BinTrie (Option Nat))
    (accK : Array ValidNodeInfo) (haccKSz : accK.size = k)
    (haccKGet : ∀ c (hc : c < k), accK[c]'(by rw [haccKSz]; exact hc) =
      { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none })
    (hbelow : ∀ c (hc : c < k), natTrie.getK none c = p.natLitAt? c ∧
      let sid := (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat
      ∃ v : ValK M b.n sid,
        pagedLookup8K none (Nat.shiftRight (Nat.sub k 1) 3) st c = some ⟨sid, v⟩ ∧
        (⟨M.sorts.get sid, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode (M.toModel hd hfit) c VarEnv.empty)
    (op : NodeOp) (hopCode : (p.nodes[k]'hkLt).op.toNat = op.toUInt16.toNat)
    (children : List Nat) (hchLt : ∀ c ∈ children, c < k)
    (vals : List (DynVal M.R M.U M.D))
    (hvalsEq : vals = children.map (fun c =>
      (p.evalNode (M.toModel hd hfit) c VarEnv.empty : DynVal M.R M.U M.D)))
    (htyp : checkOpTypingB accK op children (p.sortOf (p.nodes[k]'hkLt).sortId.toNat) = true) :
    ∃ vK : ValK M b.n (p.nodes[k]'hkLt).sortId.toNat,
      packNodeResultK M (prob := b.n) (p.nodes[k]'hkLt).sortId.toNat
        (evalPureOpK M.toTheoryModel natTrie (p.nodes[k]'hkLt).op.toNat
          (M.sorts.get (p.nodes[k]'hkLt).sortId.toNat) children vals) =
        some ⟨(p.nodes[k]'hkLt).sortId.toNat, vK⟩ ∧
      (⟨M.sorts.get (p.nodes[k]'hkLt).sortId.toNat, vK⟩ : DynVal M.R M.U M.D) =
        (evalPureOp? p (M.toModel hd hfit) op (p.nodeSort k) children vals).getD
          ⟨p.nodeSort k, (M.toModel hd hfit).defaultVal (p.nodeSort k)⟩ := by
  have hdeclSort : M.sorts.get (p.nodes[k]'hkLt).sortId.toNat =
      p.sortOf (p.nodes[k]'hkLt).sortId.toNat := hsortsAgree _ (hNodeSortLt k hkLt)
  have hnodeSortK : p.nodeSort k = p.sortOf (p.nodes[k]'hkLt).sortId.toNat := by
    unfold Prob.nodeSort; rw [Array.getElem?_eq_getElem hkLt]
  have hopEq : evalPureOpK M.toTheoryModel natTrie (p.nodes[k]'hkLt).op.toNat
      (M.sorts.get (p.nodes[k]'hkLt).sortId.toNat) children vals =
      evalPureOp? p (M.toModel hd hfit) op (p.sortOf (p.nodes[k]'hkLt).sortId.toNat)
        children vals := by
    rw [hopCode, hdeclSort]
    exact evalPureOpK_eq_evalPureOp? p (M.toModel hd hfit) natTrie op _ children
      (fun c hc => (hbelow c (hchLt c hc)).1) vals
  have hvalsSorts : vals.map Sigma.fst =
      children.map (fun c => if h : c < accK.size then accK[c].sort else .bool) := by
    clear htyp hopEq
    subst hvalsEq
    induction children with
    | nil => rfl
    | cons c cs ih =>
      have hck := hchLt c (List.mem_cons_self ..)
      have hcAcc : c < accK.size := by rw [haccKSz]; exact hck
      rcases (hbelow c hck).2 with ⟨vc, _, hvcEq⟩
      have hhd : (p.evalNode (M.toModel hd hfit) c VarEnv.empty : DynVal M.R M.U M.D).1 =
          (if h : c < accK.size then accK[c].sort else .bool) := by
        rw [← hvcEq]
        simp only [hcAcc, ↓reduceDIte, haccKGet c hck, Prob.nodeSort]
        have hcN : c < p.nodes.size := Nat.lt_trans hck hkLt
        rw [Array.getElem?_eq_getElem hcN]
        exact hsortsAgree _ (hNodeSortLt c hcN)
      dsimp only [List.map]
      rw [hhd, ih (fun c' hc' => hchLt c' (List.mem_cons_of_mem _ hc'))]
  rcases checkOpTypingB_evalPureOp?_some p (M.toModel hd hfit) accK
    (fun c hc => by rw [haccKGet c (by simpa [haccKSz] using hc)])
    (fun c hc => by rw [haccKGet c (by simpa [haccKSz] using hc)])
    op children _ (fun c hc => by rw [haccKSz]; exact hchLt c hc) vals hvalsSorts htyp with
    ⟨vOut0, hvOut⟩
  let vOut : Value M.R M.U M.D (p.sortOf (p.nodes[k]'hkLt).sortId.toNat) := vOut0
  rw [hopEq, hnodeSortK, hvOut]
  let vK : Value M.R M.U M.D (M.sorts.get (p.nodes[k]'hkLt).sortId.toNat) := hdeclSort.symm ▸ vOut
  refine ⟨vK, ?_, ?_⟩
  · change packNodeResultK M (prob := b.n) (p.nodes[k]'hkLt).sortId.toNat
      (some (⟨p.sortOf (p.nodes[k]'hkLt).sortId.toNat, vOut⟩ : DynVal M.R M.U M.D)) =
      some ⟨(p.nodes[k]'hkLt).sortId.toNat, vK⟩
    rw [← dynVal_cast_symm hdeclSort vOut]
    exact packNodeResultK_self M b.n _ vK
  · simp only [Option.getD_some]; exact dynVal_cast_symm hdeclSort vOut

private theorem symAppArgsMatch_castDynArgs? (M : KModel) {b : SizedBytes} {p : Prob}
    {rom : List UInt8} (hd : splitIn0 b.toList = some (p, rom)) (hfit : fitsK M b.n = true)
    (hsortsAgree : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (hNodeSortLt : ∀ c (hc : c < p.nodes.size), (p.nodes[c]).sortId.toNat < p.sorts.size)
    (k : Nat) (hkLt : k < p.nodes.size)
    (accK : Array ValidNodeInfo) (haccKSz : accK.size = k)
    (haccKGet : ∀ c (hc : c < k),
      accK[c]'(by rw [haccKSz]; exact hc) =
        { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none })
    (hvalSort : ∀ c (hc : c < k),
      (p.evalNode (M.toModel hd hfit) c VarEnv.empty).1 =
        M.sorts.get (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat) :
    ∀ (bs : List { c : Nat // c < k }) (domL : List SmtSort),
      symAppArgsMatchB accK (bs.map Subtype.val) domL = true →
      ∃ av : ArgsVal M.R M.U M.D domL,
        castDynArgs? domL (bs.map fun ⟨c, _⟩ =>
          p.evalNode (M.toModel hd hfit) c VarEnv.empty) = some av := by
  intro bs; induction bs with
  | nil =>
    intro domL hm; cases domL <;> simp [symAppArgsMatchB] at hm
    exact ⟨.nil, rfl⟩
  | cons bc bs ihA =>
    intro domL hm
    cases domL with
    | nil => simp [symAppArgsMatchB] at hm
    | cons σd σds =>
      rcases bc with ⟨c, hck⟩
      have hcAcc : c < accK.size := by rw [haccKSz]; exact hck
      simp only [List.map_cons, symAppArgsMatchB, hcAcc, ↓reduceDIte,
        Bool.and_eq_true, beq_iff_eq] at hm
      rcases ihA σds hm.2 with ⟨avRest, havRest⟩
      have hcN : c < p.nodes.size := Nat.lt_trans hck hkLt
      have hsortC : (p.evalNode (M.toModel hd hfit) c VarEnv.empty).1 = σd := by
        rw [hvalSort c hck, hsortsAgree _ (hNodeSortLt c hcN)]
        rw [haccKGet c hck] at hm; dsimp only at hm
        rw [← hm.1, Prob.nodeSort, Array.getElem?_eq_getElem hcN]
      rcases hdv : p.evalNode (M.toModel hd hfit) c VarEnv.empty with ⟨σc, valc⟩
      rw [hdv] at hsortC; dsimp only at hsortC; subst hsortC
      refine ⟨.cons valc avRest, ?_⟩
      change castDynArgs? (σc :: σds) (p.evalNode (M.toModel hd hfit) c VarEnv.empty ::
        bs.map fun ⟨c', _⟩ => p.evalNode (M.toModel hd hfit) c' VarEnv.empty) =
        some (.cons valc avRest)
      rw [hdv]
      simp only [castDynArgs?, bind, Option.bind, castDynVal?_self, havRest]

private theorem ifB_eq_condK {α : Sort _} (c : Bool) (t f : α) :
    Bool.rec (motive := fun _ => α) f t c = condK c t f := rfl
private theorem fold_andK (a b : Bool) : condK a b false = andK a b := rfl
private theorem fold_mux4K {α : Sort _} (x : Nat) (a b c d : α) :
    condK (Nat.beq (Nat.land x 2) 0) (condK (Nat.beq (Nat.land x 1) 0) a b)
      (condK (Nat.beq (Nat.land x 1) 0) c d) = mux4K x a b c d := rfl
private theorem fold_mux8K {α : Sort _} (x : Nat) (a b c d e f g h : α) :
    condK (Nat.beq (Nat.land x 4) 0) (mux4K x a b c d) (mux4K x e f g h) =
      mux8K x a b c d e f g h := rfl
private theorem mux8K_0 {α : Sort _} (a b c d e f g h : α) : mux8K 0 a b c d e f g h = a := rfl
private theorem mux8K_1 {α : Sort _} (a b c d e f g h : α) : mux8K 1 a b c d e f g h = b := rfl
private theorem mux8K_2 {α : Sort _} (a b c d e f g h : α) : mux8K 2 a b c d e f g h = c := rfl
private theorem mux8K_3 {α : Sort _} (a b c d e f g h : α) : mux8K 3 a b c d e f g h = d := rfl
private theorem mux8K_4 {α : Sort _} (a b c d e f g h : α) : mux8K 4 a b c d e f g h = e := rfl
private theorem mux8K_5 {α : Sort _} (a b c d e f g h : α) : mux8K 5 a b c d e f g h = f := rfl
private theorem mux8K_6 {α : Sort _} (a b c d e f g h : α) : mux8K 6 a b c d e f g h = g := rfl
private theorem nodeOp_eq_of_beq {a b : NodeOp}
    (hb : b = .forallOp ∨ b = .existsOp ∨ b = .symRef ∨ b = .symApp) (h : (a == b) = true) :
    a = b := by rcases hb with rfl | rfl | rfl | rfl <;> (cases a <;> first | rfl | cases h)
private theorem nodeOp_eq_of_not_bne {a b : NodeOp}
    (hb : b = .forallOp ∨ b = .existsOp ∨ b = .symRef ∨ b = .symApp) (h : ¬ (a != b) = true) :
    a = b := by
  cases heq : (a == b) with
  | true => exact nodeOp_eq_of_beq hb heq | false => exfalso; apply h; simp [bne, heq]
private theorem extractLitLimbs?_of_le (lits : Array UInt64) :
    ∀ cnt off, off + cnt ≤ lits.size → ∃ ls, extractLitLimbs? lits off cnt = some ls
  | 0, _, _ => ⟨[], rfl⟩
  | c + 1, off, _ => by
    rcases extractLitLimbs?_of_le lits c (off + 1) (by omega) with ⟨ls, hls⟩
    unfold extractLitLimbs?; simp [show off < lits.size by omega, hls]

private theorem evalNatLitValK_eq_natLitAt? (M : KModel) (p : Prob)
    (hsortsAgree : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (litTrie : BinTrie Nat)
    (hLitTrie : ∀ idx (hi : idx < p.lits.size), litTrie.getK 0 idx = (p.lits[idx]).toNat)
    (k : Nat) (hk : k < p.nodes.size) (hsid : (p.nodes[k]'hk).sortId.toNat < p.sorts.size) :
    evalNatLitValK M p.sorts.size p.lits.size litTrie
      (littleEndian (p.nodes[k]'hk).toBytesLE) = p.natLitAt? k := by
  let r := p.nodes[k]'hk
  have hr : p.nodes[k]'hk = r := rfl
  rcases rawRecord_fields_of_littleEndian r.toRaw with ⟨hw0, hw1, hw2r, hw3r⟩
  rcases node_w2_unpack r with ⟨hopUnp, harUnp⟩
  unfold evalNatLitValK NodeRec.toBytesLE Prob.natLitAt?
  rw [hw0, hw1, hw2r, hw3r, Array.getElem?_eq_getElem hk, hr]
  dsimp only [NodeRec.toRaw, bind, Option.bind]
  rw [hopUnp, harUnp, (natLtK_eq_true_iff _ _).mpr hsid, hsortsAgree _ hsid]
  by_cases har : r.ar = .literal
  · rw [har, show ArityCode.literal.toUInt16.toNat = 4 from rfl, show Nat.beq 4 4 = true from rfl]
    have harNe : (ArityCode.literal != .literal) = false := rfl
    by_cases hop : r.op = NodeOp.intPos.toUInt16
    · rw [hop, show NodeOp.intPos.toUInt16.toNat = 4 from rfl, show Nat.beq 4 4 = true from rfl,
          nat_add_eq]
      by_cases hle : r.a0.toNat + r.a1.toNat ≤ p.lits.size
      · rw [(natLeK_eq_true_iff _ _).mpr hle]
        simp only [harNe, bne_self_eq_false, Nat.not_lt.mpr hle, Bool.false_or, decide_false,
          andK_eq_and, Bool.true_and, condK_true]
        rcases extractLitLimbs?_of_le p.lits r.a1.toNat r.a0.toNat (by omega) with ⟨limbs, hlimbs⟩
        rcases limbsToNatK_and_extract_eq litTrie p.lits hLitTrie hlimbs with ⟨hnatL, _, htopL⟩
        rw [hlimbs, hnatL, htopL]; dsimp only
        by_cases hs : p.sortOf r.sortId.toNat = .int
        · rw [hs, (smtSortBeq_eq_true_iff _ _).mpr rfl, bne_self_eq_false]
          cases nonZeroTopLimbB limbs <;> rfl
        · have hsf : smtSortBeq (p.sortOf r.sortId.toNat) .int = false :=
            Bool.eq_false_iff.mpr fun h => hs ((smtSortBeq_eq_true_iff _ _).mp h)
          rw [hsf, bne_iff_ne.mpr hs]; simp [condK_false]
      · rw [(natLeK_eq_false_iff _ _).mpr (Nat.lt_of_not_le hle)]
        simp [harNe, Nat.lt_of_not_le hle, andK_eq_and, condK_false]
    · have hopF : Nat.beq r.op.toNat 4 = false :=
        (nat_beq_false_iff _ _).mpr fun h => hop (UInt16.toNat_inj.mp h)
      rw [hopF, bne_iff_ne.mpr hop]; simp [harNe, andK_eq_and, condK_false]
  · have harF : Nat.beq r.ar.toUInt16.toNat 4 = false := by
      cases h : r.ar <;> first | (exfalso; exact har h) | rfl
    have harB : (r.ar != .literal) = true := by
      cases h : r.ar <;> first | (exfalso; exact har h) | rfl
    rw [harF, harB]; simp [andK_eq_and, condK_false]

private theorem buildNatLitTrieK_get (M : KModel) (p : Prob) (tail : List UInt8)
    (hnU32 : p.nodes.size < 2 ^ 32)
    (hsortsAgree : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (hNodeSortLt : ∀ c (hc : c < p.nodes.size), (p.nodes[c]).sortId.toNat < p.sorts.size)
    (litTrie : BinTrie Nat)
    (hLitTrie : ∀ idx (hi : idx < p.lits.size), litTrie.getK 0 idx = (p.lits[idx]).toNat) :
    ∀ c (_ : c < p.nodes.size),
      (buildNatLitTrieK M p.sorts.size p.nodes.size p.lits.size litTrie
        (encodeBytes (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++ tail))
      ).getK none c = p.natLitAt? c := by
  have hLt33 : p.nodes.size ≤ 2 ^ 33 := Nat.le_of_lt (Nat.lt_trans hnU32 (by decide))
  unfold buildNatLitTrieK
  rw [dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) rfl hLt33,
      show mask128K = 2 ^ 128 - 1 from rfl,
      show encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList =
        encodeChunks NodeRec.toBytesLE p.nodes.toList ++
          zeroPadBytes (p.nodes.toList.length * recordBytes) from rfl,
      List.append_assoc, show p.nodes.size = p.nodes.toList.length by simp]
  have hloop : ∀ (rs : List NodeRec) (k : Nat) (nt : BinTrie (Option Nat)) (remT : List UInt8)
      (_ : k + rs.length = p.nodes.size),
      (∀ idx (_ : idx < rs.length), rs[idx] = p.nodes[k + idx]'(by omega)) →
      (∀ c < k, nt.getK none c = p.natLitAt? c) →
      ∀ c (_ : c < p.nodes.size),
        (seqFoldK (fun idx rec128 nt =>
            BinTrie.setK none (evalNatLitValK M p.sorts.size p.lits.size litTrie rec128) idx nt)
          128 (2 ^ 128 - 1) rs.length k
          (encodeBytes (encodeChunks NodeRec.toBytesLE rs ++ remT)) nt).getK none c =
          p.natLitAt? c := by
    intro rs; induction rs with
    | nil =>
      intro k nt remT hsum _ hinv c hc
      obtain rfl : k = p.nodes.size := by simp at hsum; exact hsum
      exact hinv c hc
    | cons r rs ih =>
      intro k nt remT hsum hrs hinv
      have hkLt : k < p.nodes.size := by simp at hsum; omega
      have hkU32 : k < 2 ^ 32 := Nat.lt_trans hkLt hnU32
      have hrEq : r = p.nodes[k]'hkLt := by simpa using hrs 0 (Nat.zero_lt_succ _)
      have hhead : encodeChunks NodeRec.toBytesLE (r :: rs) ++ remT =
          r.toBytesLE ++ (encodeChunks NodeRec.toBytesLE rs ++ remT) := by
        rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc]
      rw [List.length_cons, seqFoldK_succ, hhead]
      have hsh :=
        shiftRight_encodeBytes_append r.toBytesLE (encodeChunks NodeRec.toBytesLE rs ++ remT)
      have hland := land_encodeBytes_append r.toBytesLE (encodeChunks NodeRec.toBytesLE rs ++ remT)
      rw [NodeRec.toBytesLE_length, show 8 * recordBytes = 128 from rfl] at hsh hland
      rw [hsh, hland, hrEq,
          evalNatLitValK_eq_natLitAt? M p hsortsAgree litTrie hLitTrie k hkLt (hNodeSortLt k hkLt)]
      refine ih (k + 1) _ remT (by simp at hsum; omega)
        (fun idx hidx => by
          simpa [show k + 1 + idx = k + (idx + 1) by omega] using
            hrs (idx + 1) (Nat.succ_lt_succ hidx))
        (fun c hc => ?_)
      rw [BinTrie.getK_setK none _ hkU32 c nt]
      by_cases hck : c = k
      · subst hck; simp
      · simp [hck, hinv c (by omega)]
  exact hloop p.nodes.toList 0 .empty _ (by simp) (fun _ _ => by simp) (fun _ hc => by omega)

private theorem evalNodeStepK_wf_spec (M : KModel) {b : SizedBytes} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) (hfit : fitsK M b.n = true)
    (hsortsAgree : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (hsymsAgree : ∀ j (hj : j < p.syms.size), (p.syms[j]).kind = .funSym ∧
      (M.syms.get j).dom = (p.symFunSig p.syms[j]).args ∧
      (M.syms.get j).ret = (p.symFunSig p.syms[j]).ret)
    (symsV : Array (SymKind × FunSig)) (hsymSz : symsV.size = p.syms.size)
    (hsymEntry : ∀ idx (h : idx < p.syms.size),
      symsV[idx]? = some ((p.syms[idx]).kind, p.symFunSig p.syms[idx]))
    (hresSz : p.resolvedSorts.size = p.sorts.size)
    (nodesV : Array ValidNodeInfo) (hNodesVSz : nodesV.size = p.nodes.size)
    (hNodeSortLt : ∀ c (hc : c < p.nodes.size), (p.nodes[c]).sortId.toNat < p.sorts.size)
    (poolTrie litTrie : BinTrie Nat) (natTrie : BinTrie (Option Nat))
    (hPoolTrie : ∀ idx (hi : idx < p.pool.size), poolTrie.getK 0 idx = (p.pool[idx]).toNat)
    (hLitTrie : ∀ idx (hi : idx < p.lits.size), litTrie.getK 0 idx = (p.lits[idx]).toNat)
    (hNatTrie : ∀ c (_ : c < p.nodes.size), natTrie.getK none c = p.natLitAt? c)
    (k : Nat) (hkLt : k < p.nodes.size)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M b.n s))))
    (hbelow : ∀ c (hc : c < k),
      nodesV[c]? = some { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none } ∧
      let sid := (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat
      ∃ v : ValK M b.n sid,
        pagedLookup8K none (Nat.shiftRight (Nat.sub k 1) 3) st c = some ⟨sid, v⟩ ∧
        (⟨M.sorts.get sid, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode (M.toModel hd hfit) c VarEnv.empty)
    (hvalidK : validateNodeRec? p.pool p.lits p.resolvedSorts symsV
      (Array.extract nodesV 0 k) (p.nodes[k]'hkLt) = nodesV[k]?) :
    let r := p.nodes[k]'hkLt
    ∃ vK : ValK M b.n r.sortId.toNat,
      evalNodeValK M (prob := b.n) p.sorts.size p.syms.size p.pool.size p.lits.size
        poolTrie litTrie natTrie k (littleEndian r.toBytesLE) st =
        some ⟨r.sortId.toNat, vK⟩ ∧
      nodesV[k]? = some { sort := p.nodeSort k, natLit? := p.natLitAt? k, varSymId? := none } ∧
      (⟨M.sorts.get r.sortId.toNat, vK⟩ : DynVal M.R M.U M.D) =
        p.evalNode (M.toModel hd hfit) k VarEnv.empty := by
  intro r
  let M₀ := M.toModel hd hfit
  let accK := Array.extract nodesV 0 k
  have hkLtV : k < nodesV.size := by omega
  have haccKSz : accK.size = k := by simp [accK, hNodesVSz, Nat.le_of_lt hkLt]
  have haccKGet : ∀ c (hc : c < k),
      accK[c]'(by rw [haccKSz]; exact hc) =
        { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none } := by
    intro c hc
    have hcV : c < nodesV.size := by omega
    have h1 : accK[c]'(by rw [haccKSz]; exact hc) = nodesV[c]'hcV := by simp [accK]
    have h2 := (hbelow c hc).1
    rw [Array.getElem?_eq_getElem hcV, Option.some.injEq] at h2
    exact h1.trans h2
  rw [Array.getElem?_eq_getElem hkLtV] at hvalidK ⊢
  change validateNodeRec? p.pool p.lits p.resolvedSorts symsV accK r =
    some (nodesV[k]'hkLtV) at hvalidK
  rcases rawRecord_fields_of_littleEndian r.toRaw with ⟨hw0, hw1, hw2r, hw3r⟩
  rcases node_w2_unpack r with ⟨hopUnp, harUnp⟩
  have hsidLt : r.sortId.toNat < p.sorts.size := hNodeSortLt k hkLt
  have hsidLtRes : r.sortId.toNat < p.resolvedSorts.size := by omega
  have hvK := hvalidK
  unfold validateNodeRec? at hvK
  simp only [hsidLtRes, ↓reduceDIte, bind, Option.bind] at hvK
  cases hopOpt : NodeOp.ofUInt16? r.op with
  | none => rw [hopOpt] at hvK; simp at hvK
  | some op =>
    rw [hopOpt] at hvK; dsimp only at hvK
    have hopCode : r.op.toNat = op.toUInt16.toNat :=
      (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
    have hdeclSort : M.sorts.get r.sortId.toNat = p.sortOf r.sortId.toNat := hsortsAgree _ hsidLt
    have hresSort : p.resolvedSorts[r.sortId.toNat]'hsidLtRes = p.sortOf r.sortId.toNat := by
      unfold Prob.sortOf; rw [Array.getElem?_eq_getElem hsidLtRes, Option.getD_some]
    have hnodeSortK : p.nodeSort k = p.sortOf r.sortId.toNat := by
      unfold Prob.nodeSort; rw [Array.getElem?_eq_getElem hkLt]
    unfold evalNodeValK NodeRec.toBytesLE
    simp only [ifB_eq_condK, fold_mux4K, fold_mux8K, fold_andK]
    unfold w32 at hw0 hw1 hw2r hw3r; unfold w16 at hopUnp
    rw [hw0, hw1, hw2r, hw3r]; dsimp only [NodeRec.toRaw]
    rw [hopUnp, harUnp]
    have har8 : Nat.beq (Nat.shiftRight r.ar.toUInt16.toNat 3) 0 = true := by cases r.ar <;> rfl
    have hsidB : natLtK r.sortId.toNat p.sorts.size = true := (natLtK_eq_true_iff _ _).mpr hsidLt
    rw [hsidB, har8, show andK true true = true from rfl, condK_true]
    have hpNodeK : p.nodes[k]? = some r := Array.getElem?_eq_getElem hkLt
    have hnotNatLit (hnot : r.ar ≠ .literal ∨ op ≠ .intPos) : p.natLitAt? k = none := by
      unfold Prob.natLitAt?; rw [hpNodeK]; dsimp only [bind, Option.bind]
      rcases hnot with harNe | hopNe
      · have hb : (r.ar != .literal) = true := by
          cases h : r.ar <;> first | (exfalso; exact harNe h) | rfl
        simp [hb]
      · have hopNeU16 : r.op ≠ NodeOp.intPos.toUInt16 := by
          intro heq; rw [heq, NodeOp.ofUInt16?_toUInt16] at hopOpt
          exact hopNe (Option.some.inj hopOpt).symm
        simp [bne_iff_ne.mpr hopNeU16]
    have hpure := evalNodeStepK_pure_helper M hd hfit hsortsAgree hNodeSortLt k hkLt st natTrie
      accK haccKSz haccKGet
      (fun c hc => ⟨hNatTrie c (Nat.lt_trans hc hkLt), (hbelow c hc).2⟩) op hopCode
    have hrDef : p.nodes[k]'hkLt = r := rfl
    rw [hrDef] at hpure
    cases har : r.ar <;> (try rw [har] at hvK; dsimp only at hvK)
    · rw [show ArityCode.inline0.toUInt16.toNat = 0 from rfl, mux8K_0]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad0, hvK⟩; rcases ite_some_eq_some hvK with ⟨htyp, hvK⟩
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hbad0
      have ha0 : Nat.beq r.a0.toNat 0 = true := by rw [Classical.not_not.mp hbad0.1.2]; rfl
      have ha1 : Nat.beq r.a1.toNat 0 = true := by rw [Classical.not_not.mp hbad0.2]; rfl
      rcases hpure [] (fun _ h => by simp at h) [] rfl htyp with ⟨vK, hpack, hevalEqK⟩
      have hnNone := hnotNatLit (Or.inl (by rw [har]; decide))
      dsimp only [KModel.toTheoryModel] at hpack
      rw [ha0, ha1, show andK true true = true from rfl, condK_true, hpack, hnNone]
      exact ⟨vK, rfl, by rw [← hvK, hnodeSortK], hevalEqK⟩
    · rw [show ArityCode.inline1.toUInt16.toNat = 1 from rfl, mux8K_1]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [haccKSz, hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad1, hvK⟩; rcases ite_some_eq_some hvK with ⟨htyp, hvK⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or] at hbad1
      have hc0 : r.a0.toNat < k := Nat.lt_of_not_le hbad1.1.2
      have ha1 : Nat.beq r.a1.toNat 0 = true := by rw [Classical.not_not.mp hbad1.2]; rfl
      rcases (hbelow r.a0.toNat hc0).2 with ⟨v0, htbl0, hval0⟩
      rcases hpure [r.a0.toNat] (fun c hc => by simp at hc; subst hc; exact hc0)
        [⟨M.sorts.get (p.nodes[r.a0.toNat]'(by omega)).sortId.toNat, v0⟩]
        (by dsimp only [List.map]; rw [hval0]; rfl) htyp with ⟨vK, hpack, hevalEqK⟩
      have hnNone := hnotNatLit (Or.inl (by rw [har]; decide))
      rw [(natLtK_eq_true_iff _ _).mpr hc0, ha1, show andK true true = true from rfl,
          condK_true, htbl0, hnNone, dite_true_eq hc0]
      dsimp only [KModel.toModel, KModel.toTheoryModel] at hpack hevalEqK hval0 ⊢; rw [hpack]
      exact ⟨vK, rfl, by rw [← hvK, hnodeSortK], by rw [hevalEqK, ← hval0]⟩
    · rw [show ArityCode.inline2.toUInt16.toNat = 2 from rfl, mux8K_2]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [haccKSz, hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad2, hvK⟩; rcases ite_some_eq_some hvK with ⟨htyp, hvK⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad2
      have hc0 : r.a0.toNat < k := Nat.lt_of_not_le hbad2.1.2
      have hc1 : r.a1.toNat < k := Nat.lt_of_not_le hbad2.2
      rcases (hbelow r.a0.toNat hc0).2 with ⟨v0, htbl0, hval0⟩
      rcases (hbelow r.a1.toNat hc1).2 with ⟨v1, htbl1, hval1⟩
      rcases hpure [r.a0.toNat, r.a1.toNat]
        (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> assumption)
        [⟨M.sorts.get (p.nodes[r.a0.toNat]'(by omega)).sortId.toNat, v0⟩,
         ⟨M.sorts.get (p.nodes[r.a1.toNat]'(by omega)).sortId.toNat, v1⟩]
        (by dsimp only [List.map]; rw [hval0, hval1]; rfl) htyp with ⟨vK, hpack, hevalEqK⟩
      have hnNone := hnotNatLit (Or.inl (by rw [har]; decide))
      rw [(natLtK_eq_true_iff _ _).mpr hc0, (natLtK_eq_true_iff _ _).mpr hc1,
          show andK true true = true from rfl, condK_true, htbl0, htbl1, hnNone,
          dite_true_eq hc0, dite_true_eq hc1]
      dsimp only [KModel.toModel, KModel.toTheoryModel] at hpack hevalEqK hval0 hval1 ⊢; rw [hpack]
      exact ⟨vK, rfl, by rw [← hvK, hnodeSortK], by rw [hevalEqK, ← hval0, ← hval1]⟩
    · rw [show ArityCode.pooled.toUInt16.toNat = 3 from rfl, mux8K_3]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [haccKSz, hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad3, hvK⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad3
      have hpoolLe : r.a0.toNat + r.a1.toNat ≤ p.pool.size := Nat.le_of_not_lt hbad3.2
      cases hextr : extractPoolChildren? p.pool k r.a0.toNat r.a1.toNat with
      | none => rw [hextr] at hvK; simp at hvK
      | some children =>
        rw [hextr] at hvK; dsimp only at hvK; rcases ite_some_eq_some hvK with ⟨htyp, hvK⟩
        have hnoV : ∀ c (hc : c < accK.size), (accK[c]'hc).varSymId? = none :=
          fun c hc => by rw [haccKGet c (by simpa [haccKSz] using hc)]
        have hnotBinder (hB : op = .forallOp ∨ op = .existsOp) : False := by
          rcases hB with rfl | rfl <;> (
            unfold checkOpTypingB at htyp; by_cases h2 : children.length < 2
            · simp [h2] at htyp
            · simp only [h2, ↓reduceIte] at htyp
              cases hsp : splitInitLast? children with
              | none => rw [hsp] at htyp; simp at htyp
              | some sp =>
                rcases sp with ⟨vns, bn⟩; rw [hsp] at htyp; dsimp only at htyp
                cases hne : vns.isEmpty with
                | true => simp [hne] at htyp
                | false =>
                  rw [allVarSymNodesB_false_of_noVar accK hnoV vns
                        (List.isEmpty_eq_false_iff.mp hne)] at htyp; simp at htyp)
        have hnotFa : (op == .forallOp) = false :=
          Bool.eq_false_iff.mpr fun h => hnotBinder (Or.inl (nodeOp_eq_of_beq (Or.inl rfl) h))
        have hnotEx : (op == .existsOp) = false :=
          Bool.eq_false_iff.mpr fun h =>
            hnotBinder (Or.inr (nodeOp_eq_of_beq (Or.inr (Or.inl rfl)) h))
        rcases collectPoolChildrenK_eq M hd hfit poolTrie hPoolTrie st k
          (Nat.le_of_lt hkLt) (fun c hc => (hbelow c hc).2)
          r.a1.toNat r.a0.toNat children hpoolLe hextr with ⟨bcs, hbcs, hmapVal, hallLt, hcolEq⟩
        have hvalsMapEq :
            (bcs.map fun ⟨c, _⟩ => (p.evalNode M₀ c VarEnv.empty : DynVal M.R M.U M.D)) =
            children.map (fun c => (p.evalNode M₀ c VarEnv.empty : DynVal M.R M.U M.D)) := by
          rw [← hmapVal, List.map_map]; rfl
        rcases hpure children hallLt
          (bcs.map fun ⟨c, _⟩ => (p.evalNode M₀ c VarEnv.empty : DynVal M.R M.U M.D))
          hvalsMapEq htyp with ⟨vK, hpack, hevalEqK⟩
        have hnNone := hnotNatLit (Or.inl (by rw [har]; decide))
        have hpoolLeB : natLeK (Nat.add r.a0.toNat r.a1.toNat) p.pool.size = true :=
          (natLeK_eq_true_iff _ _).mpr hpoolLe
        rw [hpoolLeB, condK_true, hcolEq, hbcs, hnotFa, hnotEx, hnNone]
        dsimp only [M₀, KModel.toModel, KModel.toTheoryModel] at hpack ⊢; rw [hpack]
        exact ⟨vK, rfl, by rw [← hvK, hnodeSortK], by rw [hmapVal]; exact hevalEqK⟩
    · rw [show ArityCode.literal.toUInt16.toNat = 4 from rfl, mux8K_4]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad4, hvK⟩
      have hlitLe : r.a0.toNat + r.a1.toNat ≤ p.lits.size := Nat.le_of_not_lt hbad4
      have hlitLeB : natLeK (Nat.add r.a0.toNat r.a1.toNat) p.lits.size = true :=
        (natLeK_eq_true_iff _ _).mpr hlitLe
      rw [hlitLeB, condK_true]
      cases hlimbs : extractLitLimbs? p.lits r.a0.toNat r.a1.toNat with
      | none => rw [hlimbs] at hvK; simp at hvK
      | some limbs =>
        rw [hlimbs] at hvK; dsimp only at hvK
        rcases limbsToNatK_and_extract_eq litTrie p.lits hLitTrie hlimbs with
          ⟨hnatLimbs, hextrLimbs, _⟩
        cases op <;> simp only at hvK <;> try (simp at hvK; done)
        · rcases ite_some_eq_some hvK with ⟨hc, hvK⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hnatAtK : p.natLitAt? k = some (limbsToNat limbs) := by
            unfold Prob.natLitAt?; rw [hpNodeK]; dsimp only [bind, Option.bind]
            rw [har, UInt16.toNat_inj.mp hopCode, hc.1]
            have harNeF : (ArityCode.literal != .literal) = false := rfl
            simp [harNeF, bne_self_eq_false, Nat.not_lt.mpr hlitLe, hlimbs, hc.2]
          rcases pack_cast_eq M b.n r.sortId.toNat (hdeclSort.trans hc.1)
            ((limbsToNat limbs : Nat) : Int) with ⟨hpEq, hdEq⟩
          rw [hopCode]; simp only [NodeOp.toUInt16, UInt16.reduceToNat, Nat.beq_refl, condK_true]
          rw [hnatLimbs, hnatAtK, hpEq]; exact ⟨_, rfl, by rw [← hvK, hnodeSortK, hc.1], hdEq⟩
        · rcases ite_some_eq_some hvK with ⟨hc, hvK⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases pack_cast_eq M b.n r.sortId.toNat (hdeclSort.trans hc.1.1)
            (-((limbsToNat limbs : Nat) : Int)) with ⟨hpEq, hdEq⟩
          rw [hopCode]
          simp only [NodeOp.toUInt16, UInt16.reduceToNat, Nat.beq_refl, nat_beq_sz, nat_beq_ss,
            condK_true, condK_false]
          rw [hnatLimbs, hpEq, hnotNatLit (Or.inr (by decide))]
          exact ⟨_, rfl, by rw [← hvK, hnodeSortK, hc.1.1], hdEq⟩
        · cases hsBv : p.sortOf r.sortId.toNat <;> rw [hsBv] at hvK <;> try (simp at hvK; done)
          rename_i w; rcases ite_some_eq_some hvK with ⟨_, hvK⟩
          have hdeclBv : M.sorts.get r.sortId.toNat = .bv w := hdeclSort.trans hsBv
          rcases pack_cast_eq M b.n r.sortId.toNat hdeclBv
            (BitVec.ofNat w (limbsToNat limbs)) with ⟨hpEq, hdEq⟩
          rw [hopCode]
          simp only [NodeOp.toUInt16, UInt16.reduceToNat, Nat.beq_refl, nat_beq_sz, nat_beq_ss,
            condK_true, condK_false]
          rw [hnatLimbs, hnotNatLit (Or.inr (by decide)), hnodeSortK, hsBv]
          dsimp only [M₀, KModel.toModel]
          refine ⟨_, ?_, by rw [← hvK], hdEq⟩
          rw [← hpEq]; congr 1; rw [hdeclBv]
        · rcases ite_some_eq_some hvK with ⟨hc, hvK⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hc
          rcases hc with ⟨hsStr, cs, hcs⟩
          rcases pack_cast_eq M b.n r.sortId.toNat (hdeclSort.trans hsStr) cs with ⟨hpEq, hdEq⟩
          rw [hopCode]
          simp only [NodeOp.toUInt16, UInt16.reduceToNat, Nat.beq_refl, nat_beq_sz, nat_beq_zs,
            nat_beq_ss, condK_true, condK_false]
          rw [hextrLimbs, hcs, hnotNatLit (Or.inr (by decide))]
          dsimp only [M₀, KModel.toModel]; rw [hpEq]; dsimp only [Option.getD]
          exact ⟨_, rfl, by rw [← hvK, hnodeSortK, hsStr], hdEq⟩
        · rcases ite_some_eq_some hvK with ⟨hc, hvK⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hc
          rcases hc with ⟨hsReal, q, hq⟩; letI : RealField M.R := M.realField
          rcases pack_cast_eq M b.n r.sortId.toNat (hdeclSort.trans hsReal)
            (RealField.ofRat (R := M.R) q) with ⟨hpEq, hdEq⟩
          rw [hopCode]
          simp only [NodeOp.toUInt16, UInt16.reduceToNat, Nat.beq_refl, nat_beq_sz, nat_beq_ss,
            condK_true, condK_false]
          rw [hextrLimbs, hq, hnotNatLit (Or.inr (by decide))]
          dsimp only [M₀, KModel.toModel]; rw [hpEq]; dsimp only [Option.getD]
          exact ⟨_, rfl, by rw [← hvK, hnodeSortK, hsReal], hdEq⟩
    · rw [show ArityCode.symRef.toUInt16.toNat = 5 from rfl, mux8K_5]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad5, hvK1⟩; simp only [Bool.or_eq_true, not_or] at hbad5
      have hopSym : op = .symRef := nodeOp_eq_of_not_bne (Or.inr (Or.inr (Or.inl rfl))) hbad5.1
      have ha1Zero : r.a1 = 0 := Classical.not_not.mp (mt bne_iff_ne.mpr hbad5.2); subst hopSym
      by_cases hSymV : r.a0.toNat < symsV.size
      · simp only [hSymV, ↓reduceDIte] at hvK1
        have hSymP : r.a0.toNat < p.syms.size := by rw [← hsymSz]; exact hSymV
        rcases hsymsAgree r.a0.toNat hSymP with ⟨hkindFun, hdomEq, hretEq⟩
        have hse : symsV[r.a0.toNat]'hSymV = (.funSym, p.symFunSig p.syms[r.a0.toNat]) := by
          have h1 := hsymEntry r.a0.toNat hSymP
          rw [Array.getElem?_eq_getElem hSymV, hkindFun, Option.some.injEq] at h1; exact h1
        rw [hse] at hvK1; dsimp only at hvK1; rcases ite_some_eq_some hvK1 with ⟨hfsOk, hvK2⟩
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hfsOk
        have har0 : (p.syms[r.a0.toNat]'hSymP).arity = 0 := by
          have hlen0 := congrArg List.length hfsOk.1
          simp only [Prob.symFunSig, List.length_map, List.length_range, List.length_nil] at hlen0
          exact UInt32.toNat_inj.mp hlen0
        have hretM : (M.syms.get r.a0.toNat).ret = M.sorts.get r.sortId.toNat := by
          rw [hretEq, hfsOk.2, hdeclSort]
        have ha1B : Nat.beq r.a1.toNat 0 = true := by rw [ha1Zero]; rfl
        rw [hopCode, show NodeOp.symRef.toUInt16.toNat = 0 from rfl,
            show Nat.beq 0 0 = true from rfl, ha1B, (natLtK_eq_true_iff _ _).mpr hSymP,
            show andK true (andK true true) = true from rfl, condK_true,
            castDynArgsFast?_eq_castDynArgs?, hnotNatLit (Or.inl (by rw [har]; decide))]
        rcases (show ∃ av : ArgsVal M.R M.U M.D (M.syms.get r.a0.toNat).dom,
            castDynArgs? (M.syms.get r.a0.toNat).dom [] = some av by
          rw [hdomEq.trans hfsOk.1]; exact ⟨.nil, rfl⟩) with ⟨argsVal, hargsVal⟩
        have htoM := toModel_symApply_eq M hd hfit hSymP hdomEq hretEq [] hargsVal
        have hopNeF : (NodeOp.symRef != .symRef || r.a1 != 0) = false := by rw [ha1Zero]; rfl
        simp only [hopNeF, Bool.false_eq_true, ↓reduceIte, hSymP, ↓reduceDIte, har0,
          bne_self_eq_false, hkindFun, show (SymKind.funSym == .varSym) = false from rfl,
          show (SymKind.funSym == .funSym) = true from rfl]
        rcases pack_cast_eq M b.n r.sortId.toNat hretM.symm
          (FunVal.apply (M.syms.get r.a0.toNat).interp argsVal) with ⟨hpEq, hdEq⟩
        rw [hargsVal]; dsimp only [M₀, KModel.toModel]
        dsimp only [KModel.toModel, Option.bind] at htoM; rw [hpEq, htoM]
        exact ⟨_, rfl, by rw [← hvK2, hnodeSortK]; rfl, hdEq⟩
      · simp [hSymV] at hvK1
    · rw [show ArityCode.symApp.toUInt16.toNat = 6 from rfl, mux8K_6]
      dsimp only [M₀, KModel.toModel, KModel.toTheoryModel]
      rw [Prob.evalNode_eq]; unfold evalNodeStep
      simp only [hpNodeK, bind, Option.bind, hopOpt, har]; rw [haccKSz, hresSort] at hvK
      rcases ite_none_eq_some hvK with ⟨hbad6, hvK1⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad6
      have hopApp : op = .symApp :=
        nodeOp_eq_of_not_bne (Or.inr (Or.inr (Or.inr rfl))) hbad6.1.1
      have ha1Ge2 : 2 ≤ r.a1.toNat := Nat.le_of_not_lt hbad6.1.2
      have hpoolLe : r.a0.toNat + r.a1.toNat ≤ p.pool.size := Nat.le_of_not_lt hbad6.2
      have hoffLt : r.a0.toNat < p.pool.size := by omega
      subst hopApp; simp only [hoffLt, ↓reduceDIte] at hvK1
      let symId := (p.pool[r.a0.toNat]'hoffLt).toNat
      by_cases hSymV : symId < symsV.size
      · simp only [symId, hSymV, ↓reduceDIte] at hvK1
        have hSymP : symId < p.syms.size := by rw [← hsymSz]; exact hSymV
        rcases hsymsAgree symId hSymP with ⟨hkindFun, hdomEq, hretEq⟩
        let fs := p.symFunSig (p.syms[symId]'hSymP)
        have hse : symsV[symId]'hSymV = (.funSym, fs) := by
          have h1 := hsymEntry symId hSymP
          rw [Array.getElem?_eq_getElem hSymV, hkindFun, Option.some.injEq] at h1; exact h1
        rw [hse] at hvK1; dsimp only at hvK1; rcases ite_none_eq_some hvK1 with ⟨hfsBad, hvK2⟩
        cases hextr : extractPoolChildren? p.pool k (r.a0.toNat + 1) (r.a1.toNat - 1) with
        | none => rw [hextr] at hvK2; simp at hvK2
        | some argIds =>
          rw [hextr] at hvK2; dsimp only at hvK2; rcases ite_some_eq_some hvK2 with ⟨hmatch, hvK3⟩
          rcases collectPoolChildrenK_eq M hd hfit poolTrie hPoolTrie st k
            (Nat.le_of_lt hkLt) (fun c hc => (hbelow c hc).2)
            (r.a1.toNat - 1) (r.a0.toNat + 1) argIds (by omega) hextr with
            ⟨bArgs, hbArgs, hmapVal, _, hcolEq⟩
          let vals := bArgs.map fun ⟨c, _⟩ => p.evalNode M₀ c VarEnv.empty
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hfsBad
          have hretM : (M.syms.get symId).ret = M.sorts.get r.sortId.toNat := by
            rw [hretEq]; exact (Classical.not_not.mp hfsBad.2).trans hdeclSort.symm
          have hcastArgs : ∃ argsVal : ArgsVal M.R M.U M.D (M.syms.get symId).dom,
              castDynArgs? (M.syms.get symId).dom vals = some argsVal := by
            rw [hdomEq]; rw [← hmapVal] at hmatch
            exact symAppArgsMatch_castDynArgs? M hd hfit hsortsAgree hNodeSortLt k hkLt
              accK haccKSz haccKGet
              (fun c hc => by rcases (hbelow c hc).2 with ⟨_, _, hvcEq⟩; rw [← hvcEq])
              bArgs _ hmatch
          rcases hcastArgs with ⟨argsVal, hargsVal⟩
          have hcolEq' : collectPoolChildrenK M poolTrie st (Nat.shiftRight (Nat.sub k 1) 3) k
              (Nat.sub r.a1.toNat 1) (Nat.add r.a0.toNat 1) =
              some (argIds, bArgs.map fun ⟨c, _⟩ => p.evalNode M₀ c VarEnv.empty) := hcolEq
          rw [hopCode, show NodeOp.symApp.toUInt16.toNat = 1 from rfl, nat_add_eq,
              (natLeK_eq_true_iff _ _).mpr ha1Ge2, (natLeK_eq_true_iff _ _).mpr hpoolLe,
              show andK (Nat.beq 1 1) (andK true true) = true from rfl, condK_true,
              hPoolTrie _ hoffLt, (natLtK_eq_true_iff _ _).mpr hSymP, condK_true, hcolEq',
              hnotNatLit (Or.inl (by rw [har]; decide))]
          dsimp only [M₀, KModel.toModel]; rw [castDynArgsFast?_eq_castDynArgs?]
          have htoM := toModel_symApply_eq M hd hfit hSymP hdomEq hretEq vals hargsVal
          have hbadRhsF : (NodeOp.symApp != .symApp || decide (r.a1.toNat < 2) ||
              decide (r.a0.toNat + r.a1.toNat > p.pool.size)) = false := by
            simp [show (NodeOp.symApp != .symApp) = false from rfl, Nat.not_lt.mpr ha1Ge2,
              Nat.not_lt.mpr hpoolLe]
          simp only [hbadRhsF, Bool.false_eq_true, ↓reduceIte, hoffLt, ↓reduceDIte, hbArgs]
          rcases pack_cast_eq M b.n r.sortId.toNat hretM.symm
            (FunVal.apply (M.syms.get symId).interp argsVal) with ⟨hpEq, hdEq⟩
          dsimp only [symId, vals, M₀, KModel.toModel, Option.bind]
            at hSymP hargsVal htoM hpEq hdEq ⊢
          simp only [hSymP, ↓reduceDIte]; rw [hargsVal]; dsimp only; rw [hpEq, htoM]
          exact ⟨_, rfl, by rw [← hvK3, hnodeSortK], hdEq⟩
      · simp [symId, hSymV] at hvK1

/-- **Core Bottom-Up DAG Evaluation Theorem (`<= std3`)**: every node `i < p.nodes.size` evaluates
in `evalNodesK M b.n` to `some ⟨(p.nodes[i]).sortId.toNat, v⟩` matching `p.evalNode`. -/
theorem evalNodesK_get_eq_evalNode (b : SizedBytes) (hv : b.Valid) {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf)
    (M : KModel) (hfit : fitsK M b.n = true) :
    ∀ i (hi : i < p.nodes.size),
      ∃ v : ValK M b.n (p.nodes[i]'hi).sortId.toNat,
        (evalNodesK M b.n).getK none i = some ⟨(p.nodes[i]'hi).sortId.toNat, v⟩ ∧
        (⟨M.sorts.get (p.nodes[i]'hi).sortId.toNat, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode (M.toModel hd hfit) i VarEnv.empty := by
  let M₀ := M.toModel hd hfit
  rcases fitsK_sound b hv hd M hfit with ⟨hsortsAgree, hsymsAgree⟩
  rcases eq_append_of_splitIn0 hd with ⟨hwfFrame, _, hcat⟩
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    simpa [SizedBytes.ofList, ← hcat] using
      (congrArg SizedBytes.n (SizedBytes.ofList_toList hv)).symm
  rcases prob_sections_encodeBytes hwfFrame rom with
    ⟨_, _, _, hwords, _, _, hNodeS, hPoolS, hLitS, _, _⟩
  rcases hdr_offsets_eq_layout hwfFrame rom with ⟨_, hNodeOff, hPoolOff, hLitOff, _, _, _, _⟩
  have hwfB := hwfFrame; unfold Prob.WellFramed Prob.wellFramedB at hwfB
  simp only [Bool.and_eq_true, beq_iff_eq] at hwfB
  rcases hwfB with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSortsSz⟩, hSymsSz⟩, hNodesSz⟩, hPoolSz⟩, hLitSz⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases validateProbTables?_of_wf hwf with
    ⟨symsV, nodesV, _, _, _, hresSz, _, hsymSz, hsymSpec, hnodTab, _, _⟩
  have hSymAllFun : ∀ k : Nat,
      symsV[k]? = (symsV[k]?).map fun (e : SymKind × FunSig) => (.funSym, e.2) := by
    intro k; by_cases hk : k < symsV.size
    · rw [(hsymSpec k (by omega)).2.2.2.2.2, (hsymsAgree k (by omega)).1]; rfl
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  rcases validateNodeTable?_step_inv symsV hSymAllFun nodesV p.nodes.toList #[] hnodTab
    (fun _ hc => by simp at hc) with ⟨_, hNodesVSz, _, hNodeStepV⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hNodesVSz hNodeStepV
  have hNodeSortLt : ∀ c (hc : c < p.nodes.size), (p.nodes[c]).sortId.toNat < p.sorts.size := by
    intro c hc; have hstep := hNodeStepV c hc
    rw [Array.getElem_toList, Array.getElem?_eq_getElem (by omega)] at hstep
    have h1 := (validateNodeRec?_noVar hSymAllFun hstep).1; omega
  intro iStar hiStar; have hnNodesPos : p.nodes.size ≠ 0 := by omega
  let hdr := probHdrBitsK (encodeBytes (p.toBytes ++ rom))
  have hw2 : hdrWordK hdr 2 = p.sorts.size := (hwords 2 (by decide)).trans hSortsSz.symm
  have hw3 : hdrWordK hdr 3 = p.syms.size := (hwords 3 (by decide)).trans hSymsSz.symm
  have hw4 : hdrWordK hdr 4 = p.nodes.size := (hwords 4 (by decide)).trans hNodesSz.symm
  have hw5 : hdrWordK hdr 5 = p.pool.size := (hwords 5 (by decide)).trans hPoolSz.symm
  have hw6 : hdrWordK hdr 6 = p.lits.size := (hwords 6 (by decide)).trans hLitSz.symm
  let poolTrie : BinTrie Nat := condK (Nat.beq p.pool.size 0) .empty (buildU32TrieK p.pool.size
    (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.poolOff)))
  let litTrie : BinTrie Nat := condK (Nat.beq p.lits.size 0) .empty (buildU64TrieK p.lits.size
    (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.litOff)))
  let nodeStream := Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.nodeOff)
  let natTrie := buildNatLitTrieK M p.sorts.size p.nodes.size p.lits.size litTrie nodeStream
  have hPoolTrieGet : ∀ idx (hidx : idx < p.pool.size),
      poolTrie.getK 0 idx = (p.pool[idx]'hidx).toNat := by
    intro idx hidx; dsimp only [poolTrie]; simp only [List.append_assoc] at hPoolS
    rw [(nat_beq_false_iff _ _).mpr (by omega), condK_false, hPoolS]
    exact buildU32TrieK_get p.pool _ (by rw [hPoolSz]; exact p.header.nPool.toBitVec.isLt) hidx
  have hLitTrieGet : ∀ idx (hidx : idx < p.lits.size),
      litTrie.getK 0 idx = (p.lits[idx]'hidx).toNat := by
    intro idx hidx; dsimp only [litTrie]; simp only [List.append_assoc] at hLitS
    rw [(nat_beq_false_iff _ _).mpr (by omega), condK_false, hLitS]
    exact buildU64TrieK_get p.lits _ (by rw [hLitSz]; exact p.header.nLit.toBitVec.isLt) hidx
  let tailNodes :=
    encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
    encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
    encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
    encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
    encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom
  have hNatTrieGet : ∀ c (_ : c < p.nodes.size), natTrie.getK none c = p.natLitAt? c := by
    intro c hc; dsimp only [natTrie, nodeStream]
    have hns : Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.nodeOff) =
        encodeBytes (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
          tailNodes) := by simpa only [tailNodes, List.append_assoc] using hNodeS
    rw [hns]
    exact buildNatLitTrieK_get M p tailNodes
      (by rw [hNodesSz]; exact p.header.nNodes.toBitVec.isLt)
      hsortsAgree hNodeSortLt litTrie hLitTrieGet c hc
  let stepFn := evalNodeStepK M (prob := b.n) p.sorts.size p.syms.size p.pool.size p.lits.size
    poolTrie litTrie natTrie
  have hnU32 : p.nodes.size < 2 ^ 32 := by rw [hNodesSz]; exact p.header.nNodes.toBitVec.isLt
  have hevalEq : evalNodesK M b.n = unpageState8K none p.nodes.size
      (seqFoldK stepFn 128 (2 ^ 128 - 1) p.nodes.toList.length 0
        (encodeBytes (encodeChunks NodeRec.toBytesLE p.nodes.toList ++
          (zeroPadBytes (p.nodes.toList.length * recordBytes) ++ tailNodes))) .empty) := by
    have hhdrB : probHdrBitsK b.n = hdr := by rw [hbn]
    have hshP : Nat.shiftRight b.n (Nat.mul 8 (poolOffBytesOfHdrK hdr)) =
        Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.poolOff) := by
      rw [hbn, hPoolOff]; rfl
    have hshL : Nat.shiftRight b.n (Nat.mul 8 (litOffBytesOfHdrK hdr)) =
        Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.litOff) := by
      rw [hbn, hLitOff]; rfl
    have hshN : Nat.shiftRight b.n (Nat.mul 8 (nodeOffBytesOfHdrK hdr)) = nodeStream := by
      rw [hbn, hNodeOff]; rfl
    have hNodesLt : p.nodes.size ≤ 2 ^ 33 := Nat.le_of_lt (Nat.lt_trans hnU32 (by decide))
    have hNodesB : Nat.beq p.nodes.size 0 = false := (nat_beq_false_iff _ _).mpr hnNodesPos
    unfold evalNodesK; dsimp only
    rw [hhdrB, hw2, hw3, hw4, hw5, hw6, hNodesB]
    dsimp only
    rw [hshP, hshL, hshN]
    change unpageState8K none p.nodes.size
      (dacFoldK stepFn 128 mask128K p.nodes.size nodeStream .empty) = _
    congr 1; dsimp only [nodeStream]
    rw [hNodeS, dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) rfl hNodesLt,
        show mask128K = 2 ^ 128 - 1 from rfl,
        show encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList =
          encodeChunks NodeRec.toBytesLE p.nodes.toList ++
            zeroPadBytes (p.nodes.toList.length * recordBytes) from rfl]
    simp only [Array.length_toList, tailNodes, List.append_assoc]
  have hMainLoop : ∀ (rs : List NodeRec) (k : Nat)
      (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M b.n s)))) (remTail : List UInt8)
      (_ : k + rs.length = p.nodes.size), Paged8Wf k st →
      (∀ idx (_ : idx < rs.length), rs[idx] = p.nodes[k + idx]'(by omega)) →
      (∀ c (hc : c < k),
        nodesV[c]? = some { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none } ∧
        let sid := (p.nodes[c]'(by omega)).sortId.toNat
        ∃ v : ValK M b.n sid,
          pagedLookup8K none (Nat.shiftRight (Nat.sub k 1) 3) st c = some ⟨sid, v⟩ ∧
          (⟨M.sorts.get sid, v⟩ : DynVal M.R M.U M.D) = p.evalNode M₀ c VarEnv.empty) →
      ∀ c (hc : c < p.nodes.size), ∃ v : ValK M b.n (p.nodes[c]'hc).sortId.toNat,
        (unpageState8K none p.nodes.size (seqFoldK stepFn 128 (2 ^ 128 - 1) rs.length k
          (encodeBytes (encodeChunks NodeRec.toBytesLE rs ++ remTail)) st)).getK none c =
          some ⟨(p.nodes[c]'hc).sortId.toNat, v⟩ ∧
        (⟨M.sorts.get (p.nodes[c]'hc).sortId.toNat, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode M₀ c VarEnv.empty := by
    intro rs; induction rs with
    | nil =>
      intro k st remTail hsum hwfSt _ hinv c hc
      obtain rfl : k = p.nodes.size := by simp at hsum; exact hsum
      dsimp only [List.length_nil]
      rw [seqFoldK_zero, paged8_unpage_eq_lookup none hwfSt hnNodesPos (Nat.le_of_lt hnU32) hc]
      exact (hinv c hc).2
    | cons r rs ih =>
      intro k st remTail hsum hwfSt hrsEq hbelow
      have hkLt : k < p.nodes.size := by simp at hsum; omega
      have hkU32 : k < 2 ^ 32 := Nat.lt_trans hkLt hnU32
      have hrEq : r = p.nodes[k]'hkLt := by simpa using hrsEq 0 (Nat.zero_lt_succ _)
      have hhead : encodeChunks NodeRec.toBytesLE (r :: rs) ++ remTail =
          r.toBytesLE ++ (encodeChunks NodeRec.toBytesLE rs ++ remTail) := by
        rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc]
      rw [List.length_cons, seqFoldK_succ, hhead]
      have hsh :=
        shiftRight_encodeBytes_append r.toBytesLE (encodeChunks NodeRec.toBytesLE rs ++ remTail)
      have hland :=
        land_encodeBytes_append r.toBytesLE (encodeChunks NodeRec.toBytesLE rs ++ remTail)
      rw [NodeRec.toBytesLE_length, show 8 * recordBytes = 128 from rfl] at hsh hland
      rw [hsh, hland, hrEq]
      have hvalidK : validateNodeRec? p.pool p.lits p.resolvedSorts symsV
          (Array.extract nodesV 0 k) (p.nodes[k]'hkLt) = nodesV[k]? := by
        simpa [Array.getElem_toList] using hNodeStepV k hkLt
      rcases evalNodeStepK_wf_spec M hd hfit hsortsAgree hsymsAgree symsV hsymSz
        (fun idx h => (hsymSpec idx h).2.2.2.2.2) hresSz nodesV hNodesVSz hNodeSortLt
        poolTrie litTrie natTrie hPoolTrieGet hLitTrieGet hNatTrieGet k hkLt st hbelow hvalidK with
        ⟨vK, hvalNext, hnodeVK, hvalK⟩
      have hstepEq : stepFn k (littleEndian (p.nodes[k]'hkLt).toBytesLE) st =
          pagedPush8K none (some ⟨(p.nodes[k]'hkLt).sortId.toNat, vK⟩) k st := by
        dsimp only [stepFn, evalNodeStepK]; rw [hvalNext]
      rw [hstepEq]
      refine ih (k + 1) _ remTail (by simp at hsum; omega) (paged8_push_wf none _ hwfSt)
        (fun idx hidx => by
          simpa [show k + 1 + idx = k + (idx + 1) by omega] using
            hrsEq (idx + 1) (Nat.succ_lt_succ hidx))
        (fun c hc => ?_)
      have hsub : Nat.sub (k + 1) 1 = k := rfl
      by_cases hck : c < k
      · have hcNe : c ≠ k := by omega
        rcases hbelow c hck with ⟨hnvC, vc, htblC, hvalC⟩
        exact ⟨hnvC, vc,
          by rw [hsub, paged8_lookup_push none _ hwfSt hkU32 hc]; simp [hcNe]; exact htblC, hvalC⟩
      · obtain rfl : c = k := by omega
        exact ⟨hnodeVK, vK, by rw [hsub, paged8_lookup_push none _ hwfSt hkU32 hc]; simp, hvalK⟩
  rw [hevalEq]
  exact hMainLoop p.nodes.toList 0 .empty
    (zeroPadBytes (p.nodes.toList.length * recordBytes) ++ tailNodes)
    (by simp) paged8_zero_wf (fun _ _ => by simp) (fun _ hc => by omega) iStar hiStar

/-! ## 3. Top-Level `assertsK_iff` and `cpc_refute` Theorems (`<= std3`) -/

private theorem optRec_conj_iff (P : Prop) (acc : Option Prop) :
    Option.rec True (fun Q => Q) (Option.rec (some P) (fun tail => some (P ∧ tail)) acc) ↔
      (P ∧ Option.rec True (fun Q => Q) acc) := by cases acc <;> simp
private theorem valAsProp_eq_dynHolds {R : Type} {U D : Nat → Type}
    (σ : SmtSort) (v : Value R U D σ) : valAsProp σ v = dynHolds ⟨σ, v⟩ := by cases σ <;> rfl

private theorem seqFoldRight_conj_iff (b : SizedBytes) (hv : b.Valid) {p : Prob}
    {rom : List UInt8} (hd : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf)
    (M : KModel) (hfit : fitsK M b.n = true)
    (nodesV : Array ValidNodeInfo) (hNodesVSz : nodesV.size = p.nodes.size) :
    ∀ (xs : List TermId) (tail : List UInt8) (idx : Nat),
      allBoolNodeIdsB nodesV xs = true →
      (Option.rec True (fun P => P)
        (seqFoldRightK (conjStepK M (evalNodesK M b.n)) 32 4294967295 xs.length idx
          (encodeBytes (encodeChunks u32ToBytesLE xs ++ tail)) none) ↔
        ∀ tid ∈ xs, tid.toNat < p.nodes.size ∧
          dynHolds (p.evalTerm (M.toModel hd hfit) tid)) := by
  intro xs; induction xs with
  | nil => intro tail idx _; rw [List.length_nil, seqFoldRightK_zero]; simp
  | cons tid rest ih =>
    intro tail idx hbool; unfold allBoolNodeIdsB at hbool
    simp only [List.all_cons, Bool.and_eq_true] at hbool; rcases hbool with ⟨htidB, hrestB⟩
    have htidLtV : tid.toNat < nodesV.size := by
      by_cases hlt : tid.toNat < nodesV.size <;> first | exact hlt | (simp [hlt] at htidB)
    have htidLt : tid.toNat < p.nodes.size := by omega
    have hhead : encodeChunks u32ToBytesLE (tid :: rest) ++ tail =
        u32ToBytesLE tid ++ (encodeChunks u32ToBytesLE rest ++ tail) := by
      rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc]
    rw [List.length_cons, seqFoldRightK_succ, hhead]
    have hsh : Nat.shiftRight
        (encodeBytes (u32ToBytesLE tid ++ (encodeChunks u32ToBytesLE rest ++ tail))) 32 =
        encodeBytes (encodeChunks u32ToBytesLE rest ++ tail) := by
      simpa [u32ToBytesLE_length] using
        shiftRight_encodeBytes_append (u32ToBytesLE tid) (encodeChunks u32ToBytesLE rest ++ tail)
    have hland : Nat.land
        (encodeBytes (u32ToBytesLE tid ++ (encodeChunks u32ToBytesLE rest ++ tail)))
        4294967295 = tid.toNat := by
      simpa [u32ToBytesLE_length, littleEndian_u32ToBytesLE] using
        land_encodeBytes_append (u32ToBytesLE tid) (encodeChunks u32ToBytesLE rest ++ tail)
    rw [hsh, hland]; unfold conjStepK; dsimp only; rw [optRec_conj_iff]
    rcases evalNodesK_get_eq_evalNode b hv hd hwf M hfit tid.toNat htidLt with ⟨v, hget, hval⟩
    rw [hget]; dsimp only [entryHoldsK]; rw [valAsProp_eq_dynHolds, hval]
    have hrec := ih tail (idx + 1) hrestB
    refine ⟨fun ⟨h0, hrest⟩ t ht => ?_, fun hall => ⟨(hall tid (List.mem_cons_self ..)).2,
      hrec.mpr fun t hmem => hall t (List.mem_cons_of_mem _ hmem)⟩⟩
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact ⟨htidLt, h0⟩
    · exact hrec.mp hrest t hmem

/-- **Ruling 2 `Wire.assertsK_iff` (`<= std3`)**: two-way equivalence between `(assertsK, lemmasK)`
and `(p.Holds _ p.asserts, p.Holds _ p.lemmas)` on any `Wf` problem `p` with `fitsK M b.n`. -/
theorem assertsK_iff (b : SizedBytes) (hv : b.Valid) {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf)
    (M : KModel) (hfit : fitsK M b.n = true) :
    (assertsK M b.n ↔ p.Holds (M.toModel hd hfit) p.asserts) ∧
    (lemmasK  M b.n ↔ p.Holds (M.toModel hd hfit) p.lemmas) := by
  rcases eq_append_of_splitIn0 hd with ⟨hwfFrame, _, hcat⟩
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    simpa [SizedBytes.ofList, ← hcat] using
      (congrArg SizedBytes.n (SizedBytes.ofList_toList hv)).symm
  rcases prob_sections_encodeBytes hwfFrame rom with
    ⟨_, _, _, hwords, _, _, _, _, _, hAssertS, hLemmaS⟩
  rcases hdr_offsets_eq_layout hwfFrame rom with ⟨_, _, _, _, hAssertOff, hLemmaOff, _, _⟩
  have hwfB := hwfFrame; unfold Prob.WellFramed Prob.wellFramedB at hwfB
  simp only [Bool.and_eq_true, beq_iff_eq] at hwfB
  rcases hwfB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hAssSz⟩, hLemSz⟩, _⟩, _⟩, _⟩
  rcases validateProbTables?_of_wf hwf with
    ⟨_, nodesV, _, _, _, _, _, _, _, hnodTab, hboolAss, hboolLem⟩
  have hNodesVSz : nodesV.size = p.nodes.size := by
    simpa using validateNodeTable?_size p.nodes.toList #[] hnodTab
  let hdr := probHdrBitsK (encodeBytes (p.toBytes ++ rom))
  have hConj (arr : Array TermId) (offK offL : Nat) (tail : List UInt8)
      (hSz : arr.size ≤ 2 ^ 33) (hOff : offK = offL)
      (hSec : Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * offL) =
        encodeBytes (encodeAlignedChunks 4 u32ToBytesLE arr.toList ++ tail))
      (hBool : allBoolNodeIdsB nodesV arr.toList = true) :
      condK (Nat.beq arr.size 0) True
        (Option.rec True (fun P => P)
          (dacFoldRightK (conjStepK M (evalNodesK M (encodeBytes (p.toBytes ++ rom))))
            32 4294967295 arr.size
            (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * offK)) none)) ↔
        p.Holds (M.toModel hd hfit) arr := by
    unfold Prob.Holds
    by_cases h0 : arr.size = 0
    · rw [(nat_beq_true_iff _ _).mpr h0, condK_true]
      simp [Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero h0)]
    · rw [(nat_beq_false_iff _ _).mpr h0, condK_false, hOff, hSec,
          dacFoldRightK_eq_seqFoldRightK _ 32 4294967295 rfl (by decide) rfl hSz, ← hbn]
      unfold encodeAlignedChunks; simp only [List.append_assoc]
      rw [show arr.size = arr.toList.length by simp]
      exact seqFoldRight_conj_iff b hv hd hwf M hfit nodesV hNodesVSz arr.toList _ 0 hBool
  have hw7 : hdrWordK hdr 7 = p.asserts.size := (hwords 7 (by decide)).trans hAssSz.symm
  have hw8 : hdrWordK hdr 8 = p.lemmas.size := (hwords 8 (by decide)).trans hLemSz.symm
  have hAssLt : p.asserts.size ≤ 2 ^ 33 := by
    rw [hAssSz]; exact Nat.le_of_lt (Nat.lt_trans p.header.nAsserts.toBitVec.isLt (by decide))
  have hLemLt : p.lemmas.size ≤ 2 ^ 33 := by
    rw [hLemSz]; exact Nat.le_of_lt (Nat.lt_trans p.header.nLemmas.toBitVec.isLt (by decide))
  refine ⟨?_, ?_⟩
  · conv => lhs; rw [hbn]
    unfold assertsK; change condK (Nat.beq (hdrWordK hdr 7) 0) True _ ↔ _; rw [hw7]
    exact hConj p.asserts _ p.header.layout.assertOff _ hAssLt hAssertOff
      (by simpa only [List.append_assoc] using hAssertS) hboolAss
  · conv => lhs; rw [hbn]
    unfold lemmasK; change condK (Nat.beq (hdrWordK hdr 8) 0) True _ ↔ _; rw [hw8]
    exact hConj p.lemmas _ p.header.layout.lemmaOff _ hLemLt hLemmaOff
      (by simpa only [List.append_assoc] using hLemmaS) hboolLem

theorem emptyRom_valid : emptyRom.Valid := SizedBytes.ofList_valid []
theorem emptyRom_toList : emptyRom.toList = [] := SizedBytes.toList_ofList []
end
end LeanQbe.T.Examples.Cpc.Wire

namespace LeanQbe.T.Examples.Cpc
open LeanQbe.T.Native
public section
/-- **Ruling 2 `cpc_refute` (`<= std3`)**: tactic-facing refutation bridge. -/
theorem cpc_refute {romSound : List UInt8 → Prop}
    (romPin : SizedBytes) (hromValid : romPin.Valid) (hromSound : romSound romPin.toList)
    (in0 cert : SizedBytes) (hv : in0.Valid)
    (hpost : cpcPost romSound #[in0.toList, cert.toList] ⟨1#64, #[]⟩)
    (hrom : Wire.romSliceK in0.n = romPin.n) (M : Wire.KModel) (hfit : Wire.fitsK M in0.n = true)
    (hlem : Wire.lemmasK M in0.n) : ¬ Wire.assertsK M in0.n := by
  rcases hpost.2 rfl with ⟨_, p, rom, hsplit, hwf, hunsatImp⟩
  have hsplit0 : Wire.splitIn0 in0.toList = some (p, rom) := hsplit
  have hromEnc : encodeBytes rom = encodeBytes romPin.toList := by
    have h1 := Wire.romSliceK_eq_encodeBytes in0 hv hsplit0
    have h2 := congrArg SizedBytes.n (SizedBytes.ofList_toList hromValid)
    dsimp only [SizedBytes.ofList] at h2; exact h1.symm.trans (hrom.trans h2.symm)
  have hromEq : rom = romPin.toList := by
    simpa only [decodeBytes_encodeBytes] using congrArg decodeBytes hromEnc
  rcases Wire.assertsK_iff in0 hv hsplit0 hwf M hfit with ⟨hAssIff, hLemIff⟩
  exact fun hass => hunsatImp (hromEq ▸ hromSound) (M.toModel hsplit0 hfit)
    ⟨hAssIff.mp hass, hLemIff.mp hlem⟩
/-- Variant of `cpc_refute` accepting `#[decodeBytes in0.n, decodeBytes cert.n]`. -/
theorem cpc_refute_of_decodeBytes {romSound : List UInt8 → Prop}
    (romPin : SizedBytes) (hromValid : romPin.Valid) (hromSound : romSound romPin.toList)
    (in0 cert : SizedBytes) (hv : in0.Valid) (hvc : cert.Valid)
    (hpost : cpcPost romSound #[decodeBytes in0.n, decodeBytes cert.n] ⟨1#64, #[]⟩)
    (hrom : Wire.romSliceK in0.n = romPin.n) (M : Wire.KModel) (hfit : Wire.fitsK M in0.n = true)
    (hlem : Wire.lemmasK M in0.n) : ¬ Wire.assertsK M in0.n := by
  rw [← SizedBytes.toList_eq_decodeBytes hv, ← SizedBytes.toList_eq_decodeBytes hvc] at hpost
  exact cpc_refute romPin hromValid hromSound in0 cert hv hpost hrom M hfit hlem
/-- Zero-ROM / Phase-1 specialization of `cpc_refute` (`romPin := Wire.emptyRom`). -/
theorem cpc_refute_emptyRom (in0 cert : SizedBytes) (hv : in0.Valid)
    (hpost : cpcPost (fun _ => True) #[in0.toList, cert.toList] ⟨1#64, #[]⟩)
    (hrom : Wire.romSliceK in0.n = Wire.emptyRom.n) (M : Wire.KModel)
    (hfit : Wire.fitsK M in0.n = true) (hlem : Wire.lemmasK M in0.n) : ¬ Wire.assertsK M in0.n :=
  cpc_refute Wire.emptyRom Wire.emptyRom_valid trivial in0 cert hv hpost hrom M hfit hlem
end
end LeanQbe.T.Examples.Cpc
