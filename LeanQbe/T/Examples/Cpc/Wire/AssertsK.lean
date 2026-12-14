/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Cpc.Wire.KModel
/-!
# Kernel-Fast `assertsK`, `lemmasK`, `assertsK_iff`, & `cpc_refute` Bridge (`Cpc.Wire.AssertsK`)

Implements Ruling 2's top-level kernel-fast problem denotations (`Wire.assertsK`, `Wire.lemmasK`),
soundness theorem (`Wire.assertsK_iff`), and `cpcPost` / `cpc_refute` tactic refutation bridge
(`<= std3`, `0` sorry, `0` `Stage1` imports).
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.SmtLib2
@[expose] public section
/-! ## 1. `assertsK`, `lemmasK`, and `emptyRom` Definitions -/
/-- Extract a Lean-shaped `Prop` from an `evalNodesK` slot (`False` if missing or non-`Bool`). -/
def entryHoldsK (M : KModel) {prob : Nat} : Option (Σ s : Nat, ValK M prob s) → Prop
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
  let hdr := probHdrBitsK prob; let nAsserts := hdrWordK hdr 7
  condK (Nat.beq nAsserts 0) True
    (let vals := evalNodesK M prob
     let assertStream := Nat.shiftRight prob (Nat.mul 8 (assertOffBytesOfHdrK hdr))
     Option.rec True (fun P => P)
       (dacFoldRightK (conjStepK M vals) 32 4294967295 nAsserts assertStream none))
/-- Ruling 2 `Wire.lemmasK`: Lean-shaped conjunction of all `PROB.LEMMA` formulas in `prob`
(reduces in `O(1)` to `True` whenever `n_lemmas = 0` without re-evaluating `evalNodesK`). -/
noncomputable def lemmasK (M : KModel) (prob : Nat) : Prop :=
  let hdr := probHdrBitsK prob; let nLemmas := hdrWordK hdr 8
  condK (Nat.beq nLemmas 0) True
    (let vals := evalNodesK M prob
     let lemmaStream := Nat.shiftRight prob (Nat.mul 8 (lemmaOffBytesOfHdrK hdr))
     Option.rec True (fun P => P)
       (dacFoldRightK (conjStepK M vals) 32 4294967295 nLemmas lemmaStream none))
/-- Canonical empty ROM (`SizedBytes.ofList []`) for zero-ROM / Phase-1 problems. -/
def emptyRom : SizedBytes := SizedBytes.ofList []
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
/-! ### Compact Boolean, Option, & Arithmetic Helpers -/

private theorem optBind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩
private theorem dite_none_some {P : Prop} [Decidable P] {α : Type} {f : P → Option α} {y : α}
    (h : (if hp : P then f hp else none) = some y) : ∃ hp : P, f hp = some y := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; cases h
private theorem ite_none_false {b : Bool} {α : Type} {x : Option α} {y : α}
    (h : (if b = true then none else x) = some y) : b = false ∧ x = some y := by
  cases b with | true => cases h | false => exact ⟨rfl, h⟩
private theorem ite_some_true {b : Bool} {α : Type} {a y : α}
    (h : (if b = true then some a else none) = some y) : b = true ∧ a = y := by
  cases b with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
private theorem bool_or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
private theorem andK_elim {a b : Bool} (h : andK a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b :=
  beq_iff_eq.mp (by cases hb : (a == b) with | false => simp [bne, hb] at h | true => rfl)
private theorem list_pull3 {α : Type} (a b c d : List α) :
    ((a ++ b) ++ c) ++ d = a ++ (b ++ (c ++ d)) := by rw [List.append_assoc, List.append_assoc]
private theorem list_pull4 {α : Type} (a b c d e : List α) :
    (((a ++ b) ++ c) ++ d) ++ e = a ++ (b ++ (c ++ (d ++ e))) := by
  rw [List.append_assoc, list_pull3]
private theorem list_pull5 {α : Type} (a b c d e f : List α) :
    ((((a ++ b) ++ c) ++ d) ++ e) ++ f = a ++ (b ++ (c ++ (d ++ (e ++ f)))) := by
  rw [List.append_assoc, list_pull4]
private theorem list_pull6 {α : Type} (a b c d e f g : List α) :
    (((((a ++ b) ++ c) ++ d) ++ e) ++ f) ++ g = a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) := by
  rw [List.append_assoc, list_pull5]
private theorem list_pull7 {α : Type} (a b c d e f g h : List α) :
    ((((((a ++ b) ++ c) ++ d) ++ e) ++ f) ++ g) ++ h =
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))) := by rw [List.append_assoc, list_pull6]
private theorem list_pull8 {α : Type} (a b c d e f g h i : List α) :
    (((((((a ++ b) ++ c) ++ d) ++ e) ++ f) ++ g) ++ h) ++ i =
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ (h ++ i))))))) := by
  rw [List.append_assoc, list_pull7]
private theorem add_succ_eq (a b : Nat) : a + 1 + b = a + (b + 1) :=
  (Nat.add_assoc a 1 b).trans (congrArg (a + ·) (Nat.add_comm 1 b))
private theorem lt_of_decide_ge_false {a b : Nat} (h : decide (a ≥ b) = false) : a < b :=
  Nat.lt_of_not_le (of_decide_eq_false h)
private theorem le_of_decide_gt_false {a b : Nat} (h : decide (a > b) = false) : a ≤ b :=
  Nat.le_of_not_lt (of_decide_eq_false h)
private theorem le_of_decide_lt_false {a b : Nat} (h : decide (a < b) = false) : b ≤ a :=
  Nat.le_of_not_lt (of_decide_eq_false h)
private theorem lt_u33_of_u32 {n : Nat} (h : n < 2 ^ 32) : n ≤ 2 ^ 33 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))
private theorem u32_zero_iff (x : UInt32) : x.toNat = 0 ↔ x = 0 :=
  ⟨fun h => UInt32.toNat_inj.mp h, fun h => h ▸ rfl⟩
private theorem nat_lt_sub_iff (a b : Nat) : Nat.sub (Nat.add a 1) b = 0 ↔ a < b :=
  Nat.sub_eq_zero_iff_le
private theorem chunk_at_aligned16 {α : Type} (enc : α → List UInt8)
    (xs : List α) {tail : List UInt8} (hLen : ∀ x ∈ xs, (enc x).length = recordBytes)
    {i : Nat} (hi : i < xs.length) :
    Nat.land (Nat.shiftRight (encodeBytes (encodeAlignedChunks recordBytes enc xs ++ tail))
        (128 * i)) (2 ^ 128 - 1) = littleEndian (enc (xs[i]'hi)) := by
  unfold encodeAlignedChunks; rw [List.append_assoc]
  exact chunk_at_encodeBytes recordBytes enc xs (zeroPadBytes (xs.length * recordBytes) ++ tail)
    hLen hi

/-! ### `buildU32TrieK`, `buildU64TrieK`, and Boolean Fold Specifications -/

private theorem encodeChunks_cons_step {α : Type} (enc : α → List UInt8) (elemBytes : Nat)
    (hLen : ∀ x, (enc x).length = elemBytes) (x : α) (xs : List α) (tail : List UInt8) :
    encodeChunks enc (x :: xs) ++ tail = enc x ++ (encodeChunks enc xs ++ tail) ∧
    Nat.shiftRight (encodeBytes (enc x ++ (encodeChunks enc xs ++ tail))) (8 * elemBytes) =
      encodeBytes (encodeChunks enc xs ++ tail) ∧
    Nat.land (encodeBytes (enc x ++ (encodeChunks enc xs ++ tail))) (2 ^ (8 * elemBytes) - 1) =
      littleEndian (enc x) :=
  ⟨by rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc],
   by rw [← hLen x]; exact shiftRight_encodeBytes_append (enc x) (encodeChunks enc xs ++ tail),
   by rw [← hLen x]; exact land_encodeBytes_append (enc x) (encodeChunks enc xs ++ tail)⟩

private theorem seqFold_chunk_get {α : Type} (enc : α → List UInt8) (toN : α → Nat)
    (elemBytes : Nat) (hLen : ∀ x, (enc x).length = elemBytes)
    (hVal : ∀ x, littleEndian (enc x) = toN x) :
    ∀ (xs : List α) (tail : List UInt8) (idx : Nat) (tbl : BinTrie Nat), idx + xs.length < 2 ^ 32 →
      ∀ k : Nat, (seqFoldK (fun i word t => BinTrie.setK 0 word i t) (8 * elemBytes)
          (2 ^ (8 * elemBytes) - 1) xs.length idx
          (encodeBytes (encodeChunks enc xs ++ tail)) tbl).getK 0 k =
        match if idx ≤ k then xs[k - idx]? else none with | some x => toN x | none => tbl.getK 0 k
  | [], _, idx, _, _, k => by
    dsimp only [List.length_nil]; rw [seqFoldK_zero]
    by_cases hle : idx ≤ k <;> first | (rw [ite_eq_left hle]; rfl) | rw [ite_eq_right hle]
  | x :: xs, tail, idx, tbl, hbound, k => by
    have hcs := encodeChunks_cons_step enc elemBytes hLen x xs tail
    have hidxLt := Nat.lt_of_le_of_lt (Nat.le_add_right idx (xs.length + 1)) hbound
    dsimp only [List.length_cons]
    rw [seqFoldK_succ, hcs.1, hcs.2.1, hcs.2.2.trans (hVal x),
        seqFold_chunk_get enc toN elemBytes hLen hVal xs tail (idx + 1) _
          (by rw [add_succ_eq]; exact hbound) k, BinTrie.getK_setK 0 (toN x) hidxLt k tbl]
    by_cases hk1 : idx + 1 ≤ k
    · have hsub : k - idx = (k - (idx + 1)) + 1 := by
        rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.add_comm 1 idx ▸ hk1))]
      rw [ite_eq_left hk1, ite_eq_left (Nat.le_trans (Nat.le_succ idx) hk1),
          ite_eq_right (Nat.ne_of_gt (Nat.lt_of_succ_le hk1)), hsub]; rfl
    · by_cases hkeq : k = idx
      · subst hkeq; rw [ite_eq_right hk1, ite_eq_left (Nat.le_refl k), ite_eq_left rfl,
          Nat.sub_self]; rfl
      · have hnot : ¬ idx ≤ k :=
          fun h => hk1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h (Ne.symm hkeq)))
        rw [ite_eq_right hk1, ite_eq_right hnot, ite_eq_right hkeq]
private theorem buildTrieK_get {α : Type} (enc : α → List UInt8) (toN : α → Nat)
    (ebits ebytes mask : Nat) (hbits : ebits = 8 * ebytes) (heven : ebits % 2 = 0)
    (hpos : 0 < ebits) (hmask : mask = 2 ^ ebits - 1) (hLen : ∀ x, (enc x).length = ebytes)
    (hVal : ∀ x, littleEndian (enc x) = toN x) (ws : Array α) (tail : List UInt8)
    (hbound : ws.size < 2 ^ 32) {i : Nat} (hi : i < ws.size) :
    (dacFoldK (fun idx word t => BinTrie.setK 0 word idx t) ebits mask ws.size
      (encodeBytes (encodeAlignedChunks ebytes enc ws.toList ++ tail)) .empty).getK 0 i =
      toN (ws[i]) := by
  subst hbits hmask; unfold encodeAlignedChunks
  rw [List.append_assoc, dacFoldK_eq_seqFoldK _ _ _ heven hpos rfl (lt_u33_of_u32 hbound)]
  have h1 := seqFold_chunk_get enc toN ebytes hLen hVal ws.toList
    (zeroPadBytes (ws.toList.length * ebytes) ++ tail) 0 .empty
    (by rw [Nat.zero_add, Array.length_toList]; exact hbound) i
  rw [show ws.size = ws.toList.length from Array.length_toList.symm, h1,
      ite_eq_left (Nat.zero_le i), Nat.sub_zero,
      List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hi)]; rfl
public theorem buildU32TrieK_get (ws : Array UInt32) (tail : List UInt8)
    (hbound : ws.size < 2 ^ 32) {i : Nat} (hi : i < ws.size) :
    (buildU32TrieK ws.size
      (encodeBytes (encodeAlignedChunks 4 u32ToBytesLE ws.toList ++ tail))).getK 0 i =
      (ws[i]).toNat :=
  buildTrieK_get u32ToBytesLE UInt32.toNat 32 4 4294967295 rfl rfl (by decide) rfl
    (fun _ => u32ToBytesLE_length _) littleEndian_u32ToBytesLE ws tail hbound hi
public theorem buildU64TrieK_get (ls : Array UInt64) (tail : List UInt8)
    (hbound : ls.size < 2 ^ 32) {i : Nat} (hi : i < ls.size) :
    (buildU64TrieK ls.size
      (encodeBytes (encodeAlignedChunks 8 u64ToBytesLE ls.toList ++ tail))).getK 0 i =
      (ls[i]).toNat :=
  buildTrieK_get u64ToBytesLE UInt64.toNat 64 8 18446744073709551615 rfl rfl (by decide) rfl
    (fun _ => u64ToBytesLE_length _) littleEndian_u64ToBytesLE ls tail hbound hi
private theorem seqFold_false_absorbing {step : Nat → Nat → Bool → Bool}
    (hfalse : ∀ idx r, step idx r false = false) (elemBits baseMask n idx s : Nat) :
    seqFoldK step elemBits baseMask n idx s false = false := by
  induction n generalizing idx s with
  | zero => rfl | succ n ih => rw [seqFoldK_succ, hfalse, ih]
private theorem seqFold_bool_true_iff {step : Nat → Nat → Bool → Bool}
    (hfalse : ∀ idx r, step idx r false = false) (elemBits : Nat) :
    ∀ (n idx s : Nat), seqFoldK step elemBits (2 ^ elemBits - 1) n idx s true = true ↔
      ∀ j < n, step (idx + j)
        (Nat.land (Nat.shiftRight s (elemBits * j)) (2 ^ elemBits - 1)) true = true
  | 0, _, _ => by rw [seqFoldK_zero]; exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ => rfl⟩
  | n + 1, idx, s => by
    rw [seqFoldK_succ]
    cases h0 : step idx (Nat.land s (2 ^ elemBits - 1)) true with
    | false =>
      rw [seqFold_false_absorbing hfalse]
      refine ⟨fun h => Bool.noConfusion h, fun hall => ?_⟩
      have hfirst := hall 0 (Nat.zero_lt_succ n)
      rw [Nat.add_zero, Nat.mul_zero, show Nat.shiftRight s 0 = s from rfl, h0] at hfirst
      exact Bool.noConfusion hfirst
    | true =>
      have hsh (j' : Nat) : Nat.shiftRight (Nat.shiftRight s elemBits) (elemBits * j') =
          Nat.shiftRight s (elemBits * (j' + 1)) := by
        rw [shiftRight_add_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [seqFold_bool_true_iff hfalse elemBits n (idx + 1) (Nat.shiftRight s elemBits)]
      refine ⟨fun hrest j hj => ?_, fun hall j' hj' => by
        have h1 := hall (j' + 1) (Nat.succ_lt_succ hj'); rwa [add_succ_eq, hsh j']⟩
      cases j with
      | zero => exact h0
      | succ j' => have h1 := hrest j' (Nat.lt_of_succ_lt_succ hj); rwa [add_succ_eq, hsh j'] at h1

/-! ### `validateProbTables?` Decomposition (`Prob.Wf`) -/

private theorem resolveSortTable?_eq_total :
    ∀ (rs : List SortRec) (acc out : Array SmtSort),
      resolveSortTable? rs acc = some out → resolveSortsTotal rs acc = out
  | [], _, _, h => Option.some.inj h
  | r :: rs, acc, out, h => by
    dsimp only [resolveSortTable?] at h
    cases hr : resolveSortRec? acc r with
    | none => rw [hr] at h; cases h
    | some s =>
      rw [hr] at h; dsimp only [resolveSortsTotal, resolveSortRecTotal]; rw [hr]
      exact resolveSortTable?_eq_total rs (acc.push s) out h
private theorem resolvePoolSorts?_spec (pool : Array UInt32) (sorts : Array SmtSort) :
    ∀ (cnt off : Nat) (out : List SmtSort), resolvePoolSorts? pool sorts off cnt = some out →
      (∀ j, j < cnt → ((pool[off + j]?).getD 0).toNat < sorts.size) ∧
      out = (List.range cnt).map (fun j => (sorts[((pool[off + j]?).getD 0).toNat]?).getD .bool)
  | 0, _, _, h => by
    rcases Option.some.inj h with rfl; exact ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, rfl⟩
  | c + 1, off, out, h => by
    dsimp only [resolvePoolSorts?] at h
    exact (dite_none_some h).elim fun hp1 h => (dite_none_some h).elim fun hp2 h => by
      generalize hp3 : resolvePoolSorts? pool sorts (off + 1) c = op3 at h
      cases op3 with | none => cases h | some rest =>
        rcases Option.some.inj h with rfl
        have hsp := resolvePoolSorts?_spec pool sorts c (off + 1) rest hp3
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => rw [Nat.add_zero, Array.getElem?_eq_getElem hp1, Option.getD_some]; exact hp2
          | succ j' => rw [← add_succ_eq]; exact hsp.1 j' (Nat.lt_of_succ_lt_succ hj)
        · rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map, hsp.2,
              Array.getElem?_eq_getElem hp1, Option.getD_some, Array.getElem?_eq_getElem hp2,
              Option.getD_some]
          congr 1; exact List.map_congr_left fun j _ => by
            dsimp only [Function.comp]; rw [add_succ_eq]
private theorem resolveSymTable?_spec (p : Prob) (symsOut : Array (SymKind × FunSig)) :
    ∀ (rs : List SymRec) (acc : Array (SymKind × FunSig)),
      resolveSymTable? p.pool p.resolvedSorts rs acc = some symsOut →
      ArrayPrefix acc symsOut ∧ symsOut.size = acc.size + rs.length ∧
      ∀ idx (h : idx < rs.length), let r := rs[idx]
        r.self.toNat = acc.size + idx ∧ SymRec.arityValid r.arity = true ∧
        r.retSort.toNat < p.resolvedSorts.size ∧ r.argPoolOff.toNat + r.arity.toNat ≤ p.pool.size ∧
        (∀ j, j < r.arity.toNat →
          ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat < p.resolvedSorts.size) ∧
        symsOut[acc.size + idx]? = some (r.kind, p.symFunSig r)
  | [], acc, h => by
    rcases Option.some.inj h with rfl
    exact ⟨arrayPrefix_refl _, (Nat.add_zero _).symm, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | r :: rs, acc, h => by
    dsimp only [resolveSymTable?] at h
    generalize hr : resolveSymRec? p.pool p.resolvedSorts acc r = or at h
    cases or with | none => cases h | some e =>
      have heSpec : r.self.toNat = acc.size ∧ SymRec.arityValid r.arity = true ∧
          r.retSort.toNat < p.resolvedSorts.size ∧
          r.argPoolOff.toNat + r.arity.toNat ≤ p.pool.size ∧
          (∀ j, j < r.arity.toNat →
            ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat < p.resolvedSorts.size) ∧
          e = (r.kind, p.symFunSig r) := by
        unfold resolveSymRec? at hr
        have h1 := ite_none_false hr; have hc1 := bool_or_false h1.1; have h2 := ite_none_false h1.2
        exact (dite_none_some h2.2).elim fun hretB hr2 =>
          (dite_none_some hr2).elim fun hpoolB hr2 => by
          generalize hps : resolvePoolSorts? p.pool p.resolvedSorts r.argPoolOff.toNat
            r.arity.toNat = ops at hr2
          cases ops with | none => cases hr2 | some argS =>
            rcases Option.some.inj hr2 with rfl
            have hsp := resolvePoolSorts?_spec p.pool p.resolvedSorts _ _ _ hps
            have harT : SymRec.arityValid r.arity = true := by
              cases hv : SymRec.arityValid r.arity <;> first | rfl | (rw [hv] at hc1; cases hc1.2)
            refine ⟨eq_of_bne_false hc1.1, harT, hretB, hpoolB, hsp.1, ?_⟩
            unfold Prob.symFunSig; dsimp only
            rw [hsp.2, Array.getElem?_eq_getElem hretB, Option.getD_some]
      have hrec := resolveSymTable?_spec p symsOut rs (acc.push e) h
      refine ⟨arrayPrefix_trans (arrayPrefix_push acc e) hrec.1,
        by rw [hrec.2.1, Array.size_push, List.length_cons, add_succ_eq], fun idx hidx => ?_⟩
      cases idx with
      | zero =>
        have hget := hrec.1.2 acc.size (by rw [Array.size_push]; exact Nat.lt_succ_self _)
        rw [Array.getElem_push_eq, heSpec.2.2.2.2.2] at hget
        exact ⟨(Nat.add_zero _).symm ▸ heSpec.1, heSpec.2.1, heSpec.2.2.1, heSpec.2.2.2.1,
          heSpec.2.2.2.2.1, (Nat.add_zero _).symm ▸ hget⟩
      | succ idx' =>
        have hsub := hrec.2.2 idx' (Nat.lt_of_succ_lt_succ hidx)
        rwa [Array.size_push, add_succ_eq] at hsub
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
        (∀ j, j < r.arity.toNat →
          ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat < p.sorts.size) ∧
        symsV[idx]? = some (r.kind, p.symFunSig r)) ∧
      validateNodeTable? p.pool p.lits p.resolvedSorts symsV p.nodes.toList #[] = some nodesV ∧
      allBoolNodeIdsB nodesV p.asserts.toList = true ∧
      allBoolNodeIdsB nodesV p.lemmas.toList = true := by
  unfold Prob.Wf Prob.checkWf at hwf; generalize hv : validateProbTables? p = ov at hwf
  cases ov with | none => cases hwf | some _ =>
    unfold validateProbTables? at hv
    have hi := ite_none_false hv; have hbad := bool_or_false hi.1
    have hwfF : p.WellFramed := by
      unfold Prob.WellFramed
      cases hb : p.wellFramedB <;> first | rfl | (rw [hb] at hbad; cases hbad.1)
    exact (optBind_some hi.2).elim fun sorts' hs => by
      obtain rfl : sorts' = p.resolvedSorts := (resolveSortTable?_eq_total _ _ _ hs.1).symm
      have hresSz : p.resolvedSorts.size = p.sorts.size := by
        have h := (resolveSortsTotal_step p.sorts.toList #[]).2
        rw [Array.size_empty, Nat.zero_add, Array.length_toList] at h; exact h
      exact (optBind_some hs.2).elim fun syms' hsym =>
        (optBind_some hsym.2).elim fun nodes' hnod => by
        have hb := bool_and_elim (ite_some_true hnod.2).1
        have hrs := resolveSymTable?_spec p syms' p.syms.toList #[] hsym.1
        have hsymSz := hrs.2.1; rw [Array.size_empty, Nat.zero_add, Array.length_toList] at hsymSz
        refine ⟨syms', nodes', hwfF, eq_of_bne_false hbad.2, hs.1, hresSz, hsym.1, hsymSz,
          fun idx hidx => ?_, hnod.1, hb.1, hb.2⟩
        have h1 := hrs.2.2 idx (by rw [Array.length_toList]; exact hidx)
        rwa [Array.size_empty, Nat.zero_add, hresSz] at h1

/-! ### `fitsK` Soundness & Completeness -/

private theorem wellFramed_sizes {p : Prob} (h : p.WellFramed) :
    p.sorts.size = p.header.nSorts.toNat ∧ p.syms.size = p.header.nSyms.toNat ∧
    p.nodes.size = p.header.nNodes.toNat ∧ p.pool.size = p.header.nPool.toNat ∧
    p.lits.size = p.header.nLit.toNat ∧ p.asserts.size = p.header.nAsserts.toNat ∧
    p.lemmas.size = p.header.nLemmas.toNat ∧
    (∀ r ∈ p.syms.toList, SymRec.arityValid r.arity = true) := by
  unfold Prob.WellFramed Prob.wellFramedB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.2⟩

private theorem checkSort_nullary_iff (r : SortRec) (idx : Nat) (s s' : SmtSort) :
    andK (Nat.beq r.self.toNat idx)
      (andK (andK (Nat.beq r.a.toNat 0) (Nat.beq r.b.toNat 0)) (smtSortBeq s s')) = true ↔
      r.self.toNat = idx ∧ r.a = 0 ∧ r.b = 0 ∧ s = s' := by
  simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff,
    u32_zero_iff, and_assoc]
private theorem checkSortRecFitK_eq_iff (M : KModel) (idx : Nat) (r : SortRec) :
    checkSortRecFitK M idx (littleEndian r.toBytesLE) true = true ↔
      r.self.toNat = idx ∧ match r.kind with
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
  have hraw := rawRecord_fields_of_littleEndian r.toRaw
  unfold SortRec.toBytesLE checkSortRecFitK
  rw [condK_true, hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2]; dsimp only [SortRec.toRaw]
  cases r.kind
  case bool | int | real | char => exact checkSort_nullary_iff r idx (M.sorts.get idx) _
  case bv =>
    change andK (Nat.beq r.self.toNat idx)
      (andK (andK (natLeK 1 r.a.toNat) (natLtK r.a.toNat maxBvWidth))
        (andK (Nat.beq r.b.toNat 0) (smtSortBeq (M.sorts.get idx) (.bv r.a.toNat)))) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, nat_lt_sub_iff,
      smtSortBeq_eq_true_iff, u32_zero_iff, and_assoc]; rfl
  case array =>
    change andK (Nat.beq r.self.toNat idx)
      (andK (andK (natLtK r.a.toNat idx) (natLtK r.b.toNat idx))
        (smtSortBeq (M.sorts.get idx) (.array (M.sorts.get r.a.toNat) (M.sorts.get r.b.toNat)))) =
      true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, nat_lt_sub_iff,
      smtSortBeq_eq_true_iff, and_assoc]
  case usort =>
    change andK (Nat.beq r.self.toNat idx)
      (andK (Nat.beq r.b.toNat 0) (smtSortBeq (M.sorts.get idx) (.usort r.a.toNat))) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, smtSortBeq_eq_true_iff,
      u32_zero_iff]
  case seq =>
    change andK (Nat.beq r.self.toNat idx) (andK (andK (natLtK r.a.toNat idx) (Nat.beq r.b.toNat 0))
      (smtSortBeq (M.sorts.get idx) (.seq (M.sorts.get r.a.toNat)))) = true ↔ _
    simp only [andK_eq_and, Bool.and_eq_true, nat_beq_true_iff, nat_lt_sub_iff,
      smtSortBeq_eq_true_iff, u32_zero_iff, and_assoc]
  case reglan | dt =>
    change andK (Nat.beq r.self.toNat idx) false = true ↔ _
    rw [andK_eq_and, Bool.and_false]; exact ⟨fun h => Bool.noConfusion h, fun h => h.2.elim⟩
private theorem sym_w1_unpack (r : SymRec) (har : SymRec.arityValid r.arity = true) :
    let w1 := (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toNat
    w8 w1 = r.kind.toUInt8.toNat ∧ Nat.shiftRight w1 8 = r.arity.toNat := by
  have hraw : SymRec.ofRaw? r.toRaw = some r := SymRec.ofRaw?_toRaw r har
  unfold SymRec.ofRaw? SymRec.toRaw at hraw
  exact (optBind_some hraw).elim fun k' hk => by
    have hkEq : k' = r.kind := congrArg SymRec.kind (Option.some.inj hk.2); subst hkEq
    refine ⟨?_, ?_⟩
    · change (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toNat &&& 255 = r.kind.toUInt8.toNat
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact congrArg UInt8.toNat (toUInt8_of_symKindOfUInt8? hk.1).symm
    · change (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)).toNat >>> 8 = r.arity.toNat
      simpa [UInt32.toNat_shiftRight] using congrArg UInt32.toNat
        (congrArg SymRec.arity (Option.some.inj hk.2) :
          (r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8)) >>> 8 = r.arity)
private theorem checkSymArgSortsFitK_iff (M : KModel) (p : Prob) (tail : List UInt8)
    (hsortsEq : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid)
    (hSortsSz : p.header.nSorts.toNat = p.sorts.size) (arity off : Nat) (dom : List SmtSort)
    (hpoolBound : off + arity ≤ p.pool.size) :
    checkSymArgSortsFitK M p.header.nSorts.toNat
      (encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++ tail))
      arity off dom = true ↔
      (∀ j, j < arity → ((p.pool[off + j]?).getD 0).toNat < p.sorts.size) ∧
      dom = (List.range arity).map (fun j => p.sortOf ((p.pool[off + j]?).getD 0).toNat) := by
  induction arity generalizing off dom with
  | zero =>
    change (match dom with | [] => true | _ :: _ => false) = true ↔ _
    cases dom with
    | nil => exact ⟨fun _ => ⟨fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by cases h⟩
  | succ k ih =>
    cases dom with
    | nil =>
      change false = true ↔ _
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hnil⟩ => by
        rw [List.range_succ_eq_map, List.map_cons] at hnil; cases hnil⟩
    | cons s ss =>
      have hoff := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hpoolBound
      have hchunk : w32 (Nat.shiftRight
            (encodeBytes (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++ tail))
            (Nat.mul 32 off)) = (p.pool[off]'hoff).toNat := by
        unfold encodeAlignedChunks; rw [List.append_assoc]
        have hc := chunk_at_encodeBytes 4 u32ToBytesLE p.pool.toList
          (zeroPadBytes (p.pool.toList.length * 4) ++ tail) (fun _ _ => u32ToBytesLE_length _)
          (i := off) (by rw [Array.length_toList]; exact hoff)
        rwa [littleEndian_u32ToBytesLE] at hc
      change andK (natLtK (w32 _) p.header.nSorts.toNat) (andK (smtSortBeq s (M.sorts.get (w32 _)))
          (checkSymArgSortsFitK M p.header.nSorts.toNat _ k (off + 1) ss)) = true ↔ _
      rw [andK_eq_and, andK_eq_and, Bool.and_eq_true, Bool.and_eq_true,
          ih (off + 1) ss (by rw [add_succ_eq]; exact hpoolBound), hchunk, natLtK_eq_true_iff,
          hSortsSz, smtSortBeq_eq_true_iff, List.range_succ_eq_map]
      simp only [List.map_cons, Nat.add_zero, List.map_map]
      have hoffOpt : (p.pool[off]?).getD 0 = p.pool[off]'hoff := by
        rw [Array.getElem?_eq_getElem hoff, Option.getD_some]
      rw [hoffOpt]; constructor
      · rintro ⟨h0lt, hsEq, hallRest, hssEq⟩; rw [hsortsEq _ h0lt] at hsEq
        refine ⟨fun j hj => ?_, by
          rw [hsEq, hssEq]; congr 1
          exact List.map_congr_left fun j _ => by dsimp only [Function.comp]; rw [add_succ_eq]⟩
        cases j with
        | zero => rw [Nat.add_zero, hoffOpt]; exact h0lt
        | succ j' => rw [← add_succ_eq]; exact hallRest j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hall, hconsEq⟩; have hc := List.cons.inj hconsEq
        have h0lt : (p.pool[off]'hoff).toNat < p.sorts.size := by
          have h0 := hall 0 (Nat.zero_lt_succ k); rwa [Nat.add_zero, hoffOpt] at h0
        refine ⟨h0lt, by rw [hsortsEq _ h0lt, hc.1],
          fun j' hj' => by rw [add_succ_eq]; exact hall (j' + 1) (Nat.succ_lt_succ hj'), by
          rw [hc.2]; exact List.map_congr_left fun j _ => by
            dsimp only [Function.comp]; rw [add_succ_eq]⟩
private theorem sortOf_induction (M : KModel) (p : Prob)
    (hfitSorts : ∀ i (hi : i < p.sorts.size),
      checkSortRecFitK M i (littleEndian (p.sorts[i]).toBytesLE) true = true) :
    ∀ i < p.sorts.size, M.sorts.get i = p.sortOf i := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi; have hrec := (checkSortRecFitK_eq_iff M i p.sorts[i]).mp (hfitSorts i hi)
    let pre := resolveSortsTotal (p.sorts.toList.take i) #[]
    have hsplit := (List.take_append_drop i p.sorts.toList).symm
    have hpfx : ArrayPrefix pre p.resolvedSorts := by
      have htot : p.resolvedSorts = resolveSortsTotal (p.sorts.toList.drop i) pre := by
        unfold Prob.resolvedSorts; conv => lhs; rw [hsplit, resolveSortsTotal_append]
      rw [htot]; exact (resolveSortsTotal_step _ pre).1
    have hpreSz : pre.size = i := by
      have h1 := (resolveSortsTotal_step (p.sorts.toList.take i) #[]).2
      have hlen : (p.sorts.toList.take i).length = i := by
        rw [List.length_take, Array.length_toList]; exact Nat.min_eq_left (Nat.le_of_lt hi)
      rw [Array.size_empty, Nat.zero_add, hlen] at h1; exact h1
    have hstepAtI : p.sortOf i = resolveSortRecTotal pre p.sorts[i] := by
      have hdrop : p.sorts.toList.drop i = p.sorts[i] :: p.sorts.toList.drop (i + 1) :=
        List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)
      have htot : p.resolvedSorts = resolveSortsTotal (p.sorts.toList.drop (i + 1))
          (pre.push (resolveSortRecTotal pre p.sorts[i])) := by
        unfold Prob.resolvedSorts; conv => lhs; rw [hsplit, hdrop, resolveSortsTotal_append]
        rfl
      unfold Prob.sortOf; rw [htot]
      have hiPush : i < (pre.push (resolveSortRecTotal pre p.sorts[i])).size := by
        rw [Array.size_push, hpreSz]; exact Nat.lt_succ_self i
      rw [(resolveSortsTotal_step _ _).1.2 i hiPush, Option.getD_some]
      simpa only [hpreSz] using Array.getElem_push_eq (xs := pre)
        (x := resolveSortRecTotal pre p.sorts[i])
    have hpreGet : ∀ c (hc : c < pre.size), pre[c]'hc = M.sorts.get c := fun c hc => by
      have hci : c < i := hpreSz ▸ hc
      have h2 : p.sortOf c = pre[c]'hc := by unfold Prob.sortOf; rw [hpfx.2 c hc, Option.getD_some]
      rw [← h2, ← ih c hci (Nat.lt_trans hci hi)]
    rw [hstepAtI]; unfold resolveSortRecTotal resolveSortRec?; have hkindSpec := hrec.2
    rw [show ((p.sorts[i]).self.toNat != pre.size) = false by
      rw [hpreSz, hrec.1]; exact bne_self_eq_false i, ite_eq_right Bool.false_ne_true]
    cases hk : (p.sorts[i]).kind <;> (rw [hk] at hkindSpec; try exact hkindSpec.elim)
    case bool | int | real | char =>
      dsimp only at hkindSpec; rw [hkindSpec.1, hkindSpec.2.1, hkindSpec.2.2]; rfl
    case bv =>
      dsimp only at hkindSpec ⊢; rw [hkindSpec.2.2.1, hkindSpec.2.2.2, decide_eq_true hkindSpec.1,
        decide_eq_true hkindSpec.2.1]; rfl
    case array =>
      dsimp only at hkindSpec ⊢
      have haP : (p.sorts[i]).a.toNat < pre.size := hpreSz.symm ▸ hkindSpec.1
      have hbP : (p.sorts[i]).b.toNat < pre.size := hpreSz.symm ▸ hkindSpec.2.1
      rw [dite_eq_left haP, dite_eq_left hbP, Option.getD_some, hkindSpec.2.2,
          hpreGet _ haP, hpreGet _ hbP]
    case usort => dsimp only at hkindSpec; rw [hkindSpec.1, hkindSpec.2]; rfl
    case seq =>
      dsimp only at hkindSpec ⊢
      have haP : (p.sorts[i]).a.toNat < pre.size := hpreSz.symm ▸ hkindSpec.1
      rw [dite_eq_left haP, hkindSpec.2.1, beq_self_eq_true, ite_eq_left rfl,
          Option.getD_some, hkindSpec.2.2, hpreGet _ haP]

/-- **Soundness of `fitsK`**: when `b.Valid`, `splitIn0 b.toList = some (p, rom)`, and
`fitsK M b.n = true`, `M.sorts` agrees with `p.sortOf`, every symbol in `PROB.SYM` is a `.funSym`
(`kind = 0`), and `M.syms` agrees with `p.sig.funs`. -/
public theorem fitsK_sound (b : SizedBytes) (hv : b.Valid) {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) (M : KModel) (hfit : fitsK M b.n = true) :
    (∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid) ∧
    (∀ j (hj : j < p.syms.size), (p.syms[j]).kind = .funSym ∧
      (M.syms.get j).dom = (p.symFunSig p.syms[j]).args ∧
      (M.syms.get j).ret = (p.symFunSig p.syms[j]).ret) := by
  have hsp := eq_append_of_splitIn0 hd; have hwfFrame := hsp.1
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    simpa [SizedBytes.ofList, ← hsp.2.2] using
      (congrArg SizedBytes.n (SizedBytes.ofList_toList hv)).symm
  rw [hbn] at hfit
  have hsec := prob_sections_encodeBytes hwfFrame rom
  have hwords := hsec.2.2.2.1; have hSortS := hsec.2.2.2.2.1
  have hSymS := hsec.2.2.2.2.2.1; have hPoolS := hsec.2.2.2.2.2.2.2.1
  have hoff := hdr_offsets_eq_layout hwfFrame rom
  have hSymOff := hoff.1; have hPoolOff := hoff.2.2.1
  have hsz := wellFramed_sizes hwfFrame; have hSortsSz := hsz.1; have hSymsSz := hsz.2.1
  have hPoolSz := hsz.2.2.2.1; have hSymAr := hsz.2.2.2.2.2.2.2
  clear hsp hsec hoff hsz
  unfold fitsK at hfit; dsimp only at hfit; revert hfit
  generalize (andK (Nat.beq (w32 (probHdrBitsK (encodeBytes (p.toBytes ++ rom)))) 0x31435043) _) =
    hdrOkB
  cases hdrOkB
  · intro hfit; rw [condK_false] at hfit; cases hfit
  · intro hfit; rw [condK_true] at hfit
    have hw2 := (hwords 2 (by decide)).trans hSortsSz.symm
    have hw3 := (hwords 3 (by decide)).trans hSymsSz.symm
    have hw5 := (hwords 5 (by decide)).trans hPoolSz.symm
    have hSortsLt : p.sorts.size ≤ 2 ^ 33 :=
      lt_u33_of_u32 (hSortsSz ▸ p.header.nSorts.toBitVec.isLt)
    have hSymsLt : p.syms.size ≤ 2 ^ 33 := lt_u33_of_u32 (hSymsSz ▸ p.header.nSyms.toBitVec.isLt)
    rw [hw2, hw3, hw5, show Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) 512 =
        Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.sortOff) from rfl,
      hSortS] at hfit
    cases hsOk : dacFoldK (checkSortRecFitK M) 128 mask128K p.sorts.size _ true
    · rw [hsOk, condK_false] at hfit; cases hfit
    · rw [hsOk, condK_true] at hfit
      have hmask128 : mask128K = 2 ^ 128 - 1 := rfl
      rw [dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) hmask128 hSortsLt, hmask128] at hsOk
      have hsAll := (seqFold_bool_true_iff (fun _ _ => rfl) 128 p.sorts.size 0 _).mp hsOk
      have hsortsAgree := sortOf_induction M p fun i hi => by
        have h1 := hsAll i hi; rw [Nat.zero_add, list_pull8] at h1
        rwa [chunk_at_aligned16 SortRec.toBytesLE p.sorts.toList
          (fun _ _ => SortRec.toBytesLE_length _) (by rw [Array.length_toList]; exact hi)] at h1
      refine ⟨hsortsAgree, fun j hj => ?_⟩
      rw [(nat_beq_false_iff _ _).mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)),
          condK_false, hSymOff, hPoolOff] at hfit
      change dacFoldK _ 128 mask128K p.syms.size
        (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.symOff)) true = true
        at hfit
      rw [hSymS, dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) hmask128 hSymsLt,
          hmask128] at hfit
      have hjFit := (seqFold_bool_true_iff (fun _ _ => rfl) 128 p.syms.size 0 _).mp hfit j hj
      rw [Nat.zero_add, list_pull7, chunk_at_aligned16 SymRec.toBytesLE p.syms.toList
        (fun _ _ => SymRec.toBytesLE_length _) (by rw [Array.length_toList]; exact hj),
        Array.getElem_toList] at hjFit
      unfold checkSymRecFitK SymRec.toBytesLE at hjFit; rw [condK_true] at hjFit
      have hraw := rawRecord_fields_of_littleEndian (p.syms[j]).toRaw
      rw [hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2] at hjFit; dsimp only [SymRec.toRaw] at hjFit
      have hw1 := sym_w1_unpack p.syms[j] (hSymAr p.syms[j] (Array.getElem_mem_toList hj))
      rw [hw1.1, hw1.2] at hjFit
      have hj1 := (andK_elim hjFit).2; have hj2 := (andK_elim (andK_elim hj1).2).2
      have hj3 := (andK_elim hj2).2; have hj4 := (andK_elim hj3).2
      have hpoolBound := natLeK_eq_true_iff .. |>.mp (andK_elim hj4).1
      have hargFit := (andK_elim hj4).2
      have hkindEq : (p.syms[j]).kind = .funSym := by
        have hk0' := (nat_beq_true_iff _ _).mp (andK_elim hj1).1
        cases hkk : (p.syms[j]).kind <;> rw [hkk] at hk0' <;> first | rfl | cases hk0'
      refine ⟨hkindEq, ?_, ((smtSortBeq_eq_true_iff _ _).mp (andK_elim hj3).1).trans
        (hsortsAgree _ (natLtK_eq_true_iff .. |>.mp (andK_elim hj2).1))⟩
      by_cases hpool0 : p.pool.size = 0
      · have har0 := Nat.eq_zero_of_le_zero
          (Nat.le_trans (Nat.le_add_left _ _) (hpool0 ▸ hpoolBound))
        rw [har0] at hargFit
        cases hdom : (M.syms.get j).dom with
        | nil => unfold Prob.symFunSig; rw [har0]; rfl
        | cons _ _ => rw [hdom] at hargFit; cases hargFit
      · rw [(nat_beq_false_iff _ _).mpr hpool0, condK_false,
            show Nat.mul 8 p.header.layout.poolOff = 8 * p.header.layout.poolOff from rfl,
            hPoolS, list_pull5, ← hSortsSz.symm] at hargFit
        exact ((checkSymArgSortsFitK_iff M p _ hsortsAgree hSortsSz.symm
          (p.syms[j]).arity.toNat (p.syms[j]).argPoolOff.toNat
          (M.syms.get j).dom hpoolBound).mp hargFit).2
/-! ### Literal Limb Extraction Lemmas -/
private theorem extractLitLimbs?_length {lits : Array UInt64} :
    ∀ {cnt off : Nat} {ls : List UInt64}, extractLitLimbs? lits off cnt = some ls → ls.length = cnt
  | 0, _, _, h => by rcases Option.some.inj h with rfl; rfl
  | c + 1, off, _, h => by
    dsimp only [extractLitLimbs?] at h
    exact (dite_none_some h).elim fun _ h => by
      generalize hr : extractLitLimbs? lits (off + 1) c = or at h
      cases or with | none => cases h | some _ =>
        rcases Option.some.inj h with rfl; exact congrArg Nat.succ (extractLitLimbs?_length hr)
private theorem limbsToNatK_and_extract_eq (litTrie : BinTrie Nat) (lits : Array UInt64)
    (htrie : ∀ i (hi : i < lits.size), litTrie.getK 0 i = (lits[i]).toNat) :
    ∀ {cnt off : Nat} {ls : List UInt64}, extractLitLimbs? lits off cnt = some ls →
      limbsToNatK litTrie cnt off = limbsToNat ls ∧ extractLimbsK litTrie cnt off = ls ∧
      nonZeroTopLimbK litTrie off cnt = nonZeroTopLimbB ls
  | 0, _, _, h => by rcases Option.some.inj h with rfl; exact ⟨rfl, rfl, rfl⟩
  | c + 1, off, _, h => by
    dsimp only [extractLitLimbs?] at h
    exact (dite_none_some h).elim fun hoff h => by
      generalize hrest : extractLitLimbs? lits (off + 1) c = or at h
      cases or with | none => cases h | some rest =>
        rcases Option.some.inj h with rfl
        have hrec := limbsToNatK_and_extract_eq litTrie lits htrie hrest; have h0 := htrie off hoff
        refine ⟨by
            change Nat.add (litTrie.getK 0 off)
              (Nat.mul (limbsToNatK litTrie c (off + 1)) 18446744073709551616) = _
            rw [h0, hrec.1]; rfl,
          by change UInt64.ofNat (litTrie.getK 0 off) :: extractLimbsK litTrie c (off + 1) = _
             rw [h0, UInt64.ofNat_toNat, hrec.2.1], ?_⟩
        cases c with
        | zero =>
          rcases Option.some.inj hrest with rfl; dsimp only [nonZeroTopLimbK, nonZeroTopLimbB]
          change notK (Nat.beq (litTrie.getK 0 (off + 0)) 0) = ((lits[off]'hoff) != 0)
          rw [Nat.add_zero, h0, notK_eq_not]
          cases hzero : (lits[off]'hoff == 0)
          · have hnz : (lits[off]'hoff).toNat ≠ 0 := fun hn0 => by
              have hz : lits[off]'hoff = 0 := UInt64.toNat_inj.mp hn0; rw [hz] at hzero; cases hzero
            rw [(nat_beq_false_iff _ _).mpr hnz]; dsimp only [bne]; rw [hzero]
          · rw [beq_iff_eq.mp hzero]; rfl
        | succ c' =>
          have hrl := extractLitLimbs?_length hrest
          cases hrc : rest with | nil => rw [hrc] at hrl; cases hrl | cons _ _ =>
            have htop := hrec.2.2; rw [hrc] at htop; unfold nonZeroTopLimbK at htop ⊢
            rw [show Nat.beq (c' + 1 + 1) 0 = false from rfl, condK_false]
            rw [show Nat.beq (c' + 1) 0 = false from rfl, condK_false] at htop
            rw [show Nat.add off (Nat.sub (c' + 1 + 1) 1) =
              Nat.add (off + 1) (Nat.sub (c' + 1) 1) from (add_succ_eq off c').symm, htop]; rfl

/-! ### Operator Equivalence (`evalPureOpK` = `evalPureOp?`) & Typing Soundness -/

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem mux16K_map {α β : Sort _} (f : α → β) (lo : Nat)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) :
    f (mux16K lo x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) =
    mux16K lo (f x0) (f x1) (f x2) (f x3) (f x4) (f x5) (f x6) (f x7)
              (f x8) (f x9) (f x10) (f x11) (f x12) (f x13) (f x14) (f x15) := by
  unfold mux16K mux8K mux4K
  cases Nat.beq (Nat.land lo 8) 0 <;> cases Nat.beq (Nat.land lo 4) 0 <;>
    cases Nat.beq (Nat.land lo 2) 0 <;> cases Nat.beq (Nat.land lo 1) 0 <;> rfl
private theorem mux16K_congr {α : Sort _} {lo : Nat}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15) :
    mux16K lo a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =
    mux16K lo b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl
private theorem castDynListFast?_eq_fun {R : Type} {U D : Nat → Type} :
    @castDynListFast? R U D = @castDynList? R U D :=
  funext fun σ => funext fun vs => castDynListFast?_eq_castDynList? σ vs
private theorem castDynToSort?_eq_fun {R : Type} {U D : Nat → Type} :
    @castDynToSort? R U D = @castDynVal? R U D :=
  funext fun σ => funext fun dv => castDynToSort?_eq_castDynVal? σ dv
private theorem foldLeft1K_eq_fun : @foldLeft1K = @foldLeft1 :=
  funext fun _ => funext fun f => funext fun u => funext fun xs => foldLeft1K_eq_foldLeft1 f u xs

private theorem evalBlock0K_eq_mux (tm : TheoryModel) (ds : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) (lo : Nat) :
    evalBlock0K tm lo vals =
      evalTheoryOp? tm (mux16K lo .symRef .symApp .boolTrue .boolFalse .intPos .intNeg .bvLit
        .strLit .not .and .or .xor .implies .eq .distinct .ite) ds vals := by
  rw [evalBlock0K_eq_mux16K,
      mux16K_map (fun (fn : ∀ t : TheoryModel, List (DynVal t.R t.U t.D) → _) => fn tm vals),
      mux16K_map (fun o => evalTheoryOp? tm o ds vals)]
  refine mux16K_congr rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    rcases castDynList? .bool vals with _ | ⟨_ | ⟨_, _ | _⟩⟩ <;> rfl
  · dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun, foldLeft1K_eq_fun]
    cases castDynList? .bool vals <;> rfl
  · dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun, foldLeft1K_eq_fun]
    cases castDynList? .bool vals <;> rfl
  · dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun, foldLeft1K_eq_fun]
    cases castDynList? .bool vals <;> rfl
  · dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    rcases castDynList? .bool vals with _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl
  · rcases vals with _ | ⟨⟨σ0, v0⟩, tl⟩; · rfl
    dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    rcases castDynList? σ0 (⟨σ0, v0⟩ :: tl) with _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl
  · rcases vals with _ | ⟨⟨σ0, v0⟩, tl⟩; · rfl
    dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    cases castDynList? σ0 (⟨σ0, v0⟩ :: tl) <;> rfl
  · rcases vals with _ | ⟨dvC, _ | ⟨⟨σ, _⟩, _ | ⟨dvE, _ | _⟩⟩⟩ <;> try rfl
    dsimp only [evalTheoryOp?]; rw [castDynToSort?_eq_fun]
    cases castDynVal? .bool dvC <;> cases castDynVal? σ dvE <;> rfl
private theorem evalBlock2K_eq_mux (tm : TheoryModel) (ds : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) (lo : Nat) :
    evalBlock2K tm lo vals =
      evalTheoryOp? tm (mux16K lo .intNegOp .intAbs .intAdd .intSub .intMul .intDiv .intMod
        .intDivTotal .intModTotal .intLe .intLt .intGe .intGt .intPow2 .intLog2 .intIsPow2)
        ds vals := by
  unfold evalBlock2K
  rw [mux16K_map (fun (fn : ∀ t : TheoryModel, List (DynVal t.R t.U t.D) → _) => fn tm vals),
      mux16K_map (fun o => evalTheoryOp? tm o ds vals)]
  dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun, foldLeft1K_eq_fun]
  rcases castDynList? .int vals with _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl
private theorem evalBlock3K_eq_mux (tm : TheoryModel) (ds : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) (lo : Nat) :
    evalBlock3K tm lo vals =
      evalTheoryOp? tm (mux16K lo .toReal .toInt .isInt .realNegOp .realAbs .realAdd .realSub
        .realMul .realDiv .realDivTotal .realLe .realLt .realGe .realGt .realLit .symRef)
        ds vals := by
  unfold evalBlock3K; rw [mux16K_map (fun o => evalTheoryOp? tm o ds vals)]
  dsimp only [evalTheoryOp?]; rw [castDynListFast?_eq_fun, foldLeft1K_eq_fun]
  refine mux16K_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
  · rcases castDynList? .int vals with _ | ⟨_ | ⟨_, _ | _⟩⟩ <;> rfl
  all_goals rcases castDynList? .real vals with _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl
private theorem evalBlock4K_eq_mux (tm : TheoryModel) (ds : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) (lo : Nat) :
    evalBlock4K tm lo vals =
      evalTheoryOp? tm (mux16K lo .bvnot .bvneg .bvnego .bvand .bvor .bvxor .bvnand .bvnor
        .bvxnor .bvadd .bvsub .bvmul .bvudiv .bvurem .bvsdiv .bvsrem) ds vals := by
  unfold evalBlock4K; rw [mux16K_map (fun o => evalTheoryOp? tm o ds vals)]; extract_lets binK naryK
  have hbin : ∀ f, binK f = match (generalizing := false) vals with
      | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bv w, f x y⟩
      | _ => none := by
    clear naryK; intro f; dsimp only [binK]
    (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl); dsimp only
    rw [castDynToSort?_eq_castDynVal?]; cases castDynVal? (.bv _) dv2 <;> rfl
  have hnary : ∀ u f, naryK u f = match (generalizing := false) vals with
      | ⟨.bv w, _⟩ :: _ => do
        let xs ← castDynList? (.bv w) vals
        some ⟨.bv w, foldLeft1 (α := BitVec w) (f (w := w)) (u w) xs⟩
      | _ => none := by
    clear binK hbin; intro u f; dsimp only [naryK]
    (rcases vals with _ | ⟨⟨σ0, v0⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    dsimp only; rw [castDynListFast?_eq_castDynList?, foldLeft1K_eq_fun]
    cases castDynList? (.bv _) (⟨.bv _, v0⟩ :: tl) <;> rfl
  exact mux16K_congr rfl rfl rfl (hnary _ _) (hnary _ _) (hnary _ _) (hbin _) (hbin _)
    (hbin _) (hnary _ _) (hbin _) (hnary _ _) (hbin _) (hbin _) (hbin _) (hbin _)
private theorem evalBlock5K_eq_mux (tm : TheoryModel) (nt : BinTrie (Option Nat))
    (natAt? : Nat → Option Nat) (ds : SmtSort) (ch : List Nat)
    (hnat : ∀ c ∈ ch, nt.getK none c = natAt? c)
    (vals : List (DynVal tm.R tm.U tm.D)) (lo : Nat) :
    evalBlock5K tm nt lo ch vals =
      evalPureOpWith? tm natAt? (mux16K lo .bvsmod .bvshl .bvlshr .bvashr .bvcomp .bvconcat
        .bvextract .bvZeroExtend .bvSignExtend .bvRepeat .bvRotateLeft .bvRotateRight
        .bvult .bvule .bvugt .bvuge) ds ch vals := by
  unfold evalBlock5K; rw [mux16K_map (fun o => evalPureOpWith? tm natAt? o ds ch vals)]
  extract_lets binK cmpK indK
  have hbin : ∀ f, binK f = match (generalizing := false) vals with
      | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bv w, f x y⟩
      | _ => none := by
    clear cmpK indK hnat; intro f; dsimp only [binK]
    (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl); dsimp only
    rw [castDynToSort?_eq_castDynVal?]; cases castDynVal? (.bv _) dv2 <;> rfl
  have hcmp : ∀ f, cmpK f = match (generalizing := false) vals with
      | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bool, f x y⟩
      | _ => none := by
    clear binK indK hbin hnat; intro f; dsimp only [cmpK]
    (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl); dsimp only
    rw [castDynToSort?_eq_castDynVal?]; cases castDynVal? (.bv _) dv2 <;> rfl
  have hind : ∀ outW f, indK outW f = match (generalizing := false) ch, vals with
      | [cK, _], [_, ⟨.bv w, x⟩] => do let k ← natAt? cK; some ⟨.bv (outW w k), f k x⟩
      | _, _ => none := by
    clear binK cmpK hbin hcmp; intro outW f; dsimp only [indK]
    (rcases ch with _ | ⟨cK, _ | ⟨_, _ | _⟩⟩ <;> try rfl)
    (rcases vals with _ | ⟨_, _ | ⟨⟨σx, _⟩, tl⟩⟩ <;> try rfl); (cases σx <;> try rfl)
    (rcases tl with _ | _ <;> try rfl); dsimp only
    rw [hnat cK (List.mem_cons_self ..)]; cases natAt? cK <;> rfl
  refine mux16K_congr (hbin _) (hbin _) (hbin _) (hbin _) ?_ ?_ ?_
    (hind _ _) (hind _ _) (hind _ _) (hind _ _) (hind _ _) (hcmp _) (hcmp _) (hcmp _) (hcmp _)
  · clear binK cmpK indK hbin hcmp hind hnat
    (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl); dsimp only [evalPureOpWith?, evalTheoryOp?]
    rw [castDynToSort?_eq_castDynVal?]; cases castDynVal? (.bv _) dv2 <;> rfl
  · clear binK cmpK indK hbin hcmp hind hnat
    dsimp only [evalPureOpWith?, evalTheoryOp?]; cases evalBvConcat? vals <;> rfl
  · clear binK cmpK indK hbin hcmp hind
    (rcases ch with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨_, _ | _⟩⟩⟩ <;> try rfl)
    (rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨⟨σx, _⟩, tl⟩⟩⟩ <;> try rfl); (cases σx <;> try rfl)
    (rcases tl with _ | _ <;> try rfl); dsimp only [evalPureOpWith?]
    rw [hnat cHi (List.mem_cons_self ..), hnat cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
    cases natAt? cHi <;> cases natAt? cLo <;> rfl
private theorem evalBlock6K_eq_mux (tm : TheoryModel) (nt : BinTrie (Option Nat))
    (natAt? : Nat → Option Nat) (ds : SmtSort) (ch : List Nat)
    (hnat : ∀ c ∈ ch, nt.getK none c = natAt? c)
    (vals : List (DynVal tm.R tm.U tm.D)) (lo : Nat) :
    evalBlock6K tm nt lo ch vals =
      evalPureOpWith? tm natAt? (mux16K lo .bvslt .bvsle .bvsgt .bvsge .bvuaddo .bvsaddo
        .bvumulo .bvsmulo .bvusubo .bvssubo .bvsdivo .intToBv .ubvToInt .sbvToInt .bvSize
        .symRef) ds ch vals := by
  unfold evalBlock6K; rw [mux16K_map (fun o => evalPureOpWith? tm natAt? o ds ch vals)]
  extract_lets cmpK
  have hcmp : ∀ f, cmpK f = match (generalizing := false) vals with
      | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bool, f x y⟩
      | _ => none := by
    clear hnat; intro f; dsimp only [cmpK]
    (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl); dsimp only
    rw [castDynToSort?_eq_castDynVal?]; cases castDynVal? (.bv _) dv2 <;> rfl
  refine mux16K_congr (hcmp _) (hcmp _) (hcmp _) (hcmp _) (hcmp _) (hcmp _) (hcmp _) (hcmp _)
    (hcmp _) (hcmp _) (hcmp _) ?_ rfl rfl rfl rfl
  clear cmpK hcmp; (rcases ch with _ | ⟨cW, _ | ⟨_, _ | _⟩⟩ <;> try rfl)
  (rcases vals with _ | ⟨_, _ | ⟨⟨σx, _⟩, tl⟩⟩ <;> try rfl); (cases σx <;> try rfl)
  (rcases tl with _ | _ <;> try rfl)
  dsimp only [evalPureOpWith?]; rw [hnat cW (List.mem_cons_self ..)]; cases natAt? cW <;> rfl
private theorem evalBlock89BK_op_eq (tm : TheoryModel) (ds : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) :
    (evalBlock89BK tm 9 1 ds vals = evalTheoryOp? tm .intDivByZero ds vals) ∧
    (evalBlock89BK tm 9 2 ds vals = evalTheoryOp? tm .modByZero ds vals) ∧
    (evalBlock89BK tm 9 3 ds vals = evalTheoryOp? tm .realDivByZero ds vals) ∧
    (evalBlock89BK tm 8 0 ds vals = evalTheoryOp? tm .arraySelect ds vals) ∧
    (evalBlock89BK tm 9 4 ds vals = evalTheoryOp? tm .arrayDeqDiff ds vals) ∧
    (evalBlock89BK tm 8 1 ds vals = evalTheoryOp? tm .arrayStore ds vals) ∧
    (evalBlock89BK tm 8 2 ds vals = evalTheoryOp? tm .arrayConst ds vals) ∧
    (evalBlock89BK tm 11 2 ds vals = evalTheoryOp? tm .seqConcat ds vals) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    rcases castDynList? .int vals with _ | ⟨_ | ⟨_, _ | _⟩⟩ <;> rfl
  · dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    rcases castDynList? .int vals with _ | ⟨_ | ⟨_, _ | _⟩⟩ <;> rfl
  · dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    rcases castDynList? .real vals with _ | ⟨_ | ⟨_, _ | _⟩⟩ <;> rfl
  · (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl)
    dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynToSort?_eq_fun]
    cases castDynVal? _ dv2 <;> rfl
  · (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dv2, _ | _⟩ <;> try rfl)
    dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynToSort?_eq_fun]
    cases castDynVal? (.array _ _) dv2 <;> rfl
  · (rcases vals with _ | ⟨⟨σ0, _⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    (rcases tl with _ | ⟨dvI, _ | ⟨dvE, _ | _⟩⟩ <;> try rfl)
    dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynToSort?_eq_fun]
    cases castDynVal? _ dvI <;> cases castDynVal? _ dvE <;> rfl
  · (cases ds <;> try rfl); (rcases vals with _ | ⟨dvE, _ | _⟩ <;> try rfl)
    dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynToSort?_eq_fun]
    cases castDynVal? _ dvE <;> rfl
  · (rcases vals with _ | ⟨⟨σ0, v0⟩, tl⟩ <;> try rfl); (cases σ0 <;> try rfl)
    dsimp only [evalBlock89BK, evalTheoryOp?]; rw [castDynListFast?_eq_fun]
    cases castDynList? (.seq _) (⟨.seq _, v0⟩ :: tl) <;> rfl
private theorem evalPureOpK_eq_evalPureOpWith? (tm : TheoryModel) (nt : BinTrie (Option Nat))
    (natAt? : Nat → Option Nat) (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (hnatCh : ∀ c ∈ children, nt.getK none c = natAt? c)
    (vals : List (DynVal tm.R tm.U tm.D)) :
    evalPureOpK tm nt op.toUInt16.toNat declSort children vals =
      evalPureOpWith? tm natAt? op declSort children vals := by
  cases op with
  | not => exact evalBlock0K_eq_mux tm declSort vals 8
  | and => exact evalBlock0K_eq_mux tm declSort vals 9
  | or => exact evalBlock0K_eq_mux tm declSort vals 10
  | xor => exact evalBlock0K_eq_mux tm declSort vals 11
  | implies => exact evalBlock0K_eq_mux tm declSort vals 12
  | eq => exact evalBlock0K_eq_mux tm declSort vals 13
  | distinct => exact evalBlock0K_eq_mux tm declSort vals 14
  | ite => exact evalBlock0K_eq_mux tm declSort vals 15
  | intNegOp | intAbs | intAdd | intSub | intMul | intDiv | intMod | intDivTotal | intModTotal
  | intLe | intLt | intGe | intGt | intPow2 | intLog2 | intIsPow2 =>
    exact evalBlock2K_eq_mux tm declSort vals _
  | toReal | toInt | isInt | realNegOp | realAbs | realAdd | realSub | realMul | realDiv
  | realDivTotal | realLe | realLt | realGe | realGt =>
    exact evalBlock3K_eq_mux tm declSort vals _
  | bvnot | bvneg | bvnego | bvand | bvor | bvxor | bvnand | bvnor | bvxnor | bvadd | bvsub
  | bvmul | bvudiv | bvurem | bvsdiv | bvsrem => exact evalBlock4K_eq_mux tm declSort vals _
  | bvsmod | bvshl | bvlshr | bvashr | bvcomp | bvconcat | bvextract | bvZeroExtend
  | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight | bvult | bvule | bvugt | bvuge =>
    exact evalBlock5K_eq_mux tm nt natAt? declSort children hnatCh vals _
  | bvslt | bvsle | bvsgt | bvsge | bvuaddo | bvsaddo | bvumulo | bvsmulo | bvusubo | bvssubo
  | bvsdivo | intToBv | ubvToInt | sbvToInt | bvSize =>
    exact evalBlock6K_eq_mux tm nt natAt? declSort children hnatCh vals _
  | intDivByZero => exact (evalBlock89BK_op_eq tm declSort vals).1
  | modByZero => exact (evalBlock89BK_op_eq tm declSort vals).2.1
  | realDivByZero => exact (evalBlock89BK_op_eq tm declSort vals).2.2.1
  | arraySelect => exact (evalBlock89BK_op_eq tm declSort vals).2.2.2.1
  | arrayDeqDiff => exact (evalBlock89BK_op_eq tm declSort vals).2.2.2.2.1
  | arrayStore => exact (evalBlock89BK_op_eq tm declSort vals).2.2.2.2.2.1
  | arrayConst => exact (evalBlock89BK_op_eq tm declSort vals).2.2.2.2.2.2.1
  | seqConcat => exact (evalBlock89BK_op_eq tm declSort vals).2.2.2.2.2.2.2
  | _ => rfl
public theorem evalPureOpK_eq_evalPureOp? {sig : Sig} (p : Prob) (M₀ : Model sig)
    (natTrie : BinTrie (Option Nat)) (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (hnatCh : ∀ c ∈ children, natTrie.getK none c = p.natLitAt? c)
    (vals : List (DynVal M₀.R M₀.U M₀.D)) :
    evalPureOpK (toTheoryModel M₀) natTrie op.toUInt16.toNat declSort children vals =
      evalPureOp? p M₀ op declSort children vals :=
  evalPureOpK_eq_evalPureOpWith? (toTheoryModel M₀) natTrie p.natLitAt? op declSort children
    hnatCh vals
private theorem allVarSymNodesB_false_of_noVar (acc : Array ValidNodeInfo)
    (hno : ∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none) :
    ∀ (cs : List Nat), cs ≠ [] → allVarSymNodesB acc cs = false
  | [], hne => (hne rfl).elim
  | c :: _, _ => by
    dsimp only [allVarSymNodesB]
    by_cases hc : c < acc.size
    · rw [dite_eq_left hc, hno c hc]; rfl
    · rw [dite_eq_right hc]
private theorem checkOpTypingB_not_binder {acc : Array ValidNodeInfo}
    (hnoVar : ∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none)
    {op : NodeOp} {children : List Nat} {declSort : SmtSort}
    (htyp : checkOpTypingB acc op children declSort = true) : isBinderNodeOp op = false := by
  apply Bool.eq_false_iff.mpr; intro hb
  have hfe (hb0 : op = .forallOp ∨ op = .existsOp) : False := by
    rcases hb0 with rfl | rfl <;> (
      dsimp only [checkOpTypingB] at htyp; have hty := (Wire.ite_false_elim htyp).2
      generalize splitInitLast? children = osp at hty
      cases osp with | none => cases hty | some sp =>
        rcases sp with ⟨vns, _⟩; dsimp only at hty
        cases hne : vns.isEmpty
        · rw [allVarSymNodesB_false_of_noVar acc hnoVar vns
            (List.isEmpty_eq_false_iff.mp hne), hne] at hty; cases hty
        · rw [hne] at hty; cases hty)
  rcases (Wire.isBinderNodeOp_eq_true_iff op).mp hb with rfl | rfl | rfl
  · exact hfe (.inl rfl)
  · exact hfe (.inr rfl)
  · dsimp only [checkOpTypingB] at htyp; cases htyp
private theorem checkOpTypingB_evalPureOp?_some {sig : Sig} (p : Prob) (M₀ : Model sig)
    (acc : Array ValidNodeInfo)
    (hnatAcc : ∀ c (hc : c < acc.size), (acc[c]'hc).natLit? = p.natLitAt? c)
    (hnoVar : ∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none)
    (op : NodeOp) (children : List Nat) (declSort : SmtSort)
    (hchAcc : ∀ c ∈ children, c < acc.size) (vals : List (DynVal M₀.R M₀.U M₀.D))
    (hvalsSorts : vals.map Sigma.fst =
      children.map (fun c => if h : c < acc.size then acc[c].sort else .bool))
    (htyp : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value M₀.R M₀.U M₀.D declSort,
      evalPureOp? p M₀ op declSort children vals = some ⟨declSort, v⟩ :=
  Wire.evalPureOpWith?_sound (toTheoryModel M₀) p.natLitAt?
    (checkOpTypingB_not_binder hnoVar htyp) htyp hvalsSorts
    (fun c hc => by rw [dite_eq_left (hchAcc c hc), hnatAcc c (hchAcc c hc)])

/-! ### Full Bottom-Up `evalNodesK` Simulation (`evalNodesK_get_eq_evalNode`) -/

private theorem dite_true_eq {P : Prop} [inst : Decidable P] {α : Sort _}
    (hp : P) (t : P → α) (e : ¬ P → α) : dite P t e = t hp := by
  cases inst with | isTrue _ => rfl | isFalse hnp => exact (hnp hp).elim
private abbrev toUInt16_of_nodeOpOfUInt16? := @NodeOp.toUInt16_of_ofUInt16?

private theorem node_w2_unpack (r : NodeRec) :
    let w2 := (r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)).toNat
    w16 w2 = r.op.toNat ∧ Nat.shiftRight w2 16 = r.ar.toUInt16.toNat := by
  have hraw : NodeRec.ofRaw? r.toRaw = some r := NodeRec.ofRaw?_toRaw r
  unfold NodeRec.ofRaw? NodeRec.toRaw at hraw
  exact (optBind_some hraw).elim fun ar' ha => by
    have hraw' := Option.some.inj ha.2
    have harEq : ar' = r.ar := congrArg NodeRec.ar hraw'; subst harEq
    refine ⟨?_, ?_⟩
    · change (r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)).toNat &&& 65535 = r.op.toNat
      rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact congrArg UInt16.toNat (congrArg NodeRec.op hraw')
    · let w : UInt32 := r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16)
      have hw16 : (w >>> 16).toNat < 65536 := by
        rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul w.toBitVec.isLt
      have hhiNat : (w >>> 16).toUInt16.toNat = r.ar.toUInt16.toNat :=
        congrArg UInt16.toNat (toUInt16_of_arityCodeOfUInt16? ha.1).symm
      have hmod : (w >>> 16).toUInt16.toNat = (w >>> 16).toNat := Nat.mod_eq_of_lt hw16
      rw [hmod, UInt32.toNat_shiftRight] at hhiNat; exact hhiNat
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
  have hd' := hdomEq.trans (congrArg FunSig.args hfEq).symm
  have hr' := hretEq.trans (congrArg FunSig.ret hfEq).symm
  have h1 := (hcast hd' hr' (M.syms.get symId).interp ((M.toModel hd hfit).sym fIdx)
    (by dsimp only [KModel.toModel]; exact dite_true_eq ⟨hd', hr'⟩ _ _)).symm
  rwa [hargsVal] at h1
private theorem validateNodeRec?_noVar {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    (hAllFun : ∀ k : Nat, syms[k]? = (syms[k]?).map fun (e : SymKind × FunSig) => (.funSym, e.2))
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (hv : validateNodeRec? pool lits sorts syms acc r = some info) :
    r.sortId.toNat < sorts.size ∧ info.varSymId? = none := by
  rcases r with ⟨a0, a1, rop, ar, sid⟩; cases ar with
  | literal =>
    exact (Wire.validateNodeRec?_lit_inv hv rfl).elim fun hs e1 =>
      e1.elim fun _ e2 => e2.elim fun _ hl => ⟨hs, hl.2.2.2.2.1⟩
  | inline0 | inline1 | inline2 =>
    dsimp only [validateNodeRec?] at hv
    exact (dite_none_some hv).elim fun hs hv => (optBind_some hv).elim fun _ ho =>
      ⟨hs, (ite_some_true (ite_none_false ho.2).2).2 ▸ rfl⟩
  | pooled =>
    dsimp only [validateNodeRec?] at hv
    exact (dite_none_some hv).elim fun hs hv => (optBind_some hv).elim fun _ ho =>
      (optBind_some (ite_none_false ho.2).2).elim fun _ hc => ⟨hs, (ite_some_true hc.2).2 ▸ rfl⟩
  | symRef =>
    dsimp only [validateNodeRec?] at hv
    exact (dite_none_some hv).elim fun hs hv => (optBind_some hv).elim fun _ ho =>
      (dite_none_some (ite_none_false ho.2).2).elim fun hSym hv => by
        have hfk := hAllFun a0.toNat; rw [Array.getElem?_eq_getElem hSym] at hfk
        rcases hse : syms[a0.toNat]'hSym with ⟨sk, fs⟩
        rw [hse] at hfk hv; obtain rfl := (Prod.mk.inj (Option.some.inj hfk)).1
        exact ⟨hs, (ite_some_true hv).2 ▸ rfl⟩
  | symApp =>
    dsimp only [validateNodeRec?] at hv
    exact (dite_none_some hv).elim fun hs hv => (optBind_some hv).elim fun _ ho =>
      (dite_none_some (ite_none_false ho.2).2).elim fun hOff hv =>
      (dite_none_some hv).elim fun hSym hv => by
        rcases hse : syms[(pool[a0.toNat]'hOff).toNat]'hSym with ⟨sk, fs⟩
        rw [hse] at hv; dsimp only at hv
        exact (optBind_some (ite_none_false hv).2).elim fun _ hc =>
          ⟨hs, (ite_some_true hc.2).2 ▸ rfl⟩
private theorem validateNodeTable?_size {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {nodesOut : Array ValidNodeInfo}
    (rs : List NodeRec) (acc : Array ValidNodeInfo)
    (h : validateNodeTable? pool lits sorts syms rs acc = some nodesOut) :
    nodesOut.size = acc.size + rs.length :=
  (Wire.tableFold_inv (validateNodeRec? pool lits sorts syms)
    (fun rs acc => validateNodeTable? pool lits sorts syms rs acc) (fun _ => rfl)
    (fun r _ acc => by
      dsimp only [validateNodeTable?]; cases validateNodeRec? pool lits sorts syms acc r <;> rfl)
    rs acc nodesOut h).2.1
private theorem validateNodeTable?_step_inv {p : Prob} (syms : Array (SymKind × FunSig))
    (hAllFun : ∀ k : Nat, syms[k]? = (syms[k]?).map fun (e : SymKind × FunSig) => (.funSym, e.2))
    (nodesOut : Array ValidNodeInfo) :
    ∀ (rs : List NodeRec) (acc : Array ValidNodeInfo),
      validateNodeTable? p.pool p.lits p.resolvedSorts syms rs acc = some nodesOut →
      (∀ c (hc : c < acc.size), (acc[c]'hc).varSymId? = none) →
      ArrayPrefix acc nodesOut ∧ nodesOut.size = acc.size + rs.length ∧
      (∀ c (hc : c < nodesOut.size), (nodesOut[c]'hc).varSymId? = none) ∧
      ∀ k (hk : k < rs.length),
        validateNodeRec? p.pool p.lits p.resolvedSorts syms
          (Array.extract nodesOut 0 (acc.size + k)) rs[k] = nodesOut[acc.size + k]?
  | [], acc, h, hno => by
    rcases Option.some.inj h with rfl
    exact ⟨arrayPrefix_refl _, (Nat.add_zero _).symm, hno, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | r :: rs, acc, h, hno => by
    dsimp only [validateNodeTable?] at h
    generalize hvr : validateNodeRec? p.pool p.lits p.resolvedSorts syms acc r = ov at h
    cases ov with | none => cases h | some info =>
      have hno' : ∀ c (hc : c < (acc.push info).size),
          ((acc.push info)[c]'hc).varSymId? = none := by
        intro c hc; by_cases hlt : c < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hno c hlt
        · have heq := Nat.le_antisymm (Nat.le_of_lt_succ (by rwa [Array.size_push] at hc))
            (Nat.le_of_not_lt hlt)
          subst heq; rw [Array.getElem_push_eq]; exact (validateNodeRec?_noVar hAllFun hvr).2
      have hrec := validateNodeTable?_step_inv syms hAllFun nodesOut rs (acc.push info) h hno'
      have hpfx := arrayPrefix_trans (arrayPrefix_push acc info) hrec.1
      have hextrAcc : Array.extract nodesOut 0 acc.size = acc := by
        apply Array.ext
        · rw [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hpfx.1]
        · intro j _ hj2; have h1 := hpfx.2 j hj2
          rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj2 hpfx.1)] at h1
          simpa only [Array.getElem_extract, Nat.zero_add] using Option.some.inj h1
      refine ⟨hpfx, by rw [hrec.2.1, Array.size_push, List.length_cons, add_succ_eq],
        hrec.2.2.1, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget := hrec.1.2 acc.size (by rw [Array.size_push]; exact Nat.lt_succ_self _)
        rw [Array.getElem_push_eq] at hget
        rw [Nat.add_zero, List.getElem_cons_zero, hextrAcc, hvr, hget]
      | succ k' =>
        have h1 := hrec.2.2.2 k' (Nat.lt_of_succ_lt_succ hk)
        rwa [Array.size_push, add_succ_eq] at h1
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
      off + cnt ≤ p.pool.size → extractPoolChildren? p.pool selfId off cnt = some rawIds →
      ∃ bcs : List { c : Nat // c < selfId },
        extractBoundedPoolChildren? p.pool selfId off cnt = some bcs ∧
        bcs.map Subtype.val = rawIds ∧ (∀ c ∈ rawIds, c < selfId) ∧
        collectPoolChildrenK M poolTrie st (Nat.shiftRight (Nat.sub selfId 1) 3) selfId cnt off =
          some (rawIds, bcs.map fun ⟨c, _⟩ => p.evalNode (M.toModel hd hfit) c VarEnv.empty)
  | 0, _, _, _, hextr => by
    rcases Option.some.inj hextr with rfl
    exact ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | k + 1, off, _, hbound, hextr => by
    have hoff := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hbound
    dsimp only [extractPoolChildren?] at hextr; rw [dite_eq_left hoff] at hextr
    by_cases hc0 : (p.pool[off]'hoff).toNat < selfId
    · rw [ite_eq_left hc0] at hextr
      generalize hrest : extractPoolChildren? p.pool selfId (off + 1) k = orest at hextr
      cases orest with | none => cases hextr | some restIds =>
        rcases Option.some.inj hextr with rfl
        exact (collectPoolChildrenK_eq M hd hfit poolTrie hpoolTrie st selfId hselfLe htbl
          k (off + 1) restIds (by rw [add_succ_eq]; exact hbound) hrest).elim fun bRest hr =>
          (htbl (p.pool[off]'hoff).toNat hc0).elim fun v0 hv0 => by
          refine ⟨⟨(p.pool[off]'hoff).toNat, hc0⟩ :: bRest,
            by dsimp only [extractBoundedPoolChildren?]
               rw [dite_eq_left hoff, dite_eq_left hc0, hr.1],
            congrArg _ hr.2.1,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hc0) (hr.2.2.1 c), ?_⟩
          let curHi := Nat.shiftRight (Nat.sub selfId 1) 3
          have hstepC : collectPoolChildrenK M poolTrie st curHi selfId (k + 1) off =
            condK (natLtK (poolTrie.getK 0 off) selfId) (Option.rec none (fun entry =>
              Option.rec none (fun rest => some (poolTrie.getK 0 off :: rest.1,
                ⟨M.sorts.get entry.1, entry.2⟩ :: rest.2))
                (collectPoolChildrenK M poolTrie st curHi selfId k (off + 1)))
              (pagedLookup8K none curHi st (poolTrie.getK 0 off))) none := rfl
          rw [hstepC, hpoolTrie off hoff, (natLtK_eq_true_iff _ _).mpr hc0, condK_true, hv0.1]
          dsimp only; rw [hr.2.2.2]; dsimp only; rw [hv0.2]; rfl
    · rw [ite_eq_right hc0] at hextr; cases hextr
private theorem packNodeResultK_self (M : KModel) (prob sid : Nat)
    (v : Value M.R M.U M.D (M.sorts.get sid)) :
    packNodeResultK M (prob := prob) sid (some ⟨M.sorts.get sid, v⟩) = some ⟨sid, v⟩ := by
  unfold packNodeResultK; dsimp only; rw [castDynToSort?_eq_castDynVal?, Wire.castDynVal?_self]
private theorem dynVal_cast_symm {R : Type} {U D : Nat → Type} {σ1 σ2 : SmtSort}
    (h : σ1 = σ2) (v : Value R U D σ2) : (⟨σ1, h.symm ▸ v⟩ : DynVal R U D) = ⟨σ2, v⟩ := by
  subst h; rfl
private theorem pack_cast_eq (M : KModel) (prob sid : Nat) {σ : SmtSort}
    (h : M.sorts.get sid = σ) (v : Value M.R M.U M.D σ) :
    packNodeResultK M (prob := prob) sid (some ⟨σ, v⟩) =
      some ⟨sid, (h.symm ▸ v : Value M.R M.U M.D (M.sorts.get sid))⟩ ∧
    (⟨M.sorts.get sid, (h.symm ▸ v : Value M.R M.U M.D (M.sorts.get sid))⟩ :
      DynVal M.R M.U M.D) = ⟨σ, v⟩ :=
  ⟨by rw [← dynVal_cast_symm h v]; exact packNodeResultK_self M prob sid (h.symm ▸ v),
   dynVal_cast_symm h v⟩
private theorem extractLitLimbs?_of_le (lits : Array UInt64) :
    ∀ cnt off, off + cnt ≤ lits.size → ∃ ls, extractLitLimbs? lits off cnt = some ls
  | 0, _, _ => ⟨[], rfl⟩
  | c + 1, off, hle => by
    have hoff := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ c)) hle
    exact (extractLitLimbs?_of_le lits c (off + 1) (by rw [add_succ_eq]; exact hle)).elim
      fun ls hls =>
        ⟨lits[off]'hoff :: ls, by dsimp only [extractLitLimbs?]; rw [dite_eq_left hoff, hls]⟩
private theorem evalNatLitValK_eq_natLitAt? (M : KModel) (p : Prob)
    (hsortsAgree : ∀ sid < p.sorts.size, M.sorts.get sid = p.sortOf sid) (litTrie : BinTrie Nat)
    (hLitTrie : ∀ idx (hi : idx < p.lits.size), litTrie.getK 0 idx = (p.lits[idx]).toNat)
    (k : Nat) (hk : k < p.nodes.size) (hsid : (p.nodes[k]'hk).sortId.toNat < p.sorts.size) :
    evalNatLitValK M p.sorts.size p.lits.size litTrie
      (littleEndian (p.nodes[k]'hk).toBytesLE) = p.natLitAt? k := by
  let r := p.nodes[k]'hk
  have hraw := rawRecord_fields_of_littleEndian r.toRaw; have hw2 := node_w2_unpack r
  unfold evalNatLitValK NodeRec.toBytesLE Prob.natLitAt?
  rw [hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2, Array.getElem?_eq_getElem hk,
    show p.nodes[k]'hk = r from rfl]
  dsimp only [NodeRec.toRaw, bind, Option.bind]
  rw [hw2.1, hw2.2, (natLtK_eq_true_iff _ _).mpr hsid, hsortsAgree _ hsid]
  by_cases har : r.ar = .literal
  · rw [har, show ArityCode.literal.toUInt16.toNat = 4 from rfl, show Nat.beq 4 4 = true from rfl]
    by_cases hop : r.op = NodeOp.intPos.toUInt16
    · rw [hop, show NodeOp.intPos.toUInt16.toNat = 4 from rfl, show Nat.beq 4 4 = true from rfl,
        nat_add_eq]
      by_cases hle : r.a0.toNat + r.a1.toNat ≤ p.lits.size
      · rw [(natLeK_eq_true_iff _ _).mpr hle, show (ArityCode.literal != .literal) = false from rfl,
            bne_self_eq_false, decide_eq_false (Nat.not_lt.mpr hle)]
        dsimp only [Bool.false_or, andK, condK]
        exact (extractLitLimbs?_of_le p.lits r.a1.toNat r.a0.toNat hle).elim fun limbs hlimbs => by
          have hl := limbsToNatK_and_extract_eq litTrie p.lits hLitTrie hlimbs
          rw [hlimbs, hl.1, hl.2.2]; dsimp only
          by_cases hs : p.sortOf r.sortId.toNat = .int
          · rw [hs, (smtSortBeq_eq_true_iff _ _).mpr rfl, bne_self_eq_false]
            cases nonZeroTopLimbB limbs <;> rfl
          · rw [Bool.eq_false_iff.mpr fun h => hs ((smtSortBeq_eq_true_iff _ _).mp h),
              bne_iff_ne.mpr hs]; rfl
      · rw [(natLeK_eq_false_iff _ _).mpr (Nat.lt_of_not_le hle),
            decide_eq_true (Nat.lt_of_not_le hle), Bool.or_true]; rfl
    · rw [(nat_beq_false_iff r.op.toNat 4).mpr fun h => hop (UInt16.toNat_inj.mp h),
          bne_iff_ne.mpr hop, Bool.or_true]; rfl
  · have harF : Nat.beq r.ar.toUInt16.toNat 4 = false := by
      cases h : r.ar <;> first | exact absurd h har | rfl
    have harB : (r.ar != .literal) = true := by cases h : r.ar <;> first | exact absurd h har | rfl
    rw [harF, harB]; rfl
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
  have hloop : ∀ (rs : List NodeRec) (k : Nat) (nt : BinTrie (Option Nat)) (remT : List UInt8)
      (hsum : k + rs.length = p.nodes.size),
      (∀ idx (hidx : idx < rs.length), rs[idx] = p.nodes[k + idx]'(
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx k) (Nat.le_of_eq hsum))) →
      (∀ c < k, nt.getK none c = p.natLitAt? c) → ∀ c (_ : c < p.nodes.size),
        (seqFoldK (fun idx rec128 nt =>
            BinTrie.setK none (evalNatLitValK M p.sorts.size p.lits.size litTrie rec128) idx nt)
          128 (2 ^ 128 - 1) rs.length k
          (encodeBytes (encodeChunks NodeRec.toBytesLE rs ++ remT)) nt).getK none c =
          p.natLitAt? c := by
    intro rs; induction rs with
    | nil => intro k _ _ hsum _ hinv c hc; exact ((Nat.add_zero k).symm.trans hsum ▸ hinv) c hc
    | cons r rs ih =>
      intro k nt remT hsum hrs hinv c hc
      have hkLt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ rs.length))
        (Nat.le_of_eq hsum)
      have hcs := encodeChunks_cons_step NodeRec.toBytesLE recordBytes NodeRec.toBytesLE_length
        r rs remT
      rw [show 8 * recordBytes = 128 from rfl] at hcs
      have hr0 : r = p.nodes[k]'hkLt := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using hrs 0 (Nat.zero_lt_succ rs.length)
      rw [List.length_cons, seqFoldK_succ, hcs.1, hcs.2.1, hcs.2.2, hr0,
        evalNatLitValK_eq_natLitAt? M p hsortsAgree litTrie hLitTrie k hkLt (hNodeSortLt k hkLt)]
      refine ih (k + 1) _ remT (by rw [add_succ_eq]; exact hsum) (fun idx hidx => by
          simpa only [List.getElem_cons_succ, add_succ_eq] using
            hrs (idx + 1) (Nat.succ_lt_succ hidx)) (fun c' hc' => ?_) c hc
      rw [BinTrie.getK_setK none _ (Nat.lt_trans hkLt hnU32) c' nt]
      by_cases hck : c' = k
      · rw [ite_eq_left hck, hck]
      · rw [ite_eq_right hck]; exact hinv c' (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc') hck)
  unfold buildNatLitTrieK
  rw [dacFoldK_eq_seqFoldK _ 128 mask128K rfl (by decide) rfl (lt_u33_of_u32 hnU32),
      show mask128K = 2 ^ 128 - 1 from rfl,
      show encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList =
        encodeChunks NodeRec.toBytesLE p.nodes.toList ++
          zeroPadBytes (p.nodes.toList.length * recordBytes) from rfl,
      List.append_assoc, show p.nodes.size = p.nodes.toList.length from Array.length_toList.symm]
  exact hloop p.nodes.toList 0 .empty _ (by rw [Nat.zero_add, Array.length_toList])
    (fun _ _ => by simp only [Nat.zero_add, Array.getElem_toList])
    (fun _ hc => (Nat.not_lt_zero _ hc).elim)
private theorem natLitAt?_none {p : Prob} {k : Nat} {a0 a1 rop ar sid}
    (hp : p.nodes[k]? = some ⟨a0, a1, rop, ar, sid⟩) (hne : ar ≠ .literal) :
    p.natLitAt? k = none := by
  unfold Prob.natLitAt?; rw [hp]; cases ar <;> first | exact (hne rfl).elim | rfl
private theorem evalNodeValK_unpack (M : KModel) {prob : Nat} (nSorts nSyms nPool nLit : Nat)
    (poolTrie litTrie : BinTrie Nat) (natTrie : BinTrie (Option Nat)) (idx : Nat) (r : NodeRec)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M prob s))))
    (hsidLt : r.sortId.toNat < nSorts) :
    evalNodeValK M (prob := prob) nSorts nSyms nPool nLit poolTrie litTrie natTrie idx
        (littleEndian r.toBytesLE) st =
      let a0 := r.a0.toNat; let a1 := r.a1.toNat; let opCode := r.op.toNat
      let sid := r.sortId.toNat; let curHi := Nat.shiftRight (Nat.sub idx 1) 3
      ArityCode.casesOn r.ar
        (condK (andK (Nat.beq a0 0) (Nat.beq a1 0)) (packNodeResultK M sid
          (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid) [] [])) none)
        (condK (andK (natLtK a0 idx) (Nat.beq a1 0)) (Option.rec none (fun e0 =>
          packNodeResultK M sid (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid) [a0]
            [⟨M.sorts.get e0.1, e0.2⟩])) (pagedLookup8K none curHi st a0)) none)
        (condK (andK (natLtK a0 idx) (natLtK a1 idx)) (Option.rec none (fun e0 => Option.rec none
          (fun e1 => packNodeResultK M sid (evalPureOpK M.toTheoryModel natTrie opCode
            (M.sorts.get sid) [a0, a1] [⟨M.sorts.get e0.1, e0.2⟩, ⟨M.sorts.get e1.1, e1.2⟩]))
          (pagedLookup8K none curHi st a1)) (pagedLookup8K none curHi st a0)) none)
        (condK (natLeK (Nat.add a0 a1) nPool) (Option.rec none (fun ch => packNodeResultK M sid
          (evalPureOpK M.toTheoryModel natTrie opCode (M.sorts.get sid) ch.1 ch.2))
          (collectPoolChildrenK M poolTrie st curHi idx a1 a0)) none)
        (condK (natLeK (Nat.add a0 a1) nLit)
          (condK (Nat.beq opCode 4) (packNodeResultK M sid
            (some ⟨.int, (limbsToNatK litTrie a1 a0 : Int)⟩))
          (condK (Nat.beq opCode 5) (packNodeResultK M sid
            (some ⟨.int, -(limbsToNatK litTrie a1 a0 : Int)⟩))
          (condK (Nat.beq opCode 6) (packNodeResultK M sid (SmtSort.casesOn
              (motive := fun _ => Option (DynVal M.R M.U M.D)) (M.sorts.get sid) none none none
              (fun w => some ⟨.bv w, BitVec.ofNat w (limbsToNatK litTrie a1 a0)⟩)
              (fun _ _ => none) (fun _ => none) (fun _ => none) none none (fun _ => none)))
          (condK (Nat.beq opCode 0x3E) (packNodeResultK M sid (match limbsToRat?
              (extractLimbsK litTrie a1 a0) with
              | some q => letI : RealField M.R := M.realField
                some ⟨.real, RealField.ofRat (R := M.R) q⟩ | none => none))
          (condK (Nat.beq opCode 7) (packNodeResultK M sid (match limbsToSmtString?
              (extractLimbsK litTrie a1 a0) with
              | some cs => some ⟨.seq .char, cs⟩ | none => none)) none))))) none)
        (condK (andK (Nat.beq opCode 0) (andK (Nat.beq a1 0) (natLtK a0 nSyms)))
          (let fe := M.syms.get a0; match castDynArgsFast? fe.dom [] with
           | some av => packNodeResultK M sid (some ⟨fe.ret, FunVal.apply fe.interp av⟩)
           | none => none) none)
        (condK (andK (Nat.beq opCode 1) (andK (natLeK 2 a1) (natLeK (Nat.add a0 a1) nPool)))
          (let symId := poolTrie.getK 0 a0; condK (natLtK symId nSyms) (let fe := M.syms.get symId
            Option.rec none (fun ch => match castDynArgsFast? fe.dom ch.2 with
              | some av => packNodeResultK M sid (some ⟨fe.ret, FunVal.apply fe.interp av⟩)
              | none => none)
              (collectPoolChildrenK M poolTrie st curHi idx (Nat.sub a1 1) (Nat.add a0 1)))
            none) none) := by
  have hraw := rawRecord_fields_of_littleEndian r.toRaw; have hw2 := node_w2_unpack r
  unfold evalNodeValK NodeRec.toBytesLE; unfold w32 at hraw; unfold w16 at hw2
  rw [hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2]; dsimp only [NodeRec.toRaw]
  rw [hw2.1, hw2.2, (natLtK_eq_true_iff _ _).mpr hsidLt]; cases r.ar <;> rfl
section EvalNodes
variable (M : KModel) {b : SizedBytes} {p : Prob} {rom : List UInt8}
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
include hsortsAgree hNodeSortLt hNatTrie in
private theorem evalNodeStepK_pure_helper (k : Nat) (hkLt : k < p.nodes.size)
    (accK : Array ValidNodeInfo) (haccKSz : accK.size = k)
    (haccKGet : ∀ c (hc : c < k), accK[c]'(haccKSz.symm ▸ hc) =
      { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none })
    (hvalSort : ∀ c (hc : c < k), (p.evalNode (M.toModel hd hfit) c VarEnv.empty).1 =
      M.sorts.get (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat)
    {rop : UInt16} {sid : SortId} (hsidLt : sid.toNat < p.sorts.size)
    (hnodeSortK : p.nodeSort k = p.sortOf sid.toNat) (op : NodeOp)
    (hopCode : rop.toNat = op.toUInt16.toNat) (children : List Nat) (hchLt : ∀ c ∈ children, c < k)
    (vals : List (DynVal M.R M.U M.D))
    (hvalsEq : vals = children.map fun c =>
      (p.evalNode (M.toModel hd hfit) c VarEnv.empty : DynVal _ _ _))
    (htyp : checkOpTypingB accK op children (p.sortOf sid.toNat) = true) :
    ∃ vK : ValK M b.n sid.toNat,
      packNodeResultK M (prob := b.n) sid.toNat
        (evalPureOpK M.toTheoryModel natTrie rop.toNat (M.sorts.get sid.toNat) children vals) =
        some ⟨sid.toNat, vK⟩ ∧
      (⟨M.sorts.get sid.toNat, vK⟩ : DynVal M.R M.U M.D) =
        (evalPureOp? p (M.toModel hd hfit) op (p.nodeSort k) children vals).getD
          ⟨p.nodeSort k, (M.toModel hd hfit).defaultVal (p.nodeSort k)⟩ := by
  have hdeclSort := hsortsAgree _ hsidLt
  have hopEq : evalPureOpK M.toTheoryModel natTrie rop.toNat (M.sorts.get sid.toNat) children vals =
      evalPureOp? p (M.toModel hd hfit) op (p.sortOf sid.toNat) children vals := by
    rw [hopCode, hdeclSort]
    exact evalPureOpK_eq_evalPureOp? p (M.toModel hd hfit) natTrie op _ children
      (fun c hc => hNatTrie c (Nat.lt_trans (hchLt c hc) hkLt)) vals
  have hvalsSorts : vals.map Sigma.fst =
      children.map (fun c => if h : c < accK.size then accK[c].sort else .bool) := by
    clear htyp hopEq; subst hvalsEq; induction children with
    | nil => rfl
    | cons c cs ih =>
      have hck := hchLt c (List.mem_cons_self ..); have hcN := Nat.lt_trans hck hkLt
      have hhd : (p.evalNode (M.toModel hd hfit) c VarEnv.empty : DynVal M.R M.U M.D).1 =
          (if h : c < accK.size then accK[c].sort else .bool) := by
        rw [hvalSort c hck, dite_eq_left (haccKSz.symm ▸ hck), haccKGet c hck]
        unfold Prob.nodeSort; rw [Array.getElem?_eq_getElem hcN]
        exact hsortsAgree _ (hNodeSortLt c hcN)
      dsimp only [List.map]; rw [hhd, ih (fun c' hc' => hchLt c' (List.mem_cons_of_mem _ hc'))]
  exact (checkOpTypingB_evalPureOp?_some p (M.toModel hd hfit) accK
    (fun c hc => by rw [haccKGet c (haccKSz ▸ hc)]) (fun c hc => by rw [haccKGet c (haccKSz ▸ hc)])
    op children _ (fun c hc => haccKSz.symm ▸ hchLt c hc) vals hvalsSorts htyp).elim
    fun v0 hv0 => by
      rw [hopEq, hnodeSortK, hv0]
      have hp := pack_cast_eq M b.n sid.toNat hdeclSort v0; exact ⟨_, hp.1, hp.2⟩
include hsortsAgree hNodeSortLt in
private theorem symAppArgsMatch_castDynArgs? (k : Nat) (hkLt : k < p.nodes.size)
    (accK : Array ValidNodeInfo) (haccKSz : accK.size = k)
    (haccKGet : ∀ c (hc : c < k), accK[c]'(haccKSz.symm ▸ hc) =
      { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none })
    (hvalSort : ∀ c (hc : c < k), (p.evalNode (M.toModel hd hfit) c VarEnv.empty).1 =
      M.sorts.get (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat) :
    ∀ (bs : List { c : Nat // c < k }) (domL : List SmtSort),
      symAppArgsMatchB accK (bs.map Subtype.val) domL = true →
      ∃ av : ArgsVal M.R M.U M.D domL,
        castDynArgs? domL (bs.map fun ⟨c, _⟩ => p.evalNode (M.toModel hd hfit) c VarEnv.empty) =
          some av
  | [], domL, hm => by cases domL with | nil => exact ⟨.nil, rfl⟩ | cons _ _ => cases hm
  | ⟨c, hck⟩ :: bs, domL, hm => by
    cases domL with | nil => cases hm | cons σd σds =>
      dsimp only [List.map, symAppArgsMatchB] at hm; rw [dite_eq_left (haccKSz.symm ▸ hck)] at hm
      have hmb := bool_and_elim hm; have hm1 := hmb.1
      exact (symAppArgsMatch_castDynArgs? k hkLt accK haccKSz haccKGet hvalSort bs σds hmb.2).elim
        fun avRest havRest => by
        have hcN := Nat.lt_trans hck hkLt
        have hsortC : (p.evalNode (M.toModel hd hfit) c VarEnv.empty).1 = σd := by
          rw [hvalSort c hck, hsortsAgree _ (hNodeSortLt c hcN)]
          rw [haccKGet c hck] at hm1
          rw [← beq_iff_eq.mp hm1, Prob.nodeSort, Array.getElem?_eq_getElem hcN]
        rcases hdv : p.evalNode (M.toModel hd hfit) c VarEnv.empty with ⟨σc, valc⟩
        rw [hdv] at hsortC; dsimp only at hsortC; subst hsortC
        refine ⟨.cons valc avRest, ?_⟩
        change castDynArgs? (σc :: σds) (p.evalNode (M.toModel hd hfit) c VarEnv.empty ::
          bs.map fun ⟨c', _⟩ => p.evalNode (M.toModel hd hfit) c' VarEnv.empty) =
          some (.cons valc avRest)
        rw [hdv]; dsimp only [castDynArgs?, bind, Option.bind]; rw [Wire.castDynVal?_self, havRest]
include hsortsAgree hsymsAgree symsV hsymSz hsymEntry hresSz nodesV hNodesVSz hNodeSortLt
  poolTrie litTrie natTrie hPoolTrie hLitTrie hNatTrie in
private theorem evalNodeStepK_wf_spec (k : Nat) (hkLt : k < p.nodes.size)
    (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M b.n s))))
    (hbelow : ∀ c (hc : c < k),
      nodesV[c]? = some { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none } ∧
      let sid := (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat
      ∃ v : ValK M b.n sid,
        pagedLookup8K none (Nat.shiftRight (Nat.sub k 1) 3) st c = some ⟨sid, v⟩ ∧
        (⟨M.sorts.get sid, v⟩ : DynVal M.R M.U M.D) = p.evalNode (M.toModel hd hfit) c VarEnv.empty)
    (hvalidK : validateNodeRec? p.pool p.lits p.resolvedSorts symsV
      (Array.extract nodesV 0 k) (p.nodes[k]'hkLt) = nodesV[k]?) :
    let r := p.nodes[k]'hkLt
    ∃ vK : ValK M b.n r.sortId.toNat,
      evalNodeValK M (prob := b.n) p.sorts.size p.syms.size p.pool.size p.lits.size
        poolTrie litTrie natTrie k (littleEndian r.toBytesLE) st = some ⟨r.sortId.toNat, vK⟩ ∧
      nodesV[k]? = some { sort := p.nodeSort k, natLit? := p.natLitAt? k, varSymId? := none } ∧
      (⟨M.sorts.get r.sortId.toNat, vK⟩ : DynVal M.R M.U M.D) =
        p.evalNode (M.toModel hd hfit) k VarEnv.empty := by
  intro r; let M₀ := M.toModel hd hfit; let accK := Array.extract nodesV 0 k
  have hkLtV : k < nodesV.size := hNodesVSz.symm ▸ hkLt
  have haccKSz : accK.size = k := by
    rw [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (Nat.le_of_lt hkLtV)]
  have haccKGet : ∀ c (hc : c < k), accK[c]'(haccKSz.symm ▸ hc) =
      { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none } := fun c hc => by
    have h2 := (hbelow c hc).1; rw [Array.getElem?_eq_getElem (Nat.lt_trans hc hkLtV)] at h2
    dsimp only [accK]; rw [Array.getElem_extract]
    simpa only [Nat.zero_add] using Option.some.inj h2
  rw [Array.getElem?_eq_getElem hkLtV] at hvalidK ⊢
  have hsidLt : r.sortId.toNat < p.sorts.size := hNodeSortLt k hkLt
  have hsidLtRes : r.sortId.toNat < p.resolvedSorts.size := hresSz.symm ▸ hsidLt
  have hdeclSort : M.sorts.get r.sortId.toNat = p.sortOf r.sortId.toNat := hsortsAgree _ hsidLt
  have hresSort : p.resolvedSorts[r.sortId.toNat]'hsidLtRes = p.sortOf r.sortId.toNat := by
    unfold Prob.sortOf; rw [Array.getElem?_eq_getElem hsidLtRes, Option.getD_some]
  have hnodeSortK : p.nodeSort k = p.sortOf r.sortId.toNat := by
    unfold Prob.nodeSort; rw [Array.getElem?_eq_getElem hkLt]
  have hpNodeK : p.nodes[k]? = some r := Array.getElem?_eq_getElem hkLt
  have hvalSort : ∀ c (hc : c < k), (p.evalNode M₀ c VarEnv.empty).1 =
      M.sorts.get (p.nodes[c]'(Nat.lt_trans hc hkLt)).sortId.toNat := fun c hc =>
    (hbelow c hc).2.elim fun _ hv => hv.2 ▸ rfl
  dsimp only [r] at hvalidK hsidLt hsidLtRes hdeclSort hresSort hnodeSortK hpNodeK ⊢
  clear r; generalize p.nodes[k]'hkLt = r0 at *; rcases r0 with ⟨a0, a1, rop, ar, sid⟩
  dsimp only at hsidLt hsidLtRes hdeclSort hresSort hnodeSortK ⊢
  have hstep := Prob.evalNode_eq p M₀ k VarEnv.empty
  dsimp only [evalNodeStep, bind, Option.bind] at hstep; rw [hpNodeK] at hstep; dsimp only at hstep
  let mkU := evalNodeValK_unpack M (prob := b.n) p.sorts.size p.syms.size p.pool.size p.lits.size
    poolTrie litTrie natTrie k
  cases ar with
  | inline0 =>
    dsimp only at hstep; dsimp only [validateNodeRec?] at hvalidK
    rw [dite_eq_left hsidLtRes] at hvalidK
    exact (optBind_some hvalidK).elim fun op hop => by
      have hopOpt := hop.1; have hvK := hop.2; clear hop hvalidK
      rw [hopOpt] at hstep; dsimp only at hstep; rw [hresSort] at hvK
      have i1 := ite_none_false hvK; have i2 := ite_some_true i1.2; have hb := bool_or_false i1.1
      have ha0 := eq_of_bne_false (bool_or_false hb.1).2; have ha1z := eq_of_bne_false hb.2
      have hopCode := (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
      clear hvK i1 hb
      exact (evalNodeStepK_pure_helper M hd hfit hsortsAgree hNodeSortLt natTrie hNatTrie k hkLt
        accK haccKSz haccKGet hvalSort hsidLt hnodeSortK op hopCode []
        (fun _ h => (List.not_mem_nil h).elim) [] rfl i2.1).elim fun vK hv => by
        have hvalU := mkU ⟨a0, a1, rop, .inline0, sid⟩ st hsidLt; dsimp only at hvalU
        rw [show Nat.beq a0.toNat 0 = true by rw [ha0]; rfl,
            show Nat.beq a1.toNat 0 = true by rw [ha1z]; rfl] at hvalU
        exact ⟨vK, hvalU.trans hv.1,
          by rw [← i2.2, hnodeSortK, natLitAt?_none hpNodeK (by intro h; cases h)],
          hv.2.trans hstep.symm⟩
  | inline1 =>
    dsimp only at hstep; dsimp only [validateNodeRec?] at hvalidK
    rw [dite_eq_left hsidLtRes] at hvalidK
    exact (optBind_some hvalidK).elim fun op hop => by
      have hopOpt := hop.1; have hvK := hop.2; clear hop hvalidK
      rw [hopOpt] at hstep; dsimp only at hstep; rw [haccKSz, hresSort] at hvK
      have i1 := ite_none_false hvK; have i2 := ite_some_true i1.2; have hb := bool_or_false i1.1
      have hc0 : a0.toNat < k := lt_of_decide_ge_false (bool_or_false hb.1).2
      have ha1z := eq_of_bne_false hb.2
      have hopCode := (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
      rw [dite_true_eq hc0] at hstep; clear hvK i1 hb
      exact (hbelow a0.toNat hc0).2.elim fun v0 hv0 =>
        (evalNodeStepK_pure_helper M hd hfit hsortsAgree hNodeSortLt natTrie hNatTrie k hkLt
          accK haccKSz haccKGet hvalSort hsidLt hnodeSortK op hopCode [a0.toNat]
          (fun c hc => (List.mem_singleton.mp hc) ▸ hc0)
          [⟨M.sorts.get (p.nodes[a0.toNat]'(Nat.lt_trans hc0 hkLt)).sortId.toNat, v0⟩]
          (by dsimp only [List.map]; rw [hv0.2]; rfl) i2.1).elim fun vK hv => by
          have hvalU := mkU ⟨a0, a1, rop, .inline1, sid⟩ st hsidLt; dsimp only at hvalU
          rw [(natLtK_eq_true_iff _ _).mpr hc0,
              show Nat.beq a1.toNat 0 = true by rw [ha1z]; rfl] at hvalU
          dsimp only [andK, condK] at hvalU; rw [hv0.1] at hvalU
          exact ⟨vK, hvalU.trans hv.1,
            by rw [← i2.2, hnodeSortK, natLitAt?_none hpNodeK (by intro h; cases h)],
            by rw [hstep, ← hv0.2]; exact hv.2⟩
  | inline2 =>
    dsimp only at hstep; dsimp only [validateNodeRec?] at hvalidK
    rw [dite_eq_left hsidLtRes] at hvalidK
    exact (optBind_some hvalidK).elim fun op hop => by
      have hopOpt := hop.1; have hvK := hop.2; clear hop hvalidK
      rw [hopOpt] at hstep; dsimp only at hstep; rw [haccKSz, hresSort] at hvK
      have i1 := ite_none_false hvK; have i2 := ite_some_true i1.2; have hb := bool_or_false i1.1
      have hc0 : a0.toNat < k := lt_of_decide_ge_false (bool_or_false hb.1).2
      have hc1 : a1.toNat < k := lt_of_decide_ge_false hb.2
      have hopCode := (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
      rw [dite_true_eq hc0, dite_true_eq hc1] at hstep; clear hvK i1 hb
      exact (hbelow a0.toNat hc0).2.elim fun v0 hv0 =>
        (hbelow a1.toNat hc1).2.elim fun v1 hv1 =>
        (evalNodeStepK_pure_helper M hd hfit hsortsAgree hNodeSortLt natTrie hNatTrie k hkLt
          accK haccKSz haccKGet hvalSort hsidLt hnodeSortK op hopCode [a0.toNat, a1.toNat]
          (fun c hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hc0)
            fun h => (List.mem_singleton.mp h) ▸ hc1)
          [⟨M.sorts.get (p.nodes[a0.toNat]'(Nat.lt_trans hc0 hkLt)).sortId.toNat, v0⟩,
           ⟨M.sorts.get (p.nodes[a1.toNat]'(Nat.lt_trans hc1 hkLt)).sortId.toNat, v1⟩]
          (by dsimp only [List.map]; rw [hv0.2, hv1.2]; rfl) i2.1).elim fun vK hv => by
          have hvalU := mkU ⟨a0, a1, rop, .inline2, sid⟩ st hsidLt; dsimp only at hvalU
          rw [(natLtK_eq_true_iff _ _).mpr hc0, (natLtK_eq_true_iff _ _).mpr hc1] at hvalU
          dsimp only [andK, condK] at hvalU; rw [hv0.1, hv1.1] at hvalU
          exact ⟨vK, hvalU.trans hv.1,
            by rw [← i2.2, hnodeSortK, natLitAt?_none hpNodeK (by intro h; cases h)],
            by rw [hstep, ← hv0.2, ← hv1.2]; exact hv.2⟩
  | pooled =>
    dsimp only at hstep; dsimp only [validateNodeRec?] at hvalidK
    rw [dite_eq_left hsidLtRes] at hvalidK
    exact (optBind_some hvalidK).elim fun op hop => by
      have hopOpt := hop.1; have hvK := hop.2; clear hop hvalidK
      rw [hopOpt] at hstep; dsimp only at hstep; rw [haccKSz, hresSort] at hvK
      have hi1 := ite_none_false hvK; have hpoolLe := le_of_decide_gt_false (bool_or_false hi1.1).2
      exact (optBind_some hi1.2).elim fun children hch => by
        have hi2 := ite_some_true hch.2
        have hopCode := (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
        have hnb := checkOpTypingB_not_binder (fun c hc => by rw [haccKGet c (haccKSz ▸ hc)]) hi2.1
        exact (collectPoolChildrenK_eq M hd hfit poolTrie hPoolTrie st k (Nat.le_of_lt hkLt)
          (fun c hc => (hbelow c hc).2) a1.toNat a0.toNat children hpoolLe hch.1).elim
          fun bcs hbc => by
          have hmapVal := hbc.2.1
          rw [hbc.1,
            show (op == .forallOp) = false from Bool.eq_false_iff.mpr fun hm =>
              (by rw [(NodeOp.beq_iff _ _).mp hm] at hnb; cases hnb),
            show (op == .existsOp) = false from Bool.eq_false_iff.mpr fun hm =>
              (by rw [(NodeOp.beq_iff _ _).mp hm] at hnb; cases hnb)] at hstep
          dsimp only at hstep
          have hvalsMapEq : (bcs.map fun ⟨c, _⟩ =>
              (p.evalNode M₀ c VarEnv.empty : DynVal M.R M.U M.D)) =
              children.map fun c => (p.evalNode M₀ c VarEnv.empty : DynVal M.R M.U M.D) := by
            rw [← hmapVal, List.map_map]; rfl
          exact (evalNodeStepK_pure_helper M hd hfit hsortsAgree hNodeSortLt natTrie hNatTrie k hkLt
            accK haccKSz haccKGet hvalSort hsidLt hnodeSortK op hopCode children hbc.2.2.1 _
            hvalsMapEq hi2.1).elim fun vK hv => by
            have hvalU := mkU ⟨a0, a1, rop, .pooled, sid⟩ st hsidLt; dsimp only at hvalU
            rw [nat_add_eq, (natLeK_eq_true_iff _ _).mpr hpoolLe, condK_true, hbc.2.2.2] at hvalU
            exact ⟨vK, hvalU.trans hv.1,
              by rw [← hi2.2, hnodeSortK, natLitAt?_none hpNodeK (by intro h; cases h)],
              by rw [hstep, hmapVal]; exact hv.2⟩
  | literal =>
    clear hbelow hvalSort; dsimp only at hstep
    exact (Wire.validateNodeRec?_lit_inv hvalidK rfl).elim fun _ e1 =>
      e1.elim fun op e2 => e2.elim fun limbs hlit => by
      have hopOpt := hlit.1; have hlitLe := hlit.2.1; have hlimbs := hlit.2.2.1
      have hinfoSort := hlit.2.2.2.1; have hinfoNoVar := hlit.2.2.2.2.1
      have hlitCases := hlit.2.2.2.2.2; clear hlit hvalidK
      dsimp only at hopOpt hlitLe hlimbs hinfoSort hlitCases
      rw [hopOpt] at hstep; dsimp only at hstep; rw [hlimbs] at hstep; dsimp only at hstep
      have hopCode := (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
      rw [hresSort] at hinfoSort hlitCases
      have hvalU := mkU ⟨a0, a1, rop, .literal, sid⟩ st hsidLt; dsimp only at hvalU
      rw [nat_add_eq, (natLeK_eq_true_iff _ _).mpr hlitLe, condK_true] at hvalU
      have hltE := limbsToNatK_and_extract_eq litTrie p.lits hLitTrie hlimbs
      have mkInfoEq (hnatI : (nodesV[k]'hkLtV).natLit? = p.natLitAt? k) :
          some (nodesV[k]'hkLtV) =
            some { sort := p.nodeSort k, natLit? := p.natLitAt? k, varSymId? := none } := by
        congr 1; rcases hnv : nodesV[k]'hkLtV with ⟨s, nl, vs⟩
        rw [hnv] at hinfoSort hinfoNoVar hnatI; dsimp only at hinfoSort hinfoNoVar hnatI
        rw [hinfoSort, ← hnodeSortK, hnatI, hinfoNoVar]
      have hnotIntPos (hne : op ≠ .intPos) : p.natLitAt? k = none := by
        unfold Prob.natLitAt?; rw [hpNodeK]; dsimp only [bind, Option.bind]
        have hrn : rop ≠ NodeOp.intPos.toUInt16 := fun h =>
          hne (Option.some.inj (by rw [h, NodeOp.ofUInt16?_toUInt16] at hopOpt; exact hopOpt.symm))
        rw [bne_iff_ne.mpr hrn, Bool.or_true]; rfl
      rcases hlitCases with h1 | h2 | h3 | h4 | h5
      · rcases h1.1 with rfl; have hsI := h1.2.1
        have hnatAtK : p.natLitAt? k = some (limbsToNat limbs) := by
          unfold Prob.natLitAt?; rw [hpNodeK]; dsimp only [bind, Option.bind]
          rw [UInt16.toNat_inj.mp hopCode, hsI,
              show (ArityCode.literal != .literal) = false from rfl, bne_self_eq_false,
              bne_self_eq_false, decide_eq_false (Nat.not_lt.mpr hlitLe), hlimbs]
          dsimp only; rw [h1.2.2.1]; rfl
        have hp := pack_cast_eq M b.n sid.toNat (hdeclSort.trans hsI)
          ((limbsToNat limbs : Nat) : Int)
        rw [show rop.toNat = 4 from hopCode] at hvalU; dsimp only [condK, Nat.beq] at hvalU
        rw [hltE.1] at hvalU
        exact ⟨_, hvalU.trans hp.1, mkInfoEq (h1.2.2.2.trans hnatAtK.symm), hp.2.trans hstep.symm⟩
      · rcases h2.1 with rfl
        have hp := pack_cast_eq M b.n sid.toNat (hdeclSort.trans h2.2.1)
          (-((limbsToNat limbs : Nat) : Int))
        rw [show rop.toNat = 5 from hopCode] at hvalU; dsimp only [condK, Nat.beq] at hvalU
        rw [hltE.1] at hvalU
        exact ⟨_, hvalU.trans hp.1, mkInfoEq (h2.2.2.2.2.trans (hnotIntPos (by decide)).symm),
          hp.2.trans hstep.symm⟩
      · rcases h3.1 with rfl
        exact (Option.isSome_iff_exists.mp h3.2.2.1).elim fun q hq => by
          letI : RealField M.R := M.realField
          have hp := pack_cast_eq M b.n sid.toNat (hdeclSort.trans h3.2.1)
            (RealField.ofRat (R := M.R) q)
          rw [show evalLitOp? M₀.realField .realLit (p.nodeSort k) limbs =
              some ⟨.real, RealField.ofRat (R := M.R) q⟩ by
            dsimp only [evalLitOp?, NodeOp.casesLit, M₀, KModel.toModel]; rw [hq]; rfl] at hstep
          rw [show rop.toNat = 0x3E from hopCode] at hvalU; dsimp only [condK, Nat.beq] at hvalU
          rw [hltE.2.1, hq] at hvalU
          exact ⟨_, hvalU.trans hp.1, mkInfoEq (h3.2.2.2.trans (hnotIntPos (by decide)).symm),
            hp.2.trans hstep.symm⟩
      · exact h4.elim fun w hw => by
          rcases hw.1 with rfl; have hdeclBv := hdeclSort.trans hw.2.1
          have hp := pack_cast_eq M b.n sid.toNat hdeclBv (BitVec.ofNat w (limbsToNat limbs))
          rw [hnodeSortK.trans hw.2.1] at hstep
          rw [show rop.toNat = 6 from hopCode] at hvalU; dsimp only [condK, Nat.beq] at hvalU
          rw [hltE.1, hdeclBv] at hvalU
          exact ⟨_, hvalU.trans hp.1, mkInfoEq (hw.2.2.2.trans (hnotIntPos (by decide)).symm),
            hp.2.trans hstep.symm⟩
      · rcases h5.1 with rfl
        exact (Option.isSome_iff_exists.mp h5.2.2.1).elim fun cs hcs => by
          have hp := pack_cast_eq M b.n sid.toNat (hdeclSort.trans h5.2.1) cs
          rw [show evalLitOp? M₀.realField .strLit (p.nodeSort k) limbs = some ⟨.seq .char, cs⟩ by
            dsimp only [evalLitOp?, NodeOp.casesLit]; rw [hcs]; rfl] at hstep
          rw [show rop.toNat = 7 from hopCode] at hvalU; dsimp only [condK, Nat.beq] at hvalU
          rw [hltE.2.1, hcs] at hvalU
          exact ⟨_, hvalU.trans hp.1, mkInfoEq (h5.2.2.2.trans (hnotIntPos (by decide)).symm),
            hp.2.trans hstep.symm⟩
  | symRef =>
    clear hbelow hvalSort; dsimp only at hstep
    dsimp only [validateNodeRec?] at hvalidK; rw [dite_eq_left hsidLtRes] at hvalidK
    exact (optBind_some hvalidK).elim fun op hop => by
      have hopOpt := hop.1; have hvK := hop.2; clear hop hvalidK
      rw [hopOpt] at hstep; dsimp only at hstep; rw [hresSort] at hvK
      have hi1 := ite_none_false hvK; have hb5 := bool_or_false hi1.1
      obtain rfl : op = .symRef := NodeOp.eq_of_bne_false hb5.1
      have ha1Zero : a1 = 0 := eq_of_bne_false hb5.2
      have hopCode : rop.toNat = 0 :=
        (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
      exact (dite_none_some hi1.2).elim fun hSymV hvK1 => by
        clear hvK hi1 hb5; have hSymP : a0.toNat < p.syms.size := hsymSz ▸ hSymV
        have hsa := hsymsAgree a0.toNat hSymP
        have hse : symsV[a0.toNat]'hSymV = (.funSym, p.symFunSig p.syms[a0.toNat]) := by
          have h1 := hsymEntry a0.toNat hSymP
          rw [Array.getElem?_eq_getElem hSymV, hsa.1] at h1; exact Option.some.inj h1
        rw [hse] at hvK1; dsimp only at hvK1
        have hi2 := ite_some_true hvK1; have hfs := bool_and_elim hi2.1
        have hdomNil := List.isEmpty_iff.mp hfs.1
        have har0 : (p.syms[a0.toNat]'hSymP).arity = 0 := UInt32.toNat_inj.mp (by
          have hlen0 := congrArg List.length hdomNil
          unfold Prob.symFunSig at hlen0; rw [List.length_map, List.length_range] at hlen0
          exact hlen0)
        have hretM : (M.syms.get a0.toNat).ret = M.sorts.get sid.toNat := by
          rw [hsa.2.2, beq_iff_eq.mp hfs.2, hdeclSort]
        exact (show ∃ av : ArgsVal M.R M.U M.D (M.syms.get a0.toNat).dom,
            castDynArgs? (M.syms.get a0.toNat).dom [] = some av by
          rw [hsa.2.1.trans hdomNil]; exact ⟨.nil, rfl⟩).elim fun argsVal hargsVal => by
          have htoM := toModel_symApply_eq M hd hfit hSymP hsa.2.1 hsa.2.2 [] hargsVal
          have hp := pack_cast_eq M b.n sid.toNat hretM.symm
            (FunVal.apply (M.syms.get a0.toNat).interp argsVal)
          rw [show (NodeOp.symRef != .symRef || a1 != 0) = false by rw [ha1Zero]; rfl,
              ite_eq_right Bool.false_ne_true, dite_eq_left hSymP, har0, bne_self_eq_false,
              hsa.1, show (SymKind.funSym == .varSym) = false from rfl,
              show (SymKind.funSym == .funSym) = true from rfl,
              ite_eq_right Bool.false_ne_true, ite_eq_left rfl] at hstep
          have hev := hstep.trans (congrArg (Option.getD · _) htoM)
          have hvalU := mkU ⟨a0, a1, rop, .symRef, sid⟩ st hsidLt; dsimp only at hvalU
          rw [hopCode, show Nat.beq a1.toNat 0 = true by rw [ha1Zero]; rfl,
              (natLtK_eq_true_iff _ _).mpr hSymP] at hvalU
          dsimp only [Nat.beq, andK, condK] at hvalU
          rw [castDynArgsFast?_eq_castDynArgs?, hargsVal] at hvalU
          exact ⟨_, hvalU.trans hp.1,
            by rw [← hi2.2, hnodeSortK, natLitAt?_none hpNodeK (by intro h; cases h)]; rfl,
            hp.2.trans hev.symm⟩
  | symApp =>
    dsimp only at hstep; dsimp only [validateNodeRec?] at hvalidK
    rw [dite_eq_left hsidLtRes] at hvalidK
    exact (optBind_some hvalidK).elim fun op hop => by
      have hopOpt := hop.1; have hvK := hop.2; clear hop hvalidK
      rw [hopOpt] at hstep; dsimp only at hstep; rw [haccKSz, hresSort] at hvK
      have hi1 := ite_none_false hvK; have hb6 := bool_or_false hi1.1
      have hb6' := bool_or_false hb6.1
      obtain rfl : op = .symApp := NodeOp.eq_of_bne_false hb6'.1
      have ha1Ge2 := le_of_decide_lt_false hb6'.2; have hpoolLe := le_of_decide_gt_false hb6.2
      have hoffLt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (Nat.lt_of_lt_of_le (by decide) ha1Ge2)) hpoolLe
      have hopCode : rop.toNat = 1 :=
        (congrArg UInt16.toNat (toUInt16_of_nodeOpOfUInt16? hopOpt)).symm
      have hvK1 := hi1.2; rw [dite_eq_left hoffLt] at hvK1; clear hvK hi1 hb6 hb6'
      let symId := (p.pool[a0.toNat]'hoffLt).toNat
      exact (dite_none_some hvK1).elim fun hSymV hvK1' => by
        clear hvK1; have hSymP : symId < p.syms.size := hsymSz ▸ hSymV
        have hsa := hsymsAgree symId hSymP
        have hse : symsV[symId]'hSymV = (.funSym, p.symFunSig (p.syms[symId]'hSymP)) := by
          have h1 := hsymEntry symId hSymP
          rw [Array.getElem?_eq_getElem hSymV, hsa.1] at h1; exact Option.some.inj h1
        rw [hse] at hvK1'; dsimp only at hvK1'; have hi2 := ite_none_false hvK1'
        exact (optBind_some hi2.2).elim fun argIds harg => by
          have hi3 := ite_some_true harg.2
          have hpoolSub : a0.toNat + 1 + (a1.toNat - 1) ≤ p.pool.size := by
            rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_trans (by decide) ha1Ge2)]; exact hpoolLe
          exact (collectPoolChildrenK_eq M hd hfit poolTrie hPoolTrie st k (Nat.le_of_lt hkLt)
            (fun c hc => (hbelow c hc).2) (a1.toNat - 1) (a0.toNat + 1) argIds hpoolSub
            harg.1).elim fun bArgs hba => by
            let vals : List (DynVal M.R M.U M.D) :=
              bArgs.map fun ⟨c, _⟩ => p.evalNode M₀ c VarEnv.empty
            have hretM : (M.syms.get symId).ret = M.sorts.get sid.toNat := by
              rw [hsa.2.2, eq_of_bne_false (bool_or_false hi2.1).2, hdeclSort]
            have hcastArgs : ∃ argsVal : ArgsVal M.R M.U M.D (M.syms.get symId).dom,
                castDynArgs? (M.syms.get symId).dom vals = some argsVal := by
              have hmatch := hi3.1; rw [hsa.2.1]; rw [← hba.2.1] at hmatch
              exact symAppArgsMatch_castDynArgs? M hd hfit hsortsAgree hNodeSortLt k hkLt accK
                haccKSz haccKGet hvalSort bArgs _ hmatch
            exact hcastArgs.elim fun argsVal hargsVal => by
              have htoM := toModel_symApply_eq M hd hfit hSymP hsa.2.1 hsa.2.2 vals hargsVal
              have hp := pack_cast_eq M b.n sid.toNat hretM.symm
                (FunVal.apply (M.syms.get symId).interp argsVal)
              rw [show (NodeOp.symApp != .symApp) = false from rfl,
                  decide_eq_false (Nat.not_lt.mpr ha1Ge2),
                  decide_eq_false (Nat.not_lt.mpr hpoolLe),
                  Bool.false_or, Bool.false_or, ite_eq_right Bool.false_ne_true,
                  dite_eq_left hoffLt, dite_eq_left hSymP, hba.1] at hstep
              have hev := hstep.trans (congrArg (Option.getD · _) htoM)
              have hvalU := mkU ⟨a0, a1, rop, .symApp, sid⟩ st hsidLt; dsimp only at hvalU
              rw [hopCode, nat_add_eq, (natLeK_eq_true_iff _ _).mpr ha1Ge2,
                  (natLeK_eq_true_iff _ _).mpr hpoolLe] at hvalU
              dsimp only [Nat.beq, andK, condK] at hvalU
              rw [hPoolTrie _ hoffLt, (natLtK_eq_true_iff _ _).mpr hSymP,
                  show collectPoolChildrenK M poolTrie st (Nat.shiftRight (Nat.sub k 1) 3) k
                    (Nat.sub a1.toNat 1) (Nat.add a0.toNat 1) = some (argIds, vals) from hba.2.2.2]
                at hvalU
              dsimp only [symId] at hargsVal hvalU ⊢
              rw [castDynArgsFast?_eq_castDynArgs?, hargsVal] at hvalU
              exact ⟨_, hvalU.trans hp.1,
                by rw [← hi3.2, hnodeSortK, natLitAt?_none hpNodeK (by intro h; cases h)],
                hp.2.trans hev.symm⟩

include hsortsAgree hsymsAgree symsV hsymSz hsymEntry hresSz nodesV hNodesVSz hNodeSortLt
  poolTrie litTrie natTrie hPoolTrie hLitTrie hNatTrie in
private theorem evalNodesK_mainLoop
    (hNodeStepV : ∀ k (hk : k < p.nodes.size),
      validateNodeRec? p.pool p.lits p.resolvedSorts symsV (Array.extract nodesV 0 k)
        (p.nodes[k]'hk) = nodesV[k]?)
    (hnNodesPos : p.nodes.size ≠ 0) (hnU32 : p.nodes.size < 2 ^ 32) :
    let stepFn := evalNodeStepK M (prob := b.n) p.sorts.size p.syms.size p.pool.size p.lits.size
      poolTrie litTrie natTrie
    ∀ (rs : List NodeRec) (k : Nat)
      (st : BinTrie (BinTrie (Option (Σ s : Nat, ValK M b.n s)))) (remTail : List UInt8)
      (hsum : k + rs.length = p.nodes.size), Paged8Wf k st →
      (∀ idx (hidx : idx < rs.length), rs[idx] = p.nodes[k + idx]'(
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx k) (Nat.le_of_eq hsum))) →
      (∀ c (hc : c < k),
        nodesV[c]? = some { sort := p.nodeSort c, natLit? := p.natLitAt? c, varSymId? := none } ∧
        let sid := (p.nodes[c]'(Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hc
          (Nat.le_add_right k rs.length)) (Nat.le_of_eq hsum))).sortId.toNat
        ∃ v : ValK M b.n sid,
          pagedLookup8K none (Nat.shiftRight (Nat.sub k 1) 3) st c = some ⟨sid, v⟩ ∧
          (⟨M.sorts.get sid, v⟩ : DynVal M.R M.U M.D) =
            p.evalNode (M.toModel hd hfit) c VarEnv.empty) →
      ∀ c (hc : c < p.nodes.size), ∃ v : ValK M b.n (p.nodes[c]'hc).sortId.toNat,
        (unpageState8K none p.nodes.size (seqFoldK stepFn 128 (2 ^ 128 - 1) rs.length k
          (encodeBytes (encodeChunks NodeRec.toBytesLE rs ++ remTail)) st)).getK none c =
          some ⟨(p.nodes[c]'hc).sortId.toNat, v⟩ ∧
        (⟨M.sorts.get (p.nodes[c]'hc).sortId.toNat, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode (M.toModel hd hfit) c VarEnv.empty := by
  intro stepFn rs; induction rs with
  | nil =>
    intro k st _ hsum hwfSt _ hinv c hc
    obtain rfl : k = p.nodes.size := (Nat.add_zero k).symm.trans hsum; dsimp only [List.length_nil]
    rw [seqFoldK_zero, paged8_unpage_eq_lookup none hwfSt hnNodesPos (Nat.le_of_lt hnU32) hc]
    exact (hinv c hc).2
  | cons r rs ih =>
    intro k st remTail hsum hwfSt hrsEq hbelow
    have hkLt : k < p.nodes.size := Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.zero_lt_succ rs.length)) (Nat.le_of_eq hsum)
    have hsum' : k + 1 + rs.length = p.nodes.size := by rw [add_succ_eq]; exact hsum
    have hcs := encodeChunks_cons_step NodeRec.toBytesLE recordBytes NodeRec.toBytesLE_length r rs
      remTail
    rw [show 8 * recordBytes = 128 from rfl] at hcs
    have hr0 : r = p.nodes[k]'hkLt := by
      simpa only [List.getElem_cons_zero, Nat.add_zero] using hrsEq 0 (Nat.zero_lt_succ rs.length)
    rw [List.length_cons, seqFoldK_succ, hcs.1, hcs.2.1, hcs.2.2, hr0]
    exact (evalNodeStepK_wf_spec M hd hfit hsortsAgree hsymsAgree symsV hsymSz hsymEntry
      hresSz nodesV hNodesVSz hNodeSortLt poolTrie litTrie natTrie hPoolTrie hLitTrie hNatTrie
      k hkLt st hbelow (hNodeStepV k hkLt)).elim fun vK hstep => by
      rw [show stepFn k (littleEndian (p.nodes[k]'hkLt).toBytesLE) st =
          pagedPush8K none (some ⟨(p.nodes[k]'hkLt).sortId.toNat, vK⟩) k st by
        dsimp only [stepFn, evalNodeStepK]; rw [hstep.1]]
      refine ih (k + 1) _ remTail hsum' (paged8_push_wf none _ hwfSt) (fun idx hidx => by
          simpa only [List.getElem_cons_succ, add_succ_eq] using
            hrsEq (idx + 1) (Nat.succ_lt_succ hidx)) (fun c hc => ?_)
      by_cases hck : c < k
      · have hb := hbelow c hck; refine ⟨hb.1, hb.2.elim fun vc hv => ⟨vc, ?_, hv.2⟩⟩
        rw [show Nat.sub (k + 1) 1 = k from rfl,
            paged8_lookup_push none _ hwfSt (Nat.lt_trans hkLt hnU32) hc,
            ite_eq_right (Nat.ne_of_lt hck)]; exact hv.1
      · have hceq : c = k := Nat.le_antisymm (Nat.le_of_lt_succ hc) (Nat.le_of_not_lt hck)
        subst hceq; refine ⟨hstep.2.1, vK, ?_, hstep.2.2⟩
        rw [show Nat.sub (c + 1) 1 = c from rfl,
            paged8_lookup_push none _ hwfSt (Nat.lt_trans hkLt hnU32) hc, ite_eq_left rfl]
end EvalNodes
/-- **Core Bottom-Up DAG Evaluation Theorem (`<= std3`)**: every node `i < p.nodes.size` evaluates
in `evalNodesK M b.n` to `some ⟨(p.nodes[i]).sortId.toNat, v⟩` matching `p.evalNode`. -/
public theorem evalNodesK_get_eq_evalNode (b : SizedBytes) (hv : b.Valid) {p : Prob}
    {rom : List UInt8} (hd : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf)
    (M : KModel) (hfit : fitsK M b.n = true) :
    ∀ i (hi : i < p.nodes.size),
      ∃ v : ValK M b.n (p.nodes[i]'hi).sortId.toNat,
        (evalNodesK M b.n).getK none i = some ⟨(p.nodes[i]'hi).sortId.toNat, v⟩ ∧
        (⟨M.sorts.get (p.nodes[i]'hi).sortId.toNat, v⟩ : DynVal M.R M.U M.D) =
          p.evalNode (M.toModel hd hfit) i VarEnv.empty := by
  have hf := fitsK_sound b hv hd M hfit; have hsortsAgree := hf.1; have hsymsAgree := hf.2
  have hsp := eq_append_of_splitIn0 hd; have hwfFrame := hsp.1
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    simpa [SizedBytes.ofList, ← hsp.2.2] using
      (congrArg SizedBytes.n (SizedBytes.ofList_toList hv)).symm
  have hsec := prob_sections_encodeBytes hwfFrame rom
  have hwords := hsec.2.2.2.1; have hNodeS := hsec.2.2.2.2.2.2.1
  have hPoolS := hsec.2.2.2.2.2.2.2.1; have hLitS := hsec.2.2.2.2.2.2.2.2.1
  have hoff := hdr_offsets_eq_layout hwfFrame rom
  have hNodeOff := hoff.2.1; have hPoolOff := hoff.2.2.1; have hLitOff := hoff.2.2.2.1
  have hsz := wellFramed_sizes hwfFrame; have hSortsSz := hsz.1; have hSymsSz := hsz.2.1
  have hNodesSz := hsz.2.2.1; have hPoolSz := hsz.2.2.2.1; have hLitSz := hsz.2.2.2.2.1
  clear hf hsp hsec hoff hsz
  exact (validateProbTables?_of_wf hwf).elim fun symsV e1 => e1.elim fun nodesV hvt => by
    have hresSz := hvt.2.2.2.1; have hsymSz := hvt.2.2.2.2.2.1
    have hsymSpec := hvt.2.2.2.2.2.2.1; have hnodTab := hvt.2.2.2.2.2.2.2.1; clear hvt
    have hSymAllFun : ∀ k : Nat,
        symsV[k]? = (symsV[k]?).map fun (e : SymKind × FunSig) => (.funSym, e.2) := fun k => by
      by_cases hk : k < symsV.size
      · have hkP : k < p.syms.size := hsymSz ▸ hk
        rw [(hsymSpec k hkP).2.2.2.2.2, (hsymsAgree k hkP).1]; rfl
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl
    have hnt := validateNodeTable?_step_inv symsV hSymAllFun nodesV p.nodes.toList #[] hnodTab
      (fun _ hc => (Nat.not_lt_zero _ hc).elim)
    have hNodesVSz : nodesV.size = p.nodes.size := by
      have h := hnt.2.1; rw [Array.size_empty, Nat.zero_add, Array.length_toList] at h; exact h
    have hNodeStepV : ∀ k (hk : k < p.nodes.size),
        validateNodeRec? p.pool p.lits p.resolvedSorts symsV (Array.extract nodesV 0 k)
          (p.nodes[k]'hk) = nodesV[k]? := fun k hk => by
      have h1 := hnt.2.2.2 k (by rw [Array.length_toList]; exact hk)
      rw [Array.size_empty, Nat.zero_add] at h1; exact h1
    clear hnt
    have hNodeSortLt : ∀ c (hc : c < p.nodes.size), (p.nodes[c]).sortId.toNat < p.sorts.size := by
      intro c hc; have hstep := hNodeStepV c hc
      rw [Array.getElem?_eq_getElem (hNodesVSz.symm ▸ hc)] at hstep
      exact hresSz ▸ (validateNodeRec?_noVar hSymAllFun hstep).1
    intro iStar hiStar
    have hnNodesPos : p.nodes.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hiStar)
    let hdr := probHdrBitsK (encodeBytes (p.toBytes ++ rom))
    let poolTrie : BinTrie Nat := condK (Nat.beq p.pool.size 0) .empty (buildU32TrieK p.pool.size
      (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.poolOff)))
    let litTrie : BinTrie Nat := condK (Nat.beq p.lits.size 0) .empty (buildU64TrieK p.lits.size
      (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.litOff)))
    let nodeStream := Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.nodeOff)
    let natTrie := buildNatLitTrieK M p.sorts.size p.nodes.size p.lits.size litTrie nodeStream
    have hPoolTrieGet : ∀ idx (hidx : idx < p.pool.size),
        poolTrie.getK 0 idx = (p.pool[idx]'hidx).toNat := fun idx hidx => by
      dsimp only [poolTrie]; rw [list_pull5] at hPoolS
      rw [(nat_beq_false_iff _ _).mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)),
          condK_false, hPoolS]
      exact buildU32TrieK_get p.pool _ (hPoolSz ▸ p.header.nPool.toBitVec.isLt) hidx
    have hLitTrieGet : ∀ idx (hidx : idx < p.lits.size),
        litTrie.getK 0 idx = (p.lits[idx]'hidx).toNat := fun idx hidx => by
      dsimp only [litTrie]; rw [list_pull4] at hLitS
      rw [(nat_beq_false_iff _ _).mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)),
          condK_false, hLitS]
      exact buildU64TrieK_get p.lits _ (hLitSz ▸ p.header.nLit.toBitVec.isLt) hidx
    let tailNodes := encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
      (encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom))))
    have hns : nodeStream = encodeBytes
        (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++ tailNodes) := by
      dsimp only [nodeStream, tailNodes]; rw [hNodeS, list_pull6]
    have hNatTrieGet : ∀ c (_ : c < p.nodes.size), natTrie.getK none c = p.natLitAt? c := by
      intro c hc; dsimp only [natTrie]; rw [hns]
      exact buildNatLitTrieK_get M p tailNodes (hNodesSz ▸ p.header.nNodes.toBitVec.isLt)
        hsortsAgree hNodeSortLt litTrie hLitTrieGet c hc
    have hnU32 : p.nodes.size < 2 ^ 32 := hNodesSz ▸ p.header.nNodes.toBitVec.isLt
    let stepFn := evalNodeStepK M (prob := b.n) p.sorts.size p.syms.size p.pool.size p.lits.size
      poolTrie litTrie natTrie
    have hevalEq : evalNodesK M b.n = unpageState8K none p.nodes.size
        (seqFoldK stepFn 128 (2 ^ 128 - 1) p.nodes.toList.length 0
          (encodeBytes (encodeChunks NodeRec.toBytesLE p.nodes.toList ++
            (zeroPadBytes (p.nodes.toList.length * recordBytes) ++ tailNodes))) .empty) := by
      have hshP : Nat.shiftRight b.n (Nat.mul 8 (poolOffBytesOfHdrK hdr)) =
          Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.poolOff) := by
        rw [hbn, hPoolOff]; rfl
      have hshL : Nat.shiftRight b.n (Nat.mul 8 (litOffBytesOfHdrK hdr)) =
          Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * p.header.layout.litOff) := by
        rw [hbn, hLitOff]; rfl
      have hshN : Nat.shiftRight b.n (Nat.mul 8 (nodeOffBytesOfHdrK hdr)) = nodeStream := by
        rw [hbn, hNodeOff]; rfl
      unfold evalNodesK; dsimp only
      rw [show probHdrBitsK b.n = hdr by rw [hbn],
          (hwords 2 (by decide)).trans hSortsSz.symm, (hwords 3 (by decide)).trans hSymsSz.symm,
          (hwords 4 (by decide)).trans hNodesSz.symm, (hwords 5 (by decide)).trans hPoolSz.symm,
          (hwords 6 (by decide)).trans hLitSz.symm, (nat_beq_false_iff _ _).mpr hnNodesPos]
      dsimp only; rw [hshP, hshL, hshN]
      change unpageState8K none p.nodes.size
        (dacFoldK stepFn 128 mask128K p.nodes.size nodeStream .empty) = _
      congr 1
      rw [dacFoldK_eq_seqFoldK stepFn 128 mask128K rfl (by decide) rfl (lt_u33_of_u32 hnU32),
          show mask128K = 2 ^ 128 - 1 from rfl, hns,
          show encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList =
            encodeChunks NodeRec.toBytesLE p.nodes.toList ++
              zeroPadBytes (p.nodes.toList.length * recordBytes) from rfl,
          List.append_assoc,
          show p.nodes.size = p.nodes.toList.length from Array.length_toList.symm]
    rw [hevalEq]
    exact evalNodesK_mainLoop M hd hfit hsortsAgree hsymsAgree symsV hsymSz
      (fun idx h => (hsymSpec idx h).2.2.2.2.2) hresSz nodesV hNodesVSz hNodeSortLt
      poolTrie litTrie natTrie hPoolTrieGet hLitTrieGet hNatTrieGet hNodeStepV hnNodesPos hnU32
      p.nodes.toList 0 .empty
      (zeroPadBytes (p.nodes.toList.length * recordBytes) ++ tailNodes)
      (by rw [Nat.zero_add, Array.length_toList]) paged8_zero_wf
      (fun idx _ => by simp only [Nat.zero_add, Array.getElem_toList])
      (fun _ hc => (Nat.not_lt_zero _ hc).elim) iStar hiStar
/-! ## 3. Top-Level `assertsK_iff` and `cpc_refute` Theorems (`<= std3`) -/
private theorem optRec_conj_iff (P : Prop) (acc : Option Prop) :
    Option.rec True (fun Q => Q) (Option.rec (some P) (fun tail => some (P ∧ tail)) acc) ↔
      (P ∧ Option.rec True (fun Q => Q) acc) := by
  cases acc with | none => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩ | some _ => exact Iff.rfl
private theorem valAsProp_eq_dynHolds {R : Type} {U D : Nat → Type}
    (σ : SmtSort) (v : Value R U D σ) : valAsProp σ v = dynHolds ⟨σ, v⟩ := by cases σ <;> rfl
private theorem seqFoldRight_conj_iff (b : SizedBytes) (hv : b.Valid) {p : Prob}
    {rom : List UInt8} (hd : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf)
    (M : KModel) (hfit : fitsK M b.n = true)
    (nodesV : Array ValidNodeInfo) (hNodesVSz : nodesV.size = p.nodes.size) :
    ∀ (xs : List TermId) (tail : List UInt8) (idx : Nat), allBoolNodeIdsB nodesV xs = true →
      (Option.rec True (fun P => P)
        (seqFoldRightK (conjStepK M (evalNodesK M b.n)) 32 4294967295 xs.length idx
          (encodeBytes (encodeChunks u32ToBytesLE xs ++ tail)) none) ↔
        ∀ tid ∈ xs, tid.toNat < p.nodes.size ∧ dynHolds (p.evalTerm (M.toModel hd hfit) tid))
  | [] => fun _ _ _ => by
    rw [List.length_nil, seqFoldRightK_zero]
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => trivial⟩
  | tid :: rest => fun tail idx hbool => by
    unfold allBoolNodeIdsB at hbool; rw [List.all_cons] at hbool; have hb := bool_and_elim hbool
    have htidLt : tid.toNat < p.nodes.size := by
      by_cases hlt : tid.toNat < nodesV.size
      · exact hNodesVSz ▸ hlt
      · have hb1 := hb.1; rw [dite_eq_right hlt] at hb1; cases hb1
    have hcs := encodeChunks_cons_step u32ToBytesLE 4 u32ToBytesLE_length tid rest tail
    rw [show 8 * 4 = 32 from rfl, show 2 ^ 32 - 1 = 4294967295 from rfl,
      littleEndian_u32ToBytesLE] at hcs
    rw [List.length_cons, seqFoldRightK_succ, hcs.1, hcs.2.1, hcs.2.2]
    unfold conjStepK; dsimp only; rw [optRec_conj_iff]
    exact (evalNodesK_get_eq_evalNode b hv hd hwf M hfit tid.toNat htidLt).elim fun _ he => by
      rw [he.1]; dsimp only [entryHoldsK]; rw [valAsProp_eq_dynHolds, he.2]
      have hrec := seqFoldRight_conj_iff b hv hd hwf M hfit nodesV hNodesVSz
        rest tail (idx + 1) hb.2
      refine ⟨fun ⟨h0, hrest⟩ t ht => ?_, fun hall => ⟨(hall tid (List.mem_cons_self ..)).2,
        hrec.mpr fun t hmem => hall t (List.mem_cons_of_mem _ hmem)⟩⟩
      rcases List.mem_cons.mp ht with rfl | hmem; exact ⟨htidLt, h0⟩; exact hrec.mp hrest t hmem
/-- **Ruling 2 `Wire.assertsK_iff` (`<= std3`)**: two-way equivalence between `(assertsK, lemmasK)`
and `(p.Holds _ p.asserts, p.Holds _ p.lemmas)` on any `Wf` problem `p` with `fitsK M b.n`. -/
public theorem assertsK_iff (b : SizedBytes) (hv : b.Valid) {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf) (M : KModel) (hfit : fitsK M b.n = true) :
    (assertsK M b.n ↔ p.Holds (M.toModel hd hfit) p.asserts) ∧
    (lemmasK  M b.n ↔ p.Holds (M.toModel hd hfit) p.lemmas) := by
  have hsp := eq_append_of_splitIn0 hd; have hwfFrame := hsp.1
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    simpa [SizedBytes.ofList, ← hsp.2.2] using
      (congrArg SizedBytes.n (SizedBytes.ofList_toList hv)).symm
  have hsec := prob_sections_encodeBytes hwfFrame rom
  have hwords := hsec.2.2.2.1; have hAssertS := hsec.2.2.2.2.2.2.2.2.2.1
  have hLemmaS := hsec.2.2.2.2.2.2.2.2.2.2
  have hoff := hdr_offsets_eq_layout hwfFrame rom
  have hAssertOff := hoff.2.2.2.2.1; have hLemmaOff := hoff.2.2.2.2.2.1
  have hsz := wellFramed_sizes hwfFrame
  have hAssSz := hsz.2.2.2.2.2.1; have hLemSz := hsz.2.2.2.2.2.2.1
  clear hsp hsec hoff hsz
  exact (validateProbTables?_of_wf hwf).elim fun _ e1 => e1.elim fun nodesV hvt => by
    have hnodTab := hvt.2.2.2.2.2.2.2.1; have hboolAss := hvt.2.2.2.2.2.2.2.2.1
    have hboolLem := hvt.2.2.2.2.2.2.2.2.2; clear hvt
    have hNodesVSz : nodesV.size = p.nodes.size := by
      have h := validateNodeTable?_size p.nodes.toList #[] hnodTab
      rw [Array.size_empty, Nat.zero_add, Array.length_toList] at h; exact h
    let hdr := probHdrBitsK (encodeBytes (p.toBytes ++ rom))
    have hConj (arr : Array TermId) (offK offL : Nat) (tail : List UInt8)
        (hSz : arr.size ≤ 2 ^ 33) (hOff : offK = offL)
        (hSec : Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * offL) =
          encodeBytes (encodeAlignedChunks 4 u32ToBytesLE arr.toList ++ tail))
        (hBool : allBoolNodeIdsB nodesV arr.toList = true) :
        condK (Nat.beq arr.size 0) True (Option.rec True (fun P => P)
          (dacFoldRightK (conjStepK M (evalNodesK M (encodeBytes (p.toBytes ++ rom))))
            32 4294967295 arr.size (Nat.shiftRight (encodeBytes (p.toBytes ++ rom)) (8 * offK))
            none)) ↔ p.Holds (M.toModel hd hfit) arr := by
      unfold Prob.Holds; by_cases h0 : arr.size = 0
      · rw [(nat_beq_true_iff _ _).mpr h0, condK_true,
            Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero h0)]
        exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => trivial⟩
      · rw [(nat_beq_false_iff _ _).mpr h0, condK_false, hOff, hSec,
            dacFoldRightK_eq_seqFoldRightK _ 32 4294967295 rfl (by decide) rfl hSz, ← hbn]
        unfold encodeAlignedChunks; rw [List.append_assoc,
          show arr.size = arr.toList.length from Array.length_toList.symm]
        exact seqFoldRight_conj_iff b hv hd hwf M hfit nodesV hNodesVSz arr.toList _ 0 hBool
    refine ⟨?_, ?_⟩
    · conv => lhs; rw [hbn]
      unfold assertsK; change condK (Nat.beq (hdrWordK hdr 7) 0) True _ ↔ _
      rw [(hwords 7 (by decide)).trans hAssSz.symm]
      exact hConj p.asserts _ p.header.layout.assertOff _
        (lt_u33_of_u32 (hAssSz ▸ p.header.nAsserts.toBitVec.isLt))
        hAssertOff (by rw [list_pull3] at hAssertS; exact hAssertS) hboolAss
    · conv => lhs; rw [hbn]
      unfold lemmasK; change condK (Nat.beq (hdrWordK hdr 8) 0) True _ ↔ _
      rw [(hwords 8 (by decide)).trans hLemSz.symm]
      exact hConj p.lemmas _ p.header.layout.lemmaOff _
        (lt_u33_of_u32 (hLemSz ▸ p.header.nLemmas.toBitVec.isLt))
        hLemmaOff (by rw [List.append_assoc] at hLemmaS; exact hLemmaS) hboolLem
public theorem emptyRom_valid : emptyRom.Valid := SizedBytes.ofList_valid []
public theorem emptyRom_toList : emptyRom.toList = [] := SizedBytes.toList_ofList []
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
  have hromEq : rom = romPin.toList := by
    have h1 := Wire.romSliceK_eq_encodeBytes in0 hv hsplit
    have h2 := congrArg SizedBytes.n (SizedBytes.ofList_toList hromValid)
    dsimp only [SizedBytes.ofList] at h2
    simpa only [decodeBytes_encodeBytes] using
      congrArg decodeBytes (h1.symm.trans (hrom.trans h2.symm))
  rcases Wire.assertsK_iff in0 hv hsplit hwf M hfit with ⟨hAssIff, hLemIff⟩
  exact fun hass => hunsatImp (hromEq ▸ hromSound) (M.toModel hsplit hfit)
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
