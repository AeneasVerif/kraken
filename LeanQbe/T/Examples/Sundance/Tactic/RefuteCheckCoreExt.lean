/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound
public import LeanQbe.T.Examples.Sundance.Tactic.Extends
public import LeanQbe.T.Examples.Sundance.Tactic.ExtendsDecode
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Unified `CheckCoreExt` Refutation Bridge for `by sundance` (`RefuteCheckCoreExt.lean`)

Connects `by sundance`'s reified DAG encoder (`encode g`, `encode_sound`) and prefix-extension
check (`probExtends`, `decodeProbNat?`) to the unified `292`-function `CheckCoreExt` SMT proof
checker (`checkCoreExtSundanceProc`, `checkCoreExtSundancePost`, `Prob.UnsatDt`):

1. **`splitIn0_eq_decodeProbBytes?`**: exact wire agreement between `Cpc.Wire.splitIn0` and
   `Sundance.Ref.decodeProbBytes?` (`p = q.toProb ∧ rom = []`).
2. **`encode_tacticWf` & semantic bridge**: every model `M` of `evalProb p` (`encode g = some p`)
   is a model of `q.toProb` in `Cpc.CheckCore.Proofs.DagBridges` whenever `probExtends p q = true`
   and `q.lemmas = #[]`, so `q.toProb.UnsatDt → SundanceUnsat p`.
3. **`checkCoreExt_refute`, `checkCoreExt_refute_sized`, & `checkCoreExt_refute_prefix_sized`**
   (`<= std3`, `#assert_std3` audited): kernel-fast `SizedBytes` refutation soundness over
   `checkCoreExtSundanceProc` (`O(|p| log |p|)` prefix-only via `checkProbPrefixExtNat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- Kernel check for the unified `CheckCoreExt` Sundance checker: `bytes` decodes to a lemma-free
problem extending `encode g`. -/
def checkProbExt (g : Goal) (bytes : List UInt8) : Bool :=
  match encode g, decodeProbBytes? bytes with
  | some p, some q => probExtends p q && q.lemmas.toList.isEmpty
  | _, _ => false

/-- `checkProbExt g (SizedBytes.toList ⟨len, n⟩)`, decoding from `n` via `decodeProbNat?`. -/
def checkProbExtNat (g : Goal) (len n : Nat) : Bool :=
  match encode g, decodeProbNat? len n with
  | some p, some q => probExtends p q && q.lemmas.toList.isEmpty
  | _, _ => false

/-- `O(|p| log |p|)` prefix-only kernel check for `checkCoreExtSundanceProc`: encodes `g` to `p`
and verifies `p`'s prefix, header, and lemma/datatype emptiness directly from `(len, n)` without
decoding solver-appended `q` sections. -/
def checkProbPrefixExtNat (g : Goal) (len n : Nat) : Bool :=
  match encode g with
  | some p => checkProbPrefixNat p len n
  | none => false

end -- @[expose] public section

public section

theorem checkProbExtNat_eq (g : Goal) (len n : Nat) :
    checkProbExtNat g len n = checkProbExt g (SizedBytes.toList ⟨len, n⟩) := by
  simp only [checkProbExtNat, checkProbExt, decodeProbNat?_eq]

/-! ## 1. Wire Decoder Agreement (`splitIn0` ↔ `decodeProbBytes?`) -/

private theorem sliceBytes_append_mid (a b c : List UInt8) :
    sliceBytes (a ++ b ++ c) a.length b.length = b := by
  unfold sliceBytes
  rw [List.append_assoc, List.drop_left, List.take_left]

private theorem encodeChunksSpec_len {α : Type} (k : Nat) (enc : α → List UInt8) :
    ∀ (xs : List α), (∀ x ∈ xs, (enc x).length = k) →
      (encodeChunksSpec enc xs).length = xs.length * k
  | [], _ => by simp [encodeChunksSpec]
  | x :: xs, hk => by
    simp only [encodeChunksSpec, List.length_append, List.length_cons,
      hk x List.mem_cons_self, encodeChunksSpec_len k enc xs (fun y hy => hk y (.tail _ hy))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem encodeChunks_len {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α)
    (hk : ∀ x ∈ xs, (enc x).length = k) :
    (encodeChunks enc xs).length = xs.length * k := by
  rw [encodeChunks_eq_spec]; exact encodeChunksSpec_len k enc xs hk

private theorem encodeAlignedChunks_len {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α)
    (hk : ∀ x ∈ xs, (enc x).length = k) :
    (encodeAlignedChunks k enc xs).length = Cpc.Wire.align8 (xs.length * k) := by
  unfold encodeAlignedChunks zeroPadBytes pad8Count
  rw [List.length_append, encodeChunks_len k enc xs hk, List.length_replicate]
  have hge := Cpc.Wire.align8_ge (xs.length * k); omega

private theorem align8_add_mod8 {base m : Nat} (hb : base % 8 = 0) :
    Cpc.Wire.align8 (base + m) = base + Cpc.Wire.align8 m := by
  unfold Cpc.Wire.align8; omega

private theorem decodeU32ListAux_spec :
    ∀ (xs acc : List UInt32),
      decodeU32ListAux xs.length (encodeChunksSpec u32ToBytesLE xs) acc =
        some (acc.reverse ++ xs)
  | [], acc => by simp [decodeU32ListAux, encodeChunksSpec]
  | x :: xs, acc => by
    have hinv : u32OfBytesLE? [x.toUInt8, (x >>> 8).toUInt8,
        (x >>> 16).toUInt8, (x >>> 24).toUInt8] = some x := u32OfBytesLE?_toBytesLE x
    simp only [List.length_cons, encodeChunksSpec, u32ToBytesLE, List.cons_append, List.nil_append,
      decodeU32ListAux, hinv]
    rw [decodeU32ListAux_spec xs (x :: acc)]
    simp [List.append_assoc]

private theorem decodeU64ListAux_spec :
    ∀ (xs acc : List UInt64),
      decodeU64ListAux xs.length (encodeChunksSpec u64ToBytesLE xs) acc =
        some (acc.reverse ++ xs)
  | [], acc => by simp [decodeU64ListAux, encodeChunksSpec]
  | x :: xs, acc => by
    have hinv : u64OfBytesLE?
        [x.toUInt32.toUInt8, (x.toUInt32 >>> 8).toUInt8,
         (x.toUInt32 >>> 16).toUInt8, (x.toUInt32 >>> 24).toUInt8,
         (x >>> 32).toUInt32.toUInt8, ((x >>> 32).toUInt32 >>> 8).toUInt8,
         ((x >>> 32).toUInt32 >>> 16).toUInt8, ((x >>> 32).toUInt32 >>> 24).toUInt8] = some x :=
      u64OfBytesLE?_toBytesLE x
    simp only [List.length_cons, encodeChunksSpec, u64ToBytesLE, u32ToBytesLE,
      List.cons_append, List.nil_append, decodeU64ListAux, hinv]
    rw [decodeU64ListAux_spec xs (x :: acc)]
    simp [List.append_assoc]

private theorem decodeRec16ListAux_spec {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (hlen : ∀ x, (enc x).length = 16) :
    ∀ (xs acc : List α), (∀ x ∈ xs, dec (enc x) = some x) →
      decodeRec16ListAux dec xs.length (encodeChunksSpec enc xs) acc = some (acc.reverse ++ xs)
  | [], acc, _ => by simp [decodeRec16ListAux, encodeChunksSpec]
  | x :: xs, acc, hinv => by
    have h16 : (enc x).length = 16 := hlen x
    have hge : ¬ (enc x ++ encodeChunksSpec enc xs).length < 16 := by
      rw [List.length_append, h16]; omega
    have htake : (enc x ++ encodeChunksSpec enc xs).take 16 = enc x := by
      rw [← h16, List.take_left]
    have hdrop : (enc x ++ encodeChunksSpec enc xs).drop 16 = encodeChunksSpec enc xs := by
      rw [← h16, List.drop_left]
    simp only [List.length_cons, encodeChunksSpec, decodeRec16ListAux, hge, ↓reduceIte,
      htake, hdrop, hinv x List.mem_cons_self]
    rw [decodeRec16ListAux_spec enc dec hlen xs (x :: acc)
      (fun y hy => hinv y (List.mem_cons_of_mem _ hy))]
    simp [List.append_assoc]

private theorem decodeU32Array?_aligned {pre suf : List UInt8} (xs : List UInt32) :
    decodeU32Array? (pre ++ encodeAlignedChunks 4 u32ToBytesLE xs ++ suf)
      pre.length xs.length = some xs.toArray := by
  have hlen : (encodeChunks u32ToBytesLE xs).length = 4 * xs.length := by
    rw [encodeChunks_len 4 u32ToBytesLE xs (fun _ _ => rfl)]; omega
  have hle : pre.length + 4 * xs.length ≤
      (pre ++ encodeAlignedChunks 4 u32ToBytesLE xs ++ suf).length := by
    simp only [encodeAlignedChunks, List.length_append, hlen]; omega
  unfold decodeU32Array?
  simp only [hle, ↓reduceIte]
  have hcat : pre ++ encodeAlignedChunks 4 u32ToBytesLE xs ++ suf =
      pre ++ encodeChunks u32ToBytesLE xs ++ (zeroPadBytes (xs.length * 4) ++ suf) := by
    simp [encodeAlignedChunks, List.append_assoc]
  rw [hcat, ← hlen, sliceBytes_append_mid, encodeChunks_eq_spec, decodeU32ListAux_spec]
  simp

private theorem decodeU64Array?_aligned {pre suf : List UInt8} (xs : List UInt64) :
    decodeU64Array? (pre ++ encodeAlignedChunks 8 u64ToBytesLE xs ++ suf)
      pre.length xs.length = some xs.toArray := by
  have hlen : (encodeChunks u64ToBytesLE xs).length = 8 * xs.length := by
    rw [encodeChunks_len 8 u64ToBytesLE xs (fun _ _ => rfl)]; omega
  have hle : pre.length + 8 * xs.length ≤
      (pre ++ encodeAlignedChunks 8 u64ToBytesLE xs ++ suf).length := by
    simp only [encodeAlignedChunks, List.length_append, hlen]; omega
  unfold decodeU64Array?
  simp only [hle, ↓reduceIte]
  have hcat : pre ++ encodeAlignedChunks 8 u64ToBytesLE xs ++ suf =
      pre ++ encodeChunks u64ToBytesLE xs ++ (zeroPadBytes (xs.length * 8) ++ suf) := by
    simp [encodeAlignedChunks, List.append_assoc]
  rw [hcat, ← hlen, sliceBytes_append_mid, encodeChunks_eq_spec, decodeU64ListAux_spec]
  simp

private theorem decodeRec16Array?_aligned {α : Type} {pre suf : List UInt8}
    (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (hlen16 : ∀ x, (enc x).length = 16) (xs : List α)
    (hinv : ∀ x ∈ xs, dec (enc x) = some x) :
    (if pre.length + recordBytes * xs.length ≤
        (pre ++ encodeAlignedChunks recordBytes enc xs ++ suf).length then
      (decodeRec16ListAux dec xs.length
        (sliceBytes (pre ++ encodeAlignedChunks recordBytes enc xs ++ suf)
          pre.length (recordBytes * xs.length)) []).map List.toArray
    else none) = some xs.toArray := by
  have hlen : (encodeChunks enc xs).length = recordBytes * xs.length := by
    rw [encodeChunks_len recordBytes enc xs (fun x _ => hlen16 x), Nat.mul_comm]
  have hle : pre.length + recordBytes * xs.length ≤
      (pre ++ encodeAlignedChunks recordBytes enc xs ++ suf).length := by
    simp only [encodeAlignedChunks, List.length_append, hlen]; omega
  simp only [hle, ↓reduceIte]
  have hcat : pre ++ encodeAlignedChunks recordBytes enc xs ++ suf =
      pre ++ encodeChunks enc xs ++ (zeroPadBytes (xs.length * recordBytes) ++ suf) := by
    simp [encodeAlignedChunks, List.append_assoc]
  rw [hcat, ← hlen, sliceBytes_append_mid, encodeChunks_eq_spec,
    decodeRec16ListAux_spec enc dec hlen16 xs [] hinv]
  simp

private theorem splitIn0_decode_sections {bs : List UInt8} {p : Prob} {rom : List UInt8}
    (hsp : splitIn0 bs = some (p, rom)) :
    p.header.headerValid = true ∧ p.header.probBytes.toNat = p.header.layout.totalBytes ∧
    p.header.layout.totalBytes = p.toBytes.length ∧ p.toBytes ++ rom = bs ∧
    p.dt.size = p.header.nDt.toNat ∧
    decodeU32Array? bs 0 probHeaderWords = some p.header.toWords ∧
    decodeSortRecs? bs p.header.layout.sortOff p.header.nSorts.toNat = some p.sorts ∧
    decodeSymRecs? bs p.header.layout.symOff p.header.nSyms.toNat = some p.syms ∧
    decodeNodeRecs? bs p.header.layout.nodeOff p.header.nNodes.toNat = some p.nodes ∧
    decodeU32Array? bs p.header.layout.poolOff p.header.nPool.toNat = some p.pool ∧
    decodeU64Array? bs p.header.layout.litOff p.header.nLit.toNat = some p.lits ∧
    decodeU32Array? bs p.header.layout.assertOff p.header.nAsserts.toNat = some p.asserts ∧
    decodeU32Array? bs p.header.layout.lemmaOff p.header.nLemmas.toNat = some p.lemmas ∧
    decodeU32Array? bs p.header.layout.dtOff p.header.nDt.toNat = some p.dt := by
  obtain ⟨hwf, _, hcat⟩ := eq_append_of_splitIn0 hsp
  subst hcat
  unfold Prob.WellFramed Prob.wellFramedB at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHdrV, hSorts⟩, hSyms⟩, hNodes⟩, hPool⟩, hLit⟩,
    hAsserts⟩, hLemmas⟩, hDt⟩, hProbB⟩, hSymAr⟩
  let lay := p.header.layout
  let s0 := encodeChunks u32ToBytesLE p.header.toWords.toList
  let eS := encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList
  let eY := encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList
  let eN := encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList
  let eP := encodeAlignedChunks 4 u32ToBytesLE p.pool.toList
  let eL := encodeAlignedChunks 8 u64ToBytesLE p.lits.toList
  let eA := encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList
  let eM := encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList
  let eD := encodeAlignedChunks 4 u32ToBytesLE p.dt.toList
  have hS {xs ys : List UInt8} {prev k n : Nat} {α : Type} (enc : α → List UInt8) (zs : List α)
      (hP : prev = xs.length) (hm : prev % 8 = 0) (hk : ∀ x ∈ zs, (enc x).length = k)
      (hn : zs.length = n) (hy : ys = encodeAlignedChunks k enc zs) :
      Cpc.Wire.align8 (prev + n * k) = (xs ++ ys).length := by
    have hm' : xs.length % 8 = 0 := hP ▸ hm
    rw [hP, align8_add_mod8 hm', hy, List.length_append, encodeAlignedChunks_len k enc zs hk, hn]
  have hl0 : s0.length = 64 := by
    dsimp [s0]; rw [encodeChunks_len 4 u32ToBytesLE _ (fun _ _ => rfl),
      show p.header.toWords.toList.length = 16 by simpa using ProbHeader.toWords_size p.header]
  have ho1 : lay.sortOff = s0.length := by rw [hl0]; rfl
  have ho2 : lay.symOff = (s0 ++ eS).length :=
    hS _ _ ho1 (show probHeaderBytes % 8 = 0 from rfl) (fun _ _ => rfl) (by simp [hSorts]) rfl
  have ho3 : lay.nodeOff = (s0 ++ eS ++ eY).length :=
    hS _ _ ho2 (align8_mod _) (fun _ _ => rfl) (by simp [hSyms]) rfl
  have ho4 : lay.poolOff = (s0 ++ eS ++ eY ++ eN).length :=
    hS _ _ ho3 (align8_mod _) (fun _ _ => rfl) (by simp [hNodes]) rfl
  have ho5 : lay.litOff = (s0 ++ eS ++ eY ++ eN ++ eP).length :=
    hS _ _ ho4 (align8_mod _) (fun _ _ => rfl) (by simp [hPool]) rfl
  have ho6 : lay.assertOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL).length :=
    hS _ _ ho5 (align8_mod _) (fun _ _ => rfl) (by simp [hLit]) rfl
  have ho7 : lay.lemmaOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA).length :=
    hS _ _ ho6 (align8_mod _) (fun _ _ => rfl) (by simp [hAsserts]) rfl
  have ho8 : lay.dtOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM).length :=
    hS _ _ ho7 (align8_mod _) (fun _ _ => rfl) (by simp [hLemmas]) rfl
  have hoT : lay.totalBytes = p.toBytes.length := by
    rw [show p.toBytes.length = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD).length from
      congrArg List.length (by unfold Prob.toBytes; rfl)]
    exact hS _ _ ho8 (align8_mod _) (fun _ _ => rfl) (by simp [hDt]) rfl
  have hHdrDec : decodeU32Array? (p.toBytes ++ rom) 0 probHeaderWords = some p.header.toWords := by
    have hle : 0 + 4 * probHeaderWords ≤ (p.toBytes ++ rom).length := by
      rw [List.length_append]
      have h1 : 64 ≤ p.toBytes.length := by
        rw [show p.toBytes = s0 ++ (eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD) by
          unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]]
        rw [List.length_append, hl0]; omega
      show 0 + 4 * 16 ≤ p.toBytes.length + rom.length; omega
    unfold decodeU32Array?
    simp only [hle, ↓reduceIte]
    have hcat0 : p.toBytes ++ rom =
        [] ++ s0 ++ (eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    have hlenW : p.header.toWords.toList.length = probHeaderWords := by
      simpa [probHeaderWords] using ProbHeader.toWords_size p.header
    rw [hcat0, show 4 * probHeaderWords = s0.length by rw [hl0]; rfl,
      show (0 : Nat) = ([] : List UInt8).length from rfl, sliceBytes_append_mid,
      ← hlenW]
    dsimp only [s0]
    rw [encodeChunks_eq_spec, decodeU32ListAux_spec]
    simp
  have hSortsDec : decodeSortRecs? (p.toBytes ++ rom) lay.sortOff p.header.nSorts.toNat =
      some p.sorts := by
    have hcat1 : p.toBytes ++ rom =
        s0 ++ eS ++ (eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    unfold decodeSortRecs?
    rw [ho1, ← hSorts, hcat1]
    have h := decodeRec16Array?_aligned (pre := s0)
      (suf := eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom)
      SortRec.toBytesLE SortRec.ofBytesLE? (fun _ => rfl)
      p.sorts.toList (fun r _ => SortRec.ofBytesLE?_toBytesLE r)
    simpa [Array.toArray_toList] using h
  have hSymsDec : decodeSymRecs? (p.toBytes ++ rom) lay.symOff p.header.nSyms.toNat =
      some p.syms := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS) ++ eY ++ (eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    unfold decodeSymRecs?
    rw [ho2, ← hSyms, hcat1]
    have h := decodeRec16Array?_aligned (pre := s0 ++ eS)
      (suf := eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom)
      SymRec.toBytesLE SymRec.ofBytesLE? (fun _ => rfl)
      p.syms.toList (fun r hr => SymRec.ofBytesLE?_toBytesLE r (hSymAr r hr))
    simpa [Array.toArray_toList] using h
  have hNodesDec : decodeNodeRecs? (p.toBytes ++ rom) lay.nodeOff p.header.nNodes.toNat =
      some p.nodes := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS ++ eY) ++ eN ++ (eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    unfold decodeNodeRecs?
    rw [ho3, ← hNodes, hcat1]
    have h := decodeRec16Array?_aligned (pre := s0 ++ eS ++ eY)
      (suf := eP ++ eL ++ eA ++ eM ++ eD ++ rom)
      NodeRec.toBytesLE NodeRec.ofBytesLE? (fun _ => rfl)
      p.nodes.toList (fun r _ => NodeRec.ofBytesLE?_toBytesLE r)
    simpa [Array.toArray_toList] using h
  have hPoolDec : decodeU32Array? (p.toBytes ++ rom) lay.poolOff p.header.nPool.toNat =
      some p.pool := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN) ++ eP ++ (eL ++ eA ++ eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    rw [ho4, ← hPool, hcat1]
    simpa [Array.toArray_toList] using
      decodeU32Array?_aligned (pre := s0 ++ eS ++ eY ++ eN)
        (suf := eL ++ eA ++ eM ++ eD ++ rom) p.pool.toList
  have hLitsDec : decodeU64Array? (p.toBytes ++ rom) lay.litOff p.header.nLit.toNat =
      some p.lits := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP) ++ eL ++ (eA ++ eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    rw [ho5, ← hLit, hcat1]
    simpa [Array.toArray_toList] using
      decodeU64Array?_aligned (pre := s0 ++ eS ++ eY ++ eN ++ eP)
        (suf := eA ++ eM ++ eD ++ rom) p.lits.toList
  have hAssertsDec : decodeU32Array? (p.toBytes ++ rom) lay.assertOff p.header.nAsserts.toNat =
      some p.asserts := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP ++ eL) ++ eA ++ (eM ++ eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    rw [ho6, ← hAsserts, hcat1]
    simpa [Array.toArray_toList] using
      decodeU32Array?_aligned (pre := s0 ++ eS ++ eY ++ eN ++ eP ++ eL)
        (suf := eM ++ eD ++ rom) p.asserts.toList
  have hLemmasDec : decodeU32Array? (p.toBytes ++ rom) lay.lemmaOff p.header.nLemmas.toNat =
      some p.lemmas := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA) ++ eM ++ (eD ++ rom) := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    rw [ho7, ← hLemmas, hcat1]
    simpa [Array.toArray_toList] using
      decodeU32Array?_aligned (pre := s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA)
        (suf := eD ++ rom) p.lemmas.toList
  have hDtDec : decodeU32Array? (p.toBytes ++ rom) lay.dtOff p.header.nDt.toNat =
      some p.dt := by
    have hcat1 : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM) ++ eD ++ rom := by
      unfold Prob.toBytes; simp [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
    rw [ho8, ← hDt, hcat1]
    simpa [Array.toArray_toList] using
      decodeU32Array?_aligned (pre := s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM)
        (suf := rom) p.dt.toList
  exact ⟨hHdrV, hProbB, hoT, rfl, hDt, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec,
    hLitsDec, hAssertsDec, hLemmasDec, hDtDec⟩

/-- Exact wire agreement between `Cpc.Wire.splitIn0` and `Sundance.Ref.decodeProbBytes?`:
when both succeed on `bs`, `rom = []` and `p = q.toProb`. -/
theorem splitIn0_eq_decodeProbBytes? {bs : List UInt8} {p : Prob} {rom : List UInt8}
    {q : SundanceProb}
    (hsp : splitIn0 bs = some (p, rom)) (hdec : decodeProbBytes? bs = some q) :
    p = q.toProb ∧ rom = [] := by
  obtain ⟨_, _, hoT, hcat, _, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec⟩ := splitIn0_decode_sections hsp
  subst hcat
  unfold decodeProbBytes? at hdec
  simp only [bind, Option.bind, hHdrDec, ProbHeader.ofWords?_toWords] at hdec
  split at hdec
  · cases hdec
  · split at hdec
    · cases hdec
    · split at hdec
      · cases hdec
      · rename_i hLenEq
        simp only [bne_iff_ne, ne_eq, Classical.not_not, List.length_append, ← hoT] at hLenEq
        have hrom : rom = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec, hAssertsDec,
          hLemmasDec, hDtDec] at hdec
        cases hdt : decodeDtTable? p.dt with
        | none => rw [hdt] at hdec; cases hdec
        | some dts =>
          rw [hdt] at hdec
          simp only [Option.some.injEq] at hdec
          subst hdec
          exact ⟨rfl, hrom⟩

private theorem decodeProbBytes?_of_splitIn0_prefix {pT : SundanceProb} {len n : Nat}
    {p : Prob} {rom : List UInt8}
    (hsp : splitIn0 (SizedBytes.toList ⟨len, n⟩) = some (p, rom))
    (hchk : checkProbPrefixNat pT len n = true) :
    ∃ q : SundanceProb, decodeProbBytes? (SizedBytes.toList ⟨len, n⟩) = some q ∧
      q.toProb = p ∧ q.dts = #[] := by
  obtain ⟨hv, hpb, _, _, hdtSz, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec⟩ := splitIn0_decode_sections hsp
  obtain ⟨hdr, h0, _, _, hlenEq, _, hdt0⟩ := checkProbPrefixNat_hdr hchk
  have hHdrNat : decodeU32Array? (SizedBytes.toList ⟨len, n⟩) 0 probHeaderWords =
      some hdr.toWords := by
    rw [SizedBytes.toList, decodeU32Array?_bytes, ← natU32Array?_probHdrBitsK]
    exact h0
  rw [hHdrDec, Option.some.injEq] at hHdrNat
  have hHdrEq : p.header = hdr := by
    have := congrArg ProbHeader.ofWords? hHdrNat
    simpa [ProbHeader.ofWords?_toWords] using this
  have hdtNil : p.dt = #[] := by
    apply Array.ext'
    apply List.eq_nil_of_length_eq_zero
    have : p.header.nDt.toNat = 0 := by rw [hHdrEq, hdt0]; rfl
    simpa [this] using hdtSz
  have hdtTab : decodeDtTable? p.dt = some #[] := by rw [hdtNil]; rfl
  have hBsLen : (SizedBytes.toList ⟨len, n⟩).length = p.header.layout.totalBytes := by
    rw [SizedBytes.toList_length, hlenEq, hHdrEq]
  let q : SundanceProb :=
    ⟨p.header, p.sorts, p.syms, p.nodes, p.pool, p.lits, p.asserts, p.lemmas, p.dt, #[]⟩
  refine ⟨q, ?_, rfl, rfl⟩
  unfold decodeProbBytes?
  simp only [bind, Option.bind, hHdrDec, ProbHeader.ofWords?_toWords, hv, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hpb, bne_self_eq_false, hBsLen, hSortsDec, hSymsDec,
    hNodesDec, hPoolDec, hLitsDec, hAssertsDec, hLemmasDec, hDtDec, hdtTab]
  rfl

private theorem decodeProbBytes?_dtRaw {bs : List UInt8} {q : SundanceProb}
    (hdec : decodeProbBytes? bs = some q) : decodeDtTable? q.dtRaw = some q.dts := by
  unfold decodeProbBytes? at hdec
  simp only [bind, Option.bind] at hdec
  cases h0 : decodeU32Array? bs 0 probHeaderWords with
  | none => simp [h0] at hdec
  | some hdrWs =>
    simp only [h0] at hdec
    cases h1 : ProbHeader.ofWords? hdrWs with
    | none => simp [h1] at hdec
    | some hdr =>
      simp only [h1] at hdec
      split at hdec; · cases hdec
      split at hdec; · cases hdec
      split at hdec; · cases hdec
      cases h2 : decodeSortRecs? bs hdr.layout.sortOff hdr.nSorts.toNat with
      | none => simp [h2] at hdec
      | some sorts =>
        simp only [h2] at hdec
        cases h3 : decodeSymRecs? bs hdr.layout.symOff hdr.nSyms.toNat with
        | none => simp [h3] at hdec
        | some syms =>
          simp only [h3] at hdec
          cases h4 : decodeNodeRecs? bs hdr.layout.nodeOff hdr.nNodes.toNat with
          | none => simp [h4] at hdec
          | some nodes =>
            simp only [h4] at hdec
            cases h5 : decodeU32Array? bs hdr.layout.poolOff hdr.nPool.toNat with
            | none => simp [h5] at hdec
            | some pool =>
              simp only [h5] at hdec
              cases h6 : decodeU64Array? bs hdr.layout.litOff hdr.nLit.toNat with
              | none => simp [h6] at hdec
              | some lits =>
                simp only [h6] at hdec
                cases h7 : decodeU32Array? bs hdr.layout.assertOff hdr.nAsserts.toNat with
                | none => simp [h7] at hdec
                | some asserts =>
                  simp only [h7] at hdec
                  cases h8 : decodeU32Array? bs hdr.layout.lemmaOff hdr.nLemmas.toNat with
                  | none => simp [h8] at hdec
                  | some lemmas =>
                    simp only [h8] at hdec
                    cases h9 : decodeU32Array? bs hdr.layout.dtOff hdr.nDt.toNat with
                    | none => simp [h9] at hdec
                    | some dtRaw =>
                      simp only [h9] at hdec
                      cases h10 : decodeDtTable? dtRaw with
                      | none => simp [h10] at hdec
                      | some dts =>
                        simp only [h10, Option.some.injEq] at hdec
                        subst hdec; exact h10

/-! ## 2. Semantic Transfer from `Prob.UnsatDt` to `SundanceUnsat` on Encoded Goals -/

/-- Node-level structural invariant for every node emitted by `encode g`. -/
@[expose] def TacticNodeOk (r : NodeRec) : Prop :=
  r.ar ≠ .pooled ∧
  (r.ar = .symApp → NodeOp.ofUInt16? r.op = some .symApp ∧ 2 ≤ r.a1.toNat) ∧
  (r.ar = .inline2 →
    NodeOp.ofUInt16? r.op ≠ some .dtTester ∧
    ∀ op, NodeOp.ofUInt16? r.op = some op → isIndexedInline2Op op = false) ∧
  (r.ar = .inline1 →
    NodeOp.ofUInt16? r.op = some .not ∨ NodeOp.ofUInt16? r.op = some .intNegOp) ∧
  (r.ar = .inline2 →
    NodeOp.ofUInt16? r.op = some .and ∨ NodeOp.ofUInt16? r.op = some .or ∨
    NodeOp.ofUInt16? r.op = some .implies ∨ NodeOp.ofUInt16? r.op = some .eq ∨
    NodeOp.ofUInt16? r.op = some .intAdd ∨ NodeOp.ofUInt16? r.op = some .intSub ∨
    NodeOp.ofUInt16? r.op = some .intMul ∨ NodeOp.ofUInt16? r.op = some .intLe ∨
    NodeOp.ofUInt16? r.op = some .intLt) ∧
  (r.ar = .literal →
    NodeOp.ofUInt16? r.op = some .intPos ∨ NodeOp.ofUInt16? r.op = some .intNeg)

/-- Structural invariants satisfied by every `SundanceProb` produced by `encode g`. -/
structure TacticProbWf (nU : Nat) (p : SundanceProb) : Prop where
  hnU : nU < sizeBound
  sorts : p.sorts = mkSorts nU
  symsFun : ∀ sr ∈ p.syms.toList, sr.kind = .funSym
  nodesOk : ∀ r ∈ p.nodes.toList, TacticNodeOk r

private def EncStateWf (st : EncState) : Prop :=
  (∀ e ∈ st.symsR, e.symRec.kind = .funSym) ∧
  (∀ r ∈ st.nodesR, TacticNodeOk r)

private theorem tacticNodeOk_inline0 (op : NodeOp) (s : Srt) :
    TacticNodeOk (mkNodeRec op .inline0 0 0 s) := by
  simp [TacticNodeOk, mkNodeRec]

private theorem tacticNodeOk_symRef (a0 : Nat) (s : Srt) :
    TacticNodeOk (mkNodeRec .symRef .symRef a0 0 s) := by
  simp [TacticNodeOk, mkNodeRec]

private theorem tacticNodeOk_symApp (a0 n : Nat) (hn : 2 ≤ n) (h32 : n < 2 ^ 32) (s : Srt) :
    TacticNodeOk (mkNodeRec .symApp .symApp a0 n s) := by
  refine ⟨by simp [mkNodeRec], ?_, by simp [mkNodeRec], by simp [mkNodeRec],
    by simp [mkNodeRec], by simp [mkNodeRec]⟩
  intro _
  simp only [mkNodeRec, NodeOp.ofUInt16?_toUInt16, UInt32.toNat_ofNat_of_lt' h32]
  exact ⟨trivial, hn⟩

private theorem tacticNodeOk_lit (b : Bool) (a0 a1 : Nat) :
    TacticNodeOk (mkNodeRec (if b then .intNeg else .intPos) .literal a0 a1 .int) := by
  cases b <;> simp [TacticNodeOk, mkNodeRec, NodeOp.ofUInt16?_toUInt16]

private theorem tacticNodeOk_inline1 (op : NodeOp)
    (hop : op = .not ∨ op = .intNegOp) (a0 : Nat) (s : Srt) :
    TacticNodeOk (mkNodeRec op .inline1 a0 0 s) := by
  rcases hop with rfl | rfl <;> simp [TacticNodeOk, mkNodeRec, NodeOp.ofUInt16?_toUInt16]

private theorem tacticNodeOk_inline2 (op : NodeOp)
    (hop : op = .and ∨ op = .or ∨ op = .implies ∨ op = .eq ∨
      op = .intAdd ∨ op = .intSub ∨ op = .intMul ∨ op = .intLe ∨ op = .intLt)
    (a0 a1 : Nat) (s : Srt) :
    TacticNodeOk (mkNodeRec op .inline2 a0 a1 s) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [TacticNodeOk, mkNodeRec, NodeOp.ofUInt16?_toUInt16, isIndexedInline2Op]

private theorem encState_push_wf {st st' : EncState} {r : NodeRec}
    (h : st.push r = some st') (hwf : EncStateWf st) (hr : TacticNodeOk r) :
    EncStateWf st' := by
  cases st; simp only [EncState.push, withNat_eq] at h
  split at h
  · cases h
    refine ⟨hwf.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact hwf.2 x hx
  · cases h

private theorem encState_addSym_wf {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (hwf : EncStateWf st) (h : st.addSym src sig = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.addSym, withNat_eq] at h
  split at h
  · cases h
    refine ⟨fun e he => ?_, hwf.2⟩
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact hwf.1 e he
  · cases h

private theorem encState_pushLit_wf {st st' : EncState} {z : Int}
    (hwf : EncStateWf st) (h : st.pushLit z = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.pushLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · exact encState_push_wf h hwf (by simpa using tacticNodeOk_lit (decide (z < 0)) _ _)
    · cases h
  · cases h

private theorem encState_pushApp_wf {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (hwf : EncStateWf st) (hne : 1 ≤ ids.length) (h : st.pushApp m ids s = some st') :
    EncStateWf st' := by
  cases st; simp only [EncState.pushApp, withNat_eq] at h
  split at h
  · rename_i hlt
    have h32 : ids.length + 1 < 2 ^ 32 := by unfold sizeBound at hlt; omega
    exact encState_push_wf h hwf (tacticNodeOk_symApp _ (ids.length + 1) (by omega) h32 s)
  · cases h

private theorem encState_addFuns_wf :
    ∀ {funs : List FnSig} {st st' : EncState} {f : Nat},
      EncStateWf st → st.addFuns f funs = some st' → EncStateWf st'
  | [], _, _, _, hwf, h => by cases h; exact hwf
  | _ :: _, _, _, _, hwf, h => by
    simp only [EncState.addFuns] at h
    split at h
    · exact encState_addFuns_wf (encState_addSym_wf hwf (by assumption)) h
    · cases h

private theorem encState_addLits_wf :
    ∀ {zs : List Int} {st st' : EncState},
      EncStateWf st → st.addLits zs = some st' → EncStateWf st'
  | [], _, _, hwf, h => by cases h; exact hwf
  | _ :: _, _, _, hwf, h => by
    simp only [EncState.addLits] at h
    split at h
    · exact encState_addLits_wf (encState_pushLit_wf hwf (by assumption)) h
    · cases h

private theorem encNode_wf {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (hwf : EncStateWf st) (h : encNode g L st k nd = some st') :
    EncStateWf st' := by
  cases nd with
  | atom s =>
    simp only [encNode] at h
    split at h
    · split at h
      · exact encState_push_wf h (encState_addSym_wf hwf (by assumption))
          (tacticNodeOk_symRef _ s)
      · cases h
    · cases h
  | app f args =>
    simp only [encNode] at h
    split at h
    · split at h
      · cases args with
        | nil => exact encState_push_wf h hwf (tacticNodeOk_symRef _ _)
        | cons _ _ => exact encState_pushApp_wf hwf (by simp) h
      · cases h
    · cases h
  | tt => cases h
  | ff => cases h
  | not a =>
    simp only [encNode, EncState.push1] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_inline1 .not (.inl rfl) _ _)
    · cases h
  | and a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_inline2 .and (.inl rfl) _ _ _)
    · cases h
  | or a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_inline2 .or (.inr (.inl rfl)) _ _ _)
    · cases h
  | imp a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .implies (.inr (.inr (.inl rfl))) _ _ _)
    · cases h
  | iff a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .eq (.inr (.inr (.inr (.inl rfl)))) _ _ _)
    · cases h
  | eq s a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .eq (.inr (.inr (.inr (.inl rfl)))) _ _ _)
    · cases h
  | intLit z =>
    simp only [encNode] at h
    split at h
    · exact encState_pushLit_wf hwf h
    · cases h
  | add a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .intAdd (.inr (.inr (.inr (.inr (.inl rfl))))) _ _ _)
    · cases h
  | sub a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .intSub (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) _ _ _)
    · cases h
  | neg a =>
    simp only [encNode, EncState.push1] at h
    split at h
    · exact encState_push_wf h hwf (tacticNodeOk_inline1 .intNegOp (.inr rfl) _ _)
    · cases h
  | mulLit z a =>
    simp only [encNode] at h
    split at h
    · split at h
      · simp only [withNat_eq, EncState.push2] at h
        exact encState_push_wf h hwf
          (tacticNodeOk_inline2 .intMul
            (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _ _ _)
      · cases h
    · cases h
  | le a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .intLe
          (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _ _ _)
    · cases h
  | lt a b =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_push_wf h hwf
        (tacticNodeOk_inline2 .intLt
          (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) _ _ _)
    · cases h

private theorem encNodes_wf :
    ∀ {g : Goal} {L k n : Nat} {ns : List Node} {st st' : EncState},
      EncStateWf st → encNodes g L st k ns = some (st', n) → EncStateWf st'
  | _, _, _, _, [], _, _, hwf, h => by cases h; exact hwf
  | _, _, _, _, _ :: _, _, _, hwf, h => by
    simp only [encNodes] at h
    split at h
    · exact encNodes_wf (encNode_wf hwf (by assumption)) h
    · cases h

private theorem encState_nU_preserve_push {st st' : EncState} {r : NodeRec}
    (h : st.push r = some st') : st'.nU = st.nU := by
  cases st; simp only [EncState.push, withNat_eq] at h
  split at h <;> cases h; rfl

private theorem encState_nU_preserve_addSym {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (h : st.addSym src sig = some st') : st'.nU = st.nU := by
  cases st; simp only [EncState.addSym, withNat_eq] at h
  split at h <;> cases h; rfl

private theorem encState_nU_preserve_pushLit {st st' : EncState} {z : Int}
    (h : st.pushLit z = some st') : st'.nU = st.nU := by
  cases st; simp only [EncState.pushLit] at h
  split at h
  · simp only [withNat_eq] at h
    split at h
    · simpa using encState_nU_preserve_push h
    · cases h
  · cases h

private theorem encState_nU_preserve_pushApp {st st' : EncState} {m : Nat} {ids : List Nat}
    {s : Srt} (h : st.pushApp m ids s = some st') : st'.nU = st.nU := by
  cases st; simp only [EncState.pushApp, withNat_eq] at h
  split at h
  · simpa using encState_nU_preserve_push h
  · cases h

private theorem encState_nU_preserve_addFuns :
    ∀ {funs : List FnSig} {st st' : EncState} {f : Nat},
      st.addFuns f funs = some st' → st'.nU = st.nU
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, h => by
    simp only [EncState.addFuns] at h
    split at h
    · exact (encState_nU_preserve_addFuns h).trans (encState_nU_preserve_addSym (by assumption))
    · cases h

private theorem encState_nU_preserve_addLits :
    ∀ {zs : List Int} {st st' : EncState}, st.addLits zs = some st' → st'.nU = st.nU
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by
    simp only [EncState.addLits] at h
    split at h
    · exact (encState_nU_preserve_addLits h).trans (encState_nU_preserve_pushLit (by assumption))
    · cases h

private theorem encNode_nU {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (h : encNode g L st k nd = some st') : st'.nU = st.nU := by
  cases nd with
  | atom s =>
    simp only [encNode] at h
    split at h
    · split at h
      · exact (encState_nU_preserve_push h).trans (encState_nU_preserve_addSym (by assumption))
      · cases h
    · cases h
  | app f args =>
    simp only [encNode] at h
    split at h
    · split at h
      · cases args with
        | nil => exact encState_nU_preserve_push h
        | cons _ _ => exact encState_nU_preserve_pushApp h
      · cases h
    · cases h
  | tt | ff => cases h
  | not _ | neg _ =>
    simp only [encNode, EncState.push1] at h
    split at h
    · exact encState_nU_preserve_push h
    · cases h
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ =>
    simp only [encNode, EncState.push2] at h
    split at h
    · exact encState_nU_preserve_push h
    · cases h
  | intLit _ =>
    simp only [encNode] at h
    split at h
    · exact encState_nU_preserve_pushLit h
    · cases h
  | mulLit _ _ =>
    simp only [encNode] at h
    split at h
    · split at h
      · simp only [withNat_eq, EncState.push2] at h
        simpa using encState_nU_preserve_push h
      · cases h
    · cases h

private theorem encNodes_nU :
    ∀ {g : Goal} {L k n : Nat} {ns : List Node} {st st' : EncState},
      encNodes g L st k ns = some (st', n) → st'.nU = st.nU
  | _, _, _, _, [], _, _, h => by cases h; rfl
  | _, _, _, _, _ :: _, _, _, h => by
    simp only [encNodes] at h
    split at h
    · exact (encNodes_nU h).trans (encNode_nU (by assumption))
    · cases h

/-- Every problem returned by `encode g` satisfies `TacticProbWf g.nU`. -/
theorem encode_tacticWf {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    TacticProbWf g.nU p := by
  unfold encode at h
  split at h
  · rename_i rest _
    split at h
    · rename_i st0 hstart
      dsimp only at h
      split at h
      · rename_i F n hF
        split at h
        · rename_i hok
          cases h
          simp only [Goal.finalOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          have hinitWf : EncStateWf ⟨[], 0, initNodes.reverse, 2, [], 0, [], 0,
              g.nU, mulLits rest, 2⟩ := by
            refine ⟨by simp, fun r hr => ?_⟩
            simp only [initNodes, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.mem_append, List.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact tacticNodeOk_inline0 .boolFalse .bool
            · exact tacticNodeOk_inline0 .boolTrue .bool
          have hst0Wf : EncStateWf st0 := by
            unfold EncState.start at hstart
            split at hstart
            · rename_i st1 h1
              exact encState_addLits_wf (encState_addFuns_wf hinitWf h1) hstart
            · cases hstart
          have hst0nU : st0.nU = g.nU := by
            unfold EncState.start at hstart
            split at hstart
            · rename_i st1 h1
              exact (encState_nU_preserve_addLits hstart).trans (encState_nU_preserve_addFuns h1)
            · cases hstart
          have hFWf := encNodes_wf hst0Wf hF
          have hFnU : F.nU = g.nU := (encNodes_nU hF).trans hst0nU
          refine ⟨hok.2, by simp [mkSundanceProb, hFnU], ?_, ?_⟩
          · intro sr hsr
            simp only [mkSundanceProb, List.toList_toArray, List.mem_map, List.mem_reverse] at hsr
            obtain ⟨e, he, rfl⟩ := hsr
            exact hFWf.1 e he
          · intro r hr
            simp only [mkSundanceProb, EncState.nodes, List.toList_toArray, List.mem_reverse] at hr
            exact hFWf.2 r hr
        · cases h
      · cases h
    · cases h
  · cases h

/-! ### Sort-table & signature agreement (`q.toProb.sigExt = probToSig p`) -/

private theorem resolveSortsTotalMode_usorts (nU : Nat) (hnU : nU < sizeBound) :
    ∀ (k : Nat), k ≤ nU →
      resolveSortsTotalMode .fullDtQuant
        ((List.range k).map fun j =>
          (⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ : SortRec))
        #[.bool, .int, .real] =
      #[.bool, .int, .real] ++ ((List.range k).map SmtSort.usort).toArray := by
  intro k hk
  induction k with
  | zero => simp [resolveSortsTotalMode]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hstep : ∀ (xs : List SortRec) (r : SortRec) (acc : Array SmtSort),
        resolveSortsTotalMode .fullDtQuant (xs ++ [r]) acc =
          let acc' := resolveSortsTotalMode .fullDtQuant xs acc
          acc'.push ((resolveSortRecMode? .fullDtQuant acc' r).getD .bool) := by
      intro xs
      induction xs with
      | nil => intro r acc; rfl
      | cons x xs ihxs => intro r acc; simp [resolveSortsTotalMode, ihxs]
    rw [hstep, ih (by omega)]
    have hsz : (#[SmtSort.bool, .int, .real] ++
        ((List.range k).map SmtSort.usort).toArray).size = k + 3 := by
      simp only [Array.size_append, List.size_toArray, List.length_map, List.length_range]
      show 3 + k = k + 3; omega
    have h32k : k + 3 < 2 ^ 32 := by unfold sizeBound at hnU; omega
    have h32k0 : k < 2 ^ 32 := by omega
    have hrec : resolveSortRecMode? .fullDtQuant
        (#[SmtSort.bool, .int, .real] ++ ((List.range k).map SmtSort.usort).toArray)
        ⟨UInt32.ofNat (k + 3), .usort, UInt32.ofNat k, 0⟩ = some (.usort k) := by
      simp only [resolveSortRecMode?, resolveSortRec?, hsz,
        UInt32.toNat_ofNat_of_lt' h32k, UInt32.toNat_ofNat_of_lt' h32k0,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    dsimp only
    rw [hrec]
    apply Array.toList_inj.mp
    simp

private theorem resolvedSortsExt_mkSorts {nU : Nat} (hnU : nU < sizeBound) :
    resolveSortsTotalMode .fullDtQuant (mkSorts nU).toList #[] =
      #[.bool, .int, .real] ++ ((List.range nU).map SmtSort.usort).toArray := by
  have hlist : (mkSorts nU).toList =
      ⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
      (List.range nU).map fun j =>
        (⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ : SortRec) := by
    simp [mkSorts]
  rw [hlist]
  exact resolveSortsTotalMode_usorts nU hnU nU (Nat.le_refl _)

private theorem resolvedSortsExt_mkSorts_getElem? {nU : Nat} (hnU : nU < sizeBound) (sid : Nat) :
    (resolveSortsTotalMode .fullDtQuant (mkSorts nU).toList #[])[sid]? =
      resolveSort (mkSorts nU) sid := by
  rw [resolvedSortsExt_mkSorts hnU]
  match sid with
  | 0 => simp [resolveSort, mkSorts]
  | 1 => simp [resolveSort, mkSorts]
  | 2 => simp [resolveSort, mkSorts]
  | j + 3 =>
    by_cases hj : j < nU
    · have h32 : j < 2 ^ 32 := by unfold sizeBound at hnU; omega
      have h1 : (#[SmtSort.bool, .int, .real] ++
          ((List.range nU).map SmtSort.usort).toArray)[j + 3]? = some (.usort j) := by
        rw [Array.getElem?_append_right (by simp)]
        simp [List.getElem?_range hj]
      have h2 : (mkSorts nU)[j + 3]? =
          some ⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ := by
        simp [mkSorts, List.getElem?_range hj]
      rw [h1]; unfold resolveSort; simp [h2, UInt32.toNat_ofNat_of_lt' h32]
    · have h1 : (#[SmtSort.bool, .int, .real] ++
          ((List.range nU).map SmtSort.usort).toArray)[j + 3]? = none :=
        Array.getElem?_eq_none (by simp; omega)
      have h2 : (mkSorts nU)[j + 3]? = none := Array.getElem?_eq_none (by simp [mkSorts]; omega)
      rw [h1]; unfold resolveSort; simp [h2]

private theorem maxUsortBound_mkSorts {nU : Nat} (hnU : nU < sizeBound) :
    maxUsortBound (resolveSortsTotalMode .fullDtQuant (mkSorts nU).toList #[]).toList = nU := by
  rw [resolvedSortsExt_mkSorts hnU]
  have hfold : ∀ k, ((List.range k).map SmtSort.usort).foldl
      (fun acc s => max acc (sortUsortBound s)) 0 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih]
      simp [sortUsortBound]
  simpa [maxUsortBound, sortUsortBound] using hfold nU

private theorem countSortKindMax_usort_mkSorts {nU : Nat} (hnU : nU < sizeBound) :
    countSortKindMax (mkSorts nU) .usort = nU := by
  have hfold : ∀ k (hk : k ≤ nU),
      ((List.range k).map fun j =>
        (⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ : SortRec)).foldl
        (fun acc r => if r.kind == .usort then Nat.max acc (r.a.toNat + 1) else acc) 0 = k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h32 : k < 2 ^ 32 := by unfold sizeBound at hnU; omega
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih (by omega)]
      have heqU : (SortKind.usort == SortKind.usort) = true := rfl
      simp only [List.foldl_cons, List.foldl_nil, heqU, ↓reduceIte,
        UInt32.toNat_ofNat_of_lt' h32, Nat.max_def]
      split <;> omega
  have hlist : (mkSorts nU).toList =
      ⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
      (List.range nU).map fun j =>
        (⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ : SortRec) := by
    simp [mkSorts]
  rw [countSortKindMax, ← Array.foldl_toList, hlist]
  exact hfold nU (Nat.le_refl _)

private theorem maxDtBound_mkSorts {nU : Nat} (hnU : nU < sizeBound) :
    maxDtBound (resolveSortsTotalMode .fullDtQuant (mkSorts nU).toList #[]).toList = 0 := by
  rw [resolvedSortsExt_mkSorts hnU]
  have hfold : ∀ k, ((List.range k).map SmtSort.usort).foldl
      (fun acc s => max acc (sortDtBound s)) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih]
      simp [sortDtBound]
  simpa [maxDtBound, sortDtBound] using hfold nU

private theorem countSortKindMax_dt_mkSorts {nU : Nat} :
    countSortKindMax (mkSorts nU) .dt = 0 := by
  have hfold : ∀ k,
      ((List.range k).map fun j =>
        (⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ : SortRec)).foldl
        (fun acc r => if r.kind == .dt then Nat.max acc (r.a.toNat + 1) else acc) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih]
      rfl
  have hlist : (mkSorts nU).toList =
      ⟨0, .bool, 0, 0⟩ :: ⟨1, .int, 0, 0⟩ :: ⟨2, .real, 0, 0⟩ ::
      (List.range nU).map fun j =>
        (⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ : SortRec) := by
    simp [mkSorts]
  rw [countSortKindMax, ← Array.foldl_toList, hlist]
  exact hfold nU

private theorem resolveSortList_isSome {nU : Nat} (hnU : nU < sizeBound)
    {pool : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      (∀ j < k, ((pool[off + j]?).getD 0).toNat < nU + 3) →
      ∃ rs, resolveSortList (mkSorts nU) pool off k = some rs
  | _, 0, _, _ => ⟨[], rfl⟩
  | off, k + 1, hle, hlt => by
    have h0 : off < pool.size := by omega
    have hsid : pool[off].toNat < nU + 3 := by
      have := hlt 0 (by omega); simpa [h0] using this
    have hres : ∃ s, resolveSort (mkSorts nU) pool[off].toNat = some s := by
      rw [← resolvedSortsExt_mkSorts_getElem? hnU, resolvedSortsExt_mkSorts hnU]
      exact ⟨_, Array.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨s, hs⟩ := hres
    obtain ⟨rs, hrs⟩ := resolveSortList_isSome hnU (pool := pool) (off := off + 1) (k := k)
      (by omega) (fun j hj => by
        have := hlt (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    exact ⟨s :: rs, by simp [resolveSortList, h0, hs, hrs]⟩

private theorem resolveSortList_eq_map_range {nU : Nat} (hnU : nU < sizeBound)
    {pool : Array UInt32} :
    ∀ {off k : Nat}, off + k ≤ pool.size →
      (∀ j < k, ((pool[off + j]?).getD 0).toNat < nU + 3) →
      (resolveSortList (mkSorts nU) pool off k).getD [] =
        let rs := resolveSortsTotalMode .fullDtQuant (mkSorts nU).toList #[]
        (List.range k).map fun j => (rs[((pool[off + j]?).getD 0).toNat]?).getD .bool := by
  intro off k
  induction k generalizing off with
  | zero => intro _ _; simp [resolveSortList]
  | succ k ih =>
    intro hle hlt
    have h0 : off < pool.size := by omega
    have hsid : pool[off].toNat < nU + 3 := by
      have := hlt 0 (by omega)
      simpa [h0] using this
    have hres : ∃ s, resolveSort (mkSorts nU) pool[off].toNat = some s := by
      rw [← resolvedSortsExt_mkSorts_getElem? hnU, resolvedSortsExt_mkSorts hnU]
      have hsz : pool[off].toNat <
          (#[SmtSort.bool, .int, .real] ++ ((List.range nU).map SmtSort.usort).toArray).size := by
        simp; omega
      exact ⟨_, Array.getElem?_eq_getElem hsz⟩
    obtain ⟨s, hs⟩ := hres
    have hltRest : ∀ j < k, ((pool[off + 1 + j]?).getD 0).toNat < nU + 3 := fun j hj => by
      have := hlt (j + 1) (by omega)
      rwa [show off + (j + 1) = off + 1 + j by omega] at this
    have hih := ih (off := off + 1) (by omega) hltRest
    obtain ⟨rs, hrs⟩ := resolveSortList_isSome hnU (off := off + 1) (k := k) (by omega) hltRest
    rw [hrs] at hih
    simp only [Option.getD_some] at hih
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    dsimp only at hih ⊢
    rw [hrange, List.map_cons, List.map_map]
    simp only [resolveSortList, Array.getElem?_eq_getElem h0, hs, hrs, bind, Option.bind,
      Option.getD_some, Nat.add_zero, resolvedSortsExt_mkSorts_getElem? hnU]
    congr 1
    rw [hih]
    apply List.map_congr_left
    intro j _
    rw [resolvedSortsExt_mkSorts_getElem? hnU, show off + 1 + j = off + (j + 1) by omega]
    rfl

/-! ### Helper: `encode g = some p` has all symbol arg sort ids `< g.nU + 3` -/

private def PoolSymInv (st : EncState) : Prop :=
  st.nPool = st.pool.size ∧
  ∀ e ∈ st.symsR,
    e.symRec.argPoolOff.toNat + e.symRec.arity.toNat ≤ st.pool.size ∧
    ∀ j < e.symRec.arity.toNat,
      ((st.pool[e.symRec.argPoolOff.toNat + j]?).getD 0).toNat < st.nU + 3

private theorem poolSymInv_mono {st st' : EncState} (hp : PoolSymInv st)
    (hsrEq : st.symsR = st'.symsR) (hnEq : st.nU = st'.nU)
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
  rw [hget, ← hnEq]
  exact hj j' hj'

private theorem poolSymInv_push {st st' : EncState} {r : NodeRec}
    (hpu : st.push r = some st') (hp : PoolSymInv st) : PoolSymInv st' := by
  cases st; simp only [EncState.push, withNat_eq] at hpu
  split at hpu <;> cases hpu
  exact hp

private theorem poolSymInv_pushLit {st st' : EncState} {z : Int}
    (hp : PoolSymInv st) (hpl : st.pushLit z = some st') : PoolSymInv st' := by
  cases st; simp only [EncState.pushLit] at hpl
  split at hpl
  · simp only [withNat_eq] at hpl
    split at hpl
    · exact poolSymInv_push hpl hp
    · cases hpl
  · cases hpl

private theorem poolSymInv_pushApp {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (hp : PoolSymInv st) (hpa : st.pushApp m ids s = some st') : PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU mls mi =>
  simp only [EncState.pushApp, withNat_eq] at hpa
  split at hpa
  · let po' := ids.foldl (fun po i => UInt32.ofNat i :: po) (UInt32.ofNat m :: po)
    have hrev : po'.reverse = po.reverse ++ UInt32.ofNat m :: ids.map UInt32.ofNat := by
      dsimp only [po']; rw [foldl_cons_reverse]; simp
    have hpfx : (EncState.mk sy nsy ns nn po np li nl nU mls mi).pool.toList <+:
        (EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU mls mi).pool.toList := by
      simp only [EncState.pool, List.toList_toArray, hrev]
      exact List.prefix_append _ _
    have hnp' : np + (ids.length + 1) =
        (EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU mls mi).pool.size := by
      have hnp0 := hp.1
      simp only [EncState.pool, List.size_toArray] at hnp0 ⊢
      rw [hrev, List.length_append, List.length_cons, List.length_map, ← hnp0]
    have hst' := poolSymInv_mono
      (st' := EncState.mk sy nsy ns nn po' (np + (ids.length + 1)) li nl nU mls mi)
      hp rfl rfl hpfx hnp'
    exact poolSymInv_push hpa hst'
  · cases hpa

private theorem poolSymInv_addSym {st st' : EncState} {src : SymSrc} {sig : FnSig}
    (hp : PoolSymInv st) (hneed : sig.need ≤ st.nU) (hnUb : st.nU < sizeBound)
    (ha : st.addSym src sig = some st') : PoolSymInv st' := by
  cases st with | mk sy nsy ns nn po np li nl nU mls mi =>
  simp only [EncState.addSym, withNat_eq] at ha
  split at ha
  · rename_i hlt
    cases ha
    have hnp0 := hp.1
    simp only [EncState.pool, List.size_toArray, List.length_reverse] at hnp0
    let po' := sig.args.foldl (fun po s => UInt32.ofNat s.sid :: po) po
    have hrev : po'.reverse = po.reverse ++ sig.args.map (fun s => UInt32.ofNat s.sid) :=
      foldl_cons_reverse _ _ _
    have hsz' : po'.reverse.toArray.size = np + sig.args.length := by
      simp [hrev, hnp0]
    refine ⟨by simpa [EncState.pool, po'] using hsz'.symm, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · have h32np : np < 2 ^ 32 := by unfold sizeBound at hlt; omega
      have h32ar : sig.args.length < 2 ^ 32 := by unfold sizeBound at hlt; omega
      simp only [UInt32.toNat_ofNat_of_lt' h32np, UInt32.toNat_ofNat_of_lt' h32ar, EncState.pool]
      refine ⟨?_, fun j hj => ?_⟩
      · change np + sig.args.length ≤ po'.reverse.toArray.size
        rw [hsz']; exact Nat.le_refl _
      · have hget : po'.reverse.toArray[np + j]? = some (UInt32.ofNat (sig.args[j]'hj).sid) := by
          rw [← Array.getElem?_toList, List.toList_toArray, hrev,
            List.getElem?_append_right
              (by rw [List.length_reverse, hnp0]; exact Nat.le_add_right _ _)]
          rw [List.length_reverse, hnp0, Nat.add_sub_cancel_left]
          simp [hj]
        change ((po'.reverse.toArray[np + j]?).getD 0).toNat < nU + 3
        rw [hget]
        have hsNeed : (sig.args[j]'hj).need ≤ nU :=
          Nat.le_trans (sig.need_arg (List.getElem_mem hj)) hneed
        have hsid32 : (sig.args[j]'hj).sid < 2 ^ 32 := Srt.sid_lt hsNeed hnUb
        rw [Option.getD_some, UInt32.toNat_ofNat_of_lt' hsid32]
        cases hsj : sig.args[j]'hj <;> rw [hsj] at hsNeed <;>
          simp [Srt.sid, Srt.need] at hsNeed ⊢ <;> omega
    · obtain ⟨hb, hj⟩ := hp.2 e he
      refine ⟨?_, fun j hj' => ?_⟩
      · simp only [EncState.pool] at hb ⊢
        change e.symRec.argPoolOff.toNat + e.symRec.arity.toNat ≤ po'.reverse.toArray.size
        rw [hsz']
        simp only [List.size_toArray, List.length_reverse] at hb; omega
      · have hlt' : e.symRec.argPoolOff.toNat + j < po.reverse.length := by
          simp only [EncState.pool, List.size_toArray] at hb; omega
        have hget : po'.reverse.toArray[e.symRec.argPoolOff.toNat + j]? =
            po.reverse.toArray[e.symRec.argPoolOff.toNat + j]? := by
          rw [← Array.getElem?_toList, ← Array.getElem?_toList, List.toList_toArray,
            List.toList_toArray, hrev, List.getElem?_append_left hlt']
        change ((po'.reverse.toArray[e.symRec.argPoolOff.toNat + j]?).getD 0).toNat < nU + 3
        rw [hget]
        exact hj j hj'
  · cases ha

private theorem poolSymInv_addFuns :
    ∀ {fs : List FnSig} {st st' : EncState} {f : Nat},
      PoolSymInv st → (∀ sig ∈ fs, sig.need ≤ st.nU) → st.nU < sizeBound →
      st.addFuns f fs = some st' → PoolSymInv st'
  | [], _, _, _, hp, _, _, ha => by cases ha; exact hp
  | sig :: _, _, _, _, hp, hall, hnUb, ha => by
    simp only [EncState.addFuns] at ha
    split at ha
    · rename_i st1 h1
      have hn1 := encState_nU_preserve_addSym h1
      exact poolSymInv_addFuns (poolSymInv_addSym hp (hall sig List.mem_cons_self) hnUb h1)
        (fun s hs => hn1 ▸ hall s (List.mem_cons_of_mem _ hs)) (hn1 ▸ hnUb) ha
    · cases ha

private theorem poolSymInv_addLits :
    ∀ {zs : List Int} {st st' : EncState},
      PoolSymInv st → st.addLits zs = some st' → PoolSymInv st'
  | [], _, _, hp, ha => by cases ha; exact hp
  | _ :: _, _, _, hp, ha => by
    simp only [EncState.addLits] at ha
    split at ha
    · rename_i st1 h1
      exact poolSymInv_addLits (poolSymInv_pushLit hp h1) ha
    · cases ha

private theorem poolSymInv_encNode {g : Goal} {L k : Nat} {st st' : EncState} {nd : Node}
    (hp : PoolSymInv st) (hnEq : st.nU = g.nU) (hnUb : g.nU < sizeBound)
    (he : encNode g L st k nd = some st') : PoolSymInv st' := by
  cases nd with
  | atom s =>
    simp only [encNode] at he
    split at he
    · rename_i hsEq
      split at he
      · rename_i st1 h1
        have hsNeed : s.need ≤ st.nU := by rw [hnEq, ← hsEq]; exact g.need_srt k
        exact poolSymInv_push he
          (poolSymInv_addSym hp (sig := ⟨[], s⟩) (by simpa [FnSig.need] using hsNeed)
            (hnEq ▸ hnUb) h1)
      · cases he
    · cases he
  | app f args =>
    simp only [encNode] at he
    split at he
    · split at he
      · cases args with
        | nil => exact poolSymInv_push he hp
        | cons _ _ => exact poolSymInv_pushApp hp he
      · cases he
    · cases he
  | tt | ff => cases he
  | not _ | neg _ =>
    simp only [encNode, EncState.push1] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | and _ _ | or _ _ | imp _ _ | iff _ _ | eq _ _ _
  | add _ _ | sub _ _ | le _ _ | lt _ _ =>
    simp only [encNode, EncState.push2] at he
    split at he
    · exact poolSymInv_push he hp
    · cases he
  | intLit _ =>
    simp only [encNode] at he
    split at he
    · exact poolSymInv_pushLit hp he
    · cases he
  | mulLit _ _ =>
    simp only [encNode] at he
    split at he
    · split at he
      · simp only [withNat_eq, EncState.push2] at he
        exact poolSymInv_push he hp
      · cases he
    · cases he

private theorem poolSymInv_encNodes {g : Goal} :
    ∀ {L k n' : Nat} {ns : List Node} {st st' : EncState},
      PoolSymInv st → st.nU = g.nU → g.nU < sizeBound →
      encNodes g L st k ns = some (st', n') → PoolSymInv st'
  | _, _, _, [], _, _, hp, _, _, he => by cases he; exact hp
  | _, _, _, _ :: _, _, _, hp, hnEq, hnUb, he => by
    simp only [encNodes] at he
    split at he
    · rename_i st1 h1
      exact poolSymInv_encNodes (poolSymInv_encNode hp hnEq hnUb h1)
        ((encNode_nU h1).trans hnEq) hnUb he
    · cases he

private theorem encode_syms_argSorts_lt {g : Goal} {p : SundanceProb} (h : encode g = some p) :
    ∀ sr ∈ p.syms.toList, ∀ j < sr.arity.toNat,
      ((p.pool[sr.argPoolOff.toNat + j]?).getD 0).toNat < g.nU + 3 := by
  unfold encode at h
  split at h
  · rename_i rest _
    split at h
    · rename_i st0 hstart
      dsimp only at h
      split at h
      · rename_i F n hF
        split at h
        · rename_i hok
          cases h
          simp only [Goal.finalOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          have hst0P : PoolSymInv st0 := by
            unfold EncState.start at hstart
            split at hstart
            · rename_i st1 h1
              exact poolSymInv_addLits
                (poolSymInv_addFuns ⟨rfl, by simp⟩ (fun sig hs => g.need_fun hs) hok.2 h1) hstart
            · cases hstart
          have hst0nU : st0.nU = g.nU := by
            unfold EncState.start at hstart
            split at hstart
            · rename_i st1 h1
              exact (encState_nU_preserve_addLits hstart).trans (encState_nU_preserve_addFuns h1)
            · cases hstart
          have hFP := poolSymInv_encNodes hst0P hst0nU hok.2 hF
          have hFnU : F.nU = g.nU := (encNodes_nU hF).trans hst0nU
          intro sr hsr j hj
          simp only [mkSundanceProb, List.toList_toArray, List.mem_map, List.mem_reverse] at hsr
          obtain ⟨e, he, rfl⟩ := hsr
          simpa [mkSundanceProb, hFnU] using (hFP.2 e he).2 j hj
        · cases h
      · cases h
    · cases h
  · cases h

private theorem sigExt_eq_probToSig {nU : Nat} {p q : SundanceProb}
    (hwf : TacticProbWf nU p) (hf : ProbExtendsFacts p q)
    (hargLt : ∀ sr ∈ p.syms.toList, ∀ j < sr.arity.toNat,
      ((p.pool[sr.argPoolOff.toNat + j]?).getD 0).toNat < nU + 3) :
    q.toProb.sigExt = probToSig p := by
  obtain ⟨xp, hxp⟩ := hf.pool
  have hqs : q.toProb.sorts = mkSorts nU := by
    simp [SundanceProb.toProb, hf.sorts, hwf.sorts]
  have hresEq : q.toProb.resolvedSortsExt =
      resolveSortsTotalMode .fullDtQuant (mkSorts nU).toList #[] := by
    simp [Prob.resolvedSortsExt, hqs]
  unfold Prob.sigExt probToSig dagToSig probToDag
  dsimp only
  rw [hresEq, maxUsortBound_mkSorts hwf.hnU, maxDtBound_mkSorts hwf.hnU,
    hwf.sorts, countSortKindMax_usort_mkSorts hwf.hnU, countSortKindMax_dt_mkSorts]
  congr 1
  simp only [SundanceProb.toProb, hf.syms]
  apply List.map_congr_left
  intro sr hsr
  have hbo := hf.symsOk sr hsr
  unfold Prob.symFunSigExt decodeSymFunSig
  dsimp only
  simp only [Prob.resolvedSortsExt, hf.sorts, hwf.sorts]
  congr 1
  · rw [resolveSortList_eq_map_range hwf.hnU (pool := p.pool) hbo (hargLt sr hsr)]
    dsimp only
    apply List.map_congr_left
    intro j hj
    have hj' : j < sr.arity.toNat := List.mem_range.mp hj
    rw [hxp, Array.getElem?_append_left (by omega)]
  · rw [resolvedSortsExt_mkSorts_getElem? hwf.hnU]

/-! ### Limb, symbol-application, and node evaluation agreement -/

private theorem extractLitLimbs?_decodeLimbsNat (lits : Array UInt64) :
    ∀ (off count : Nat), off + count ≤ lits.size →
      ∃ limbs, extractLitLimbs? lits off count = some limbs ∧
        limbsToNat limbs = decodeLimbsNat lits off count
  | off, 0, _ => ⟨[], rfl, rfl⟩
  | off, count + 1, hle => by
    have hlt : off < lits.size := by omega
    obtain ⟨rest, hrest, hnat⟩ := extractLitLimbs?_decodeLimbsNat lits (off + 1) count (by omega)
    refine ⟨lits[off] :: rest, ?_, ?_⟩
    · simp [extractLitLimbs?, hlt, hrest]
    · simp only [limbsToNat, decodeLimbsNat, Array.getD, hlt, ↓reduceDIte, hnat, Nat.mul_comm]
      rfl

private theorem castDynArgs?_of_buildArgsVal? {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {dvs : List (DynVal M.R M.U M.D)} {args : M.Args dom},
      buildArgsVal? dom (dvs.map Option.some) = some args →
      castDynArgs? dom dvs = some args
  | [], [], _, h => by cases h; rfl
  | σ :: σs, dv :: dvs, _, h => by
    rcases dv with ⟨σ', v⟩
    simp only [List.map_cons, buildArgsVal?, castVal?, bind, Option.bind] at h
    by_cases heq : σ' = σ
    · subst heq
      simp only [↓reduceDIte] at h
      cases hrest : buildArgsVal? σs (dvs.map Option.some) with
      | none => rw [hrest] at h; cases h
      | some rest =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [castDynArgs?, castDynVal?, ↓reduceDIte, bind, Option.bind,
          castDynArgs?_of_buildArgsVal? hrest]
    · simp only [heq, ↓reduceDIte] at h; cases h
  | [], _ :: _, _, h => by simp [buildArgsVal?] at h
  | _ :: _, [], _, h => by simp [buildArgsVal?] at h

private noncomputable def transportModel {s1 s2 : Sig} (h : s1 = s2) (M : Model s1) : Model s2 where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := by cases h; exact M.sym
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

private theorem evalBinaryOp_imp_evalDagPureOp? {sig1 sig2 : Sig} (d : DagView)
    (M1 : Model sig1) (M2 : Model sig2)
    (hR : M1.R = M2.R) (hU : M1.U = M2.U) (hD : M1.D = M2.D)
    (op : NodeOp) (declSort : SmtSort) (c0 c1 : Nat)
    (v0 v1 dv : DynVal M1.R M1.U M1.D)
    (hop : op = .and ∨ op = .or ∨ op = .implies ∨ op = .eq ∨
      op = .intAdd ∨ op = .intSub ∨ op = .intMul ∨ op = .intLe ∨ op = .intLt)
    (hev : evalBinaryOp M1 op v0 v1 = some dv) :
    evalDagPureOp? d M2 op declSort [c0, c1]
      [hR ▸ hU ▸ hD ▸ v0, hR ▸ hU ▸ hD ▸ v1] = some (hR ▸ hU ▸ hD ▸ dv) := by
  cases M1 with | mk R1 rf1 U1 u1 D1 d1 sym1 dz1 mz1 dr1 =>
  cases M2 with | mk R2 rf2 U2 u2 D2 d2 sym2 dz2 mz2 dr2 =>
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩; rcases v1 with ⟨σ1, x1⟩
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · by_cases hσEq : σ0 = σ1
    · subst hσEq
      rw [evalBinaryOp_eq] at hev
      injection hev with hev; rw [← hev]
      unfold evalDagPureOp? evalTheoryOp? toTheoryModel
      dsimp only [castDynList?, castDynVal?, bind, Option.bind]
      simp only [↓reduceDIte]
    · have hne : evalBinaryOp
          { R := R1, realField := rf1, U := U1, uNonempty := u1, D := D1, dNonempty := d1,
            sym := sym1, divZ := dz1, modZ := mz1, divR := dr1 } .eq ⟨σ0, x0⟩ ⟨σ1, x1⟩ = none := by
        unfold evalBinaryOp; simp only [hσEq, ↓reduceDIte]
      rw [hne] at hev; cases hev
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]

private theorem evalDagNode_imp_evalNodeExt?_aux {nU : Nat} {p q : SundanceProb}
    (hwf : TacticProbWf nU p) (hf : ProbExtendsFacts p q)
    (hSig : q.toProb.sigExt = probToSig p) (M : Model (probToSig p)) :
    let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
    let d : DagView := DagView.ofProb q.toProb
    ∀ i < p.nodes.size, ∀ (dv : DynVal M.R M.U M.D),
      evalDagNode (probToDag p) M (defaultVarEnv M) i = some dv →
      d.evalNodeExt? (d.liftModelExt Mq) i VarEnv.empty = some dv := by
  intro Mq d
  obtain ⟨xn, hxn⟩ := hf.nodes
  obtain ⟨xp, hxp⟩ := hf.pool
  obtain ⟨xl, hxl⟩ := hf.lits
  have hd_nSyms : d.nSyms = p.syms.size := by
    simp [d, DagView.ofProb, DagView.nSyms, SundanceProb.toProb, hf.syms, emptyCert]
  have hd_node : ∀ j < p.nodes.size, d.nodeRec? j = p.nodes[j]? := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.nodeRec?, SundanceProb.toProb, hxn, hlt, ↓reduceDIte,
      Array.getElem?_eq_getElem hj, Array.getElem_append_left hj]
  have hd_sym : ∀ j, d.symRec? j = p.syms[j]? := by
    intro j
    simp only [d, DagView.ofProb, DagView.symRec?, SundanceProb.toProb, hf.syms, emptyCert]
    by_cases hj : j < p.syms.size
    · simp [hj]
    · simp [hj]
  have hd_pool : ∀ j < p.nodes.size, d.poolForNode j = q.pool := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.poolForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hd_lits : ∀ j < p.nodes.size, d.litsForNode j = q.lits := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.litsForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hqFunsLen : q.toProb.sigExt.funs.length = p.syms.size := by
    simp [Prob.sigExt, SundanceProb.toProb, hf.syms]
  have hLiftApply : ∀ (symId : Nat) (hSym : symId < d.nSyms)
      (dvs : List (DynVal M.R M.U M.D)),
      let fIdx : Fin d.sigExt.funs.length :=
        ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩
      let fIdx0 : Fin q.toProb.sigExt.funs.length :=
        ⟨symId, by rw [hqFunsLen, ← hd_nSyms]; exact hSym⟩
      (do
        let argsVal ← castDynArgs? (d.sigExt.funs.get fIdx).args dvs
        some (⟨(d.sigExt.funs.get fIdx).ret,
          (d.liftModelExt Mq).symApply fIdx argsVal⟩ : DynVal M.R M.U M.D)) =
      (do
        let argsVal ← castDynArgs? (q.toProb.sigExt.funs.get fIdx0).args dvs
        some (⟨(q.toProb.sigExt.funs.get fIdx0).ret,
          Mq.symApply fIdx0 argsVal⟩ : DynVal M.R M.U M.D)) := by
    intro symId hSym dvs fIdx fIdx0
    have hlt0 : symId < q.toProb.sigExt.funs.length := fIdx0.2
    have hfunEq : q.toProb.sigExt.funs.get fIdx0 = d.sigExt.funs.get fIdx :=
      (funs_get_eq_of_take d.sigExt_funs_take hlt0).symm
    have hsymEq : (d.liftModelExt Mq).sym fIdx = hfunEq ▸ Mq.sym fIdx0 := by
      simp only [DagView.liftModelExt, Cpc.Wire.liftModel, d, DagView.ofProb, hlt0,
        ↓reduceDIte, fIdx, fIdx0]
    have hHelper : ∀ {fs0 fs1 : FunSig} (hfEq : fs0 = fs1)
        (g0 : FunVal M.R M.U M.D fs0.args fs0.ret)
        (g1 : FunVal M.R M.U M.D fs1.args fs1.ret),
        g1 = hfEq ▸ g0 →
        (do let av ← castDynArgs? fs1.args dvs; some (⟨fs1.ret, FunVal.apply g1 av⟩ :
          DynVal M.R M.U M.D)) =
        (do let av ← castDynArgs? fs0.args dvs; some (⟨fs0.ret, FunVal.apply g0 av⟩ :
          DynVal M.R M.U M.D)) := by
      intro fs0 fs1 hfEq g0 g1 hgEq; subst hfEq; subst hgEq; rfl
    exact hHelper hfunEq (Mq.sym fIdx0) ((d.liftModelExt Mq).sym fIdx) hsymEq
  have hTransApply : ∀ (symId : Nat) (hltQ : symId < q.toProb.sigExt.funs.length)
      (hltP : symId < (probToSig p).funs.length)
      (dvs : List (DynVal M.R M.U M.D)),
      (do
        let argsVal ← castDynArgs? (q.toProb.sigExt.funs.get ⟨symId, hltQ⟩).args dvs
        some (⟨(q.toProb.sigExt.funs.get ⟨symId, hltQ⟩).ret,
          Mq.symApply ⟨symId, hltQ⟩ argsVal⟩ : DynVal M.R M.U M.D)) =
      (do
        let argsVal ← castDynArgs? ((probToSig p).funs.get ⟨symId, hltP⟩).args dvs
        some (⟨((probToSig p).funs.get ⟨symId, hltP⟩).ret,
          M.symApply ⟨symId, hltP⟩ argsVal⟩ : DynVal M.R M.U M.D)) := by
    intro symId hltQ hltP dvs
    have hGen : ∀ (s1 s2 : Sig) (hE : s1 = s2) (M1 : Model s1)
        (h1 : symId < s1.funs.length) (h2 : symId < s2.funs.length)
        (dvs' : List (DynVal M1.R M1.U M1.D)),
        (do
          let av ← castDynArgs? (s2.funs.get ⟨symId, h2⟩).args dvs'
          some (⟨(s2.funs.get ⟨symId, h2⟩).ret,
            (transportModel hE M1).symApply ⟨symId, h2⟩ av⟩ : DynVal M1.R M1.U M1.D)) =
        (do
          let av ← castDynArgs? (s1.funs.get ⟨symId, h1⟩).args dvs'
          some (⟨(s1.funs.get ⟨symId, h1⟩).ret,
            M1.symApply ⟨symId, h1⟩ av⟩ : DynVal M1.R M1.U M1.D)) := by
      intro s1 s2 hE M1 h1 h2 dvs'; subst hE; rfl
    exact hGen (probToSig p) q.toProb.sigExt hSig.symm M hltP hltQ dvs
  have hEvalSym : ∀ (symId : Nat) (dvs : List (DynVal M.R M.U M.D)) (dv : DynVal M.R M.U M.D),
      evalSymApply M symId (dvs.map Option.some) = some dv →
      ∃ hSym : symId < d.nSyms,
        (do
          let argsVal ← castDynArgs?
            (d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).args dvs
          some (⟨(d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).ret,
            (d.liftModelExt Mq).symApply
              ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩ argsVal⟩ :
            DynVal M.R M.U M.D)) = some dv := by
    intro symId dvs dv hevS
    unfold evalSymApply at hevS
    split at hevS
    · rename_i hltP
      have hSym : symId < d.nSyms := by
        rw [hd_nSyms]; simpa [probToSig, dagToSig, probToDag] using hltP
      have hltQ : symId < q.toProb.sigExt.funs.length := by
        rw [hqFunsLen, ← hd_nSyms]; exact hSym
      refine ⟨hSym, ?_⟩
      rw [hLiftApply symId hSym dvs, hTransApply symId hltQ hltP dvs]
      dsimp only at hevS
      cases hba : buildArgsVal? ((probToSig p).funs.get ⟨symId, hltP⟩).args
          (dvs.map Option.some) with
      | none => rw [hba] at hevS; cases hevS
      | some av =>
        rw [hba] at hevS
        simp only [Option.some.injEq] at hevS
        rw [castDynArgs?_of_buildArgsVal? hba]
        simpa [Option.bind_some] using hevS
    · cases hevS
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi dv hev
    rw [evalNodeExt?_eq d (d.liftModelExt Mq) i VarEnv.empty]
    unfold evalDagStepExt?
    cases hndSome : p.nodes[i]? with
    | none => exact absurd hndSome (by rw [Array.getElem?_eq_getElem hi]; simp)
    | some r =>
      have hnd : d.nodeRec? i = some r := (hd_node i hi).trans hndSome
      have hrMem : r ∈ p.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hndSome)
      have hrWf := hwf.nodesOk r hrMem
      conv at hev => lhs; unfold evalDagNode
      have hndDag : (probToDag p).nodes[i]? = some r := hndSome
      rw [hndDag] at hev
      dsimp only at hev
      cases hop : NodeOp.ofUInt16? r.op with
      | none => rw [hop] at hev; cases hev
      | some op =>
        rw [hop] at hev
        cases hsort : resolveSort p.sorts r.sortId.toNat with
        | none =>
          have hsortDag : resolveSort (probToDag p).sorts r.sortId.toNat = none := hsort
          rw [hsortDag] at hev; cases hev
        | some resSort =>
          have hsortDag : resolveSort (probToDag p).sorts r.sortId.toNat = some resSort := hsort
          rw [hsortDag] at hev
          dsimp only at hev
          have hdeclSort : d.nodeSortExt i = resSort := by
            unfold DagView.nodeSortExt DagView.sortOfExt DagView.resolvedSortsExt
            rw [hnd]
            dsimp only [d, DagView.ofProb, SundanceProb.toProb, emptyCert,
              List.toList_toArray, List.append_nil, resolveSortsTotalMode]
            rw [hf.sorts, hwf.sorts, resolvedSortsExt_mkSorts_getElem? hwf.hnU]
            rw [hwf.sorts] at hsort; simp [hsort]
          simp only [bind, Option.bind, hnd, hop, hdeclSort, hd_pool i hi, hd_lits i hi]
          cases har : r.ar with
          | pooled => exact absurd har hrWf.1
          | inline0 =>
            rw [har] at hev; dsimp only at hev
            cases op with
            | boolTrue =>
              cases resSort with
              | bool =>
                dsimp only at hev; split at hev
                · injection hev with hev; rw [← hev]
                  unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
                · cases hev
              | _ => cases hev
            | boolFalse =>
              cases resSort with
              | bool =>
                dsimp only at hev; split at hev
                · injection hev with hev; rw [← hev]
                  unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
                · cases hev
              | _ => cases hev
            | _ => cases hev
          | symRef =>
            rw [har] at hev; dsimp only at hev
            split at hev
            · cases hev
            · rename_i hnotBad
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hnotBad
              have hsymsDag : (probToDag p).syms = p.syms := rfl
              rw [hsymsDag] at hev
              cases hsrec : p.syms[r.a0.toNat]? with
              | none => rw [hsrec] at hev; cases hev
              | some sr =>
                rw [hsrec] at hev; dsimp only at hev
                split at hev
                · cases hev
                · rename_i hArRet
                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
                    Classical.not_not] at hArRet
                  have hsrFun : sr.kind = .funSym :=
                    hwf.symsFun sr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hsrec))
                  have hnotVar : (sr.kind == .varSym) = false := by rw [hsrFun]; rfl
                  simp only [hnotVar, Bool.false_eq_true, ↓reduceIte] at hev
                  obtain ⟨hSym, hAppEq⟩ := hEvalSym r.a0.toNat [] dv hev
                  simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hSym, ↓reduceDIte, hd_sym, hsrec,
                    hArRet.1, hnotVar]
                  exact hAppEq
          | literal =>
            rw [har] at hev; dsimp only at hev
            have hlitsDag : (probToDag p).lits = p.lits := rfl
            rw [hlitsDag] at hev
            split at hev
            · rename_i hLitLe
              have hLitLeQ : r.a0.toNat + r.a1.toNat ≤ q.lits.size := by
                rw [hxl, Array.size_append]; omega
              obtain ⟨limbs, hExt, hNat⟩ :=
                extractLitLimbs?_decodeLimbsNat q.lits r.a0.toNat r.a1.toNat hLitLeQ
              have hDecEq : decodeLimbsNat q.lits r.a0.toNat r.a1.toNat =
                  decodeLimbsNat p.lits r.a0.toNat r.a1.toNat := by
                have haux : ∀ off k, off + k ≤ p.lits.size →
                    decodeLimbsNat (p.lits ++ xl) off k = decodeLimbsNat p.lits off k := by
                  intro off k
                  induction k generalizing off with
                  | zero => intro _; rfl
                  | succ k ihk =>
                    intro hle
                    have hltP : off < p.lits.size := by omega
                    have hltA : off < (p.lits ++ xl).size := by rw [Array.size_append]; omega
                    unfold decodeLimbsNat
                    rw [Array.getD, Array.getD]
                    simp only [hltA, hltP, ↓reduceDIte]
                    rw [ihk (off + 1) (by omega)]
                    have hget : (p.lits ++ xl)[off] = p.lits[off] :=
                      Array.getElem_append_left hltP
                    exact congrArg
                      (fun u : UInt64 => u.toNat + 2 ^ 64 * decodeLimbsNat p.lits (off + 1) k) hget
                rw [hxl]; exact haux _ _ hLitLe
              dsimp only
              rw [hExt]
              rcases hrWf.2.2.2.2.2 har with hopEq | hopEq
              · rw [hop] at hopEq; cases hopEq
                cases resSort with
                | int =>
                  dsimp only at hev ⊢; injection hev with hev
                  rw [← hev, hNat, hDecEq]; rfl
                | _ => cases hev
              · rw [hop] at hopEq; cases hopEq
                cases resSort with
                | int =>
                  dsimp only at hev ⊢; split at hev
                  · injection hev with hev
                    rw [← hev, hNat, hDecEq]; rfl
                  · cases hev
                | _ => cases hev
            · cases hev
          | inline1 =>
            rw [har] at hev; dsimp only at hev ⊢
            split at hev
            · rename_i hc0
              cases hev0 : evalDagNode (probToDag p) M (defaultVarEnv M) r.a0.toNat with
              | none => rw [hev0] at hev; cases hev
              | some v0 =>
                rw [hev0] at hev; dsimp only at hev
                have hih0 := ih r.a0.toNat hc0 (by omega) v0 hev0
                simp only [hc0, ↓reduceDIte, hih0]
                rcases hrWf.2.2.2.1 har with hopEq | hopEq
                · rw [hop] at hopEq; cases hopEq
                  rcases v0 with ⟨σ0, x0⟩
                  cases σ0 with
                  | bool =>
                    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
                    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
                    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
                    simp only [↓reduceDIte]; rfl
                  | _ => cases hev
                · rw [hop] at hopEq; cases hopEq
                  rcases v0 with ⟨σ0, x0⟩
                  cases σ0 with
                  | int =>
                    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
                    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
                    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
                    simp only [↓reduceDIte]; rfl
                  | _ => cases hev
            · cases hev
          | inline2 =>
            rw [har] at hev; dsimp only at hev ⊢
            have hOpBin : op = .and ∨ op = .or ∨ op = .implies ∨ op = .eq ∨
                op = .intAdd ∨ op = .intSub ∨ op = .intMul ∨ op = .intLe ∨ op = .intLt := by
              have h := hrWf.2.2.2.2.1 har; rw [hop] at h; simpa using h
            have hnotDt : (op == .dtTester) = false := by
              rcases hOpBin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            have hnotIdx : isIndexedInline2Op op = false := (hrWf.2.2.1 har).2 op hop
            simp only [hnotDt, Bool.false_eq_true, ↓reduceIte]
            split at hev
            · rename_i hc0
              split at hev
              · rename_i hc1
                simp only [hnotIdx, Bool.false_eq_true, ↓reduceIte] at hev
                cases hev0 : evalDagNode (probToDag p) M (defaultVarEnv M) r.a0.toNat with
                | none => rw [hev0] at hev; cases hev
                | some v0 =>
                  cases hev1 : evalDagNode (probToDag p) M (defaultVarEnv M) r.a1.toNat with
                  | none => rw [hev0, hev1] at hev; cases hev
                  | some v1 =>
                    rw [hev0, hev1] at hev; dsimp only at hev
                    have hih0 := ih r.a0.toNat hc0 (by omega) v0 hev0
                    have hih1 := ih r.a1.toNat hc1 (by omega) v1 hev1
                    simp only [hc0, hc1, ↓reduceDIte, hih0, hih1]
                    exact evalBinaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                      op resSort r.a0.toNat r.a1.toNat v0 v1 dv hOpBin hev
              · cases hev
            · cases hev
          | symApp =>
            rw [har] at hev; dsimp only at hev ⊢
            have hpoolDag : (probToDag p).pool = p.pool := rfl
            rw [hpoolDag] at hev
            obtain ⟨hopSymRec, ha1Ge2⟩ := hrWf.2.1 har
            have hopSym : op = .symApp := by rw [hop] at hopSymRec; cases hopSymRec; rfl
            split at hev
            · rename_i hPoolOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hPoolOk
              have hPoolLeQ : r.a0.toNat + r.a1.toNat ≤ q.pool.size := by
                rw [hxp, Array.size_append]; omega
              have hOffQ : r.a0.toNat < q.pool.size := by omega
              have hOffP : r.a0.toNat < p.pool.size := by omega
              have hArgsSome : ∀ (off cnt : Nat), off + cnt ≤ p.pool.size →
                  (∀ x ∈ ((p.pool.extract off (off + cnt)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (probToDag p) M (defaultVarEnv M) cid.toNat
                    else none), x.isSome = true) →
                  ∃ (bArgs : List { c : Nat // c < i }) (dvs : List (DynVal M.R M.U M.D)),
                    extractBoundedPoolChildren? q.pool i off cnt = some bArgs ∧
                    evalBoundedList?
                      (fun y _ => d.evalNodeExt? (d.liftModelExt Mq) y VarEnv.empty) bArgs =
                      some dvs ∧
                    ((p.pool.extract off (off + cnt)).toList.map fun cid =>
                      if _ : cid.toNat < i then
                        evalDagNode (probToDag p) M (defaultVarEnv M) cid.toNat
                      else none) = dvs.map Option.some := by
                intro off cnt
                induction cnt generalizing off with
                | zero =>
                  intro _ _
                  exact ⟨[], [], rfl, rfl, by
                    have he : p.pool.extract off (off + 0) = #[] :=
                      Array.extract_eq_empty_iff.mpr (by omega)
                    rw [he]; rfl⟩
                | succ cnt ihc =>
                  intro hle hall
                  have hOffLt : off < p.pool.size := by omega
                  have hOffLtQ : off < q.pool.size := by rw [hxp, Array.size_append]; omega
                  have hExtSplit : (p.pool.extract off (off + (cnt + 1))).toList =
                      p.pool[off] :: (p.pool.extract (off + 1) (off + 1 + cnt)).toList := by
                    rw [Array.toList_extract, Array.toList_extract]
                    simp only [List.extract_eq_take_drop,
                      show off + (cnt + 1) - off = cnt + 1 by omega,
                      show off + 1 + cnt - (off + 1) = cnt by omega]
                    rw [List.drop_eq_getElem_cons (by simpa using hOffLt), List.take_succ_cons]
                    rfl
                  rw [hExtSplit, List.map_cons] at hall ⊢
                  have hhead := hall _ List.mem_cons_self
                  have hcidLt : p.pool[off].toNat < i := by
                    by_cases hlt : p.pool[off].toNat < i
                    · exact hlt
                    · simp [hlt] at hhead
                  simp only [hcidLt, ↓reduceDIte] at hhead ⊢
                  cases hv0 : evalDagNode (probToDag p) M (defaultVarEnv M) p.pool[off].toNat with
                  | none => rw [hv0] at hhead; cases hhead
                  | some v0 =>
                    have hih0 := ih p.pool[off].toNat hcidLt (by omega) v0 hv0
                    obtain ⟨bRest, dvsRest, hExtR, hEvR, hMapR⟩ :=
                      ihc (off + 1) (by omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                    have hqGet : q.pool[off] = p.pool[off] := by
                      simp [hxp, Array.getElem_append_left hOffLt]
                    refine ⟨⟨q.pool[off].toNat, hqGet ▸ hcidLt⟩ :: bRest, v0 :: dvsRest,
                      ?_, ?_, ?_⟩
                    · simp [extractBoundedPoolChildren?, hOffLtQ, hqGet, hcidLt, hExtR]
                    · simp only [evalBoundedList?, hqGet, hih0, hEvR, bind, Option.bind]; rfl
                    · exact congrArg (List.cons (some v0)) hMapR
              have hallSome : ∀ x ∈ ((p.pool.extract (r.a0.toNat + 1)
                  (r.a0.toNat + r.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (probToDag p) M (defaultVarEnv M) cid.toNat
                    else none), x.isSome = true := by
                have hbaAll : ∀ {dom : List SmtSort}
                    {xs : List (Option (DynVal M.R M.U M.D))} {av : M.Args dom},
                    buildArgsVal? dom xs = some av → ∀ x ∈ xs, x.isSome = true := by
                  intro dom
                  induction dom with
                  | nil => intro xs av hba x hx; cases xs <;> simp [buildArgsVal?] at hba; cases hx
                  | cons σ σs ihd =>
                    intro xs av hba x hx
                    cases xs with
                    | nil => simp [buildArgsVal?] at hba
                    | cons y ys =>
                      simp only [buildArgsVal?, bind, Option.bind] at hba
                      cases hy : castVal? σ y with
                      | none => rw [hy] at hba; cases hba
                      | some _ =>
                        rw [hy] at hba
                        cases hys : buildArgsVal? σs ys with
                        | none => rw [hys] at hba; cases hba
                        | some avs =>
                          rcases List.mem_cons.mp hx with rfl | hx
                          · cases x <;> simp [castVal?] at hy; rfl
                          · exact ihd hys x hx
                unfold evalSymApply at hev
                by_cases hltSym : (p.pool.getD r.a0.toNat 0).toNat < (probToSig p).funs.length
                · simp only [hltSym, ↓reduceDIte] at hev
                  cases hba : buildArgsVal? ((probToSig p).funs.get ⟨_, hltSym⟩).args _ with
                  | none => rw [hba] at hev; cases hev
                  | some av => exact hbaAll hba
                · simp only [hltSym, ↓reduceDIte] at hev; cases hev
              have hArith : r.a0.toNat + 1 + (r.a1.toNat - 1) = r.a0.toNat + r.a1.toNat := by omega
              obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
                hArgsSome (r.a0.toNat + 1) (r.a1.toNat - 1) (by omega) (by rwa [hArith])
              rw [← hArith, hMapB] at hev
              obtain ⟨hSym, hAppEq⟩ := hEvalSym (p.pool.getD r.a0.toNat 0).toNat dvs dv hev
              have hnotBad :
                  (op != .symApp || decide (r.a1.toNat < 2) ||
                    decide (r.a0.toNat + r.a1.toNat > q.pool.size)) = false := by
                have h1 : (op != .symApp) = false := by rw [hopSym]; rfl
                have h2 : decide (r.a1.toNat < 2) = false :=
                  decide_eq_false (by omega)
                have h3 : decide (r.a0.toNat + r.a1.toNat > q.pool.size) = false :=
                  decide_eq_false (by omega)
                rw [h1, h2, h3]; rfl
              have hqSym : q.pool[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
                simp [hxp, Array.getD, hOffP, Array.getElem_append_left hOffP]
              have hSymQ : q.pool[r.a0.toNat].toNat < d.nSyms := hqSym ▸ hSym
              simp only [hnotBad, Bool.false_eq_true, ↓reduceIte, hOffQ, ↓reduceDIte, hSymQ,
                hExtB, hEvB]
              have hFinEq : ∀ (k1 k2 : Nat)
                  (h1 : k1 < d.sigExt.funs.length) (h2 : k2 < d.sigExt.funs.length), k1 = k2 →
                  (do let argsVal ← castDynArgs? (d.sigExt.funs.get ⟨k1, h1⟩).args dvs
                      some (⟨(d.sigExt.funs.get ⟨k1, h1⟩).ret,
                        (d.liftModelExt Mq).symApply ⟨k1, h1⟩ argsVal⟩ :
                        DynVal M.R M.U M.D)) =
                  (do let argsVal ← castDynArgs? (d.sigExt.funs.get ⟨k2, h2⟩).args dvs
                      some (⟨(d.sigExt.funs.get ⟨k2, h2⟩).ret,
                        (d.liftModelExt Mq).symApply ⟨k2, h2⟩ argsVal⟩ :
                        DynVal M.R M.U M.D)) := by
                intro k1 k2 h1 h2 hk; subst hk; rfl
              have hIdxEq : ∀ (pp : Array UInt32) (hOffPP : r.a0.toNat < pp.size),
                  pp = q.pool → pp[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
                intro pp hOffPP hpp; subst hpp; exact hqSym
              exact (hFinEq _ _ _ _ (hIdxEq (d.poolForNode i) _ (hd_pool i hi))).trans hAppEq
            · cases hev

private theorem wireProbToDtDecls_nil {q : SundanceProb}
    (hdts : decodeDtTable? q.dtRaw = some #[]) :
    Cpc.Wire.probToDtDecls q.toProb = [] := by
  unfold Cpc.Wire.probToDtDecls
  simp only [SundanceProb.toProb, hdts]
  cases resolveSortTableMode? .fullDtQuant q.sorts.toList #[] <;> simp

/-- Semantic transfer from the unified `CheckCoreExt` postcondition (`q.toProb.UnsatDt`)
to `SundanceUnsat p` for any encoded goal `p` extended by a lemma-free `q`. -/
theorem probExtends_unsatDt {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hdts : decodeDtTable? q.dtRaw = some #[])
    (hunsat : q.toProb.UnsatDt) : SundanceUnsat p := by
  have hwf := encode_tacticWf he
  have hf := probExtends_facts hext
  have hargLt := encode_syms_argSorts_lt he
  have hSig := sigExt_eq_probToSig hwf hf hargLt
  intro M hM
  let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
  refine hunsat Mq ?_ ⟨?_, ?_⟩
  · rw [wireProbToDtDecls_nil hdts]
    exact dtModelAxioms_nil _ _
  · intro tid htid
    have htidP : tid ∈ p.asserts.toList := by
      simpa [SundanceProb.toProb, hf.asserts] using htid
    have hltP : tid.toNat < p.nodes.size := hf.assertsOk tid htidP
    obtain ⟨xn, hxn⟩ := hf.nodes
    have hltQ : tid.toNat < q.toProb.nodes.size := by
      simp [SundanceProb.toProb, hxn]; omega
    refine ⟨hltQ, ?_⟩
    have hbool := hM.2 tid htidP
    unfold evalBoolNode at hbool
    cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) tid.toNat with
    | none => rw [hev] at hbool; cases hbool
    | some dv =>
      rw [hev] at hbool
      rcases dv with ⟨σ, v⟩
      cases σ with
      | bool =>
        have hevQ := evalDagNode_imp_evalNodeExt?_aux hwf hf hSig M tid.toNat hltP ⟨.bool, v⟩ hev
        unfold Prob.holdsTermExt DagView.holdsTermExt DagView.holdsNodeExt
        rw [hevQ]
        exact hbool
      | int | real | bv _ | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
        cases hbool
  · intro tid htid
    simp [SundanceProb.toProb, hlems] at htid

/-! ## 3. Unified `CheckCoreExt` Refutation Soundness (`<= std3`) -/

/-- **Unified `CheckCoreExt` refutation soundness for `by sundance` (`<= std3`)**:
a verified run of the 292-function `checkCoreExtSundanceProc` returning `rc = 1#64` refutes
`g.Holds c` whenever `checkProbExt g ins[0] = true`. -/
theorem checkCoreExt_refute (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (hchk : checkProbExt g ins[0] = true) (c : Ctx) (hc : g.Holds c) : False := by
  obtain ⟨_, _, pCpc, rom, _, hsp, _, _, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProbExt, he] at hchk
  | some p =>
    cases hdec : decodeProbBytes? ins[0] with
    | none => simp [checkProbExt, he, hdec] at hchk
    | some q =>
      simp only [checkProbExt, he, hdec, Bool.and_eq_true, List.isEmpty_iff] at hchk
      obtain ⟨hext, hlemsL⟩ := hchk
      have hlems : q.lemmas = #[] := Array.toList_inj.mp (by simpa using hlemsL)
      obtain ⟨hpEq, _⟩ := splitIn0_eq_decodeProbBytes? hsp hdec
      subst hpEq
      have hdts : decodeDtTable? q.dtRaw = some #[] := by
        have h1 := decodeProbBytes?_dtRaw hdec
        rw [(probExtends_facts hext).qdts] at h1
        exact h1
      exact encode_sound he c hc (probExtends_unsatDt he hext hlems hdts hunsat)

/-- `checkCoreExt_refute` with the kernel-fast `checkProbExtNat` check for a `SizedBytes` input
`ins[0] = ⟨len, n⟩` (`<= std3`). -/
theorem checkCoreExt_refute_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbExtNat g len n = true) (c : Ctx) (hc : g.Holds c) : False :=
  checkCoreExt_refute g ins obs hpost hrc h0
    (by rw [hins, ← checkProbExtNat_eq]; exact hchk) c hc

/-- `checkCoreExt_refute` with the `O(|p| log |p|)` prefix-only `checkProbPrefixExtNat` check for
a `SizedBytes` input `ins[0] = ⟨len, n⟩` (`<= std3`). -/
theorem checkCoreExt_refute_prefix_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbPrefixExtNat g len n = true) (c : Ctx) (hc : g.Holds c) : False := by
  obtain ⟨_, _, pCpc, rom, _, hsp, _, _, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProbPrefixExtNat, he] at hchk
  | some p =>
    simp only [checkProbPrefixExtNat, he] at hchk
    rw [hins] at hsp
    obtain ⟨q, hdec, hqEq, hdtsNil⟩ := decodeProbBytes?_of_splitIn0_prefix hsp hchk
    obtain ⟨hext, hlems⟩ := checkProbPrefixNat_of_decodeProbBytes? hdec hchk
    have hdts : decodeDtTable? q.dtRaw = some #[] := by
      have h1 := decodeProbBytes?_dtRaw hdec
      rwa [hdtsNil] at h1
    rw [← hqEq] at hunsat
    exact encode_sound he c hc (probExtends_unsatDt he hext hlems hdts hunsat)

#assert_std3 splitIn0_eq_decodeProbBytes?
#assert_std3 encode_tacticWf
#assert_std3 probExtends_unsatDt
#assert_std3 checkCoreExt_refute
#assert_std3 checkCoreExt_refute_sized
#assert_std3 checkCoreExt_refute_prefix_sized

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
