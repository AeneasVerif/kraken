/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.ExtendsDecode
public import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Wire Decoder Agreement Bridge (`RefuteWireBridge.lean`)

Proves exact `CPC1` wire agreement (`<= std3`, `#assert_std3` audited) between
`Cpc.Wire.splitIn0` and `Sundance.Ref.decodeProbBytes?` / `checkProbPrefixNat`:

1. **`splitIn0_decode_sections`**: proves every `PROB` section slice of
   `splitIn0 bs = some (p, rom)` decodes to the corresponding array of `p`.
2. **`decodeProbBytes?_of_splitIn0_prefix`**: `splitIn0` success together with the `O(|p| log |p|)`
   prefix-only `checkProbPrefixNat` check yields a `SundanceProb` `q` with `q.toProb = p` and
   `q.dts = #[]`.
3. **`decodeProbBytes?_dtRaw`**: extracts `decodeDtTable? q.dtRaw = some q.dts` from
   `decodeProbBytes? bs = some q`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref

public section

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

/-- Every `PROB` section slice of a well-framed `splitIn0 bs = some (p, rom)` decodes to the
corresponding section of `p`. -/
theorem splitIn0_decode_sections {bs : List UInt8} {p : Prob} {rom : List UInt8}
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

/-- `splitIn0` success together with `checkProbPrefixNat` yields a `SundanceProb` `q` whose
`q.toProb = p` and `q.dts = #[]`. -/
theorem decodeProbBytes?_of_splitIn0_prefix {pT : SundanceProb} {len n : Nat}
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

/-- Extract `decodeDtTable? q.dtRaw = some q.dts` from `decodeProbBytes? bs = some q`. -/
theorem decodeProbBytes?_dtRaw {bs : List UInt8} {q : SundanceProb}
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

#assert_std3 splitIn0_decode_sections
#assert_std3 decodeProbBytes?_of_splitIn0_prefix
#assert_std3 decodeProbBytes?_dtRaw

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
