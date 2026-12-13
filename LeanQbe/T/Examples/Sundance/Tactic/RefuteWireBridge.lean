/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.ExtendsDecode
public import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Examples.Cpc.Wire.KModel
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

private theorem sliceBytes_append_mid (a b c : List UInt8) :
    sliceBytes (a ++ b ++ c) a.length b.length = b := by
  unfold sliceBytes
  rw [List.append_assoc, List.drop_left, List.take_left]

private theorem align8_add_mod8 {base m : Nat} (hb : base % 8 = 0) :
    Cpc.Wire.align8 (base + m) = base + Cpc.Wire.align8 m := by
  unfold Cpc.Wire.align8; omega

private theorem decodeU32ListAux_spec :
    ∀ (xs acc : List UInt32),
      decodeU32ListAux xs.length (encodeChunksSpec u32ToBytesLE xs) acc =
        some (acc.reverse ++ xs)
  | [], acc => congrArg some (List.append_nil acc.reverse).symm
  | x :: xs, acc => by
    have hinv := u32OfBytesLE?_toBytesLE x
    dsimp only [u32ToBytesLE] at hinv
    dsimp only [List.length_cons, encodeChunksSpec, u32ToBytesLE,
      List.cons_append, List.nil_append, decodeU32ListAux]
    rw [hinv]; dsimp only
    rw [decodeU32ListAux_spec xs (x :: acc), List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem decodeU64ListAux_spec :
    ∀ (xs acc : List UInt64),
      decodeU64ListAux xs.length (encodeChunksSpec u64ToBytesLE xs) acc =
        some (acc.reverse ++ xs)
  | [], acc => congrArg some (List.append_nil acc.reverse).symm
  | x :: xs, acc => by
    have hinv := u64OfBytesLE?_toBytesLE x
    dsimp only [u64ToBytesLE, u32ToBytesLE, List.cons_append, List.nil_append] at hinv
    dsimp only [List.length_cons, encodeChunksSpec, u64ToBytesLE, u32ToBytesLE,
      List.cons_append, List.nil_append, decodeU64ListAux]
    rw [hinv]; dsimp only
    rw [decodeU64ListAux_spec xs (x :: acc), List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem decodeRec16ListAux_spec {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option α)
    (hlen : ∀ x, (enc x).length = 16) :
    ∀ (xs acc : List α), (∀ x ∈ xs, dec (enc x) = some x) →
      decodeRec16ListAux dec xs.length (encodeChunksSpec enc xs) acc = some (acc.reverse ++ xs)
  | [], acc, _ => congrArg some (List.append_nil acc.reverse).symm
  | x :: xs, acc, hinv => by
    have h16 : (enc x).length = 16 := hlen x
    have hge : ¬ (enc x ++ encodeChunksSpec enc xs).length < 16 := by
      rw [List.length_append, h16]; exact Nat.not_lt.mpr (Nat.le_add_right 16 _)
    dsimp only [List.length_cons, encodeChunksSpec, decodeRec16ListAux]
    rw [ite_eq_right hge, ← h16, List.take_left, List.drop_left, hinv x List.mem_cons_self]
    dsimp only
    rw [decodeRec16ListAux_spec enc dec hlen xs (x :: acc)
      (fun y hy => hinv y (List.mem_cons_of_mem _ hy)),
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem slice_aligned {α : Type} (k : Nat) (enc : α → List UInt8)
    (hk : ∀ x, (enc x).length = k) (pre suf : List UInt8) (xs : List α) :
    pre.length + k * xs.length ≤ (pre ++ encodeAlignedChunks k enc xs ++ suf).length ∧
      sliceBytes (pre ++ encodeAlignedChunks k enc xs ++ suf) pre.length (k * xs.length) =
        encodeChunksSpec enc xs := by
  have hlen : (encodeChunks enc xs).length = k * xs.length := by
    rw [encodeChunks_length k enc xs (fun x _ => hk x), Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · unfold encodeAlignedChunks
    rw [List.length_append, List.length_append, List.length_append, hlen]; omega
  · have hcat : pre ++ encodeAlignedChunks k enc xs ++ suf =
        pre ++ encodeChunks enc xs ++ (zeroPadBytes (xs.length * k) ++ suf) := by
      unfold encodeAlignedChunks; simp only [List.append_assoc]
    rw [hcat, ← hlen, sliceBytes_append_mid, encodeChunks_eq_spec]

private theorem decodeU32Array?_aligned {pre suf : List UInt8} (xs : List UInt32) :
    decodeU32Array? (pre ++ encodeAlignedChunks 4 u32ToBytesLE xs ++ suf)
      pre.length xs.length = some xs.toArray := by
  obtain ⟨hle, hsl⟩ := slice_aligned 4 u32ToBytesLE (fun _ => rfl) pre suf xs
  unfold decodeU32Array?
  rw [ite_eq_left hle, hsl, decodeU32ListAux_spec]; rfl

private theorem decodeU64Array?_aligned {pre suf : List UInt8} (xs : List UInt64) :
    decodeU64Array? (pre ++ encodeAlignedChunks 8 u64ToBytesLE xs ++ suf)
      pre.length xs.length = some xs.toArray := by
  obtain ⟨hle, hsl⟩ := slice_aligned 8 u64ToBytesLE (fun _ => rfl) pre suf xs
  unfold decodeU64Array?
  rw [ite_eq_left hle, hsl, decodeU64ListAux_spec]; rfl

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
  obtain ⟨hle, hsl⟩ := slice_aligned recordBytes enc hlen16 pre suf xs
  rw [ite_eq_left hle, hsl, decodeRec16ListAux_spec enc dec hlen16 xs [] hinv]; rfl

/-- Every `PROB` section slice of a well-framed `splitIn0 bs = some (p, rom)` decodes to the
corresponding section of `p`. -/
public theorem splitIn0_decode_sections {bs : List UInt8} {p : Prob} {rom : List UInt8}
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
  have hBytes : p.toBytes = s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD := rfl
  have hS {xs ys : List UInt8} {prev k n : Nat} {α : Type} (enc : α → List UInt8) (zs : List α)
      (hP : prev = xs.length) (hm : prev % 8 = 0) (hk : ∀ x ∈ zs, (enc x).length = k)
      (hn : zs.length = n) (hy : ys = encodeAlignedChunks k enc zs) :
      Cpc.Wire.align8 (prev + n * k) = (xs ++ ys).length := by
    have hm' : xs.length % 8 = 0 := hP ▸ hm
    rw [hP, align8_add_mod8 hm', hy, List.length_append, encodeAlignedChunks_length k enc zs hk, hn]
  have hl0 : s0.length = 64 := by
    dsimp only [s0]; rw [encodeChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl),
      Array.length_toList, ProbHeader.toWords_size]; rfl
  have ho1 : lay.sortOff = s0.length := hl0.symm
  have ho2 : lay.symOff = (s0 ++ eS).length :=
    hS _ _ ho1 (show probHeaderBytes % 8 = 0 from rfl) (fun _ _ => rfl)
      (by rw [Array.length_toList, hSorts]) rfl
  have ho3 : lay.nodeOff = (s0 ++ eS ++ eY).length :=
    hS _ _ ho2 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hSyms]) rfl
  have ho4 : lay.poolOff = (s0 ++ eS ++ eY ++ eN).length :=
    hS _ _ ho3 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hNodes]) rfl
  have ho5 : lay.litOff = (s0 ++ eS ++ eY ++ eN ++ eP).length :=
    hS _ _ ho4 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hPool]) rfl
  have ho6 : lay.assertOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL).length :=
    hS _ _ ho5 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hLit]) rfl
  have ho7 : lay.lemmaOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA).length :=
    hS _ _ ho6 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hAsserts]) rfl
  have ho8 : lay.dtOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM).length :=
    hS _ _ ho7 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hLemmas]) rfl
  have hoT : lay.totalBytes = p.toBytes.length := by
    rw [hBytes]
    exact hS _ _ ho8 (align8_mod _) (fun _ _ => rfl) (by rw [Array.length_toList, hDt]) rfl
  have hHdrDec : decodeU32Array? (p.toBytes ++ rom) 0 probHeaderWords = some p.header.toWords := by
    have hcat0 : p.toBytes ++ rom =
        [] ++ s0 ++ (eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.nil_append, List.append_assoc]
    have hle : 0 + 4 * probHeaderWords ≤ (p.toBytes ++ rom).length := by
      rw [hcat0, List.nil_append, List.length_append, hl0]; exact Nat.le_add_right 64 _
    have hlenW : p.header.toWords.toList.length = probHeaderWords := by
      rw [Array.length_toList, ProbHeader.toWords_size]
    unfold decodeU32Array?
    rw [ite_eq_left hle, hcat0, show 4 * probHeaderWords = s0.length from hl0.symm,
      show (0 : Nat) = ([] : List UInt8).length from rfl, sliceBytes_append_mid, ← hlenW]
    dsimp only [s0]
    rw [encodeChunks_eq_spec, decodeU32ListAux_spec]
    exact congrArg some p.header.toWords.toArray_toList
  have hSortsDec : decodeSortRecs? (p.toBytes ++ rom) lay.sortOff p.header.nSorts.toNat =
      some p.sorts := by
    have hc : p.toBytes ++ rom = s0 ++ eS ++ (eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    unfold decodeSortRecs?
    rw [ho1, ← hSorts, ← Array.length_toList, hc,
      decodeRec16Array?_aligned SortRec.toBytesLE SortRec.ofBytesLE? (fun _ => rfl)
        p.sorts.toList (fun r _ => SortRec.ofBytesLE?_toBytesLE r),
      Array.toArray_toList]
  have hSymsDec : decodeSymRecs? (p.toBytes ++ rom) lay.symOff p.header.nSyms.toNat =
      some p.syms := by
    have hc : p.toBytes ++ rom =
        (s0 ++ eS) ++ eY ++ (eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    unfold decodeSymRecs?
    rw [ho2, ← hSyms, ← Array.length_toList, hc,
      decodeRec16Array?_aligned SymRec.toBytesLE SymRec.ofBytesLE? (fun _ => rfl)
        p.syms.toList (fun r hr => SymRec.ofBytesLE?_toBytesLE r (hSymAr r hr)),
      Array.toArray_toList]
  have hNodesDec : decodeNodeRecs? (p.toBytes ++ rom) lay.nodeOff p.header.nNodes.toNat =
      some p.nodes := by
    have hc : p.toBytes ++ rom =
        (s0 ++ eS ++ eY) ++ eN ++ (eP ++ eL ++ eA ++ eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    unfold decodeNodeRecs?
    rw [ho3, ← hNodes, ← Array.length_toList, hc,
      decodeRec16Array?_aligned NodeRec.toBytesLE NodeRec.ofBytesLE? (fun _ => rfl)
        p.nodes.toList (fun r _ => NodeRec.ofBytesLE?_toBytesLE r),
      Array.toArray_toList]
  have hPoolDec : decodeU32Array? (p.toBytes ++ rom) lay.poolOff p.header.nPool.toNat =
      some p.pool := by
    have hc : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN) ++ eP ++ (eL ++ eA ++ eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    rw [ho4, ← hPool, ← Array.length_toList, hc, decodeU32Array?_aligned, Array.toArray_toList]
  have hLitsDec : decodeU64Array? (p.toBytes ++ rom) lay.litOff p.header.nLit.toNat =
      some p.lits := by
    have hc : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP) ++ eL ++ (eA ++ eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    rw [ho5, ← hLit, ← Array.length_toList, hc, decodeU64Array?_aligned, Array.toArray_toList]
  have hAssertsDec : decodeU32Array? (p.toBytes ++ rom) lay.assertOff p.header.nAsserts.toNat =
      some p.asserts := by
    have hc : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP ++ eL) ++ eA ++ (eM ++ eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    rw [ho6, ← hAsserts, ← Array.length_toList, hc, decodeU32Array?_aligned, Array.toArray_toList]
  have hLemmasDec : decodeU32Array? (p.toBytes ++ rom) lay.lemmaOff p.header.nLemmas.toNat =
      some p.lemmas := by
    have hc : p.toBytes ++ rom =
        (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA) ++ eM ++ (eD ++ rom) := by
      rw [hBytes]; simp only [List.append_assoc]
    rw [ho7, ← hLemmas, ← Array.length_toList, hc, decodeU32Array?_aligned, Array.toArray_toList]
  have hDtDec : decodeU32Array? (p.toBytes ++ rom) lay.dtOff p.header.nDt.toNat =
      some p.dt := by
    rw [ho8, ← hDt, ← Array.length_toList, hBytes, decodeU32Array?_aligned, Array.toArray_toList]
  exact ⟨hHdrV, hProbB, hoT, rfl, hDt, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec,
    hLitsDec, hAssertsDec, hLemmasDec, hDtDec⟩

/-- `splitIn0` success together with `checkProbPrefixNat` yields a `SundanceProb` `q` whose
`q.toProb = p` and `q.dts = pT.dts`. -/
public theorem decodeProbBytes?_of_splitIn0_prefix {pT : SundanceProb} {len n : Nat}
    {p : Prob} {rom : List UInt8}
    (hsp : splitIn0 (SizedBytes.toList ⟨len, n⟩) = some (p, rom))
    (hchk : checkProbPrefixNat pT len n = true) :
    ∃ q : SundanceProb, decodeProbBytes? (SizedBytes.toList ⟨len, n⟩) = some q ∧
      q.toProb = p ∧ q.dts = pT.dts := by
  obtain ⟨hv, hpb, _, _, _, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec⟩ := splitIn0_decode_sections hsp
  obtain ⟨hdr, h0, _, _, hlenEq, _, _⟩ := checkProbPrefixNat_hdr hchk
  have hHdrNat : decodeU32Array? (SizedBytes.toList ⟨len, n⟩) 0 probHeaderWords =
      some hdr.toWords := by
    rw [SizedBytes.toList, decodeU32Array?_bytes, ← natU32Array?_probHdrBitsK]; exact h0
  rw [hHdrDec, Option.some.injEq] at hHdrNat
  have hHdrEq : p.header = hdr := by
    have := congrArg ProbHeader.ofWords? hHdrNat
    rwa [ProbHeader.ofWords?_toWords, ProbHeader.ofWords?_toWords, Option.some.injEq] at this
  obtain ⟨hout, htab⟩ := checkProbPrefixNat_dtWords hchk h0 (hHdrEq ▸ hDtDec)
  have hdtTab : decodeDtTable? p.dt = some pT.dts := hout ▸ htab
  have hBsLen : (SizedBytes.toList ⟨len, n⟩).length = p.header.layout.totalBytes := by
    rw [SizedBytes.toList_length, hlenEq, hHdrEq]
  refine ⟨⟨p.header, p.sorts, p.syms, p.nodes, p.pool, p.lits, p.asserts, p.lemmas, p.dt, pT.dts⟩,
    ?_, rfl, rfl⟩
  unfold decodeProbBytes?
  dsimp only [bind, Option.bind]
  rw [hHdrDec]; dsimp only
  rw [ProbHeader.ofWords?_toWords]; dsimp only
  rw [hv, hpb, hBsLen, bne_self_eq_false]
  rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true,
    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  rw [hSortsDec]; dsimp only
  rw [hSymsDec]; dsimp only
  rw [hNodesDec]; dsimp only
  rw [hPoolDec]; dsimp only
  rw [hLitsDec]; dsimp only
  rw [hAssertsDec]; dsimp only
  rw [hLemmasDec]; dsimp only
  rw [hDtDec]; dsimp only
  rw [hdtTab]

/-- Extract `decodeDtTable? q.dtRaw = some q.dts` from `decodeProbBytes? bs = some q`. -/
public theorem decodeProbBytes?_dtRaw {bs : List UInt8} {q : SundanceProb}
    (hdec : decodeProbBytes? bs = some q) : decodeDtTable? q.dtRaw = some q.dts :=
  (decodeProbBytes?_split hdec).2.2.2.2.2.2.2.2.2.2.2.2

#assert_std3 splitIn0_decode_sections
#assert_std3 decodeProbBytes?_of_splitIn0_prefix
#assert_std3 decodeProbBytes?_dtRaw

end LeanQbe.T.Examples.Sundance.Tactic
