/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.ShardCover

/-!
# Pure Wire Specification & Soundness for Native `ShardCover` (`Cec.ShardCoverNative.Spec`)

Pure-Lean (`<= std3`, `0` QBE/WP/ISA imports) specification and soundness proofs for the native
x86-64 `ShardCover` witness checker (`check_trim_witness` and `check_mask_cover`):
- `rdU32At`, `parseU32List` + symbolic `parseU32List_append` / `parseU32List_flatten` (`O(k)`
  kernel stitching over `SizedBytes` without inspecting gate/output bytes).
- `parseCecProb_layout` & `parseCecProb_of_layout`: exact byte-level correspondence between
  `CEC2` buffers (`Cec.Ref.parseCecProb`) and `rdU32At`.
- `TrimWitnessOk` & `trimWitnessRaw_sound`: proves exact semantic agreement of every trimmed
  shard output with `origProb.outs[outIdx]` (supports arbitrary non-monotone `origIdx` tables).
- `MaskCoverOk`: certifies `∀ j < nOut, j ∈ entries`.
- `miterEquiv_of_native_trim_cover` & `traceEquiv_of_native_trim_cover`: plug directly into
  `MiterEquiv.of_remap_cover` and `aigPair_stepMiter_implies_traceEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ShardCoverNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover

public section

/-! ## 1. Little-Endian `u32` Decoding & Symbolic `List` Concatenation -/

/-- Read a 32-bit little-endian `UInt32` at byte offset `off` (`0` if out of bounds). -/
@[expose] def rdU32At (bs : List UInt8) (off : Nat) : UInt32 :=
  if h : off + 4 ≤ bs.length then
    let b0 := (bs[off]'(by omega)).toUInt32
    let b1 := (bs[off + 1]'(by omega)).toUInt32
    let b2 := (bs[off + 2]'(by omega)).toUInt32
    let b3 := (bs[off + 3]'(by omega)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

theorem rd32LE_eq_rdU32At {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    rd32LE bs off = some (rdU32At bs off, off + 4) := by
  simp [rd32LE, rdU32At, h]

theorem rd32LE_some_iff {bs : List UInt8} {off : Nat} {w : UInt32} {pos' : Nat} :
    rd32LE bs off = some (w, pos') ↔ off + 4 ≤ bs.length ∧ w = rdU32At bs off ∧ pos' = off + 4 := by
  unfold rd32LE rdU32At
  split
  · next h =>
    simp only [h, Option.some.injEq, Prod.mk.injEq, true_and]
    exact ⟨fun ⟨hw, hp⟩ => ⟨hw.symm, hp.symm⟩, fun ⟨hw, hp⟩ => ⟨hw.symm, hp.symm⟩⟩
  · next h => simp [h]

theorem rdU32At_append_left {a b : List UInt8} {off : Nat} (h : off + 4 ≤ a.length) :
    rdU32At (a ++ b) off = rdU32At a off := by
  have h1 : off + 4 ≤ (a ++ b).length := by simp; omega
  simp only [rdU32At, h, h1, ↓reduceDIte]
  simp [List.getElem_append_left (by omega : off < a.length),
        List.getElem_append_left (by omega : off + 1 < a.length),
        List.getElem_append_left (by omega : off + 2 < a.length),
        List.getElem_append_left (by omega : off + 3 < a.length)]

theorem rdU32At_append_right {a b : List UInt8} {off : Nat} (h : off + 4 ≤ b.length) :
    rdU32At (a ++ b) (a.length + off) = rdU32At b off := by
  have h1 : a.length + off + 4 ≤ (a ++ b).length := by simp; omega
  simp only [rdU32At, h, h1, ↓reduceDIte]
  have e0 : (a ++ b)[a.length + off]'(by simp; omega) = b[off]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  have e1 : (a ++ b)[a.length + off + 1]'(by simp; omega) = b[off + 1]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  have e2 : (a ++ b)[a.length + off + 2]'(by simp; omega) = b[off + 2]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  have e3 : (a ++ b)[a.length + off + 3]'(by simp; omega) = b[off + 3]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  rw [e0, e1, e2, e3]

theorem rdU32At_drop {bs : List UInt8} {d off : Nat} (h : d + off + 4 ≤ bs.length) :
    rdU32At (bs.drop d) off = rdU32At bs (d + off) := by
  have h1 : off + 4 ≤ (bs.drop d).length := by simp; omega
  simp only [rdU32At, h, h1, ↓reduceDIte]
  have e0 : (bs.drop d)[off]'(by simp; omega) = bs[d + off]'(by omega) := List.getElem_drop
  have e1 : (bs.drop d)[off + 1]'(by simp; omega) = bs[d + off + 1]'(by omega) := by
    simp [Nat.add_assoc]
  have e2 : (bs.drop d)[off + 2]'(by simp; omega) = bs[d + off + 2]'(by omega) := by
    simp [Nat.add_assoc]
  have e3 : (bs.drop d)[off + 3]'(by simp; omega) = bs[d + off + 3]'(by omega) := by
    simp [Nat.add_assoc]
  rw [e0, e1, e2, e3]

/-- Decode `count` consecutive little-endian `u32` values starting at `off`. -/
@[expose] def parseU32ListAux (bs : List UInt8) : Nat → Nat → List Nat
  | _, 0 => []
  | off, k + 1 => (rdU32At bs off).toNat :: parseU32ListAux bs (off + 4) k

/-- Decode a tightly packed little-endian `u32` byte buffer into `List Nat`. -/
@[expose] def parseU32List (bs : List UInt8) : List Nat :=
  parseU32ListAux bs 0 (bs.length / 4)

theorem parseU32ListAux_length (bs : List UInt8) (off count : Nat) :
    (parseU32ListAux bs off count).length = count := by
  induction count generalizing off with
  | zero => rfl
  | succ k ih => simp [parseU32ListAux, ih]

theorem parseU32List_length (bs : List UInt8) :
    (parseU32List bs).length = bs.length / 4 :=
  parseU32ListAux_length bs 0 (bs.length / 4)

theorem parseU32ListAux_getElem (bs : List UInt8) :
    ∀ (off count i : Nat) (hi : i < (parseU32ListAux bs off count).length),
      (parseU32ListAux bs off count)[i]'hi = (rdU32At bs (off + 4 * i)).toNat
  | _, 0, _, hi => absurd hi (by simp [parseU32ListAux])
  | off, k + 1, 0, _ => by simp [parseU32ListAux]
  | off, k + 1, i + 1, hi => by
    simp only [parseU32ListAux, List.getElem_cons_succ]
    rw [parseU32ListAux_getElem bs (off + 4) k i (by simpa [parseU32ListAux] using hi)]
    congr 2; omega

theorem parseU32List_getElem (bs : List UInt8) {i : Nat} (hi : i < (parseU32List bs).length) :
    (parseU32List bs)[i]'hi = (rdU32At bs (4 * i)).toNat := by
  unfold parseU32List
  simpa using parseU32ListAux_getElem bs 0 (bs.length / 4) i hi

/-- Symbolic `O(1)` append rule for `parseU32List` over 4-byte-aligned buffers. -/
theorem parseU32List_append {a b : List UInt8} (ha : a.length % 4 = 0) :
    parseU32List (a ++ b) = parseU32List a ++ parseU32List b := by
  apply List.ext_getElem
  · simp [parseU32List_length]; omega
  · intro i h1 h2
    rw [parseU32List_getElem]
    by_cases hlt : i < (parseU32List a).length
    · rw [List.getElem_append_left hlt, parseU32List_getElem]
      have haLen : (parseU32List a).length = a.length / 4 := parseU32List_length a
      rw [rdU32At_append_left (by omega)]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), parseU32List_getElem]
      have haLen : (parseU32List a).length = a.length / 4 := parseU32List_length a
      have hbLen : (parseU32List b).length = b.length / 4 := parseU32List_length b
      have hlen2 : (parseU32List a ++ parseU32List b).length = a.length / 4 + b.length / 4 := by
        simp [haLen, hbLen]
      have hidx : 4 * i = a.length + 4 * (i - (parseU32List a).length) := by omega
      rw [hidx, rdU32At_append_right (by omega)]

/-- Symbolic `O(k)` flatten rule for `parseU32List` over a list of 4-byte-aligned buffers. -/
theorem parseU32List_flatten : ∀ (bss : List (List UInt8)),
    (∀ b ∈ bss, b.length % 4 = 0) →
    parseU32List bss.flatten = (bss.map parseU32List).flatten
  | [], _ => rfl
  | b :: rest, h => by
    have hb : b.length % 4 = 0 := h b List.mem_cons_self
    have hrest := parseU32List_flatten rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.map_cons]
    rw [parseU32List_append hb, hrest]

/-- Encode a `UInt32` in little-endian (`4` bytes). -/
@[expose] def u32ToLEBytes (w : UInt32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat &&& 0xFF)
  , UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF)
  , UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF)
  , UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF) ]

/-- Encode the 8-byte `check_mask_cover` header `[nOut:u32, nEntries:u32]`. -/
@[expose] def encodeCoverHdr (nOut nEntries : Nat) : List UInt8 :=
  u32ToLEBytes (UInt32.ofNat nOut) ++ u32ToLEBytes (UInt32.ofNat nEntries)

theorem rdU32At_u32ToLEBytes (w : UInt32) : rdU32At (u32ToLEBytes w) 0 = w := by
  unfold rdU32At u32ToLEBytes
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl, ↓reduceDIte,
    List.getElem_cons_zero, List.getElem_cons_succ]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte (k : Nat) :
      ((UInt8.ofNat (w.toNat >>> k &&& 255)).toUInt32).toBitVec =
        BitVec.ofNat 32 ((w.toNat >>> k) % 256) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : (w.toNat >>> k) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
    change ((w.toNat >>> k &&& 255) % 2 ^ 8) = ((w.toNat >>> k) % 256) % 2 ^ 32
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h0 : ((UInt8.ofNat (w.toNat &&& 255)).toUInt32).toBitVec =
      BitVec.ofNat 32 (w.toNat % 256) := by simpa using hbyte 0
  have hs8 (x : BitVec 32) : x <<< (UInt32.toBitVec 8 % 32) = x <<< 8 := rfl
  have hs16 (x : BitVec 32) : x <<< (UInt32.toBitVec 16 % 32) = x <<< 16 := rfl
  have hs24 (x : BitVec 32) : x <<< (UInt32.toBitVec 24 % 32) = x <<< 24 := rfl
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, h0, hbyte 8, hbyte 16, hbyte 24,
    hs8, hs16, hs24, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    show i - 8 < 32 by omega, show i - 16 < 32 by omega, show i - 24 < 32 by omega]
  rw [show w.toBitVec.getLsbD i = w.toNat.testBit i by
        simp [BitVec.getLsbD, UInt32.toNat_toBitVec]]
  rw [show (256 : Nat) = 2 ^ 8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases h8 : i < 8
  · have b : i < 16 := by omega
    have c : i < 24 := by omega
    simp [h8, b, c]
  · by_cases h16 : i < 16
    · have a2 : i - 8 < 8 := by omega
      have c : i < 24 := by omega
      simp [h8, h16, a2, c, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · have a2 : ¬ i - 8 < 8 := by omega
        have b2 : i - 16 < 8 := by omega
        simp [h8, h16, h24, a2, b2, show 16 + (i - 16) = i by omega]
      · have a2 : ¬ i - 8 < 8 := by omega
        have b2 : ¬ i - 16 < 8 := by omega
        have c2 : i - 24 < 8 := by omega
        simp [h8, h16, h24, a2, b2, c2, show 24 + (i - 24) = i by omega]

theorem encodeCoverHdr_length (nOut nEntries : Nat) :
    (encodeCoverHdr nOut nEntries).length = 8 := rfl

theorem rdU32At_encodeCoverHdr_0 (nOut nEntries : Nat) :
    rdU32At (encodeCoverHdr nOut nEntries) 0 = UInt32.ofNat nOut := by
  unfold encodeCoverHdr
  rw [rdU32At_append_left (by simp [u32ToLEBytes]), rdU32At_u32ToLEBytes]

theorem rdU32At_encodeCoverHdr_4 (nOut nEntries : Nat) :
    rdU32At (encodeCoverHdr nOut nEntries) 4 = UInt32.ofNat nEntries := by
  unfold encodeCoverHdr
  have h4 : (u32ToLEBytes (UInt32.ofNat nOut)).length = 4 := rfl
  rw [← h4, show (u32ToLEBytes (UInt32.ofNat nOut)).length =
    (u32ToLEBytes (UInt32.ofNat nOut)).length + 0 from rfl,
    rdU32At_append_right (by simp [u32ToLEBytes]), rdU32At_u32ToLEBytes]

/-! ## 2. Exact Byte Layout Bridge for `CEC2` (`parseCecProb`) -/

private theorem rd32List_5_iff {bs : List UInt8} {hdr : Array UInt32} {pos : Nat} :
    rd32List bs 5 0 #[] = some (hdr, pos) ↔
      20 ≤ bs.length ∧ pos = 20 ∧
      hdr = #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16] := by
  constructor
  · intro h
    dsimp only [rd32List] at h
    cases h0 : rd32LE bs 0 with
    | none => simp [h0] at h
    | some r0 =>
      rcases r0 with ⟨w0, p0⟩; simp only [h0] at h
      obtain ⟨_, rfl, rfl⟩ := rd32LE_some_iff.mp h0
      cases h1 : rd32LE bs 4 with
      | none => simp [h1] at h
      | some r1 =>
        rcases r1 with ⟨w1, p1⟩; simp only [h1] at h
        obtain ⟨_, rfl, rfl⟩ := rd32LE_some_iff.mp h1
        cases h2 : rd32LE bs 8 with
        | none => simp [h2] at h
        | some r2 =>
          rcases r2 with ⟨w2, p2⟩; simp only [h2] at h
          obtain ⟨_, rfl, rfl⟩ := rd32LE_some_iff.mp h2
          cases h3 : rd32LE bs 12 with
          | none => simp [h3] at h
          | some r3 =>
            rcases r3 with ⟨w3, p3⟩; simp only [h3] at h
            obtain ⟨_, rfl, rfl⟩ := rd32LE_some_iff.mp h3
            cases h4 : rd32LE bs 16 with
            | none => simp [h4] at h
            | some r4 =>
              rcases r4 with ⟨w4, p4⟩; simp only [h4] at h
              obtain ⟨hlen, rfl, rfl⟩ := rd32LE_some_iff.mp h4
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              exact ⟨hlen, h.2.symm, h.1.symm⟩
  · rintro ⟨hlen, rfl, rfl⟩
    dsimp only [rd32List]
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    rw [rd32LE_eq_rdU32At (by omega)]; rfl

private theorem parseGates_spec_len (bs : List UInt8) (nPi total : Nat) :
    ∀ (rem idx pos : Nat) (acc : Array (UInt32 × UInt32)) (gates : Array (UInt32 × UInt32))
      (pos' : Nat),
      idx + rem = total →
      acc.size = idx →
      pos = 20 + 8 * idx →
      pos ≤ bs.length →
      (∀ i (hi : i < acc.size),
        acc[i]'hi = (rdU32At bs (20 + 8 * i), rdU32At bs (20 + 8 * i + 4))) →
      parseGates bs nPi total pos idx acc = some (gates, pos') →
      20 + 8 * total ≤ bs.length ∧ pos' = 20 + 8 * total ∧ gates.size = total ∧
      (∀ i (hi : i < gates.size),
        gates[i]'hi = (rdU32At bs (20 + 8 * i), rdU32At bs (20 + 8 * i + 4))) ∧
      (∀ i, idx ≤ i → i < total →
        (rdU32At bs (20 + 8 * i) >>> 1).toNat < nPi + 1 + i ∧
        (rdU32At bs (20 + 8 * i + 4) >>> 1).toNat < nPi + 1 + i) := by
  intro rem
  induction rem with
  | zero =>
    intro idx pos acc gates pos' hrem hsz hpos hposLe hacc hpg
    have heq : idx = total := by omega
    subst heq
    unfold parseGates at hpg
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpg
    rcases hpg with ⟨rfl, rfl⟩
    exact ⟨by omega, hpos, hsz, fun i hi => hacc i hi, fun i h1 h2 => by omega⟩
  | succ rem ih =>
    intro idx pos acc gates pos' hrem hsz hpos hposLe hacc hpg
    unfold parseGates at hpg
    have hlt : idx < total := by omega
    simp only [hlt, ↓reduceIte] at hpg
    cases hl : rd32LE bs pos with
    | none => simp [hl] at hpg
    | some rl =>
      rcases rl with ⟨lhs, p1⟩; simp only [hl] at hpg
      obtain ⟨_, rfl, rfl⟩ := rd32LE_some_iff.mp hl
      cases hr : rd32LE bs (pos + 4) with
      | none => simp [hr] at hpg
      | some rr =>
        rcases rr with ⟨rhs, p2⟩; simp only [hr] at hpg
        obtain ⟨hrLe, rfl, rfl⟩ := rd32LE_some_iff.mp hr
        split at hpg
        · next hwf =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
          have hacc' : ∀ i (hi : i < (acc.push (rdU32At bs pos, rdU32At bs (pos + 4))).size),
              (acc.push (rdU32At bs pos, rdU32At bs (pos + 4)))[i]'hi =
                (rdU32At bs (20 + 8 * i), rdU32At bs (20 + 8 * i + 4)) := by
            intro i hi
            by_cases hlti : i < acc.size
            · rw [Array.getElem_push_lt hlti]; exact hacc i hlti
            · have heq : i = acc.size := by simp at hi; omega
              subst heq; rw [Array.getElem_push_eq]; simp [hpos, hsz]
          obtain ⟨hb, hp', hgsz, hget, hwfRest⟩ :=
            ih (idx + 1) (pos + 4 + 4)
              (acc.push (rdU32At bs pos, rdU32At bs (pos + 4))) gates pos'
              (by omega) (by simp [hsz]) (by omega) (by omega) hacc' hpg
          refine ⟨hb, hp', hgsz, hget, fun i hge hi => ?_⟩
          by_cases heq : i = idx
          · subst heq; simpa [hpos] using hwf
          · exact hwfRest i (by omega) hi
        · simp at hpg

private theorem parseGates_of_layout (bs : List UInt8) (nPi total : Nat)
    (hlen : 20 + 8 * total ≤ bs.length)
    (hwf : ∀ i < total,
      (rdU32At bs (20 + 8 * i) >>> 1).toNat < nPi + 1 + i ∧
      (rdU32At bs (20 + 8 * i + 4) >>> 1).toNat < nPi + 1 + i) :
    ∀ (rem idx : Nat) (acc : Array (UInt32 × UInt32)),
      idx + rem = total → acc.size = idx →
      ∃ gates, parseGates bs nPi total (20 + 8 * idx) idx acc = some (gates, 20 + 8 * total) := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc hrem _
    have heq : idx = total := by omega
    subst heq; unfold parseGates; simp
  | succ rem ih =>
    intro idx acc hrem hsz
    unfold parseGates
    have hlt : idx < total := by omega
    simp only [hlt, ↓reduceIte]
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    have hwi := hwf idx hlt
    simp only [hwi.1, hwi.2, decide_true, Bool.and_self, ↓reduceIte]
    have hp : 20 + 8 * idx + 4 + 4 = 20 + 8 * (idx + 1) := by omega
    rw [hp]
    exact ih (idx + 1) (acc.push (rdU32At bs (20 + 8 * idx), rdU32At bs (20 + 8 * idx + 4)))
      (by omega) (by simp [hsz])

private theorem parseOutPairs_spec (bs : List UInt8) (origLen basePos : Nat) :
    ∀ (rem pos : Nat) (acc outs : List (UInt32 × UInt32)) (pos' : Nat),
      pos = basePos + 8 * acc.length →
      pos ≤ bs.length →
      (∀ k (hk : k < acc.length),
        acc.reverse[k]'(by simp [hk]) =
          (rdU32At bs (basePos + 8 * k), rdU32At bs (basePos + 8 * k + 4))) →
      parseOutPairs bs origLen rem pos acc = some (outs, pos') →
      basePos + 8 * (acc.length + rem) ≤ bs.length ∧
      pos' = basePos + 8 * (acc.length + rem) ∧
      outs.length = acc.length + rem ∧
      ∀ k (hk : k < outs.length),
        outs[k]'hk = (rdU32At bs (basePos + 8 * k), rdU32At bs (basePos + 8 * k + 4)) := by
  intro rem
  induction rem with
  | zero =>
    intro pos acc outs pos' hpos hle hacc hp
    simp only [parseOutPairs, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, by simp, fun k hk => hacc k (by simpa using hk)⟩
  | succ rem ih =>
    intro pos acc outs pos' hpos hle hacc hp
    unfold parseOutPairs at hp
    cases hl : rd32LE bs pos with
    | none => simp [hl] at hp
    | some rl =>
      rcases rl with ⟨lhs, p1⟩; simp only [hl] at hp
      obtain ⟨_, rfl, rfl⟩ := rd32LE_some_iff.mp hl
      cases hr : rd32LE bs (pos + 4) with
      | none => simp [hr] at hp
      | some rr =>
        rcases rr with ⟨rhs, p2⟩; simp only [hr] at hp
        obtain ⟨hrLe, rfl, rfl⟩ := rd32LE_some_iff.mp hr
        split at hp
        · next _ =>
          let acc' := (rdU32At bs pos, rdU32At bs (pos + 4)) :: acc
          have hacc' : ∀ k (hk : k < acc'.length),
              acc'.reverse[k]'(by simp [hk]) =
                (rdU32At bs (basePos + 8 * k), rdU32At bs (basePos + 8 * k + 4)) := by
            intro k hk
            have hk' : k < (acc.reverse ++ [(rdU32At bs pos, rdU32At bs (pos + 4))]).length := by
              simpa [acc'] using hk
            have hrev : acc'.reverse[k]'(by simp [hk]) =
                (acc.reverse ++ [(rdU32At bs pos, rdU32At bs (pos + 4))])[k]'hk' := by
              simp [acc']
            rw [hrev]
            by_cases hlt : k < acc.length
            · rw [List.getElem_append_left (by simp [hlt])]; exact hacc k hlt
            · have heq : k = acc.length := by
                have hlen1 : acc'.length = acc.length + 1 := rfl
                omega
              subst heq
              rw [List.getElem_append_right (by simp)]
              simp [hpos]
          have hrec := ih (pos + 4 + 4) acc' outs pos' (by dsimp [acc']; omega) (by omega) hacc' hp
          dsimp [acc'] at hrec
          exact ⟨by omega, by omega, by omega, hrec.2.2.2⟩
        · simp at hp

private theorem parseOutPairs_of_layout (bs : List UInt8) (origLen basePos total : Nat)
    (hlen : basePos + 8 * total ≤ bs.length)
    (hbd : ∀ k < total,
      (rdU32At bs (basePos + 8 * k) >>> 1).toNat < origLen ∧
      (rdU32At bs (basePos + 8 * k + 4) >>> 1).toNat < origLen) :
    ∀ (rem : Nat) (acc : List (UInt32 × UInt32)),
      acc.length + rem = total →
      ∃ outs, parseOutPairs bs origLen rem (basePos + 8 * acc.length) acc =
        some (outs, basePos + 8 * total) := by
  intro rem
  induction rem with
  | zero =>
    intro acc heq
    have hlenA : acc.length = total := by omega
    exact ⟨acc.reverse, by rw [hlenA]; rfl⟩
  | succ rem ih =>
    intro acc heq
    unfold parseOutPairs
    have hlt : acc.length < total := by omega
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    rw [rd32LE_eq_rdU32At (by omega)]; dsimp only
    have hbk := hbd acc.length hlt
    simp only [hbk.1, hbk.2, decide_true, Bool.and_self, ↓reduceIte]
    have hp : basePos + 8 * acc.length + 4 + 4 =
        basePos + 8 * ((rdU32At bs (basePos + 8 * acc.length),
          rdU32At bs (basePos + 8 * acc.length + 4)) :: acc).length := by simp; omega
    rw [hp]
    exact ih _ (by simp; omega)

/-- Byte-level layout extracted from any passing `parseCecProb bs = some p`. -/
structure CecProbLayout (bs : List UInt8) (p : CecProb) : Prop where
  len_ge_20 : 20 ≤ bs.length
  magic_eq : rdU32At bs 0 = cec2Magic
  ver_eq : rdU32At bs 4 = cec2Version
  nPi_eq : (rdU32At bs 8).toNat = p.orig.A
  nGates_eq : (rdU32At bs 12).toNat = p.orig.nodes.size
  nOut_eq : (rdU32At bs 16).toNat = p.outs.length
  orig_bd : p.orig.A + 1 + p.orig.nodes.size < cecMaxNodes
  outs_ne : 1 ≤ p.outs.length
  outs_le : p.outs.length ≤ cecMaxOut
  len_eq : bs.length = 20 + 8 * p.orig.nodes.size + 8 * p.outs.length
  orig_wf : p.orig.Wf
  gates_eq : ∀ i (hi : i < p.orig.nodes.size),
    p.orig.nodes[i]'hi = (rdU32At bs (20 + 8 * i), rdU32At bs (20 + 8 * i + 4))
  outs_eq : ∀ k (hk : k < p.outs.length),
    p.outs[k]'hk = (rdU32At bs (20 + 8 * p.orig.nodes.size + 8 * k),
      rdU32At bs (20 + 8 * p.orig.nodes.size + 8 * k + 4))

theorem parseCecProb_layout {bs : List UInt8} {p : CecProb} (hp : parseCecProb bs = some p) :
    CecProbLayout bs p := by
  unfold parseCecProb at hp
  cases hhdr : rd32List bs 5 0 #[] with
  | none => simp [hhdr] at hp
  | some hr =>
    rcases hr with ⟨hdr, pos0⟩; simp only [hhdr] at hp
    obtain ⟨h20, rfl, rfl⟩ := rd32List_5_iff.mp hhdr
    have h0 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 0 0 =
      rdU32At bs 0 := rfl
    have h1 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 1 0 =
      rdU32At bs 4 := rfl
    have h2 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 2 0 =
      rdU32At bs 8 := rfl
    have h3 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 3 0 =
      rdU32At bs 12 := rfl
    have h4 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 4 0 =
      rdU32At bs 16 := rfl
    simp only [h0, h1, h2, h3, h4] at hp
    split at hp
    · next hchk =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hmag, hver⟩, hnodes⟩, hne⟩, hle⟩ := hchk
      cases hg : parseGates bs (rdU32At bs 8).toNat (rdU32At bs 12).toNat 20 0 #[] with
      | none => simp [hg] at hp
      | some gr =>
        rcases gr with ⟨gates, pos1⟩; simp only [hg] at hp
        obtain ⟨hgLe, rfl, hgsz, hgetG, hwfG⟩ :=
          parseGates_spec_len bs (rdU32At bs 8).toNat (rdU32At bs 12).toNat
            (rdU32At bs 12).toNat 0 20 #[] gates pos1
            (by omega) rfl rfl h20 (fun _ hi => absurd hi (by simp)) hg
        cases ho : parseOutPairs bs ((rdU32At bs 8).toNat + 1 + (rdU32At bs 12).toNat)
            (rdU32At bs 16).toNat (20 + 8 * (rdU32At bs 12).toNat) [] with
        | none => simp [ho] at hp
        | some or_ =>
          rcases or_ with ⟨outs, pos2⟩; simp only [ho] at hp
          obtain ⟨hoLe, rfl, hosz, hgetO⟩ :=
            parseOutPairs_spec bs ((rdU32At bs 8).toNat + 1 + (rdU32At bs 12).toNat)
              (20 + 8 * (rdU32At bs 12).toNat) (rdU32At bs 16).toNat
              (20 + 8 * (rdU32At bs 12).toNat) [] outs pos2
              (by simp) hgLe (fun _ hk => absurd hk (by simp)) ho
          split at hp
          · next hlenEq =>
            simp only [beq_iff_eq] at hlenEq
            simp only [Option.some.injEq] at hp
            subst hp
            have hosz' : outs.length = (rdU32At bs 16).toNat := by simpa using hosz
            refine ⟨h20, hmag, hver, rfl, hgsz.symm, hosz'.symm,
              by simpa [hgsz] using hnodes, by simpa [hosz'] using hne,
              by simpa [hosz'] using hle, by dsimp; simp at hlenEq; omega, ?_,
              fun i hi => hgetG i hi, fun k hk => by rw [hgetO k hk, hgsz]⟩
            intro i hi
            have hgi := hgetG i hi
            have hwi := hwfG i (Nat.zero_le _) (by simpa [hgsz] using hi)
            rw [hgi]; exact hwi
          · simp at hp
    · simp at hp

theorem parseCecProb_of_layout {bs : List UInt8} {nPi nGates nOut : Nat}
    (h20 : 20 ≤ bs.length)
    (hmag : rdU32At bs 0 = cec2Magic) (hver : rdU32At bs 4 = cec2Version)
    (hPi : (rdU32At bs 8).toNat = nPi) (hG : (rdU32At bs 12).toNat = nGates)
    (hO : (rdU32At bs 16).toNat = nOut)
    (hnodes : nPi + 1 + nGates < cecMaxNodes)
    (hne : 1 ≤ nOut) (hle : nOut ≤ cecMaxOut)
    (hlen : bs.length = 20 + 8 * nGates + 8 * nOut)
    (hwf : ∀ i < nGates,
      (rdU32At bs (20 + 8 * i) >>> 1).toNat < nPi + 1 + i ∧
      (rdU32At bs (20 + 8 * i + 4) >>> 1).toNat < nPi + 1 + i)
    (houtBd : ∀ k < nOut,
      (rdU32At bs (20 + 8 * nGates + 8 * k) >>> 1).toNat < nPi + 1 + nGates ∧
      (rdU32At bs (20 + 8 * nGates + 8 * k + 4) >>> 1).toNat < nPi + 1 + nGates) :
    ∃ p, parseCecProb bs = some p ∧ CecProbLayout bs p := by
  obtain ⟨gates, hgates⟩ :=
    parseGates_of_layout bs nPi nGates (by omega) hwf nGates 0 #[] (by omega) rfl
  obtain ⟨outs, houts⟩ :=
    parseOutPairs_of_layout bs (nPi + 1 + nGates) (20 + 8 * nGates) nOut (by omega) houtBd
      nOut [] (by simp)
  have hparse : parseCecProb bs = some { orig := { A := nPi, nodes := gates }, outs := outs } := by
    unfold parseCecProb
    have hhdr := (rd32List_5_iff (bs := bs)).mpr ⟨h20, rfl, rfl⟩
    rw [hhdr]
    have h0 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 0 0 =
      rdU32At bs 0 := rfl
    have h1 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 1 0 =
      rdU32At bs 4 := rfl
    have h2 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 2 0 =
      rdU32At bs 8 := rfl
    have h3 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 3 0 =
      rdU32At bs 12 := rfl
    have h4 : #[rdU32At bs 0, rdU32At bs 4, rdU32At bs 8, rdU32At bs 12, rdU32At bs 16].getD 4 0 =
      rdU32At bs 16 := rfl
    simp only [h0, h1, h2, h3, h4]
    simp only [hmag, hver, hPi, hG, hO, hnodes, hne, hle,
      beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    have h20eq : (20 : Nat) = 20 + 8 * 0 := rfl
    rw [h20eq, hgates]
    dsimp only
    have hOeq : 20 + 8 * nGates = 20 + 8 * nGates + 8 * ([] : List (UInt32 × UInt32)).length := by
      simp
    rw [hOeq, houts]
    simp [hlen]
  exact ⟨_, hparse, parseCecProb_layout hparse⟩

/-! ## 3. Native `TrimWitnessOk`, `MaskCoverOk`, and Soundness (`<= std3`) -/

/-- Lift a shard node ID back to the full miter using the flat little-endian `witBs` table. -/
@[expose] def liftNodeRaw (nPi : Nat) (witBs : List UInt8) (nd : Nat) : Nat :=
  if nd ≤ nPi then nd else nPi + 1 + (rdU32At witBs (4 * (nd - (nPi + 1)))).toNat

/-- Lift a shard literal back to the full miter using `liftNodeRaw`. -/
@[expose] def liftLitRaw (nPi : Nat) (witBs : List UInt8) (l : UInt32) : UInt32 :=
  UInt32.ofNat (2 * liftNodeRaw nPi witBs (l >>> 1).toNat) ||| (l &&& 1)

private theorem u32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt hn

private theorem u32_two_mul_or_and1_lsr1 {n : Nat} {l : UInt32} (h2n : 2 * n < 2 ^ 32) :
    ((UInt32.ofNat (2 * n) ||| (l &&& 1)) >>> 1).toNat = n := by
  have hl1 : (l &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  have heq : (UInt32.ofNat (2 * n) ||| (l &&& 1)).toNat = 2 * n + (l &&& 1).toNat := by
    rw [UInt32.toNat_or, u32_ofNat_toNat_lt h2n]
    have hsh : 2 * n = n <<< 1 := by rw [Nat.shiftLeft_eq]; omega
    rw [hsh, Nat.shiftLeft_add_eq_or_of_lt hl1]
  rw [UInt32.toNat_shiftRight, heq]; simp; omega

private theorem u32_two_mul_or_and1_and1 {n : Nat} {l : UInt32} (h2n : 2 * n < 2 ^ 32) :
    ((UInt32.ofNat (2 * n) ||| (l &&& 1)) &&& 1) = (l &&& 1) := by
  have hl1 : (l &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have heq : (UInt32.ofNat (2 * n) ||| (l &&& 1)).toNat = 2 * n + (l &&& 1).toNat := by
    rw [UInt32.toNat_or, u32_ofNat_toNat_lt h2n]
    have hsh : 2 * n = n <<< 1 := by rw [Nat.shiftLeft_eq]; omega
    rw [hsh, Nat.shiftLeft_add_eq_or_of_lt hl1]
  change ((UInt32.ofNat (2 * n) ||| (l &&& 1)) &&& 1).toNat = (l &&& 1).toNat
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, heq, Nat.and_one_is_mod]; omega

/-- Semantic postcondition of `check_trim_witness` when returning `1#64`:
for any full miter `origProb` parsed from `origBs`, `subBs` parses to a well-formed `subProb`,
`witBs` has exact size `4 * nSubGates + 4 * nSubOut`, and every output index `ok` in the suffix
`outIdxs` is `< origProb.outs.length` and has a matching output `q ∈ subProb.outs` with identical
`Aig.evalLit` semantics for every PI assignment `ρ`. -/
@[expose] def TrimWitnessOk (origBs subBs witBs : List UInt8) : Prop :=
  ∀ origProb, parseCecProb origBs = some origProb →
    ∃ subProb, parseCecProb subBs = some subProb ∧
      witBs.length = 4 * subProb.orig.nodes.size + 4 * subProb.outs.length ∧
      let outIdxs := parseU32List (witBs.drop (4 * subProb.orig.nodes.size))
      outIdxs.length = subProb.outs.length ∧
      ∀ k (hk : k < outIdxs.length),
        ∃ hok : outIdxs[k]'hk < origProb.outs.length,
        ∃ q ∈ subProb.outs, ∀ ρ : Nat → Bool,
          subProb.orig.evalLit ρ q.1 =
            origProb.orig.evalLit ρ (origProb.outs[outIdxs[k]'hk]'hok).1 ∧
          subProb.orig.evalLit ρ q.2 =
            origProb.orig.evalLit ρ (origProb.outs[outIdxs[k]'hk]'hok).2

/-- Pure soundness bridge from the flat loop invariants checked by `check_trim_witness`
directly to `TrimWitnessOk`. -/
theorem trimWitnessRaw_sound {origBs subBs witBs : List UInt8}
    {nPi nOrigG nOrigO nSubG nSubO : Nat}
    (hSub20 : 20 ≤ subBs.length)
    (hSubMag : rdU32At subBs 0 = cec2Magic) (hSubVer : rdU32At subBs 4 = cec2Version)
    (hOrigPi : (rdU32At origBs 8).toNat = nPi) (hSubPi : (rdU32At subBs 8).toNat = nPi)
    (hOrigG : (rdU32At origBs 12).toNat = nOrigG)
    (hOrigO : (rdU32At origBs 16).toNat = nOrigO)
    (hSubG : (rdU32At subBs 12).toNat = nSubG)
    (hSubO : (rdU32At subBs 16).toNat = nSubO)
    (hOrigNodes : nPi + 1 + nOrigG < cecMaxNodes)
    (hSubNodes : nPi + 1 + nSubG < cecMaxNodes)
    (hSubONe : 1 ≤ nSubO) (hSubOLe : nSubO ≤ cecMaxOut)
    (hSubLen : subBs.length = 20 + 8 * nSubG + 8 * nSubO)
    (hWitLen : witBs.length = 4 * nSubG + 4 * nSubO)
    (hGates : ∀ i < nSubG,
      let oi := (rdU32At witBs (4 * i)).toNat
      let sl := rdU32At subBs (20 + 8 * i)
      let sr := rdU32At subBs (20 + 8 * i + 4)
      oi < nOrigG ∧
      (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
      liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
      liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4))
    (hOuts : ∀ k < nSubO,
      let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
      let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
      let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
      ok < nOrigO ∧
      (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
      liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
      liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)) :
    TrimWitnessOk origBs subBs witBs := by
  intro origProb hOrigParse
  have hOL := parseCecProb_layout hOrigParse
  have hPiEq : origProb.orig.A = nPi := by rw [← hOL.nPi_eq, hOrigPi]
  have hGEq : origProb.orig.nodes.size = nOrigG := by rw [← hOL.nGates_eq, hOrigG]
  have hOEq : origProb.outs.length = nOrigO := by rw [← hOL.nOut_eq, hOrigO]
  obtain ⟨subProb, hSubParse, hSL⟩ :=
    parseCecProb_of_layout hSub20 hSubMag hSubVer hSubPi hSubG hSubO hSubNodes hSubONe hSubOLe
      hSubLen (fun i hi => ⟨(hGates i hi).2.1, (hGates i hi).2.2.1⟩)
      (fun k hk => ⟨(hOuts k hk).2.1, (hOuts k hk).2.2.1⟩)
  have hSPi : subProb.orig.A = nPi := by rw [← hSL.nPi_eq, hSubPi]
  have hSG : subProb.orig.nodes.size = nSubG := by rw [← hSL.nGates_eq, hSubG]
  have hSO : subProb.outs.length = nSubO := by rw [← hSL.nOut_eq, hSubO]
  have hNodeEval : ∀ (ρ : Nat → Bool) (nd : Nat), nd < nPi + 1 + nSubG →
      subProb.orig.evalNode ρ nd = origProb.orig.evalNode ρ (liftNodeRaw nPi witBs nd) := by
    intro ρ nd
    induction nd using Nat.strongRecOn with
    | ind nd ih =>
      intro hnd
      by_cases h0 : nd = 0
      · subst h0; simp [liftNodeRaw, Aig.evalNode_zero]
      · by_cases ha : nd ≤ nPi
        · simp only [liftNodeRaw, ha, ↓reduceIte]
          rw [Aig.evalNode_atom subProb.orig ρ (by omega) (by omega),
              Aig.evalNode_atom origProb.orig ρ (by omega) (by omega)]
        · let r := nd - (nPi + 1)
          have hr : r < nSubG := by omega
          have hgr := hGates r hr
          let oi := (rdU32At witBs (4 * r)).toNat
          have hoi : oi < origProb.orig.nodes.size := by rw [hGEq]; exact hgr.1
          have hln : liftNodeRaw nPi witBs nd = origProb.orig.A + 1 + oi := by
            unfold liftNodeRaw; simp only [ha, ↓reduceIte]; rw [hPiEq]
          have hndSub : nd = subProb.orig.A + 1 + r := by omega
          rw [hln, hndSub, Aig.evalNode_gate hSL.orig_wf ρ (by omega),
              Aig.evalNode_gate hOL.orig_wf ρ hoi]
          have hsubG := hSL.gates_eq r (by omega)
          have horigG := hOL.gates_eq oi hoi
          rw [hsubG, horigG]
          have hlit : ∀ l : UInt32, (l >>> 1).toNat < nPi + 1 + r →
              subProb.orig.evalLit ρ l = origProb.orig.evalLit ρ (liftLitRaw nPi witBs l) := by
            intro l hl
            have hlnLt : liftNodeRaw nPi witBs (l >>> 1).toNat < nPi + 1 + nOrigG := by
              unfold liftNodeRaw
              split
              · omega
              · have := (hGates ((l >>> 1).toNat - (nPi + 1)) (by omega)).1; omega
            have h2lt : 2 * liftNodeRaw nPi witBs (l >>> 1).toNat < 2 ^ 32 := by
              unfold cecMaxNodes at hOrigNodes; omega
            unfold liftLitRaw Aig.evalLit
            rw [u32_two_mul_or_and1_lsr1 h2lt, u32_two_mul_or_and1_and1 h2lt,
                ih _ (by omega) (by omega)]
          rw [hlit _ hgr.2.1, hlit _ hgr.2.2.1, hgr.2.2.2.1, hgr.2.2.2.2]
  have hLitEval : ∀ (ρ : Nat → Bool) (l : UInt32), (l >>> 1).toNat < nPi + 1 + nSubG →
      subProb.orig.evalLit ρ l = origProb.orig.evalLit ρ (liftLitRaw nPi witBs l) := by
    intro ρ l hl
    have hlnLt : liftNodeRaw nPi witBs (l >>> 1).toNat < nPi + 1 + nOrigG := by
      unfold liftNodeRaw
      split
      · omega
      · have := (hGates ((l >>> 1).toNat - (nPi + 1)) (by omega)).1; omega
    have h2lt : 2 * liftNodeRaw nPi witBs (l >>> 1).toNat < 2 ^ 32 := by
      unfold cecMaxNodes at hOrigNodes; omega
    unfold liftLitRaw Aig.evalLit
    rw [u32_two_mul_or_and1_lsr1 h2lt, u32_two_mul_or_and1_and1 h2lt, hNodeEval ρ _ hl]
  refine ⟨subProb, hSubParse, by rw [hSG, hSO]; exact hWitLen, ?_, ?_⟩
  · simp [parseU32List_length, hSG, hSO, hWitLen]
  · intro k hk
    have hkSub : k < nSubO := by
      simp [parseU32List_length, hSG, hWitLen] at hk; omega
    have hidxEq : (parseU32List (witBs.drop (4 * subProb.orig.nodes.size)))[k]'hk =
        (rdU32At witBs (4 * nSubG + 4 * k)).toNat := by
      rw [parseU32List_getElem, hSG, rdU32At_drop (by omega)]
    have hokSpec := hOuts k hkSub
    have hokLt : (parseU32List (witBs.drop (4 * subProb.orig.nodes.size)))[k]'hk <
        origProb.outs.length := by rw [hidxEq, hOEq]; exact hokSpec.1
    refine ⟨hokLt, subProb.outs[k]'(by omega), List.getElem_mem (by omega), fun ρ => ?_⟩
    have hsq := hSL.outs_eq k (by omega)
    have hop := hOL.outs_eq _ hokLt
    let outIdx := (parseU32List (witBs.drop (4 * subProb.orig.nodes.size)))[k]'hk
    have hop' : origProb.outs[outIdx]'hokLt =
        (rdU32At origBs (20 + 8 * nOrigG + 8 * (rdU32At witBs (4 * nSubG + 4 * k)).toNat),
         rdU32At origBs (20 + 8 * nOrigG + 8 * (rdU32At witBs (4 * nSubG + 4 * k)).toNat + 4)) := by
      rw [hop, hGEq, hidxEq]
    rw [hsq, hop', hSG]
    exact ⟨by rw [hLitEval ρ _ hokSpec.2.1, hokSpec.2.2.2.1],
           by rw [hLitEval ρ _ hokSpec.2.2.1, hokSpec.2.2.2.2]⟩

/-- Semantic postcondition of `check_mask_cover` when returning `1#64`:
header `[nOut:u32, nEntries:u32]` is well-formed (`nOut ≤ cecMaxOut`, exact length `8 + 4 * nEnt`)
and every `0 ≤ j < nOut` occurs in `parseU32List (coverBs.drop 8)`. -/
@[expose] def MaskCoverOk (coverBs : List UInt8) : Prop :=
  8 ≤ coverBs.length ∧
  let nOut := (rdU32At coverBs 0).toNat
  let nEntries := (rdU32At coverBs 4).toNat
  nOut ≤ cecMaxOut ∧
  coverBs.length = 8 + 4 * nEntries ∧
  ∀ j < nOut, j ∈ parseU32List (coverBs.drop 8)

/-! ## 4. End-to-End Compositional `MiterEquiv` & `TraceEquiv` Theorems (`<= std3`) -/

/-- One shard witness tuple `(subBs, origIdxBs, outIdxsBs)` where `subBs` is a `CEC2` buffer and
`origIdxBs` / `outIdxsBs` are tightly packed little-endian `u32` arrays. -/
structure NativeShardEntry where
  subBs     : List UInt8
  origIdxBs : List UInt8
  outIdxsBs : List UInt8

/-- End-to-end native COI-trim + coverage composition (`<= std3`):
combines per-shard `TrimWitnessOk` + `MaskCoverOk` over the `O(k)` symbolic concatenation of
`outIdxsBs` + per-shard `MiterEquiv` into full `MiterEquiv origProb.toMiter` via
`MiterEquiv.of_remap_cover`. -/
theorem miterEquiv_of_native_trim_cover
    {origBs : List UInt8} {origProb : CecProb}
    (hOrig : parseCecProb origBs = some origProb)
    (shards : List NativeShardEntry)
    (hAlign : ∀ s ∈ shards, s.outIdxsBs.length % 4 = 0)
    (hOrigIdxLen : ∀ s ∈ shards, ∀ subProb,
      parseCecProb s.subBs = some subProb → s.origIdxBs.length = 4 * subProb.orig.nodes.size)
    (hTrim : ∀ s ∈ shards, TrimWitnessOk origBs s.subBs (s.origIdxBs ++ s.outIdxsBs))
    (hCover : MaskCoverOk
      (encodeCoverHdr origProb.outs.length ((shards.map (·.outIdxsBs)).flatten.length / 4) ++
        (shards.map (·.outIdxsBs)).flatten))
    (hShards : ∀ s ∈ shards, ∀ subProb,
      parseCecProb s.subBs = some subProb → MiterEquiv subProb.toMiter) :
    MiterEquiv origProb.toMiter := by
  have hOL := parseCecProb_layout hOrig
  have hNOutLt : origProb.outs.length < 2 ^ 32 := by
    have := hOL.outs_le; unfold cecMaxOut at this; omega
  have hDrop :
      (encodeCoverHdr origProb.outs.length ((shards.map (·.outIdxsBs)).flatten.length / 4) ++
        (shards.map (·.outIdxsBs)).flatten).drop 8 = (shards.map (·.outIdxsBs)).flatten := by
    simpa [encodeCoverHdr_length] using
      List.drop_left' (encodeCoverHdr_length origProb.outs.length
        ((shards.map (·.outIdxsBs)).flatten.length / 4))
  have hRd0 :
      (rdU32At (encodeCoverHdr origProb.outs.length
          ((shards.map (·.outIdxsBs)).flatten.length / 4) ++
          (shards.map (·.outIdxsBs)).flatten) 0).toNat = origProb.outs.length := by
    rw [rdU32At_append_left (by rw [encodeCoverHdr_length]; decide),
        rdU32At_encodeCoverHdr_0, u32_ofNat_toNat_lt hNOutLt]
  have hCovAll : ∀ j < origProb.outs.length,
      j ∈ ((shards.map (·.outIdxsBs)).map parseU32List).flatten := by
    intro j hj
    have hmem := hCover.2.2.2 j (by rw [hRd0]; exact hj)
    rw [hDrop, parseU32List_flatten _ (by
      intro b hb; rcases List.mem_map.mp hb with ⟨s, hs, rfl⟩; exact hAlign s hs)] at hmem
    exact hmem
  intro ρ p hp
  rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
  have hmem := hCovAll j hj
  rcases List.mem_flatten.mp hmem with ⟨idxs, hidxsMem, hjMem⟩
  rcases List.mem_map.mp hidxsMem with ⟨ob, hobMem, rfl⟩
  rcases List.mem_map.mp hobMem with ⟨s, hsMem, rfl⟩
  obtain ⟨subProb, hSubParse, _, _, hOutAgree⟩ := hTrim s hsMem origProb hOrig
  have hOrigLen := hOrigIdxLen s hsMem subProb hSubParse
  have hWitDrop :
      (s.origIdxBs ++ s.outIdxsBs).drop (4 * subProb.orig.nodes.size) = s.outIdxsBs := by
    rw [← hOrigLen]; exact List.drop_left
  rcases List.mem_iff_getElem.mp hjMem with ⟨k, hk, hjk⟩
  have hk' : k < (parseU32List ((s.origIdxBs ++ s.outIdxsBs).drop
      (4 * subProb.orig.nodes.size))).length := by rw [hWitDrop]; exact hk
  obtain ⟨hok, q, hqMem, hAgree⟩ := hOutAgree k hk'
  have hMeq := hShards s hsMem subProb hSubParse ρ q hqMem
  have hag := hAgree ρ
  have hidxEq : (parseU32List ((s.origIdxBs ++ s.outIdxsBs).drop
      (4 * subProb.orig.nodes.size)))[k]'hk' = j := by
    simpa [hWitDrop] using hjk
  have hOpEq : origProb.outs[(parseU32List ((s.origIdxBs ++ s.outIdxsBs).drop
      (4 * subProb.orig.nodes.size)))[k]'hk']'hok = origProb.outs[j]'hj := by
    congr 1
  rw [hOpEq] at hag
  dsimp only [CecProb.toMiter] at hMeq ⊢
  rw [← hag.1, ← hag.2]
  exact hMeq

/-- End-to-end infinite-horizon sequential `TraceEquiv` from native `ShardCover` + per-shard
`MiterEquiv` (`<= std3`). -/
theorem traceEquiv_of_native_trim_cover
    {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L)
    {origBs : List UInt8} {origProb : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some origProb)
    (hOrig : parseCecProb origBs = some origProb)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (shards : List NativeShardEntry)
    (hAlign : ∀ s ∈ shards, s.outIdxsBs.length % 4 = 0)
    (hOrigIdxLen : ∀ s ∈ shards, ∀ subProb,
      parseCecProb s.subBs = some subProb → s.origIdxBs.length = 4 * subProb.orig.nodes.size)
    (hTrim : ∀ s ∈ shards, TrimWitnessOk origBs s.subBs (s.origIdxBs ++ s.outIdxsBs))
    (hCover : MaskCoverOk
      (encodeCoverHdr origProb.outs.length ((shards.map (·.outIdxsBs)).flatten.length / 4) ++
        (shards.map (·.outIdxsBs)).flatten))
    (hShards : ∀ s ∈ shards, ∀ subProb,
      parseCecProb s.subBs = some subProb → MiterEquiv subProb.toMiter) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut
    (miterEquiv_of_native_trim_cover hOrig shards hAlign hOrigIdxLen hTrim hCover hShards)

/-! ## 5. Fast Runtime `ByteArray` Encoders for Native Dispatch -/

/-- Push a little-endian `UInt32` onto a `ByteArray`. -/
@[expose] def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  let ba := ba.push (UInt8.ofNat (w.toNat &&& 0xFF))
  let ba := ba.push (UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF))
  let ba := ba.push (UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF))
  ba.push (UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF))

/-- Encode an `Array Nat` as a tightly packed little-endian `u32` `ByteArray`. -/
@[expose] def encodeU32ArrayBA (xs : Array Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (4 * xs.size)
  for x in xs do ba := pushU32LE ba (UInt32.ofNat x)
  return ba

/-- Encode a `check_mask_cover` input buffer `[nOut:u32, totalEntries:u32, entries...]`. -/
@[expose] def encodeCoverBufBA (nOut : Nat) (entries : Array Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (8 + 4 * entries.size)
  ba := pushU32LE ba (UInt32.ofNat nOut)
  ba := pushU32LE ba (UInt32.ofNat entries.size)
  for x in entries do ba := pushU32LE ba (UInt32.ofNat x)
  return ba

end

end LeanQbe.T.Examples.Cec.ShardCoverNative
