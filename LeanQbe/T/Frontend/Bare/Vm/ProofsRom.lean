/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsPrim
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Bare.Vm.ProofsRom`: FrameCalc WP Proofs for `"BAR1"` ROM Validation & Search (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) all 8 ROM
functions of `barevm_module` directly against `Bare.Rom` (`encodeRom`/`decodeRom`/`romWfB`):
* `bare_enum_has_tag_wp`, `bare_union_find_tag_wp`, `bare_node_is_key_wp`
* `bare_check_enum_tags_wp`, `bare_check_union_arms_wp`, `bare_check_struct_fields_wp`
* `bare_rom_validate_node_wp`, `bare_rom_validate_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

/-! ## 1. `"BAR1"` ROM Byte-Layout & Accessor Lemmas (`<= std3`) -/

public theorem toBA_encodeRom (r : BareRom) : toBA (encodeRom r).data.toList = encodeRom r := by
  cases h : encodeRom r with
  | mk arr => cases arr with | mk l => rfl

public theorem encodeRom_toList_length (r : BareRom) :
    (encodeRom r).data.toList.length =
      24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size := by
  change (encodeRom r).size = _; rw [encodeRom_size]; rfl

public theorem rom_fit_bounds {r : BareRom} (hfit : (encodeRom r).size < 2 ^ 60) :
    24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size < 2 ^ 60 := by
  simpa only [encodeRom_size, romByteSize] using hfit

private theorem ba_append_assoc (a b c : ByteArray) : a ++ b ++ c = a ++ (b ++ c) :=
  ByteArray.append_assoc

private theorem encodeU8_size (x : UInt8) : (encodeU8 x).size = 1 := rfl
private theorem encodeU16_size (x : UInt16) : (encodeU16 x).size = 2 := rfl
private theorem encodeU32_size (x : UInt32) : (encodeU32 x).size = 4 := rfl
private theorem encodeU64_size (x : UInt64) : (encodeU64 x).size = 8 := rfl

private theorem encodeSeq_split {α : Type} (enc : α → ByteArray) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      encodeSeq enc xs =
        encodeSeq enc (xs.take i) ++ enc (xs[i]'hi) ++ encodeSeq enc (xs.drop (i + 1))
  | [], _, hi => by simp at hi
  | x :: rest, 0, _ => by simp [encodeSeq]
  | x :: rest, i + 1, hi => by
    simp only [encodeSeq, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ]
    rw [encodeSeq_split enc rest i (by simpa using hi)]
    simp only [ba_append_assoc]

private theorem decodeU8At_append_exact (x : UInt8) (bs0 bs1 : ByteArray) :
    decodeU8At (bs0 ++ encodeU8 x ++ bs1) bs0.size = some (x, bs0.size + 1) :=
  decodeU8At_encodeU8_append x bs0 bs1

private theorem decodeU16At_append_exact (x : UInt16) (bs0 bs1 : ByteArray) :
    decodeU16At (bs0 ++ encodeU16 x ++ bs1) bs0.size = some (x, bs0.size + 2) :=
  decodeU16At_encodeU16_append x bs0 bs1

private theorem decodeU32At_append_exact (x : UInt32) (bs0 bs1 : ByteArray) :
    decodeU32At (bs0 ++ encodeU32 x ++ bs1) bs0.size = some (x, bs0.size + 4) :=
  decodeU32At_encodeU32_append x bs0 bs1

private theorem decodeU64At_append_exact (x : UInt64) (bs0 bs1 : ByteArray) :
    decodeU64At (bs0 ++ encodeU64 x ++ bs1) bs0.size = some (x, bs0.size + 8) :=
  decodeU64At_encodeU64_append x bs0 bs1

private theorem decodeU8At_getElem {bs : ByteArray} {p : Nat} {x : UInt8}
    (h : decodeU8At bs p = some (x, p + 1)) :
    ∃ hp : p < bs.size, bs[p]'hp = x := by
  unfold decodeU8At decodeFixedLEAt at h
  by_cases hp : p < bs.size
  · simp only [hp, ↓reduceDIte] at h
    unfold decodeFixedLEAt at h
    simp only [show p + 1 ≤ bs.size by wnf_omega, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
      Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hp, by
      have h1 := h.1
      rw [UInt8.ofNat_toNat] at h1
      exact h1⟩
  · simp [hp] at h

public theorem romWf_sizes_lt (r : BareRom) (hwf : r.Wf) :
    0 < r.nodes.size ∧ r.nodes.size < 2 ^ 32 ∧ r.tags.size < 2 ^ 32 ∧
      r.fields.size < 2 ^ 32 ∧ romByteSize r < 2 ^ 32 := by
  unfold BareRom.Wf romWfB u32Limit at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact ⟨hwf.1.1.1.1.1.1, hwf.1.1.1.1.1.2, hwf.1.1.1.1.2, hwf.1.1.1.2, hwf.1.1.2⟩

public theorem encodeRom_header_nTypes (r : BareRom) :
    decodeU32At (encodeRom r) 4 = some (UInt32.ofNat r.nodes.size, 8) := by
  unfold encodeRom encodeRomHeader romHeaderOf
  have hsz : (encodeU32 bareRomMagic).size = 4 := encodeFixedLE_size 4 _
  have h := decodeU32At_encodeU32_append (UInt32.ofNat r.nodes.size) (encodeU32 bareRomMagic)
    (encodeU32 r.maxDepth ++ encodeU32 (UInt32.ofNat r.fields.size) ++
      encodeU32 (UInt32.ofNat r.tags.size) ++ encodeU32 (UInt32.ofNat (romByteSize r)) ++
      encodeSeq encodeRomNode r.nodes.toList ++ encodeSeq encodeU64 r.tags.toList ++
      encodeSeq encodeU32 r.fields.toList)
  rw [hsz] at h
  simpa only [ByteArray.append_assoc] using h

public theorem rom_node_off_toNat {tid : BitVec 64} (ht : tid.toNat < 2 ^ 32) :
    (24 + (tid <<< (4 : Nat))).toNat = 24 + 16 * tid.toNat := by wnf_omega

public theorem rom_node_off_add_toNat {tid : BitVec 64} {k : Nat}
    (ht : tid.toNat < 2 ^ 32) (hk : k ≤ 16) :
    (24 + (tid <<< (4 : Nat)) + BitVec.ofNat 64 k).toNat = 24 + 16 * tid.toNat + k := by wnf_omega

public theorem rom_node_addr (rom tid : BitVec 64) (ht : tid.toNat < 2 ^ 32) :
    rom + (24 + (tid <<< (4 : Nat))) = rom + BitVec.ofNat 64 (24 + 16 * tid.toNat) := by
  congr 1; wnf_omega

public theorem rom_node_field_addr (rom tid : BitVec 64) {k : Nat}
    (ht : tid.toNat < 2 ^ 32) (hk : k ≤ 16) :
    rom + (24 + (tid <<< (4 : Nat)) + BitVec.ofNat 64 k) =
      rom + BitVec.ofNat 64 (24 + 16 * tid.toNat + k) := by
  congr 1; wnf_omega

public theorem encodeRom_header_maxDepth (r : BareRom) :
    decodeU32At (encodeRom r) 8 = some (r.maxDepth, 12) := by
  unfold encodeRom encodeRomHeader romHeaderOf
  simpa [ByteArray.size_append, encodeU32_size, ba_append_assoc] using
    decodeU32At_append_exact r.maxDepth
      (encodeU32 bareRomMagic ++ encodeU32 (UInt32.ofNat r.nodes.size))
      (encodeU32 (UInt32.ofNat r.fields.size) ++ encodeU32 (UInt32.ofNat r.tags.size) ++
        encodeU32 (UInt32.ofNat (romByteSize r)) ++ encodeSeq encodeRomNode r.nodes.toList ++
        encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList)

public theorem encodeRom_header_nFields (r : BareRom) :
    decodeU32At (encodeRom r) 12 = some (UInt32.ofNat r.fields.size, 16) := by
  unfold encodeRom encodeRomHeader romHeaderOf
  simpa [ByteArray.size_append, encodeU32_size, ba_append_assoc] using
    decodeU32At_append_exact (UInt32.ofNat r.fields.size)
      (encodeU32 bareRomMagic ++ encodeU32 (UInt32.ofNat r.nodes.size) ++ encodeU32 r.maxDepth)
      (encodeU32 (UInt32.ofNat r.tags.size) ++ encodeU32 (UInt32.ofNat (romByteSize r)) ++
        encodeSeq encodeRomNode r.nodes.toList ++ encodeSeq encodeU64 r.tags.toList ++
        encodeSeq encodeU32 r.fields.toList)

public theorem encodeRom_header_nTags (r : BareRom) :
    decodeU32At (encodeRom r) 16 = some (UInt32.ofNat r.tags.size, 20) := by
  unfold encodeRom encodeRomHeader romHeaderOf
  simpa [ByteArray.size_append, encodeU32_size, ba_append_assoc] using
    decodeU32At_append_exact (UInt32.ofNat r.tags.size)
      (encodeU32 bareRomMagic ++ encodeU32 (UInt32.ofNat r.nodes.size) ++
        encodeU32 r.maxDepth ++ encodeU32 (UInt32.ofNat r.fields.size))
      (encodeU32 (UInt32.ofNat (romByteSize r)) ++ encodeSeq encodeRomNode r.nodes.toList ++
        encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList)

private theorem encodeRom_node_split (r : BareRom) {tid : Nat} (htid : tid < r.nodes.size) :
    ∃ pre post : ByteArray,
      pre.size = 24 + 16 * tid ∧
      encodeRom r = pre ++ encodeRomNode (r.nodes[tid]'htid) ++ post := by
  have hlt : tid < r.nodes.toList.length := by simpa using htid
  have hsp := encodeSeq_split encodeRomNode r.nodes.toList tid hlt
  have hget : r.nodes.toList[tid]'hlt = r.nodes[tid]'htid := rfl
  rw [hget] at hsp
  refine ⟨encodeRomHeader (romHeaderOf r) ++ encodeSeq encodeRomNode (r.nodes.toList.take tid),
    encodeSeq encodeRomNode (r.nodes.toList.drop (tid + 1)) ++
      encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList, ?_, ?_⟩
  · rw [ByteArray.size_append, encodeRomHeader_size,
      encodeSeq_size 16 encodeRomNode encodeRomNode_size, List.length_take,
      Nat.min_eq_left (by wnf_omega)]
  · unfold encodeRom; rw [hsp]; simp only [ba_append_assoc]

public theorem encodeRom_node_opc (r : BareRom) {tid : Nat} (htid : tid < r.nodes.size) :
    (encodeRom r).data.toList[24 + 16 * tid]'(by rw [encodeRom_toList_length]; wnf_omega) =
      (r.nodes[tid]'htid).opc := by
  obtain ⟨pre, post, hsz, heq⟩ := encodeRom_node_split r htid
  have h := decodeU8At_append_exact (r.nodes[tid]'htid).opc pre
    (encodeU8 (r.nodes[tid]'htid).flags ++ encodeU16 (r.nodes[tid]'htid).minBytes ++
      encodeU32 (r.nodes[tid]'htid).a ++ encodeU64 (r.nodes[tid]'htid).b ++ post)
  exact (decodeU8At_getElem (p := 24 + 16 * tid) (by
    rw [heq, ← hsz]; unfold encodeRomNode; simpa [ba_append_assoc] using h)).2

public theorem encodeRom_node_flags (r : BareRom) {tid : Nat} (htid : tid < r.nodes.size) :
    (encodeRom r).data.toList[24 + 16 * tid + 1]'(by rw [encodeRom_toList_length]; wnf_omega) =
      (r.nodes[tid]'htid).flags := by
  obtain ⟨pre, post, hsz, heq⟩ := encodeRom_node_split r htid
  let pre1 := pre ++ encodeU8 (r.nodes[tid]'htid).opc
  have hsz1 : pre1.size = 24 + 16 * tid + 1 := by
    simp [pre1, ByteArray.size_append, hsz, encodeU8_size]
  have h := decodeU8At_append_exact (r.nodes[tid]'htid).flags pre1
    (encodeU16 (r.nodes[tid]'htid).minBytes ++ encodeU32 (r.nodes[tid]'htid).a ++
      encodeU64 (r.nodes[tid]'htid).b ++ post)
  exact (decodeU8At_getElem (bs := encodeRom r) (p := 24 + 16 * tid + 1) (by
    rw [heq, ← hsz1]; unfold encodeRomNode; simpa [pre1, ba_append_assoc] using h)).2

public theorem encodeRom_node_minBytes (r : BareRom) {tid : Nat} (htid : tid < r.nodes.size) :
    decodeU16At (encodeRom r) (24 + 16 * tid + 2) =
      some ((r.nodes[tid]'htid).minBytes, 24 + 16 * tid + 2 + 2) := by
  obtain ⟨pre, post, hsz, heq⟩ := encodeRom_node_split r htid
  let pre2 := pre ++ encodeU8 (r.nodes[tid]'htid).opc ++ encodeU8 (r.nodes[tid]'htid).flags
  have hsz2 : pre2.size = 24 + 16 * tid + 2 := by
    simp [pre2, ByteArray.size_append, hsz, encodeU8_size]
  have h := decodeU16At_append_exact (r.nodes[tid]'htid).minBytes pre2
    (encodeU32 (r.nodes[tid]'htid).a ++ encodeU64 (r.nodes[tid]'htid).b ++ post)
  rw [heq, ← hsz2]; unfold encodeRomNode; simpa [pre2, ba_append_assoc] using h

public theorem encodeRom_node_a (r : BareRom) {tid : Nat} (htid : tid < r.nodes.size) :
    decodeU32At (encodeRom r) (24 + 16 * tid + 4) =
      some ((r.nodes[tid]'htid).a, 24 + 16 * tid + 4 + 4) := by
  obtain ⟨pre, post, hsz, heq⟩ := encodeRom_node_split r htid
  let pre4 := pre ++ encodeU8 (r.nodes[tid]'htid).opc ++ encodeU8 (r.nodes[tid]'htid).flags ++
    encodeU16 (r.nodes[tid]'htid).minBytes
  have hsz4 : pre4.size = 24 + 16 * tid + 4 := by
    simp [pre4, ByteArray.size_append, hsz, encodeU8_size, encodeU16_size]
  have h := decodeU32At_append_exact (r.nodes[tid]'htid).a pre4
    (encodeU64 (r.nodes[tid]'htid).b ++ post)
  rw [heq, ← hsz4]; unfold encodeRomNode; simpa [pre4, ba_append_assoc] using h

public theorem encodeRom_node_b (r : BareRom) {tid : Nat} (htid : tid < r.nodes.size) :
    decodeU64At (encodeRom r) (24 + 16 * tid + 8) =
      some ((r.nodes[tid]'htid).b, 24 + 16 * tid + 8 + 8) := by
  obtain ⟨pre, post, hsz, heq⟩ := encodeRom_node_split r htid
  let pre8 := pre ++ encodeU8 (r.nodes[tid]'htid).opc ++ encodeU8 (r.nodes[tid]'htid).flags ++
    encodeU16 (r.nodes[tid]'htid).minBytes ++ encodeU32 (r.nodes[tid]'htid).a
  have hsz8 : pre8.size = 24 + 16 * tid + 8 := by
    simp [pre8, ByteArray.size_append, hsz, encodeU8_size, encodeU16_size, encodeU32_size]
  have h := decodeU64At_append_exact (r.nodes[tid]'htid).b pre8 post
  rw [heq, ← hsz8]; unfold encodeRomNode; simpa [pre8, ba_append_assoc] using h

private theorem encodeRom_tag_u64 (r : BareRom) {idx : Nat} (hidx : idx < r.tags.size) :
    decodeU64At (encodeRom r) (24 + 16 * r.nodes.size + 8 * idx) =
      some (r.tags[idx]'hidx, 24 + 16 * r.nodes.size + 8 * idx + 8) := by
  have hlt : idx < r.tags.toList.length := by simpa using hidx
  have hsp := encodeSeq_split encodeU64 r.tags.toList idx hlt
  have hget : r.tags.toList[idx]'hlt = r.tags[idx]'hidx := rfl
  rw [hget] at hsp
  let pre := encodeRomHeader (romHeaderOf r) ++ encodeSeq encodeRomNode r.nodes.toList ++
    encodeSeq encodeU64 (r.tags.toList.take idx)
  have hsz : pre.size = 24 + 16 * r.nodes.size + 8 * idx := by
    simp only [pre, ByteArray.size_append, encodeRomHeader_size,
      encodeSeq_size 16 encodeRomNode encodeRomNode_size,
      encodeSeq_size 8 encodeU64 encodeU64_size, List.length_take, Array.length_toList]
    wnf_omega
  have h := decodeU64At_append_exact (r.tags[idx]'hidx) pre
    (encodeSeq encodeU64 (r.tags.toList.drop (idx + 1)) ++ encodeSeq encodeU32 r.fields.toList)
  rw [← hsz]; unfold encodeRom; rw [hsp]; simpa [pre, ba_append_assoc] using h

public theorem encodeRom_field_u32 (r : BareRom) {idx : Nat} (hidx : idx < r.fields.size) :
    decodeU32At (encodeRom r) (24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * idx) =
      some (r.fields[idx]'hidx, 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * idx + 4) := by
  have hlt : idx < r.fields.toList.length := by simpa using hidx
  have hsp := encodeSeq_split encodeU32 r.fields.toList idx hlt
  have hget : r.fields.toList[idx]'hlt = r.fields[idx]'hidx := rfl
  rw [hget] at hsp
  let pre := encodeRomHeader (romHeaderOf r) ++ encodeSeq encodeRomNode r.nodes.toList ++
    encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 (r.fields.toList.take idx)
  have hsz : pre.size = 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * idx := by
    simp only [pre, ByteArray.size_append, encodeRomHeader_size,
      encodeSeq_size 16 encodeRomNode encodeRomNode_size,
      encodeSeq_size 8 encodeU64 encodeU64_size,
      encodeSeq_size 4 encodeU32 encodeU32_size, List.length_take, Array.length_toList]
    wnf_omega
  have h := decodeU32At_append_exact (r.fields[idx]'hidx) pre
    (encodeSeq encodeU32 (r.fields.toList.drop (idx + 1)))
  rw [← hsz]; unfold encodeRom; rw [hsp]; simpa [pre, ba_append_assoc] using h

/-! ### Decoding Any Valid-Header Byte Buffer into a Raw `BareRom` -/

private theorem decodeSeqAt_exists {α : Type} (w : Nat) (dec : ByteArray → Nat → Option (α × Nat))
    (hstep : ∀ (bs : ByteArray) (p : Nat), p + w ≤ bs.size → ∃ x, dec bs p = some (x, p + w)) :
    ∀ (k : Nat) (bs : ByteArray) (pos : Nat), pos + w * k ≤ bs.size →
      ∃ xs : List α, xs.length = k ∧ decodeSeqAt dec k bs pos = some (xs, pos + w * k)
  | 0, bs, pos, hle => ⟨[], rfl, by unfold decodeSeqAt; simp [show pos ≤ bs.size by wnf_omega]⟩
  | k + 1, bs, pos, hle => by
    rw [Nat.mul_succ] at hle
    obtain ⟨x, hx⟩ := hstep bs pos (by wnf_omega)
    obtain ⟨xs, hlen, hxs⟩ := decodeSeqAt_exists w dec hstep k bs (pos + w) (by wnf_omega)
    refine ⟨x :: xs, by simp [hlen], ?_⟩
    unfold decodeSeqAt
    simp only [hx, hxs, show pos + w + w * k = pos + w * (k + 1) by rw [Nat.mul_succ]; wnf_omega]

private theorem decodeRomNodeAt_exists (bs : ByteArray) (pos : Nat) (h : pos + 16 ≤ bs.size) :
    ∃ n : RomNode, decodeRomNodeAt bs pos = some (n, pos + 16) := by
  have h0 : pos < bs.size := by wnf_omega
  have h1 : pos + 1 < bs.size := by wnf_omega
  have hU8_0 : decodeU8At bs pos = some (bs[pos]'h0, pos + 1) := by
    unfold decodeU8At decodeFixedLEAt
    simp only [h0, ↓reduceDIte]
    unfold decodeFixedLEAt
    simp [show pos + 1 ≤ bs.size by wnf_omega, UInt8.ofNat_toNat]
  have hU8_1 : decodeU8At bs (pos + 1) = some (bs[pos + 1]'h1, pos + 2) := by
    unfold decodeU8At decodeFixedLEAt
    simp only [h1, ↓reduceDIte]
    unfold decodeFixedLEAt
    simp [show pos + 1 + 1 ≤ bs.size by wnf_omega, UInt8.ofNat_toNat]
  have hU16 : ∃ v, decodeU16At bs (pos + 2) = some (v, pos + 4) := by
    have := decodeU16At_eq_of_le (bs := bs.data.toList) (off := pos + 2) (by
      change pos + 2 + 2 ≤ bs.size; wnf_omega)
    have hba : toBA bs.data.toList = bs := by cases bs with | mk a => cases a with | mk l => rfl
    rw [hba] at this; exact ⟨_, this⟩
  have hU32 : ∃ v, decodeU32At bs (pos + 4) = some (v, pos + 8) := by
    have := decodeU32At_eq_of_le (bs := bs.data.toList) (off := pos + 4) (by
      change pos + 4 + 4 ≤ bs.size; wnf_omega)
    have hba : toBA bs.data.toList = bs := by cases bs with | mk a => cases a with | mk l => rfl
    rw [hba] at this; exact ⟨_, this⟩
  have hU64 : ∃ v, decodeU64At bs (pos + 8) = some (v, pos + 16) := by
    obtain ⟨lo, hi, _, _, h64⟩ := decodeU64At_eq_split (bs := bs.data.toList) (off := pos + 8)
      (by change pos + 8 + 8 ≤ bs.size; wnf_omega)
    have hba : toBA bs.data.toList = bs := by cases bs with | mk a => cases a with | mk l => rfl
    rw [hba] at h64; exact ⟨_, h64⟩
  obtain ⟨minB, h2⟩ := hU16
  obtain ⟨aVal, h3⟩ := hU32
  obtain ⟨bVal, h4⟩ := hU64
  refine ⟨⟨bs[pos]'h0, bs[pos + 1]'h1, minB, aVal, bVal⟩, ?_⟩
  unfold decodeRomNodeAt
  simp only [hU8_0, hU8_1, h2, h3, h4]

public theorem rawRom_of_header {bs : List UInt8}
    {nTypes maxDepth nFields nTags romBytes : UInt32}
    (h0 : decodeU32At (toBA bs) 0 = some (bareRomMagic, 4))
    (h4 : decodeU32At (toBA bs) 4 = some (nTypes, 8))
    (h8 : decodeU32At (toBA bs) 8 = some (maxDepth, 12))
    (h12 : decodeU32At (toBA bs) 12 = some (nFields, 16))
    (h16 : decodeU32At (toBA bs) 16 = some (nTags, 20))
    (h20 : decodeU32At (toBA bs) 20 = some (romBytes, 24))
    (hexp : 24 + 16 * nTypes.toNat + 8 * nTags.toNat + 4 * nFields.toNat = romBytes.toNat)
    (hlen : bs.length = romBytes.toNat) :
    ∃ r : BareRom,
      bs = (encodeRom r).data.toList ∧
      r.maxDepth = maxDepth ∧
      r.nodes.size = nTypes.toNat ∧
      r.tags.size = nTags.toNat ∧
      r.fields.size = nFields.toNat ∧
      decodeRom (toBA bs) = (if romWfB r then some r else none) := by
  have hsz : (toBA bs).size = romBytes.toNat := hlen
  have hHdr : decodeRomHeaderAt (toBA bs) 0 =
      some ({ magic := bareRomMagic, nTypes := nTypes, maxDepth := maxDepth,
              nFields := nFields, nTags := nTags, romBytes := romBytes }, 24) := by
    unfold decodeRomHeaderAt; simp only [h0, h4, h8, h12, h16, h20]
  obtain ⟨ns, hnsLen, hns⟩ := decodeSeqAt_exists 16 decodeRomNodeAt decodeRomNodeAt_exists
    nTypes.toNat (toBA bs) 24 (by wnf_omega)
  have hU64Step : ∀ (b : ByteArray) (p : Nat), p + 8 ≤ b.size →
      ∃ x, decodeU64At b p = some (x, p + 8) :=
    fun b p hp => by
      obtain ⟨lo, hi, _, _, h64⟩ := decodeU64At_eq_split (bs := b.data.toList) (off := p)
        (by change p + 8 ≤ b.size; exact hp)
      have hba : toBA b.data.toList = b := by cases b with | mk a => cases a with | mk l => rfl
      rw [hba] at h64; exact ⟨_, h64⟩
  have hU32Step : ∀ (b : ByteArray) (p : Nat), p + 4 ≤ b.size →
      ∃ x, decodeU32At b p = some (x, p + 4) :=
    fun b p hp => by
      have h32 := decodeU32At_eq_of_le (bs := b.data.toList) (off := p)
        (by change p + 4 ≤ b.size; exact hp)
      have hba : toBA b.data.toList = b := by cases b with | mk a => cases a with | mk l => rfl
      rw [hba] at h32; exact ⟨_, h32⟩
  obtain ⟨ts, htsLen, hts⟩ := decodeSeqAt_exists 8 decodeU64At hU64Step
    nTags.toNat (toBA bs) (24 + 16 * nTypes.toNat) (by wnf_omega)
  obtain ⟨fs, hfsLen, hfs⟩ := decodeSeqAt_exists 4 decodeU32At hU32Step
    nFields.toNat (toBA bs) (24 + 16 * nTypes.toNat + 8 * nTags.toNat) (by wnf_omega)
  let r : BareRom :=
    { maxDepth := maxDepth, nodes := Array.mk ns, tags := Array.mk ts, fields := Array.mk fs }
  have hrN : r.nodes.size = nTypes.toNat := hnsLen
  have hrT : r.tags.size = nTags.toNat := htsLen
  have hrF : r.fields.size = nFields.toNat := hfsLen
  have hHdrEq : romHeaderOf r =
      { magic := bareRomMagic, nTypes := nTypes, maxDepth := maxDepth,
        nFields := nFields, nTags := nTags, romBytes := romBytes } := by
    unfold romHeaderOf romByteSize
    simp only [hrN, hrT, hrF, hexp, UInt32.ofNat_toNat]
    rfl
  have hEncHdr := encodeRomHeader_of_decodeRomHeaderAt hHdr
  have hEncNs := encodeSeq_of_decodeSeqAt 16 encodeRomNode decodeRomNodeAt
    (fun _ _ _ _ h => encodeRomNode_of_decodeRomNodeAt h)
    nTypes.toNat (toBA bs) 24 (24 + 16 * nTypes.toNat) ns hns
  have hEncTs := encodeSeq_of_decodeSeqAt 8 encodeU64 decodeU64At
    (fun _ _ _ _ h => encodeU64_of_decodeU64At h)
    nTags.toNat (toBA bs) (24 + 16 * nTypes.toNat) (24 + 16 * nTypes.toNat + 8 * nTags.toNat) ts hts
  have hEncFs := encodeSeq_of_decodeSeqAt 4 encodeU32 decodeU32At
    (fun _ _ _ _ h => encodeU32_of_decodeU32At h)
    nFields.toNat (toBA bs) (24 + 16 * nTypes.toNat + 8 * nTags.toNat)
    (24 + 16 * nTypes.toNat + 8 * nTags.toNat + 4 * nFields.toNat) fs hfs
  have hbaEq : toBA bs = encodeRom r := by
    have hwhole := ByteArray.extract_zero_size (b := toBA bs)
    rw [← hwhole, hsz, ← hexp]
    rw [ByteArray.extract_eq_extract_append_extract
      (24 + 16 * nTypes.toNat + 8 * nTags.toNat) (by wnf_omega) (by wnf_omega)]
    rw [ByteArray.extract_eq_extract_append_extract
      (24 + 16 * nTypes.toNat) (by wnf_omega) (by wnf_omega)]
    rw [ByteArray.extract_eq_extract_append_extract 24 (by wnf_omega) (by wnf_omega)]
    rw [hEncHdr.2.2, hEncNs.2.2.2, hEncTs.2.2.2, hEncFs.2.2.2, ← hHdrEq]
    simp only [encodeRom, r, ByteArray.append_assoc]
  refine ⟨r, by rw [← toBA_data_toList bs, hbaEq], rfl, hrN, hrT, hrF, ?_⟩
  unfold decodeRom
  rw [hHdr]
  simp only [bne_self_eq_false, hexp, hsz, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    hns, hts, hfs]
  rfl

/-! ## 2. Call Helpers for `bare_rd_u16`, `bare_rd_u32`, `bare_rd_u64` -/

public theorem call_rd_u16 {Γ : Env} {rs : List Ty} (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec)
    {buf off : Val i64} {n : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : UInt16} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes buf bs ⋆ R) m) (hoff : off.toNat = n)
    (hbd : n + 2 ≤ bs.length) (hfit : bs.length < 2 ^ 60)
    (hv : decodeU16At (toBA bs) n = some (v, n + 2))
    (hk : wp Γ Q X (k (BitVec.ofNat 64 v.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u16"
      (Arg.var buf, Arg.var off, ()) k) m :=
  FC.Head.head_wp_call rfl (hRD16 (buf, off, ()) m _ _
    ⟨bs, R, hm, hoff ▸ hbd, hfit, fun _ hv' => by
      rw [hoff, hv, Option.some.injEq, Prod.mk.injEq] at hv'; exact hv'.1 ▸ hk⟩)

public theorem call_rd_u32 {Γ : Env} {rs : List Ty} (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    {buf off : Val i64} {n : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : UInt32} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes buf bs ⋆ R) m) (hoff : off.toNat = n)
    (hbd : n + 4 ≤ bs.length) (hfit : bs.length < 2 ^ 60)
    (hv : decodeU32At (toBA bs) n = some (v, n + 4))
    (hk : wp Γ Q X (k (BitVec.ofNat 64 v.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
      (Arg.var buf, Arg.var off, ()) k) m :=
  FC.Head.head_wp_call rfl (hRD32 (buf, off, ()) m _ _
    ⟨bs, R, hm, hoff ▸ hbd, hfit, fun _ hv' => by
      rw [hoff, hv, Option.some.injEq, Prod.mk.injEq] at hv'; exact hv'.1 ▸ hk⟩)

public theorem call_rd_u64 {Γ : Env} {rs : List Ty} (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    {buf off : Val i64} {n : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : UInt64} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes buf bs ⋆ R) m) (hoff : off.toNat = n)
    (hbd : n + 8 ≤ bs.length) (hfit : bs.length < 2 ^ 60)
    (hv : decodeU64At (toBA bs) n = some (v, n + 8))
    (hk : wp Γ Q X (k (v.toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
      (Arg.var buf, Arg.var off, ()) k) m :=
  FC.Head.head_wp_call rfl (hRD64 (buf, off, ()) m _ _
    ⟨bs, R, hm, hoff ▸ hbd, hfit, fun _ hv' => by
      rw [hoff, hv, Option.some.injEq, Prod.mk.injEq] at hv'; exact hv'.1 ▸ hk⟩)

public theorem wp_load_rom_opc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom : BitVec 64} {off : Arg Val i64} {r : BareRom} {tid : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (htid : tid < r.nodes.size) (hfit : (encodeRom r).size < 2 ^ 60)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m)
    (hoff : off.val = BitVec.ofNat 64 (24 + 16 * tid))
    (hk : wp Γ Q X (k (BitVec.setWidth 64 (BitVec.ofNat 8 (r.nodes[tid]'htid).opc.toNat), ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var rom, off, ())) fun p =>
       .load i8 (Arg.var p.fst) fun ld =>
       .let_ (Op.mk (.zext 8 64) (Arg.var ld, ())) k) m := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  refine wp_load_u8_at rom (24 + 16 * tid) (by wnf_omega) (by wnf_omega) hm hoff ?_
  rwa [encodeRom_node_opc r htid]

public theorem wp_load_rom_flags {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom : BitVec 64} {no : Arg Val i64} {r : BareRom} {tid : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (htid : tid < r.nodes.size) (hfit : (encodeRom r).size < 2 ^ 60)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m)
    (hoff : no.val + 1 = BitVec.ofNat 64 (24 + 16 * tid + 1))
    (hk : wp Γ Q X
      (k (BitVec.setWidth 64 (BitVec.ofNat 8 (r.nodes[tid]'htid).flags.toNat), ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (no, Arg.imm 1, ())) fun p0 =>
       .let_ (Op.mk (.add i64) (Arg.var rom, Arg.var p0.fst, ())) fun p =>
       .load i8 (Arg.var p.fst) fun ld =>
       .let_ (Op.mk (.zext 8 64) (Arg.var ld, ())) k) m := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  refine wp_load_u8_add rom (24 + 16 * tid + 1) (by wnf_omega) (by wnf_omega) hm hoff ?_
  rwa [encodeRom_node_flags r htid]

public theorem call_rom_tag_u64 {Γ : Env} {rs : List Ty} (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    {rom off : Val i64} {r : BareRom} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m) (hfit : (encodeRom r).size < 2 ^ 60)
    (hidx : idx < r.tags.size) (hoff : off.toNat = 24 + 16 * r.nodes.size + 8 * idx)
    (hk : wp Γ Q X (k ((r.tags[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
      (Arg.var rom, Arg.var off, ()) k) m := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  exact call_rd_u64 hRD64 hm hoff (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_tag_u64 r hidx) hk

public theorem call_rom_field_u32 {Γ : Env} {rs : List Ty} (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    {rom off : Val i64} {r : BareRom} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m) (hfit : (encodeRom r).size < 2 ^ 60)
    (hidx : idx < r.fields.size)
    (hoff : off.toNat = 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * idx)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (r.fields[idx]'hidx).toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
      (Arg.var rom, Arg.var off, ()) k) m := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  exact call_rd_u32 hRD32 hm hoff (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_field_u32 r hidx) hk

/-! ## 3. Binary Search & Key-Node Predicates -/

private theorem bv64_mid_toNat {lo hi : BitVec 64} (h : lo.toNat < hi.toNat) :
    (lo + ((hi - lo) >>> (1 : Nat))).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  wnf_omega

private theorem bv64_add_shl1_toNat {a b : BitVec 64} (h : a.toNat + 2 * b.toNat < 2 ^ 64) :
    (a + (b <<< (1 : Nat))).toNat = a.toNat + 2 * b.toNat := by
  wnf_omega

public theorem bare_enum_has_tag_wp (Γ : Env) (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec) :
    ∀ xs m Q X, enumHasTagSpec xs m Q X → Func.wp Γ bare_enum_has_tag_body xs m Q X := by
  rintro ⟨rom, tagsBoff, off, cnt, tag, ⟨⟩⟩ mem Q X ⟨r, R, hm, hfit, htb, hbd, hQ⟩
  have hfitB := rom_fit_bounds hfit
  unfold Func.wp bare_enum_has_tag_body
  c0_hsteps_nogrp_nobound
  refine wp_loop_inv (ts := [i64, i64])
    (fun (lo, hi, ()) ml =>
      ml = mem ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ cnt.toNat ∧
      romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat =
        romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) lo.toNat hi.toNat)
    (fun (lo, hi, ()) _ => hi.toNat - lo.toNat)
    (fun J hJ => ?_) (fun J (lo, hi, ()) ml hinv ih => ?_)
  · frecipe vmRet (hJ _ mem ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩)
  · rcases hinv with ⟨rfl, hloHi, hhiCnt, hEq⟩
    c0_hsplit_nobound
    · have hloLt : lo.toNat < hi.toNat := hc; clear hc
      let mid := lo + ((hi - lo) >>> (1 : Nat))
      have hmidEq : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := bv64_mid_toNat hloLt
      have hmidB : lo.toNat ≤ mid.toNat ∧ mid.toNat < hi.toNat := by rw [hmidEq]; wnf_omega
      have hidxLt : off.toNat + mid.toNat < r.tags.size := by wnf_omega
      c0_hsteps_nogrp_nobound
      refine call_rom_tag_u64 hRD64 hm hfit hidxLt (by frecipe romOff) ?_
      have hunf : romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) lo.toNat hi.toNat =
          let v := r.tags[off.toNat + mid.toNat]'hidxLt
          if UInt64.ofBitVec tag == v then true
          else if UInt64.ofBitVec tag < v then
            romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) lo.toNat mid.toNat
          else romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) (mid.toNat + 1) hi.toNat := by
        conv => lhs; unfold romEnumSearch
        simp only [hloLt, ↓reduceDIte,
          show lo.toNat + (hi.toNat - lo.toNat) / 2 = mid.toNat from hmidEq.symm, hidxLt]
      c0_hsplit_nobound
      · have htv : UInt64.ofBitVec tag = r.tags[off.toNat + mid.toNat]'hidxLt :=
          UInt64.eq_of_toBitVec_eq hc
        clear hc
        have ht : romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat = true := by
          rw [hEq, hunf]; simp only [htv, beq_self_eq_true, ↓reduceIte]
        frecipe vmRetRw ht hQ
      · have htv : UInt64.ofBitVec tag ≠ r.tags[off.toNat + mid.toNat]'hidxLt := fun h =>
          hc (congrArg UInt64.toBitVec h)
        clear hc
        c0_hsteps_nobound
        · have hlt' : UInt64.ofBitVec tag < r.tags[off.toNat + mid.toNat]'hidxLt := hc
          refine ih (lo, mid, ()) ml (by dsimp only; wnf_omega) ⟨rfl, hmidB.1, by wnf_omega, ?_⟩
          rw [hEq, hunf]; simp only [beq_false_of_ne htv, Bool.false_eq_true, hlt', ↓reduceIte]
        · have hge' : ¬ (UInt64.ofBitVec tag < r.tags[off.toNat + mid.toNat]'hidxLt) := hc
          have hm1 : (mid + 1).toNat = mid.toNat + 1 := bv64_add1_toNat (by wnf_omega)
          refine ih (mid + 1, hi, ()) ml (by dsimp only; rw [hm1]; wnf_omega)
            ⟨rfl, by rw [hm1]; wnf_omega, hhiCnt, ?_⟩
          rw [hEq, hunf, hm1]; simp only [beq_false_of_ne htv, Bool.false_eq_true, hge', ↓reduceIte]
    · have hle : ¬ (lo.toNat < hi.toNat) := hc; clear hc
      have hf : romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat = false := by
        rw [hEq]; unfold romEnumSearch; simp only [hle, ↓reduceDIte]
      frecipe vmRetRw hf hQ

public theorem bare_union_find_tag_wp (Γ : Env) (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec) :
    ∀ xs m Q X, unionFindTagSpec xs m Q X → Func.wp Γ bare_union_find_tag_body xs m Q X := by
  rintro ⟨rom, tagsBoff, off, cnt, tag, ⟨⟩⟩ mem Q X ⟨r, R, hm, hfit, htb, hbd, hQ⟩
  have hfitB := rom_fit_bounds hfit
  unfold Func.wp bare_union_find_tag_body
  c0_hsteps_nogrp_nobound
  refine wp_loop_inv (ts := [i64, i64])
    (fun (lo, hi, ()) ml =>
      ml = mem ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ cnt.toNat ∧
      romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat =
        romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) lo.toNat hi.toNat)
    (fun (lo, hi, ()) _ => hi.toNat - lo.toNat)
    (fun J hJ => ?_) (fun J (lo, hi, ()) ml hinv ih => ?_)
  · frecipe vmRet (hJ _ mem ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩)
  · rcases hinv with ⟨rfl, hloHi, hhiCnt, hEq⟩
    c0_hsplit_nobound
    · have hloLt : lo.toNat < hi.toNat := hc; clear hc
      let mid := lo + ((hi - lo) >>> (1 : Nat))
      have hmidEq : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := bv64_mid_toNat hloLt
      have hmidB : lo.toNat ≤ mid.toNat ∧ mid.toNat < hi.toNat := by rw [hmidEq]; wnf_omega
      let idx := off + (mid <<< (1 : Nat))
      have hidxEq : idx.toNat = off.toNat + 2 * mid.toNat :=
        bv64_add_shl1_toNat (by wnf_omega)
      have hidx1 : idx.toNat + 1 < r.tags.size := by wnf_omega
      c0_hsteps_nogrp_nobound
      refine call_rom_tag_u64 hRD64 hm hfit (idx := idx.toNat) (by wnf_omega)
        (by dsimp only [idx]; frecipe romOff) ?_
      have hunf : romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) lo.toNat hi.toNat =
          let v := r.tags[idx.toNat]'(by wnf_omega)
          if UInt64.ofBitVec tag == v then
            some ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat
          else if UInt64.ofBitVec tag < v then
            romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) lo.toNat mid.toNat
          else romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) (mid.toNat + 1) hi.toNat := by
        conv => lhs; unfold romUnionSearch
        simp only [hloLt, ↓reduceDIte,
          show lo.toNat + (hi.toNat - lo.toNat) / 2 = mid.toNat from hmidEq.symm,
          show off.toNat + 2 * mid.toNat = idx.toNat from hidxEq.symm, hidx1]
      c0_hsplit_nobound
      · have htv : UInt64.ofBitVec tag = r.tags[idx.toNat]'(by wnf_omega) :=
          UInt64.eq_of_toBitVec_eq hc
        clear hc; c0_hsteps_nogrp_nobound
        refine call_rom_tag_u64 hRD64 hm hfit hidx1 (by dsimp only [idx]; frecipe romOff) ?_
        c0_hsteps_nogrp_nobound
        have hsome : romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat =
            some ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat := by
          rw [hEq, hunf]; simp only [htv, beq_self_eq_true, ↓reduceIte]
        have hand : (r.tags[idx.toNat + 1]'hidx1).toBitVec &&& 4294967295 =
            BitVec.ofNat 64 ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat := by
          apply BitVec.eq_of_toNat_eq
          have hlt := ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat_lt
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
        rw [hsome] at hQ; rw [hand]; exact hQ
      · have htv : UInt64.ofBitVec tag ≠ r.tags[idx.toNat]'(by wnf_omega) := fun h =>
          hc (congrArg UInt64.toBitVec h)
        clear hc
        c0_hsteps_nobound
        · have hlt' : UInt64.ofBitVec tag < r.tags[idx.toNat]'(by wnf_omega) := hc
          refine ih (lo, mid, ()) ml (by dsimp only; wnf_omega) ⟨rfl, hmidB.1, by wnf_omega, ?_⟩
          rw [hEq, hunf]; simp only [beq_false_of_ne htv, Bool.false_eq_true, hlt', ↓reduceIte]
        · have hge' : ¬ (UInt64.ofBitVec tag < r.tags[idx.toNat]'(by wnf_omega)) := hc
          have hm1 : (mid + 1).toNat = mid.toNat + 1 := bv64_add1_toNat (by wnf_omega)
          refine ih (mid + 1, hi, ()) ml (by dsimp only; rw [hm1]; wnf_omega)
            ⟨rfl, by rw [hm1]; wnf_omega, hhiCnt, ?_⟩
          rw [hEq, hunf, hm1]; simp only [beq_false_of_ne htv, Bool.false_eq_true, hge', ↓reduceIte]
    · have hle : ¬ (lo.toNat < hi.toNat) := hc; clear hc
      have hnone : romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat = none := by
        rw [hEq]; unfold romUnionSearch; simp only [hle, ↓reduceDIte]
      frecipe vmRetRw hnone hQ

public theorem bare_node_is_key_wp (Γ : Env) (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec) :
    ∀ xs m Q X, nodeIsKeySpec xs m Q X → Func.wp Γ bare_node_is_key_body xs m Q X := by
  rintro ⟨rom, tid, ⟨⟩⟩ mem Q X ⟨r, R, hm, hfit, htid, hQ⟩
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  let nd := r.nodes[tid.toNat]'htid
  have hret1 : nodeIsKeyB nd = true → Q (1#64, ()) mem :=
    fun h => by dsimp only [nd] at h; rw [h] at hQ; exact hQ
  have hret0 : nodeIsKeyB nd = false → Q (0#64, ()) mem :=
    fun h => by dsimp only [nd] at h; rw [h] at hQ; exact hQ
  unfold Func.wp bare_node_is_key_body
  c0_hstep_nobound; c0_hstep_nobound
  refine wp_load_rom_opc htid hfit hm (by frecipe romOff) ?_
  have hKeyOf : (nd.opc.toNat = 0 ∨ nd.opc.toNat = 1 ∨ nd.opc.toNat = 3 ∨
      nd.opc.toNat = 5 ∨ nd.opc.toNat = 7) → Q (1#64, ()) mem := fun h => by
    apply hret1; unfold nodeIsKeyB
    rcases h with h | h | h | h | h
    · simp [u8_eq_of_toNat (b := opUint) h]
    · simp [u8_eq_of_toNat (b := opInt) h]
    · simp [u8_eq_of_toNat (b := opBool) h]
    · simp [u8_eq_of_toNat (b := opStr) h]
    · simp [u8_eq_of_toNat (b := opEnum) h]
  c0_hsplit_nobound
  · frecipe vmRet (hKeyOf (Or.inl ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc)))
  · have h0 := u8_ne_of_bv64_ne (k := 0) (by decide) hc; clear hc; c0_hsplit_nobound
    · frecipe vmRet (hKeyOf (Or.inr (Or.inl ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hc))))
    · have h1 := u8_ne_of_bv64_ne (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
      · frecipe vmRet (hKeyOf (Or.inr (Or.inr (Or.inl
          ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hc)))))
      · have h3 := u8_ne_of_bv64_ne (k := 3) (by decide) hc; clear hc; c0_hsplit_nobound
        · frecipe vmRet (hKeyOf (Or.inr (Or.inr (Or.inr
            (Or.inl ((bv64_eq_iff_u8_toNat (k := 5) (by decide)).mp hc))))))
        · have h5 := u8_ne_of_bv64_ne (k := 5) (by decide) hc; clear hc; c0_hsplit_nobound
          · frecipe vmRet (hKeyOf (Or.inr (Or.inr (Or.inr
              (Or.inr ((bv64_eq_iff_u8_toNat (k := 7) (by decide)).mp hc))))))
          · have h7 := u8_ne_of_bv64_ne (k := 7) (by decide) hc; clear hc
            refine wp_unroll_group fun J2 hJ2 => ?_
            have hRetJ2 : nodeIsKeyB nd = false → J2 () mem := fun hf =>
              hJ2 () mem (by frecipe vmRet (hret0 hf))
            clear hJ2
            c0_hsplit_nobound
            · have hopc2 : nd.opc = opFixed :=
                u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hc)
              clear hc
              refine wp_load_rom_flags htid hfit hm (by frecipe romOff) ?_
              c0_hsteps_nogrp_nobound
              refine call_rd_u64 hRD64 hm (n := 24 + 16 * tid.toNat + 8) (by frecipe romOff)
                (by wnf_omega) hfitL (by rw [toBA_encodeRom]; exact encodeRom_node_b r htid) ?_
              refine wp_unroll_group fun Jf hJf => ?_
              have hFl01 : (nd.flags = fixedFlagUint ∨ nd.flags = fixedFlagSint) → Jf () mem :=
                fun hfl => by
                  refine hJf () mem ?_
                  have hflB : (nd.flags == fixedFlagUint || nd.flags == fixedFlagSint) = true := by
                    rcases hfl with h | h <;> simp [h]
                  have hbEq : ∀ k : UInt64, nd.b.toBitVec = k.toBitVec → nd.b = k :=
                    fun _ h => UInt64.eq_of_toBitVec_eq h
                  have hbNe : ∀ k : UInt64, nd.b.toBitVec ≠ k.toBitVec → nd.b ≠ k :=
                    fun _ h he => h (congrArg UInt64.toBitVec he)
                  c0_hsplit_nobound
                  · frecipe vmRet (hret1 (by unfold nodeIsKeyB; simp [hopc2, hflB, hbEq 1 hc]))
                  · have h1'' := hbNe 1 hc; clear hc; c0_hsplit_nobound
                    · frecipe vmRet (hret1 (by unfold nodeIsKeyB; simp [hopc2, hflB, hbEq 2 hc]))
                    · have h2'' := hbNe 2 hc; clear hc; c0_hsplit_nobound
                      · frecipe vmRet (hret1 (by unfold nodeIsKeyB; simp [hopc2, hflB, hbEq 4 hc]))
                      · have h4'' := hbNe 4 hc; clear hc; c0_hsplit_nobound
                        · frecipe vmRet (hret1
                            (by unfold nodeIsKeyB; simp [hopc2, hflB, hbEq 8 hc]))
                        · have h8'' := hbNe 8 hc; clear hc; c0_hsteps_nogrp_nobound
                          apply hRetJ2
                          unfold nodeIsKeyB; rw [hopc2]
                          simp [opUint, opInt, opBool, opStr, opEnum, opFixed,
                            beq_false_of_ne h1'', beq_false_of_ne h2'',
                            beq_false_of_ne h4'', beq_false_of_ne h8'']
              clear hJf
              c0_hsplit_nobound
              · frecipe vmRet (hFl01 (Or.inl (u8_eq_of_toNat
                  ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc))))
              · have hnf0 := hc; clear hc; c0_hsplit_nobound
                · frecipe vmRet (hFl01 (Or.inr (u8_eq_of_toNat
                    ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hc))))
                · have hnf1 := hc; clear hc; c0_hsteps_nogrp_nobound
                  apply hRetJ2
                  have hne0 : nd.flags ≠ fixedFlagUint := fun h =>
                    hnf0 ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mpr (by rw [h]; rfl))
                  have hne1 : nd.flags ≠ fixedFlagSint := fun h =>
                    hnf1 ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mpr (by rw [h]; rfl))
                  unfold nodeIsKeyB; rw [hopc2]
                  simp [opUint, opInt, opBool, opStr, opEnum, opFixed,
                    beq_false_of_ne hne0, beq_false_of_ne hne1]
            · have hn2 := hc; clear hc; c0_hsteps_nogrp_nobound
              apply hRetJ2
              have hne2 : nd.opc ≠ opFixed := fun h =>
                hn2 ((bv64_eq_iff_u8_toNat (k := 2) (by decide)).mpr (by rw [h]; rfl))
              have hne : ∀ k : UInt8, nd.opc.toNat ≠ k.toNat → (nd.opc == k) = false :=
                fun _ h => beq_false_of_ne (fun he => h (congrArg UInt8.toNat he))
              unfold nodeIsKeyB
              simp [hne opUint h0, hne opInt h1, hne opBool h3, hne opStr h5, hne opEnum h7,
                beq_false_of_ne hne2]

/-! ## 4. Enum Tag, Union Arm, & Struct Field Validators -/

public theorem bare_check_enum_tags_wp (Γ : Env) (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec) :
    ∀ xs m Q X, checkEnumTagsSpec xs m Q X → Func.wp Γ bare_check_enum_tags_body xs m Q X := by
  rintro ⟨rom, tagsBoff, off, cnt, ⟨⟩⟩ mem Q X ⟨r, R, hm, hfit, htb, hbd, hQ⟩
  have hfitB := rom_fit_bounds hfit
  unfold Func.wp bare_check_enum_tags_body
  c0_hsplit_nobound
  · have hc0 : cnt.toNat = 0 := congrArg BitVec.toNat hc
    clear hc
    have hf : strictlySortedU64SliceB r.tags off.toNat cnt.toNat = false := by
      rw [hc0]; rfl
    frecipe vmRetRw hf hQ
  · have hcPos : 1 ≤ cnt.toNat := by
      have : cnt.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); wnf_omega
    clear hc
    have h0Lt : off.toNat < r.tags.size := by wnf_omega
    c0_hsteps_nogrp_nobound
    refine call_rom_tag_u64 hRD64 hm hfit h0Lt (by frecipe romOff) ?_
    have hUnf0 : strictlySortedU64SliceB r.tags off.toNat cnt.toNat =
        strictlySortedU64SliceAux r.tags off.toNat (cnt.toNat - 1) (off.toNat + 1)
          (r.tags[off.toNat]'h0Lt) := by
      cases hc : cnt.toNat with
      | zero => wnf_omega
      | succ k =>
        unfold strictlySortedU64SliceB
        have hle : off.toNat + (k + 1) ≤ r.tags.size := by wnf_omega
        simp only [hle, ↓reduceDIte]; rfl
    c0_hsteps_nogrp_nobound
    refine wp_loop_inv (ts := [i64, i64])
      (fun (prev, j, ()) ml =>
        ml = mem ∧ 1 ≤ j.toNat ∧ j.toNat ≤ cnt.toNat ∧
        strictlySortedU64SliceB r.tags off.toNat cnt.toNat =
          strictlySortedU64SliceAux r.tags off.toNat (cnt.toNat - j.toNat) (off.toNat + j.toNat)
            (UInt64.ofBitVec prev))
      (fun (_, j, ()) _ => cnt.toNat - j.toNat)
      (fun J hJ => ?_) (fun J (prev, j, ()) ml hinv ih => ?_)
    · frecipe vmRet (hJ _ mem ⟨rfl, by decide, hcPos, hUnf0⟩)
    · rcases hinv with ⟨rfl, hj1, hjLe, hEq⟩
      c0_hsplit_nobound
      · have hjLt : j.toNat < cnt.toNat := hc; clear hc
        have hjIdx : off.toNat + j.toNat < r.tags.size := by wnf_omega
        c0_hsteps_nogrp_nobound
        refine call_rom_tag_u64 hRD64 hm hfit hjIdx (by frecipe romOff) ?_
        have hStep : strictlySortedU64SliceAux r.tags off.toNat (cnt.toNat - j.toNat)
              (off.toNat + j.toNat) (UInt64.ofBitVec prev) =
            (decide (UInt64.ofBitVec prev < r.tags[off.toNat + j.toNat]'hjIdx) &&
              strictlySortedU64SliceAux r.tags off.toNat (cnt.toNat - (j.toNat + 1))
                (off.toNat + j.toNat + 1) (r.tags[off.toNat + j.toNat]'hjIdx)) := by
          conv => lhs; rw [show cnt.toNat - j.toNat = (cnt.toNat - (j.toNat + 1)) + 1 by wnf_omega]
          conv => lhs; unfold strictlySortedU64SliceAux
          simp only [hjIdx, ↓reduceDIte]
        c0_hsplit_nobound
        · have hnotLt : ¬ (UInt64.ofBitVec prev < r.tags[off.toNat + j.toNat]'hjIdx) := by
            change ¬ (prev.toNat < _); wnf_omega
          clear hc
          have hf : strictlySortedU64SliceB r.tags off.toNat cnt.toNat = false := by
            rw [hEq, hStep]; simp only [hnotLt, decide_false, Bool.false_and]
          frecipe vmRetRw hf hQ
        · have hlt : UInt64.ofBitVec prev < r.tags[off.toNat + j.toNat]'hjIdx := by
            change prev.toNat < _; wnf_omega
          clear hc; c0_hsteps_nogrp_nobound
          have hj1' : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat (by wnf_omega)
          refine ih _ ml (by dsimp only; rw [hj1']; wnf_omega)
            ⟨rfl, by rw [hj1']; wnf_omega, by rw [hj1']; wnf_omega, ?_⟩
          rw [hEq, hStep, hj1',
            show off.toNat + (j.toNat + 1) = off.toNat + j.toNat + 1 by wnf_omega]
          simp only [hlt, decide_true, Bool.true_and]
      · have hjeq : j.toNat = cnt.toNat := by wnf_omega
        clear hc
        have ht : strictlySortedU64SliceB r.tags off.toNat cnt.toNat = true := by
          rw [hEq, hjeq, Nat.sub_self]; rfl
        frecipe vmRetRw ht hQ

public theorem bare_check_union_arms_wp (Γ : Env) (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec) :
    ∀ xs m Q X, checkUnionArmsSpec xs m Q X → Func.wp Γ bare_check_union_arms_body xs m Q X := by
  rintro ⟨rom, tagsBoff, off, cnt, tid, depths, ⟨⟩⟩ mem Q X
    ⟨r, ds, R, hm, hfit, htb, hbd, htidDs, hdsLen, hdsEq, hQ⟩
  have hfitB := rom_fit_bounds hfit
  have hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  unfold Func.wp bare_check_union_arms_body
  c0_hsplit_nobound
  · have hc0 : cnt.toNat = 0 := congrArg BitVec.toNat hc
    clear hc
    have hf : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = false := by rw [hc0]; rfl
    frecipe vmRetRw hf hQ
  · have hcPos : 1 ≤ cnt.toNat := by
      have : cnt.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); wnf_omega
    clear hc
    have h0Lt : off.toNat < r.tags.size := by wnf_omega
    have h1Lt : off.toNat + 1 < r.tags.size := by wnf_omega
    c0_hsteps_nogrp_nobound
    refine call_rom_tag_u64 hRD64 hmR hfit h0Lt (by frecipe romOff) ?_
    c0_hsteps_nogrp_nobound
    refine call_rom_tag_u64 hRD64 hmR hfit h1Lt (by frecipe romOff) ?_
    have hUnf0 : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat =
        ((r.tags[off.toNat + 1]'h1Lt >>> 32 == 0) &&
          (((r.tags[off.toNat + 1]'h1Lt &&& 0xFFFFFFFF).toNat < tid.toNat) &&
            unionArmsSliceAux r.tags tid.toNat (cnt.toNat - 1) (off.toNat + 2)
              (r.tags[off.toNat]'h0Lt))) := by
      cases hc : cnt.toNat with
      | zero => wnf_omega
      | succ k =>
        unfold unionArmsSliceB
        have hle : off.toNat + 2 * (k + 1) ≤ r.tags.size := by wnf_omega
        simp only [hle, ↓reduceDIte, Bool.and_assoc]; rfl
    c0_hsplit_nobound
    · have hne0 : (r.tags[off.toNat + 1]'h1Lt >>> 32 == 0) = false :=
        beq_false_of_ne (fun h => hc (congrArg UInt64.toBitVec h))
      clear hc
      have hf : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = false := by
        rw [hUnf0, hne0]; rfl
      frecipe vmRetRw hf hQ
    · have hhi0 : (r.tags[off.toNat + 1]'h1Lt >>> 32 == 0) = true :=
        beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq hc)
      clear hc
      have hat0Eq : ((r.tags[off.toNat + 1]'h1Lt).toBitVec &&& 4294967295).toNat =
          ((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat := rfl
      c0_hsplit_nobound
      · have hnotLt : ¬ (((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat < tid.toNat) := by
          wnf_omega
        clear hc
        have hf : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = false := by
          rw [hUnf0, hhi0]; simp only [hnotLt, decide_false, Bool.false_and, Bool.true_and]
        frecipe vmRetRw hf hQ
      · have hat0Lt : ((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat < tid.toNat := by
          wnf_omega
        clear hc
        have hat0Ds : ((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat < ds.length := by
          wnf_omega
        refine wp_load_u64_idx depths ((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat
          hat0Ds hmD (by dsimp only [Arg.val]; wnf_omega) ?_
        have hmd0 : (ds[((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat]'hat0Ds).toNat =
            maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat 1 ∧
            maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat 1 < 2 ^ 32 := by
          have h1 := hdsEq _ hat0Lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hat0Ds] at h1
          have hmax1 : maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat 1 =
              nodeDepth r ((r.tags[off.toNat + 1]'h1Lt) &&& 0xFFFFFFFF).toNat := by
            dsimp only [maxUnionDepth, maxUnionDepthLoop]
            simp only [show off.toNat + 2 * 0 + 1 = off.toNat + 1 by wnf_omega, h1Lt, ↓reduceDIte,
              hat0Lt]
            change max (nodeDepth r _) 0 = nodeDepth r _; wnf_omega
          rw [hmax1]; exact h1
        c0_hsteps_nogrp_nobound
        refine wp_loop_inv (ts := [i64, i64, i64])
          (fun (prev, md, j, ()) ml =>
            ml = mem ∧ 1 ≤ j.toNat ∧ j.toNat ≤ cnt.toNat ∧
            md.toNat = maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat j.toNat ∧
            md.toNat < 2 ^ 32 ∧
            unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat =
              unionArmsSliceAux r.tags tid.toNat (cnt.toNat - j.toNat) (off.toNat + 2 * j.toNat)
                (UInt64.ofBitVec prev))
          (fun (_, _, j, ()) _ => cnt.toNat - j.toNat)
          (fun J hJ => ?_) (fun J (prev, md, j, ()) ml hinv ih => ?_)
        · c0_hsteps_nogrp_nobound
          refine hJ _ mem ⟨rfl, by decide, hcPos, hmd0.1, by rw [hmd0.1]; exact hmd0.2, ?_⟩
          rw [hUnf0, hhi0]; simp only [hat0Lt, decide_true, Bool.true_and]; rfl
        · rcases hinv with ⟨rfl, hj1, hjLe, hmdEq, hmdLt, hEq⟩
          c0_hsplit_nobound
          · have hjLt : j.toNat < cnt.toNat := hc; clear hc
            let idx := off + (j <<< (1 : Nat))
            have hidxEq : idx.toNat = off.toNat + 2 * j.toNat :=
              bv64_add_shl1_toNat (by wnf_omega)
            have hidx1 : idx.toNat + 1 < r.tags.size := by wnf_omega
            c0_hsteps_nogrp_nobound
            refine call_rom_tag_u64 hRD64 hmR hfit (idx := idx.toNat) (by wnf_omega)
              (by dsimp only [idx]; frecipe romOff) ?_
            c0_hsteps_nogrp_nobound
            refine call_rom_tag_u64 hRD64 hmR hfit hidx1
              (by dsimp only [idx]; frecipe romOff) ?_
            have hStep : unionArmsSliceAux r.tags tid.toNat (cnt.toNat - j.toNat)
                  (off.toNat + 2 * j.toNat) (UInt64.ofBitVec prev) =
                (decide (UInt64.ofBitVec prev < r.tags[idx.toNat]'(by wnf_omega)) &&
                  ((r.tags[idx.toNat + 1]'hidx1 >>> 32 == 0) &&
                    (decide (((r.tags[idx.toNat + 1]'hidx1 &&& 0xFFFFFFFF).toNat < tid.toNat)) &&
                      unionArmsSliceAux r.tags tid.toNat (cnt.toNat - (j.toNat + 1))
                        (off.toNat + 2 * (j.toNat + 1)) (r.tags[idx.toNat]'(by wnf_omega))))) := by
              conv => lhs
              rw [show cnt.toNat - j.toNat = (cnt.toNat - (j.toNat + 1)) + 1 by wnf_omega]
              conv => lhs; unfold unionArmsSliceAux
              have hget0 : r.tags[off.toNat + 2 * j.toNat]'(by wnf_omega) =
                  r.tags[idx.toNat]'(by wnf_omega) := by simp only [hidxEq]
              have hget1 : r.tags[off.toNat + 2 * j.toNat + 1]'(by wnf_omega) =
                  r.tags[idx.toNat + 1]'hidx1 := by simp only [hidxEq]
              simp only [show off.toNat + 2 * j.toNat + 1 < r.tags.size by wnf_omega, ↓reduceDIte,
                hget0, hget1, Bool.and_assoc,
                show off.toNat + 2 * j.toNat + 2 = off.toNat + 2 * (j.toNat + 1) by wnf_omega]
            c0_hsplit_nobound
            · have hnotLt : ¬ (UInt64.ofBitVec prev < r.tags[idx.toNat]'(by wnf_omega)) := by
                change ¬ (prev.toNat < _); wnf_omega
              clear hc
              have hf : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = false := by
                rw [hEq, hStep]; simp only [hnotLt, decide_false, Bool.false_and]
              frecipe vmRetRw hf hQ
            · have hltT : UInt64.ofBitVec prev < r.tags[idx.toNat]'(by wnf_omega) := by
                change prev.toNat < _; wnf_omega
              clear hc; c0_hsplit_nobound
              · have hne0 : (r.tags[idx.toNat + 1]'hidx1 >>> 32 == 0) = false :=
                  beq_false_of_ne (fun h => hc (congrArg UInt64.toBitVec h))
                clear hc
                have hf : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = false := by
                  rw [hEq, hStep, hne0]; simp only [Bool.false_and, Bool.and_false]
                frecipe vmRetRw hf hQ
              · have hhi0' : (r.tags[idx.toNat + 1]'hidx1 >>> 32 == 0) = true :=
                  beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq hc)
                clear hc
                have hatEq : ((r.tags[idx.toNat + 1]'hidx1).toBitVec &&& 4294967295).toNat =
                    ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat := rfl
                c0_hsplit_nobound
                · have hnotLt : ¬ (((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat <
                      tid.toNat) := by wnf_omega
                  clear hc
                  have hf : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = false := by
                    rw [hEq, hStep, hhi0']
                    simp only [hltT, decide_true, hnotLt, decide_false,
                      Bool.false_and, Bool.true_and]
                  frecipe vmRetRw hf hQ
                · have hatLt :
                      ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat < tid.toNat := by
                    wnf_omega
                  clear hc
                  have hatDs :
                      ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat < ds.length := by
                    wnf_omega
                  refine wp_load_u64_idx depths
                    ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat
                    hatDs hmD (by dsimp only [Arg.val]; wnf_omega) ?_
                  have hdSpec :
                      (ds[((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat]'hatDs).toNat =
                      nodeDepth r ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat ∧
                      nodeDepth r ((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat <
                        2 ^ 32 := by
                    have h1 := hdsEq _ hatLt
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hatDs] at h1
                    exact h1
                  have hmaxStep : maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat
                        (j.toNat + 1) =
                      max (ds[((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat]'hatDs).toNat
                        md.toNat := by
                    dsimp only [maxUnionDepth, maxUnionDepthLoop]
                    dsimp only [maxUnionDepth] at hmdEq
                    have hEqIdx : off.toNat + 2 * j.toNat + 1 = idx.toNat + 1 := by wnf_omega
                    have hgetEq : r.tags[off.toNat + 2 * j.toNat + 1]'(by wnf_omega) =
                        r.tags[idx.toNat + 1]'hidx1 := by simp only [hEqIdx]
                    simp only [show off.toNat + 2 * j.toNat + 1 < r.tags.size by wnf_omega,
                      ↓reduceDIte, hgetEq, hatLt, ← hmdEq]
                    rw [hdSpec.1]; rfl
                  have hj1' : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat (by wnf_omega)
                  refine wp_unroll_group fun Jm hJm => ?_
                  have hCont : ∀ md' : BitVec 64,
                      md'.toNat = max
                        (ds[((r.tags[idx.toNat + 1]'hidx1) &&& 0xFFFFFFFF).toNat]'hatDs).toNat
                        md.toNat → Jm (md', ()) ml := fun md' hmd' => by
                    refine hJm (md', ()) ml ?_; c0_hsteps_nogrp_nobound
                    refine ih _ ml (by dsimp only; rw [hj1']; wnf_omega)
                      ⟨rfl, by rw [hj1']; wnf_omega, by rw [hj1']; wnf_omega,
                        by rw [hj1', hmaxStep, hmd'], by wnf_omega, ?_⟩
                    rw [hEq, hStep, hj1']
                    simp only [hltT, decide_true, hhi0', hatLt, Bool.true_and]
                  clear hJm
                  c0_hsplit_nobound
                  · frecipe vmRet (hCont _ (by wnf_omega))
                  · frecipe vmRet (hCont md (by wnf_omega))
          · have hjeq : j.toNat = cnt.toNat := by wnf_omega
            clear hc; c0_hsteps_nogrp_nobound
            have ht : unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat = true := by
              rw [hEq, hjeq, Nat.sub_self]; rfl
            have hret : 1 + md = BitVec.ofNat 64
                (1 + maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat cnt.toNat) := by
              rw [← hjeq, ← hmdEq]; wnf_omega
            rw [ht] at hQ; rw [hret]; exact hQ

public theorem bare_check_struct_fields_wp (Γ : Env) (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec) :
    ∀ xs m Q X, checkStructFieldsSpec xs m Q X →
      Func.wp Γ bare_check_struct_fields_body xs m Q X := by
  rintro ⟨rom, fieldsBoff, off, cnt, tid, depths, ⟨⟩⟩ mem Q X
    ⟨r, ds, R, hm, hfit, hfb, hbd, htidN, htidDs, hdsLen, hdsEq, hQ⟩
  have hfitB := rom_fit_bounds hfit
  have hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  unfold Func.wp bare_check_struct_fields_body
  c0_hsplit_nobound
  · have hc0 : cnt.toNat = 0 := congrArg BitVec.toNat hc
    clear hc
    have hf : structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat = false := by
      unfold structFieldsSliceB; rw [hc0]; rfl
    frecipe vmRetRw hf hQ
  · have hcPos : 1 ≤ cnt.toNat := by
      have : cnt.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); wnf_omega
    clear hc
    have hUnf0 : structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat =
        structFieldsSliceAux r.fields r.nodes tid.toNat cnt.toNat off.toNat := by
      unfold structFieldsSliceB
      simp only [hcPos, hbd, decide_true, Bool.true_and]
    c0_hsteps_nogrp_nobound
    refine wp_loop_inv (ts := [i64, i64])
      (fun (md, j, ()) ml =>
        ml = mem ∧ j.toNat ≤ cnt.toNat ∧
        md.toNat = maxStructDepth r.nodes r.tags r.fields tid.toNat off.toNat j.toNat ∧
        md.toNat < 2 ^ 32 ∧
        structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat =
          structFieldsSliceAux r.fields r.nodes tid.toNat (cnt.toNat - j.toNat)
            (off.toNat + j.toNat))
      (fun (_, j, ()) _ => cnt.toNat - j.toNat)
      (fun J hJ => ?_) (fun J (md, j, ()) ml hinv ih => ?_)
    · c0_hsteps_nogrp_nobound
      refine hJ _ mem ⟨rfl, Nat.zero_le _, rfl,
        by decide, ?_⟩
      rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero, Nat.add_zero]; exact hUnf0
    · rcases hinv with ⟨rfl, hjLe, hmdEq, hmdLt, hEq⟩
      c0_hsplit_nobound
      · have hjLt : j.toNat < cnt.toNat := hc; clear hc
        have hjIdx : off.toNat + j.toNat < r.fields.size := by wnf_omega
        c0_hsteps_nogrp_nobound
        refine call_rom_field_u32 hRD32 hmR hfit hjIdx (by frecipe romOff) ?_
        have hftBv : (BitVec.ofNat 64 (r.fields[off.toNat + j.toNat]'hjIdx).toNat).toNat =
            (r.fields[off.toNat + j.toNat]'hjIdx).toNat := by wnf_omega
        have hStep : structFieldsSliceAux r.fields r.nodes tid.toNat (cnt.toNat - j.toNat)
              (off.toNat + j.toNat) =
            if h1 : (r.fields[off.toNat + j.toNat]'hjIdx).toNat < tid.toNat then
              if h2 : (r.fields[off.toNat + j.toNat]'hjIdx).toNat < r.nodes.size then
                ((r.nodes[(r.fields[off.toNat + j.toNat]'hjIdx).toNat]'h2).opc != opVoid) &&
                  structFieldsSliceAux r.fields r.nodes tid.toNat (cnt.toNat - (j.toNat + 1))
                    (off.toNat + j.toNat + 1)
              else false
            else false := by
          conv => lhs; rw [show cnt.toNat - j.toNat = (cnt.toNat - (j.toNat + 1)) + 1 by wnf_omega]
          conv => lhs; unfold structFieldsSliceAux
          simp only [hjIdx, ↓reduceDIte]
        c0_hsplit_nobound
        · have hnotLt : ¬ ((r.fields[off.toNat + j.toNat]'hjIdx).toNat < tid.toNat) := by wnf_omega
          clear hc
          have hf : structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat = false := by
            rw [hEq, hStep]; simp only [hnotLt, ↓reduceDIte]
          frecipe vmRetRw hf hQ
        · have hftLt : (r.fields[off.toNat + j.toNat]'hjIdx).toNat < tid.toNat := by wnf_omega
          clear hc
          have hftN : (r.fields[off.toNat + j.toNat]'hjIdx).toNat < r.nodes.size := by wnf_omega
          have hftDs : (r.fields[off.toNat + j.toNat]'hjIdx).toNat < ds.length := by wnf_omega
          c0_hstep_nobound; c0_hstep_nobound
          refine wp_load_rom_opc hftN hfit hmR (by frecipe romOff) ?_
          c0_hsplit_nobound
          · have hv : (r.nodes[(r.fields[off.toNat + j.toNat]'hjIdx).toNat]'hftN).opc = opVoid :=
              u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hc)
            clear hc
            have hf : structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat =
                false := by
              rw [hEq, hStep]; simp only [hftLt, hftN, ↓reduceDIte, hv, bne_self_eq_false,
                Bool.false_and]
            frecipe vmRetRw hf hQ
          · have hnv : ((r.nodes[(r.fields[off.toNat + j.toNat]'hjIdx).toNat]'hftN).opc !=
                opVoid) = true :=
              bne_iff_ne.mpr (fun h =>
                hc ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mpr (by rw [h]; rfl)))
            clear hc
            refine wp_load_u64_idx depths (r.fields[off.toNat + j.toNat]'hjIdx).toNat
              hftDs hmD (by dsimp only [Arg.val]; wnf_omega) ?_
            have hdSpec : (ds[(r.fields[off.toNat + j.toNat]'hjIdx).toNat]'hftDs).toNat =
                nodeDepth r (r.fields[off.toNat + j.toNat]'hjIdx).toNat ∧
                nodeDepth r (r.fields[off.toNat + j.toNat]'hjIdx).toNat < 2 ^ 32 := by
              have h1 := hdsEq _ hftLt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hftDs] at h1
              exact h1
            have hmaxStep : maxStructDepth r.nodes r.tags r.fields tid.toNat off.toNat
                  (j.toNat + 1) =
                max (ds[(r.fields[off.toNat + j.toNat]'hjIdx).toNat]'hftDs).toNat md.toNat := by
              dsimp only [maxStructDepth, maxStructDepthLoop]
              dsimp only [maxStructDepth] at hmdEq
              simp only [hjIdx, ↓reduceDIte, hftLt, ← hmdEq]
              rw [hdSpec.1]; rfl
            have hj1' : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat (by wnf_omega)
            refine wp_unroll_group fun Jm hJm => ?_
            have hCont : ∀ md' : BitVec 64,
                md'.toNat = max (ds[(r.fields[off.toNat + j.toNat]'hjIdx).toNat]'hftDs).toNat
                  md.toNat → Jm (md', ()) ml := fun md' hmd' => by
              refine hJm (md', ()) ml ?_; c0_hsteps_nogrp_nobound
              refine ih _ ml (by dsimp only; rw [hj1']; wnf_omega)
                ⟨rfl, by rw [hj1']; wnf_omega, by rw [hj1', hmaxStep, hmd'], by wnf_omega, ?_⟩
              rw [hEq, hStep, hj1',
                show off.toNat + (j.toNat + 1) = off.toNat + j.toNat + 1 by wnf_omega]
              simp only [hftLt, hftN, ↓reduceDIte, hnv, Bool.true_and]
            clear hJm
            c0_hsplit_nobound
            · frecipe vmRet (hCont _ (by wnf_omega))
            · frecipe vmRet (hCont md (by wnf_omega))
      · have hjeq : j.toNat = cnt.toNat := by wnf_omega
        clear hc; c0_hsteps_nogrp_nobound
        have ht : structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat = true := by
          rw [hEq, hjeq, Nat.sub_self]; rfl
        have hret : 1 + md = BitVec.ofNat 64
            (1 + maxStructDepth r.nodes r.tags r.fields tid.toNat off.toNat cnt.toNat) := by
          rw [← hjeq, ← hmdEq]; wnf_omega
        rw [ht] at hQ; rw [hret]; exact hQ

public theorem romNodeDepth_eq_zero_of_leaf {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (h : (r.nodes[tid]'htid).opc = opUint ∨ (r.nodes[tid]'htid).opc = opInt ∨
      (r.nodes[tid]'htid).opc = opFixed ∨ (r.nodes[tid]'htid).opc = opBool ∨
      (r.nodes[tid]'htid).opc = opVoid ∨ (r.nodes[tid]'htid).opc = opStr ∨
      (r.nodes[tid]'htid).opc = opDataVar ∨ (r.nodes[tid]'htid).opc = opEnum) :
    nodeDepth r tid = 0 := by
  unfold nodeDepth romNodeDepth
  simp only [htid, ↓reduceDIte]
  rcases h with h | h | h | h | h | h | h | h <;> simp [h, opUint, opInt, opFixed, opBool, opVoid,
    opStr, opDataVar, opEnum, opOpt, opListVar, opListFixed, opMap, opUnion, opStruct]

public theorem maxUnionDepth_le_of_lt {r : BareRom} {tid off cnt lim : Nat}
    (h : ∀ k, k < tid → nodeDepth r k ≤ lim) :
    maxUnionDepth r.nodes r.tags r.fields tid off cnt ≤ lim := by
  induction cnt with
  | zero => dsimp only [maxUnionDepth, maxUnionDepthLoop]; exact Nat.zero_le _
  | succ k ih =>
    dsimp only [maxUnionDepth, maxUnionDepthLoop]
    by_cases hidx : off + 2 * k + 1 < r.tags.size
    · simp only [hidx, ↓reduceDIte]
      by_cases hlt : ((r.tags[off + 2 * k + 1]'hidx) &&& 0xFFFFFFFF).toNat < tid
      · simp only [hlt, ↓reduceDIte]; exact Nat.max_le.mpr ⟨h _ hlt, ih⟩
      · simp only [hlt, ↓reduceDIte]; exact Nat.max_le.mpr ⟨Nat.zero_le _, ih⟩
    · simp only [hidx, ↓reduceDIte]; exact Nat.max_le.mpr ⟨Nat.zero_le _, ih⟩

public theorem maxStructDepth_le_of_lt {r : BareRom} {tid off cnt lim : Nat}
    (h : ∀ k, k < tid → nodeDepth r k ≤ lim) :
    maxStructDepth r.nodes r.tags r.fields tid off cnt ≤ lim := by
  induction cnt with
  | zero => dsimp only [maxStructDepth, maxStructDepthLoop]; exact Nat.zero_le _
  | succ k ih =>
    dsimp only [maxStructDepth, maxStructDepthLoop]
    by_cases hidx : off + k < r.fields.size
    · simp only [hidx, ↓reduceDIte]
      by_cases hlt : (r.fields[off + k]'hidx).toNat < tid
      · simp only [hlt, ↓reduceDIte]; exact Nat.max_le.mpr ⟨h _ hlt, ih⟩
      · simp only [hlt, ↓reduceDIte]; exact Nat.max_le.mpr ⟨Nat.zero_le _, ih⟩
    · simp only [hidx, ↓reduceDIte]; exact Nat.max_le.mpr ⟨Nat.zero_le _, ih⟩

end LeanQbe.T.Frontend.Bare.Vm
