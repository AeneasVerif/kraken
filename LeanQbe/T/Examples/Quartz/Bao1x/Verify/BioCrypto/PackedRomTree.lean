/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes

/-!
# Compact 4-ary Packed ROM Tree (`BioCrypto.PackedRomTree`)

Defines a 4-ary depth-`d` radix tree packing four little-endian 16-bit halfwords per `BitVec 64`
and four `BitVec 64` words (`16` halfwords / `32` bytes) per `.leaf`:
- Depth `4` covers `16 * 4^4 = 4,096` halfwords (`8 KiB`), giving `<= 4`-hop O(log₄ N) lookup
  across a full `4 KiB` Baochip-1x BIO IMEM (`2,048` halfwords).
- Depth `5` covers `16 * 4^5 = 16,384` halfwords (`32 KiB`).
- All lookup and builder definitions are `noncomputable` so zero LCNF/IR bloat is emitted into
  `.olean.private`, while remaining 100% reducible inside the Lean kernel (`by rfl` / `by decide`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-- Compact 4-ary radix tree of 16-bit halfwords packed 4 per `BitVec 64`:
- `zero`: all-zero subtree (`0x0000#16` everywhere),
- `leaf w0 w1 w2 w3`: 4 `BitVec 64` words = 16 halfwords (`32` bytes),
- `node c0 c1 c2 c3`: 4 child subtrees. -/
inductive PackedRomTree where
  | zero
  | leaf (w0 w1 w2 w3 : BitVec 64)
  | node (c0 c1 c2 c3 : PackedRomTree)
  deriving DecidableEq

/-- Halfword capacity of a depth-`d` `PackedRomTree` (`16 * 4^d` halfwords = `32 * 4^d` bytes). -/
abbrev PackedRomTree.capacity (depth : Nat) : Nat :=
  16 * 4 ^ depth

/-- Pack four little-endian 16-bit halfwords `(h0, h1, h2, h3)` into one `BitVec 64`. -/
noncomputable def packHalf64 (h0 h1 h2 h3 : BitVec 16) : BitVec 64 :=
  h3 ++ h2 ++ h1 ++ h0

/-- Extract lane `lane % 4` (`0..3`) as a 16-bit halfword from a packed `BitVec 64`. -/
noncomputable def extractHalf64 (w : BitVec 64) (lane : Nat) : BitVec 16 :=
  match lane % 4 with
  | 0 => w.extractLsb' 0 16
  | 1 => w.extractLsb' 16 16
  | 2 => w.extractLsb' 32 16
  | _ => w.extractLsb' 48 16

/-- Smart leaf constructor collapsing an all-zero 16-halfword block to `.zero`. -/
noncomputable def PackedRomTree.mkLeaf (w0 w1 w2 w3 : BitVec 64) : PackedRomTree :=
  if w0 == 0#64 && w1 == 0#64 && w2 == 0#64 && w3 == 0#64 then .zero
  else .leaf w0 w1 w2 w3

/-- Test whether a `PackedRomTree` is the canonical all-zero `.zero` node. -/
noncomputable def PackedRomTree.isZero : PackedRomTree → Bool
  | .zero => true
  | _ => false

/-- Smart node constructor collapsing four `.zero` children to `.zero`. -/
noncomputable def PackedRomTree.mkNode (c0 c1 c2 c3 : PackedRomTree) : PackedRomTree :=
  if c0.isZero && c1.isZero && c2.isZero && c3.isZero then .zero
  else .node c0 c1 c2 c3

/-- O(depth) lookup of halfword `idx` in a depth-`depth` `PackedRomTree` (`0#16` for `.zero`). -/
noncomputable def PackedRomTree.getHalf : Nat → PackedRomTree → Nat → BitVec 16
  | _, .zero, _ => 0#16
  | _, .leaf w0 w1 w2 w3, idx =>
    let w := match (idx / 4) % 4 with
      | 0 => w0
      | 1 => w1
      | 2 => w2
      | _ => w3
    extractHalf64 w idx
  | 0, .node c0 _ _ _, idx => c0.getHalf 0 idx
  | d + 1, .node c0 c1 c2 c3, idx =>
    match (idx / (16 * 4 ^ d)) % 4 with
    | 0 => c0.getHalf d idx
    | 1 => c1.getHalf d idx
    | 2 => c2.getHalf d idx
    | _ => c3.getHalf d idx

/-- O(depth) little-endian 32-bit word lookup at 32-bit word index `w` in a depth-`depth` tree. -/
noncomputable def PackedRomTree.getWord (depth : Nat) (t : PackedRomTree) (w : Nat) : BitVec 32 :=
  t.getHalf depth (2 * w + 1) ++ t.getHalf depth (2 * w)

/-- Build a depth-`depth` `PackedRomTree` from `hws` starting at halfword offset `base`
(out-of-bounds indices default to `0#16`). -/
noncomputable def PackedRomTree.ofHalfwordsAt (hws : List (BitVec 16)) :
    Nat → Nat → PackedRomTree
  | 0, base =>
    let g (k : Nat) := hws.getD (base + k) 0#16
    mkLeaf
      (packHalf64 (g 0) (g 1) (g 2) (g 3))
      (packHalf64 (g 4) (g 5) (g 6) (g 7))
      (packHalf64 (g 8) (g 9) (g 10) (g 11))
      (packHalf64 (g 12) (g 13) (g 14) (g 15))
  | d + 1, base =>
    if hws.length ≤ base then
      .zero
    else
      let stride := 16 * 4 ^ d
      mkNode
        (ofHalfwordsAt hws d base)
        (ofHalfwordsAt hws d (base + stride))
        (ofHalfwordsAt hws d (base + 2 * stride))
        (ofHalfwordsAt hws d (base + 3 * stride))

/-- Build a depth-`depth` `PackedRomTree` (default depth `4`, covering `4,096` halfwords / `8 KiB`)
from a list of 16-bit halfwords. -/
noncomputable def PackedRomTree.ofHalfwords (hws : List (BitVec 16)) (depth : Nat := 4) :
    PackedRomTree :=
  ofHalfwordsAt hws depth 0

/-- Build a depth-`depth` `PackedRomTree` (default depth `4`, `<= 4` hops for `4 KiB` BIO IMEM)
for a `BioCryptoImage`'s linked `.text` halfword stream. -/
noncomputable def PackedRomTree.ofBioCryptoImage (img : BioCryptoImage) (depth : Nat := 4) :
    PackedRomTree :=
  ofHalfwords img.textHalfwords depth

/-! ## Soundness Proofs -/

private theorem extractHalf64_zero (lane : Nat) : extractHalf64 0#64 lane = 0#16 := by
  unfold extractHalf64
  match lane % 4, Nat.mod_lt lane (by omega : 0 < 4) with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem extractHalf64_packHalf64 (h0 h1 h2 h3 : BitVec 16) (lane : Nat) :
    extractHalf64 (packHalf64 h0 h1 h2 h3) lane =
      match lane % 4 with
      | 0 => h0
      | 1 => h1
      | 2 => h2
      | _ => h3 := by
  unfold extractHalf64 packHalf64
  match lane % 4, Nat.mod_lt lane (by omega : 0 < 4) with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    grind

private theorem getHalf_mkLeaf (w0 w1 w2 w3 : BitVec 64) (d idx : Nat) :
    (PackedRomTree.mkLeaf w0 w1 w2 w3).getHalf d idx =
      (PackedRomTree.leaf w0 w1 w2 w3).getHalf d idx := by
  unfold PackedRomTree.mkLeaf
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [PackedRomTree.getHalf]
    match (idx / 4) % 4, Nat.mod_lt (idx / 4) (by omega : 0 < 4) with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact (extractHalf64_zero idx).symm
  · rfl

private theorem isZero_eq_true {t : PackedRomTree} (h : t.isZero = true) : t = .zero := by
  cases t with
  | zero => rfl
  | leaf _ _ _ _ | node _ _ _ _ => cases h

private theorem getHalf_mkNode (c0 c1 c2 c3 : PackedRomTree) (d idx : Nat) :
    (PackedRomTree.mkNode c0 c1 c2 c3).getHalf (d + 1) idx =
      (PackedRomTree.node c0 c1 c2 c3).getHalf (d + 1) idx := by
  unfold PackedRomTree.mkNode
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    rw [isZero_eq_true h0, isZero_eq_true h1, isZero_eq_true h2, isZero_eq_true h3]
    simp only [PackedRomTree.getHalf]
    match (idx / (16 * 4 ^ d)) % 4, Nat.mod_lt (idx / (16 * 4 ^ d)) (by omega : 0 < 4) with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · rfl

private theorem getHalf_add_mul_capacity (t : PackedRomTree) (d m r : Nat) :
    t.getHalf d (m * (16 * 4 ^ d) + r) = t.getHalf d r := by
  induction t generalizing d m with
  | zero => rfl
  | leaf w0 w1 w2 w3 =>
    have hmul : m * (16 * 4 ^ d) + r = (m * 4 ^ d) * 16 + r := by ac_rfl
    have h1 : (m * (16 * 4 ^ d) + r) / 4 % 4 = (r / 4) % 4 := by
      rw [hmul]
      omega
    have h2 : (m * (16 * 4 ^ d) + r) % 4 = r % 4 := by
      rw [hmul]
      omega
    simp only [PackedRomTree.getHalf, h1, extractHalf64, h2]
  | node c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    cases d with
    | zero => exact ih0 0 m
    | succ d =>
      have hpos : 0 < 16 * 4 ^ d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hmul : m * (16 * 4 ^ (d + 1)) + r = (m * 4) * (16 * 4 ^ d) + r := by
        rw [Nat.pow_succ]
        ac_rfl
      have hq : (m * (16 * 4 ^ (d + 1)) + r) / (16 * 4 ^ d) % 4 = (r / (16 * 4 ^ d)) % 4 := by
        rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      simp only [PackedRomTree.getHalf, hq]
      match (r / (16 * 4 ^ d)) % 4, Nat.mod_lt (r / (16 * 4 ^ d)) (by omega : 0 < 4) with
      | 0, _ =>
        rw [hmul]
        exact ih0 d (m * 4)
      | 1, _ =>
        rw [hmul]
        exact ih1 d (m * 4)
      | 2, _ =>
        rw [hmul]
        exact ih2 d (m * 4)
      | 3, _ =>
        rw [hmul]
        exact ih3 d (m * 4)

private theorem extractHalf64_pack4 (f : Nat → BitVec 16) (off idx : Nat) :
    extractHalf64 (packHalf64 (f off) (f (off + 1)) (f (off + 2)) (f (off + 3))) idx =
      f (off + idx % 4) := by
  rw [extractHalf64_packHalf64]
  have h : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h]

private theorem getHalf_ofHalfwordsAt (hws : List (BitVec 16)) (d base idx : Nat)
    (hidx : idx < PackedRomTree.capacity d) :
    (PackedRomTree.ofHalfwordsAt hws d base).getHalf d idx = hws.getD (base + idx) 0#16 := by
  induction d generalizing base idx with
  | zero =>
    simp only [PackedRomTree.ofHalfwordsAt, getHalf_mkLeaf, PackedRomTree.getHalf]
    have hlt : idx < 16 := by simpa [PackedRomTree.capacity] using hidx
    rw [Nat.mod_eq_of_lt (by omega : idx / 4 < 4)]
    have hq : idx / 4 = 0 ∨ idx / 4 = 1 ∨ idx / 4 = 2 ∨ idx / 4 = 3 := by omega
    let f (k : Nat) := hws.getD (base + k) 0#16
    rcases hq with hq | hq | hq | hq
    · simp only [hq]
      simpa [f, show 0 + idx % 4 = idx by omega] using extractHalf64_pack4 f 0 idx
    · simp only [hq]
      simpa [f, show 4 + idx % 4 = idx by omega] using extractHalf64_pack4 f 4 idx
    · simp only [hq]
      simpa [f, show 8 + idx % 4 = idx by omega] using extractHalf64_pack4 f 8 idx
    · simp only [hq]
      simpa [f, show 12 + idx % 4 = idx by omega] using extractHalf64_pack4 f 12 idx
  | succ d ih =>
    simp only [PackedRomTree.ofHalfwordsAt]
    split
    · rename_i hle
      simp only [PackedRomTree.getHalf, List.getD]
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · rw [getHalf_mkNode, PackedRomTree.getHalf]
      let stride := 16 * 4 ^ d
      have hpos : 0 < stride := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hcap : idx < 4 * stride := by
        simp only [PackedRomTree.capacity, Nat.pow_succ] at hidx
        omega
      have hq : idx / stride < 4 := Nat.div_lt_of_lt_mul (by omega)
      have hr : idx % stride < stride := Nat.mod_lt idx hpos
      change (match idx / stride % 4 with
        | 0 => (PackedRomTree.ofHalfwordsAt hws d base).getHalf d idx
        | 1 => (PackedRomTree.ofHalfwordsAt hws d (base + stride)).getHalf d idx
        | 2 => (PackedRomTree.ofHalfwordsAt hws d (base + 2 * stride)).getHalf d idx
        | _ => (PackedRomTree.ofHalfwordsAt hws d (base + 3 * stride)).getHalf d idx) = _
      rw [Nat.mod_eq_of_lt hq]
      have hdecomp : idx = (idx / stride) * stride + idx % stride := by
        rw [Nat.mul_comm]
        exact (Nat.div_add_mod idx stride).symm
      match hqv : idx / stride, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only
        rw [hdecomp, getHalf_add_mul_capacity]
        simpa [hqv, Nat.add_assoc] using ih (base + (idx / stride) * stride) (idx % stride) hr

/-- Soundness of `PackedRomTree.getHalf` on `PackedRomTree.ofHalfwords`: for any halfword index
within `PackedRomTree.capacity depth` (`4,096` halfwords / `8 KiB` at depth `4`), tree lookup
agrees exactly with `hws.getD idx 0#16`. -/
theorem PackedRomTree.getHalf_ofHalfwords (hws : List (BitVec 16)) (depth idx : Nat)
    (hidx : idx < PackedRomTree.capacity depth) :
    (PackedRomTree.ofHalfwords hws depth).getHalf depth idx = hws.getD idx 0#16 := by
  simpa [PackedRomTree.ofHalfwords] using getHalf_ofHalfwordsAt hws depth 0 idx hidx

/-- Exact in-bounds indexing bridge from `PackedRomTree.getHalf` to `List.getElem`. -/
theorem PackedRomTree.getHalf_ofHalfwords_eq_getElem (hws : List (BitVec 16)) (depth idx : Nat)
    (hidx : idx < PackedRomTree.capacity depth) (hlt : idx < hws.length) :
    (PackedRomTree.ofHalfwords hws depth).getHalf depth idx = hws[idx] := by
  rw [getHalf_ofHalfwords hws depth idx hidx]
  simp [List.getD, List.getElem?_eq_getElem hlt]

/-- Soundness bridge from `PackedRomTree.ofBioCryptoImage` to `BioCryptoImage.textHalfwords`. -/
theorem PackedRomTree.getHalf_ofBioCryptoImage (img : BioCryptoImage) (depth idx : Nat)
    (hidx : idx < PackedRomTree.capacity depth) :
    (PackedRomTree.ofBioCryptoImage img depth).getHalf depth idx =
      img.textHalfwords.getD idx 0#16 :=
  getHalf_ofHalfwords img.textHalfwords depth idx hidx

/-- In-bounds indexing bridge from `PackedRomTree.ofBioCryptoImage` to
`img.textHalfwords[idx]`. -/
theorem PackedRomTree.getHalf_ofBioCryptoImage_eq_getElem (img : BioCryptoImage) (depth idx : Nat)
    (hidx : idx < PackedRomTree.capacity depth) (hlt : idx < img.textHalfwords.length) :
    (PackedRomTree.ofBioCryptoImage img depth).getHalf depth idx = img.textHalfwords[idx] :=
  getHalf_ofHalfwords_eq_getElem img.textHalfwords depth idx hidx hlt

/-- Soundness of 32-bit little-endian word lookup on `PackedRomTree.ofBioCryptoImage`. -/
theorem PackedRomTree.getWord_ofBioCryptoImage (img : BioCryptoImage) (depth w : Nat)
    (hw : 2 * w + 1 < PackedRomTree.capacity depth) :
    (PackedRomTree.ofBioCryptoImage img depth).getWord depth w =
      img.textHalfwords.getD (2 * w + 1) 0#16 ++ img.textHalfwords.getD (2 * w) 0#16 := by
  unfold PackedRomTree.getWord
  rw [getHalf_ofBioCryptoImage img depth (2 * w + 1) hw,
    getHalf_ofBioCryptoImage img depth (2 * w) (by omega)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
