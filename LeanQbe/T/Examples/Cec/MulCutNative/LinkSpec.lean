/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.Spec
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
import LeanQbe.T.Examples.CircuitLib.RadixTree
import LeanQbe.T.Logic.BytesWord

public section

/-!
# `MulCutNative` v2 Linkage Specification & Compositional Soundness
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkSpec`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `FastInterp`/`Kissat`/`Bao1x` imports) specification
and soundness proofs closing all four `MulStage1` linkage obligations inside `MulCutNative` v2:

1. **Framed Buffer Codec (`packFramedBytes`, `unpackFramedBytesAux`, `unpackFramedBytes_pack`):**
   Length-prefixed (`u32` LE) 4-byte-aligned framing for `cutsAndSubBuf` (`[mul1Sub, mul1Shell,
   goldCut, implCut]`) and `bvpLanesBuf` (`[bvp_0, ..., bvp_{nLanes-1}]`), unconditionally
   injective for sub-buffers `< 2^32` bytes.
2. **Word-Level `CEC2` Parser Bridge (`cec2ValidBs`, `parseCecProb_of_cec2ValidBs`):**
   Bridges linear read-only `word32At` checks directly to `Cec.Ref.parseCecProb`.
3. **Word-Level `BVP1` Lane Parser Bridge (`bvpLaneValidBs`, `bvpLane_unsat_outs_eq`):**
   Bridges linear read-only `word32At` checks directly to `BVProgInit.parse` and proves that
   `prog.Unsat` implies bit-for-bit equality across all `sliceLen` outputs for every PI valuation.
4. **Complete Linkage Spec (`MulCutLinkOk`) & Top-Level Theorem
   (`miterEquiv_mul1Sub_of_mulCutLinkOk`):**
   Discharges `hMulDims`, `hMul1Link`, `hMul1Shell`, and `hMul1Lanes` simultaneously, lifting
   `aigCutSubstCheckProc` (`Gold` + `Impl`) + `mulCutLinkCheckProc` + `MiterEquiv mul1ShellProb` +
   `BVP1` UNSAT packs directly into `MiterEquiv mul1SubProb.toMiter` with zero unproved gaps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Constants & Framed Byte-Slice Codec -/

/-- Wire magic for `MulCutLink` witness buffers (`"MCL1"` little-endian). -/
@[expose] def mulCutLinkMagic : UInt32 := 0x314C434D

/-- Wire version for `MulCutLink` witness buffers (`1`). -/
@[expose] def mulCutLinkVersion : UInt32 := 1

/-- Maximum lane count accepted by `mul_cut_link_check`. -/
@[expose] def mulCutLinkMaxLanes : Nat := 1024

/-- Maximum slice width per `BVP1` lane buffer (`1..128`). -/
@[expose] def mulCutLinkMaxSliceLen : Nat := 128

/-- Sentinel `UInt32` marking an unmapped PI or out-of-COI lane gate (`0xFFFFFFFF`). -/
@[expose] def mulCutLinkUnmapped : UInt32 := 0xFFFFFFFF

/-- Frame a list of byte buffers as `[len_0:u32][b_0][len_1:u32][b_1]...`. -/
@[expose] def packFramedBytes (items : List (List UInt8)) : List UInt8 :=
  items.flatMap fun b => u32ToBytesLE (UInt32.ofNat b.length) ++ b

/-- Unpack `k` framed 4-byte-aligned sub-buffers starting at byte offset `pos`. -/
@[expose] def unpackFramedBytesAux : Nat → List UInt8 → Nat → Option (List (List UInt8) × Nat)
  | 0, _, pos => some ([], pos)
  | k + 1, bs, pos =>
    if pos + 4 ≤ bs.length ∧ pos % 4 = 0 then
      let len := (word32At bs (pos / 4)).toNat
      if len % 4 = 0 ∧ pos + 4 + len ≤ bs.length then
        let item := (bs.drop (pos + 4)).take len
        match unpackFramedBytesAux k bs (pos + 4 + len) with
        | some (rest, finPos) => some (item :: rest, finPos)
        | none => none
      else none
    else none

theorem word32At_u32ToBytesLE_append (w : UInt32) (rest : List UInt8) :
    word32At (u32ToBytesLE w ++ rest) 0 = w := by
  have hb : ∀ (b : UInt8), BitVec.ofNat 32 b.toNat = BytesWord.u8Bv 32 b := fun b =>
    BitVec.eq_of_toNat_eq (by simp [BytesWord.u8Bv])
  have hk : ∀ (k : Nat), UInt8.ofNat ((w.toNat / 2 ^ (8 * k)) % 256) =
      BytesWord.byteOf w.toBitVec k := fun k => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [BytesWord.byteOf, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  unfold word32At word32AtBv u32ToBytesLE
  simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, hb]
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
  change UInt32.ofBitVec (BytesWord.packU32LE _ _ _ _) = w
  rw [h0, h1, h2, h3, BytesWord.packU32LE_byteOf]

private theorem ls_mul4_add (k i : Nat) : 4 * k + 4 * i = 4 * (k + i) := (Nat.mul_add 4 k i).symm
private theorem ls_mul4_add_c (k i c : Nat) : 4 * k + (4 * i + c) = 4 * (k + i) + c := by
  rw [← Nat.add_assoc, ← Nat.mul_add]
private theorem ls_lt_of_add4 {a c n : Nat} (hc : c < 4) (h : a + 4 ≤ n) : a + c < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc a) h
private theorem ls_mul4_step {off k len : Nat} (h : 4 * (off + (k + 1)) ≤ len) :
    4 * off + 4 ≤ len ∧ 4 * (off + 1 + k) ≤ len := by
  have h1 : off + (k + 1) = off + 1 + k := by rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]
  have h2 : off + 1 ≤ off + (k + 1) := h1 ▸ Nat.le_add_right (off + 1) k
  exact ⟨Nat.mul_succ 4 off ▸ Nat.le_trans (Nat.mul_le_mul_left 4 h2) h, h1 ▸ h⟩
private theorem ls_mul2_add2 (a b : Nat) : a + 2 + 2 * b = a + 2 * (b + 1) := by
  rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2 (2 * b), ← Nat.add_assoc]
private theorem ls_add_sub_cancel_gt {i a : Nat} (h1 : ¬ i < a) (h2 : i ≠ a) :
    i - (a + 1) + 1 = i - a := by
  have hgt : a < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) h2.symm
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hgt)]
private theorem ls_mod4_add_iff {d pos : Nat} (hd4 : d % 4 = 0) :
    (d + pos) % 4 = 0 ↔ pos % 4 = 0 := by
  rw [Nat.add_mod, hd4, Nat.zero_add, Nat.mod_mod]
private theorem ls_div4_add {d pos : Nat} (hd4 : d % 4 = 0) :
    d / 4 + pos / 4 = (d + pos) / 4 := by
  have hdm : d = 4 * (d / 4) := by
    have := (Nat.div_add_mod d 4).symm; rwa [hd4, Nat.add_zero] at this
  conv => rhs; rw [hdm, Nat.mul_add_div (by decide : 0 < 4)]
private theorem ls_le_sub_iff {a d n : Nat} (hd : d ≤ n) : a ≤ n - d ↔ d + a ≤ n :=
  ⟨fun h => Nat.add_comm a d ▸ Nat.add_le_of_le_sub hd h,
   fun h => Nat.le_sub_of_add_le' h⟩

theorem word32At_drop_mul4 (bs : List UInt8) (k i : Nat) :
    word32At (bs.drop (4 * k)) i = word32At bs (k + i) := by
  unfold word32At word32AtBv
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
    ls_mul4_add k i, ls_mul4_add_c k i 1, ls_mul4_add_c k i 2, ls_mul4_add_c k i 3]

theorem word32At_take_of_lt (bs : List UInt8) (n i : Nat) (h : 4 * i + 4 ≤ n) :
    word32At (bs.take n) i = word32At bs i := by
  unfold word32At word32AtBv
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h),
    List.getElem?_take_of_lt (ls_lt_of_add4 (by decide : 1 < 4) h),
    List.getElem?_take_of_lt (ls_lt_of_add4 (by decide : 2 < 4) h),
    List.getElem?_take_of_lt (ls_lt_of_add4 (by decide : 3 < 4) h)]

private theorem unpackFramedBytesAux_le (m : Nat) (xs : List UInt8) (q : Nat)
    (os : List (List UInt8)) (f : Nat) (h : unpackFramedBytesAux m xs q = some (os, f)) :
    q ≤ f := by
  induction m generalizing q os f with
  | zero =>
    simp only [unpackFramedBytesAux, Option.some.injEq, Prod.mk.injEq] at h
    exact Nat.le_of_eq h.2
  | succ m ih =>
    unfold unpackFramedBytesAux at h
    split at h <;> try cases h
    dsimp only at h
    split at h <;> try cases h
    cases hr : unpackFramedBytesAux m xs (q + 4 + (word32At xs (q / 4)).toNat) with
    | none => rw [hr] at h; cases h
    | some p' =>
      rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right q 4) (Nat.le_add_right _ _))
        (h.2 ▸ ih _ p'.1 p'.2 hr)

theorem unpackFramedBytesAux_shift :
    ∀ (k : Nat) (bs : List UInt8) (d pos : Nat) (out : List (List UInt8)) (fin : Nat),
      d % 4 = 0 → d ≤ bs.length →
      (unpackFramedBytesAux k (bs.drop d) pos = some (out, fin) ↔
        unpackFramedBytesAux k bs (d + pos) = some (out, d + fin))
  | 0, _, _, _, _, _ => by intro _ _; simp [unpackFramedBytesAux]
  | k + 1, bs, d, pos, out, fin => by
    intro hd4 hdle
    unfold unpackFramedBytesAux
    have hLen : (bs.drop d).length = bs.length - d := List.length_drop
    have hEq1 : (pos + 4 ≤ (bs.drop d).length ∧ pos % 4 = 0) ↔
        (d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0) := by
      rw [hLen, ls_le_sub_iff hdle, Nat.add_assoc, ls_mod4_add_iff hd4]
    by_cases hc1 : pos + 4 ≤ (bs.drop d).length ∧ pos % 4 = 0
    · have hc1' : d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0 := hEq1.mp hc1
      have hW : word32At (bs.drop d) (pos / 4) = word32At bs ((d + pos) / 4) := by
        have hdm : d = 4 * (d / 4) := by
          have := (Nat.div_add_mod d 4).symm; rwa [hd4, Nat.add_zero] at this
        conv => lhs; rw [hdm]
        rw [word32At_drop_mul4, ls_div4_add hd4]
      rw [ite_eq_left hc1, ite_eq_left hc1']; dsimp only; rw [hW]
      let len := (word32At bs ((d + pos) / 4)).toNat
      have hEq2 : (len % 4 = 0 ∧ pos + 4 + len ≤ (bs.drop d).length) ↔
          (len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length) := by
        rw [hLen, ls_le_sub_iff hdle, ← Nat.add_assoc, ← Nat.add_assoc]
      by_cases hc2 : len % 4 = 0 ∧ pos + 4 + len ≤ (bs.drop d).length
      · have hc2' : len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length := hEq2.mp hc2
        dsimp only [len] at hc2 hc2'
        rw [ite_eq_left hc2, ite_eq_left hc2', List.drop_drop, ← Nat.add_assoc]
        cases hRec : unpackFramedBytesAux k (bs.drop d) (pos + 4 + len) with
        | none =>
          have hRec' : unpackFramedBytesAux k bs (d + pos + 4 + len) = none := by
            cases h2 : unpackFramedBytesAux k bs (d + pos + 4 + len) with
            | none => rfl
            | some p =>
              have hge : d ≤ p.2 := Nat.le_trans
                (Nat.le_trans (Nat.le_trans (Nat.le_add_right d pos) (Nat.le_add_right _ 4))
                  (Nat.le_add_right _ len))
                (unpackFramedBytesAux_le k bs (d + pos + 4 + len) p.1 p.2 h2)
              have h2' : unpackFramedBytesAux k bs (d + (pos + 4 + len)) =
                  some (p.1, d + (p.2 - d)) := by
                rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_sub_cancel' hge]; exact h2
              have := (unpackFramedBytesAux_shift k bs d (pos + 4 + len) p.1 (p.2 - d)
                hd4 hdle).mpr h2'
              rw [hRec] at this; cases this
          rw [hRec']; simp
        | some p =>
          have hRec' := (unpackFramedBytesAux_shift k bs d (pos + 4 + len) p.1 p.2 hd4 hdle).mp hRec
          rw [← Nat.add_assoc, ← Nat.add_assoc] at hRec'
          rw [hRec']
          simp only [Option.some.injEq, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, congrArg (d + ·) h2⟩,
                 fun ⟨h1, h2⟩ => ⟨h1, Nat.add_left_cancel h2⟩⟩
      · have hc2' : ¬ (len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length) := fun h => hc2 (hEq2.mpr h)
        dsimp only [len] at hc2 hc2'
        rw [ite_eq_right hc2, ite_eq_right hc2']; simp
    · have hc1' : ¬ (d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0) := fun h => hc1 (hEq1.mpr h)
      rw [ite_eq_right hc1, ite_eq_right hc1']; simp

/-- **Unconditional Framed Uniqueness (`unpackFramedBytes_pack_unique`):**
If `unpackFramedBytesAux n (packFramedBytes items) 0 = some (out, (packFramedBytes items).length)`
and every item has length `< 2^32`, then `out = items` (and `n = items.length`). -/
theorem unpackFramedBytes_pack_unique :
    ∀ (items : List (List UInt8)) (n : Nat) (out : List (List UInt8)),
      (∀ b ∈ items, b.length < 2 ^ 32) →
      unpackFramedBytesAux n (packFramedBytes items) 0 =
        some (out, (packFramedBytes items).length) →
      out = items
  | [], n, out, _, h => by
    cases n with
    | zero =>
      simp only [packFramedBytes, List.flatMap_nil, unpackFramedBytesAux, Option.some.injEq,
        Prod.mk.injEq] at h
      exact h.1.symm
    | succ k => simp [packFramedBytes, unpackFramedBytesAux] at h
  | b :: rest, n, out, hlt, h => by
    have hPack : packFramedBytes (b :: rest) =
        u32ToBytesLE (UInt32.ofNat b.length) ++ (b ++ packFramedBytes rest) := by
      simp [packFramedBytes, List.append_assoc]
    have hUlen : (u32ToBytesLE (UInt32.ofNat b.length)).length = 4 := rfl
    have hbLt : b.length < 2 ^ 32 := hlt b (List.mem_cons_self ..)
    cases n with
    | zero =>
      simp only [unpackFramedBytesAux, Option.some.injEq, Prod.mk.injEq] at h
      rw [hPack, List.length_append, hUlen] at h
      exact absurd h.2 (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 4 _)))
    | succ k =>
      rw [hPack] at h; unfold unpackFramedBytesAux at h
      split at h
      · dsimp only at h
        simp only [Nat.zero_div, word32At_u32ToBytesLE_append] at h
        have hLenEq : (UInt32.ofNat b.length).toNat = b.length := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hbLt]
        rw [hLenEq] at h
        split at h
        · rename_i hc2
          rcases hc2 with ⟨hb4, _⟩
          have hDrop4 : (u32ToBytesLE (UInt32.ofNat b.length) ++
              (b ++ packFramedBytes rest)).drop (0 + 4) = b ++ packFramedBytes rest := by
            rw [Nat.zero_add, ← hUlen, List.drop_left]
          have hItem : ((u32ToBytesLE (UInt32.ofNat b.length) ++
              (b ++ packFramedBytes rest)).drop (0 + 4)).take b.length = b := by
            rw [hDrop4, List.take_left]
          have hD4 : (4 + b.length) % 4 = 0 := by rw [Nat.add_mod_left]; exact hb4
          have hDle : 4 + b.length ≤ (u32ToBytesLE (UInt32.ofNat b.length) ++
              (b ++ packFramedBytes rest)).length := by
            simp only [List.length_append, hUlen, ← Nat.add_assoc]; exact Nat.le_add_right _ _
          have hDropAll : (u32ToBytesLE (UInt32.ofNat b.length) ++
              (b ++ packFramedBytes rest)).drop (4 + b.length) = packFramedBytes rest := by
            rw [← List.drop_drop, hDrop4, List.drop_left]
          rw [hItem] at h
          cases hRec : unpackFramedBytesAux k
              (u32ToBytesLE (UInt32.ofNat b.length) ++ (b ++ packFramedBytes rest))
              (0 + 4 + b.length) with
          | none => rw [hRec] at h; cases h
          | some p =>
            rw [hRec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hOutEq, hFin⟩
            have hFinRest : p.2 = (4 + b.length) + (packFramedBytes rest).length := by
              simp only [List.length_append, hUlen, ← Nat.add_assoc] at hFin; exact hFin
            have hRecShift : unpackFramedBytesAux k
                (u32ToBytesLE (UInt32.ofNat b.length) ++ (b ++ packFramedBytes rest))
                ((4 + b.length) + 0) =
                  some (p.1, (4 + b.length) + (packFramedBytes rest).length) := by
              rw [Nat.add_zero, ← hFinRest]; exact hRec
            have hRestUnp := (unpackFramedBytesAux_shift k _ (4 + b.length) 0 p.1
              (packFramedBytes rest).length hD4 hDle).mpr hRecShift
            rw [hDropAll] at hRestUnp
            have hRestEq := unpackFramedBytes_pack_unique rest k p.1
              (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hRestUnp
            rw [← hOutEq, hRestEq]
        · cases h
      · cases h

/-! ## 2. Word-Level `CEC2` Validity & Exact `parseCecProb` Bridge -/

/-- Exact word-level well-formedness predicate for a `CEC2` buffer `bs`. -/
@[expose] def cec2ValidBs (bs : List UInt8) : Prop :=
  20 ≤ bs.length ∧ bs.length % 4 = 0 ∧
  word32At bs 0 = cec2Magic ∧ word32At bs 1 = cec2Version ∧
  let nPi := (word32At bs 2).toNat
  let nG := (word32At bs 3).toNat
  let nO := (word32At bs 4).toNat
  nPi + 1 + nG < cecMaxNodes ∧ 1 ≤ nO ∧ nO ≤ cecMaxOut ∧
  bs.length = 20 + 8 * nG + 8 * nO ∧
  (∀ g < nG,
    ((word32At bs (5 + 2 * g)) >>> 1).toNat < nPi + 1 + g ∧
    ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat < nPi + 1 + g) ∧
  (∀ o < nO,
    ((word32At bs (5 + 2 * nG + 2 * o)) >>> 1).toNat < nPi + 1 + nG ∧
    ((word32At bs (5 + 2 * nG + 2 * o + 1)) >>> 1).toNat < nPi + 1 + nG)

/-- Construct the `CecProb` decoded from a valid `CEC2` buffer `bs`. -/
@[expose] def cecProbOfValidBs (bs : List UInt8) : CecProb :=
  let nPi := (word32At bs 2).toNat
  let nG := (word32At bs 3).toNat
  let nO := (word32At bs 4).toNat
  { orig := { A := nPi, nodes := readAndPairs bs 5 nG }
  , outs := (List.range nO).map fun o =>
      (word32At bs (5 + 2 * nG + 2 * o), word32At bs (5 + 2 * nG + 2 * o + 1)) }

private theorem u32_ofBitVec_word32AtBv (bs : List UInt8) (idx : Nat)
    (h : 4 * idx + 4 ≤ bs.length) :
    rd32LE bs (4 * idx) = some (word32At bs idx, 4 * idx + 4) := by
  unfold rd32LE
  simp only [h, ↓reduceDIte]
  refine congrArg (fun v => some (v, 4 * idx + 4)) ?_
  unfold word32At word32AtBv
  apply UInt32.eq_of_toBitVec_eq
  dsimp only
  have hb : ∀ k (hk : k < bs.length), (bs.getD k 0).toNat = bs[k].toNat := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  have hb0 := hb (4 * idx) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h)
  have hb1 := hb (4 * idx + 1) (ls_lt_of_add4 (by decide : 1 < 4) h)
  have hb2 := hb (4 * idx + 2) (ls_lt_of_add4 (by decide : 2 < 4) h)
  have hb3 := hb (4 * idx + 3) (ls_lt_of_add4 (by decide : 3 < 4) h)
  rw [hb0, hb1, hb2, hb3]
  have hByte : ∀ (x : UInt8), x.toUInt32.toBitVec = BitVec.ofNat 32 x.toNat := by
    intro x
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_trans x.toNat_lt (by decide))).symm
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hByte]
  rfl

private theorem rd32List_eq_of_bound (bs : List UInt8) :
    ∀ (k off : Nat) (acc : Array UInt32),
      4 * (off + k) ≤ bs.length →
      rd32List bs k (4 * off) acc =
        some (acc ++ readWords bs off k, 4 * (off + k))
  | 0, off, acc, _ => by unfold rd32List readWords; simp
  | k + 1, off, acc, h => by
    unfold rd32List
    obtain ⟨h0, h1⟩ := ls_mul4_step h
    rw [u32_ofBitVec_word32AtBv bs off h0]; dsimp only
    rw [← Nat.mul_succ, rd32List_eq_of_bound bs k (off + 1) (acc.push (word32At bs off)) h1,
        Nat.add_right_comm]
    congr 1; congr 1
    apply Array.ext
    · simp only [Array.size_append, Array.size_push, readWords, Array.size_ofFn]
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    · intro i hi1 hi2
      simp only [Array.getElem_append, Array.size_push, readWords] at hi1 hi2 ⊢
      by_cases hlt : i < acc.size
      · simp [hlt, Nat.lt_trans hlt (Nat.lt_succ_self _), Array.getElem_push_lt]
      · by_cases heq : i = acc.size
        · subst heq; simp [Array.getElem_push_eq]
        · have hnot : ¬ (i < acc.size + 1) := fun hlt' =>
            heq (Nat.le_antisymm (Nat.le_of_lt_succ hlt') (Nat.le_of_not_lt hlt))
          simp only [hlt, hnot, ↓reduceDIte, Array.getElem_ofFn]
          congr 1; rw [Nat.add_assoc, Nat.add_comm 1, ls_add_sub_cancel_gt hlt heq]

private theorem parseGates_eq_of_valid (bs : List UInt8) (nPi total : Nat) :
    ∀ (rem idx : Nat) (acc : Array (UInt32 × UInt32)),
      idx + rem = total →
      4 * (5 + 2 * total) ≤ bs.length →
      (∀ g, idx ≤ g → g < total →
        ((word32At bs (5 + 2 * g)) >>> 1).toNat < nPi + 1 + g ∧
        ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat < nPi + 1 + g) →
      parseGates bs nPi total (4 * (5 + 2 * idx)) idx acc =
        some (acc ++ readAndPairs bs (5 + 2 * idx) rem, 4 * (5 + 2 * total))
  | 0, idx, acc, htot, _, _ => by
    unfold parseGates readAndPairs; simp [Nat.add_zero idx ▸ htot]
  | rem + 1, idx, acc, htot, hlen, hwf => by
    unfold parseGates
    have hlt : idx < total := htot ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem)
    have hidx1 : idx + 1 + rem = total := by rw [Nat.add_right_comm]; exact htot
    have h2le : 5 + 2 * (idx + 1) ≤ 5 + 2 * total :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt)) 5
    have hb1 : 4 * (5 + 2 * idx + 1) + 4 ≤ bs.length := by
      rw [← Nat.mul_add_one, show 5 + 2 * idx + 1 + 1 = 5 + 2 * (idx + 1) by
        rw [Nat.mul_add_one, ← Nat.add_assoc]]
      exact Nat.le_trans (Nat.mul_le_mul_left 4 h2le) hlen
    have hb0 : 4 * (5 + 2 * idx) + 4 ≤ bs.length :=
      Nat.le_trans (Nat.le_add_right _ 4) (Nat.mul_add_one 4 (5 + 2 * idx) ▸ hb1)
    simp only [hlt, ↓reduceIte]
    rw [u32_ofBitVec_word32AtBv bs (5 + 2 * idx) hb0]; dsimp only
    rw [← Nat.mul_add_one, u32_ofBitVec_word32AtBv bs (5 + 2 * idx + 1) hb1]; dsimp only
    have ⟨ha, hb⟩ := hwf idx (Nat.le_refl _) hlt
    simp only [ha, hb, decide_true, Bool.and_self, ↓reduceIte]
    rw [← Nat.mul_add_one, show 5 + 2 * idx + 1 + 1 = 5 + 2 * (idx + 1) by
          rw [Nat.mul_add_one, ← Nat.add_assoc],
        parseGates_eq_of_valid bs nPi total rem (idx + 1)
          (acc.push (word32At bs (5 + 2 * idx), word32At bs (5 + 2 * idx + 1)))
          hidx1 hlen (fun g h1 h2 => hwf g (Nat.le_trans (Nat.le_succ idx) h1) h2)]
    congr 1; congr 1
    apply Array.ext
    · simp only [Array.size_append, Array.size_push, readAndPairs, Array.size_ofFn]
      rw [Nat.add_assoc, Nat.add_comm 1 rem]
    · intro i hi1 hi2
      simp only [Array.getElem_append, Array.size_push, readAndPairs] at hi1 hi2 ⊢
      by_cases h1 : i < acc.size
      · simp [h1, Nat.lt_trans h1 (Nat.lt_succ_self _), Array.getElem_push_lt]
      · by_cases h2 : i = acc.size
        · subst h2; simp [Array.getElem_push_eq]
        · have h3 : ¬ (i < acc.size + 1) := fun hlt' =>
            h2 (Nat.le_antisymm (Nat.le_of_lt_succ hlt') (Nat.le_of_not_lt h1))
          simp only [h1, h3, ↓reduceDIte, Array.getElem_ofFn]
          have heq1 : 5 + 2 * (idx + 1) + 2 * (i - (acc.size + 1)) =
              5 + 2 * idx + 2 * (i - acc.size) := by
            rw [Nat.mul_succ 2 idx, ← Nat.add_assoc 5 (2 * idx) 2, ls_mul2_add2,
                ls_add_sub_cancel_gt h1 h2]
          rw [heq1]

private theorem parseOutPairs_eq_of_valid (bs : List UInt8) (origLen : Nat) :
    ∀ (k off : Nat) (acc : List (UInt32 × UInt32)),
      4 * (off + 2 * k) ≤ bs.length →
      (∀ o < k,
        ((word32At bs (off + 2 * o)) >>> 1).toNat < origLen ∧
        ((word32At bs (off + 2 * o + 1)) >>> 1).toNat < origLen) →
      parseOutPairs bs origLen k (4 * off) acc =
        some (acc.reverse ++ (List.range k).map fun o =>
          (word32At bs (off + 2 * o), word32At bs (off + 2 * o + 1)), 4 * (off + 2 * k))
  | 0, off, acc, _, _ => by simp [parseOutPairs]
  | k + 1, off, acc, hlen, hwf => by
    unfold parseOutPairs
    have h2k : off + 2 + 2 * k = off + 2 * (k + 1) := ls_mul2_add2 off k
    have hlen' : 4 * (off + 2 + 2 * k) ≤ bs.length := h2k.symm ▸ hlen
    have hb1 : 4 * (off + 1) + 4 ≤ bs.length := by
      rw [← Nat.mul_succ]; exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) hlen'
    have hb0 : 4 * off + 4 ≤ bs.length :=
      Nat.le_trans (Nat.le_add_right _ 4) (Nat.mul_succ 4 off ▸ hb1)
    rw [u32_ofBitVec_word32AtBv bs off hb0]; dsimp only
    rw [← Nat.mul_succ, u32_ofBitVec_word32AtBv bs (off + 1) hb1]; dsimp only
    have ⟨ha, hb⟩ := hwf 0 (Nat.zero_lt_succ k)
    simp only [Nat.mul_zero, Nat.add_zero] at ha hb
    simp only [ha, hb, decide_true, Bool.and_self, ↓reduceIte]
    rw [← Nat.mul_succ, parseOutPairs_eq_of_valid bs origLen k (off + 2)
      ((word32At bs off, word32At bs (off + 1)) :: acc) hlen'
      (fun o ho => by
        have h := hwf (o + 1) (Nat.succ_lt_succ ho)
        simpa [ls_mul2_add2 off o] using h), h2k]
    refine congrArg (fun xs => some (xs, 4 * (off + 2 * (k + 1)))) ?_
    rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.singleton_append, Function.comp_def, Nat.mul_zero, Nat.add_zero]
    congr 2; apply List.map_congr_left; intro o _; simp [ls_mul2_add2 off o]

/-- Any buffer satisfying `cec2ValidBs` parses cleanly via `parseCecProb` to `cecProbOfValidBs`. -/
theorem parseCecProb_of_cec2ValidBs {bs : List UInt8} (h : cec2ValidBs bs) :
    parseCecProb bs = some (cecProbOfValidBs bs) := by
  rcases h with ⟨h20, _, hMag, hVer, hOrigLt, hO1, hOLe, hLen, hGates, hOuts⟩
  unfold parseCecProb cecProbOfValidBs
  rw [show (0 : Nat) = 4 * 0 by rfl, rd32List_eq_of_bound bs 5 0 #[] h20]
  have hHdr : ∀ i < 5, (#[] ++ readWords bs 0 5).getD i 0 = word32At bs i := by
    intro i hi; simp [Array.getD, readWords, hi]
  simp only [hHdr 0 (by decide), hHdr 1 (by decide), hHdr 2 (by decide),
    hHdr 3 (by decide), hHdr 4 (by decide), hMag, hVer, beq_self_eq_true,
    hOrigLt, hO1, hOLe, decide_true, Bool.and_self, ↓reduceIte]
  let nPi := (word32At bs 2).toNat; let nG := (word32At bs 3).toNat
  let nO := (word32At bs 4).toNat
  have hFinLen : 4 * (5 + 2 * nG + 2 * nO) = bs.length := by
    rw [hLen, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hGLe : 4 * (5 + 2 * nG) ≤ bs.length :=
    hFinLen ▸ Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)
  rw [show 4 * (0 + 5) = 4 * (5 + 2 * 0) by rfl,
      parseGates_eq_of_valid bs nPi nG nG 0 #[] (Nat.zero_add nG) hGLe
        (fun g _ hg => hGates g hg)]
  dsimp only
  rw [parseOutPairs_eq_of_valid bs (nPi + 1 + nG) nO (5 + 2 * nG) [] (Nat.le_of_eq hFinLen) hOuts]
  dsimp only
  simp only [hFinLen, beq_self_eq_true, ↓reduceIte, Array.empty_append]; rfl

/-! ## 3. Word-Level `BVP1` Lane Validity, Core Evaluator & `Unsat` Soundness -/

/-- Exact `BVP1` lane output node index (`side = 0` for LHS/Gold, `side = 1` for RHS/Impl,
`j < sliceLen`). -/
@[expose] def bvpOutNode (bs : List UInt8) (nodesOff nCore sliceLen side j : Nat) : Nat :=
  if sliceLen == 1 then
    let eqNode := nCore
    (word32At bs (nodesOff + 5 * eqNode + 2 + side)).toNat
  else
    let baseOut := if side == 0 then nCore else nCore + (sliceLen - 1)
    if j == 0 then
      (word32At bs (nodesOff + 5 * baseOut + 3)).toNat
    else
      (word32At bs (nodesOff + 5 * (baseOut + j - 1) + 2)).toNat

/-- Exact word-level well-formedness predicate for a `BVP1` lane buffer `bs` with width
`sliceLen ∈ [1, 128]`. Every node `< nCore` is a 1-bit `(const/var/and, not)` pair. -/
@[expose] def bvpLaneValidBs (bs : List UInt8) (sliceLen : Nat) : Prop :=
  1 ≤ sliceLen ∧ sliceLen ≤ mulCutLinkMaxSliceLen ∧
  32 ≤ bs.length ∧ bs.length % 4 = 0 ∧
  (word32At bs 0).toNat = BVProgInit.bvpMagic ∧
  (word32At bs 1).toNat = BVProgInit.bvpVersion ∧
  let nVars := (word32At bs 2).toNat
  let nNodes := (word32At bs 3).toNat
  let tailNodes := 2 * (sliceLen - 1) + 2
  let nCore := nNodes - tailNodes
  let nodesOff := 10 + 2 * nVars
  nVars < mulCutMaxCount ∧ nNodes < mulCutMaxCount ∧
  (word32At bs 4).toNat = 2 ∧
  (word32At bs 5).toNat + 1 = nNodes ∧
  (word32At bs 6).toNat = 0 ∧ (word32At bs 7).toNat = 0 ∧
  2 + tailNodes ≤ nNodes ∧ nCore % 2 = 0 ∧
  bs.length = 4 * (10 + 2 * nVars + 5 * nNodes) ∧
  (∀ k < nVars,
    (word32At bs (8 + 2 * k)).toNat = k ∧ (word32At bs (8 + 2 * k + 1)).toNat = 1) ∧
  (word32At bs (8 + 2 * nVars)).toNat = 0 ∧
  (word32At bs (8 + 2 * nVars + 1)).toNat = 1 ∧
  -- Node 0 = opConst 0, Node 1 = opConst 1
  (word32At bs nodesOff).toNat = BVProgInit.opConst ∧
  (word32At bs (nodesOff + 1)).toNat = 1 ∧
  (word32At bs (nodesOff + 2)).toNat = 0 ∧
  (word32At bs (nodesOff + 3)).toNat = 0 ∧
  (word32At bs (nodesOff + 4)).toNat = 0 ∧
  (word32At bs (nodesOff + 5)).toNat = BVProgInit.opConst ∧
  (word32At bs (nodesOff + 6)).toNat = 1 ∧
  (word32At bs (nodesOff + 7)).toNat = 1 ∧
  (word32At bs (nodesOff + 8)).toNat = 0 ∧
  (word32At bs (nodesOff + 9)).toNat = 0 ∧
  -- Core pairs (2*m, 2*m+1) for 1 ≤ m, 2*m + 1 < nCore
  (∀ m, 1 ≤ m → 2 * m + 1 < nCore →
    let op := (word32At bs (nodesOff + 5 * (2 * m))).toNat
    let bw := (word32At bs (nodesOff + 5 * (2 * m) + 1)).toNat
    let a  := (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat
    let b  := (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat
    let c  := (word32At bs (nodesOff + 5 * (2 * m) + 4)).toNat
    bw = 1 ∧ c = 0 ∧
    ((op = BVProgInit.opVar ∧ a < nVars ∧ b = 0) ∨
     (op = BVProgInit.opAnd ∧ a < 2 * m ∧ b < 2 * m)) ∧
    (word32At bs (nodesOff + 5 * (2 * m + 1))).toNat = BVProgInit.opNot ∧
    (word32At bs (nodesOff + 5 * (2 * m + 1) + 1)).toNat = 1 ∧
    (word32At bs (nodesOff + 5 * (2 * m + 1) + 2)).toNat = 2 * m ∧
    (word32At bs (nodesOff + 5 * (2 * m + 1) + 3)).toNat = 0 ∧
    (word32At bs (nodesOff + 5 * (2 * m + 1) + 4)).toNat = 0) ∧
  -- Output append chains + eq + bnot root
  (if sliceLen = 1 then
    (word32At bs (nodesOff + 5 * (nNodes - 2))).toNat = BVProgInit.opEq ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 1)).toNat = 1 ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat < nCore ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat < nCore ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 4)).toNat = 0
  else
    let baseA := nCore
    let baseB := nCore + (sliceLen - 1)
    let lhs0 := (word32At bs (nodesOff + 5 * baseA + 3)).toNat
    let rhs0 := (word32At bs (nodesOff + 5 * baseB + 3)).toNat
    lhs0 < nCore ∧ rhs0 < nCore ∧
    (∀ j, 1 ≤ j → j < sliceLen →
      let nidA := baseA + (j - 1)
      let nidB := baseB + (j - 1)
      (word32At bs (nodesOff + 5 * nidA)).toNat = BVProgInit.opAppend ∧
      (word32At bs (nodesOff + 5 * nidA + 1)).toNat = j + 1 ∧
      (word32At bs (nodesOff + 5 * nidA + 2)).toNat < nCore ∧
      (word32At bs (nodesOff + 5 * nidA + 3)).toNat = (if j = 1 then lhs0 else nidA - 1) ∧
      (word32At bs (nodesOff + 5 * nidA + 4)).toNat = 0 ∧
      (word32At bs (nodesOff + 5 * nidB)).toNat = BVProgInit.opAppend ∧
      (word32At bs (nodesOff + 5 * nidB + 1)).toNat = j + 1 ∧
      (word32At bs (nodesOff + 5 * nidB + 2)).toNat < nCore ∧
      (word32At bs (nodesOff + 5 * nidB + 3)).toNat = (if j = 1 then rhs0 else nidB - 1) ∧
      (word32At bs (nodesOff + 5 * nidB + 4)).toNat = 0) ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2))).toNat = BVProgInit.opEq ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 1)).toNat = 1 ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat = baseA + sliceLen - 2 ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat = baseB + sliceLen - 2 ∧
    (word32At bs (nodesOff + 5 * (nNodes - 2) + 4)).toNat = 0) ∧
  (word32At bs (nodesOff + 5 * (nNodes - 1))).toNat = BVProgInit.opBNot ∧
  (word32At bs (nodesOff + 5 * (nNodes - 1) + 1)).toNat = 1 ∧
  (word32At bs (nodesOff + 5 * (nNodes - 1) + 2)).toNat = nNodes - 2 ∧
  (word32At bs (nodesOff + 5 * (nNodes - 1) + 3)).toNat = 0 ∧
  (word32At bs (nodesOff + 5 * (nNodes - 1) + 4)).toNat = 0

/-- Pure boolean evaluator for 1-bit `BVP1` core nodes `< nCore` under variable valuation `iv`. -/
def bvpCoreEval (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool) (id : Nat) : Bool :=
  if h0 : id = 0 then false
  else if h1 : id = 1 then true
  else if hodd : id % 2 = 1 then
    !(bvpCoreEval bs nodesOff iv (id - 1))
  else
    let op := (word32At bs (nodesOff + 5 * id)).toNat
    let a  := (word32At bs (nodesOff + 5 * id + 2)).toNat
    let b  := (word32At bs (nodesOff + 5 * id + 3)).toNat
    if op == BVProgInit.opVar then iv a
    else if _ha : a < id then
      if _hb : b < id then
        bvpCoreEval bs nodesOff iv a && bvpCoreEval bs nodesOff iv b
      else false
    else false
termination_by id

theorem bvpCoreEval_zero (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool) :
    bvpCoreEval bs nodesOff iv 0 = false := by
  rw [bvpCoreEval]; rfl

theorem bvpCoreEval_one (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool) :
    bvpCoreEval bs nodesOff iv 1 = true := by
  rw [bvpCoreEval]; rfl

theorem bvpCoreEval_odd (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool) (m : Nat) :
    bvpCoreEval bs nodesOff iv (2 * m + 1) = !(bvpCoreEval bs nodesOff iv (2 * m)) := by
  cases m with
  | zero => rw [bvpCoreEval_one, bvpCoreEval_zero]; rfl
  | succ k =>
    conv => lhs; rw [bvpCoreEval]
    have h0 : 2 * (k + 1) + 1 ≠ 0 := Nat.succ_ne_zero _
    have h1 : 2 * (k + 1) + 1 ≠ 1 := fun h => Nat.succ_ne_zero _ (Nat.succ.inj h)
    have hmod : (2 * (k + 1) + 1) % 2 = 1 := Nat.mul_add_mod 2 (k + 1) 1
    simp only [h0, h1, hmod, ↓reduceDIte, Nat.add_sub_cancel]

private theorem nat_two_mul_xor_one (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2 * m + 1) / 2 = m by rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl,
        Nat.mul_div_cancel_left m (by decide : 0 < 2),
        show (1 : Nat) / 2 = 0 by rfl, Nat.zero_testBit, Bool.xor_false]

theorem bvpCoreEval_xor_bit (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool)
    (nd inv : Nat) (hinv : inv ≤ 1) :
    bvpCoreEval bs nodesOff iv (nd ^^^ inv) =
      (bvpCoreEval bs nodesOff iv nd != (inv == 1)) := by
  rcases Nat.eq_or_lt_of_le hinv with rfl | h0
  · have hnd : nd = 2 * (nd / 2) ∨ nd = 2 * (nd / 2) + 1 := by
      have hdm := (Nat.div_add_mod nd 2).symm
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.mod_lt nd (by decide : 0 < 2))) with hm | hm
      · exact Or.inr (hm ▸ hdm)
      · exact Or.inl (by
          rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm), Nat.add_zero] at hdm; exact hdm)
    rcases hnd with h | h
    · have hx : nd ^^^ 1 = 2 * (nd / 2) + 1 := by
        conv => lhs; rw [h]
        exact nat_two_mul_xor_one (nd / 2)
      rw [hx]; conv => rhs; rw [h]
      rw [bvpCoreEval_odd]; simp
    · have hx : nd ^^^ 1 = 2 * (nd / 2) := by
        have h1 := nat_two_mul_xor_one (nd / 2)
        conv => lhs; rw [h]
        rw [← h1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hx]; conv => rhs; rw [h]
      rw [bvpCoreEval_odd]; simp
  · obtain rfl : inv = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
    simp

private theorem ls_two_mul_ne01 {m : Nat} (hm : 1 ≤ m) : 2 * m ≠ 0 ∧ 2 * m ≠ 1 :=
  ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 2 hm)),
   Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 2 hm))⟩

theorem bvpCoreEval_even_var (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool)
    {m k : Nat} (hm : 1 ≤ m)
    (hop : (word32At bs (nodesOff + 5 * (2 * m))).toNat = BVProgInit.opVar)
    (ha : (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat = k) :
    bvpCoreEval bs nodesOff iv (2 * m) = iv k := by
  conv => lhs; rw [bvpCoreEval]
  obtain ⟨h0, h1⟩ := ls_two_mul_ne01 hm
  simp [h0, h1, hop, ha]

theorem bvpCoreEval_even_and (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool)
    {m a b : Nat} (hm : 1 ≤ m)
    (hop : (word32At bs (nodesOff + 5 * (2 * m))).toNat = BVProgInit.opAnd)
    (ha : (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat = a)
    (hb : (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat = b)
    (halt : a < 2 * m) (hblt : b < 2 * m) :
    bvpCoreEval bs nodesOff iv (2 * m) =
      (bvpCoreEval bs nodesOff iv a && bvpCoreEval bs nodesOff iv b) := by
  conv => lhs; rw [bvpCoreEval]
  obtain ⟨h0, h1⟩ := ls_two_mul_ne01 hm
  simp [h0, h1, hop, ha, hb, BVProgInit.opAnd, BVProgInit.opVar, halt, hblt]

/-! ### 3a. Shared `BVProgInit` RadixTree + Assignment Bridge (`<= std3`) -/

private abbrev bvpAssignOfBool := CircuitLib.RadixTree.bvpAssignOfBool

private theorem bvpAssignOfBool_get (iv : Nat → Bool) {n i : Nat} (hi : i < n) :
    (bvpAssignOfBool iv n).get i = ⟨BitVec.ofBool (iv i)⟩ :=
  CircuitLib.RadixTree.bvpAssignOfBool_get iv hi

private theorem rdx_get?_insert_same {α : Type} (t : BVProgInit.RadixTree α)
    {idx : Nat} (h : idx < BVProgInit.u32Bound) (x : α) :
    (t.insert idx x).get? idx = some x :=
  CircuitLib.RadixTree.radixTree_get?_insert_same t x h

private theorem rdx_get?_insert_ne {α : Type} (t : BVProgInit.RadixTree α)
    {i j : Nat} (hi : i < BVProgInit.u32Bound) (hj : j < BVProgInit.u32Bound)
    (hne : i ≠ j) (x : α) :
    (t.insert i x).get? j = t.get? j :=
  CircuitLib.RadixTree.radixTree_get?_insert_ne t x hi hj hne

private theorem bytesToWordsLE_eq_word32At :
    ∀ (n : Nat) (bs : List UInt8),
      bs.length = 4 * n →
      BVProgInit.bytesToWordsLE bs = some ((List.range n).map fun i => (word32At bs i).toNat)
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, h => by
    have hrest : rest.length = 4 * n := by
      simp only [List.length_cons, Nat.add_assoc] at h
      exact Nat.add_right_cancel (Nat.mul_add_one 4 n ▸ h)
    change (match BVProgInit.bytesToWordsLE rest with
      | some ws => some (BVProgInit.u32OfBytesLE b0 b1 b2 b3 :: ws)
      | none => none) = _
    rw [bytesToWordsLE_eq_word32At n rest hrest]
    rw [Option.some.injEq, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    constructor
    · unfold BVProgInit.u32OfBytesLE word32At word32AtBv
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
        UInt32.toNat_ofBitVec]
      have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
      have hB1 : b1.toNat * 2 ^ 8 + b0.toNat < 2 ^ 16 := by
        have h1' : b1.toNat * 2 ^ 8 + 2 ^ 8 ≤ 2 ^ 16 := by
          rw [← Nat.add_one_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h1)) (by decide)
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h0 _) h1'
      have hB2 : b2.toNat * 2 ^ 16 + (b1.toNat * 2 ^ 8 + b0.toNat) < 2 ^ 24 := by
        have h2' : b2.toNat * 2 ^ 16 + 2 ^ 16 ≤ 2 ^ 24 := by
          rw [← Nat.add_one_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h2)) (by decide)
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hB1 _) h2'
      have hm1 : b1.toNat * 2 ^ 8 < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB1) (by decide : 2 ^ 16 < 2 ^ 32)
      have hm2 : b2.toNat * 2 ^ 16 < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB2) (by decide : 2 ^ 24 < 2 ^ 32)
      have hm3 : b3.toNat * 2 ^ 24 < 2 ^ 32 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (by decide)) (by decide)
      simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (Nat.lt_trans h0 (by decide : 2 ^ 8 < 2 ^ 32)),
        Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide : 2 ^ 8 < 2 ^ 32)),
        Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide : 2 ^ 8 < 2 ^ 32)),
        Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide : 2 ^ 8 < 2 ^ 32)),
        Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
      have p1 := Nat.shiftLeft_add_eq_or_of_lt (a := b1.toNat) h0
      have p2 := Nat.shiftLeft_add_eq_or_of_lt (a := b2.toNat) hB1
      have p3 := Nat.shiftLeft_add_eq_or_of_lt (a := b3.toNat) hB2
      simp only [Nat.shiftLeft_eq] at p1 p2 p3
      rw [Nat.or_comm b0.toNat, ← p1, Nat.or_comm _ (b2.toNat * 2 ^ 16), ← p2,
          Nat.or_comm _ (b3.toNat * 2 ^ 24), ← p3,
          Nat.add_comm (b3.toNat * 2 ^ 24), Nat.add_comm (b2.toNat * 2 ^ 16),
          Nat.add_comm (b1.toNat * 2 ^ 8), Nat.add_assoc, Nat.add_assoc,
          Nat.mul_comm b1.toNat, Nat.mul_comm b2.toNat, Nat.mul_comm b3.toNat,
          Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    · apply List.map_congr_left; intro i _; simp only [Function.comp_def]
      unfold word32At word32AtBv; simp [Nat.mul_succ]
  | _ + 1, [], h => by simp at h
  | n + 1, [_], h | n + 1, [_, _], h | n + 1, [_, _, _], h => by
    simp only [List.length_cons, List.length_nil] at h
    exact absurd (h ▸ Nat.mul_le_mul_left 4 (Nat.succ_pos n)) (by decide)

private theorem list_map_range_slice (f : Nat → Nat) (off len n : Nat) (h : off + len ≤ n) :
    ((List.range n).map f).drop off =
      (List.range len).map (fun i => f (off + i)) ++ ((List.range n).map f).drop (off + len) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_map, List.length_range, List.length_append]
    rw [← Nat.sub_sub, Nat.add_sub_cancel' (Nat.le_sub_of_add_le' h)]
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_append]
    by_cases hlt : i < len
    · simp [hlt]
    · simp only [hlt, List.length_map, List.length_range, ↓reduceDIte]
      congr 1; rw [Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]

private theorem isU32_word32At (bs : List UInt8) (idx : Nat) :
    BVProgInit.isU32 (word32At bs idx).toNat = true := by
  unfold BVProgInit.isU32 BVProgInit.u32Bound
  exact Nat.blt_eq.mpr (word32At bs idx).toNat_lt

private theorem parseVars_valid (bs : List UInt8) (tot nVars : Nat) :
    ∀ (rem idx : Nat) (acc : BVProgInit.BinTree BVProgInit.VarEntry),
      idx + rem = nVars → 8 + 2 * nVars ≤ tot → nVars < BVProgInit.u32Bound →
      (∀ k < idx, acc.get? k = some ⟨k, 1⟩) →
      (∀ k, idx ≤ k → k < nVars →
        (word32At bs (8 + 2 * k)).toNat = k ∧ (word32At bs (8 + 2 * k + 1)).toNat = 1) →
      ∃ vars,
        BVProgInit.parseVars rem idx acc
          (((List.range tot).map fun i => (word32At bs i).toNat).drop (8 + 2 * idx)) =
            some (vars,
              ((List.range tot).map fun i => (word32At bs i).toNat).drop (8 + 2 * nVars)) ∧
        ∀ k < nVars, vars.get? k = some ⟨k, 1⟩
  | 0, idx, acc, htot, _, _, hacc, _ => by
    have : idx = nVars := Nat.add_zero idx ▸ htot
    subst this; exact ⟨acc, rfl, hacc⟩
  | rem + 1, idx, acc, htot, hlen, hbd, hacc, hwf => by
    have hidx : idx < nVars := htot ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem)
    have hidx1 : idx + 1 + rem = nVars := by rw [Nat.add_right_comm]; exact htot
    have h2le : 8 + 2 * idx + 2 ≤ tot := by
      rw [Nat.add_assoc, ← Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hidx) 8) hlen
    have h1 := list_map_range_slice (fun i => (word32At bs i).toNat) (8 + 2 * idx) 2 tot h2le
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, Nat.add_zero, List.cons_append] at h1
    have ⟨hk0, hk1⟩ := hwf idx (Nat.le_refl _) hidx
    have hidxBd : idx < BVProgInit.u32Bound := Nat.lt_trans hidx hbd
    have hacc' : ∀ k < idx + 1, (acc.insert idx ⟨idx, 1⟩).get? k = some ⟨k, 1⟩ := fun k hk => by
      by_cases heq : k = idx
      · subst heq; exact rdx_get?_insert_same acc hidxBd _
      · have hkLt : k < idx := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq
        rw [rdx_get?_insert_ne acc hidxBd (Nat.lt_trans hkLt hidxBd) (Ne.symm heq)]
        exact hacc k hkLt
    obtain ⟨vars, hp, hv⟩ := parseVars_valid bs tot nVars rem (idx + 1) (acc.insert idx ⟨idx, 1⟩)
      hidx1 hlen hbd hacc' (fun k h1' h2' => hwf k (Nat.le_trans (Nat.le_succ idx) h1') h2')
    refine ⟨vars, ?_, hv⟩
    rw [h1]
    change (match BVProgInit.isU32 (word32At bs (8 + 2 * idx)).toNat &&
        BVProgInit.isU32 (word32At bs (8 + 2 * idx + 1)).toNat with
      | true => BVProgInit.parseVars rem (idx + 1)
          (acc.insert idx
            ⟨(word32At bs (8 + 2 * idx)).toNat, (word32At bs (8 + 2 * idx + 1)).toNat⟩)
          (((List.range tot).map fun i => (word32At bs i).toNat).drop (8 + 2 * idx + 2))
      | false => none) = _
    rw [isU32_word32At, isU32_word32At]
    simp only [Bool.and_self, hk0, hk1, show 8 + 2 * idx + 2 = 8 + 2 * (idx + 1) by
      rw [Nat.add_assoc, ← Nat.mul_succ]]
    exact hp

private theorem decodeNode_opConst1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {a val : Nat} (hc : cwords.get? a = some val) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opConst 1 a 0 0 =
      some (.bv 1 (.const (BitVec.ofNat 1 val))) := by
  unfold BVProgInit.decodeNode BVProgInit.opConst
  rw [show Nat.blt 1 16 = true from rfl, show Nat.blt 1 8 = true from rfl,
      show Nat.blt 1 4 = true from rfl, show Nat.blt 1 2 = true from rfl,
      show Nat.beq 1 0 = false from rfl]
  dsimp only
  rw [show (1 + 31) / 32 = 1 from rfl]
  have hRc : BVProgInit.readConstNatAux cwords a 1 0 = some val := by
    change (match cwords.get? (a + 0) with
      | some w => some (0 * BVProgInit.u32Bound + w)
      | none => none) = some val
    rw [Nat.add_zero, hc]; dsimp only; rw [Nat.zero_mul, Nat.zero_add]
  rw [hRc]

private theorem decodeNode_opVar1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {k : Nat} (hv : vars.get? k = some ⟨k, 1⟩) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opVar 1 k 0 0 =
      some (.bv 1 (.var k)) := by
  unfold BVProgInit.decodeNode BVProgInit.opVar
  rw [show Nat.blt 0 16 = true from rfl, show Nat.blt 0 8 = true from rfl,
      show Nat.blt 0 4 = true from rfl, show Nat.blt 0 2 = true from rfl,
      show Nat.beq 0 0 = true from rfl]
  dsimp only
  rw [hv]; rfl

private theorem decodeNode_opAnd1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {a b : Nat} {eA eB : BVProgInit.BVExpr 1}
    (ha : nodes.get? a = some (.bv 1 eA)) (hb : nodes.get? b = some (.bv 1 eB)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opAnd 1 a b 0 =
      some (.bv 1 (.bin eA .and eB)) := by
  unfold BVProgInit.decodeNode BVProgInit.opAnd BVProgInit.mkBvBin
  rw [show Nat.blt 3 16 = true from rfl, show Nat.blt 3 8 = true from rfl,
      show Nat.blt 3 4 = true from rfl, show Nat.blt 3 2 = false from rfl,
      show Nat.beq 3 2 = false from rfl]
  dsimp only
  rw [ha, hb]; rfl

private theorem decodeNode_opNot1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {a : Nat} {e : BVProgInit.BVExpr 1} (ha : nodes.get? a = some (.bv 1 e)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opNot 1 a 0 0 =
      some (.bv 1 (.un .not e)) := by
  unfold BVProgInit.decodeNode BVProgInit.opNot BVProgInit.mkBvUn
  rw [show Nat.blt 10 16 = true from rfl, show Nat.blt 10 8 = false from rfl,
      show Nat.blt 10 12 = true from rfl, show Nat.blt 10 10 = false from rfl,
      show Nat.beq 10 10 = true from rfl]
  dsimp only
  rw [ha]; rfl

private theorem decodeNode_opAppend (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {w l r a b : Nat} {eL : BVProgInit.BVExpr l} {eR : BVProgInit.BVExpr r}
    (hW : w = l + r) (ha : nodes.get? a = some (.bv l eL)) (hb : nodes.get? b = some (.bv r eR)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opAppend w a b 0 =
      some (.bv w (.append eL eR hW)) := by
  unfold BVProgInit.decodeNode BVProgInit.opAppend
  rw [show Nat.blt 17 16 = false from rfl, show Nat.blt 17 24 = true from rfl,
      show Nat.blt 17 20 = true from rfl, show Nat.blt 17 18 = true from rfl,
      show Nat.beq 17 16 = false from rfl]
  dsimp only
  rw [ha, hb]; simp [hW]

private theorem decodeNode_opEq (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {w a b : Nat} {eL eR : BVProgInit.BVExpr w}
    (ha : nodes.get? a = some (.bv w eL)) (hb : nodes.get? b = some (.bv w eR)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opEq 1 a b 0 =
      some (.bool (.literal (.bin eL .eq eR))) := by
  unfold BVProgInit.decodeNode BVProgInit.opEq BVProgInit.mkPredBin
  rw [show Nat.blt 22 16 = false from rfl, show Nat.blt 22 24 = true from rfl,
      show Nat.blt 22 20 = false from rfl, show Nat.blt 22 22 = false from rfl,
      show Nat.beq 22 22 = true from rfl, show Nat.beq 1 1 = true from rfl]
  dsimp only
  rw [ha, hb]; simp

private theorem decodeNode_opBNot (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    {a : Nat} {e : BVProgInit.BVLogicalExpr} (ha : nodes.get? a = some (.bool e)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opBNot 1 a 0 0 =
      some (.bool (.not e)) := by
  unfold BVProgInit.decodeNode BVProgInit.opBNot
  rw [show Nat.blt 26 16 = false from rfl, show Nat.blt 26 24 = false from rfl,
      show Nat.blt 26 28 = true from rfl, show Nat.blt 26 26 = false from rfl,
      show Nat.beq 26 26 = true from rfl, show Nat.beq 1 1 = true from rfl]
  dsimp only
  rw [ha]

private theorem bv_cast_getLsbD {w1 w2 : Nat} (h : w1 = w2) (x : BitVec w1) (j : Nat) :
    (h ▸ x).getLsbD j = x.getLsbD j := by
  subst h; rfl

/-- Semantic invariant for parsed `BVP1` nodes `< limit`:
every core node `id < min limit nCore` is `.bv 1 e` with
`e.eval assign = BitVec.ofBool (bvpCoreEval iv id)`. -/
private theorem parseNodes_zero (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (idx : Nat)
    (acc : BVProgInit.BinTree BVProgInit.ProgNode) (xs : List Nat) :
    BVProgInit.parseNodes vars cwords 0 idx acc xs = some (acc, xs) := rfl

private theorem parseNodes_succ_cons (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (m idx : Nat)
    (acc : BVProgInit.BinTree BVProgInit.ProgNode)
    (op w a b c : Nat) (rest : List Nat) :
    BVProgInit.parseNodes vars cwords (m + 1) idx acc (op :: w :: a :: b :: c :: rest) =
      match BVProgInit.isU32 op && BVProgInit.isU32 w && BVProgInit.isU32 a &&
         BVProgInit.isU32 b && BVProgInit.isU32 c with
      | true =>
        match BVProgInit.decodeNode vars cwords acc op w a b c with
        | some nd => BVProgInit.parseNodes vars cwords m (idx + 1) (acc.insert idx nd) rest
        | none => none
      | false => none := rfl

private theorem parseNodes_compose (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) :
    ∀ (m n idx : Nat) (acc nd1 : BVProgInit.BinTree BVProgInit.ProgNode) (xs ys : List Nat),
      BVProgInit.parseNodes vars cwords m idx acc xs = some (nd1, ys) →
      BVProgInit.parseNodes vars cwords (m + n) idx acc xs =
        BVProgInit.parseNodes vars cwords n (idx + m) nd1 ys
  | 0, _, _, _, _, _, _, h => by
    rw [parseNodes_zero] at h
    injection h with h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  | m + 1, n, idx, acc, nd1, xs, ys, h => by
    cases xs with
    | nil => cases (show none = some (nd1, ys) from h)
    | cons op xs1 =>
      cases xs1 with
      | nil => cases (show none = some (nd1, ys) from h)
      | cons w xs2 =>
        cases xs2 with
        | nil => cases (show none = some (nd1, ys) from h)
        | cons a xs3 =>
          cases xs3 with
          | nil => cases (show none = some (nd1, ys) from h)
          | cons b xs4 =>
            cases xs4 with
            | nil => cases (show none = some (nd1, ys) from h)
            | cons c rest =>
              rw [parseNodes_succ_cons] at h
              cases hu : (BVProgInit.isU32 op && BVProgInit.isU32 w && BVProgInit.isU32 a &&
                  BVProgInit.isU32 b && BVProgInit.isU32 c) with
              | false => rw [hu] at h; cases h
              | true =>
                rw [hu] at h; dsimp only at h
                cases hd : BVProgInit.decodeNode vars cwords acc op w a b c with
                | none => rw [hd] at h; cases h
                | some nd =>
                  rw [hd] at h; dsimp only at h
                  rw [Nat.add_right_comm m 1 n, parseNodes_succ_cons, hu]; dsimp only
                  rw [hd]; dsimp only
                  have hI := parseNodes_compose vars cwords m n (idx + 1)
                    (acc.insert idx nd) nd1 rest ys h
                  rw [Nat.add_right_comm idx 1 m] at hI; exact hI

private theorem parseNodes_step_slice (bs : List UInt8) (tot : Nat)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat)
    (m idx off : Nat) (acc : BVProgInit.BinTree BVProgInit.ProgNode) {nd : BVProgInit.ProgNode}
    (hoff : off + 5 ≤ tot)
    (hdec : BVProgInit.decodeNode vars cwords acc (word32At bs off).toNat
      (word32At bs (off + 1)).toNat (word32At bs (off + 2)).toNat
      (word32At bs (off + 3)).toNat (word32At bs (off + 4)).toNat = some nd) :
    BVProgInit.parseNodes vars cwords (m + 1) idx acc
      (((List.range tot).map fun i => (word32At bs i).toNat).drop off) =
    BVProgInit.parseNodes vars cwords m (idx + 1) (acc.insert idx nd)
      (((List.range tot).map fun i => (word32At bs i).toNat).drop (off + 5)) := by
  rw [list_map_range_slice (fun i => (word32At bs i).toNat) off 5 tot hoff]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, Nat.add_zero]
  rw [parseNodes_succ_cons, isU32_word32At, isU32_word32At, isU32_word32At,
      isU32_word32At, isU32_word32At]
  simp only [Bool.and_self, hdec]

private theorem ls_mc_lt_u32 {a : Nat} (h : a < mulCutMaxCount) : a < BVProgInit.u32Bound :=
  Nat.lt_trans h (by decide)
private theorem ls_mul5_step (a b : Nat) : a + 5 * b + 5 = a + 5 * (b + 1) := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
private theorem ls_mul5_le {a k n tot : Nat} (hk : k < n) (htot : a + 5 * n ≤ tot) :
    a + 5 * k + 5 ≤ tot := by
  rw [ls_mul5_step]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt hk)) a) htot

private def CoreNodesOk (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool)
    (assign : BVProgInit.Assignment) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (limit : Nat) : Prop :=
  ∀ id < limit, ∃ e : BVProgInit.BVExpr 1,
    nodes.get? id = some (.bv 1 e) ∧ e.eval assign = BitVec.ofBool (bvpCoreEval bs nodesOff iv id)

private theorem parseNodes_core_valid (bs : List UInt8) (tot nVars nCore : Nat)
    (iv : Nat → Bool) (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat)
    (hVars : ∀ k < nVars, vars.get? k = some ⟨k, 1⟩)
    (hC0 : cwords.get? 0 = some 0) (hC1 : cwords.get? 1 = some 1)
    (hNCoreBd : nCore < BVProgInit.u32Bound) (hNCore2 : 2 ≤ nCore) (hNCoreEven : nCore % 2 = 0)
    (hTot : 10 + 2 * nVars + 5 * nCore ≤ tot)
    (hN0 : (word32At bs (10 + 2 * nVars)).toNat = BVProgInit.opConst ∧
           (word32At bs (10 + 2 * nVars + 1)).toNat = 1 ∧
           (word32At bs (10 + 2 * nVars + 2)).toNat = 0 ∧
           (word32At bs (10 + 2 * nVars + 3)).toNat = 0 ∧
           (word32At bs (10 + 2 * nVars + 4)).toNat = 0)
    (hN1 : (word32At bs (10 + 2 * nVars + 5)).toNat = BVProgInit.opConst ∧
           (word32At bs (10 + 2 * nVars + 6)).toNat = 1 ∧
           (word32At bs (10 + 2 * nVars + 7)).toNat = 1 ∧
           (word32At bs (10 + 2 * nVars + 8)).toNat = 0 ∧
           (word32At bs (10 + 2 * nVars + 9)).toNat = 0)
    (hPairs : ∀ m, 1 ≤ m → 2 * m + 1 < nCore →
      let nodesOff := 10 + 2 * nVars
      let op := (word32At bs (nodesOff + 5 * (2 * m))).toNat
      let bw := (word32At bs (nodesOff + 5 * (2 * m) + 1)).toNat
      let a  := (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat
      let b  := (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat
      let c  := (word32At bs (nodesOff + 5 * (2 * m) + 4)).toNat
      bw = 1 ∧ c = 0 ∧
      ((op = BVProgInit.opVar ∧ a < nVars ∧ b = 0) ∨
       (op = BVProgInit.opAnd ∧ a < 2 * m ∧ b < 2 * m)) ∧
      (word32At bs (nodesOff + 5 * (2 * m + 1))).toNat = BVProgInit.opNot ∧
      (word32At bs (nodesOff + 5 * (2 * m + 1) + 1)).toNat = 1 ∧
      (word32At bs (nodesOff + 5 * (2 * m + 1) + 2)).toNat = 2 * m ∧
      (word32At bs (nodesOff + 5 * (2 * m + 1) + 3)).toNat = 0 ∧
      (word32At bs (nodesOff + 5 * (2 * m + 1) + 4)).toNat = 0) :
    let nodesOff := 10 + 2 * nVars
    let assign := bvpAssignOfBool iv nVars
    ∃ nodes,
      BVProgInit.parseNodes vars cwords nCore 0 .empty
        (((List.range tot).map fun i => (word32At bs i).toNat).drop nodesOff) =
          some (nodes,
            ((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 5 * nCore)) ∧
      CoreNodesOk bs nodesOff iv assign nodes nCore := by
  intro nodesOff assign
  -- Step 1: Parse nodes 0 and 1
  have h01 : ∃ nd2,
      BVProgInit.parseNodes vars cwords 2 0 .empty
        (((List.range tot).map fun i => (word32At bs i).toNat).drop nodesOff) =
          some (nd2,
            ((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 10)) ∧
      CoreNodesOk bs nodesOff iv assign nd2 2 := by
    have hD0 : BVProgInit.decodeNode vars cwords .empty (word32At bs nodesOff).toNat
        (word32At bs (nodesOff + 1)).toNat (word32At bs (nodesOff + 2)).toNat
        (word32At bs (nodesOff + 3)).toNat (word32At bs (nodesOff + 4)).toNat =
        some (.bv 1 (.const (BitVec.ofNat 1 0))) := by
      rw [hN0.1, hN0.2.1, hN0.2.2.1, hN0.2.2.2.1, hN0.2.2.2.2]
      exact decodeNode_opConst1 vars cwords .empty hC0
    let nd1 : BVProgInit.BinTree BVProgInit.ProgNode :=
      BVProgInit.RadixTree.insert .empty 0 (.bv 1 (.const (BitVec.ofNat 1 0)))
    have hD1 : BVProgInit.decodeNode vars cwords nd1 (word32At bs (nodesOff + 5)).toNat
        (word32At bs (nodesOff + 5 + 1)).toNat (word32At bs (nodesOff + 5 + 2)).toNat
        (word32At bs (nodesOff + 5 + 3)).toNat (word32At bs (nodesOff + 5 + 4)).toNat =
        some (.bv 1 (.const (BitVec.ofNat 1 1))) := by
      dsimp only [nodesOff]
      rw [Nat.add_assoc (10 + 2 * nVars) 5 1, Nat.add_assoc (10 + 2 * nVars) 5 2,
          Nat.add_assoc (10 + 2 * nVars) 5 3, Nat.add_assoc (10 + 2 * nVars) 5 4]
      rw [hN1.1, hN1.2.1, hN1.2.2.1, hN1.2.2.2.1, hN1.2.2.2.2]
      exact decodeNode_opConst1 vars cwords nd1 hC1
    let nd2 := nd1.insert 1 (.bv 1 (.const (BitVec.ofNat 1 1)))
    have hTot10 : nodesOff + 10 ≤ tot :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hNCore2) nodesOff) hTot
    refine ⟨nd2, ?_, ?_⟩
    · rw [parseNodes_step_slice bs tot vars cwords 1 0 nodesOff .empty
            (Nat.le_trans (Nat.add_le_add_left (by decide : 5 ≤ 10) nodesOff) hTot10) hD0,
          parseNodes_step_slice bs tot vars cwords 0 1 (nodesOff + 5) nd1
            (Nat.add_assoc nodesOff 5 5 ▸ hTot10) hD1, Nat.add_assoc]
      rfl
    · intro id hid
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hid) with rfl | h0
      · exact ⟨.const (BitVec.ofNat 1 1), rdx_get?_insert_same nd1 (by decide) _,
          by rw [bvpCoreEval_one]; rfl⟩
      · obtain rfl : id = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
        exact ⟨.const (BitVec.ofNat 1 0),
          by rw [rdx_get?_insert_ne nd1 (by decide) (by decide) (by decide),
                 rdx_get?_insert_same .empty (by decide)],
          by rw [bvpCoreEval_zero]; rfl⟩
  -- Step 2: Helper to parse remaining core pairs `2*m, 2*m+1`
  have hStep : ∀ (remPairs m : Nat) (acc : BVProgInit.BinTree BVProgInit.ProgNode),
      1 ≤ m → 2 * (m + remPairs) = nCore →
      CoreNodesOk bs nodesOff iv assign acc (2 * m) →
      ∃ ndFin,
        BVProgInit.parseNodes vars cwords (2 * remPairs) (2 * m) acc
          (((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 5 * (2 * m))) =
            some (ndFin,
              ((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 5 * nCore)) ∧
        CoreNodesOk bs nodesOff iv assign ndFin nCore := by
    intro remPairs
    induction remPairs with
    | zero =>
      intro m acc _ hEq hOk
      have hM : 2 * m = nCore := Nat.add_zero m ▸ hEq
      rw [hM] at hOk ⊢; exact ⟨acc, rfl, hOk⟩
    | succ rp ih =>
      intro m acc hm hEq hOk
      have h2m1Lt : 2 * m + 1 < nCore := by
        have h1 : m + 1 ≤ m + (rp + 1) := Nat.add_le_add_left (Nat.succ_pos rp) m
        have h2 : 2 * m + 2 ≤ nCore := hEq ▸ Nat.mul_succ 2 m ▸ Nat.mul_le_mul_left 2 h1
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
      have hPm := hPairs m hm h2m1Lt
      dsimp only at hPm
      rcases hPm with ⟨hbw, hc, hOpCase, hNOp, hNBw, hNA, hNB, hNC⟩
      have hOdLt : 2 * m + 1 < BVProgInit.u32Bound := Nat.lt_trans h2m1Lt hNCoreBd
      have hEvLt : 2 * m < BVProgInit.u32Bound := Nat.lt_trans (Nat.lt_succ_self _) hOdLt
      have hDecEv : ∃ eEv : BVProgInit.BVExpr 1,
          BVProgInit.decodeNode vars cwords acc
            (word32At bs (nodesOff + 5 * (2 * m))).toNat
            (word32At bs (nodesOff + 5 * (2 * m) + 1)).toNat
            (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat
            (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat
            (word32At bs (nodesOff + 5 * (2 * m) + 4)).toNat = some (.bv 1 eEv) ∧
          eEv.eval assign = BitVec.ofBool (bvpCoreEval bs nodesOff iv (2 * m)) := by
        rw [hbw, hc]
        rcases hOpCase with ⟨hOpV, hALt, hB0⟩ | ⟨hOpA, hALt, hBLt⟩
        · refine ⟨.var (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat, ?_, ?_⟩
          · rw [hOpV, hB0]; exact decodeNode_opVar1 vars cwords acc (hVars _ hALt)
          · rw [bvpCoreEval_even_var bs nodesOff iv hm hOpV rfl]
            change (let packed := assign.get (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat
              if h : packed.w = 1 then h ▸ packed.bv else BitVec.truncate 1 packed.bv) = _
            rw [bvpAssignOfBool_get iv hALt]; rfl
        · obtain ⟨eA, hGA, hEA⟩ := hOk _ hALt
          obtain ⟨eB, hGB, hEB⟩ := hOk _ hBLt
          refine ⟨.bin eA .and eB, ?_, ?_⟩
          · rw [hOpA]; exact decodeNode_opAnd1 vars cwords acc hGA hGB
          · rw [bvpCoreEval_even_and bs nodesOff iv hm hOpA rfl rfl hALt hBLt]
            change (BVProgInit.BVExpr.eval assign eA &&& BVProgInit.BVExpr.eval assign eB) = _
            rw [hEA, hEB]
            cases bvpCoreEval bs nodesOff iv (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat <;>
              cases bvpCoreEval bs nodesOff iv
                (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat <;> rfl
      obtain ⟨eEv, hDecEvEq, hEvEval⟩ := hDecEv
      let acc1 := acc.insert (2 * m) (.bv 1 eEv)
      have hGetEv : acc1.get? (2 * m) = some (.bv 1 eEv) := rdx_get?_insert_same acc hEvLt _
      have hDecOd : BVProgInit.decodeNode vars cwords acc1
          (word32At bs (nodesOff + 5 * (2 * m + 1))).toNat
          (word32At bs (nodesOff + 5 * (2 * m + 1) + 1)).toNat
          (word32At bs (nodesOff + 5 * (2 * m + 1) + 2)).toNat
          (word32At bs (nodesOff + 5 * (2 * m + 1) + 3)).toNat
          (word32At bs (nodesOff + 5 * (2 * m + 1) + 4)).toNat =
          some (.bv 1 (.un .not eEv)) := by
        rw [hNOp, hNBw, hNA, hNB, hNC]; exact decodeNode_opNot1 vars cwords acc1 hGetEv
      let acc2 := acc1.insert (2 * m + 1) (.bv 1 (.un .not eEv))
      have hOk2 : CoreNodesOk bs nodesOff iv assign acc2 (2 * (m + 1)) := by
        intro id hid
        rw [Nat.mul_succ] at hid
        by_cases h1 : id = 2 * m + 1
        · subst h1
          refine ⟨.un .not eEv, rdx_get?_insert_same acc1 hOdLt _, ?_⟩
          rw [bvpCoreEval_odd]
          change (~~~ BVProgInit.BVExpr.eval assign eEv) = _
          rw [hEvEval]; cases bvpCoreEval bs nodesOff iv (2 * m) <;> rfl
        · have hidLe : id ≤ 2 * m :=
            Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hid) h1)
          by_cases h2 : id = 2 * m
          · subst h2
            refine ⟨eEv, ?_, hEvEval⟩
            rw [rdx_get?_insert_ne acc1 hOdLt hEvLt (Nat.ne_of_gt (Nat.lt_succ_self _)), hGetEv]
          · have hidLt : id < 2 * m := Nat.lt_of_le_of_ne hidLe h2
            obtain ⟨e, hG, hE⟩ := hOk id hidLt
            refine ⟨e, ?_, hE⟩
            rw [rdx_get?_insert_ne acc1 hOdLt (Nat.lt_trans hidLt hEvLt) (Ne.symm h1),
                rdx_get?_insert_ne acc hEvLt (Nat.lt_trans hidLt hEvLt) (Ne.symm h2), hG]
      have hEq' : 2 * (m + 1 + rp) = nCore := by rw [Nat.add_right_comm]; exact hEq
      obtain ⟨ndFin, hRest, hFinOk⟩ := ih (m + 1) acc2 (Nat.le_trans hm (Nat.le_succ m)) hEq' hOk2
      refine ⟨ndFin, ?_, hFinOk⟩
      have hOff1 : nodesOff + 5 * (2 * m) + 5 = nodesOff + 5 * (2 * m + 1) := ls_mul5_step _ _
      have hOff2 : nodesOff + 5 * (2 * m + 1) + 5 = nodesOff + 5 * (2 * (m + 1)) := by
        rw [ls_mul5_step, Nat.mul_succ]; rfl
      rw [show 2 * (rp + 1) = (2 * rp + 1) + 1 by rw [Nat.mul_succ],
          parseNodes_step_slice bs tot vars cwords (2 * rp + 1) (2 * m) (nodesOff + 5 * (2 * m))
            acc (ls_mul5_le (Nat.lt_trans (Nat.lt_succ_self _) h2m1Lt) hTot) hDecEvEq,
          hOff1,
          parseNodes_step_slice bs tot vars cwords (2 * rp) (2 * m + 1) (nodesOff + 5 * (2 * m + 1))
            acc1 (ls_mul5_le h2m1Lt hTot) hDecOd,
          hOff2, show 2 * m + 1 + 1 = 2 * (m + 1) by rw [Nat.mul_succ]]
      exact hRest
  -- Combine step 1 (nodes 0..1) and step 2 (nodes 2..nCore-1)
  obtain ⟨nd2, hP2, hOk2⟩ := h01
  have hEvenSub : 2 * ((nCore - 2) / 2) = nCore - 2 := by
    have hmod : (nCore - 2) % 2 = 0 := by
      have h1 : (nCore - 2 + 2) % 2 = 0 := (Nat.sub_add_cancel hNCore2).symm ▸ hNCoreEven
      rwa [Nat.add_mod_right] at h1
    have hdm := Nat.div_add_mod (nCore - 2) 2; rwa [hmod, Nat.add_zero] at hdm
  have hNCEq : 2 + 2 * ((nCore - 2) / 2) = nCore := by
    rw [hEvenSub, Nat.add_comm, Nat.sub_add_cancel hNCore2]
  have hStepEq : 2 * (1 + (nCore - 2) / 2) = nCore := by rw [Nat.mul_add, Nat.mul_one, hNCEq]
  obtain ⟨ndFin, hPRest, hOkFin⟩ := hStep ((nCore - 2) / 2) 1 nd2 (Nat.le_refl 1) hStepEq hOk2
  refine ⟨ndFin, ?_, hOkFin⟩
  conv => lhs; rw [← hNCEq]
  rw [parseNodes_compose vars cwords 2 (2 * ((nCore - 2) / 2)) 0 .empty nd2 _ _ hP2]
  exact hPRest

/-- Parse one `opAppend` chain of `len - 1` nodes (`len ≥ 2`), preserving all prior nodes `< base`
and returning a `BitVec len` expression whose `j`-th LSB is `bvpCoreEval iv (outNode j)`. -/
private theorem parseNodes_appendChain (bs : List UInt8) (tot nodesOff nCore base sliceLen : Nat)
    (iv : Nat → Bool) (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (assign : BVProgInit.Assignment)
    (hBaseGe : nCore ≤ base) (hBd : base + (sliceLen - 1) < BVProgInit.u32Bound)
    (hTot : nodesOff + 5 * (base + (sliceLen - 1)) ≤ tot)
    (hLen2 : 2 ≤ sliceLen)
    (hLhs0 : (word32At bs (nodesOff + 5 * base + 3)).toNat < nCore)
    (hChain : ∀ j, 1 ≤ j → j < sliceLen →
      let nid := base + (j - 1)
      (word32At bs (nodesOff + 5 * nid)).toNat = BVProgInit.opAppend ∧
      (word32At bs (nodesOff + 5 * nid + 1)).toNat = j + 1 ∧
      (word32At bs (nodesOff + 5 * nid + 2)).toNat < nCore ∧
      (word32At bs (nodesOff + 5 * nid + 3)).toNat =
        (if j = 1 then (word32At bs (nodesOff + 5 * base + 3)).toNat else nid - 1) ∧
      (word32At bs (nodesOff + 5 * nid + 4)).toNat = 0) :
    ∀ (ndInit : BVProgInit.BinTree BVProgInit.ProgNode),
      CoreNodesOk bs nodesOff iv assign ndInit nCore →
      ∃ ndFin, ∃ eFin : BVProgInit.BVExpr sliceLen,
        BVProgInit.parseNodes vars cwords (sliceLen - 1) base ndInit
          (((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 5 * base)) =
            some (ndFin,
              ((List.range tot).map fun i => (word32At bs i).toNat).drop
                (nodesOff + 5 * (base + (sliceLen - 1)))) ∧
        ndFin.get? (base + sliceLen - 2) = some (.bv sliceLen eFin) ∧
        (∀ x < base, ndFin.get? x = ndInit.get? x) ∧
        (∀ j < sliceLen,
          (eFin.eval assign).getLsbD j =
            bvpCoreEval bs nodesOff iv
              (if j == 0 then (word32At bs (nodesOff + 5 * base + 3)).toNat
               else (word32At bs (nodesOff + 5 * (base + j - 1) + 2)).toNat)) := by
  intro ndInit hCore
  let rec go (k : Nat) (hk1 : 1 ≤ k) (hkLe : k ≤ sliceLen) :
      ∃ ndK, ∃ eK : BVProgInit.BVExpr k,
        BVProgInit.parseNodes vars cwords (k - 1) base ndInit
          (((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 5 * base)) =
            some (ndK,
              ((List.range tot).map fun i => (word32At bs i).toNat).drop
                (nodesOff + 5 * (base + (k - 1)))) ∧
        (if h1 : k = 1 then
          ndK.get? (word32At bs (nodesOff + 5 * base + 3)).toNat = some (.bv 1 (h1 ▸ eK))
        else
          ndK.get? (base + k - 2) = some (.bv k eK)) ∧
        (∀ x < base, ndK.get? x = ndInit.get? x) ∧
        (∀ j < k,
          (eK.eval assign).getLsbD j =
            bvpCoreEval bs nodesOff iv
              (if j == 0 then (word32At bs (nodesOff + 5 * base + 3)).toNat
               else (word32At bs (nodesOff + 5 * (base + j - 1) + 2)).toNat)) := by
    match k with
    | 0 => exact absurd hk1 (by decide)
    | 1 =>
      obtain ⟨e0, hG0, hE0⟩ := hCore _ hLhs0
      refine ⟨ndInit, e0, rfl, ?_, fun _ _ => rfl, ?_⟩
      · simp [hG0]
      · intro j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
        rw [hE0]; simp only [beq_self_eq_true, ↓reduceIte]
        cases bvpCoreEval bs nodesOff iv (word32At bs (nodesOff + 5 * base + 3)).toNat <;> rfl
    | m + 2 =>
      have hm1Lt : m + 1 < sliceLen := Nat.lt_of_succ_le hkLe
      obtain ⟨ndPrev, ePrev, hPPrev, hGetPrev, hPresPrev, hBitsPrev⟩ :=
        go (m + 1) (Nat.succ_pos m) (Nat.le_of_lt hm1Lt)
      have hStep := hChain (m + 1) (Nat.succ_pos m) hm1Lt
      dsimp only at hStep
      rcases hStep with ⟨hOp, hW, hALt, hB, hC⟩
      have hALt' : (word32At bs (nodesOff + 5 * (base + m) + 2)).toNat < nCore := by
        simpa [Nat.add_sub_cancel] using hALt
      obtain ⟨eBit, hGBit, hEBit⟩ := hCore _ hALt'
      have hGBit' : ndPrev.get? (word32At bs (nodesOff + 5 * (base + m) + 2)).toNat =
          some (.bv 1 eBit) := by
        rw [hPresPrev _ (Nat.lt_of_lt_of_le hALt' hBaseGe)]; exact hGBit
      have hGAcc : ndPrev.get? (word32At bs (nodesOff + 5 * (base + m) + 3)).toNat =
          some (.bv (m + 1) ePrev) := by
        have hB' : (word32At bs (nodesOff + 5 * (base + m) + 3)).toNat =
            (if m + 1 = 1 then (word32At bs (nodesOff + 5 * base + 3)).toNat
             else base + m - 1) := by simpa [Nat.add_sub_cancel] using hB
        rw [hB']
        cases m with
        | zero => simpa using hGetPrev
        | succ m' =>
          have hne : ¬ (m' + 1 + 1 = 1) := fun h => Nat.succ_ne_zero _ (Nat.succ.inj h)
          simp only [hne, ↓reduceIte] at hGetPrev ⊢
          have heq : base + (m' + 1 + 1) - 2 = base + (m' + 1) - 1 := by
            rw [← Nat.add_assoc base (m' + 1) 1, ← Nat.add_assoc base m' 1,
                Nat.add_assoc (base + m') 1 1, Nat.add_sub_cancel, Nat.add_sub_cancel]
          simpa [heq] using hGetPrev
      have hEqW : m + 2 = 1 + (m + 1) := Nat.add_comm (m + 1) 1
      let eNew : BVProgInit.BVExpr (m + 2) := .append eBit ePrev hEqW
      have hDec : BVProgInit.decodeNode vars cwords ndPrev
          (word32At bs (nodesOff + 5 * (base + m))).toNat
          (word32At bs (nodesOff + 5 * (base + m) + 1)).toNat
          (word32At bs (nodesOff + 5 * (base + m) + 2)).toNat
          (word32At bs (nodesOff + 5 * (base + m) + 3)).toNat
          (word32At bs (nodesOff + 5 * (base + m) + 4)).toNat = some (.bv (m + 2) eNew) := by
        have hOp' : (word32At bs (nodesOff + 5 * (base + m))).toNat = BVProgInit.opAppend := by
          simpa [Nat.add_sub_cancel] using hOp
        have hW' : (word32At bs (nodesOff + 5 * (base + m) + 1)).toNat = m + 2 := by
          simpa [Nat.add_sub_cancel] using hW
        have hC' : (word32At bs (nodesOff + 5 * (base + m) + 4)).toNat = 0 := by
          simpa [Nat.add_sub_cancel] using hC
        rw [hOp', hW', hC']; exact decodeNode_opAppend vars cwords ndPrev hEqW hGBit' hGAcc
      let ndNew := ndPrev.insert (base + m) (.bv (m + 2) eNew)
      have hm1LeSl : m + 1 ≤ sliceLen - 1 := Nat.le_sub_of_add_le hkLe
      have hbmLt : base + m < base + (sliceLen - 1) :=
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm1LeSl) base
      have hbmBd : base + m < BVProgInit.u32Bound := Nat.lt_trans hbmLt hBd
      refine ⟨ndNew, eNew, ?_, ?_, ?_, ?_⟩
      · have hAdd : m + 2 - 1 = (m + 1 - 1) + 1 := rfl
        rw [hAdd, parseNodes_compose vars cwords (m + 1 - 1) 1 base ndInit ndPrev _ _ hPPrev]
        simp only [Nat.add_sub_cancel]
        rw [parseNodes_step_slice bs tot vars cwords 0 (base + m) (nodesOff + 5 * (base + m))
              ndPrev (ls_mul5_le hbmLt hTot) hDec, ls_mul5_step]
        rfl
      · have hne1 : ¬ (m + 2 = 1) := fun h => Nat.succ_ne_zero _ (Nat.succ.inj h)
        have hsub2 : base + (m + 2) - 2 = base + m := by rw [← Nat.add_assoc, Nat.add_sub_cancel]
        simp only [hne1, ↓reduceDIte, hsub2]
        exact rdx_get?_insert_same ndPrev hbmBd _
      · intro x hx
        have hxb : x < base + m := Nat.lt_of_lt_of_le hx (Nat.le_add_right base m)
        rw [rdx_get?_insert_ne ndPrev hbmBd (Nat.lt_trans hxb hbmBd) (Nat.ne_of_gt hxb)]
        exact hPresPrev x hx
      · intro j hj
        change (hEqW ▸ (BVProgInit.BVExpr.eval assign eBit ++ BVProgInit.BVExpr.eval assign ePrev) :
          BitVec (m + 2)).getLsbD j = _
        rw [bv_cast_getLsbD, BitVec.getLsbD_append]
        by_cases hlt : j < m + 1
        · simp only [hlt, ↓reduceIte]; exact hBitsPrev j hlt
        · obtain rfl : j = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt)
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hEBit,
            beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero m), Bool.false_eq_true,
            show base + (m + 1) - 1 = base + m by rw [← Nat.add_assoc, Nat.add_sub_cancel]]
          cases bvpCoreEval bs nodesOff iv
            (word32At bs (nodesOff + 5 * (base + m) + 2)).toNat <;> rfl
  obtain ⟨ndFin, eFin, hP, hG, hPres, hBits⟩ :=
    go sliceLen (Nat.le_trans (by decide : 1 ≤ 2) hLen2) (Nat.le_refl _)
  have hNe1 : ¬ (sliceLen = 1) := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hLen2)
  simp only [hNe1, ↓reduceDIte] at hG
  exact ⟨ndFin, eFin, hP, hG, hPres, hBits⟩

/-- **`BVP1` Lane UNSAT Soundness (`bvpLane_unsat_outs_eq`, `<= std3`):**
If `bs` satisfies `bvpLaneValidBs bs sliceLen` and `∀ prog, BVProgInit.parse bs = some prog →
prog.Unsat`, then for EVERY boolean valuation `iv : Nat → Bool` and EVERY bit `j < sliceLen`,
the Gold and Impl core output nodes evaluate identically! -/
theorem bvpLane_unsat_outs_eq {bs : List UInt8} {sliceLen : Nat}
    (hVal : bvpLaneValidBs bs sliceLen)
    (hUnsat : ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse bs = some prog → prog.Unsat) :
    let nVars := (word32At bs 2).toNat
    let nNodes := (word32At bs 3).toNat
    let nCore := nNodes - (2 * (sliceLen - 1) + 2)
    let nodesOff := 10 + 2 * nVars
    ∀ (iv : Nat → Bool) (j : Nat), j < sliceLen →
      bvpCoreEval bs nodesOff iv (bvpOutNode bs nodesOff nCore sliceLen 0 j) =
      bvpCoreEval bs nodesOff iv (bvpOutNode bs nodesOff nCore sliceLen 1 j) := by
  intro nVars nNodes nCore nodesOff iv j hj
  rcases hVal with ⟨hSL1, hSLMax, h32, _, hMag, hVer, hNVLt, hNNLt, hNCw, hRoot, hR0, hR1,
    hNMin, hEven, hLen, hVars, hCw0, hCw1, hN00, hN01, hN02, hN03, hN04,
    hN10, hN11, hN12, hN13, hN14, hPairs, hTail, hRop, hRw, hRa, hRb, hRc⟩
  let tailNodes := 2 * (sliceLen - 1) + 2
  let tot := 10 + 2 * nVars + 5 * nNodes
  let assign := bvpAssignOfBool iv nVars
  have hNNBd : nNodes < BVProgInit.u32Bound := ls_mc_lt_u32 hNNLt
  have hTailLeNN : tailNodes ≤ nNodes := Nat.le_trans (Nat.le_add_left tailNodes 2) hNMin
  have hNCore2 : 2 ≤ nCore := Nat.le_sub_of_add_le hNMin
  have hNNSplit : nNodes = nCore + tailNodes := (Nat.sub_add_cancel hTailLeNN).symm
  have hNCoreLeNN : nCore ≤ nNodes := Nat.sub_le nNodes tailNodes
  have hNCoreBd : nCore < BVProgInit.u32Bound := Nat.lt_of_le_of_lt hNCoreLeNN hNNBd
  have hNN2Ge : 2 ≤ nNodes := Nat.le_trans hNCore2 hNCoreLeNN
  have hNNPos : 0 < nNodes := Nat.lt_of_lt_of_le (by decide) hNN2Ge
  have hNNm1Lt : nNodes - 1 < nNodes := Nat.sub_lt hNNPos (by decide)
  have hNNm2Lt : nNodes - 2 < nNodes := Nat.sub_lt hNNPos (by decide)
  have hNNm2Step : nNodes - 2 + 1 = nNodes - 1 := by
    have hge1 : 1 ≤ nNodes - 1 := Nat.le_sub_of_add_le hNN2Ge
    have h1 := Nat.sub_add_cancel hge1
    rwa [Nat.sub_sub] at h1
  have hTotGeNodesOff : nodesOff ≤ tot := Nat.le_add_right _ _
  have hTotGe8 : 8 + 2 * nVars ≤ tot :=
    Nat.le_trans (Nat.add_le_add_right (by decide : 8 ≤ 10) _) hTotGeNodesOff
  have hTotGeCore : nodesOff + 5 * nCore ≤ tot :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 5 hNCoreLeNN) nodesOff
  -- 1. Convert `bs` to words and parse header + vars + cwords
  have hBytes := bytesToWordsLE_eq_word32At tot bs hLen
  have hHdrSlice := list_map_range_slice (fun i => (word32At bs i).toNat) 0 8 tot
    (Nat.le_trans (Nat.le_add_right 8 (2 * nVars)) hTotGe8)
  obtain ⟨vars, hPVars, hVarsGet⟩ := parseVars_valid bs tot nVars nVars 0 .empty
    (Nat.zero_add nVars) hTotGe8 (ls_mc_lt_u32 hNVLt)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun k _ hk => hVars k hk)
  have hCwOffEq : 8 + 2 * nVars + 2 = nodesOff := by
    dsimp only [nodesOff]; rw [Nat.add_right_comm]
  have hCwSlice := list_map_range_slice (fun i => (word32At bs i).toNat)
    (8 + 2 * nVars) 2 tot (hCwOffEq.symm ▸ hTotGeNodesOff)
  let cwords : BVProgInit.BinTree Nat := ((BVProgInit.RadixTree.empty.insert 0 0).insert 1 1)
  have hPCw : BVProgInit.parseCwords 2 0 .empty
      (((List.range tot).map fun i => (word32At bs i).toNat).drop (8 + 2 * nVars)) =
        some (cwords, ((List.range tot).map fun i => (word32At bs i).toNat).drop nodesOff) := by
    rw [hCwSlice]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, Nat.add_zero]
    change (match BVProgInit.isU32 (word32At bs (8 + 2 * nVars)).toNat with
      | true => match BVProgInit.isU32 (word32At bs (8 + 2 * nVars + 1)).toNat with
        | true => some (((BVProgInit.RadixTree.empty.insert 0
            (word32At bs (8 + 2 * nVars)).toNat).insert 1
            (word32At bs (8 + 2 * nVars + 1)).toNat),
            (((List.range tot).map fun i => (word32At bs i).toNat).drop (8 + 2 * nVars + 2)))
        | false => none
      | false => none) = _
    rw [isU32_word32At, isU32_word32At]; dsimp only; rw [hCw0, hCw1, hCwOffEq]
  have hC0 : cwords.get? 0 = some 0 := by
    rw [rdx_get?_insert_ne _ (by decide) (by decide) (by decide),
        rdx_get?_insert_same .empty (by decide)]
  have hC1 : cwords.get? 1 = some 1 := rdx_get?_insert_same _ (by decide) _
  -- 2. Parse core nodes `0 .. nCore - 1`
  obtain ⟨ndCore, hPCore, hCoreOk⟩ := parseNodes_core_valid bs tot nVars nCore iv vars cwords
    hVarsGet hC0 hC1 hNCoreBd hNCore2 hEven hTotGeCore
    ⟨hN00, hN01, hN02, hN03, hN04⟩ ⟨hN10, hN11, hN12, hN13, hN14⟩ hPairs
  have hDropEnd : ((List.range tot).map fun i => (word32At bs i).toNat).drop
      (nodesOff + 5 * (nNodes - 1) + 5) = [] :=
    List.drop_eq_nil_of_le (by
      rw [List.length_map, List.length_range, ls_mul5_step, Nat.sub_add_cancel hNNPos]
      exact Nat.le_refl _)
  -- 3. Parse output chains + eq + bnot root, getting `(eL, eR : BVExpr sliceLen)`
  have hFinish : ∃ (ndFin : BVProgInit.BinTree BVProgInit.ProgNode)
      (eL eR : BVProgInit.BVExpr sliceLen),
      BVProgInit.parseNodes vars cwords tailNodes nCore ndCore
        (((List.range tot).map fun i => (word32At bs i).toNat).drop (nodesOff + 5 * nCore)) =
          some (ndFin, []) ∧
      ndFin.get? (nNodes - 1) = some (.bool (.not (.literal (.bin eL .eq eR)))) ∧
      (∀ b < sliceLen,
        (eL.eval assign).getLsbD b =
          bvpCoreEval bs nodesOff iv (bvpOutNode bs nodesOff nCore sliceLen 0 b) ∧
        (eR.eval assign).getLsbD b =
          bvpCoreEval bs nodesOff iv (bvpOutNode bs nodesOff nCore sliceLen 1 b)) := by
    by_cases h1 : sliceLen = 1
    · subst h1
      simp only [↓reduceIte] at hTail
      rcases hTail with ⟨hEop, hEw, hEa, hEb, hEc⟩
      have hNC : nNodes - 2 = nCore := rfl
      obtain ⟨eL, hGL, hEL⟩ := hCoreOk _ hEa
      obtain ⟨eR, hGR, hER⟩ := hCoreOk _ hEb
      have hDecEq : BVProgInit.decodeNode vars cwords ndCore
          (word32At bs (nodesOff + 5 * nCore)).toNat
          (word32At bs (nodesOff + 5 * nCore + 1)).toNat
          (word32At bs (nodesOff + 5 * nCore + 2)).toNat
          (word32At bs (nodesOff + 5 * nCore + 3)).toNat
          (word32At bs (nodesOff + 5 * nCore + 4)).toNat =
            some (.bool (.literal (.bin eL .eq eR))) := by
        rw [← hNC, hEop, hEw, hEc]; exact decodeNode_opEq vars cwords ndCore hGL hGR
      let nd1 := ndCore.insert nCore (.bool (.literal (.bin eL .eq eR)))
      have hG1 : nd1.get? (nNodes - 2) = some (.bool (.literal (.bin eL .eq eR))) := by
        rw [hNC]; exact rdx_get?_insert_same ndCore hNCoreBd _
      have hDecRt : BVProgInit.decodeNode vars cwords nd1
          (word32At bs (nodesOff + 5 * (nNodes - 1))).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 1)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 2)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 3)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 4)).toNat =
          some (.bool (.not (.literal (.bin eL .eq eR)))) := by
        rw [hRop, hRw, hRa, hRb, hRc]; exact decodeNode_opBNot vars cwords nd1 hG1
      let nd2 := nd1.insert (nNodes - 1) (.bool (.not (.literal (.bin eL .eq eR))))
      refine ⟨nd2, eL, eR, ?_, rdx_get?_insert_same nd1 (Nat.lt_trans hNNm1Lt hNNBd) _, ?_⟩
      · have hStepOff : nodesOff + 5 * nCore + 5 = nodesOff + 5 * (nNodes - 1) := by
          rw [ls_mul5_step, ← hNC, hNNm2Step]
        change BVProgInit.parseNodes vars cwords 2 nCore ndCore _ = _
        rw [parseNodes_step_slice bs tot vars cwords 1 nCore (nodesOff + 5 * nCore) ndCore
              (ls_mul5_le (hNC ▸ hNNm2Lt) (Nat.le_refl _)) hDecEq,
            hStepOff, ← hNC, hNNm2Step,
            parseNodes_step_slice bs tot vars cwords 0 (nNodes - 1) (nodesOff + 5 * (nNodes - 1))
              nd1 (ls_mul5_le hNNm1Lt (Nat.le_refl _)) hDecRt, hDropEnd, parseNodes_zero]
      · intro b hb
        obtain rfl : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
        unfold bvpOutNode
        simp only [beq_self_eq_true, ↓reduceIte, ← hNC, Nat.add_zero]
        rw [hEL, hER]
        exact ⟨by cases bvpCoreEval bs nodesOff iv
                    (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat <;> rfl,
               by cases bvpCoreEval bs nodesOff iv
                    (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat <;> rfl⟩
    · simp only [h1, ↓reduceIte] at hTail
      rcases hTail with ⟨hLhs0, hRhs0, hCh, hEop, hEw, hEa, hEb, hEc⟩
      have hLen2 : 2 ≤ sliceLen := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hSL1 (Ne.symm h1))
      have hTailSplit : tailNodes = (sliceLen - 1) + ((sliceLen - 1) + 2) := by
        dsimp only [tailNodes]; rw [Nat.two_mul, Nat.add_assoc]
      have hEqIdx : nCore + (sliceLen - 1) + (sliceLen - 1) = nNodes - 2 := by
        have h1' : nCore + (sliceLen - 1) + (sliceLen - 1) + 2 = nNodes := by
          rw [hNNSplit, hTailSplit, Nat.add_assoc, Nat.add_assoc]
        exact (Nat.eq_sub_of_add_eq h1')
      have hBEndLe : nCore + (sliceLen - 1) + (sliceLen - 1) ≤ nNodes :=
        hEqIdx.symm ▸ Nat.le_of_lt hNNm2Lt
      have hAEndLe : nCore + (sliceLen - 1) ≤ nNodes :=
        Nat.le_trans (Nat.le_add_right _ _) hBEndLe
      obtain ⟨ndA, eL, hPA, hGA, hPresA, hBitsA⟩ := parseNodes_appendChain bs tot nodesOff nCore
        nCore sliceLen iv vars cwords assign (Nat.le_refl _) (Nat.lt_of_le_of_lt hAEndLe hNNBd)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hAEndLe) nodesOff) hLen2 hLhs0
        (fun j h1j h2j => let h := hCh j h1j h2j; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        ndCore hCoreOk
      have hCoreA : CoreNodesOk bs nodesOff iv assign ndA nCore := fun id hid => by
        obtain ⟨e, hG, hE⟩ := hCoreOk id hid; exact ⟨e, hPresA id hid ▸ hG, hE⟩
      obtain ⟨ndB, eR, hPB, hGB, hPresB, hBitsB⟩ := parseNodes_appendChain bs tot nodesOff nCore
        (nCore + (sliceLen - 1)) sliceLen iv vars cwords assign (Nat.le_add_right nCore _)
        (Nat.lt_of_le_of_lt hBEndLe hNNBd)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hBEndLe) nodesOff) hLen2 hRhs0
        (fun j h1j h2j => (hCh j h1j h2j).2.2.2.2.2) ndA hCoreA
      have hGA' : ndB.get? (nCore + sliceLen - 2) = some (.bv sliceLen eL) := by
        have hltA : nCore + sliceLen - 2 < nCore + (sliceLen - 1) := by
          rw [Nat.add_sub_assoc hLen2]
          exact Nat.add_lt_add_left
            (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hLen2) (by decide)) nCore
        rw [hPresB _ hltA]; exact hGA
      have hDecEq : BVProgInit.decodeNode vars cwords ndB
          (word32At bs (nodesOff + 5 * (nNodes - 2))).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 2) + 1)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 2) + 4)).toNat =
            some (.bool (.literal (.bin eL .eq eR))) := by
        rw [hEop, hEw, hEa, hEb, hEc]; exact decodeNode_opEq vars cwords ndB hGA' hGB
      let ndEq := ndB.insert (nNodes - 2) (.bool (.literal (.bin eL .eq eR)))
      have hGEq := rdx_get?_insert_same ndB (Nat.lt_trans hNNm2Lt hNNBd)
        (.bool (.literal (.bin eL .eq eR)))
      have hDecRt : BVProgInit.decodeNode vars cwords ndEq
          (word32At bs (nodesOff + 5 * (nNodes - 1))).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 1)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 2)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 3)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 1) + 4)).toNat =
          some (.bool (.not (.literal (.bin eL .eq eR)))) := by
        rw [hRop, hRw, hRa, hRb, hRc]; exact decodeNode_opBNot vars cwords ndEq hGEq
      let ndFin := ndEq.insert (nNodes - 1) (.bool (.not (.literal (.bin eL .eq eR))))
      refine ⟨ndFin, eL, eR, ?_, rdx_get?_insert_same ndEq (Nat.lt_trans hNNm1Lt hNNBd) _, ?_⟩
      · have hStepOff : nodesOff + 5 * (nNodes - 2) + 5 = nodesOff + 5 * (nNodes - 1) := by
          rw [ls_mul5_step, hNNm2Step]
        rw [hTailSplit, parseNodes_compose vars cwords (sliceLen - 1) _ nCore ndCore ndA _ _ hPA,
            parseNodes_compose vars cwords (sliceLen - 1) 2 (nCore + (sliceLen - 1)) ndA ndB
              _ _ hPB,
            hEqIdx,
            parseNodes_step_slice bs tot vars cwords 1 (nNodes - 2) (nodesOff + 5 * (nNodes - 2))
              ndB (ls_mul5_le hNNm2Lt (Nat.le_refl _)) hDecEq,
            hStepOff, hNNm2Step,
            parseNodes_step_slice bs tot vars cwords 0 (nNodes - 1) (nodesOff + 5 * (nNodes - 1))
              ndEq (ls_mul5_le hNNm1Lt (Nat.le_refl _)) hDecRt, hDropEnd]
        rfl
      · intro b hb
        unfold bvpOutNode
        have hNe : (sliceLen == 1) = false := beq_eq_false_iff_ne.mpr h1
        simp only [hNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          show (1 == 0) = false from rfl]
        exact ⟨hBitsA b hb, hBitsB b hb⟩
  obtain ⟨ndFin, eL, eR, hPTail, hGRoot, hBits⟩ := hFinish
  -- 4. Assemble full `BVProgInit.parse bs = some (.not (.literal (.bin eL .eq eR)))`
  have hParse : BVProgInit.parse bs = some (.not (.literal (.bin eL .eq eR))) := by
    unfold BVProgInit.parse; rw [hBytes]; dsimp only
    rw [← List.drop_zero (l := (List.range tot).map fun i => (word32At bs i).toNat), hHdrSlice]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, Nat.zero_add]
    change (match BVProgInit.isU32 (word32At bs 0).toNat &&
        BVProgInit.isU32 (word32At bs 1).toNat &&
        BVProgInit.isU32 (word32At bs 2).toNat && BVProgInit.isU32 (word32At bs 3).toNat &&
        BVProgInit.isU32 (word32At bs 4).toNat && BVProgInit.isU32 (word32At bs 5).toNat &&
        BVProgInit.isU32 (word32At bs 6).toNat && BVProgInit.isU32 (word32At bs 7).toNat &&
        Nat.beq (word32At bs 0).toNat BVProgInit.bvpMagic &&
        Nat.beq (word32At bs 1).toNat BVProgInit.bvpVersion &&
        Nat.blt 0 (word32At bs 3).toNat && Nat.blt (word32At bs 5).toNat (word32At bs 3).toNat with
      | true =>
        match BVProgInit.parseVars (word32At bs 2).toNat 0 .empty
            (List.drop 8 (List.map (fun i => (word32At bs i).toNat) (List.range tot))) with
        | some (vars, rest1) =>
          match BVProgInit.parseCwords (word32At bs 4).toNat 0 .empty rest1 with
          | some (cwords, rest2) =>
            match BVProgInit.parseNodes vars cwords (word32At bs 3).toNat 0 .empty rest2 with
            | some (nodes, []) =>
              match nodes.get? (word32At bs 5).toNat with
              | some (.bool e) => some e
              | _ => none
            | _ => none
          | none => none
        | none => none
      | false => none) = _
    have hRtEq : (word32At bs 5).toNat = nNodes - 1 := Nat.eq_sub_of_add_eq hRoot
    rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At,
        isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At,
        Nat.blt_eq.mpr (show 0 < (word32At bs 3).toNat from hNNPos),
        Nat.blt_eq.mpr (show (word32At bs 5).toNat < (word32At bs 3).toNat from hRtEq ▸ hNNm1Lt)]
    simp only [hMag, hVer, Nat.beq_refl, Bool.and_self]
    rw [show BVProgInit.parseVars (word32At bs 2).toNat 0 .empty
      (List.drop 8 (List.map (fun i => (word32At bs i).toNat) (List.range tot))) = _ from hPVars]
    dsimp only; rw [hNCw, hPCw]; dsimp only
    rw [show (word32At bs 3).toNat = nCore + tailNodes from hNNSplit,
        parseNodes_compose vars cwords nCore tailNodes 0 .empty ndCore _ _ hPCore,
        Nat.zero_add, hPTail]; dsimp only; rw [hRtEq, hGRoot]
  -- 5. Apply `hUnsat` at `assign`, extract bit `j`!
  have hU : (! (BVProgInit.BVExpr.eval assign eL == BVProgInit.BVExpr.eval assign eR)) = false :=
    hUnsat _ hParse assign
  simp only [Bool.not_eq_false', beq_iff_eq] at hU
  have ⟨hBL, hBR⟩ := hBits j hj
  rw [← hBL, ← hBR, hU]

/-! ## 4. Structural `BVP1` Gate-Match & Shell/Lane Embedding Predicates -/

/-- Structural AND-gate match inside a valid `BVP1` core region (`ma, mb, tl < nCore`). -/
@[expose] def bvpGateMatch (bs : List UInt8) (nodesOff nCore : Nat) (ma mb tl : UInt32) : Bool :=
  if ma == 0 || mb == 0 || ma == (mb ^^^ 1) then
    tl == 0
  else if ma == 1 then
    tl == mb
  else if mb == 1 then
    tl == ma
  else if ma == mb then
    tl == ma
  else
    let t := tl.toNat
    if t % 2 == 0 && 2 ≤ t && t < nCore then
      let op := word32At bs (nodesOff + 5 * t)
      let a  := word32At bs (nodesOff + 5 * t + 2)
      let b  := word32At bs (nodesOff + 5 * t + 3)
      op == UInt32.ofNat BVProgInit.opAnd &&
        ((a == ma && b == mb) || (a == mb && b == ma))
    else false

theorem bvpGateMatch_sound {bs : List UInt8} {sliceLen : Nat}
    (hVal : bvpLaneValidBs bs sliceLen)
    (iv : Nat → Bool) {ma mb tl : UInt32}
    (hm : bvpGateMatch bs (10 + 2 * (word32At bs 2).toNat)
      ((word32At bs 3).toNat - (2 * (sliceLen - 1) + 2)) ma mb tl = true) :
    let nodesOff := 10 + 2 * (word32At bs 2).toNat
    bvpCoreEval bs nodesOff iv tl.toNat =
      (bvpCoreEval bs nodesOff iv ma.toNat && bvpCoreEval bs nodesOff iv mb.toNat) := by
  intro nodesOff
  let nVars := (word32At bs 2).toNat
  let nNodes := (word32At bs 3).toNat
  let nCore := nNodes - (2 * (sliceLen - 1) + 2)
  unfold bvpGateMatch at hm
  split at hm
  · rename_i hc0
    have htl : tl = 0 := beq_iff_eq.mp hm
    subst htl
    rw [show (0 : UInt32).toNat = 0 from rfl, bvpCoreEval_zero]
    simp only [Bool.or_eq_true, beq_iff_eq] at hc0
    rcases hc0 with (rfl | rfl) | hcomp
    · rw [show (0 : UInt32).toNat = 0 from rfl, bvpCoreEval_zero]; rfl
    · rw [show (0 : UInt32).toNat = 0 from rfl, bvpCoreEval_zero, Bool.and_false]
    · subst hcomp
      rw [UInt32.toNat_xor, show (1 : UInt32).toNat = 1 from rfl,
          bvpCoreEval_xor_bit bs nodesOff iv mb.toNat 1 (Nat.le_refl 1)]
      cases bvpCoreEval bs nodesOff iv mb.toNat <;> rfl
  · split at hm
    · rename_i hc1
      have hma : ma = 1 := beq_iff_eq.mp hc1
      have htl : tl = mb := beq_iff_eq.mp hm
      subst hma htl
      rw [show (1 : UInt32).toNat = 1 from rfl, bvpCoreEval_one, Bool.true_and]
    · split at hm
      · rename_i hc2
        have hmb : mb = 1 := beq_iff_eq.mp hc2
        have htl : tl = ma := beq_iff_eq.mp hm
        subst hmb htl
        rw [show (1 : UInt32).toNat = 1 from rfl, bvpCoreEval_one, Bool.and_true]
      · split at hm
        · rename_i hc3
          have hab : ma = mb := beq_iff_eq.mp hc3
          have htl : tl = ma := beq_iff_eq.mp hm
          subst hab htl
          simp [Bool.and_self]
        · dsimp only at hm
          split at hm
          · rename_i htb
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htb
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            rcases htb with ⟨⟨hEven, hGe2⟩, hLtCore⟩
            rcases hm with ⟨hOpEq, hAb⟩
            let m := tl.toNat / 2
            have hTm : tl.toNat = 2 * m := by
              have hdm := (Nat.div_add_mod tl.toNat 2).symm; rwa [hEven, Nat.add_zero] at hdm
            have hm1 : 1 ≤ m := Nat.div_pos hGe2 (by decide)
            have hEvenCore : nCore % 2 = 0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have h2m1Lt : 2 * m + 1 < nCore := by
              have hne : tl.toNat + 1 ≠ nCore := fun h => by
                have hm := congrArg (· % 2) h
                rw [Nat.add_mod, hEven, hEvenCore] at hm; exact absurd hm (by decide)
              exact hTm ▸ Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hLtCore) hne
            have hPair :=
              hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 h2m1Lt
            dsimp only at hPair
            have hOpNat : (word32At bs (nodesOff + 5 * (2 * m))).toNat = BVProgInit.opAnd := by
              rw [← hTm, hOpEq]; rfl
            rcases hPair.2.2.1 with ⟨hV, _, _⟩ | ⟨_, hALt, hBLt⟩
            · rw [hOpNat] at hV; cases hV
            · rw [hTm, bvpCoreEval_even_and bs nodesOff iv hm1 hOpNat rfl rfl hALt hBLt]
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hAb
              rw [← hTm]
              rcases hAb with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · rw [hA, hB]
              · rw [hA, hB, Bool.and_comm]
          · cases hm

/-- Map a shell literal (`A = nShellPi`) through `(piToCec, gateMap)` into `mul1ShellProb`
(`0xFFFFFFFF` if an unmapped PI is referenced). -/
@[expose] def mapShellToCecLit (nShellPi : Nat) (piToCec gateMap : Array UInt32)
    (lit : UInt32) : UInt32 :=
  let v := (lit >>> 1).toNat
  let inv := lit &&& 1
  if v == 0 then lit
  else if v ≤ nShellPi then
    let cl := piToCec.getD (v - 1) mulCutLinkUnmapped
    if cl == mulCutLinkUnmapped then mulCutLinkUnmapped else cl ^^^ inv
  else
    let gl := gateMap.getD (v - nShellPi - 1) 0
    gl ^^^ inv

/-- Map a lane literal (`A = nPi`) through `(piToBvp, laneMap)` into a `BVP1` core node
(`0xFFFFFFFF` if an unmapped PI or out-of-COI gate is referenced). -/
@[expose] def mapLaneToBvpLit (nPi : Nat) (piToBvp laneMap : Array UInt32)
    (lit : UInt32) : UInt32 :=
  let v := (lit >>> 1).toNat
  let inv := lit &&& 1
  if v == 0 then inv
  else if v ≤ nPi then
    let nd := piToBvp.getD (v - 1) mulCutLinkUnmapped
    if nd == mulCutLinkUnmapped then mulCutLinkUnmapped else nd ^^^ inv
  else
    let nd := laneMap.getD (v - nPi - 1) mulCutLinkUnmapped
    if nd == mulCutLinkUnmapped then mulCutLinkUnmapped else nd ^^^ inv

/-- Shell PI-map validity (`shellPiToCec` has left-inverse `cecPiToShell`). -/
@[expose] def ShellPiMapOk (nShellPi cecNPi : Nat) (piToCec cecToPi : Array UInt32) : Prop :=
  piToCec.size = nShellPi ∧ cecToPi.size = cecNPi ∧
  ∀ i < nShellPi,
    let cl := piToCec.getD i mulCutLinkUnmapped
    cl ≠ mulCutLinkUnmapped →
      (cl &&& 1) = 0 ∧ 1 ≤ (cl >>> 1).toNat ∧ (cl >>> 1).toNat ≤ cecNPi ∧
      (cecToPi.getD ((cl >>> 1).toNat - 1) 0).toNat = i + 1

/-- Structural embedding of one side (`shell`, `shellOuts`) into `shellProb` (`side = 0` or `1`). -/
@[expose] def ShellSideOk (shellProb : CecProb) (shell : Aig) (shellOuts : Array UInt32)
    (nShellPi nOut : Nat) (piToCec gateMap : Array UInt32) (side : Nat) : Prop :=
  shell.A = nShellPi ∧ shellOuts.size = nOut ∧ gateMap.size = shell.nodes.size ∧
  (∀ j < shell.nodes.size,
    let (la, lb) := shell.nodes.getD j (0, 0)
    let ma := mapShellToCecLit nShellPi piToCec gateMap la
    let mb := mapShellToCecLit nShellPi piToCec gateMap lb
    (la >>> 1).toNat < nShellPi + 1 + j ∧
    (lb >>> 1).toNat < nShellPi + 1 + j ∧
    ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
    gateMatch shellProb.orig shellProb.orig.A ma mb (gateMap.getD j 0) = true) ∧
  (∀ o < nOut,
    let sl := shellOuts.getD o 0
    let ms := mapShellToCecLit nShellPi piToCec gateMap sl
    (sl >>> 1).toNat < nShellPi + 1 + shell.nodes.size ∧
    ms ≠ mulCutLinkUnmapped ∧
    ∃ q, shellProb.outs[o]? = some q ∧ ms = (if side == 0 then q.1 else q.2))

/-- `BVP1` lane PI-map validity (`piToBvp` points to `opVar k` with `bvpVarToPi[k] = v + 1`). -/
@[expose] def BvpPiMapOk (bvpBs : List UInt8) (nPi nVars nCore : Nat)
    (varToPi piToBvp : Array UInt32) : Prop :=
  varToPi.size = nVars ∧ piToBvp.size = nPi ∧
  (∀ k < nVars, 1 ≤ (varToPi.getD k 0).toNat ∧ (varToPi.getD k 0).toNat ≤ nPi) ∧
  (∀ v < nPi,
    let nd := piToBvp.getD v mulCutLinkUnmapped
    nd ≠ mulCutLinkUnmapped →
      let nodesOff := 10 + 2 * nVars
      nd.toNat % 2 = 0 ∧ 2 ≤ nd.toNat ∧ nd.toNat < nCore ∧
      (word32At bvpBs (nodesOff + 5 * nd.toNat)).toNat = BVProgInit.opVar ∧
      let k := (word32At bvpBs (nodesOff + 5 * nd.toNat + 2)).toNat
      k < nVars ∧ (varToPi.getD k 0).toNat = v + 1)

/-- Structural embedding of one side's lane slice `[lo .. lo + sliceLen)` into `bvpBs`. -/
@[expose] def LaneSideOk (bvpBs : List UInt8) (lanes : Aig) (laneOuts : Array UInt32)
    (nPi nVars nCore lo sliceLen side : Nat) (piToBvp laneMap : Array UInt32) : Prop :=
  lanes.A = nPi ∧ laneMap.size = lanes.nodes.size ∧ lo + sliceLen ≤ laneOuts.size ∧
  let nodesOff := 10 + 2 * nVars
  (∀ i < lanes.nodes.size,
    let tl := laneMap.getD i mulCutLinkUnmapped
    tl ≠ mulCutLinkUnmapped →
      let (la, lb) := lanes.nodes.getD i (0, 0)
      let ma := mapLaneToBvpLit nPi piToBvp laneMap la
      let mb := mapLaneToBvpLit nPi piToBvp laneMap lb
      tl.toNat < nCore ∧
      (la >>> 1).toNat < nPi + 1 + i ∧
      (lb >>> 1).toNat < nPi + 1 + i ∧
      ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
      bvpGateMatch bvpBs nodesOff nCore ma mb tl = true) ∧
  (∀ j < sliceLen,
    let ol := laneOuts.getD (lo + j) 0
    let mo := mapLaneToBvpLit nPi piToBvp laneMap ol
    (ol >>> 1).toNat < nPi + 1 + lanes.nodes.size ∧
    mo ≠ mulCutLinkUnmapped ∧
    mo.toNat = bvpOutNode bvpBs nodesOff nCore sliceLen side j)

/-- **Complete `MulCutNative` v2 Linkage Postcondition (`MulCutLinkOk`):**
Exact semantic property established when `mul_cut_link_check(buf0, len0, buf1, len1, buf2, len2)`
returns `1#64`. -/
@[expose] def MulCutLinkOk (buf0 buf1 buf2 : List UInt8) : Prop :=
  ∃ (subBs shellBs goldBs implBs : List UInt8) (bvpList : List (List UInt8))
    (pG pI : MulCutProblem) (shellPiToCec cecPiToShell shellGToCec shellIToCec : Array UInt32)
    (slices : List (Nat × Nat)) (cutToLane : Array UInt32),
    unpackFramedBytesAux 4 buf0 0 = some ([subBs, shellBs, goldBs, implBs], buf0.length) ∧
    unpackFramedBytesAux bvpList.length buf1 0 = some (bvpList, buf1.length) ∧
    cec2ValidBs subBs ∧ cec2ValidBs shellBs ∧
    parseMulCutProblem goldBs = some pG ∧ parseMulCutProblem implBs = some pI ∧
    let subProb := cecProbOfValidBs subBs
    let shellProb := cecProbOfValidBs shellBs
    -- 1. hMulDims
    pG.nPi = pI.nPi ∧ pG.nCut = pI.nCut ∧ pG.nOut = pI.nOut ∧
    1 ≤ pG.nCut ∧ 1 ≤ pG.nOut ∧
    subProb.orig.A = pG.nPi ∧ subProb.outs.length = pG.nOut ∧
    shellProb.outs.length = pG.nOut ∧
    -- 2. hMul1Link (exact target AIG & output-pair equality!)
    pG.tgt = subProb.orig ∧ pI.tgt = subProb.orig ∧
    pG.tgtOuts.size = pG.nOut ∧ pI.tgtOuts.size = pI.nOut ∧
    (∀ o < pG.nOut,
      subProb.outs[o]? = some (pG.tgtOuts.getD o 0, pI.tgtOuts.getD o 0)) ∧
    -- 3. hMul1Shell
    ShellPiMapOk (pG.nPi + pG.nCut) shellProb.orig.A shellPiToCec cecPiToShell ∧
    ShellSideOk shellProb pG.shell pG.shellOuts (pG.nPi + pG.nCut) pG.nOut
      shellPiToCec shellGToCec 0 ∧
    ShellSideOk shellProb pI.shell pI.shellOuts (pG.nPi + pG.nCut) pG.nOut
      shellPiToCec shellIToCec 1 ∧
    -- 4. hMul1Lanes
    1 ≤ bvpList.length ∧ bvpList.length ≤ mulCutLinkMaxLanes ∧
    slices.length = bvpList.length ∧ cutToLane.size = pG.nCut ∧
    (∀ c < pG.nCut,
      let m := (cutToLane.getD c 0).toNat
      ∃ sl, slices[m]? = some sl ∧ sl.1 ≤ c ∧ c < sl.1 + sl.2) ∧
    (∀ m < bvpList.length,
      ∃ (bvpBs : List UInt8) (lo sliceLen : Nat)
        (varToPi piToBvp laneGToBvp laneIToBvp : Array UInt32),
        bvpList[m]? = some bvpBs ∧ slices[m]? = some (lo, sliceLen) ∧
        bvpLaneValidBs bvpBs sliceLen ∧
        let nVars := (word32At bvpBs 2).toNat
        let nCore := (word32At bvpBs 3).toNat - (2 * (sliceLen - 1) + 2)
        BvpPiMapOk bvpBs pG.nPi nVars nCore varToPi piToBvp ∧
        LaneSideOk bvpBs pG.lanes pG.laneOuts pG.nPi nVars nCore lo sliceLen 0
          piToBvp laneGToBvp ∧
        LaneSideOk bvpBs pI.lanes pI.laneOuts pG.nPi nVars nCore lo sliceLen 1
          piToBvp laneIToBvp) ∧
    buf2.length % 4 = 0

/-! ## 5. Soundness of Shell & Lane Embeddings + Top-Level Composition Theorem -/

private theorem u32_lsr1_toNat_link (w : UInt32) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow]

private theorem u32_and1_toNat_link (w : UInt32) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem u32_and1_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 := by
  have hlt : (l &&& 1).toNat < 2 := by rw [u32_and1_toNat_link]; exact Nat.mod_lt _ (by decide)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with h1 | h0
  · exact Or.inr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1))
  · exact Or.inl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0))))
private theorem u32_and1_ne0_eq (l : UInt32) : ((l &&& 1) != 0) = ((l &&& 1) == 1) := by
  rcases u32_and1_cases l with h | h <;> rw [h] <;> rfl
private theorem u32_and1_nat_eq (l : UInt32) : ((l &&& 1).toNat == 1) = ((l &&& 1) != 0) := by
  rcases u32_and1_cases l with h | h <;> rw [h] <;> rfl
private theorem ls_sub_sub_lt {v n b : Nat} (hgt : ¬ v ≤ n) (hbnd : v < n + 1 + b) :
    v - n - 1 < b ∧ n + 1 + (v - n - 1) = v := by
  have h1 : n + 1 ≤ v := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  rw [Nat.sub_sub]
  exact ⟨Nat.sub_lt_left_of_lt_add h1 hbnd, Nat.add_sub_cancel' h1⟩

private theorem evalLit_xor_and1_link (a : Aig) (ρ : Nat → Bool) (base l : UInt32) :
    a.evalLit ρ (base ^^^ (l &&& 1)) = (a.evalLit ρ base != ((l &&& 1) == 1)) := by
  rcases u32_and1_cases l with h0 | h1
  · rw [h0]; simp
  · rw [h1, Aig.evalLit_xor_one]; simp

private theorem mapShellToCecLit_sound {shellProb : CecProb} {shell : Aig} {nShellPi : Nat}
    {piToCec cecToPi gateMap : Array UInt32} (hShA : shell.A = nShellPi)
    (hPiOk : ShellPiMapOk nShellPi shellProb.orig.A piToCec cecToPi)
    (σ : Nat → Bool) (bound : Nat)
    (hNodes : ∀ j < bound,
      shell.evalNode σ (nShellPi + 1 + j) =
        shellProb.orig.evalLit
          (fun k => if 1 ≤ k ∧ k ≤ shellProb.orig.A then
            σ (cecToPi.getD (k - 1) 0).toNat else false)
          (gateMap.getD j 0))
    (lit : UInt32) (hbnd : (lit >>> 1).toNat < nShellPi + 1 + bound)
    (hMapped : mapShellToCecLit nShellPi piToCec gateMap lit ≠ mulCutLinkUnmapped) :
    let ρCec : Nat → Bool := fun k =>
      if 1 ≤ k ∧ k ≤ shellProb.orig.A then σ (cecToPi.getD (k - 1) 0).toNat else false
    shell.evalLit σ lit =
      shellProb.orig.evalLit ρCec (mapShellToCecLit nShellPi piToCec gateMap lit) := by
  intro ρCec
  unfold mapShellToCecLit at hMapped ⊢; dsimp only at hMapped ⊢
  by_cases hv0 : (lit >>> 1).toNat = 0
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    unfold Aig.evalLit; rw [hv0, Aig.evalNode_zero, Aig.evalNode_zero]
  · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hMapped ⊢
    have hvPos : 1 ≤ (lit >>> 1).toNat := Nat.pos_of_ne_zero hv0
    by_cases hvPi : (lit >>> 1).toNat ≤ nShellPi
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let cl := piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped
      have hNe : cl ≠ mulCutLinkUnmapped := fun h => by
        simp only [show piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h, beq_self_eq_true, ↓reduceIte] at hMapped
        exact hMapped rfl
      simp only [show (piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      have ⟨hEven, hK1, hKLe, hInv⟩ := hPiOk.2.2 ((lit >>> 1).toNat - 1)
        (Nat.lt_of_lt_of_le (Nat.sub_lt hvPos (by decide)) hvPi) hNe
      rw [evalLit_xor_and1_link]
      have hEvCl : shellProb.orig.evalLit ρCec cl = σ (lit >>> 1).toNat := by
        unfold Aig.evalLit
        have hInv0 : ((cl &&& 1) != 0) = false := by rw [hEven]; rfl
        rw [Aig.evalNode_atom shellProb.orig ρCec hK1 hKLe]
        simp only [hInv0, Bool.xor_false, ρCec, hK1, hKLe, and_self, ↓reduceIte, hInv,
          Nat.sub_add_cancel hvPos]
      rw [hEvCl]; unfold Aig.evalLit
      rw [Aig.evalNode_atom shell σ hvPos (hShA.symm ▸ hvPi), u32_and1_ne0_eq]
    · simp only [hvPi, ↓reduceIte]
      rw [evalLit_xor_and1_link]
      obtain ⟨hj, hEq⟩ := ls_sub_sub_lt hvPi hbnd
      have hNd := hNodes ((lit >>> 1).toNat - nShellPi - 1) hj
      rw [hEq] at hNd; rw [← hNd]; unfold Aig.evalLit; rw [u32_and1_ne0_eq]

private theorem shellSide_evalLit_eq {shellProb : CecProb} {shell : Aig} {shellOuts : Array UInt32}
    {nShellPi nOut side : Nat} {piToCec cecToPi gateMap : Array UInt32}
    (hProbWf : shellProb.orig.Wf)
    (hPiOk : ShellPiMapOk nShellPi shellProb.orig.A piToCec cecToPi)
    (hSide : ShellSideOk shellProb shell shellOuts nShellPi nOut piToCec gateMap side)
    (σ : Nat → Bool) {o : Nat} (ho : o < nOut) :
    let ρCec : Nat → Bool := fun k =>
      if 1 ≤ k ∧ k ≤ shellProb.orig.A then σ (cecToPi.getD (k - 1) 0).toNat else false
    ∃ q, shellProb.outs[o]? = some q ∧
      shell.evalLit σ (shellOuts.getD o 0) =
        shellProb.orig.evalLit ρCec (if side == 0 then q.1 else q.2) := by
  intro ρCec
  rcases hSide with ⟨hShA, _, _, hGates, hOuts⟩
  have hShWf : shell.Wf := by
    intro j hj
    have h := hGates j hj
    have hG : shell.nodes.getD j (0, 0) = shell.nodes[j] := by simp [Array.getD, hj]
    rw [hG] at h
    exact ⟨by rw [hShA]; exact h.1, by rw [hShA]; exact h.2.1⟩
  have hNodes : ∀ j < shell.nodes.size,
      shell.evalNode σ (nShellPi + 1 + j) = shellProb.orig.evalLit ρCec (gateMap.getD j 0) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have h := hGates j hj
      have hG : shell.nodes.getD j (0, 0) = shell.nodes[j] := by simp [Array.getD, hj]
      rw [hG] at h
      rcases h with ⟨hA, hB, hMa, hMb, hGm⟩
      have hEvG := Aig.evalNode_gate hShWf σ hj
      rw [hShA] at hEvG
      rw [hEvG]
      let ih' := fun m hm => ih m hm (Nat.lt_trans hm hj)
      rw [mapShellToCecLit_sound hShA hPiOk σ j ih' shell.nodes[j].1 hA hMa,
          mapShellToCecLit_sound hShA hPiOk σ j ih' shell.nodes[j].2 hB hMb]
      exact (gateMatch_sound rfl hProbWf ρCec hGm).symm
  obtain ⟨hOBnd, hOMap, q, hQ, hMs⟩ := hOuts o ho
  refine ⟨q, hQ, ?_⟩
  rw [mapShellToCecLit_sound hShA hPiOk σ shell.nodes.size hNodes (shellOuts.getD o 0) hOBnd hOMap,
      hMs]

private theorem mapLaneToBvpLit_sound {bvpBs : List UInt8}
    {lanes : Aig} {nPi nVars nCore : Nat}
    {varToPi piToBvp laneMap : Array UInt32}
    (hLA : lanes.A = nPi)
    (hPiOk : BvpPiMapOk bvpBs nPi nVars nCore varToPi piToBvp)
    (ρ : Nat → Bool) (bound : Nat)
    (hNodes : ∀ i < bound,
      laneMap.getD i mulCutLinkUnmapped ≠ mulCutLinkUnmapped →
      lanes.evalNode ρ (nPi + 1 + i) =
        bvpCoreEval bvpBs (10 + 2 * nVars) (fun k => ρ (varToPi.getD k 0).toNat)
          (laneMap.getD i mulCutLinkUnmapped).toNat)
    (lit : UInt32) (hbnd : (lit >>> 1).toNat < nPi + 1 + bound)
    (hMapped : mapLaneToBvpLit nPi piToBvp laneMap lit ≠ mulCutLinkUnmapped) :
    let iv : Nat → Bool := fun k => ρ (varToPi.getD k 0).toNat
    lanes.evalLit ρ lit =
      bvpCoreEval bvpBs (10 + 2 * nVars) iv (mapLaneToBvpLit nPi piToBvp laneMap lit).toNat := by
  intro iv
  let nodesOff := 10 + 2 * nVars
  unfold mapLaneToBvpLit at hMapped ⊢
  dsimp only at hMapped ⊢
  have hInvLe : (lit &&& 1).toNat ≤ 1 := by
    rw [u32_and1_toNat_link]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  by_cases hv0 : (lit >>> 1).toNat = 0
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    unfold Aig.evalLit; rw [hv0, Aig.evalNode_zero]
    rcases u32_and1_cases lit with h | h
    · rw [h, show (0 : UInt32).toNat = 0 from rfl, bvpCoreEval_zero]; rfl
    · rw [h, show (1 : UInt32).toNat = 1 from rfl, bvpCoreEval_one]; rfl
  · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hMapped ⊢
    have hvPos : 1 ≤ (lit >>> 1).toNat := Nat.pos_of_ne_zero hv0
    by_cases hvPi : (lit >>> 1).toNat ≤ nPi
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let nd := piToBvp.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped
      have hNe : nd ≠ mulCutLinkUnmapped := fun h => by
        simp only [show piToBvp.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h, beq_self_eq_true, ↓reduceIte] at hMapped
        exact hMapped rfl
      simp only [show (piToBvp.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      have ⟨hEven, hGe2, _, hOp, hKLt, hVarEq⟩ := hPiOk.2.2.2 ((lit >>> 1).toNat - 1)
        (Nat.lt_of_lt_of_le (Nat.sub_lt hvPos (by decide)) hvPi) hNe
      rw [UInt32.toNat_xor, bvpCoreEval_xor_bit bvpBs nodesOff iv nd.toNat (lit &&& 1).toNat hInvLe]
      let m := nd.toNat / 2
      have hNdM : nd.toNat = 2 * m := by
        have hdm := (Nat.div_add_mod nd.toNat 2).symm; rwa [hEven, Nat.add_zero] at hdm
      have hm1 : 1 ≤ m := Nat.div_pos hGe2 (by decide)
      have hEvNd : bvpCoreEval bvpBs nodesOff iv nd.toNat = ρ (lit >>> 1).toNat := by
        rw [hNdM, bvpCoreEval_even_var bvpBs nodesOff iv hm1 (by rw [← hNdM]; exact hOp) rfl]
        rw [← hNdM]; dsimp only [iv, nodesOff, nd]; rw [hVarEq, Nat.sub_add_cancel hvPos]
      rw [hEvNd]; unfold Aig.evalLit
      rw [Aig.evalNode_atom lanes ρ hvPos (hLA.symm ▸ hvPi), u32_and1_nat_eq]
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let nd := laneMap.getD ((lit >>> 1).toNat - nPi - 1) mulCutLinkUnmapped
      have hNe : nd ≠ mulCutLinkUnmapped := fun h => by
        simp only [show laneMap.getD ((lit >>> 1).toNat - nPi - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h, beq_self_eq_true, ↓reduceIte] at hMapped
        exact hMapped rfl
      simp only [show (laneMap.getD ((lit >>> 1).toNat - nPi - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      rw [UInt32.toNat_xor, bvpCoreEval_xor_bit bvpBs nodesOff iv nd.toNat (lit &&& 1).toNat hInvLe]
      obtain ⟨hj, hEq⟩ := ls_sub_sub_lt hvPi hbnd
      have hNd := hNodes ((lit >>> 1).toNat - nPi - 1) hj hNe
      rw [hEq] at hNd; rw [← hNd]; unfold Aig.evalLit; rw [u32_and1_nat_eq]

private theorem laneSide_evalLit_eq {bvpBs : List UInt8} {sliceLen : Nat}
    (hBvpVal : bvpLaneValidBs bvpBs sliceLen)
    {lanes : Aig} {laneOuts : Array UInt32} {nPi lo side : Nat}
    {varToPi piToBvp laneMap : Array UInt32}
    (hLanesWf : lanes.Wf)
    (hPiOk : BvpPiMapOk bvpBs nPi (word32At bvpBs 2).toNat
      ((word32At bvpBs 3).toNat - (2 * (sliceLen - 1) + 2)) varToPi piToBvp)
    (hSide : LaneSideOk bvpBs lanes laneOuts nPi (word32At bvpBs 2).toNat
      ((word32At bvpBs 3).toNat - (2 * (sliceLen - 1) + 2)) lo sliceLen side piToBvp laneMap)
    (ρ : Nat → Bool) {j : Nat} (hj : j < sliceLen) :
    let nVars := (word32At bvpBs 2).toNat
    let nCore := (word32At bvpBs 3).toNat - (2 * (sliceLen - 1) + 2)
    let iv : Nat → Bool := fun k => ρ (varToPi.getD k 0).toNat
    lanes.evalLit ρ (laneOuts.getD (lo + j) 0) =
      bvpCoreEval bvpBs (10 + 2 * nVars) iv
        (bvpOutNode bvpBs (10 + 2 * nVars) nCore sliceLen side j) := by
  let nVars := (word32At bvpBs 2).toNat
  let nCore := (word32At bvpBs 3).toNat - (2 * (sliceLen - 1) + 2)
  let iv : Nat → Bool := fun k => ρ (varToPi.getD k 0).toNat
  rcases hSide with ⟨hLA, _, _, hGates, hOuts⟩
  have hNodes : ∀ i < lanes.nodes.size,
      laneMap.getD i mulCutLinkUnmapped ≠ mulCutLinkUnmapped →
      lanes.evalNode ρ (nPi + 1 + i) =
        bvpCoreEval bvpBs (10 + 2 * nVars) iv (laneMap.getD i mulCutLinkUnmapped).toNat := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi hNe
      have h := hGates i hi hNe
      have hG : lanes.nodes.getD i (0, 0) = lanes.nodes[i] := by simp [Array.getD, hi]
      rw [hG] at h
      rcases h with ⟨_, hA, hB, hMa, hMb, hGm⟩
      have hEvG := Aig.evalNode_gate hLanesWf ρ hi
      rw [hLA] at hEvG
      rw [hEvG]
      let ih' := fun m hm hMNe => ih m hm (Nat.lt_trans hm hi) hMNe
      rw [mapLaneToBvpLit_sound hLA hPiOk ρ i ih' lanes.nodes[i].1 hA hMa,
          mapLaneToBvpLit_sound hLA hPiOk ρ i ih' lanes.nodes[i].2 hB hMb]
      exact (bvpGateMatch_sound hBvpVal iv hGm).symm
  obtain ⟨hOBnd, hOMap, hEqOut⟩ := hOuts j hj
  rw [mapLaneToBvpLit_sound hLA hPiOk ρ lanes.nodes.size hNodes
        (laneOuts.getD (lo + j) 0) hOBnd hOMap, hEqOut]

/-- **Top-Level `MulCutNative` v2 Compositional Soundness (`miterEquiv_mul1Sub_of_mulCutLinkOk`,
`<= std3`):**
Composes Gold & Impl cut-substitution (`checkAigCutSubst`), native linkage (`MulCutLinkOk`),
`CEC2` shell equivalence (`hShellEquiv`), and `BVP1` lane UNSAT packs (`hBvpUnsat`) directly
into `∀ mul1Prob, parseCecProb mul1SubBs = some mul1Prob → MiterEquiv mul1Prob.toMiter` with
**ZERO unproved `MulStage1` hypotheses** (`hMulDims`, `hMul1Link`, `hMul1Shell`, `hMul1Lanes`
all closed!). -/
theorem miterEquiv_mul1Sub_of_mulCutLinkOk
    {mul1SubBs mul1ShellBs goldCutBs implCutBs linkWitBs : List UInt8}
    {bvpLanes : List (List UInt8)}
    (hBufLens : mul1SubBs.length < 2 ^ 32 ∧ mul1ShellBs.length < 2 ^ 32 ∧
      goldCutBs.length < 2 ^ 32 ∧ implCutBs.length < 2 ^ 32 ∧
      ∀ b ∈ bvpLanes, b.length < 2 ^ 32)
    (hGoldCut : ∃ pG, parseMulCutProblem goldCutBs = some pG ∧ checkAigCutSubst pG = true)
    (hImplCut : ∃ pI, parseMulCutProblem implCutBs = some pI ∧ checkAigCutSubst pI = true)
    (hLink : MulCutLinkOk
      (packFramedBytes [mul1SubBs, mul1ShellBs, goldCutBs, implCutBs])
      (packFramedBytes bvpLanes) linkWitBs)
    (hShellEquiv : ∀ shellProb, parseCecProb mul1ShellBs = some shellProb →
      MiterEquiv shellProb.toMiter)
    (hBvpUnsat : ∀ b ∈ bvpLanes, ∀ prog : BVProgInit.BVLogicalExpr,
      BVProgInit.parse b = some prog → prog.Unsat) :
    ∀ mul1Prob, parseCecProb mul1SubBs = some mul1Prob → MiterEquiv mul1Prob.toMiter := by
  rcases hBufLens with ⟨hSubL, hShL, hGL, hIL, hBvpL⟩
  rcases hLink with ⟨subBs, shellBs, goldBs, implBs, bvpList, pG, pI,
    shellPiToCec, cecPiToShell, shellGToCec, shellIToCec, slices, cutToLane,
    hUnp0, hUnp1, hSubVal, hShVal, hPG, hPI,
    hPiEq, hCutEq, hOutEq, hCutPos, hOutPos, hSubA, hSubOLen, hShOLen,
    hTgtG, hTgtI, hTgtOGSz, hTgtOISz, hSubOuts,
    hShPiOk, hShSideG, hShSideI,
    hBvpPos, _, hSlicesLen, hCut2Len, hCutCov, hLaneRecs, _⟩
  -- 1. Recover exact buffer identities from framed uniqueness
  have hItems0 := unpackFramedBytes_pack_unique [mul1SubBs, mul1ShellBs, goldCutBs, implCutBs] 4
    [subBs, shellBs, goldBs, implBs]
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> assumption)
    hUnp0
  simp only [List.cons.injEq, and_true] at hItems0
  rcases hItems0 with ⟨hE1, hE2, hE3, hE4⟩
  subst hE1 hE2 hE3 hE4
  have hItems1 := unpackFramedBytes_pack_unique bvpLanes bvpList.length bvpList hBvpL hUnp1
  subst hItems1
  -- 2. Match `pG` and `pI` with `hGoldCut` and `hImplCut`
  obtain ⟨pG', hPG', hChkG⟩ := hGoldCut
  have hEqG : pG = pG' := Option.some.inj (hPG.symm.trans hPG')
  subst hEqG
  obtain ⟨pI', hPI', hChkI⟩ := hImplCut
  have hEqI : pI = pI' := Option.some.inj (hPI.symm.trans hPI')
  subst hEqI
  -- 3. Discharge `hMul1Shell` from `hShellEquiv`
  have hShellParse := parseCecProb_of_cec2ValidBs hShVal
  have hShellMiter := hShellEquiv (cecProbOfValidBs shellBs) hShellParse
  have hShellProbWf : (cecProbOfValidBs shellBs).orig.Wf := by
    intro g hg
    have hG : (cecProbOfValidBs shellBs).orig.nodes[g] =
        (word32At shellBs (5 + 2 * g), word32At shellBs (5 + 2 * g + 1)) := by
      simp [cecProbOfValidBs, readAndPairs]
    rw [hG]
    exact hShVal.2.2.2.2.2.2.2.2.1 g (by simpa [cecProbOfValidBs, readAndPairs] using hg)
  have hMul1Shell : ∀ (σ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.shell.evalLit σ (pG.shellOuts.getD o 0) = pI.shell.evalLit σ (pI.shellOuts.getD o 0) := by
    intro σ o ho
    obtain ⟨qG, hQG, hEvG⟩ := shellSide_evalLit_eq hShellProbWf hShPiOk hShSideG σ ho
    obtain ⟨qI, hQI, hEvI⟩ := shellSide_evalLit_eq hShellProbWf hShPiOk hShSideI σ ho
    have hqEq : qG = qI := Option.some.inj (hQG.symm.trans hQI)
    subst hqEq
    have hMem : qG ∈ (cecProbOfValidBs shellBs).outs := List.mem_of_getElem? hQG
    rw [hEvG, hEvI]
    exact hShellMiter _ qG hMem
  -- 4. Discharge `hMul1Lanes` from `hBvpUnsat`
  have hLanesWfG : pG.lanes.Wf := (checkAigCutSubst_sound pG hChkG).2.1
  have hLanesWfI : pI.lanes.Wf := (checkAigCutSubst_sound pI hChkI).2.1
  have hMul1Lanes : ∀ (ρ : Nat → Bool) (c : Nat), c < pG.nCut →
      pG.lanes.evalLit ρ (pG.laneOuts.getD c 0) = pI.lanes.evalLit ρ (pI.laneOuts.getD c 0) := by
    intro ρ c hc
    obtain ⟨sl, hSl, hLo, hHi⟩ := hCutCov c hc
    let m := (cutToLane.getD c 0).toNat
    have hmLt : m < bvpList.length := by
      rw [← hSlicesLen]
      exact (List.getElem?_eq_some_iff.mp hSl).1
    obtain ⟨bvpBs, lo, sliceLen, varToPi, piToBvp, laneGToBvp, laneIToBvp,
      hBvpGet, hSl2, hBvpVal, hBvpPiOk, hLG, hLI⟩ := hLaneRecs m hmLt
    have hSlEq : sl = (lo, sliceLen) := Option.some.inj (hSl.symm.trans hSl2)
    subst hSlEq
    have hBvpMem : bvpBs ∈ bvpList := List.mem_of_getElem? hBvpGet
    have hBvpU := hBvpUnsat bvpBs hBvpMem
    have hj : c - lo < sliceLen := Nat.sub_lt_left_of_lt_add hLo hHi
    have hCG : lo + (c - lo) = c := Nat.add_sub_cancel' hLo
    have hEvG := laneSide_evalLit_eq hBvpVal hLanesWfG hBvpPiOk hLG ρ hj
    have hEvI := laneSide_evalLit_eq hBvpVal hLanesWfI hBvpPiOk hLI ρ hj
    rw [hCG] at hEvG hEvI
    rw [hEvG, hEvI]
    exact bvpLane_unsat_outs_eq hBvpVal hBvpU (fun k => ρ (varToPi.getD k 0).toNat) (c - lo) hj
  -- 5. Combine via `miterEquiv_of_cutSubst_lanes_shell` and discharge `mul1Prob`!
  have hTgtEq := miterEquiv_of_cutSubst_lanes_shell pG pI hPiEq hCutEq hOutEq
    hChkG hChkI hMul1Lanes hMul1Shell
  intro mul1Prob hSubParse
  have hSubEq : mul1Prob = cecProbOfValidBs subBs :=
    Option.some.inj (hSubParse.symm.trans (parseCecProb_of_cec2ValidBs hSubVal))
  subst hSubEq
  intro ρ q hq
  obtain ⟨o, ho, hGet⟩ := List.getElem_of_mem hq
  dsimp only [CecProb.toMiter] at ho hGet
  have hoOut : o < pG.nOut := by rw [← hSubOLen]; exact ho
  have hGet? : (cecProbOfValidBs subBs).outs[o]? = some q := by
    rw [List.getElem?_eq_getElem ho, hGet]
  have hQEq := Option.some.inj (hGet?.symm.trans (hSubOuts o hoOut))
  subst hQEq
  dsimp only [CecProb.toMiter]
  have hEq := hTgtEq ρ o hoOut
  rw [hTgtG, hTgtI] at hEq
  exact hEq

end LeanQbe.T.Examples.Cec.MulCutNative

end
