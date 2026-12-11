/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.Spec
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit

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
  unfold word32At word32AtBv u32ToBytesLE
  simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  apply congrArg UInt32.ofBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    UInt8.toNat_ofNat', hk, decide_true, Bool.true_and,
    show (256 : Nat) = 2 ^ 8 from rfl, show (65536 : Nat) = 2 ^ 16 from rfl,
    show (16777216 : Nat) = 2 ^ 24 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  have hTb : ∀ j, w.toNat.testBit j = w.toBitVec.getLsbD j := fun _ => rfl
  by_cases h8 : k < 8
  · simp [h8, show k < 16 by omega, show k < 24 by omega, hTb]
  · by_cases h16 : k < 16
    · simp [h8, h16, show 8 ≤ k by omega, show k - 8 < 8 by omega,
        show k - 8 < 32 by omega, show k < 24 by omega, hTb]
    · by_cases h24 : k < 24
      · simp [h8, h16, h24, show 8 ≤ k by omega, show 16 ≤ k by omega,
          show ¬ (k - 8 < 8) by omega, show k - 16 < 8 by omega,
          show k - 16 < 32 by omega, hTb]
      · simp [h8, h16, h24, show 8 ≤ k by omega, show 16 ≤ k by omega, show 24 ≤ k by omega,
          show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega,
          show k - 24 < 8 by omega, show k - 24 < 32 by omega, hTb]

theorem word32At_drop_mul4 (bs : List UInt8) (k i : Nat) :
    word32At (bs.drop (4 * k)) i = word32At bs (k + i) := by
  unfold word32At word32AtBv
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 4 * k + 4 * i = 4 * (k + i) by omega,
    show 4 * k + (4 * i + 1) = 4 * (k + i) + 1 by omega,
    show 4 * k + (4 * i + 2) = 4 * (k + i) + 2 by omega,
    show 4 * k + (4 * i + 3) = 4 * (k + i) + 3 by omega]

theorem word32At_take_of_lt (bs : List UInt8) (n i : Nat) (h : 4 * i + 4 ≤ n) :
    word32At (bs.take n) i = word32At bs i := by
  unfold word32At word32AtBv
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 4 * i < n),
    List.getElem?_take_of_lt (by omega : 4 * i + 1 < n),
    List.getElem?_take_of_lt (by omega : 4 * i + 2 < n),
    List.getElem?_take_of_lt (by omega : 4 * i + 3 < n)]

theorem unpackFramedBytesAux_shift :
    ∀ (k : Nat) (bs : List UInt8) (d pos : Nat) (out : List (List UInt8)) (fin : Nat),
      d % 4 = 0 → d ≤ bs.length →
      (unpackFramedBytesAux k (bs.drop d) pos = some (out, fin) ↔
        unpackFramedBytesAux k bs (d + pos) = some (out, d + fin))
  | 0, _, _, _, _, _ => by
    intro _ _; simp [unpackFramedBytesAux]
  | k + 1, bs, d, pos, out, fin => by
    intro hd4 hdle
    unfold unpackFramedBytesAux
    have hLen : (bs.drop d).length = bs.length - d := List.length_drop
    have hEq1 : (pos + 4 ≤ (bs.drop d).length ∧ pos % 4 = 0) ↔
        (d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0) := by omega
    by_cases hc1 : pos + 4 ≤ (bs.drop d).length ∧ pos % 4 = 0
    · have hc1' : d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0 := hEq1.mp hc1
      have hW : word32At (bs.drop d) (pos / 4) = word32At bs ((d + pos) / 4) := by
        have h1 : bs.drop d = bs.drop (4 * (d / 4)) := by congr 1; omega
        rw [h1, word32At_drop_mul4]; congr 1; omega
      have hLhs : (if pos + 4 ≤ (bs.drop d).length ∧ pos % 4 = 0 then
          let len := (word32At (bs.drop d) (pos / 4)).toNat
          if len % 4 = 0 ∧ pos + 4 + len ≤ (bs.drop d).length then
            let item := ((bs.drop d).drop (pos + 4)).take len
            match unpackFramedBytesAux k (bs.drop d) (pos + 4 + len) with
            | some (rest, finPos) => some (item :: rest, finPos)
            | none => none
          else none
        else none) = (
          let len := (word32At (bs.drop d) (pos / 4)).toNat
          if len % 4 = 0 ∧ pos + 4 + len ≤ (bs.drop d).length then
            let item := ((bs.drop d).drop (pos + 4)).take len
            match unpackFramedBytesAux k (bs.drop d) (pos + 4 + len) with
            | some (rest, finPos) => some (item :: rest, finPos)
            | none => none
          else none) := by split <;> first | rfl | contradiction
      have hRhs : (if d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0 then
          let len := (word32At bs ((d + pos) / 4)).toNat
          if len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length then
            let item := (bs.drop (d + pos + 4)).take len
            match unpackFramedBytesAux k bs (d + pos + 4 + len) with
            | some (rest, finPos) => some (item :: rest, finPos)
            | none => none
          else none
        else none) = (
          let len := (word32At bs ((d + pos) / 4)).toNat
          if len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length then
            let item := (bs.drop (d + pos + 4)).take len
            match unpackFramedBytesAux k bs (d + pos + 4 + len) with
            | some (rest, finPos) => some (item :: rest, finPos)
            | none => none
          else none) := by split <;> first | rfl | contradiction
      rw [hLhs, hRhs]
      dsimp only
      rw [hW]
      let len := (word32At bs ((d + pos) / 4)).toNat
      have hEq2 : (len % 4 = 0 ∧ pos + 4 + len ≤ (bs.drop d).length) ↔
          (len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length) := by omega
      by_cases hc2 : len % 4 = 0 ∧ pos + 4 + len ≤ (bs.drop d).length
      · have hc2' : len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length := hEq2.mp hc2
        dsimp only [len] at hc2 hc2'
        have hIfL2 : ∀ {α : Type} (a b : α),
            (if (word32At bs ((d + pos) / 4)).toNat % 4 = 0 ∧
                pos + 4 + (word32At bs ((d + pos) / 4)).toNat ≤ (bs.drop d).length
             then a else b) = a := fun a b => by split <;> first | rfl | contradiction
        have hIfR2 : ∀ {α : Type} (a b : α),
            (if (word32At bs ((d + pos) / 4)).toNat % 4 = 0 ∧
                d + pos + 4 + (word32At bs ((d + pos) / 4)).toNat ≤ bs.length
             then a else b) = a := fun a b => by split <;> first | rfl | contradiction
        rw [hIfL2, hIfR2]
        rw [List.drop_drop]
        have hAdd : d + (pos + 4 + len) = d + pos + 4 + len := by omega
        have hDrop : d + (pos + 4) = d + pos + 4 := by omega
        rw [hDrop]
        cases hRec : unpackFramedBytesAux k (bs.drop d) (pos + 4 + len) with
        | none =>
          have hRec' : unpackFramedBytesAux k bs (d + pos + 4 + len) = none := by
            cases h2 : unpackFramedBytesAux k bs (d + pos + 4 + len) with
            | none => rfl
            | some p =>
              have hge : d + (pos + 4 + len) ≤ p.2 := by
                have aux : ∀ (m : Nat) (xs : List UInt8) (q : Nat) (os : List (List UInt8))
                    (f : Nat), unpackFramedBytesAux m xs q = some (os, f) → q ≤ f := by
                  intro m; induction m with
                  | zero => intro _ _ _ _ h; simp [unpackFramedBytesAux] at h; omega
                  | succ m ihm =>
                    intro xs q os f h; unfold unpackFramedBytesAux at h
                    split at h
                    · dsimp only at h
                      split at h
                      · cases hr : unpackFramedBytesAux m xs
                          (q + 4 + (word32At xs (q / 4)).toNat) with
                        | none => rw [hr] at h; cases h
                        | some p' =>
                          rw [hr] at h; simp at h; have := ihm _ _ _ _ hr; omega
                      · cases h
                    · cases h
                have := aux k bs (d + pos + 4 + len) p.1 p.2 h2; omega
              have h2' : unpackFramedBytesAux k bs (d + (pos + 4 + len)) =
                  some (p.1, d + (p.2 - d)) := by
                rw [hAdd, show d + (p.2 - d) = p.2 by omega]; exact h2
              have := (unpackFramedBytesAux_shift k bs d (pos + 4 + len) p.1 (p.2 - d)
                hd4 hdle).mpr h2'
              rw [hRec] at this; cases this
          rw [hRec']; simp
        | some p =>
          have hRec' :=
            (unpackFramedBytesAux_shift k bs d (pos + 4 + len) p.1 p.2 hd4 hdle).mp hRec
          rw [hAdd] at hRec'
          rw [hRec']
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · have hc2' : ¬ (len % 4 = 0 ∧ d + pos + 4 + len ≤ bs.length) := fun h => hc2 (hEq2.mpr h)
        dsimp only [len] at hc2 hc2'
        have hIfL2 : ∀ {α : Type} (a b : α),
            (if (word32At bs ((d + pos) / 4)).toNat % 4 = 0 ∧
                pos + 4 + (word32At bs ((d + pos) / 4)).toNat ≤ (bs.drop d).length
             then a else b) = b := fun a b => by split <;> first | contradiction | rfl
        have hIfR2 : ∀ {α : Type} (a b : α),
            (if (word32At bs ((d + pos) / 4)).toNat % 4 = 0 ∧
                d + pos + 4 + (word32At bs ((d + pos) / 4)).toNat ≤ bs.length
             then a else b) = b := fun a b => by split <;> first | contradiction | rfl
        rw [hIfL2, hIfR2]; simp
    · have hc1' : ¬ (d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0) := fun h => hc1 (hEq1.mpr h)
      have hIfL1 : ∀ {α : Type} (a b : α),
          (if pos + 4 ≤ (bs.drop d).length ∧ pos % 4 = 0 then a else b) = b :=
        fun a b => by split <;> first | contradiction | rfl
      have hIfR1 : ∀ {α : Type} (a b : α),
          (if d + pos + 4 ≤ bs.length ∧ (d + pos) % 4 = 0 then a else b) = b :=
        fun a b => by split <;> first | contradiction | rfl
      rw [hIfL1, hIfR1]; simp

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
    | succ k =>
      simp [packFramedBytes, unpackFramedBytesAux] at h
  | b :: rest, n, out, hlt, h => by
    have hPack : packFramedBytes (b :: rest) =
        u32ToBytesLE (UInt32.ofNat b.length) ++ (b ++ packFramedBytes rest) := by
      simp [packFramedBytes, List.append_assoc]
    have hUlen : (u32ToBytesLE (UInt32.ofNat b.length)).length = 4 := rfl
    have hbLt : b.length < 2 ^ 32 := hlt b (List.mem_cons_self ..)
    cases n with
    | zero =>
      simp only [unpackFramedBytesAux, Option.some.injEq, Prod.mk.injEq] at h
      rw [hPack, List.length_append, hUlen] at h; omega
    | succ k =>
      rw [hPack] at h
      unfold unpackFramedBytesAux at h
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
          have hD4 : (4 + b.length) % 4 = 0 := by omega
          have hDle : 4 + b.length ≤ (u32ToBytesLE (UInt32.ofNat b.length) ++
              (b ++ packFramedBytes rest)).length := by
            simp only [List.length_append, hUlen]; omega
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
              simp only [List.length_append, hUlen] at hFin; omega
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
  have hb0 := hb (4 * idx) (by omega)
  have hb1 := hb (4 * idx + 1) (by omega)
  have hb2 := hb (4 * idx + 2) (by omega)
  have hb3 := hb (4 * idx + 3) (by omega)
  rw [hb0, hb1, hb2, hb3]
  have hByte : ∀ (x : UInt8), x.toUInt32.toBitVec = BitVec.ofNat 32 x.toNat := by
    intro x
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
    have hx := x.toNat_lt
    exact (Nat.mod_eq_of_lt (by omega)).symm
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hByte]
  rfl

private theorem rd32List_eq_of_bound (bs : List UInt8) :
    ∀ (k off : Nat) (acc : Array UInt32),
      4 * (off + k) ≤ bs.length →
      rd32List bs k (4 * off) acc =
        some (acc ++ readWords bs off k, 4 * (off + k))
  | 0, off, acc, _ => by
    unfold rd32List readWords; simp
  | k + 1, off, acc, h => by
    unfold rd32List
    rw [u32_ofBitVec_word32AtBv bs off (by omega)]
    dsimp only
    rw [show 4 * off + 4 = 4 * (off + 1) by omega]
    rw [rd32List_eq_of_bound bs k (off + 1) (acc.push (word32At bs off)) (by omega)]
    rw [show off + 1 + k = off + (k + 1) by omega]
    congr 1; congr 1
    apply Array.ext
    · simp [readWords]; omega
    · intro i hi1 hi2
      simp only [Array.getElem_append, Array.size_push, readWords] at hi1 hi2 ⊢
      by_cases hlt : i < acc.size
      · simp [hlt, Nat.lt_trans hlt (Nat.lt_succ_self _), Array.getElem_push_lt]
      · by_cases heq : i = acc.size
        · subst heq; simp [Array.getElem_push_eq]
        · have h1 : ¬ (i < acc.size + 1) := by omega
          simp only [hlt, h1, ↓reduceDIte, Array.getElem_ofFn]
          congr 1; omega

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
    unfold parseGates readAndPairs
    have hEq : idx = total := by omega
    simp [hEq]
  | rem + 1, idx, acc, htot, hlen, hwf => by
    unfold parseGates
    have hlt : idx < total := by omega
    simp only [hlt, ↓reduceIte]
    rw [u32_ofBitVec_word32AtBv bs (5 + 2 * idx) (by omega)]
    dsimp only
    rw [show 4 * (5 + 2 * idx) + 4 = 4 * (5 + 2 * idx + 1) by omega]
    rw [u32_ofBitVec_word32AtBv bs (5 + 2 * idx + 1) (by omega)]
    dsimp only
    have ⟨ha, hb⟩ := hwf idx (Nat.le_refl _) hlt
    simp only [ha, hb, decide_true, Bool.and_self, ↓reduceIte]
    rw [show 4 * (5 + 2 * idx + 1) + 4 = 4 * (5 + 2 * (idx + 1)) by omega]
    rw [parseGates_eq_of_valid bs nPi total rem (idx + 1)
      (acc.push (word32At bs (5 + 2 * idx), word32At bs (5 + 2 * idx + 1)))
      (by omega) hlen (fun g h1 h2 => hwf g (by omega) h2)]
    congr 1; congr 1
    apply Array.ext
    · simp [readAndPairs]; omega
    · intro i hi1 hi2
      simp only [Array.getElem_append, Array.size_push, readAndPairs] at hi1 hi2 ⊢
      by_cases h1 : i < acc.size
      · simp [h1, Nat.lt_trans h1 (Nat.lt_succ_self _), Array.getElem_push_lt]
      · by_cases h2 : i = acc.size
        · subst h2; simp [Array.getElem_push_eq]
        · have h3 : ¬ (i < acc.size + 1) := by omega
          simp only [h1, h3, ↓reduceDIte, Array.getElem_ofFn]
          have heq1 : 5 + 2 * (idx + 1) + 2 * (i - (acc.size + 1)) =
              5 + 2 * idx + 2 * (i - acc.size) := by omega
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
  | 0, off, acc, _, _ => by
    simp [parseOutPairs]
  | k + 1, off, acc, hlen, hwf => by
    unfold parseOutPairs
    rw [u32_ofBitVec_word32AtBv bs off (by omega)]
    dsimp only
    rw [show 4 * off + 4 = 4 * (off + 1) by omega]
    rw [u32_ofBitVec_word32AtBv bs (off + 1) (by omega)]
    dsimp only
    have ⟨ha, hb⟩ := hwf 0 (Nat.zero_lt_succ k)
    simp only [Nat.mul_zero, Nat.add_zero] at ha hb
    simp only [ha, hb, decide_true, Bool.and_self, ↓reduceIte]
    rw [show 4 * (off + 1) + 4 = 4 * (off + 2) by omega]
    rw [parseOutPairs_eq_of_valid bs origLen k (off + 2)
      ((word32At bs off, word32At bs (off + 1)) :: acc) (by omega)
      (fun o ho => by
        have := hwf (o + 1) (by omega)
        simpa [show off + 2 + 2 * o = off + 2 * (o + 1) by omega] using this)]
    rw [show off + 2 + 2 * k = off + 2 * (k + 1) by omega]
    refine congrArg (fun xs => some (xs, 4 * (off + 2 * (k + 1)))) ?_
    rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.singleton_append, Function.comp_def, Nat.mul_zero, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro o _
    simp [show off + 2 + 2 * o = off + 2 * (o + 1) by omega]

/-- Any buffer satisfying `cec2ValidBs` parses cleanly via `parseCecProb` to `cecProbOfValidBs`. -/
theorem parseCecProb_of_cec2ValidBs {bs : List UInt8} (h : cec2ValidBs bs) :
    parseCecProb bs = some (cecProbOfValidBs bs) := by
  rcases h with ⟨h20, _, hMag, hVer, hOrigLt, hO1, hOLe, hLen, hGates, hOuts⟩
  unfold parseCecProb cecProbOfValidBs
  rw [show (0 : Nat) = 4 * 0 by rfl, rd32List_eq_of_bound bs 5 0 #[] (by omega)]
  have hHdr : ∀ i < 5, (#[] ++ readWords bs 0 5).getD i 0 = word32At bs i := by
    intro i hi; simp [Array.getD, readWords, hi]
  simp only [hHdr 0 (by decide), hHdr 1 (by decide), hHdr 2 (by decide),
    hHdr 3 (by decide), hHdr 4 (by decide), hMag, hVer, beq_self_eq_true,
    hOrigLt, hO1, hOLe, decide_true, Bool.and_self, ↓reduceIte]
  let nPi := (word32At bs 2).toNat
  let nG := (word32At bs 3).toNat
  let nO := (word32At bs 4).toNat
  rw [show 4 * (0 + 5) = 4 * (5 + 2 * 0) by rfl]
  rw [parseGates_eq_of_valid bs nPi nG nG 0 #[] (by omega) (by omega)
    (fun g _ hg => hGates g hg)]
  dsimp only
  rw [parseOutPairs_eq_of_valid bs (nPi + 1 + nG) nO (5 + 2 * nG) [] (by omega) hOuts]
  dsimp only
  have hFinLen : 4 * (5 + 2 * nG + 2 * nO) = bs.length := by omega
  simp only [hFinLen, beq_self_eq_true, ↓reduceIte, Array.empty_append]
  rfl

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
    have h0 : 2 * (k + 1) + 1 ≠ 0 := by omega
    have h1 : 2 * (k + 1) + 1 ≠ 1 := by omega
    have hmod : (2 * (k + 1) + 1) % 2 = 1 := by omega
    simp only [h0, h1, hmod, ↓reduceDIte, Nat.add_sub_cancel]

private theorem nat_two_mul_xor_one (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega,
        show (1 : Nat) / 2 = 0 by rfl, Nat.zero_testBit, Bool.xor_false]

theorem bvpCoreEval_xor_bit (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool)
    (nd inv : Nat) (hinv : inv ≤ 1) :
    bvpCoreEval bs nodesOff iv (nd ^^^ inv) =
      (bvpCoreEval bs nodesOff iv nd != (inv == 1)) := by
  have hcas : inv = 0 ∨ inv = 1 := by omega
  rcases hcas with rfl | rfl
  · simp
  · have hnd : nd = 2 * (nd / 2) ∨ nd = 2 * (nd / 2) + 1 := by omega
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

theorem bvpCoreEval_even_var (bs : List UInt8) (nodesOff : Nat) (iv : Nat → Bool)
    {m k : Nat} (hm : 1 ≤ m)
    (hop : (word32At bs (nodesOff + 5 * (2 * m))).toNat = BVProgInit.opVar)
    (ha : (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat = k) :
    bvpCoreEval bs nodesOff iv (2 * m) = iv k := by
  conv => lhs; rw [bvpCoreEval]
  have h0 : 2 * m ≠ 0 := by omega
  have h1 : 2 * m ≠ 1 := by omega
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
  have h0 : 2 * m ≠ 0 := by omega
  have h1 : 2 * m ≠ 1 := by omega
  simp [h0, h1, hop, ha, hb, BVProgInit.opAnd, BVProgInit.opVar, halt, hblt]

/-! ### 3a. Self-Contained `BVProgInit` RadixTree + Assignment Bridge (`<= std3`) -/

private def bvpAssignOfBool (iv : Nat → Bool) (n : Nat) : BVProgInit.Assignment :=
  let rec build (lo len : Nat) : BVProgInit.Assignment :=
    match len with
    | 0 => .leaf ⟨BitVec.ofBool (iv lo)⟩
    | 1 => .leaf ⟨BitVec.ofBool (iv lo)⟩
    | m + 2 =>
      let half := (m + 2) / 2
      .branch (lo + half) (build lo half) (build (lo + half) (m + 2 - half))
  build 0 n

private theorem bvpAssignOfBool_build_get (iv : Nat → Bool) :
    ∀ (len lo i : Nat), lo ≤ i → i < lo + len →
      (bvpAssignOfBool.build iv lo len).get i = ⟨BitVec.ofBool (iv i)⟩ := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo i hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      have : i = lo := by omega
      subst this; unfold bvpAssignOfBool.build Lean.RArray.get; rfl
    | m + 2 =>
      by_cases hlt : i < lo + (m + 2) / 2
      · have hble : (lo + (m + 2) / 2).ble i = false := by
          cases h : (lo + (m + 2) / 2).ble i
          · rfl
          · have := Nat.ble_eq.mp h; omega
        have hstep : (bvpAssignOfBool.build iv lo (m + 2)).get i =
            (bvpAssignOfBool.build iv lo ((m + 2) / 2)).get i := by
          conv => lhs; unfold bvpAssignOfBool.build; unfold Lean.RArray.get
          dsimp only; rw [hble]
        rw [hstep]
        exact ih _ (by omega) lo i hlo hlt
      · have hble : (lo + (m + 2) / 2).ble i = true := Nat.ble_eq.mpr (by omega)
        have hstep : (bvpAssignOfBool.build iv lo (m + 2)).get i =
            (bvpAssignOfBool.build iv (lo + (m + 2) / 2) (m + 2 - (m + 2) / 2)).get i := by
          conv => lhs; unfold bvpAssignOfBool.build; unfold Lean.RArray.get
          dsimp only; rw [hble]
        rw [hstep]
        exact ih _ (by omega) (lo + (m + 2) / 2) i (by omega) (by omega)

private theorem bvpAssignOfBool_get (iv : Nat → Bool) {n i : Nat} (hi : i < n) :
    (bvpAssignOfBool iv n).get i = ⟨BitVec.ofBool (iv i)⟩ :=
  bvpAssignOfBool_build_get iv n 0 i (Nat.zero_le _) (by omega)

private theorem rdx_beq_false {a : Nat} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hq : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hq) h

private theorem rdx_getAux_empty {α : Type} :
    ∀ (f idx : Nat), BVProgInit.RadixTree.getAux (α := α) f .empty idx = none
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem rdx_blt0 : Nat.blt 0 2 = true := rfl
private theorem rdx_blt1 : Nat.blt 1 2 = true := rfl
private theorem rdx_blt2 : Nat.blt 2 2 = false := rfl
private theorem rdx_blt3 : Nat.blt 3 2 = false := rfl
private theorem rdx_beq00 : Nat.beq 0 0 = true := rfl
private theorem rdx_beq10 : Nat.beq 1 0 = false := rfl
private theorem rdx_beq22 : Nat.beq 2 2 = true := rfl
private theorem rdx_beq32 : Nat.beq 3 2 = false := rfl

private theorem rdx_getAux_succ_node {α : Type} (f : Nat) (v : Option α)
    (c0 c1 c2 c3 : BVProgInit.RadixTree α) (idx : Nat) :
    BVProgInit.RadixTree.getAux (f + 1) (.node v c0 c1 c2 c3) idx =
      match Nat.beq idx 0 with
      | true => v
      | false =>
        match Nat.blt (idx % 4) 2 with
        | true =>
          match Nat.beq (idx % 4) 0 with
          | true => BVProgInit.RadixTree.getAux f c0 (idx / 4)
          | false => BVProgInit.RadixTree.getAux f c1 (idx / 4)
        | false =>
          match Nat.beq (idx % 4) 2 with
          | true => BVProgInit.RadixTree.getAux f c2 (idx / 4)
          | false => BVProgInit.RadixTree.getAux f c3 (idx / 4) := rfl

private theorem rdx_insertAux_succ_empty {α : Type} (f : Nat) (idx : Nat) (x : α) :
    BVProgInit.RadixTree.insertAux (f + 1) .empty idx x =
      match Nat.beq idx 0 with
      | true => .node (some x) .empty .empty .empty .empty
      | false =>
        let sub := BVProgInit.RadixTree.insertAux f .empty (idx / 4) x
        match Nat.blt (idx % 4) 2 with
        | true =>
          match Nat.beq (idx % 4) 0 with
          | true => .node none sub .empty .empty .empty
          | false => .node none .empty sub .empty .empty
        | false =>
          match Nat.beq (idx % 4) 2 with
          | true => .node none .empty .empty sub .empty
          | false => .node none .empty .empty .empty sub := rfl

private theorem rdx_insertAux_succ_node {α : Type} (f : Nat) (v : Option α)
    (c0 c1 c2 c3 : BVProgInit.RadixTree α) (idx : Nat) (x : α) :
    BVProgInit.RadixTree.insertAux (f + 1) (.node v c0 c1 c2 c3) idx x =
      match Nat.beq idx 0 with
      | true => .node (some x) c0 c1 c2 c3
      | false =>
        match Nat.blt (idx % 4) 2 with
        | true =>
          match Nat.beq (idx % 4) 0 with
          | true => .node v (BVProgInit.RadixTree.insertAux f c0 (idx / 4) x) c1 c2 c3
          | false => .node v c0 (BVProgInit.RadixTree.insertAux f c1 (idx / 4) x) c2 c3
        | false =>
          match Nat.beq (idx % 4) 2 with
          | true => .node v c0 c1 (BVProgInit.RadixTree.insertAux f c2 (idx / 4) x) c3
          | false => .node v c0 c1 c2 (BVProgInit.RadixTree.insertAux f c3 (idx / 4) x) := rfl

private theorem rdx_getAux_insertAux_same {α : Type} :
    ∀ (f : Nat) (t : BVProgInit.RadixTree α) (idx : Nat) (x : α),
      idx < 4 ^ f →
      BVProgInit.RadixTree.getAux f (BVProgInit.RadixTree.insertAux f t idx x) idx = some x
  | 0, t, idx, _, h => by
    have : idx = 0 := by omega
    subst this; cases t <;> rfl
  | f + 1, t, idx, x, h => by
    by_cases h0 : idx = 0
    · subst h0; cases t <;> rfl
    · have hbeq := rdx_beq_false h0
      have hdiv : idx / 4 < 4 ^ f := by have := Nat.pow_succ 4 f; omega
      have hmod : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
      cases t with
      | empty =>
        rcases hmod with hm | hm | hm | hm <;> (
          rw [rdx_insertAux_succ_empty]
          simp only [hbeq, hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
            rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]
          rw [rdx_getAux_succ_node]
          simp only [hbeq, hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
            rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]
          exact rdx_getAux_insertAux_same f .empty (idx / 4) x hdiv)
      | node v c0 c1 c2 c3 =>
        rcases hmod with hm | hm | hm | hm <;> (
          rw [rdx_insertAux_succ_node]
          simp only [hbeq, hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
            rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]
          rw [rdx_getAux_succ_node]
          simp only [hbeq, hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
            rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32])
        · exact rdx_getAux_insertAux_same f c0 (idx / 4) x hdiv
        · exact rdx_getAux_insertAux_same f c1 (idx / 4) x hdiv
        · exact rdx_getAux_insertAux_same f c2 (idx / 4) x hdiv
        · exact rdx_getAux_insertAux_same f c3 (idx / 4) x hdiv

private theorem rdx_getAux_insertAux_ne {α : Type} :
    ∀ (f : Nat) (t : BVProgInit.RadixTree α) (i j : Nat) (x : α),
      i < 4 ^ f → j < 4 ^ f → i ≠ j →
      BVProgInit.RadixTree.getAux f (BVProgInit.RadixTree.insertAux f t i x) j =
        BVProgInit.RadixTree.getAux f t j
  | 0, _, i, j, _, hi, hj, hne => by omega
  | f + 1, t, i, j, x, hi, hj, hne => by
    have hp := Nat.pow_succ 4 f
    by_cases hi0 : i = 0
    · subst hi0
      have hbj := rdx_beq_false (fun h => hne h.symm)
      cases t with
      | empty =>
        rw [rdx_insertAux_succ_empty, rdx_beq00, rdx_getAux_succ_node, rdx_getAux_empty]
        simp only [hbj]
        rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
          hm | hm | hm | hm <;>
          simp only [hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
            rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32, rdx_getAux_empty]
      | node v c0 c1 c2 c3 =>
        rw [rdx_insertAux_succ_node, rdx_beq00]
        dsimp only
        rw [rdx_getAux_succ_node, rdx_getAux_succ_node]
        simp only [hbj]
    · have hbi := rdx_beq_false hi0
      by_cases hj0 : j = 0
      · subst hj0
        cases t with
        | empty =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hm | hm | hm | hm <;> (
            rw [rdx_insertAux_succ_empty]
            simp only [hbi, hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
              rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]; rfl)
        | node v c0 c1 c2 c3 =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hm | hm | hm | hm <;> (
            rw [rdx_insertAux_succ_node]
            simp only [hbi, hm, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
              rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]; rfl)
      · have hbj := rdx_beq_false hj0
        have hi4 : i / 4 < 4 ^ f := by omega
        have hj4 : j / 4 < 4 ^ f := by omega
        cases t with
        | empty =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hmi | hmi | hmi | hmi <;>
          rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
            hmj | hmj | hmj | hmj <;> (
            rw [rdx_insertAux_succ_empty]
            simp only [hbi, hmi, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
              rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]
            rw [rdx_getAux_succ_node]
            simp only [hbj, hmj, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
              rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32, rdx_getAux_empty]) <;> (
            rw [rdx_getAux_insertAux_ne f .empty (i / 4) (j / 4) x hi4 hj4 (by omega)]
            exact rdx_getAux_empty f (j / 4))
        | node v c0 c1 c2 c3 =>
          rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            hmi | hmi | hmi | hmi <;>
          rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
            hmj | hmj | hmj | hmj <;> (
            rw [rdx_insertAux_succ_node]
            simp only [hbi, hmi, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
              rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32]
            rw [rdx_getAux_succ_node, rdx_getAux_succ_node]
            simp only [hbj, hmj, rdx_blt0, rdx_blt1, rdx_blt2, rdx_blt3,
              rdx_beq00, rdx_beq10, rdx_beq22, rdx_beq32])
          · exact rdx_getAux_insertAux_ne f c0 (i / 4) (j / 4) x hi4 hj4 (by omega)
          · exact rdx_getAux_insertAux_ne f c1 (i / 4) (j / 4) x hi4 hj4 (by omega)
          · exact rdx_getAux_insertAux_ne f c2 (i / 4) (j / 4) x hi4 hj4 (by omega)
          · exact rdx_getAux_insertAux_ne f c3 (i / 4) (j / 4) x hi4 hj4 (by omega)

private theorem rdx_get?_insert_same {α : Type} (t : BVProgInit.RadixTree α)
    {idx : Nat} (h : idx < BVProgInit.u32Bound) (x : α) :
    (t.insert idx x).get? idx = some x :=
  rdx_getAux_insertAux_same 16 t idx x (by unfold BVProgInit.u32Bound at h; omega)

private theorem rdx_get?_insert_ne {α : Type} (t : BVProgInit.RadixTree α)
    {i j : Nat} (hi : i < BVProgInit.u32Bound) (hj : j < BVProgInit.u32Bound)
    (hne : i ≠ j) (x : α) :
    (t.insert i x).get? j = t.get? j :=
  rdx_getAux_insertAux_ne 16 t i j x
    (by unfold BVProgInit.u32Bound at hi; omega)
    (by unfold BVProgInit.u32Bound at hj; omega) hne

private theorem bytesToWordsLE_eq_word32At :
    ∀ (n : Nat) (bs : List UInt8),
      bs.length = 4 * n →
      BVProgInit.bytesToWordsLE bs = some ((List.range n).map fun i => (word32At bs i).toNat)
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, h => by
    have hrest : rest.length = 4 * n := by simp at h; omega
    change (match BVProgInit.bytesToWordsLE rest with
      | some ws => some (BVProgInit.u32OfBytesLE b0 b1 b2 b3 :: ws)
      | none => none) = _
    rw [bytesToWordsLE_eq_word32At n rest hrest]
    rw [Option.some.injEq, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    constructor
    · unfold BVProgInit.u32OfBytesLE word32At word32AtBv
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
        UInt32.toNat_ofBitVec]
      have h0 : b0.toNat < 256 := b0.toNat_lt
      have h1 : b1.toNat < 256 := b1.toNat_lt
      have h2 : b2.toNat < 256 := b2.toNat_lt
      have h3 : b3.toNat < 256 := b3.toNat_lt
      have hNat :
          (BitVec.ofNat 32 b0.toNat ||| (BitVec.ofNat 32 b1.toNat <<< 8) |||
            (BitVec.ofNat 32 b2.toNat <<< 16) ||| (BitVec.ofNat 32 b3.toNat <<< 24)) =
          BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
        have hAddOr : ∀ (k a c : Nat), a < 2 ^ k → a + c * 2 ^ k = a ||| (c <<< k) := by
          intro k
          induction k with
          | zero =>
            intro a c ha
            have : a = 0 := by omega
            subst this; simp
          | succ k ih =>
            intro a c ha
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
            have hmul : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by
              rw [hpow, Nat.mul_left_comm]
            apply Nat.eq_of_testBit_eq
            intro j
            cases j with
            | zero =>
              rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
                  Nat.shiftLeft_eq]
              have hmod : (a + c * 2 ^ (k + 1)) % 2 = a % 2 := by rw [hmul]; omega
              have hmod2 : (c * 2 ^ (k + 1)) % 2 = 0 := by rw [hmul]; omega
              rw [hmod, hmod2]; simp
            | succ j =>
              rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                  Nat.shiftLeft_eq]
              have hdiv1 : (a + c * 2 ^ (k + 1)) / 2 = a / 2 + c * 2 ^ k := by rw [hmul]; omega
              have hdiv2 : (c * 2 ^ (k + 1)) / 2 = c * 2 ^ k := by rw [hmul]; omega
              rw [hdiv1, hdiv2]
              have hih := ih (a / 2) c (by omega)
              rw [Nat.shiftLeft_eq] at hih
              rw [hih, Nat.testBit_or]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b1.toNat <<< 8 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b2.toNat <<< 16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b3.toNat <<< 24 < 2 ^ 32),
          Nat.mod_eq_of_lt
            (by omega : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32)]
        have hOr1 := hAddOr 8 b0.toNat b1.toNat (by omega)
        have hOr2 := hAddOr 16 (b0.toNat + b1.toNat * 2 ^ 8) b2.toNat (by omega)
        have hOr3 := hAddOr 24 (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) b3.toNat (by omega)
        rw [← hOr1, ← hOr2, ← hOr3]; omega
      rw [hNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_def]
      have hSh : word32At (b0 :: b1 :: b2 :: b3 :: rest) (i + 1) = word32At rest i := by
        unfold word32At word32AtBv
        simp [show 4 * (i + 1) = 4 * i + 4 by omega]
      rw [hSh]
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h; omega
  | _ + 1, [_, _], h => by simp at h; omega
  | _ + 1, [_, _, _], h => by simp at h; omega

private theorem list_map_range_slice (f : Nat → Nat) (off len n : Nat) (h : off + len ≤ n) :
    ((List.range n).map f).drop off =
      (List.range len).map (fun i => f (off + i)) ++ ((List.range n).map f).drop (off + len) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_append]
    by_cases hlt : i < len
    · simp [hlt]
    · simp only [hlt, List.length_map, List.length_range, ↓reduceDIte]
      congr 1; omega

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
    have : idx = nVars := by omega
    subst this; exact ⟨acc, rfl, hacc⟩
  | rem + 1, idx, acc, htot, hlen, hbd, hacc, hwf => by
    have hidx : idx < nVars := by omega
    have h1 := list_map_range_slice (fun i => (word32At bs i).toNat) (8 + 2 * idx) 2 tot (by omega)
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, Nat.add_zero, List.cons_append] at h1
    have ⟨hk0, hk1⟩ := hwf idx (Nat.le_refl _) hidx
    have hacc' : ∀ k < idx + 1, (acc.insert idx ⟨idx, 1⟩).get? k = some ⟨k, 1⟩ := fun k hk => by
      by_cases heq : k = idx
      · subst heq; exact rdx_get?_insert_same acc (by omega) _
      · rw [rdx_get?_insert_ne acc (by omega) (by omega) (Ne.symm heq)]; exact hacc k (by omega)
    obtain ⟨vars, hp, hv⟩ := parseVars_valid bs tot nVars rem (idx + 1) (acc.insert idx ⟨idx, 1⟩)
      (by omega) hlen hbd hacc' (fun k h1' h2' => hwf k (by omega) h2')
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
    simp only [Bool.and_self, hk0, hk1, show 8 + 2 * idx + 2 = 8 + 2 * (idx + 1) by omega]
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
                  rw [show m + 1 + n = (m + n) + 1 by omega]
                  rw [parseNodes_succ_cons]
                  rw [hu]; dsimp only; rw [hd]; dsimp only
                  have hI := parseNodes_compose vars cwords m n (idx + 1)
                    (acc.insert idx nd) nd1 rest ys h
                  rw [show idx + 1 + m = idx + (m + 1) by omega] at hI
                  exact hI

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
    have hS0 := list_map_range_slice (fun i => (word32At bs i).toNat) nodesOff 5 tot (by omega)
    have hS1 := list_map_range_slice (fun i => (word32At bs i).toNat) (nodesOff + 5) 5 tot
      (by omega)
    have hD0 : BVProgInit.decodeNode vars cwords .empty BVProgInit.opConst 1 0 0 0 =
        some (.bv 1 (.const (BitVec.ofNat 1 0))) := decodeNode_opConst1 vars cwords .empty hC0
    let nd1 : BVProgInit.BinTree BVProgInit.ProgNode :=
      BVProgInit.RadixTree.insert .empty 0 (.bv 1 (.const (BitVec.ofNat 1 0)))
    have hD1 : BVProgInit.decodeNode vars cwords nd1 BVProgInit.opConst 1 1 0 0 =
        some (.bv 1 (.const (BitVec.ofNat 1 1))) := decodeNode_opConst1 vars cwords nd1 hC1
    let nd2 := nd1.insert 1 (.bv 1 (.const (BitVec.ofNat 1 1)))
    refine ⟨nd2, ?_, ?_⟩
    · rw [hS0]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append, Nat.add_zero]
      rw [parseNodes_succ_cons]
      rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
      simp only [Bool.and_self]
      dsimp only [nodesOff]
      rw [hN0.1, hN0.2.1, hN0.2.2.1, hN0.2.2.2.1, hN0.2.2.2.2, hD0]
      dsimp only
      have hS1' := hS1
      dsimp only [nodesOff] at hS1'
      rw [hS1']
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append, Nat.add_zero,
        show 10 + 2 * nVars + 5 + 1 = 10 + 2 * nVars + 6 by omega,
        show 10 + 2 * nVars + 5 + 2 = 10 + 2 * nVars + 7 by omega,
        show 10 + 2 * nVars + 5 + 3 = 10 + 2 * nVars + 8 by omega,
        show 10 + 2 * nVars + 5 + 4 = 10 + 2 * nVars + 9 by omega,
        show 10 + 2 * nVars + 5 + 5 = 10 + 2 * nVars + 10 by omega]
      rw [parseNodes_succ_cons]
      rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
      simp only [Bool.and_self]
      rw [hN1.1, hN1.2.1, hN1.2.2.1, hN1.2.2.2.1, hN1.2.2.2.2, hD1]
      rfl
    · intro id hid
      rcases (show id = 0 ∨ id = 1 by omega) with rfl | rfl
      · refine ⟨.const (BitVec.ofNat 1 0), ?_, ?_⟩
        · rw [rdx_get?_insert_ne nd1 (by decide) (by decide) (by decide),
              rdx_get?_insert_same .empty (by decide)]
        · rw [bvpCoreEval_zero]; rfl
      · refine ⟨.const (BitVec.ofNat 1 1), ?_, ?_⟩
        · exact rdx_get?_insert_same nd1 (by decide) _
        · rw [bvpCoreEval_one]; rfl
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
      have hM : 2 * m = nCore := by omega
      rw [hM] at hOk ⊢
      exact ⟨acc, rfl, hOk⟩
    | succ rp ih =>
      intro m acc hm hEq hOk
      have hPm := hPairs m hm (by omega)
      dsimp only at hPm
      rcases hPm with ⟨hbw, hc, hOpCase, hNOp, hNBw, hNA, hNB, hNC⟩
      have hEvLt : 2 * m < BVProgInit.u32Bound := by omega
      have hOdLt : 2 * m + 1 < BVProgInit.u32Bound := by omega
      -- Decode even node 2*m
      have hDecEv : ∃ eEv : BVProgInit.BVExpr 1,
          BVProgInit.decodeNode vars cwords acc
            (word32At bs (nodesOff + 5 * (2 * m))).toNat 1
            (word32At bs (nodesOff + 5 * (2 * m) + 2)).toNat
            (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat 0 = some (.bv 1 eEv) ∧
          eEv.eval assign = BitVec.ofBool (bvpCoreEval bs nodesOff iv (2 * m)) := by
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
            cases bvpCoreEval bs nodesOff iv (word32At bs (nodesOff + 5 * (2 * m) + 3)).toNat <;>
            rfl
      obtain ⟨eEv, hDecEvEq, hEvEval⟩ := hDecEv
      let acc1 := acc.insert (2 * m) (.bv 1 eEv)
      have hGetEv : acc1.get? (2 * m) = some (.bv 1 eEv) :=
        rdx_get?_insert_same acc hEvLt _
      have hDecOd : BVProgInit.decodeNode vars cwords acc1 BVProgInit.opNot 1 (2 * m) 0 0 =
          some (.bv 1 (.un .not eEv)) := decodeNode_opNot1 vars cwords acc1 hGetEv
      let acc2 := acc1.insert (2 * m + 1) (.bv 1 (.un .not eEv))
      have hOk2 : CoreNodesOk bs nodesOff iv assign acc2 (2 * (m + 1)) := by
        intro id hid
        by_cases h1 : id = 2 * m + 1
        · subst h1
          refine ⟨.un .not eEv, rdx_get?_insert_same acc1 hOdLt _, ?_⟩
          rw [bvpCoreEval_odd]
          change (~~~ BVProgInit.BVExpr.eval assign eEv) = _
          rw [hEvEval]
          cases bvpCoreEval bs nodesOff iv (2 * m) <;> rfl
        · by_cases h2 : id = 2 * m
          · subst h2
            refine ⟨eEv, ?_, hEvEval⟩
            rw [rdx_get?_insert_ne acc1 hOdLt hEvLt (by omega), hGetEv]
          · obtain ⟨e, hG, hE⟩ := hOk id (by omega)
            refine ⟨e, ?_, hE⟩
            rw [rdx_get?_insert_ne acc1 hOdLt (by omega) (by omega),
                rdx_get?_insert_ne acc hEvLt (by omega) (by omega), hG]
      obtain ⟨ndFin, hRest, hFinOk⟩ := ih (m + 1) acc2 (by omega) (by omega) hOk2
      refine ⟨ndFin, ?_, hFinOk⟩
      have hS0 := list_map_range_slice (fun i => (word32At bs i).toNat)
        (nodesOff + 5 * (2 * m)) 5 tot (by omega)
      have hS1 := list_map_range_slice (fun i => (word32At bs i).toNat)
        (nodesOff + 5 * (2 * m) + 5) 5 tot (by omega)
      rw [show 2 * (rp + 1) = (2 * rp + 1) + 1 by omega]
      rw [hS0]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append, Nat.add_zero]
      rw [parseNodes_succ_cons]
      rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
      simp only [Bool.and_self]
      rw [hbw, hc, hDecEvEq]
      dsimp only
      rw [hS1]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append, Nat.add_zero,
        show nodesOff + 5 * (2 * m) + 5 = nodesOff + 5 * (2 * m + 1) by omega]
      rw [show nodesOff + 5 * (2 * m + 1) + 5 = nodesOff + 5 * (2 * (m + 1)) by omega]
      rw [parseNodes_succ_cons]
      rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
      simp only [Bool.and_self]
      rw [hNOp, hNBw, hNA, hNB, hNC, hDecOd]
      dsimp only
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      exact hRest
  -- Combine step 1 (nodes 0..1) and step 2 (nodes 2..nCore-1)
  obtain ⟨nd2, hP2, hOk2⟩ := h01
  obtain ⟨ndFin, hPRest, hOkFin⟩ := hStep ((nCore - 2) / 2) 1 nd2 (Nat.le_refl 1) (by omega) hOk2
  refine ⟨ndFin, ?_, hOkFin⟩
  rw [show nCore = 2 + 2 * ((nCore - 2) / 2) by omega]
  rw [parseNodes_compose vars cwords 2 (2 * ((nCore - 2) / 2)) 0 .empty nd2 _ _ hP2]
  have hZ : 0 + 2 = 2 * 1 := rfl
  have h10 : nodesOff + 10 = nodesOff + 5 * (2 * 1) := by omega
  have hNCEq : 2 + 2 * ((nCore - 2) / 2) = nCore := by omega
  rw [hZ, h10, hNCEq]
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
    | 0 => omega
    | 1 =>
      obtain ⟨e0, hG0, hE0⟩ := hCore _ hLhs0
      refine ⟨ndInit, e0, rfl, ?_, fun _ _ => rfl, ?_⟩
      · simp [hG0]
      · intro j hj
        have : j = 0 := by omega
        subst this
        rw [hE0]
        simp only [beq_self_eq_true, ↓reduceIte]
        cases bvpCoreEval bs nodesOff iv (word32At bs (nodesOff + 5 * base + 3)).toNat <;> rfl
    | m + 2 =>
      obtain ⟨ndPrev, ePrev, hPPrev, hGetPrev, hPresPrev, hBitsPrev⟩ :=
        go (m + 1) (by omega) (by omega)
      have hStep := hChain (m + 1) (by omega) (by omega)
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
             else base + m - 1) := by
          simpa [Nat.add_sub_cancel] using hB
        rw [hB']
        by_cases hm0 : m = 0
        · subst hm0; simpa using hGetPrev
        · have hne : ¬ (m + 1 = 1) := by omega
          simp only [hne, ↓reduceIte] at hGetPrev ⊢
          simpa [show base + (m + 1) - 2 = base + m - 1 by omega] using hGetPrev
      have hEqW : m + 2 = 1 + (m + 1) := by omega
      let eNew : BVProgInit.BVExpr (m + 2) := .append eBit ePrev hEqW
      have hDec : BVProgInit.decodeNode vars cwords ndPrev BVProgInit.opAppend (m + 2)
          (word32At bs (nodesOff + 5 * (base + m) + 2)).toNat
          (word32At bs (nodesOff + 5 * (base + m) + 3)).toNat 0 = some (.bv (m + 2) eNew) :=
        decodeNode_opAppend vars cwords ndPrev hEqW hGBit' hGAcc
      let ndNew := ndPrev.insert (base + m) (.bv (m + 2) eNew)
      refine ⟨ndNew, eNew, ?_, ?_, ?_, ?_⟩
      · have hAdd : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
        rw [hAdd, parseNodes_compose vars cwords (m + 1 - 1) 1 base ndInit ndPrev _ _ hPPrev]
        have hS := list_map_range_slice (fun i => (word32At bs i).toNat)
          (nodesOff + 5 * (base + m)) 5 tot (by omega)
        simp only [show m + 1 - 1 = m by omega] at hS ⊢
        rw [hS]
        simp only [List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append, Nat.add_zero]
        rw [parseNodes_succ_cons]
        rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
        have hOp' : (word32At bs (nodesOff + 5 * (base + m))).toNat = BVProgInit.opAppend := by
          simpa [Nat.add_sub_cancel] using hOp
        have hW' : (word32At bs (nodesOff + 5 * (base + m) + 1)).toNat = m + 2 := by
          simpa [Nat.add_sub_cancel] using hW
        have hC' : (word32At bs (nodesOff + 5 * (base + m) + 4)).toNat = 0 := by
          simpa [Nat.add_sub_cancel] using hC
        simp only [Bool.and_self, hOp', hW', hC', hDec,
          show nodesOff + 5 * (base + m) + 5 = nodesOff + 5 * (base + (m + 1)) by omega]
        rfl
      · simp only [show ¬ (m + 2 = 1) by omega, ↓reduceDIte,
          show base + (m + 2) - 2 = base + m by omega]
        exact rdx_get?_insert_same ndPrev (by omega) _
      · intro x hx
        rw [rdx_get?_insert_ne ndPrev (by omega) (by omega) (by omega)]
        exact hPresPrev x hx
      · intro j hj
        change (hEqW ▸ (BVProgInit.BVExpr.eval assign eBit ++ BVProgInit.BVExpr.eval assign ePrev) :
          BitVec (m + 2)).getLsbD j = _
        rw [bv_cast_getLsbD, BitVec.getLsbD_append]
        by_cases hlt : j < m + 1
        · simp only [hlt, ↓reduceIte]; exact hBitsPrev j hlt
        · have hjEq : j = m + 1 := by omega
          subst hjEq
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hEBit]
          have hNe0 : (m + 1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [hNe0, Bool.false_eq_true, ↓reduceIte,
            show base + (m + 1) - 1 = base + m by omega]
          cases bvpCoreEval bs nodesOff iv (word32At bs (nodesOff + 5 * (base + m) + 2)).toNat <;>
          rfl
  obtain ⟨ndFin, eFin, hP, hG, hPres, hBits⟩ := go sliceLen (by omega) (Nat.le_refl _)
  have hNe1 : ¬ (sliceLen = 1) := by omega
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
  -- 1. Convert `bs` to words and parse header + vars + cwords
  have hBytes := bytesToWordsLE_eq_word32At tot bs hLen
  have hHdrSlice := list_map_range_slice (fun i => (word32At bs i).toNat) 0 8 tot (by omega)
  obtain ⟨vars, hPVars, hVarsGet⟩ := parseVars_valid bs tot nVars nVars 0 .empty
    (by omega) (by omega) (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun k _ hk => hVars k hk)
  have hCwSlice := list_map_range_slice (fun i => (word32At bs i).toNat)
    (8 + 2 * nVars) 2 tot (by omega)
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
    rw [isU32_word32At, isU32_word32At]
    dsimp only
    rw [hCw0, hCw1, show 8 + 2 * nVars + 2 = nodesOff by omega]
  have hC0 : cwords.get? 0 = some 0 := by
    rw [rdx_get?_insert_ne _ (by decide) (by decide) (by decide),
        rdx_get?_insert_same .empty (by decide)]
  have hC1 : cwords.get? 1 = some 1 := rdx_get?_insert_same _ (by decide) _
  -- 2. Parse core nodes `0 .. nCore - 1`
  obtain ⟨ndCore, hPCore, hCoreOk⟩ := parseNodes_core_valid bs tot nVars nCore iv vars cwords
    hVarsGet hC0 hC1 (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega)
    (by omega) hEven (by omega)
    ⟨hN00, hN01, hN02, hN03, hN04⟩ ⟨hN10, hN11, hN12, hN13, hN14⟩ hPairs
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
      have hNC : nNodes - 2 = nCore := by omega
      obtain ⟨eL, hGL, hEL⟩ := hCoreOk _ hEa
      obtain ⟨eR, hGR, hER⟩ := hCoreOk _ hEb
      have hDecEq : BVProgInit.decodeNode vars cwords ndCore BVProgInit.opEq 1
          (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat
          (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat 0 =
            some (.bool (.literal (.bin eL .eq eR))) :=
        decodeNode_opEq vars cwords ndCore hGL hGR
      let nd1 := ndCore.insert nCore (.bool (.literal (.bin eL .eq eR)))
      have hG1 : nd1.get? (nNodes - 2) = some (.bool (.literal (.bin eL .eq eR))) := by
        rw [hNC]; exact rdx_get?_insert_same ndCore
          (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega) _
      have hDecRt : BVProgInit.decodeNode vars cwords nd1 BVProgInit.opBNot 1 (nNodes - 2) 0 0 =
          some (.bool (.not (.literal (.bin eL .eq eR)))) :=
        decodeNode_opBNot vars cwords nd1 hG1
      let nd2 := nd1.insert (nNodes - 1) (.bool (.not (.literal (.bin eL .eq eR))))
      refine ⟨nd2, eL, eR, ?_, ?_, ?_⟩
      · have hS0 := list_map_range_slice (fun i => (word32At bs i).toNat)
          (nodesOff + 5 * nCore) 5 tot (by omega)
        have hS1 := list_map_range_slice (fun i => (word32At bs i).toNat)
          (nodesOff + 5 * nCore + 5) 5 tot (by omega)
        have hDropEnd : ((List.range tot).map fun i => (word32At bs i).toNat).drop
            (nodesOff + 5 * (nNodes - 1) + 5) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [show tailNodes = 2 by omega, hS0]
        simp only [List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append, Nat.add_zero]
        rw [parseNodes_succ_cons]
        rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
        simp only [Bool.and_self]
        rw [← hNC, hEop, hEw, hEc, hDecEq, hNC]
        dsimp only
        rw [hS1]
        simp only [List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append, Nat.add_zero,
          show nodesOff + 5 * nCore + 5 = nodesOff + 5 * (nNodes - 1) by omega,
          hDropEnd]
        rw [parseNodes_succ_cons]
        rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
        simp only [Bool.and_self]
        rw [hRop, hRw, hRa, hRb, hRc, hDecRt]
        dsimp only
        rw [show nCore + 1 = nNodes - 1 by omega]
        rw [parseNodes_zero]
      · exact rdx_get?_insert_same nd1
          (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega) _
      · intro b hb
        have : b = 0 := by omega
        subst this
        unfold bvpOutNode
        simp only [beq_self_eq_true, ↓reduceIte, ← hNC, Nat.add_zero]
        rw [hEL, hER]
        exact ⟨by cases bvpCoreEval bs nodesOff iv
                    (word32At bs (nodesOff + 5 * (nNodes - 2) + 2)).toNat <;> rfl,
               by cases bvpCoreEval bs nodesOff iv
                    (word32At bs (nodesOff + 5 * (nNodes - 2) + 3)).toNat <;> rfl⟩
    · simp only [h1, ↓reduceIte] at hTail
      rcases hTail with ⟨hLhs0, hRhs0, hCh, hEop, hEw, hEa, hEb, hEc⟩
      have hLen2 : 2 ≤ sliceLen := by omega
      have hChA : ∀ j, 1 ≤ j → j < sliceLen →
          let nid := nCore + (j - 1)
          (word32At bs (nodesOff + 5 * nid)).toNat = BVProgInit.opAppend ∧
          (word32At bs (nodesOff + 5 * nid + 1)).toNat = j + 1 ∧
          (word32At bs (nodesOff + 5 * nid + 2)).toNat < nCore ∧
          (word32At bs (nodesOff + 5 * nid + 3)).toNat =
            (if j = 1 then (word32At bs (nodesOff + 5 * nCore + 3)).toNat else nid - 1) ∧
          (word32At bs (nodesOff + 5 * nid + 4)).toNat = 0 := fun j h1j h2j => by
        have h := hCh j h1j h2j; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      have hChB : ∀ j, 1 ≤ j → j < sliceLen →
          let nid := nCore + (sliceLen - 1) + (j - 1)
          (word32At bs (nodesOff + 5 * nid)).toNat = BVProgInit.opAppend ∧
          (word32At bs (nodesOff + 5 * nid + 1)).toNat = j + 1 ∧
          (word32At bs (nodesOff + 5 * nid + 2)).toNat < nCore ∧
          (word32At bs (nodesOff + 5 * nid + 3)).toNat =
            (if j = 1 then (word32At bs (nodesOff + 5 * (nCore + (sliceLen - 1)) + 3)).toNat
             else nid - 1) ∧
          (word32At bs (nodesOff + 5 * nid + 4)).toNat = 0 := fun j h1j h2j => by
        have h := hCh j h1j h2j; exact h.2.2.2.2.2
      obtain ⟨ndA, eL, hPA, hGA, hPresA, hBitsA⟩ := parseNodes_appendChain bs tot nodesOff nCore
        nCore sliceLen iv vars cwords assign (Nat.le_refl _)
        (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega) (by omega) hLen2 hLhs0 hChA
        ndCore hCoreOk
      have hCoreA : CoreNodesOk bs nodesOff iv assign ndA nCore := fun id hid => by
        obtain ⟨e, hG, hE⟩ := hCoreOk id hid
        exact ⟨e, by rw [hPresA id hid]; exact hG, hE⟩
      obtain ⟨ndB, eR, hPB, hGB, hPresB, hBitsB⟩ := parseNodes_appendChain bs tot nodesOff nCore
        (nCore + (sliceLen - 1)) sliceLen iv vars cwords assign (by omega)
        (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega) (by omega) hLen2 hRhs0 hChB
        ndA hCoreA
      have hGA' : ndB.get? (nCore + sliceLen - 2) = some (.bv sliceLen eL) := by
        rw [hPresB _ (by omega)]; exact hGA
      have hDecEq : BVProgInit.decodeNode vars cwords ndB BVProgInit.opEq 1
          (nCore + sliceLen - 2) (nCore + (sliceLen - 1) + sliceLen - 2) 0 =
            some (.bool (.literal (.bin eL .eq eR))) :=
        decodeNode_opEq vars cwords ndB hGA' hGB
      let ndEq := ndB.insert (nNodes - 2) (.bool (.literal (.bin eL .eq eR)))
      have hGEq : ndEq.get? (nNodes - 2) = some (.bool (.literal (.bin eL .eq eR))) :=
        rdx_get?_insert_same ndB (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega) _
      have hDecRt : BVProgInit.decodeNode vars cwords ndEq BVProgInit.opBNot 1 (nNodes - 2) 0 0 =
          some (.bool (.not (.literal (.bin eL .eq eR)))) :=
        decodeNode_opBNot vars cwords ndEq hGEq
      let ndFin := ndEq.insert (nNodes - 1) (.bool (.not (.literal (.bin eL .eq eR))))
      refine ⟨ndFin, eL, eR, ?_, ?_, ?_⟩
      · have hTailSplit : tailNodes = (sliceLen - 1) + ((sliceLen - 1) + 2) := by omega
        rw [hTailSplit, parseNodes_compose vars cwords (sliceLen - 1) _ nCore ndCore ndA _ _ hPA]
        rw [parseNodes_compose vars cwords (sliceLen - 1) 2 (nCore + (sliceLen - 1))
              ndA ndB _ _ hPB]
        have hEqIdx : nCore + (sliceLen - 1) + (sliceLen - 1) = nNodes - 2 := by omega
        rw [hEqIdx]
        have hS0 := list_map_range_slice (fun i => (word32At bs i).toNat)
          (nodesOff + 5 * (nNodes - 2)) 5 tot (by omega)
        have hS1 := list_map_range_slice (fun i => (word32At bs i).toNat)
          (nodesOff + 5 * (nNodes - 1)) 5 tot (by omega)
        have hDropEnd : ((List.range tot).map fun i => (word32At bs i).toNat).drop
            (nodesOff + 5 * (nNodes - 1) + 5) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [hS0]
        simp only [List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append, Nat.add_zero]
        rw [parseNodes_succ_cons]
        rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
        simp only [Bool.and_self]
        rw [hEop, hEw, hEa, hEb, hEc, hDecEq]
        dsimp only
        rw [show nodesOff + 5 * (nNodes - 2) + 5 = nodesOff + 5 * (nNodes - 1) by omega, hS1]
        simp only [List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append, Nat.add_zero,
          hDropEnd]
        rw [parseNodes_succ_cons]
        rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
        simp only [Bool.and_self]
        rw [hRop, hRw, hRa, hRb, hRc, hDecRt]
        dsimp only
        rw [show nNodes - 2 + 1 = nNodes - 1 by omega]
        rfl
      · exact rdx_get?_insert_same ndEq
          (by unfold mulCutMaxCount BVProgInit.u32Bound at *; omega) _
      · intro b hb
        unfold bvpOutNode
        have hNe : (sliceLen == 1) = false := beq_eq_false_iff_ne.mpr h1
        simp only [hNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          show (1 == 0) = false from rfl]
        exact ⟨hBitsA b hb, hBitsB b hb⟩
  obtain ⟨ndFin, eL, eR, hPTail, hGRoot, hBits⟩ := hFinish
  -- 4. Assemble full `BVProgInit.parse bs = some (.not (.literal (.bin eL .eq eR)))`
  have hParse : BVProgInit.parse bs = some (.not (.literal (.bin eL .eq eR))) := by
    unfold BVProgInit.parse
    rw [hBytes]
    dsimp only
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
    have hPosNN : Nat.blt 0 (word32At bs 3).toNat = true := Nat.blt_eq.mpr (by omega)
    have hRtLt : Nat.blt (word32At bs 5).toNat (word32At bs 3).toNat = true :=
      Nat.blt_eq.mpr (by omega)
    have hBeqMag : Nat.beq (word32At bs 0).toNat BVProgInit.bvpMagic = true := by
      rw [hMag]; exact Nat.beq_refl _
    have hBeqVer : Nat.beq (word32At bs 1).toNat BVProgInit.bvpVersion = true := by
      rw [hVer]; exact Nat.beq_refl _
    rw [isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At,
        isU32_word32At, isU32_word32At, isU32_word32At, isU32_word32At]
    simp only [hBeqMag, hBeqVer, hPosNN, hRtLt, Bool.and_self]
    have hPVars' : BVProgInit.parseVars (word32At bs 2).toNat 0 .empty
        (List.drop 8 (List.map (fun i => (word32At bs i).toNat) (List.range tot))) =
        some (vars, List.drop (8 + 2 * nVars)
          (List.map (fun i => (word32At bs i).toNat) (List.range tot))) := hPVars
    rw [hPVars']
    dsimp only
    rw [hNCw, hPCw]
    dsimp only
    have hNNSplit : (word32At bs 3).toNat = nCore + tailNodes := by omega
    rw [hNNSplit]
    rw [parseNodes_compose vars cwords nCore tailNodes 0 .empty ndCore _ _ hPCore]
    rw [Nat.zero_add, hPTail]
    dsimp only
    rw [show (word32At bs 5).toNat = nNodes - 1 by omega, hGRoot]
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
            have hTm : tl.toNat = 2 * m := by omega
            have hm1 : 1 ≤ m := by omega
            have hEvenCore : nCore % 2 = 0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hPair := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1
              (by omega)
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

private theorem evalLit_xor_and1_link (a : Aig) (ρ : Nat → Bool) (base l : UInt32) :
    a.evalLit ρ (base ^^^ (l &&& 1)) = (a.evalLit ρ base != ((l &&& 1) == 1)) := by
  have hMod : (l &&& 1).toNat = 0 ∨ (l &&& 1).toNat = 1 := by
    rw [u32_and1_toNat_link]; omega
  rcases hMod with h0 | h1
  · have hl0 : (l &&& 1) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
    rw [hl0]; simp
  · have hl1 : (l &&& 1) = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
    rw [hl1, Aig.evalLit_xor_one]; simp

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
  unfold mapShellToCecLit at hMapped ⊢
  dsimp only at hMapped ⊢
  by_cases hv0 : (lit >>> 1).toNat = 0
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    unfold Aig.evalLit
    rw [hv0, Aig.evalNode_zero, Aig.evalNode_zero]
  · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hMapped ⊢
    by_cases hvPi : (lit >>> 1).toNat ≤ nShellPi
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let cl := piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped
      have hNe : cl ≠ mulCutLinkUnmapped := by
        intro h; rw [show piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h] at hMapped; simp at hMapped
      simp only [show (piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      have ⟨hEven, hK1, hKLe, hInv⟩ := hPiOk.2.2 ((lit >>> 1).toNat - 1) (by omega) hNe
      rw [evalLit_xor_and1_link]
      have hEvCl : shellProb.orig.evalLit ρCec cl = σ (lit >>> 1).toNat := by
        unfold Aig.evalLit
        have hInv0 : ((cl &&& 1) != 0) = false := by rw [hEven]; rfl
        rw [Aig.evalNode_atom shellProb.orig ρCec hK1 hKLe]
        simp only [hInv0, Bool.xor_false, ρCec, hK1, hKLe, and_self, ↓reduceIte, hInv,
          show (lit >>> 1).toNat - 1 + 1 = (lit >>> 1).toNat by omega]
      rw [hEvCl]
      unfold Aig.evalLit
      rw [Aig.evalNode_atom shell σ (by omega : 1 ≤ (lit >>> 1).toNat)
        (by omega : (lit >>> 1).toNat ≤ shell.A)]
      have hInvEq : ((lit &&& 1) != 0) = ((lit &&& 1) == 1) := by
        have hlt : (lit &&& 1).toNat < 2 := by rw [u32_and1_toNat_link]; omega
        rcases (show (lit &&& 1).toNat = 0 ∨ (lit &&& 1).toNat = 1 by omega) with h0 | h1
        · have hl : (lit &&& 1) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
          rw [hl]; rfl
        · have hl : (lit &&& 1) = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
          rw [hl]; rfl
      rw [hInvEq]
    · simp only [hvPi, ↓reduceIte]
      rw [evalLit_xor_and1_link]
      have hj : (lit >>> 1).toNat - nShellPi - 1 < bound := by omega
      have hNd := hNodes ((lit >>> 1).toNat - nShellPi - 1) hj
      rw [show nShellPi + 1 + ((lit >>> 1).toNat - nShellPi - 1) =
        (lit >>> 1).toNat by omega] at hNd
      rw [← hNd]
      unfold Aig.evalLit
      have hInvEq : ((lit &&& 1) != 0) = ((lit &&& 1) == 1) := by
        have hlt : (lit &&& 1).toNat < 2 := by rw [u32_and1_toNat_link]; omega
        rcases (show (lit &&& 1).toNat = 0 ∨ (lit &&& 1).toNat = 1 by omega) with h0 | h1
        · have hl : (lit &&& 1) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
          rw [hl]; rfl
        · have hl : (lit &&& 1) = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
          rw [hl]; rfl
      rw [hInvEq]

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
  have hInvLe : (lit &&& 1).toNat ≤ 1 := by rw [u32_and1_toNat_link]; omega
  by_cases hv0 : (lit >>> 1).toNat = 0
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    unfold Aig.evalLit
    rw [hv0, Aig.evalNode_zero]
    have hcases : (lit &&& 1) = 0 ∨ (lit &&& 1) = 1 := by
      rcases (show (lit &&& 1).toNat = 0 ∨ (lit &&& 1).toNat = 1 by omega) with h | h
      · exact Or.inl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    rcases hcases with h | h
    · rw [h, show (0 : UInt32).toNat = 0 from rfl, bvpCoreEval_zero]; rfl
    · rw [h, show (1 : UInt32).toNat = 1 from rfl, bvpCoreEval_one]; rfl
  · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hMapped ⊢
    by_cases hvPi : (lit >>> 1).toNat ≤ nPi
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let nd := piToBvp.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped
      have hNe : nd ≠ mulCutLinkUnmapped := by
        intro h; rw [show piToBvp.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h] at hMapped; simp at hMapped
      simp only [show (piToBvp.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      have ⟨hEven, hGe2, _, hOp, hKLt, hVarEq⟩ := hPiOk.2.2.2 ((lit >>> 1).toNat - 1) (by omega) hNe
      rw [UInt32.toNat_xor, bvpCoreEval_xor_bit bvpBs nodesOff iv nd.toNat (lit &&& 1).toNat hInvLe]
      have hEven' : nd.toNat % 2 = 0 := hEven
      have hGe2' : 2 ≤ nd.toNat := hGe2
      let m := nd.toNat / 2
      have hNdM : nd.toNat = 2 * m := by dsimp only [m]; omega
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hEvNd : bvpCoreEval bvpBs nodesOff iv nd.toNat = ρ (lit >>> 1).toNat := by
        rw [hNdM, bvpCoreEval_even_var bvpBs nodesOff iv hm1 (by rw [← hNdM]; exact hOp) rfl]
        rw [← hNdM]
        dsimp only [iv, nodesOff, nd]
        rw [hVarEq, show (lit >>> 1).toNat - 1 + 1 = (lit >>> 1).toNat by omega]
      rw [hEvNd]
      unfold Aig.evalLit
      rw [Aig.evalNode_atom lanes ρ (by omega : 1 ≤ (lit >>> 1).toNat)
        (by omega : (lit >>> 1).toNat ≤ lanes.A)]
      have hInvEq : ((lit &&& 1).toNat == 1) = ((lit &&& 1) != 0) := by
        rcases (show (lit &&& 1).toNat = 0 ∨ (lit &&& 1).toNat = 1 by omega) with h | h
        · have hl : (lit &&& 1) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
          rw [hl]; rfl
        · have hl : (lit &&& 1) = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
          rw [hl]; rfl
      rw [hInvEq]
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let nd := laneMap.getD ((lit >>> 1).toNat - nPi - 1) mulCutLinkUnmapped
      have hNe : nd ≠ mulCutLinkUnmapped := by
        intro h; rw [show laneMap.getD ((lit >>> 1).toNat - nPi - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h] at hMapped; simp at hMapped
      simp only [show (laneMap.getD ((lit >>> 1).toNat - nPi - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      rw [UInt32.toNat_xor, bvpCoreEval_xor_bit bvpBs nodesOff iv nd.toNat (lit &&& 1).toNat hInvLe]
      have hNd := hNodes ((lit >>> 1).toNat - nPi - 1) (by omega) hNe
      rw [show nPi + 1 + ((lit >>> 1).toNat - nPi - 1) = (lit >>> 1).toNat by omega] at hNd
      rw [← hNd]
      unfold Aig.evalLit
      have hInvEq : ((lit &&& 1).toNat == 1) = ((lit &&& 1) != 0) := by
        rcases (show (lit &&& 1).toNat = 0 ∨ (lit &&& 1).toNat = 1 by omega) with h | h
        · have hl : (lit &&& 1) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
          rw [hl]; rfl
        · have hl : (lit &&& 1) = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
          rw [hl]; rfl
      rw [hInvEq]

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
    have hj : c - lo < sliceLen := by omega
    have hCG : lo + (c - lo) = c := by omega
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
