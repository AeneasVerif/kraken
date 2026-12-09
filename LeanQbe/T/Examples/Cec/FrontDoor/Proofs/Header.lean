/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for Low-Level Primitives (`Cec/FrontDoor/Proofs/Header.lean`)

Proves `fd_rd32_wp`, `fd_wr32_wp`, `fd_rd32_at_wp`, `fd_pch_wp`, `fd_pnum_wp`,
and `fd_pvarint_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem setWidth32_u8 (b : UInt8) :
    BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

private theorem bv64_sub_toNat {n pos : BitVec 64} (hle : pos.toNat ≤ n.toNat) :
    (n - pos).toNat = n.toNat - pos.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)

private theorem bv64_add1_toNat {p : BitVec 64} (h : p.toNat + 1 < 2 ^ 64) :
    (p + 1#64).toNat = p.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv64_sh7_mod64 (i : BitVec 32) :
    (BitVec.setWidth 64 (7#32 * i)).toNat % 64 =
      (7#32 : BitVec 32).toNat * i.toNat % 2 ^ 32 % 2 ^ 64 % 64 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul]

private theorem int_toBytes_one_bv8 (x : BitVec 8) :
    Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  decide +revert

private theorem int_toBytes_one_setWidth8 (x : BitVec 32) :
    Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofNat (x.toNat % 256)] := by
  rw [int_toBytes_one_bv8]
  congr 1
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem setWidth8_and255 (v : BitVec 32) :
    BitVec.setWidth 8 (v &&& 255#32) = BitVec.setWidth 8 v := by
  have h : (BitVec.setWidth 8 255#32 : BitVec 8) = BitVec.allOnes 8 := by decide
  rw [BitVec.setWidth_and, h, BitVec.and_allOnes]

private theorem toBytes1_u8_shift (v : BitVec 32) (sh : Nat) :
    Int.toBytes 1 (BitVec.setWidth 8 (v >>> sh &&& 255#32)).toInt =
      [UInt8.ofNat ((v.toNat >>> sh) % 256)] := by
  rw [setWidth8_and255, int_toBytes_one_setWidth8, BitVec.toNat_ushiftRight]

private theorem u8_and_255 (x : UInt8) : x &&& (255 : UInt8) = x := by
  decide +revert

private theorem u8_ofNat_mod256 (k : Nat) : UInt8.ofNat (k % 256) = UInt8.ofNat k := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp

private theorem list_write4 {α : Type} (b0 b1 b2 b3 w0 w1 w2 w3 : α)
    {pk3 pk2 pk1 pk0 : List α}
    (h3 : pk3 = [w0] ++ [b0, b1, b2, b3].drop 1)
    (h2 : pk2 = pk3.take 1 ++ [w1] ++ pk3.drop (1 + 1))
    (h1 : pk1 = pk2.take 2 ++ [w2] ++ pk2.drop (2 + 1))
    (h0 : pk0 = pk1.take 3 ++ [w3] ++ pk1.drop (3 + 1)) :
    pk0 = [w0, w1, w2, w3] := by
  subst h3 h2 h1 h0; rfl

/-- WP soundness proof for `fd_rd32` against `fdRd32Spec`. -/
public theorem fd_rd32_wp (Γ : Env) :
    ∀ xs m Q X, fdRd32Spec xs m Q X → Func.wp Γ fd_rd32_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hMem, hQ⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  rw [bytesMem_split p _ hLen, bytesMem_eq_bytes p _ (by simp)] at hMem
  sym =>
    fsteps
    ftactic =>
      have hTake : List.take 4 (b0 :: b1 :: b2 :: b3 :: rest) = [b0, b1, b2, b3] := rfl
      rw [hTake] at *
      have h0 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 [b0, b1, b2, b3])) = b0.toBitVec :=
        ofInt_ofBytes_singleton b0
      have h1 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 1 [b0, b1, b2, b3]))) =
        b1.toBitVec := ofInt_ofBytes_singleton b1
      have h2 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 2 [b0, b1, b2, b3]))) =
        b2.toBitVec := ofInt_ofBytes_singleton b2
      have h3 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 3 [b0, b1, b2, b3]))) =
        b3.toBitVec := ofInt_ofBytes_singleton b3
      have hRd : (fdRd32At (b0 :: b1 :: b2 :: b3 :: rest) 0).toBitVec =
          BitVec.ofNat 32 b0.toNat |||
            (BitVec.ofNat 32 b1.toNat <<< (8#32)) |||
              (BitVec.ofNat 32 b2.toNat <<< (16#32)) |||
                (BitVec.ofNat 32 b3.toNat <<< (24#32)) := by
        simpa [fdRd32At, List.getD] using u32LE_toBitVec_eq b0 b1 b2 b3
      change Q (BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes (List.take 1 [b0, b1, b2, b3]))) |||
        BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 1 [b0, b1, b2, b3])))) <<<
          (8#32) |||
        BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 2 [b0, b1, b2, b3])))) <<<
          (16#32) |||
        BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 3 [b0, b1, b2, b3])))) <<<
          (24#32), ()) m
      rw [h0, h1, h2, h3, setWidth32_u8, setWidth32_u8, setWidth32_u8, setWidth32_u8, ← hRd]
      exact hQ

/-- WP soundness proof for `fd_wr32` against `fdWr32Spec`. -/
public theorem fd_wr32_wp (Γ : Env) :
    ∀ xs m Q X, fdWr32Spec xs m Q X → Func.wp Γ fd_wr32_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hMem, hQ⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨rest, tail⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · rw [bytesMem_eq_bytes p [b0, b1, b2, b3] (by simp)] at hMem
    sym =>
      fsteps
      ftactic =>
        rename_i _ pk3 hpk3 _ _ _ pk2 hpk2 _ _ _ pk1 hpk1 _ _ _ pk0 hpk0 _ hm0
        rw [bytesMem_eq_bytes p _ (by simp [u32LE])]
        have h0 := toBytes1_u8_shift v 0
        simp only [BitVec.ushiftRight_zero] at h0
        have h1 := toBytes1_u8_shift v 8
        have h2 := toBytes1_u8_shift v 16
        have h3 := toBytes1_u8_shift v 24
        rw [h0] at hpk3
        rw [h1] at hpk2
        rw [h2] at hpk1
        rw [h3] at hpk0
        have hEq : pk0 = u32LE v.toNat := by
          rw [list_write4 b0 b1 b2 b3 _ _ _ _ hpk3 hpk2 hpk1 hpk0]
          simp [Nat.shiftRight_zero, u32LE, u8_and_255, u8_ofNat_mod256]
        rwa [← hEq]
  · simp at hLen

private theorem rd32LE_some_eq (bs : List UInt8) (pos : Nat) (h : pos + 4 ≤ bs.length) :
    rd32LE bs pos = some (fdRd32At bs pos, pos + 4) := by
  simp only [rd32LE, h, ↓reduceDIte, fdRd32At]
  congr 2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- WP soundness proof for `fd_rd32_at` against `fdRd32AtSpec`. -/
public theorem fd_rd32_at_wp (Γ : Env) (hRd : Γ.Has "fd_rd32" fdRd32Spec) :
    ∀ xs m Q X, fdRd32AtSpec xs m Q X → Func.wp Γ fd_rd32_at_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  rw [bytesMem_split b bs hn] at hm
  unfold Func.wp fd_rd32_at_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hbad : ¬ pos.toNat + 4 ≤ n.toNat := by omega
        have hNone : rd32LE (bs.take n.toNat) pos.toNat = none := by
          simp only [rd32LE, List.length_take, Nat.min_eq_left hn]
          split
          · exact absurd ‹_› hbad
          · rfl
        rw [hNone]; simp
    · ftactic =>
        intro _
        have hbad : ¬ pos.toNat + 4 ≤ n.toNat := by omega
        simp only [rd32LE, List.length_take, Nat.min_eq_left hn]
        split
        · exact absurd ‹_› hbad
        · rfl
    · ftactic =>
        have hle : pos.toNat ≤ n.toNat := by omega
        have hSubLt : (n - pos).toNat < 4 := hc
        have hSub : (n - pos).toNat = n.toNat - pos.toNat := bv64_sub_toNat hle
        have hbad : ¬ pos.toNat + 4 ≤ n.toNat := by omega
        have hNone : rd32LE (bs.take n.toNat) pos.toNat = none := by
          simp only [rd32LE, List.length_take, Nat.min_eq_left hn]
          split
          · exact absurd ‹_› hbad
          · rfl
        rw [hNone]; simp
    · ftactic =>
        intro _
        have hle : pos.toNat ≤ n.toNat := by omega
        have hSubLt : (n - pos).toNat < 4 := hc
        have hSub : (n - pos).toNat = n.toNat - pos.toNat := bv64_sub_toNat hle
        have hbad : ¬ pos.toNat + 4 ≤ n.toNat := by omega
        simp only [rd32LE, List.length_take, Nat.min_eq_left hn]
        split
        · exact absurd ‹_› hbad
        · rfl
    · ftactic =>
        have hle : pos.toNat ≤ n.toNat := by omega
        have hSubGe : 4 ≤ (n - pos).toNat := Nat.not_lt.mp hc
        have hSub : (n - pos).toNat = n.toNat - pos.toNat := bv64_sub_toNat hle
        have h4 : pos.toNat + 4 ≤ n.toNat := by omega
        have htake : (bs.take n.toNat).length = n.toNat := by
          simp [List.length_take, Nat.min_eq_left hn]
        have hp : b + pos = b + BitVec.ofNat 64 pos.toNat := by simp
        rw [bytesMem_slice b (bs.take n.toNat) (by rw [htake]; exact h4), ← hp] at hm
      fcall hRd
      · ftactic =>
          have hRdEq : fdRd32At (List.drop (BitVec.toNat pos) (List.take (BitVec.toNat n) bs)) 0 =
              fdRd32At (bs.take n.toNat) pos.toNat := by
            simp [fdRd32At]
          have hRdEq4 : fdRd32At
              (List.take 4 (List.drop (BitVec.toNat pos) (List.take (BitVec.toNat n) bs))) 0 =
              fdRd32At (bs.take n.toNat) pos.toNat := by
            have h1 := rd32At_take ((bs.take n.toNat).drop pos.toNat) (off := 0) (k := 4)
              (by decide)
            simp [fdRd32At] at h1 ⊢
          have hRdSome : rd32LE (bs.take n.toNat) pos.toNat =
              some (fdRd32At (bs.take n.toNat) pos.toNat, pos.toNat + 4) :=
            rd32LE_some_eq (bs.take n.toNat) pos.toNat (by rw [htake]; exact h4)
          try rw [hRdEq4]
          try rw [hRdEq]
          refine hQ true (fdRd32At (bs.take n.toNat) pos.toNat).toBitVec ?_ (fun h => by cases h)
          exact ⟨fun _ => ⟨_, pos.toNat + 4, hRdSome, rfl⟩, fun _ => rfl⟩

/-- WP soundness proof for `fd_pch` against `fdPchSpec`. -/
public theorem fd_pch_wp (Γ : Env) :
    ∀ xs m Q X, fdPchSpec xs m Q X → Func.wp Γ fd_pch_body xs m Q X := by
  rintro ⟨b, n, pos, c, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  rw [bytesMem_split b bs hn,
    bytesMem_eq_bytes b _
      (by simp [List.length_take, Nat.min_eq_left hn]; exact Nat.le_of_lt n.isLt)] at hm
  unfold Func.wp fd_pch_body
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic =>
        intro _
        simp only [parseCh, List.length_take, Nat.min_eq_left hn]
        have hge : ¬ pos.toNat < n.toNat := by omega
        split
        · exact absurd ‹_› hge
        · rfl
    · ftactic => intro h; cases h
    · ftactic =>
        intro _
        have hlt : pos.toNat < n.toNat := by omega
        have htake : (bs.take n.toNat).length = n.toNat := by
          simp [List.length_take, Nat.min_eq_left hn]
        have hne : (bs.take n.toNat)[pos.toNat]'(by rw [htake]; exact hlt) ≠
            UInt8.ofBitVec c := by
          intro heq
          apply hc
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
          apply BitVec.eq_of_toNat_eq
          have helem : (bs.take n.toNat).getD pos.toNat 0 = UInt8.ofBitVec c := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htake]; exact hlt),
              Option.getD_some, heq]
          have h1 : ((bs.take n.toNat).getD pos.toNat 0).toNat < 2 ^ 32 :=
            Nat.lt_trans ((bs.take n.toNat).getD pos.toNat 0).toNat_lt (by decide)
          have h2 : c.toNat < 2 ^ 32 := Nat.lt_trans c.isLt (by decide)
          simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
          exact congrArg UInt8.toNat helem
        simp only [parseCh, htake, hlt, ↓reduceDIte, beq_iff_eq, hne, ↓reduceIte]
    · ftactic =>
        intro _
        have hlt : pos.toNat < n.toNat := by omega
        have hp1 : (pos + 1#64).toNat = pos.toNat + 1 :=
          bv64_add1_toNat (Nat.lt_of_le_of_lt hlt n.isLt)
        have htake : (bs.take n.toNat).length = n.toNat := by
          simp [List.length_take, Nat.min_eq_left hn]
        have heq : (bs.take n.toNat)[pos.toNat]'(by rw [htake]; exact hlt) = UInt8.ofBitVec c := by
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
          have h := congrArg BitVec.toNat hc
          have h1 : ((bs.take n.toNat).getD pos.toNat 0).toNat < 2 ^ 32 :=
            Nat.lt_trans ((bs.take n.toNat).getD pos.toNat 0).toNat_lt (by decide)
          have h2 : c.toNat < 2 ^ 32 := Nat.lt_trans c.isLt (by decide)
          simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have helem : ((bs.take n.toNat)[pos.toNat]'(by rw [htake]; exact hlt)).toNat =
              ((bs.take n.toNat).getD pos.toNat 0).toNat := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htake]; exact hlt),
              Option.getD_some]
          simp only [UInt8.toNat_toBitVec, helem]
          exact h
        simp only [parseCh, htake, hlt, ↓reduceDIte, heq, beq_self_eq_true, ↓reduceIte,
          show (pos + 1).toNat = pos.toNat + 1 from hp1]
    · ftactic => intro h; cases h

/-! ## 2. Decimal & Varint Loop Proofs (`fd_pnum_wp`, `fd_pvarint_wp`) -/

private theorem bv32_toInt_of_lt (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).toInt = (x : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]
  have h : 2 * x < 2 ^ 32 := by omega
  simp only [h, ↓reduceIte]

private theorem bv32_setWidth_u8_toInt (b : UInt8) :
    (b.toBitVec.setWidth 32).toInt = (b.toNat : Int) := by
  have hb := b.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  have h : 2 * b.toNat < 2 ^ 32 := by omega
  simp only [h, ↓reduceIte]

private theorem u8_sle_lo (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (BitVec.ofNat 32 k).sle (b.toBitVec.setWidth 32) = true) : k ≤ b.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, bv32_toInt_of_lt k hk, bv32_setWidth_u8_toInt] at h
  omega

private theorem u8_sle_lo_false (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (BitVec.ofNat 32 k).sle (b.toBitVec.setWidth 32) = false) : b.toNat < k := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, bv32_toInt_of_lt k hk,
    bv32_setWidth_u8_toInt] at h
  omega

private theorem u8_sle_hi (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (b.toBitVec.setWidth 32).sle (BitVec.ofNat 32 k) = true) : b.toNat ≤ k := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, bv32_toInt_of_lt k hk, bv32_setWidth_u8_toInt] at h
  omega

private theorem u8_sle_hi_false (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (b.toBitVec.setWidth 32).sle (BitVec.ofNat 32 k) = false) : k < b.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, bv32_toInt_of_lt k hk,
    bv32_setWidth_u8_toInt] at h
  omega

private theorem pnum_bv_step (v : BitVec 64) (b : UInt8) (hv : v.toNat ≤ 0xFFFFFFFF)
    (hge : 48 ≤ b.toNat) (hle : b.toNat ≤ 57) :
    (v * 10#64 + BitVec.signExtend 64 (BitVec.setWidth 32 b.toBitVec - 48#32)).toNat =
      v.toNat * 10 + (b.toNat - 48) := by
  have hlt := b.toNat_lt
  let d32 := BitVec.setWidth 32 b.toBitVec - 48#32
  have hsub32 : d32.toNat = b.toNat - 48 := by
    dsimp only [d32]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
      show 48 ≤ _; omega)),
      BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
    rfl
  have hmsb : d32.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hsub32]; omega
  have hsext : (BitVec.signExtend 64 d32).toNat = b.toNat - 48 := by
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hsub32]
  have hvlt : v.toNat * 10 + (b.toNat - 48) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (10#64 : BitVec 64).toNat = 10 from rfl, hsext,
    Nat.mod_eq_of_lt (by omega : v.toNat * 10 < 2 ^ 64), Nat.mod_eq_of_lt hvlt]

private theorem parseDecAux_step {bs : List UInt8} {pos v nd : Nat}
    (hp : pos < bs.length) (hdig : 48 ≤ bs[pos].toNat ∧ bs[pos].toNat ≤ 57)
    (hok : ¬ (10 < nd + 1 ∨ 0xFFFFFFFF < v * 10 + (bs[pos].toNat - 48))) :
    parseDecAux bs pos v nd =
      parseDecAux bs (pos + 1) (v * 10 + (bs[pos].toNat - 48)) (nd + 1) := by
  conv => lhs; unfold parseDecAux
  simp only [hp, ↓reduceDIte, decide_eq_true hdig.1, decide_eq_true hdig.2, Bool.and_self,
    ↓reduceIte]
  split
  · rename_i hbad; exfalso; apply hok
    simpa [Bool.or_eq_true, decide_eq_true_eq] using hbad
  · rfl

private theorem parseDecAux_overflow {bs : List UInt8} {pos v nd : Nat}
    (hp : pos < bs.length) (hdig : 48 ≤ bs[pos].toNat ∧ bs[pos].toNat ≤ 57)
    (hov : 10 < nd + 1 ∨ 0xFFFFFFFF < v * 10 + (bs[pos].toNat - 48)) :
    parseDecAux bs pos v nd = none := by
  conv => lhs; unfold parseDecAux
  simp only [hp, ↓reduceDIte, decide_eq_true hdig.1, decide_eq_true hdig.2, Bool.and_self,
    ↓reduceIte]
  have htrue : (decide (10 < nd + 1) || decide (0xFFFFFFFF < v * 10 + (bs[pos].toNat - 48))) =
      true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hov
  simp [htrue]

private theorem parseDecAux_stop_end {bs : List UInt8} {pos v nd : Nat}
    (hge : ¬ pos < bs.length) :
    parseDecAux bs pos v nd =
      (if nd == 0 then none else some (UInt32.ofNat v, pos)) := by
  conv => lhs; unfold parseDecAux
  simp [hge]

private theorem parseDecAux_stop_nondigit {bs : List UInt8} {pos v nd : Nat}
    (hp : pos < bs.length) (hnd : bs[pos].toNat < 48 ∨ 57 < bs[pos].toNat) :
    parseDecAux bs pos v nd =
      (if nd == 0 then none else some (UInt32.ofNat v, pos)) := by
  conv => lhs; unfold parseDecAux
  have hbf : (decide (48 ≤ bs[pos].toNat) && decide (bs[pos].toNat ≤ 57)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [hp, hbf]

private structure PnumSt where
  p : BitVec 64
  v : BitVec 64
  nd : BitVec 32

/-- WP soundness proof for `fd_pnum` against `fdPnumSpec`. -/
public theorem fd_pnum_wp (Γ : Env) :
    ∀ xs m Q X, fdPnumSpec xs m Q X → Func.wp Γ fd_pnum_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  rw [bytesMem_split b bs hn,
    bytesMem_eq_bytes b _
      (by simp [List.length_take, Nat.min_eq_left hn]; exact Nat.le_of_lt n.isLt)] at hm
  unfold Func.wp fd_pnum_body
  have htake : (bs.take n.toNat).length = n.toNat := by
    simp [List.length_take, Nat.min_eq_left hn]
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_state (α := PnumSt)
        (fun st => (st.p, st.v, st.nd, ()))
        (fun st => 11 - st.nd.toNat)
        (fun st m' => m' = m ∧ st.nd.toNat ≤ 10 ∧ st.v.toNat ≤ 0xFFFFFFFF ∧
          (n.toNat < st.p.toNat → st.nd = 0#32) ∧
          parseDec (bs.take n.toNat) pos.toNat =
            parseDecAux (bs.take n.toNat) st.p.toNat st.v.toNat st.nd.toNat)
        (fun J hJ => by
          sym =>
            fsteps_nogrp
            tactic =>
              exact hJ ⟨pos, 0#64, 0#32⟩ m ⟨rfl, by simp, by simp, fun _ => rfl, rfl⟩)
        (fun J_lp st m' ⟨hm', hnd, hv, hgt, hinv⟩ hJ_lp => by
          subst hm'
          refine wp_join_group (fun _ mExit => mExit = m' ∧
            (st.p.toNat < n.toNat →
              ((bs.take n.toNat)[st.p.toNat]?.getD 0).toNat < 48 ∨
              57 < ((bs.take n.toNat)[st.p.toNat]?.getD 0).toNat)) ?_ ?_
          · intro _ _ mExit ⟨hmE, hstop⟩
            subst hmE
            sym =>
              fsteps_nogrp
              · ftactic => intro h; cases h
              · ftactic =>
                  intro _
                  by_cases hp : st.p.toNat < n.toNat
                  · have hnd_p := hstop hp
                    have hget : (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hp) =
                        ((bs.take n.toNat)[st.p.toNat]?.getD 0) := by
                      rw [List.getElem?_eq_getElem (by rw [htake]; exact hp), Option.getD_some]
                    rw [hinv, parseDecAux_stop_nondigit (by rw [htake]; exact hp) (hget ▸ hnd_p)]
                    simp [hc]
                  · rw [hinv, parseDecAux_stop_end (by rw [htake]; exact hp)]
                    simp [hc]
              · ftactic =>
                  intro _
                  have hnd_pos : 0 < st.nd.toNat :=
                    Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
                  have hp_le : st.p.toNat ≤ n.toNat :=
                    Nat.le_of_not_lt fun h => by have h0 := hgt h; simp [h0] at hnd_pos
                  have hv32 : (st.v.setWidth 32).toNat = st.v.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                  have hnd_ne : (st.nd.toNat == 0) = false := by
                    simp [Nat.ne_of_gt hnd_pos]
                  have hu32 : UInt32.ofBitVec (st.v.setWidth 32) = UInt32.ofNat st.v.toNat := by
                    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    simp [hv32]; omega
                  by_cases hp : st.p.toNat < n.toNat
                  · have hnd_p := hstop hp
                    have hget : (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hp) =
                        ((bs.take n.toNat)[st.p.toNat]?.getD 0) := by
                      rw [List.getElem?_eq_getElem (by rw [htake]; exact hp), Option.getD_some]
                    rw [hinv, parseDecAux_stop_nondigit (by rw [htake]; exact hp) (hget ▸ hnd_p),
                      hnd_ne, hu32]
                    rfl
                  · rw [hinv, parseDecAux_stop_end (by rw [htake]; exact hp), hnd_ne, hu32]
                    rfl
              · ftactic => intro h; cases h
          · intro K hK
            sym =>
              fsteps_nogrp
              · ftactic => intro h; cases h
              · ftactic =>
                  intro _
                  have hlt_pn : st.p.toNat < n.toNat := by omega
                  have hge48 : 48 ≤ ((bs.take n.toNat).getD st.p.toNat 0).toNat := by
                    have h := ‹(BitVec.ofNat 32 48).sle _ = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_lo 48 (by decide) _ h
                  have hle57 : ((bs.take n.toNat).getD st.p.toNat 0).toNat ≤ 57 := by
                    have h := ‹BitVec.sle _ (BitVec.ofNat 32 57) = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_hi 57 (by decide) _ h
                  have hnd_ov : 10 < st.nd.toNat + 1 := by
                    have hnd1 := bv32_add1_toNat (x := st.nd) (by omega)
                    have h := ‹(10#32 : BitVec 32).toNat < (st.nd + 1#32).toNat›
                    rwa [hnd1, show (10#32 : BitVec 32).toNat = 10 from rfl] at h
                  have hget : (bs.take n.toNat).getD st.p.toNat 0 =
                      (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn) := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [htake]; exact hlt_pn), Option.getD_some]
                  rw [hinv, parseDecAux_overflow (by rw [htake]; exact hlt_pn)
                    (⟨hget ▸ hge48, hget ▸ hle57⟩) (Or.inl hnd_ov)]
              · ftactic => intro h; cases h
              · ftactic =>
                  intro _
                  have hlt_pn : st.p.toNat < n.toNat := by omega
                  have hge48 : 48 ≤ ((bs.take n.toNat).getD st.p.toNat 0).toNat := by
                    have h := ‹(BitVec.ofNat 32 48).sle _ = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_lo 48 (by decide) _ h
                  have hle57 : ((bs.take n.toNat).getD st.p.toNat 0).toNat ≤ 57 := by
                    have h := ‹BitVec.sle _ (BitVec.ofNat 32 57) = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_hi 57 (by decide) _ h
                  have hv_step :=
                    pnum_bv_step st.v ((bs.take n.toNat).getD st.p.toNat 0) hv hge48 hle57
                  have hv_ov : 0xFFFFFFFF <
                      st.v.toNat * 10 + (((bs.take n.toNat).getD st.p.toNat 0).toNat - 48) := by
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                    have hc' : (4294967295#64 : BitVec 64).toNat <
                        (st.v * 10#64 + BitVec.signExtend 64
                          (BitVec.setWidth 32 ((bs.take n.toNat).getD st.p.toNat 0).toBitVec -
                            48#32)).toNat := by
                      simpa [BitVec.toNat_add, BitVec.toNat_mul] using hc
                    rw [hv_step] at hc'
                    exact hc'
                  have hget : (bs.take n.toNat).getD st.p.toNat 0 =
                      (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn) := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [htake]; exact hlt_pn), Option.getD_some]
                  rw [hget] at hge48 hle57
                  rw [hinv, parseDecAux_overflow (by rw [htake]; exact hlt_pn)
                    (⟨hge48, hle57⟩) (Or.inr (hget ▸ hv_ov))]
              · ftactic =>
                  have hlt_pn : st.p.toNat < n.toNat := by omega
                  have hge48 : 48 ≤ ((bs.take n.toNat).getD st.p.toNat 0).toNat := by
                    have h := ‹(BitVec.ofNat 32 48).sle _ = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_lo 48 (by decide) _ h
                  have hle57 : ((bs.take n.toNat).getD st.p.toNat 0).toNat ≤ 57 := by
                    have h := ‹BitVec.sle _ (BitVec.ofNat 32 57) = true›
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                    exact u8_sle_hi 57 (by decide) _ h
                  have hnd' : (st.nd + 1#32).toNat ≤ 10 :=
                    Nat.le_of_not_lt ‹¬ (10#32 : BitVec 32).toNat < (st.nd + 1#32).toNat›
                  have hv_step :=
                    pnum_bv_step st.v ((bs.take n.toNat).getD st.p.toNat 0) hv hge48 hle57
                  have hv'_le : (st.v * 10#64 + BitVec.signExtend 64
                      (BitVec.setWidth 32 ((bs.take n.toNat).getD st.p.toNat 0).toBitVec -
                        48#32)).toNat ≤
                      0xFFFFFFFF := by
                    simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                    have hc' : ¬ (4294967295#64 : BitVec 64).toNat <
                        (st.v * 10#64 + BitVec.signExtend 64
                          (BitVec.setWidth 32 ((bs.take n.toNat).getD st.p.toNat 0).toBitVec -
                            48#32)).toNat := by
                      simpa [BitVec.toNat_add, BitVec.toNat_mul] using hc
                    exact Nat.le_of_not_lt hc'
                  have hp'_eq : (st.p + 1#64).toNat = st.p.toNat + 1 :=
                    bv64_add1_toNat (Nat.lt_of_le_of_lt hlt_pn n.isLt)
                  have hnd'_eq : (st.nd + 1#32).toNat = st.nd.toNat + 1 :=
                    bv32_add1_toNat (by omega)
                  have hget : (bs.take n.toNat).getD st.p.toNat 0 =
                      (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn) := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [htake]; exact hlt_pn), Option.getD_some]
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                  refine hJ_lp
                    ⟨st.p + 1#64, st.v * 10#64 + BitVec.signExtend 64
                      (BitVec.setWidth 32 ((bs.take n.toNat).getD st.p.toNat 0).toBitVec - 48#32),
                      st.nd + 1#32⟩
                    m' (by dsimp only; rw [hnd'_eq]; omega)
                    ⟨rfl, by dsimp only; exact hnd', by dsimp only; exact hv'_le,
                      fun h => by dsimp only at h; rw [hp'_eq] at h; omega, ?_⟩
                  dsimp only
                  have hge48' :
                      48 ≤ ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat :=
                    hget ▸ hge48
                  have hle57' :
                      ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat ≤ 57 :=
                    hget ▸ hle57
                  rw [hinv, hp'_eq, hnd'_eq, hv_step, hget,
                    parseDecAux_step (by rw [htake]; exact hlt_pn) ⟨hge48', hle57'⟩
                      (by rw [← hget]; omega)]
              · ftactic =>
                  refine ⟨rfl, fun _ => ?_⟩
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hc' : (((bs.take n.toNat).getD st.p.toNat 0).toBitVec.setWidth 32).sle
                      (BitVec.ofNat 32 57) = false := by
                    simpa using hc
                  right
                  have hlt := u8_sle_hi_false 57 (by decide) _ hc'
                  simpa [List.getD_eq_getElem?_getD] using hlt
              · ftactic =>
                  refine ⟨rfl, fun _ => ?_⟩
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hc' : (BitVec.ofNat 32 48).sle
                      (((bs.take n.toNat).getD st.p.toNat 0).toBitVec.setWidth 32) = false := by
                    simpa using hc
                  left
                  have hlt := u8_sle_lo_false 48 (by decide) _ hc'
                  simpa [List.getD_eq_getElem?_getD] using hlt
              · ftactic => exact ⟨rfl, fun h => absurd h hc⟩)

/-! ## 3. Varint Loop Proof (`fd_pvarint_wp`) -/

private theorem nat_lor_shl_disj (acc v sh : Nat) (hacc : acc < 2 ^ sh) :
    Nat.lor acc (Nat.shiftLeft v sh) = acc + v * 2 ^ sh := by
  show acc ||| (v <<< sh) = acc + v * 2 ^ sh
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < sh
  · have hpow : 2 ^ sh = (2 * 2 ^ (sh - i - 1)) * 2 ^ i := by
      have h1 : 2 * 2 ^ (sh - i - 1) = 2 ^ (sh - i) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, show sh - i - 1 + 1 = sh - i by omega]
      rw [h1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmul : v * 2 ^ sh = (2 * (v * 2 ^ (sh - i - 1))) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hpowPos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h0 : (v * 2 ^ sh).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_left _ hpowPos,
        Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]; decide
    have ha1 : (acc + v * 2 ^ sh) / 2 ^ i % 2 = acc / 2 ^ i % 2 := by
      rw [hmul, Nat.add_mul_div_right _ _ hpowPos, Nat.mul_comm 2, Nat.add_mul_mod_self_right]
    rw [h0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, ha1]
  · have hge : sh ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ sh * 2 ^ (i - sh) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : acc.testBit i = false := by
      have hlti : acc < 2 ^ i := Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]; decide
    have hv1 : (acc + v * 2 ^ sh) / 2 ^ i = v / 2 ^ (i - sh) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hacc, Nat.zero_add]
    have hv2 : (v * 2 ^ sh) / 2 ^ i = v / 2 ^ (i - sh) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_left v (Nat.pow_pos (by decide))]
    rw [ha0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hv1, hv2]

private theorem pvar_bv_step (x : BitVec 64) (c : BitVec 8) (i : BitVec 32)
    (hi : i.toNat < 5) (hx : x.toNat < 2 ^ (7 * i.toNat)) :
    let x' := x ||| (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))
    x'.toNat = Nat.lor x.toNat (Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat)) ∧
    x'.toNat < 2 ^ (7 * (i.toNat + 1)) := by
  have hi7 : (7#32 * i).toNat = 7 * i.toNat := by
    rw [BitVec.toNat_mul, show (7#32 : BitVec 32).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc7 : (c.setWidth 32 &&& 0x7F#32).toNat = Nat.land c.toNat 127 := by
    have hlt256 := c.isLt
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]
    rfl
  have hc_lt : Nat.land c.toNat 127 < 128 := by
    rw [← hc7, BitVec.toNat_and, show (0x7F#32 : BitVec 32).toNat = 127 from rfl]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  have hmsb : (c.setWidth 32 &&& 0x7F#32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hc7]; omega
  have hsext : (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32)).toNat = Nat.land c.toNat 127 := by
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hc7]
  have hsh_lt : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) < 2 ^ (7 * (i.toNat + 1)) := by
    have hpow : 2 ^ (7 * (i.toNat + 1)) = 128 * 2 ^ (7 * i.toNat) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide))
  have hsh_lt64 : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) < 2 ^ 64 := by
    have hpow : 2 ^ (7 * (i.toNat + 1)) ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsh_lt64' : Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat) < 2 ^ 64 := by
    show (Nat.land c.toNat 127) <<< (7 * i.toNat) < 2 ^ 64
    rw [Nat.shiftLeft_eq]; exact hsh_lt64
  have himod : (BitVec.setWidth 64 (7#32 * i)).toNat % 64 = 7 * i.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hi7,
      Nat.mod_eq_of_lt (by omega)]
  have hsh : (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64)).toNat =
      Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat) := by
    rw [BitVec.toNat_shiftLeft, hsext, himod]
    exact Nat.mod_eq_of_lt hsh_lt64'
  have hlor : (x ||| (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))).toNat =
      Nat.lor x.toNat (Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat)) := by
    rw [BitVec.toNat_or, hsh]; rfl
  refine ⟨hlor, ?_⟩
  change (x ||| BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64)).toNat < 2 ^ (7 * (i.toNat + 1))
  rw [hlor, nat_lor_shl_disj _ _ _ hx]
  have hpow : 2 ^ (7 * (i.toNat + 1)) = 2 ^ (7 * i.toNat) + 127 * 2 ^ (7 * i.toNat) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show 2 ^ 7 = 1 + 127 by decide, Nat.mul_add,
      Nat.mul_one]
    omega
  have hle : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) ≤ 127 * 2 ^ (7 * i.toNat) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem u8_and_128_eq_zero (b : UInt8) (h : b.toNat &&& 128 = 0) : b.toNat < 128 := by
  have hb := b.toNat_lt
  have htb : b.toNat.testBit 7 = false := by
    have ht := Nat.testBit_and b.toNat 128 7
    rw [h, Nat.zero_testBit] at ht
    simpa [show (128 : Nat).testBit 7 = true by decide] using ht
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 7 : Nat) = 128 from rfl] at htb
  have hdiv : b.toNat / 128 = 0 ∨ b.toNat / 128 = 1 := by omega
  rcases hdiv with h0 | h1
  · omega
  · rw [h1] at htb; cases htb

private theorem u8_and_128_ne_zero (b : UInt8) (h : b.toNat &&& 128 ≠ 0) : 128 ≤ b.toNat := by
  by_cases hlt : b.toNat < 128
  · exfalso; apply h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j = 7
    · subst hj
      have hdiv : b.toNat / 128 = 0 := Nat.div_eq_of_lt hlt
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have h128 : (128 : Nat).testBit j = false := by
        have : j < 7 ∨ 7 < j := by omega
        rcases this with hjlt | hjgt
        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 128 = 2 ^ j * (2 * 2 ^ (6 - j)) := by
            rw [← Nat.pow_succ', ← Nat.pow_add, show j + (6 - j + 1) = 7 by omega]
          rw [hpow, Nat.mul_div_right _ (Nat.pow_pos (by decide)), Nat.and_comm 1,
            Nat.and_one_is_mod, Nat.mul_mod_right]; decide
        · have hdiv : 128 / 2 ^ j = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; decide
      rw [h128, Bool.and_false]
  · omega

private structure PvarSt where
  p : BitVec 64
  x : BitVec 64
  i : BitVec 32

/-- WP soundness proof for `fd_pvarint` against `fdPvarintSpec`. -/
public theorem fd_pvarint_wp (Γ : Env) :
    ∀ xs m Q X, fdPvarintSpec xs m Q X → Func.wp Γ fd_pvarint_body xs m Q X := by
  rintro ⟨b, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  rw [bytesMem_split b bs hn,
    bytesMem_eq_bytes b _
      (by simp [List.length_take, Nat.min_eq_left hn]; exact Nat.le_of_lt n.isLt)] at hm
  unfold Func.wp fd_pvarint_body
  have htake : (bs.take n.toNat).length = n.toNat := by
    simp [List.length_take, Nat.min_eq_left hn]
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_state (α := PvarSt)
        (fun st => (st.p, st.x, st.i, ()))
        (fun st => 5 - st.i.toNat)
        (fun st m' => m' = m ∧ st.i.toNat ≤ 5 ∧
          st.x.toNat < 2 ^ (7 * st.i.toNat) ∧
          parseVarint (bs.take n.toNat) pos.toNat =
            parseVarintAux (bs.take n.toNat) st.p.toNat st.x.toNat st.i.toNat)
        (fun J hJ => by
          sym =>
            fsteps_nogrp
            tactic =>
              exact hJ ⟨pos, 0#64, 0#32⟩ m ⟨rfl, by simp, by simp, rfl⟩)
        (fun J st m' ⟨hm', hi, hx, hfn⟩ hJ => by
          subst hm'
          sym =>
            fsteps_nogrp
            · ftactic => intro h; cases h
            · ftactic =>
                intro _
                have hi5 : st.i.toNat < 5 := ‹st.i.toNat < (5#32).toNat›
                have hge : ¬ st.p.toNat < n.toNat := by omega
                rw [hfn]
                conv => lhs; unfold parseVarintAux
                simp only [hi5, ↓reduceIte, htake]
                split
                · exact absurd ‹_› hge
                · rfl
            · ftactic => intro h; cases h
            · ftactic =>
                intro _
                have hi5 : st.i.toNat < 5 := ‹st.i.toNat < (5#32).toNat›
                have hlt_pn : st.p.toNat < n.toNat := by omega
                let c8 : BitVec 8 := ((bs.take n.toNat).getD st.p.toNat 0).toBitVec
                let x' := st.x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64))
                obtain ⟨hx'_eq, _⟩ := pvar_bv_step st.x c8 st.i hi5 hx
                have hget : (bs.take n.toNat).getD st.p.toNat 0 =
                    (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn) := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by rw [htake]; exact hlt_pn), Option.getD_some]
                have hc_and :
                    ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&& 128 =
                      0 := by
                  have h := ‹BitVec.setWidth 32 _ &&& 128#32 = 0#32›
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                  have h' := congrArg BitVec.toNat h
                  have hlt256 :=
                    ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat_lt
                  rw [BitVec.toNat_and, BitVec.toNat_setWidth, hget, UInt8.toNat_toBitVec,
                    Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32),
                    show (128#32 : BitVec 32).toNat = 128 from rfl, BitVec.toNat_zero] at h'
                  exact h'
                have hx'_eq' : x'.toNat =
                    st.x.toNat |||
                      (((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&&
                        0x7F) <<< (7 * st.i.toNat) := by
                  have hcb : c8.toNat =
                      ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat := by
                    dsimp only [c8]; rw [hget, UInt8.toNat_toBitVec]
                  rw [← hcb]; exact hx'_eq
                have hx'_ov : 0xFFFFFFFF < x'.toNat := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hsh_eq : ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64) =
                      ((7#32 : BitVec 32).toNat * st.i.toNat % 2 ^ 32 % 2 ^ 64 % 64) :=
                    bv64_sh7_mod64 st.i
                  dsimp only [x', c8]; rw [hsh_eq]; exact hc
                rw [hfn]
                conv => lhs; unfold parseVarintAux
                simp only [hi5, ↓reduceIte, htake, hlt_pn, ↓reduceDIte, hc_and, beq_self_eq_true]
                have hgt' : 0xFFFFFFFF <
                    st.x.toNat |||
                      (((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&&
                        0x7F) <<< (7 * st.i.toNat) := by
                  rw [← hx'_eq']; exact hx'_ov
                simp only [hgt', ↓reduceIte]
            · ftactic =>
                intro _
                have hi5 : st.i.toNat < 5 := ‹st.i.toNat < (5#32).toNat›
                have hlt_pn : st.p.toNat < n.toNat := by omega
                let c8 : BitVec 8 := ((bs.take n.toNat).getD st.p.toNat 0).toBitVec
                let x' := st.x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64))
                obtain ⟨hx'_eq, _⟩ := pvar_bv_step st.x c8 st.i hi5 hx
                have hget : (bs.take n.toNat).getD st.p.toNat 0 =
                    (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn) := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by rw [htake]; exact hlt_pn), Option.getD_some]
                have hc_and :
                    ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&& 128 =
                      0 := by
                  have h := ‹BitVec.setWidth 32 _ &&& 128#32 = 0#32›
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
                  have h' := congrArg BitVec.toNat h
                  have hlt256 :=
                    ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat_lt
                  rw [BitVec.toNat_and, BitVec.toNat_setWidth, hget, UInt8.toNat_toBitVec,
                    Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32),
                    show (128#32 : BitVec 32).toNat = 128 from rfl, BitVec.toNat_zero] at h'
                  exact h'
                have hx'_eq' : x'.toNat =
                    st.x.toNat |||
                      (((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&&
                        0x7F) <<< (7 * st.i.toNat) := by
                  have hcb : c8.toNat =
                      ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat := by
                    dsimp only [c8]; rw [hget, UInt8.toNat_toBitVec]
                  rw [← hcb]; exact hx'_eq
                have hx'_le : x'.toNat ≤ 0xFFFFFFFF := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hsh_eq : ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64) =
                      ((7#32 : BitVec 32).toNat * st.i.toNat % 2 ^ 32 % 2 ^ 64 % 64) :=
                    bv64_sh7_mod64 st.i
                  have : ¬ 0xFFFFFFFF < x'.toNat := by
                    dsimp only [x', c8]; rw [hsh_eq]; exact hc
                  omega
                have hp'_eq : (st.p + 1#64).toNat = st.p.toNat + 1 :=
                  bv64_add1_toNat (Nat.lt_of_le_of_lt hlt_pn n.isLt)
                have hv32 : (x'.setWidth 32).toNat = x'.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                have hu32 : UInt32.ofBitVec (x'.setWidth 32) = UInt32.ofNat x'.toNat := by
                  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  simp [hv32]; omega
                rw [hfn]
                conv => lhs; unfold parseVarintAux
                simp only [hi5, ↓reduceIte, htake, hlt_pn, ↓reduceDIte, hc_and, beq_self_eq_true]
                have hgtf : ¬ 0xFFFFFFFF <
                    st.x.toNat |||
                      (((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&&
                        0x7F) <<< (7 * st.i.toNat) := by
                  rw [← hx'_eq']; omega
                simp only [hgtf, ↓reduceIte]
                simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                rw [← hx'_eq', ← hu32, show (st.p + 1).toNat = st.p.toNat + 1 from hp'_eq]
                dsimp only [x', c8]
                simp only [show BitVec.setWidth 64 (7 * st.i) =
                  BitVec.setWidth 64 (7#32 * st.i) from rfl]
            · ftactic => intro h; cases h
            · ftactic =>
                have hi5 : st.i.toNat < 5 := ‹st.i.toNat < (5#32).toNat›
                have hlt_pn : st.p.toNat < n.toNat := by omega
                let c8 : BitVec 8 := ((bs.take n.toNat).getD st.p.toNat 0).toBitVec
                let x' := st.x ||| (BitVec.signExtend 64 (c8.setWidth 32 &&& 0x7F#32) <<<
                  ((BitVec.setWidth 64 (7#32 * st.i)).toNat % 64))
                obtain ⟨hx'_eq, hx'_lt⟩ := pvar_bv_step st.x c8 st.i hi5 hx
                have hget : (bs.take n.toNat).getD st.p.toNat 0 =
                    (bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn) := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by rw [htake]; exact hlt_pn), Option.getD_some]
                have hx'_eq' : x'.toNat =
                    st.x.toNat |||
                      (((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&&
                        0x7F) <<< (7 * st.i.toNat) := by
                  have hcb : c8.toNat =
                      ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat := by
                    dsimp only [c8]; rw [hget, UInt8.toNat_toBitVec]
                  rw [← hcb]; exact hx'_eq
                have hc_and :
                    (((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat &&&
                        128 == 0) = false := by
                  simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
                  have hc8_ne : (c8.setWidth 32 &&& 0x80#32).toNat ≠ 0 := by
                    intro h0; apply hc; apply BitVec.eq_of_toNat_eq
                    dsimp only [c8] at h0; rw [h0, BitVec.toNat_zero]
                  have hlt256 :=
                    ((bs.take n.toNat)[st.p.toNat]'(by rw [htake]; exact hlt_pn)).toNat_lt
                  dsimp only [c8] at hc8_ne
                  rw [BitVec.toNat_and, BitVec.toNat_setWidth, hget, UInt8.toNat_toBitVec,
                    Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32),
                    show (0x80#32 : BitVec 32).toNat = 128 from rfl] at hc8_ne
                  exact beq_false_of_ne hc8_ne
                have hp'_eq : (st.p + 1#64).toNat = st.p.toNat + 1 :=
                  bv64_add1_toNat (Nat.lt_of_le_of_lt hlt_pn n.isLt)
                have hi'_eq : (st.i + 1#32).toNat = st.i.toNat + 1 :=
                  bv32_add1_toNat (by omega)
                simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
                refine hJ ⟨st.p + 1#64, x', st.i + 1#32⟩ m' (by rw [hi'_eq]; omega)
                  ⟨rfl, by rw [hi'_eq]; omega, by rw [hi'_eq]; exact hx'_lt, ?_⟩
                rw [hfn]
                conv => lhs; unfold parseVarintAux
                simp only [hi5, ↓reduceIte, htake, hlt_pn, ↓reduceDIte, hc_and,
                  Bool.false_eq_true]
                rw [← hx'_eq', hp'_eq, hi'_eq]
            · ftactic => intro h; cases h
            · ftactic =>
                intro _
                rw [show (5 : BitVec 32).toNat = 5 from rfl] at hc
                have hi5 : st.i.toNat = 5 := by omega
                rw [hfn]
                conv => lhs; unfold parseVarintAux
                simp [hi5])

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
