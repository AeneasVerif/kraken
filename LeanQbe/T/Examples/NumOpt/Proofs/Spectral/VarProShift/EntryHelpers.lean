/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind

/-!
# `NumOpt.Proofs.Spectral.VarProShift.EntryHelpers`: Framing & `BWN1`/`SHF1` Helpers (`<= std3`)

Pure framing, byte/word slice splitting, and `BWN1` regularizer/box/group predicate constructors
used by `Entry.lean` (`bwen_varpro_shift_apply_bytes_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntryHelpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common

private theorem le64_of_lt60 {n : Nat} (h : n < 2 ^ 60) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))

private theorem add_ofNat_eq {p : BitVec 64} {a b : Nat} :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem le_drop_of_add_le {α : Type _} {xs : List α} {a b : Nat}
    (h : a + b ≤ xs.length) : b ≤ (xs.drop a).length := by
  rw [List.length_drop]; exact Nat.le_sub_of_add_le' h

private theorem len_take_drop_le64 {bs : List UInt8} {k : Nat}
    (hk : k ≤ bs.length) (h60 : bs.length < 2 ^ 60) :
    (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
  rw [List.length_take_of_le hk, List.length_drop, Nat.add_sub_of_le hk]
  exact le64_of_lt60 h60

public section

/-! ## 1. BitVec / Alignment / `SHF1` Word-Packing Helpers -/

public theorem bv64_or_and7_zero_right {a b : BitVec 64}
    (h : ((a ||| b) &&& 7#64) = 0#64) : (b &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hget := congrArg (fun x : BitVec 64 => x[i]'hi) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hget ⊢
  cases h7 : (7#64 : BitVec 64)[i]'hi <;> simp_all

public theorem mod8_of_and7_eq_zero {x : BitVec 64} (h : (x &&& 7#64) = 0#64) :
    x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

public theorem bv64_and_lo32_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_ushiftRight32_toNat (x : BitVec 64) :
    (x >>> 32#64).toNat = x.toNat / 2 ^ 32 := by
  change (x >>> 32).toNat = x.toNat / 2 ^ 32
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem decodeShiftMode_of_le_one {m : Nat} (hm : m ≤ 1) :
    ∃ mode : ShiftMode, decodeShiftMode m = some mode ∧ shiftModeToNat mode = m := by
  match m with
  | 0 => exact ⟨.linearClamp, rfl, rfl⟩
  | 1 => exact ⟨.catmullLinExtrap, rfl, rfl⟩
  | _ + 2 => exact absurd (Nat.le_of_succ_le_succ hm) (Nat.not_succ_le_zero _)

/-! ## 2. Byte / `array64` Splitting & Rejoining Helpers -/

public theorem bytes_mod8_to_array64 {p : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (hlt : bs.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64),
      bytes64 ws = bs ∧ ws.length * 8 = bs.length ∧ array64 p ws = bytes p bs := by
  have hmul : 8 * (bs.length / 8) = bs.length :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  obtain ⟨ws, hlen, hbytes⟩ := FC.exists_words64 (bs.length / 8) bs hmul.symm
  have hlen8 : 8 * ws.length = bs.length := hlen.symm ▸ hmul
  refine ⟨ws, hbytes, Nat.mul_comm ws.length 8 ▸ hlen8, ?_⟩
  rw [array64_eq_bytes p ws (hlen8.symm ▸ le64_of_lt60 hlt), hbytes]

public theorem array64_hdr8_split {p : BitVec 64} {ws : List (BitVec 64)} (hl : ws.length = 8) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       cell64 (p + 16#64) (ws.getD 2 0#64) ⋆ cell64 (p + 24#64) (ws.getD 3 0#64) ⋆
       cell64 (p + 32#64) (ws.getD 4 0#64) ⋆ cell64 (p + 40#64) (ws.getD 5 0#64) ⋆
       cell64 (p + 48#64) (ws.getD 6 0#64) ⋆ cell64 (p + 56#64) (ws.getD 7 0#64)) := by
  match ws, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    simp only [array64, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, sep_emp, sep_assoc]
    have ha : ∀ a b : BitVec 64, p + a + b = p + (a + b) := fun a b => BitVec.add_assoc p a b
    simp only [ha]; rfl

public theorem array64_hdr8_join (p a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) :
    (cell64 p a0 ⋆ cell64 (p + 8#64) a1 ⋆ cell64 (p + 16#64) a2 ⋆ cell64 (p + 24#64) a3 ⋆
     cell64 (p + 32#64) a4 ⋆ cell64 (p + 40#64) a5 ⋆ cell64 (p + 48#64) a6 ⋆
     cell64 (p + 56#64) a7) =
      array64 p [a0, a1, a2, a3, a4, a5, a6, a7] := by
  have h := array64_hdr8_split (p := p) (ws := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl
  simpa using h.symm

public theorem work_split_hdr_only {workPtr : BitVec 64} {wb : List UInt8}
    (h64 : 64 ≤ wb.length) (hwb60 : wb.length < 2 ^ 60) :
    ∃ hdrWs : List (BitVec 64),
      hdrWs.length = 8 ∧ bytes64 hdrWs = wb.take 64 ∧
      bytes workPtr wb = (array64 workPtr hdrWs ⋆ bytes (workPtr + 64#64) (wb.drop 64)) := by
  have htk : (wb.take 64).length = 64 := List.length_take_of_le h64
  have h1 := eq_append_At workPtr (wb.take 64) (wb.drop 64) (len_take_drop_le64 h64 hwb60)
  rw [List.take_append_drop, htk] at h1
  obtain ⟨hdrWs, hhdrB, hhdrL, hhdrA⟩ :=
    bytes_mod8_to_array64 (p := workPtr) (bs := wb.take 64) (by rw [htk]) (by rw [htk]; decide)
  exact ⟨hdrWs, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) (hhdrL.trans htk), hhdrB,
    by rw [show bytes workPtr wb = (bytes workPtr (wb.take 64) ⋆
      bytes (workPtr + 64#64) (wb.drop 64)) from h1, ← hhdrA]⟩

public theorem work_rejoin_hdr_only {workPtr : BitVec 64} {wb : List UInt8}
    {hdrWs' : List (BitVec 64)} (h64 : 64 ≤ wb.length) (hhdrL : hdrWs'.length = 8)
    (hwb60 : wb.length < 2 ^ 60) :
    let wb' := bytes64 hdrWs' ++ wb.drop 64
    wb'.length = wb.length ∧
    (array64 workPtr hdrWs' ⋆ bytes (workPtr + 64#64) (wb.drop 64)) = bytes workPtr wb' := by
  intro wb'
  have hlenH : (bytes64 hdrWs').length = 64 := by rw [bytes64_length, hhdrL]
  have htot : (bytes64 hdrWs').length + (wb.drop 64).length = wb.length := by
    rw [hlenH, List.length_drop, Nat.add_sub_of_le h64]
  refine ⟨by dsimp only [wb']; rw [List.length_append, htot], ?_⟩
  rw [array64_eq_bytes workPtr hdrWs' (by rw [hhdrL]; decide)]
  have h1 := eq_append_At workPtr (bytes64 hdrWs') (wb.drop 64) (htot.symm ▸ le64_of_lt60 hwb60)
  rw [hlenH] at h1; exact h1.symm

public theorem work_split_hdr_body {workPtr : BitVec 64} {wb : List UInt8} {plen : Nat}
    (hfit : 64 + plen ≤ wb.length) (hplen8 : plen % 8 = 0) (hwb60 : wb.length < 2 ^ 60) :
    ∃ (hdrWs outWs : List (BitVec 64)),
      hdrWs.length = 8 ∧ outWs.length * 8 = plen ∧
      bytes64 hdrWs = wb.take 64 ∧ bytes64 outWs = (wb.drop 64).take plen ∧
      bytes workPtr wb =
        (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs ⋆
          bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen))) := by
  have h64 : 64 ≤ wb.length := Nat.le_trans (Nat.le_add_right 64 plen) hfit
  have htk64 : (wb.take 64).length = 64 := List.length_take_of_le h64
  have hplLe : plen ≤ (wb.drop 64).length := le_drop_of_add_le hfit
  have htkP : ((wb.drop 64).take plen).length = plen := List.length_take_of_le hplLe
  have hdLt : (wb.drop 64).length < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (by rw [List.length_drop]; exact Nat.sub_le _ _) hwb60
  have h1 := eq_append_At workPtr (wb.take 64) (wb.drop 64) (len_take_drop_le64 h64 hwb60)
  rw [List.take_append_drop, htk64] at h1
  have h2 := eq_append_At (workPtr + 64#64) ((wb.drop 64).take plen) ((wb.drop 64).drop plen)
    (len_take_drop_le64 hplLe hdLt)
  rw [List.take_append_drop, htkP, List.drop_drop] at h2
  obtain ⟨hdrWs, hhdrB, hhdrL, hhdrA⟩ :=
    bytes_mod8_to_array64 (p := workPtr) (bs := wb.take 64) (by rw [htk64]) (by rw [htk64]; decide)
  obtain ⟨outWs, houtB, houtL, houtA⟩ :=
    bytes_mod8_to_array64 (p := workPtr + 64#64) (bs := (wb.drop 64).take plen)
      (htkP.symm ▸ hplen8) (htkP.symm ▸ Nat.lt_of_le_of_lt hplLe hdLt)
  refine ⟨hdrWs, outWs, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) (hhdrL.trans htk64),
    houtL.trans htkP, hhdrB, houtB, ?_⟩
  have hsp : bytes workPtr wb =
      (bytes workPtr (wb.take 64) ⋆ (bytes (workPtr + 64#64) ((wb.drop 64).take plen) ⋆
        bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)))) := by
    dsimp only [bytes]; rw [h1, h2, add_ofNat_eq]
  rw [hsp, ← hhdrA, ← houtA, sep_assoc]

public theorem work_rejoin_hdr_body {workPtr : BitVec 64} {wb : List UInt8}
    {hdrWs' outWs' : List (BitVec 64)} {plen : Nat}
    (hfit : 64 + plen ≤ wb.length) (hhdrL : hdrWs'.length = 8)
    (houtL : outWs'.length * 8 = plen) (hwb60 : wb.length < 2 ^ 60) :
    let wb' := bytes64 hdrWs' ++ bytes64 outWs' ++ wb.drop (64 + plen)
    wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdrWs' ∧
    (wb'.drop 64).take plen = bytes64 outWs' ∧
    (array64 workPtr hdrWs' ⋆ array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen))) =
      bytes workPtr wb' := by
  intro wb'
  have hlenH : (bytes64 hdrWs').length = 64 := by rw [bytes64_length, hhdrL]
  have hlenO : (bytes64 outWs').length = plen := by rw [bytes64_length, Nat.mul_comm, houtL]
  have hdropL : (wb.drop (64 + plen)).length = wb.length - (64 + plen) := List.length_drop
  have htot : 64 + plen + (wb.length - (64 + plen)) = wb.length := Nat.add_sub_of_le hfit
  have hpl64 : plen ≤ 2 ^ 64 :=
    le64_of_lt60 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left plen 64) hfit) hwb60)
  have h1le : plen + (wb.length - (64 + plen)) ≤ 2 ^ 64 := by
    have hle : plen + (wb.length - (64 + plen)) ≤ wb.length := by
      conv => rhs; rw [← htot, Nat.add_assoc]
      exact Nat.le_add_left _ 64
    exact le64_of_lt60 (Nat.lt_of_le_of_lt hle hwb60)
  refine ⟨by
      dsimp only [wb']; rw [List.length_append, List.length_append, hdropL, hlenH, hlenO, htot],
    by dsimp only [wb']; rw [List.append_assoc, List.take_left' hlenH],
    by dsimp only [wb']; rw [List.append_assoc, List.drop_left' hlenH, List.take_left' hlenO], ?_⟩
  rw [array64_eq_bytes workPtr hdrWs' (by rw [hhdrL]; decide),
    array64_eq_bytes (workPtr + 64#64) outWs' (by rw [Nat.mul_comm, houtL]; exact hpl64)]
  have h1 := eq_append_At (workPtr + 64#64) (bytes64 outWs') (wb.drop (64 + plen))
    (by rw [hlenO, hdropL]; exact h1le)
  rw [hlenO, add_ofNat_eq] at h1
  have h2 := eq_append_At workPtr (bytes64 hdrWs') (bytes64 outWs' ++ wb.drop (64 + plen))
    (by rw [hlenH, List.length_append, hlenO, hdropL, ← Nat.add_assoc, htot]
        exact le64_of_lt60 hwb60)
  rw [hlenH] at h2; rw [sep_assoc]; dsimp only [bytes]; rw [← h1, ← h2]
  dsimp only [wb']; rw [List.append_assoc]

public theorem array64_split_at' (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) :
    array64 p ws =
      (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  have h1 := array64_append p (ws.take k) (ws.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1
  exact h1

public theorem array64_join_at (p : BitVec 64) (xs ys : List (BitVec 64)) :
    (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (8 * xs.length)) ys) =
      array64 p (xs ++ ys) :=
  (array64_append p xs ys).symm

/-- Re-split `work[0..63]` (8 words) + `outWs` (`≥ 8` words) into:
- `err_pair` (`10` words at `workPtr`, = `hdrWs ++ outWs.take 2`),
- `outWs` mid-header (`6` words at `workPtr + 80#64`),
- `X_out` (`np` words at `workPtr + 128#64`),
- `y_out` (`n` words at `workPtr + 128 + 8*np`),
- `tail_out` (`outWs.drop (8 + np + n)` at `workPtr + 128 + 8*(np + n)`). -/
public theorem work_split_for_apply_vec (workPtr : BitVec 64) (hdrWs outWs : List (BitVec 64))
    (np n : Nat) (hhdrL : hdrWs.length = 8) (houtL : 8 + np + n ≤ outWs.length)
    (hnpLt : np + n < 2 ^ 56) :
    (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs) =
      (array64 workPtr (hdrWs ++ outWs.take 2) ⋆
       array64 (workPtr + 80#64) ((outWs.drop 2).take 6) ⋆
       array64 (workPtr + 128#64) ((outWs.drop 8).take np) ⋆
       array64 (workPtr + BitVec.ofNat 64 (128 + 8 * np)) ((outWs.drop (8 + np)).take n) ⋆
       array64 (workPtr + BitVec.ofNat 64 (128 + 8 * (np + n))) (outWs.drop (8 + np + n))) := by
  have _ := hnpLt
  have h8le : 8 + np ≤ outWs.length := Nat.le_trans (Nat.le_add_right _ n) houtL
  have h8o : 8 ≤ outWs.length := Nat.le_trans (Nat.le_add_right 8 np) h8le
  have h2 := array64_split_at (workPtr + 64#64) outWs 2 (Nat.le_trans (by decide) h8o)
  have h8 := array64_split_at (workPtr + 80#64) (outWs.drop 2) 6 (le_drop_of_add_le h8o)
  have hnp := array64_split_at (workPtr + 128#64) ((outWs.drop 2).drop 6) np
    (by rw [List.drop_drop]; exact le_drop_of_add_le h8le)
  have hn := array64_split_at (workPtr + BitVec.ofNat 64 (128 + 8 * np))
    (((outWs.drop 2).drop 6).drop np) n
    (by rw [List.drop_drop, List.drop_drop, ← Nat.add_assoc]; exact le_drop_of_add_le houtL)
  have ha4 : workPtr + BitVec.ofNat 64 (128 + 8 * np) + BitVec.ofNat 64 (8 * n) =
      workPtr + BitVec.ofNat 64 (128 + 8 * (np + n)) := by
    rw [add_ofNat_eq, Nat.add_assoc, ← Nat.mul_add]
  have h10 : (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (outWs.take 2)) =
      array64 workPtr (hdrWs ++ outWs.take 2) := by
    have h := array64_join_at workPtr hdrWs (outWs.take 2); rw [hhdrL] at h; exact h
  rw [h2, show workPtr + 64#64 + BitVec.ofNat 64 (8 * 2) = workPtr + 80#64 from add_ofNat_eq,
    h8, show workPtr + 80#64 + BitVec.ofNat 64 (8 * 6) = workPtr + 128#64 from add_ofNat_eq,
    hnp, add_ofNat_eq, hn, ha4]
  simp only [List.drop_drop, show 2 + 6 = 8 from rfl]
  rw [← sep_assoc, h10]; simp only [sep_assoc]

public theorem work_rejoin_from_apply_vec (workPtr : BitVec 64)
    (err10 outMid6 outX outY outTail : List (BitVec 64))
    (h10 : err10.length = 10) (h6 : outMid6.length = 6)
    (hnpLt : outX.length + outY.length < 2 ^ 56) :
    let hdrWs' := err10.take 8
    let outWs' := err10.drop 8 ++ outMid6 ++ outX ++ outY ++ outTail
    hdrWs'.length = 8 ∧
    outWs'.length = 8 + outX.length + outY.length + outTail.length ∧
    (array64 workPtr err10 ⋆
     array64 (workPtr + 80#64) outMid6 ⋆
     array64 (workPtr + 128#64) outX ⋆
     array64 (workPtr + BitVec.ofNat 64 (128 + 8 * outX.length)) outY ⋆
     array64 (workPtr + BitVec.ofNat 64 (128 + 8 * (outX.length + outY.length))) outTail) =
      (array64 workPtr hdrWs' ⋆ array64 (workPtr + 64#64) outWs') := by
  intro hdrWs' outWs'
  have hhl : hdrWs'.length = 8 := by dsimp only [hdrWs']; simp [h10]
  have hd2 : (err10.drop 8).length = 2 := by simp [h10]
  have h8 : (err10.drop 8 ++ outMid6).length = 8 := by rw [List.length_append, hd2, h6]
  have h8x : (err10.drop 8 ++ outMid6 ++ outX).length = 8 + outX.length := by
    rw [List.length_append, h8]
  have h8xy : (err10.drop 8 ++ outMid6 ++ outX ++ outY).length = 8 + outX.length + outY.length := by
    rw [List.length_append, h8x]
  have hol : outWs'.length = 8 + outX.length + outY.length + outTail.length := by
    dsimp only [outWs']; rw [List.length_append, h8xy]
  refine ⟨hhl, hol, ?_⟩
  have hsp := work_split_for_apply_vec workPtr hdrWs' outWs' outX.length outY.length hhl
    (hol.symm ▸ Nat.le_add_right _ _) hnpLt
  have he1 : hdrWs' ++ outWs'.take 2 = err10 := by
    dsimp only [hdrWs', outWs']
    have htk : (err10.drop 8 ++ outMid6 ++ outX ++ outY ++ outTail).take 2 = err10.drop 8 := by
      simp only [List.append_assoc]; exact List.take_left' hd2
    rw [htk, List.take_append_drop]
  have he2 : (outWs'.drop 2).take 6 = outMid6 := by
    dsimp only [outWs']; simp only [List.append_assoc]; rw [List.drop_left' hd2, List.take_left' h6]
  have he3 : (outWs'.drop 8).take outX.length = outX := by
    dsimp only [outWs']
    rw [show err10.drop 8 ++ outMid6 ++ outX ++ outY ++ outTail =
      (err10.drop 8 ++ outMid6) ++ (outX ++ (outY ++ outTail)) by simp only [List.append_assoc],
      List.drop_left' h8, List.take_left' rfl]
  have he4 : (outWs'.drop (8 + outX.length)).take outY.length = outY := by
    dsimp only [outWs']
    rw [show err10.drop 8 ++ outMid6 ++ outX ++ outY ++ outTail =
      (err10.drop 8 ++ outMid6 ++ outX) ++ (outY ++ outTail) by simp only [List.append_assoc],
      List.drop_left' h8x, List.take_left' rfl]
  have he5 : outWs'.drop (8 + outX.length + outY.length) = outTail := List.drop_left' h8xy
  rw [he1, he2, he3, he4, he5] at hsp; exact hsp.symm

/-! ## 3. `BWN1` Regularizer / Box / Group Validation Predicates -/

public theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat)) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hexpLt) (Nat.le_of_not_lt hfin)
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hnn
    rw [f64AbsBits_eq_exp_mant, he2047] at hnotLt
    have hm0 : f64Mant b = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hnotLt (Nat.lt_add_of_pos_right hp)
    have hdec := f64_toNat_decomp b
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

public theorem lo_hi_decoded_of_checks {lj hj : BitVec 64}
    (hnl : ¬((9218868437227405312 : BitVec 64).toNat < (lj &&& 9223372036854775807).toNat))
    (hnh : ¬((9218868437227405312 : BitVec 64).toNat < (hj &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d lj hj = true)
    (hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false)
    (hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      optBoundLe loO hiO = true := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso
      have h1 := (fcmpLeaf_eq_pinf_iff ivPInfBits).mpr rfl
      exact Bool.false_ne_true (hlne.symm.trans h1)
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso
      have h1 := (fcmpLeaf_eq_ninf_iff ivNInfBits).mpr rfl
      exact Bool.false_ne_true (hhne.symm.trans h1)
  have hiff := (f64_le_of_lo_hi_bounds hlCases hhCases).mp hle
  cases hdl : decodeLoBound lj with
  | none => rw [hdl] at hiff; cases hiff
  | some loO =>
    cases hdh : decodeHiBound hj with
    | none => rw [hdl, hdh] at hiff; cases hiff
    | some hiO => rw [hdl, hdh] at hiff; exact ⟨loO, hiO, rfl, rfl, hiff⟩

public theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 =>
    exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)) (Nat.not_succ_le_zero _)

public theorem probNonnegVecOk_of_all {pws : List (BitVec 64)} {p off : Nat}
    (h : ∀ j : Fin p,
      f64IsFinite (pws.getD (off + j.val) 0#64) = true ∧
      0 ≤ f64ValRat (pws.getD (off + j.val) 0#64)) :
    probNonnegVecOk pws p off = true :=
  List.all_eq_true.mpr fun j _ => by
    obtain ⟨hf, hnn⟩ := h j; dsimp only; rw [hf, decide_eq_true hnn]; rfl

public theorem probBoxOk_of_all {pws : List (BitVec 64)} {p offLo offHi : Nat}
    (h : ∀ j : Fin p,
      ∃ loO hiO,
        decodeLoBound (pws.getD (offLo + j.val) 0#64) = some loO ∧
        decodeHiBound (pws.getD (offHi + j.val) 0#64) = some hiO ∧
        optBoundLe loO hiO = true) :
    probBoxOk pws p offLo offHi = true :=
  List.all_eq_true.mpr fun j _ => by
    obtain ⟨loO, hiO, hdl, hdh, hle⟩ := h j; rw [hdl, hdh]; exact hle

public theorem probGrpOk_zero (pws : List (BitVec 64)) {p offGp offGk offGw : Nat}
    (hp1 : 1 ≤ p) : probGrpOk pws p 0 offGp offGk offGw = true := by
  unfold probGrpOk probGPtrFn probGKindOpt
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_true]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, by simp⟩, ?_⟩
  refine List.all_eq_true.mpr fun g _ => ?_
  have hg0 : g.val = 0 :=
    Nat.lt_one_iff.mp (by have h := g.isLt; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h)
  simp only [Fin.castSucc, Fin.succ, hg0, Fin.val_castAdd, Option.isSome_some, Bool.and_true]
  exact decide_eq_true hp1

public theorem probGrpOk_pos {pws : List (BitVec 64)} {p ng offGp offGk offGw : Nat}
    (hngPos : 0 < ng)
    (hg0 : getU32Word pws offGp 0 = 0)
    (hgLast : getU32Word pws offGp ng = p)
    (hgAll : ∀ k : Fin ng,
      getU32Word pws offGp k.val < getU32Word pws offGp (k.val + 1) ∧
      getU32Word pws offGk k.val ≤ 2 ∧
      f64IsFinite (pws.getD (offGw + k.val) 0#64) = true ∧
      0 ≤ f64ValRat (pws.getD (offGw + k.val) 0#64)) :
    probGrpOk pws p ng offGp offGk offGw = true := by
  have hnz : (ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hngPos)
  unfold probGrpOk probGPtrFn probGKindOpt
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨by simpa using hg0, by simpa using hgLast⟩, ?_⟩
  refine List.all_eq_true.mpr fun g _ => ?_
  have hglt : g.val < ng := by have := g.isLt; simp [hnz] at this; exact this
  obtain ⟨hlt, hk2, hwf, hwnn⟩ := hgAll ⟨g.val, hglt⟩
  have hkd := decodeBlockKind_isSome_of_le_two hk2
  dsimp only [Fin.castSucc, Fin.succ]
  simp only [Fin.val_castAdd]
  dsimp only at hlt hk2 hwf hwnn hkd
  rw [decide_eq_true hlt, hkd, hwf, decide_eq_true hwnn]; rfl

public theorem prob_grp_split_mem (probPtr : BitVec 64) (pws : List (BitVec 64))
    (offGp wGp wGk ng : Nat) (hlen : offGp + wGp + wGk + ng ≤ pws.length) :
    array64 probPtr pws =
      (array64 probPtr (pws.take offGp) ⋆
       array (t := i32) (probPtr + BitVec.ofNat 64 (8 * offGp))
         (unpackU64ToU32 ((pws.drop offGp).take wGp)) ⋆
       array (t := i32) (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp)))
         (unpackU64ToU32 ((pws.drop (offGp + wGp)).take wGk)) ⋆
       array64 (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp + wGk)))
         ((pws.drop (offGp + wGp + wGk)).take ng) ⋆
       array64 (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp + wGk + ng)))
         (pws.drop (offGp + wGp + wGk + ng))) := by
  have h3le : offGp + wGp + wGk ≤ pws.length := Nat.le_trans (Nat.le_add_right _ ng) hlen
  have h2le : offGp + wGp ≤ pws.length := Nat.le_trans (Nat.le_add_right _ wGk) h3le
  have h1le : offGp ≤ pws.length := Nat.le_trans (Nat.le_add_right _ wGp) h2le
  have h1 := array64_split_at' probPtr pws offGp h1le
  have h2 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * offGp)) (pws.drop offGp) wGp
    (le_drop_of_add_le h2le)
  have ha : ∀ a b : Nat,
      probPtr + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        probPtr + BitVec.ofNat 64 (8 * (a + b)) := fun a b => by rw [add_ofNat_eq, ← Nat.mul_add]
  have h3 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp)))
    ((pws.drop offGp).drop wGp) wGk (by rw [List.drop_drop]; exact le_drop_of_add_le h3le)
  have h4 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp + wGk)))
    (((pws.drop offGp).drop wGp).drop wGk) ng
    (by rw [List.drop_drop, List.drop_drop, ← Nat.add_assoc]; exact le_drop_of_add_le hlen)
  rw [h1, h2, ha, h3, ha, h4, ha]; simp only [List.drop_drop, sep_assoc]
  rw [array64_eq_array_i32_unpack (probPtr + BitVec.ofNat 64 (8 * offGp)),
    array64_eq_array_i32_unpack (probPtr + BitVec.ofNat 64 (8 * (offGp + wGp)))]

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntryHelpers
