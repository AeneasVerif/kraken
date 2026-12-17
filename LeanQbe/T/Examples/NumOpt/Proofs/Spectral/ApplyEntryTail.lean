/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.ApplyEntryTail`: Loop & Tail WP for `bwen_spectral_apply_banded_bytes`

Helper framing lemmas, witness assembly, `apply_s6_exit_wp`, and `apply_s6_wp` (the `col < p`
column loop and final `y` apply + certificate emission) for `bwen_spectral_apply_banded_bytes`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Byte/Word Slice, Framing, & Witness Assembly Helpers -/

public theorem bytes_mod8_to_array64 {p : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (hlt : bs.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64),
      bytes64 ws = bs ∧ ws.length * 8 = bs.length ∧ array64 p ws = bytes p bs := by
  obtain ⟨ws, hlen, hbytes⟩ := FC.exists_words64 (bs.length / 8) bs (by omega)
  refine ⟨ws, hbytes, by omega, ?_⟩
  rw [array64_eq_bytes p ws (by omega), hbytes]

public theorem work_split_hdr_body {workPtr : BitVec 64} {wb : List UInt8} {plen : Nat}
    (hfit : 64 + plen ≤ wb.length) (hplen8 : plen % 8 = 0) (hwb60 : wb.length < 2 ^ 60) :
    ∃ (hdrWs outWs : List (BitVec 64)),
      hdrWs.length = 8 ∧ outWs.length * 8 = plen ∧
      bytes64 hdrWs = wb.take 64 ∧ bytes64 outWs = (wb.drop 64).take plen ∧
      bytes workPtr wb =
        (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs ⋆
          bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen))) := by
  have h1 := eq_append_At workPtr (wb.take 64) (wb.drop 64) (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at h1
  have h2 := eq_append_At (workPtr + 64#64) ((wb.drop 64).take plen) ((wb.drop 64).drop plen)
    (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop] at h2
  obtain ⟨hdrWs, hhdrB, hhdrL, hhdrA⟩ :=
    bytes_mod8_to_array64 (p := workPtr) (bs := wb.take 64)
      (by rw [List.length_take_of_le (by omega)]) (by rw [List.length_take_of_le (by omega)]; omega)
  obtain ⟨outWs, houtB, houtL, houtA⟩ :=
    bytes_mod8_to_array64 (p := workPtr + 64#64) (bs := (wb.drop 64).take plen)
      (by rw [List.length_take_of_le (by simp; omega)]; exact hplen8)
      (by rw [List.length_take_of_le (by simp; omega)]; omega)
  have haddr : workPtr + 64#64 + BitVec.ofNat 64 plen = workPtr + BitVec.ofNat 64 (64 + plen) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hdrWs, outWs, by rw [List.length_take_of_le (by omega)] at hhdrL; omega,
    by rw [List.length_take_of_le (by simp; omega)] at houtL; exact houtL, hhdrB, houtB, ?_⟩
  change bytes workPtr wb = _; dsimp only [bytes]; rw [h1, h2, haddr]
  change (bytes workPtr (wb.take 64) ⋆
    (bytes (workPtr + 64#64) ((wb.drop 64).take plen) ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)))) = _
  rw [← hhdrA, ← houtA]
  change (array64 workPtr hdrWs ⋆ (array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)))) =
    (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)))
  fperm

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
  have hlenO : (bytes64 outWs').length = plen := by rw [bytes64_length]; omega
  have hdropL : (wb.drop (64 + plen)).length = wb.length - (64 + plen) := List.length_drop
  have haddr : workPtr + 64#64 + BitVec.ofNat 64 plen = workPtr + BitVec.ofNat 64 (64 + plen) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by
      dsimp only [wb']
      rw [List.length_append, List.length_append, hdropL, hlenH, hlenO]; omega,
    by dsimp only [wb']; rw [List.append_assoc, List.take_left' hlenH],
    by dsimp only [wb']; rw [List.append_assoc, List.drop_left' hlenH, List.take_left' hlenO], ?_⟩
  rw [array64_eq_bytes workPtr hdrWs' (by omega),
    array64_eq_bytes (workPtr + 64#64) outWs' (by omega)]
  have h1 := eq_append_At (workPtr + 64#64) (bytes64 outWs') (wb.drop (64 + plen))
    (by rw [hlenO, hdropL]; omega)
  rw [hlenO, haddr] at h1
  have h2 := eq_append_At workPtr (bytes64 hdrWs') (bytes64 outWs' ++ wb.drop (64 + plen))
    (by rw [List.length_append, hlenH, hlenO, hdropL]; omega)
  rw [hlenH] at h2
  have hassoc : (bytes workPtr (bytes64 hdrWs') ⋆ bytes (workPtr + 64#64) (bytes64 outWs') ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen))) =
    (bytes workPtr (bytes64 hdrWs') ⋆ (bytes (workPtr + 64#64) (bytes64 outWs') ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)))) := by fperm
  rw [hassoc]; dsimp only [bytes]; rw [← h1, ← h2]; dsimp only [wb']; rw [List.append_assoc]

public theorem work_split_hdr_only {workPtr : BitVec 64} {wb : List UInt8}
    (hfit : 64 ≤ wb.length) (hwb60 : wb.length < 2 ^ 60) :
    ∃ hdrWs : List (BitVec 64),
      hdrWs.length = 8 ∧ bytes64 hdrWs = wb.take 64 ∧
      bytes workPtr wb = (array64 workPtr hdrWs ⋆ bytes (workPtr + 64#64) (wb.drop 64)) := by
  have h1 := eq_append_At workPtr (wb.take 64) (wb.drop 64) (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at h1
  obtain ⟨hdrWs, hhdrB, hhdrL, hhdrA⟩ :=
    bytes_mod8_to_array64 (p := workPtr) (bs := wb.take 64)
      (by rw [List.length_take_of_le (by omega)]) (by rw [List.length_take_of_le (by omega)]; omega)
  refine ⟨hdrWs, by rw [List.length_take_of_le (by omega)] at hhdrL; omega, hhdrB, ?_⟩
  dsimp only [bytes]; rw [h1]; change (bytes workPtr (wb.take 64) ⋆ _) = _; rw [← hhdrA]

public theorem work_rejoin_hdr_only {workPtr : BitVec 64} {wb : List UInt8}
    {hdrWs' : List (BitVec 64)} (hfit : 64 ≤ wb.length) (hhdrL : hdrWs'.length = 8)
    (hwb60 : wb.length < 2 ^ 60) :
    let wb' := bytes64 hdrWs' ++ wb.drop 64
    wb'.length = wb.length ∧
    (array64 workPtr hdrWs' ⋆ bytes (workPtr + 64#64) (wb.drop 64)) = bytes workPtr wb' := by
  intro wb'
  have hlenH : (bytes64 hdrWs').length = 64 := by rw [bytes64_length, hhdrL]
  have hdropL : (wb.drop 64).length = wb.length - 64 := List.length_drop
  refine ⟨by dsimp only [wb']; rw [List.length_append, hdropL, hlenH]; omega, ?_⟩
  rw [array64_eq_bytes workPtr hdrWs' (by omega)]
  have h1 := eq_append_At workPtr (bytes64 hdrWs') (wb.drop 64) (by rw [hlenH, hdropL]; omega)
  rw [hlenH] at h1; exact h1.symm

public theorem ret0_of_hdr_body {probPtr condPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {hdrWs' outWs' : List (BitVec 64)} {plen : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hfit : 64 + plen ≤ wb.length) (houtL : outWs'.length * 8 = plen) (hwb60 : wb.length < 2 ^ 60)
    (hm : (bytes probPtr pb ⋆ bytes condPtr cb ⋆ array64 workPtr hdrWs' ⋆
      array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)) ⋆ R) m)
    (hhdrL : hdrWs'.length = 8)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    Q (0#64, ()) m := by
  obtain ⟨hlen, _, _, hjoin⟩ := work_rejoin_hdr_body hfit hhdrL houtL hwb60 (workPtr := workPtr)
  refine hQ 0#64 (bytes64 hdrWs' ++ bytes64 outWs' ++ wb.drop (64 + plen)) m hlen
    (Or.inl rfl) ?_ (fun h => absurd h (by decide))
  rw [← hjoin]; exact sep_cast hm (by fperm)

public theorem array64_hdr8_split {p : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 8) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       cell64 (p + 16#64) (ws.getD 2 0#64) ⋆ cell64 (p + 24#64) (ws.getD 3 0#64) ⋆
       cell64 (p + 32#64) (ws.getD 4 0#64) ⋆ cell64 (p + 40#64) (ws.getD 5 0#64) ⋆
       cell64 (p + 48#64) (ws.getD 6 0#64) ⋆ cell64 (p + 56#64) (ws.getD 7 0#64)) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at h <;>
    try omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, array64_cons, array64_nil, sep_emp]
  have ha1 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : p + 32#64 + 8 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : p + 40#64 + 8 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : p + 48#64 + 8 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3, ha4, ha5, ha6]; fperm

public theorem array64_hdr8_join (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
     cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
     cell64 (p + 56#64) w7) =
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have h := array64_hdr8_split (p := p) (ws := [w0, w1, w2, w3, w4, w5, w6, w7]) rfl
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] using h.symm

public theorem mod8_of_and7_eq_zero {x : BitVec 64} (h : (x &&& 7#64) = 0#64) :
    x.toNat % 8 = 0 := by
  have h1 : (x &&& 7#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and] at h1
  change x.toNat &&& (2 ^ 3 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

public theorem bv64_or_and7_zero_right {a b : BitVec 64} (h : ((a ||| b) &&& 7#64) = 0#64) :
    (b &&& 7#64) = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp only [hb, h7,
    Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false] at hi' ⊢
  exact hi'

public theorem spc1_valid_dims_of_ne_zero {n b : Nat} {flags : BitVec 64}
    (h : spc1CondBytesSize n b flags ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ b ≤ spcMaxBw ∧ b < n ∧ (flags &&& ~~~7#64) = 0#64 := by
  unfold spc1CondBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hnot
    exact ⟨by omega, by omega, by omega, by omega, Classical.byContradiction hnot.2⟩

public theorem spc1CondBytesSize_eq_of_valid {n b : Nat} {flags : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw) (hbn : b < n)
    (hfl : (flags &&& ~~~7#64) = 0#64) :
    spc1CondBytesSize n b flags =
      spc1HdrBytes + (b + 1) * n * 8 +
        (if spcHasWeights flags then n * 8 else 0) +
        (if spcHasNormalM flags then (b + 1) * n * 8 else 0) := by
  unfold spc1CondBytesSize
  have hcond : (n == 0 || n > bwenMaxDim || b > spcMaxBw || b ≥ n ||
      (flags &&& ~~~7#64) != 0#64) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hfl⟩
  rw [ite_eq_right (by rw [hcond]; exact Bool.false_ne_true)]

public theorem bwenProb_valid_dims_of_ne_zero {n p ng : Nat}
    (h : bwenProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    omega

public theorem cond_split_sections {condPtr : BitVec 64} {cws : List (BitVec 64)}
    {n b : Nat} {flags : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw) (hbn : b < n)
    (hfl : (flags &&& ~~~7#64) = 0#64)
    (hlen : cws.length * 8 = spc1CondBytesSize n b flags) :
    let bandN := (b + 1) * n
    let lws := (cws.drop 8).take bandN
    let offW := 8 + bandN
    let wws := (cws.drop offW).take n
    let offM := offW + if spcHasWeights flags then n else 0
    let mws := (cws.drop offM).take bandN
    8 ≤ cws.length ∧ lws.length = bandN ∧
    (spcHasWeights flags = true → wws.length = n) ∧
    (spcHasNormalM flags = true → mws.length = bandN) ∧
    array64 condPtr cws =
      (array64 condPtr (cws.take 8) ⋆ array64 (condPtr + 64#64) lws ⋆
        (if spcHasWeights flags then array64 (condPtr + BitVec.ofNat 64 (8 * offW)) wws else emp) ⋆
        (if spcHasNormalM flags then
          array64 (condPtr + BitVec.ofNat 64 (8 * offM)) mws else emp)) := by
  have hsz := spc1CondBytesSize_eq_of_valid hn1 hnM hbM hbn hfl
  rw [hsz] at hlen; unfold spc1HdrBytes at hlen
  have hcwLen : cws.length =
      8 + (b + 1) * n + (if spcHasWeights flags then n else 0) +
        (if spcHasNormalM flags then (b + 1) * n else 0) := by
    cases hw : spcHasWeights flags <;> cases hm : spcHasNormalM flags <;>
      simp only [hw, hm, Bool.false_eq_true, ↓reduceIte] at hlen ⊢ <;> omega
  have hbn_lt : (b + 1) * n ≤ 65 * 1048576 := by
    unfold bwenMaxDim at hnM; unfold spcMaxBw at hbM; exact Nat.mul_le_mul (by omega) hnM
  dsimp only
  refine ⟨by omega, by rw [List.length_take, List.length_drop]; omega,
    fun hw => by rw [List.length_take, List.length_drop, hcwLen, hw]; simp only [↓reduceIte]; omega,
    fun hm => by
      rw [List.length_take, List.length_drop, hcwLen, hm]; simp only [↓reduceIte]; omega, ?_⟩
  have h1 := array64_split_at condPtr cws 8 (by omega)
  have h2 := array64_split_at (condPtr + 64#64) (cws.drop 8) ((b + 1) * n)
    (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at h2
  have haddr1 : condPtr + 64#64 + BitVec.ofNat 64 (8 * ((b + 1) * n)) =
      condPtr + BitVec.ofNat 64 (8 * (8 + (b + 1) * n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [haddr1] at h2; rw [h1, h2]
  cases hw : spcHasWeights flags <;> cases hm : spcHasNormalM flags
  · simp only [hw, hm, Bool.false_eq_true, ↓reduceIte] at hcwLen ⊢
    have hemp : cws.drop (8 + (b + 1) * n) = [] := by rw [List.drop_eq_nil_iff]; omega
    rw [hemp, array64_nil]; fperm
  · simp only [hw, hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcwLen ⊢
    have htk : (cws.drop (8 + (b + 1) * n)).take ((b + 1) * n) = cws.drop (8 + (b + 1) * n) := by
      rw [List.take_of_length_le]; rw [List.length_drop]; omega
    rw [htk]; fperm
  · simp only [hw, hm, Bool.false_eq_true, ↓reduceIte] at hcwLen ⊢
    have htk : (cws.drop (8 + (b + 1) * n)).take n = cws.drop (8 + (b + 1) * n) := by
      rw [List.take_of_length_le]; rw [List.length_drop]; omega
    rw [htk]; fperm
  · simp only [hw, hm, ↓reduceIte] at hcwLen ⊢
    have h3 := array64_split_at (condPtr + BitVec.ofNat 64 (8 * (8 + (b + 1) * n)))
      (cws.drop (8 + (b + 1) * n)) n (by rw [List.length_drop]; omega)
    rw [List.drop_drop] at h3
    have haddr2 : condPtr + BitVec.ofNat 64 (8 * (8 + (b + 1) * n)) + BitVec.ofNat 64 (8 * n) =
        condPtr + BitVec.ofNat 64 (8 * (8 + (b + 1) * n + n)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      unfold bwenMaxDim at hnM
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have htkM : (cws.drop (8 + (b + 1) * n + n)).take ((b + 1) * n) =
        cws.drop (8 + (b + 1) * n + n) := by
      rw [List.take_of_length_le]; rw [List.length_drop]; omega
    rw [haddr2] at h3; rw [h3, htkM]; fperm

private theorem array64_col_split {base : BitVec 64} {ws : List (BitVec 64)}
    {n p : Nat} {colBV nBV : BitVec 64}
    (hlen : ws.length = n * p) (hcol : colBV.toNat < p) (hnEq : nBV.toNat = n)
    (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) :
    array64 base ws =
      (array64 (base + colBV * nBV * 8#64) ((ws.drop (colBV.toNat * n)).take n) ⋆
        (array64 base (ws.take (colBV.toNat * n)) ⋆
          array64 (base + colBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((ws.drop (colBV.toNat * n)).drop n))) := by
  have hcn : colBV.toNat * n ≤ n * p := by
    rw [Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hcol)
  have hcn1 : colBV.toNat * n + n ≤ n * p := by
    have : colBV.toNat * n + n = (colBV.toNat + 1) * n := (Nat.succ_mul _ _).symm
    rw [this, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n hcol
  have hnp : n * p ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  unfold bwenMaxDim at hnM hpM hnp
  have haddr : base + BitVec.ofNat 64 (8 * (colBV.toNat * n)) = base + colBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_split_at base ws (colBV.toNat * n) (by omega),
    array64_split_at (base + BitVec.ofNat 64 (8 * (colBV.toNat * n)))
      (ws.drop (colBV.toNat * n)) n (by rw [List.length_drop]; omega), haddr]
  fperm

private theorem col_replace_getD {ws colNew : List (BitVec 64)} {n p col : Nat}
    (hlen : ws.length = n * p) (hcol : col < p) (hnewL : colNew.length = n) :
    let ws' := ws.take (col * n) ++ colNew ++ (ws.drop (col * n)).drop n
    ws'.length = n * p ∧
    (∀ i : Fin n, ws'.getD (col * n + i.val) 0#64 = colNew.getD i.val 0#64) ∧
    (∀ (j : Nat) (i : Fin n), j < col →
      ws'.getD (j * n + i.val) 0#64 = ws.getD (j * n + i.val) 0#64) := by
  have hcn : col * n ≤ n * p := by
    rw [Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hcol)
  have hcn1 : col * n + n ≤ n * p := by
    have : col * n + n = (col + 1) * n := (Nat.succ_mul _ _).symm
    rw [this, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n hcol
  have htkL : (ws.take (col * n)).length = col * n := List.length_take_of_le (by omega)
  dsimp only
  refine ⟨by rw [List.length_append, List.length_append, List.length_drop, List.length_drop,
    htkL, hnewL]; omega, fun i => ?_, fun j i hj => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_append, htkL, hnewL]; omega),
      List.getElem?_append_right (by rw [htkL]; omega), htkL, Nat.add_sub_cancel_left]
  · have hlt : j * n + i.val < col * n := by
      have h1 : (j + 1) * n ≤ col * n := Nat.mul_le_mul_right n hj
      rw [Nat.succ_mul] at h1; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_append, htkL]; omega),
      List.getElem?_append_left (by rw [htkL]; omega), List.getElem?_take_of_lt hlt]

public theorem prob_split_hdr_xy_tail {base : BitVec 64} {ws : List (BitVec 64)}
    {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hlen : ws.length * 8 = bwenProbBytesSize n p ng) :
    let xWs := (ws.drop 8).take (n * p)
    let yWs := (ws.drop (8 + n * p)).take n
    let tailWs := ws.drop (8 + n * p + n)
    8 + n * p + n ≤ ws.length ∧ xWs.length = n * p ∧ yWs.length = n ∧
    array64 base ws =
      (array64 base (ws.take 8) ⋆ array64 (base + 64#64) xWs ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + n * p))) yWs ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + n * p + n))) tailWs) := by
  have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng
  have hnp : n * p ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  unfold bwenMaxDim at hnM hpM hnp
  have hge : 8 + n * p + n ≤ ws.length := by
    rw [hsz] at hlen; unfold bwenWireHdrBytes at hlen; split at hlen <;> omega
  dsimp only
  refine ⟨hge, by rw [List.length_take, List.length_drop]; omega,
    by rw [List.length_take, List.length_drop]; omega, ?_⟩
  have h1 := array64_split_at base ws 8 (by omega)
  have h2 := array64_split_at (base + 64#64) (ws.drop 8) (n * p)
    (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at h2
  have h3 := array64_split_at (base + 64#64 + BitVec.ofNat 64 (8 * (n * p)))
    (ws.drop (8 + n * p)) n (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at h3
  have ha1 : base + 64#64 + BitVec.ofNat 64 (8 * (n * p)) =
      base + BitVec.ofNat 64 (8 * (8 + n * p)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha2 : base + BitVec.ofNat 64 (8 * (8 + n * p)) + BitVec.ofNat 64 (8 * n) =
      base + BitVec.ofNat 64 (8 * (8 + n * p + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ha1] at h2 h3; rw [ha2] at h3; rw [h1, h2, h3]; fperm

private theorem apply_rejoin_prob {base : BitVec 64} {hdrWs xWs yWs tailWs : List (BitVec 64)}
    {n p : Nat} (hhL : hdrWs.length = 8) (hxL : xWs.length = n * p) (hyL : yWs.length = n)
    (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) :
    let ws' := hdrWs ++ xWs ++ yWs ++ tailWs
    ws'.take 8 = hdrWs ∧ ws'.drop (8 + n * p + n) = tailWs ∧
    (∀ (i : Fin n) (j : Fin p), ws'.getD (8 + j.val * n + i.val) 0#64 =
      xWs.getD (j.val * n + i.val) 0#64) ∧
    (∀ i : Fin n, ws'.getD (8 + n * p + i.val) 0#64 = yWs.getD i.val 0#64) ∧
    (array64 base hdrWs ⋆ array64 (base + 64#64) xWs ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + n * p))) yWs ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + n * p + n))) tailWs) =
      array64 base ws' := by
  have hnp : n * p ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  unfold bwenMaxDim at hnM hpM hnp
  dsimp only
  refine ⟨?_, ?_, fun i j => ?_, fun i => ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_left' hhL]
  · have hlen3 : (hdrWs ++ xWs ++ yWs).length = 8 + n * p + n := by
      rw [List.length_append, List.length_append, hhL, hxL, hyL]
    rw [List.drop_left' hlen3]
  · have hlt : j.val * n + i.val < n * p := by
      have h1 : (j.val + 1) * n ≤ p * n := Nat.mul_le_mul_right n j.isLt
      rw [Nat.succ_mul, Nat.mul_comm p n] at h1; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left
        (by rw [List.length_append, List.length_append, hhL, hxL, hyL]; omega),
      List.getElem?_append_left (by rw [List.length_append, hhL, hxL]; omega),
      List.getElem?_append_right (by rw [hhL]; omega), hhL]
    rw [show 8 + j.val * n + i.val - 8 = j.val * n + i.val by omega]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left
        (by rw [List.length_append, List.length_append, hhL, hxL, hyL]; omega),
      List.getElem?_append_right (by rw [List.length_append, hhL, hxL]; omega),
      List.length_append, hhL, hxL, Nat.add_sub_cancel_left]
  · rw [array64_append, array64_append, array64_append]
    simp only [List.length_append, hhL, hxL, hyL]

private theorem frobSq_eq_col_foldl {n p : Nat} (E : Mat n p) :
    frobSq E = (List.range p).foldl (fun acc c =>
      acc + if hc : c < p then normSq (fun i : Fin n => E i ⟨c, hc⟩) else 0) 0 := by
  unfold frobSq; rw [finSum_comm]
  refine finSum_eq_foldl_range _ _ fun j => ?_
  rw [dite_eq_left j.isLt]; rfl

/-! ## 2. Sub-Expression Anchors & Shared Error-Exit Lemma -/

c0_subexpr! applyS1 from bwen_spectral_apply_banded_bytes_body at
  [to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! applyS2 from applyS1 at
  [after_call "bwen_sc_prob_bytes_size", to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! applyS3 from applyS2 at
  [after_call "bwen_sc_cond_bytes_size", to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! applyS4 from applyS3 at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! applyS5 from applyS4 at [to_group 1, body 0]

c0_subexpr! applyS6 from applyS5 at
  [to_group 1, body 0, after_call "bwen_sc_validate_and_copy_tail", to_jnz 1, jnzT]

private c0_subexpr! applyS6Exit from applyS6 at [to_group 1, body 0, to_jnz 1, jnzF]

c0_subexpr! applyErrBlock from bwen_spectral_apply_banded_bytes_body at
  [to_group 1, body 0]

private c0_subexpr! applyErr5 from applyS6Exit at
  [after_call "bwen_sc_apply_vec_banded", to_jnz 1, jnzF]

private c0_subexpr! applyErr5Fin from applyS6Exit at
  [after_call "bwen_sc_apply_vec_banded", to_jnz 1, jnzT,
   after_call "f64_sqrt_hi", after_call "f64_sqrt_hi", to_group 1, body 0]

private c0_subexpr! applyErr5Col from applyS6 at
  [to_group 1, body 0, to_jnz 1, jnzT, after_call "bwen_sc_apply_vec_banded", to_jnz 1, jnzF]

private c0_subexpr! applyRet1 from applyS6Exit at
  [after_call "bwen_sc_apply_vec_banded", to_jnz 1, jnzT,
   after_call "f64_sqrt_hi", after_call "f64_sqrt_hi", to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT]

private theorem wp_ret1_cells {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr plen cholHiBit axHi ayHi maxRow' w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 workPtr w0 ⋆ cell64 (workPtr + 8#64) w1 ⋆
      cell64 (workPtr + 16#64) w2 ⋆ cell64 (workPtr + 24#64) w3 ⋆
      cell64 (workPtr + 32#64) w4 ⋆ cell64 (workPtr + 40#64) w5 ⋆
      cell64 (workPtr + 48#64) w6 ⋆ cell64 (workPtr + 56#64) w7 ⋆ R) m)
    (hQ : ∀ m' : Mem 64,
      (array64 workPtr [1#64, cholHiBit, axHi, ayHi, 0#64, 64#64, plen, maxRow'] ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (applyRet1 plen workPtr cholHiBit maxRow' axHi ayHi) m := by
  unfold applyRet1
  sym =>
    fsteps
    tactic =>
      rw [← array64_hdr8_join]
      exact sep_cast (by assumption) (by fperm)

private theorem ret0_of_err_cells {probPtr condPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} {outWs' : List (BitVec 64)}
    {plen : Nat} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hfit : 64 + plen ≤ wb.length) (houtL : outWs'.length * 8 = plen) (hwb60 : wb.length < 2 ^ 60)
    (hm : (cell64 workPtr w0 ⋆ cell64 (workPtr + 8#64) w1 ⋆
      cell64 (workPtr + 16#64) w2 ⋆ cell64 (workPtr + 24#64) w3 ⋆
      cell64 (workPtr + 32#64) w4 ⋆ cell64 (workPtr + 40#64) w5 ⋆
      cell64 (workPtr + 48#64) w6 ⋆ cell64 (workPtr + 56#64) w7 ⋆
      bytes probPtr pb ⋆ bytes condPtr cb ⋆ array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    Q (0#64, ()) m := by
  have hmJ : (bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + plen)) (wb.drop (64 + plen)) ⋆ R) m := by
    rw [← array64_hdr8_join]; exact sep_cast hm (by fperm)
  exact ret0_of_hdr_body hfit houtL hwb60 hmJ rfl hQ

private theorem wp_err5_cells {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {pb cb wb : List UInt8} {outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (houtL : outWs.length * 8 = pb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (cell64 workPtr w0 ⋆ cell64 (workPtr + 8#64) w1 ⋆
      cell64 (workPtr + 16#64) w2 ⋆ cell64 (workPtr + 24#64) w3 ⋆
      cell64 (workPtr + 32#64) w4 ⋆ cell64 (workPtr + 40#64) w5 ⋆
      cell64 (workPtr + 48#64) w6 ⋆ cell64 (workPtr + 56#64) w7 ⋆
      bytes probPtr pb ⋆ bytes condPtr cb ⋆ array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr5 workPtr wlen) m := by
  unfold applyErr5
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0#64) hworkNe
      | (have hltW : wlen.toNat < 64 := by assumption; omega)
      | exact absurd hworkAl (by assumption)
      | exact ret0_of_err_cells hfit houtL hwb60 (sep_cast (by assumption) (by fperm)) hQ

private theorem wp_err5fin_cells {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {pb cb wb : List UInt8} {outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (houtL : outWs.length * 8 = pb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (cell64 workPtr w0 ⋆ cell64 (workPtr + 8#64) w1 ⋆
      cell64 (workPtr + 16#64) w2 ⋆ cell64 (workPtr + 24#64) w3 ⋆
      cell64 (workPtr + 32#64) w4 ⋆ cell64 (workPtr + 40#64) w5 ⋆
      cell64 (workPtr + 48#64) w6 ⋆ cell64 (workPtr + 56#64) w7 ⋆
      bytes probPtr pb ⋆ bytes condPtr cb ⋆ array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr5Fin workPtr wlen) m :=
  wp_err5_cells hworkNe hworkAl hwl hfit houtL hwb60 hm hQ

private theorem wp_err5col_cells {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {pb cb wb : List UInt8} {outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (houtL : outWs.length * 8 = pb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (cell64 workPtr w0 ⋆ cell64 (workPtr + 8#64) w1 ⋆
      cell64 (workPtr + 16#64) w2 ⋆ cell64 (workPtr + 24#64) w3 ⋆
      cell64 (workPtr + 32#64) w4 ⋆ cell64 (workPtr + 40#64) w5 ⋆
      cell64 (workPtr + 48#64) w6 ⋆ cell64 (workPtr + 56#64) w7 ⋆
      bytes probPtr pb ⋆ bytes condPtr cb ⋆ array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr5Col workPtr wlen) m :=
  wp_err5_cells hworkNe hworkAl hwl hfit houtL hwb60 hm hQ

/-- Reusable `< 10ms` WP proof for ANY inlined `bwen_sc_write_err(work, wlen, code); return 0`
when `work != 0`, `64 + plen ≤ wb.length`, and `work &&& 7 = 0`! -/
public theorem wp_err_hdr_body {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErrBlock workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold applyErrBlock
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0#64) hworkNe
      | (have hltW : wlen.toNat < 64 := by assumption; omega)
      | exact absurd hworkAl (by assumption)
      | exact ret0_of_err_cells hfit houtL hwb60 (sep_cast (by assumption) (by fperm)) hQ

/-! ## 3. Pure Witness Assembly & Modular `applyS6`..`applyS1` WP Proofs -/

private theorem assemble_apply_witness
    {pb cb wb : List UInt8} {pws cws outWs xOutCur yOut' lws wws mws : List (BitVec 64)}
    {plen nAndB cflags capBit tolBit cholHiBit xErrSq yErrSq axHi ayHi maxE maxRow' wPtr :
      BitVec 64}
    {n p ng b : Nat}
    (hpl : plen.toNat = pb.length) (hfit : 64 + pb.length ≤ wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hpwsL : pws.length * 8 = bwenProbBytesSize n p ng)
    (hpLenEq : pb.length = bwenProbBytesSize n p ng)
    (houtWsL : outWs.length = pws.length)
    (hxCurL : xOutCur.length = n * p) (hyOut'Ln : yOut'.length = n)
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim)
    (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hbM : b ≤ spcMaxBw) (hbn : b < n)
    (hnAndBEq : (nAndB &&& 0xFFFFFFFF#64).toNat = n ∧ (nAndB >>> 32#64).toNat = b)
    (hwPtrIff : (wPtr != 0#64) = spcHasWeights cflags)
    (hmagP : pws.getD 0 0#64 = bwenWireMagic) (hverP : pws.getD 1 0#64 = bwenWireVersion)
    (hnP : (pws.getD 2 0#64).toNat = n) (hpP : (pws.getD 3 0#64).toNat = p)
    (hngP : (pws.getD 4 0#64).toNat = ng) (hflP : pws.getD 5 0#64 = 0#64)
    (htotP : (pws.getD 7 0#64).toNat = bwenProbBytesSize n p ng)
    (htailLp : probNonnegVecOk pws p (8 + n * p + n) = true)
    (htailLn : probNonnegVecOk pws p (8 + n * p + n + p) = true)
    (htailRho : probNonnegVecOk pws p (8 + n * p + n + p + p) = true)
    (htailBox : probBoxOk pws p (8 + n * p + n + p + p + p) (8 + n * p + n + p + p + p + p) = true)
    (htailGrp : probGrpOk pws p ng
      (8 + n * p + n + p + p + p + p + p)
      (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
      (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8) = true)
    (hhdrCopy : outWs.take 8 = pws.take 8)
    (htailCopy : outWs.drop (8 + n * p + n) = pws.drop (8 + n * p + n))
    (hcLen8 : 8 ≤ cws.length)
    (hc0 : cws.getD 0 0#64 = spc1WireMagic) (hc1 : cws.getD 1 0#64 = spc1WireVersion)
    (hc2 : (cws.getD 2 0#64).toNat = n) (hc3 : (cws.getD 3 0#64).toNat = b)
    (hc4 : cws.getD 4 0#64 = cflags) (hc5 : cws.getD 5 0#64 = capBit)
    (hc6 : cws.getD 6 0#64 = tolBit)
    (hcSz : spc1CondBytesSize n b cflags = cb.length)
    (hc7 : (cws.getD 7 0#64).toNat = cb.length)
    (hlwsEq : lws = (cws.drop 8).take ((b + 1) * n))
    (hlwsL : lws.length = (b + 1) * n)
    (hlFin : ∀ k : Fin ((b + 1) * n), f64IsFinite (lws.getD k.val 0#64) = true)
    (hwwsInfo : spcHasWeights cflags = true →
      wws = (cws.drop (8 + (b + 1) * n)).take n ∧ wws.length = n ∧
      (∀ i : Fin n, f64IsFinite (wws.getD i.val 0#64) = true))
    (hnoCap : spcHasWeights cflags = false → spcHasCheckCap cflags = false)
    (hmwsInfo : spcHasNormalM cflags = true →
      let offM := 8 + (b + 1) * n + if spcHasWeights cflags then n else 0
      mws = (cws.drop offM).take ((b + 1) * n) ∧ mws.length = (b + 1) * n ∧
      (∀ k : Fin ((b + 1) * n), f64IsFinite (mws.getD k.val 0#64) = true))
    (hWCap : WeightsCapValid (decodeDiagWeights n (spcHasWeights cflags) wws)
      (spcHasCheckCap cflags) (f64ValRat (scEffCapBits capBit)))
    (hCholFin : f64IsFinite cholHiBit = true ∧ 0 ≤ f64ValRat cholHiBit)
    (hCholOk : spcHasNormalM cflags = true →
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin n, 0 ≤ (decodeLowerBand n b lws).band 0 j.val) ∧
      frobSq (matSub (decodeLowerBand n b lws).gram (decodeSymBandMat n b mws)) ≤
        ratSq (f64ValRat cholHiBit) ∧
      (0 < f64ValRat tolBit → f64ValRat cholHiBit ≤ f64ValRat tolBit))
    (hPrev : ∀ (j : Nat), j < p → ∀ i : Fin n,
      f64IsFinite (((pws.drop 8).take (n * p)).getD (j * n + i.val) 0#64) = true ∧
      f64IsFinite (xOutCur.getD (j * n + i.val) 0#64) = true ∧
      (f64ValRat (xOutCur.getD (j * n + i.val) 0#64) -
        (decodeLowerBand n b lws).applyLTDiag (decodeDiagWeights n (spcHasWeights cflags) wws)
          (fun r => f64ValRat (((pws.drop 8).take (n * p)).getD (j * n + r.val) 0#64)) i).abs ≤
        f64ValRat maxE)
    (hSumLe : (List.range p).foldl (fun acc j =>
      acc + if _hj : j < p then
        normSq (vecSub
          (fun i : Fin n => f64ValRat (xOutCur.getD (j * n + i.val) 0#64))
          ((decodeLowerBand n b lws).applyLTDiag (decodeDiagWeights n (spcHasWeights cflags) wws)
            (fun r => f64ValRat (((pws.drop 8).take (n * p)).getD (j * n + r.val) 0#64))))
      else 0) 0 ≤ f64ValRat xErrSq)
    (hmaxENN : 0 ≤ f64ValRat maxE) (hmaxRowLE : f64ValRat maxE ≤ f64ValRat maxRow')
    (hFinY : ∀ i : Fin (nAndB &&& 0xFFFFFFFF#64).toNat,
      f64IsFinite (((pws.drop (8 + n * p)).take n).getD i.val 0#64) = true ∧
      f64IsFinite (yOut'.getD i.val 0#64) = true)
    (hSumY : f64ValRat 0#64 + normSq (vecSub
        (fun i : Fin (nAndB &&& 0xFFFFFFFF#64).toNat => f64ValRat (yOut'.getD i.val 0#64))
        ((decodeLowerBand (nAndB &&& 0xFFFFFFFF#64).toNat (nAndB >>> 32#64).toNat lws).applyLTDiag
          (decodeDiagWeights (nAndB &&& 0xFFFFFFFF#64).toNat (wPtr != 0#64) wws)
          (fun r => f64ValRat (((pws.drop (8 + n * p)).take n).getD r.val 0#64)))) ≤
      f64ValRat yErrSq)
    (hMaxY : ∀ i : Fin (nAndB &&& 0xFFFFFFFF#64).toNat,
      (f64ValRat (yOut'.getD i.val 0#64) -
        (decodeLowerBand (nAndB &&& 0xFFFFFFFF#64).toNat (nAndB >>> 32#64).toNat lws).applyLTDiag
          (decodeDiagWeights (nAndB &&& 0xFFFFFFFF#64).toNat (wPtr != 0#64) wws)
          (fun r => f64ValRat (((pws.drop (8 + n * p)).take n).getD r.val 0#64)) i).abs ≤
        f64ValRat maxRow')
    (haxF : f64IsFinite axHi = true) (haxNN : 0 ≤ f64ValRat axHi)
    (haxSq : f64ValRat xErrSq ≤ ratSq (f64ValRat axHi))
    (hayF : f64IsFinite ayHi = true) (hayNN : 0 ≤ f64ValRat ayHi)
    (haySq : f64ValRat yErrSq ≤ ratSq (f64ValRat ayHi))
    (hmrF : f64IsFinite maxRow' = true) :
    let outFinal := outWs.take 8 ++ xOutCur ++ yOut' ++ outWs.drop (8 + n * p + n)
    let owsF : List (BitVec 64) := [1#64, cholHiBit, axHi, ayHi, 0#64, 64#64, plen, maxRow']
    let wb' := bytes64 owsF ++ bytes64 outFinal ++ wb.drop (64 + pb.length)
    BwenSpectralApplyWitness pb cb wb' := by
  intro outFinal owsF wb'
  have hgeOut : 8 + n * p + n ≤ outWs.length := by
    have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng
    rw [houtWsL]; rw [hsz] at hpwsL; unfold bwenWireHdrBytes at hpwsL; split at hpwsL <;> omega
  have ⟨hOFtk, hOFdr, hOFx, hOFy, _⟩ := apply_rejoin_prob (base := 0#64)
    (hdrWs := outWs.take 8) (tailWs := outWs.drop (8 + n * p + n))
    (by rw [List.length_take]; omega) hxCurL hyOut'Ln hnM hpM
  have hOFLen : outFinal.length = pws.length := by
    dsimp only [outFinal]
    rw [List.length_append, List.length_append, List.length_append,
      List.length_take, List.length_drop, hxCurL, hyOut'Ln]; omega
  have hOFLen8 : outFinal.length * 8 = pb.length := by rw [hOFLen, hpwsL, hpLenEq]
  have hxInGet : ∀ (i : Fin n) (j : Fin p),
      ((pws.drop 8).take (n * p)).getD (j.val * n + i.val) 0#64 =
        pws.getD (8 + j.val * n + i.val) 0#64 := fun i j => by
    have hlt : j.val * n + i.val < n * p := by
      have h1 : (j.val + 1) * n ≤ p * n := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.succ_mul, Nat.mul_comm p n] at h1; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hlt, List.getElem?_drop,
      show 8 + (j.val * n + i.val) = 8 + j.val * n + i.val by omega]
  have hyInGet : ∀ i : Fin n,
      ((pws.drop (8 + n * p)).take n).getD i.val 0#64 = pws.getD (8 + n * p + i.val) 0#64 :=
    fun i => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt i.isLt, List.getElem?_drop]
  have hxInF : ∀ (i : Fin n) (j : Fin p),
      f64IsFinite (pws.getD (8 + j.val * n + i.val) 0#64) = true :=
    fun i j => by rw [← hxInGet i j]; exact (hPrev j.val j.isLt i).1
  have hxOutF : ∀ (i : Fin n) (j : Fin p),
      f64IsFinite (outFinal.getD (8 + j.val * n + i.val) 0#64) = true :=
    fun i j => by rw [hOFx i j]; exact (hPrev j.val j.isLt i).2.1
  have hyInF : ∀ i : Fin n, f64IsFinite (pws.getD (8 + n * p + i.val) 0#64) = true := fun i => by
    rw [← hyInGet i]; exact (hFinY ⟨i.val, by rw [hnAndBEq.1]; exact i.isLt⟩).1
  have hyOutF : ∀ i : Fin n,
      f64IsFinite (outFinal.getD (8 + n * p + i.val) 0#64) = true := fun i => by
    rw [hOFy i]; exact (hFinY ⟨i.val, by rw [hnAndBEq.1]; exact i.isLt⟩).2
  obtain ⟨P, Ptilde, hPn, hPp, _, hN, hsame, hdecP, hdecPt, hXEq, hYEq⟩ :=
    decodeProbWords_of_copied_tail hpwsL hOFLen ⟨hn1, hnM⟩ ⟨hp1, hpM⟩ hng
      hmagP hverP hnP hpP hngP hflP htotP hxInF hyInF hxOutF hyOutF
      htailLp htailLn htailRho htailBox htailGrp
      (hOFtk.trans hhdrCopy) (hOFdr.trans htailCopy)
  obtain ⟨hwb'Len, hwb'Tk, hwb'DrTk, _⟩ :=
    work_rejoin_hdr_body hfit (hdrWs' := owsF) (outWs' := outFinal) rfl hOFLen8 hwb60
      (workPtr := 0#64)
  have hplenBv : plen = BitVec.ofNat 64 pb.length := by
    apply BitVec.eq_of_toNat_eq; rw [hpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmrNN : 0 ≤ f64ValRat maxRow' := Rat.le_trans hmaxENN hmaxRowLE
  refine ⟨pws, cws, owsF, outFinal, P, Ptilde, hN, hsame, b, cflags, capBit, tolBit, cholHiBit,
    axHi, ayHi, maxRow', lws, wws, mws, hpwsB, hcwsB, hwb'Tk.symm, hwb'DrTk.symm,
    by rw [hwb'Len]; exact hfit, hdecP, hdecPt, hcLen8, hc0, hc1, by rw [hPn]; exact hc2, hc3, hbM,
    by rw [hPn]; exact hbn, hc4, hc5, hc6, by rw [hPn]; exact hcSz, hc7,
    by rw [hPn]; exact hlwsEq, by rw [hPn]; exact hlwsL,
    fun k => hlFin ⟨k.val, by rw [← hPn]; exact k.isLt⟩,
    fun hw => by rw [hPn]; exact hwwsInfo hw, hnoCap, fun hm => by rw [hPn]; exact hmwsInfo hm,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hplenBv, rfl,
    hCholFin.1, hCholFin.2, haxF, haxNN, hayF, hayNN, hmrF, hmrNN, ?_, ?_, ?_⟩
  · subst hPn; exact hWCap
  · subst hPn; exact hCholOk
  · subst hPn; subst hPp
    have hXMatEq : ∀ (i : Fin P.n) (j : Fin P.p),
        Ptilde.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩ -
          matMul (matTranspose (decodeLowerBand P.n b lws).toMat)
            (matMul (diagMat (decodeDiagWeights P.n (spcHasWeights cflags) wws)) P.X) i j =
        f64ValRat (xOutCur.getD (j.val * P.n + i.val) 0#64) -
          (decodeLowerBand P.n b lws).applyLTDiag
            (decodeDiagWeights P.n (spcHasWeights cflags) wws)
            (fun r => f64ValRat (((pws.drop 8).take (P.n * P.p)).getD
              (j.val * P.n + r.val) 0#64)) i := fun i j => by
      rw [(hXEq i j).2, hOFx i j]; congr 1
      unfold LowerBand.applyLTDiag LowerBand.applyLT matMulVec matMul matTranspose diagMat
      refine finSum_congr fun k => ?_; congr 1
      have h0 := finSum_ite_eq k (decodeDiagWeights P.n (spcHasWeights cflags) wws k * P.X k j)
      have hdg : finSum (fun t : Fin P.n =>
          (if k = t then decodeDiagWeights P.n (spcHasWeights cflags) wws k else 0) * P.X t j) =
          decodeDiagWeights P.n (spcHasWeights cflags) wws k * P.X k j := by
        rw [← h0]; refine finSum_congr fun t => ?_
        by_cases hkt : t = k
        · subst hkt; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : k ≠ t := fun h => hkt h.symm
          rw [ite_eq_right hne, ite_eq_right hkt]; grind
      dsimp only; rw [hdg, (hXEq k j).1, hxInGet k j]
    refine ⟨?_, ?_, fun i j => by
      rw [hXMatEq i j]; exact Rat.le_trans (hPrev j.val j.isLt i).2.2 hmaxRowLE, ?_⟩
    · rw [frobSq_eq_col_foldl]
      have hrec : ∀ k : Nat, k ≤ P.p →
          (List.range k).foldl (fun acc j =>
            acc + if hj : j < P.p then
              normSq (fun i : Fin P.n =>
                Ptilde.X ⟨i.val, by omega⟩ ⟨j, by have := hsame.hp; omega⟩ -
                matMul (matTranspose (decodeLowerBand P.n b lws).toMat)
                  (matMul (diagMat (decodeDiagWeights P.n (spcHasWeights cflags) wws)) P.X)
                  i ⟨j, hj⟩)
            else 0) 0 =
          (List.range k).foldl (fun acc j =>
            acc + if hj : j < P.p then
              normSq (vecSub
                (fun i : Fin P.n => f64ValRat (xOutCur.getD (j * P.n + i.val) 0#64))
                ((decodeLowerBand P.n b lws).applyLTDiag
                  (decodeDiagWeights P.n (spcHasWeights cflags) wws)
                  (fun r => f64ValRat (((pws.drop 8).take (P.n * P.p)).getD
                    (j * P.n + r.val) 0#64))))
            else 0) 0 := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k' ih =>
          intro hk'
          rw [foldl_range_add_step, foldl_range_add_step, ih (by omega)]
          congr 1; rw [dite_eq_left (by omega : k' < P.p), dite_eq_left (by omega : k' < P.p)]
          congr 1; funext i; exact hXMatEq i ⟨k', by omega⟩
      unfold matSub; rw [hrec P.p (Nat.le_refl _)]
      exact Rat.le_trans hSumLe haxSq
    · have hcastY : ∀ {n1 b1 : Nat} (hnE : n1 = P.n) (hbE : b1 = b)
          (hbp : (wPtr != 0#64) = spcHasWeights cflags),
          normSq (vecSub (fun i : Fin P.n => Ptilde.y ⟨i.val, by omega⟩)
            ((decodeLowerBand P.n b lws).applyLTDiag
              (decodeDiagWeights P.n (spcHasWeights cflags) wws) P.y)) =
          normSq (vecSub (fun i : Fin n1 => f64ValRat (yOut'.getD i.val 0#64))
            ((decodeLowerBand n1 b1 lws).applyLTDiag (decodeDiagWeights n1 (wPtr != 0#64) wws)
              (fun r => f64ValRat (((pws.drop (8 + P.n * P.p)).take P.n).getD r.val 0#64)))) := by
        intro n1 b1 hnE hbE hbp; subst hnE hbE; rw [hbp]
        congr 1; funext i; dsimp only [vecSub]; rw [(hYEq i).2, hOFy i]
        congr 2; funext r; rw [(hYEq r).1, hyInGet r]
      rw [hcastY hnAndBEq.1 hnAndBEq.2 hwPtrIff]
      rw [f64ValRat_zero, Rat.zero_add] at hSumY
      exact Rat.le_trans hSumY haySq
    · intro i
      have hmy := hMaxY ⟨i.val, by rw [hnAndBEq.1]; exact i.isLt⟩
      have hcastY : ∀ {n1 b1 : Nat} (hnE : n1 = P.n) (hbE : b1 = b)
          (hbp : (wPtr != 0#64) = spcHasWeights cflags),
          (f64ValRat (yOut'.getD i.val 0#64) -
            (decodeLowerBand n1 b1 lws).applyLTDiag (decodeDiagWeights n1 (wPtr != 0#64) wws)
              (fun r => f64ValRat (((pws.drop (8 + P.n * P.p)).take P.n).getD r.val 0#64))
              ⟨i.val, by omega⟩).abs =
          (Ptilde.y ⟨i.val, by omega⟩ -
            (decodeLowerBand P.n b lws).applyLTDiag
              (decodeDiagWeights P.n (spcHasWeights cflags) wws) P.y i).abs := by
        intro n1 b1 hnE hbE hbp; subst hnE hbE; rw [hbp]
        rw [(hYEq i).2, hOFy i]; congr 2; congr 1
        funext r; rw [(hYEq r).1, hyInGet r]
      rwa [hcastY hnAndBEq.1 hnAndBEq.2 hwPtrIff] at hmy

/-- Bundled validated `BWN1` + `SPC1` + `work` context carried through `applyS3..applyS6`. -/
public structure ApplyCtx where
  probPtr : BitVec 64
  plen : BitVec 64
  condPtr : BitVec 64
  workPtr : BitVec 64
  wlen : BitVec 64
  nBV : BitVec 64
  pBV : BitVec 64
  ngBV : BitVec 64
  bBV : BitVec 64
  cflags : BitVec 64
  capBit : BitVec 64
  tolBit : BitVec 64
  pb : List UInt8
  cb : List UInt8
  wb : List UInt8
  pws : List (BitVec 64)
  cws : List (BitVec 64)
  hdrWs : List (BitVec 64)
  outWs : List (BitVec 64)
  lws : List (BitVec 64)
  wws : List (BitVec 64)
  mws : List (BitVec 64)
  hworkNe : workPtr ≠ 0#64
  hworkAl : (workPtr &&& 7#64) = 0#64
  hpl : plen.toNat = pb.length
  hwl : wlen.toNat = wb.length
  hfit : 64 + pb.length ≤ wb.length
  hwb60 : wb.length < 2 ^ 60
  hpwsB : bytes64 pws = pb
  hcwsB : bytes64 cws = cb
  hpwsL : pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat
  hpLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat
  houtWsL : outWs.length = pws.length
  hhdrL : hdrWs.length = 8
  hn1 : 1 ≤ nBV.toNat
  hnM : nBV.toNat ≤ bwenMaxDim
  hp1 : 1 ≤ pBV.toNat
  hpM : pBV.toNat ≤ bwenMaxDim
  hng : ngBV.toNat ≤ pBV.toNat
  hbM : bBV.toNat ≤ spcMaxBw
  hbn : bBV.toNat < nBV.toNat
  hflMask : (cflags &&& ~~~7#64) = 0#64
  hmagP : pws.getD 0 0#64 = bwenWireMagic
  hverP : pws.getD 1 0#64 = bwenWireVersion
  hnP : (pws.getD 2 0#64).toNat = nBV.toNat
  hpP : (pws.getD 3 0#64).toNat = pBV.toNat
  hngP : (pws.getD 4 0#64).toNat = ngBV.toNat
  hflP : pws.getD 5 0#64 = 0#64
  htotP : (pws.getD 7 0#64).toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat
  hcLen8 : 8 ≤ cws.length
  hc0 : cws.getD 0 0#64 = spc1WireMagic
  hc1 : cws.getD 1 0#64 = spc1WireVersion
  hc2 : (cws.getD 2 0#64).toNat = nBV.toNat
  hc3 : (cws.getD 3 0#64).toNat = bBV.toNat
  hc4 : cws.getD 4 0#64 = cflags
  hc5 : cws.getD 5 0#64 = capBit
  hc6 : cws.getD 6 0#64 = tolBit
  hcSz : spc1CondBytesSize nBV.toNat bBV.toNat cflags = cb.length
  hc7 : (cws.getD 7 0#64).toNat = cb.length
  hlwsEq : lws = (cws.drop 8).take ((bBV.toNat + 1) * nBV.toNat)
  hlwsL : lws.length = (bBV.toNat + 1) * nBV.toNat
  hwwsEq : spcHasWeights cflags = true →
    wws = (cws.drop (8 + (bBV.toNat + 1) * nBV.toNat)).take nBV.toNat ∧ wws.length = nBV.toNat
  hmwsEq : spcHasNormalM cflags = true →
    let offM := 8 + (bBV.toNat + 1) * nBV.toNat + if spcHasWeights cflags then nBV.toNat else 0
    mws = (cws.drop offM).take ((bBV.toNat + 1) * nBV.toNat) ∧
      mws.length = (bBV.toNat + 1) * nBV.toNat

public structure ApplyPostTail (C : ApplyCtx) (lPtr wPtr nAndB cholHiBit : BitVec 64)
    (outWs' : List (BitVec 64)) : Prop where
  houtWs'L : outWs'.length = C.pws.length
  hnAndBEq : (nAndB &&& 0xFFFFFFFF#64).toNat = C.nBV.toNat ∧ (nAndB >>> 32#64).toNat = C.bBV.toNat
  hlFin : ∀ k : Fin ((C.bBV.toNat + 1) * C.nBV.toNat), f64IsFinite (C.lws.getD k.val 0#64) = true
  hwPtrIff : (wPtr != 0#64) = spcHasWeights C.cflags
  hwFin : spcHasWeights C.cflags = true →
    ∀ i : Fin C.nBV.toNat, f64IsFinite (C.wws.getD i.val 0#64) = true
  hnoCap : spcHasWeights C.cflags = false → spcHasCheckCap C.cflags = false
  hmFin : spcHasNormalM C.cflags = true →
    ∀ k : Fin ((C.bBV.toNat + 1) * C.nBV.toNat), f64IsFinite (C.mws.getD k.val 0#64) = true
  hWCap : WeightsCapValid (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
    (spcHasCheckCap C.cflags) (f64ValRat (scEffCapBits C.capBit))
  hCholFin : f64IsFinite cholHiBit = true ∧ 0 ≤ f64ValRat cholHiBit
  hCholOk : spcHasNormalM C.cflags = true →
    f64IsFinite C.tolBit = true ∧ 0 ≤ f64ValRat C.tolBit ∧
    (∀ j : Fin C.nBV.toNat, 0 ≤ (decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).band 0 j.val) ∧
    frobSq (matSub (decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).gram
      (decodeSymBandMat C.nBV.toNat C.bBV.toNat C.mws)) ≤ ratSq (f64ValRat cholHiBit) ∧
    (0 < f64ValRat C.tolBit → f64ValRat cholHiBit ≤ f64ValRat C.tolBit)
  htailLp : probNonnegVecOk C.pws C.pBV.toNat (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat) = true
  htailLn : probNonnegVecOk C.pws C.pBV.toNat
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat) = true
  htailRho : probNonnegVecOk C.pws C.pBV.toNat
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat + C.pBV.toNat) = true
  htailBox : probBoxOk C.pws C.pBV.toNat
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat + C.pBV.toNat + C.pBV.toNat)
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat + C.pBV.toNat + C.pBV.toNat +
      C.pBV.toNat) = true
  htailGrp : probGrpOk C.pws C.pBV.toNat C.ngBV.toNat
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat + C.pBV.toNat + C.pBV.toNat +
      C.pBV.toNat + C.pBV.toNat)
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat + C.pBV.toNat + C.pBV.toNat +
      C.pBV.toNat + C.pBV.toNat + bwenAlign8 ((C.ngBV.toNat + 1) * 4) / 8)
    (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat + C.pBV.toNat + C.pBV.toNat + C.pBV.toNat +
      C.pBV.toNat + C.pBV.toNat + bwenAlign8 ((C.ngBV.toNat + 1) * 4) / 8 +
      bwenAlign8 (C.ngBV.toNat * 4) / 8) = true
  hhdrCopy : outWs'.take 8 = C.pws.take 8
  htailCopy : outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat) =
    C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)
  hCondSplit : bytes C.condPtr C.cb =
    (array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
      (array64 C.condPtr (C.cws.take 8) ⋆
        (if spcHasNormalM C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
            if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)))

private theorem apply_s6_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hApplyVec : Γ.Has "bwen_sc_apply_vec_banded" bwenScApplyVecBandedSpec)
    (C : ApplyCtx) {lPtr wPtr nAndB cholHiBit eSq maxE : BitVec 64}
    {outWs' xOutCur : List (BitVec 64)} {R : Mem 64 → Prop} {mL : Mem 64}
    (P : ApplyPostTail C lPtr wPtr nAndB cholHiBit outWs')
    (hxCurL : xOutCur.length = C.nBV.toNat * C.pBV.toNat)
    (hmaxENN : 0 ≤ f64ValRat maxE)
    (hPrev : ∀ (j : Nat), j < C.pBV.toNat → ∀ i : Fin C.nBV.toNat,
      f64IsFinite (((C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)).getD
        (j * C.nBV.toNat + i.val) 0#64) = true ∧
      f64IsFinite (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64) = true ∧
      (f64ValRat (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64) -
        (decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
          (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
          (fun r => f64ValRat (((C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)).getD
            (j * C.nBV.toNat + r.val) 0#64)) i).abs ≤ f64ValRat maxE)
    (hSumLe : (List.range C.pBV.toNat).foldl (fun acc j =>
      acc + if _hj : j < C.pBV.toNat then
        normSq (vecSub
          (fun i : Fin C.nBV.toNat => f64ValRat (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64))
          ((decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
            (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
            (fun r => f64ValRat (((C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)).getD
              (j * C.nBV.toNat + r.val) 0#64))))
      else 0) 0 ≤ f64ValRat eSq)
    (hmL : (cell64 (C.workPtr + 16#64) eSq ⋆ cell64 (C.workPtr + 24#64) maxE ⋆
      cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆ cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
      cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
      cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
      cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
      cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
      array64 (C.probPtr + 64#64) ((C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)) ⋆
      array64 (C.workPtr + 64#64 + 64#64) xOutCur ⋆
      array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
      (array64 C.condPtr (C.cws.take 8) ⋆
        (if spcHasNormalM C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
            if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)) ⋆
      array64 C.probPtr (C.pws.take 8) ⋆
      array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
        ((C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
      array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
        (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
      array64 (C.workPtr + 64#64) (outWs'.take 8) ⋆
      array64 (C.workPtr + 64#64 + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
        ((outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
      array64 (C.workPtr + 64#64 + BitVec.ofNat 64
        (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
        (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length)) (C.wb.drop (64 + C.pb.length)) ⋆ R) mL)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = C.wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆ bytes C.workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness C.pb C.cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyS6Exit C.probPtr C.plen C.workPtr C.wlen C.nBV C.pBV lPtr wPtr nAndB cholHiBit
      (C.workPtr + 64#64) (C.workPtr + 16#64)) mL := by
  have hpwsB_mem : array64 C.probPtr C.pws = bytes C.probPtr C.pb := by
    rw [array64_eq_bytes C.probPtr C.pws (by
      have := bwenProbBytesSize_lt_2_60 C.nBV.toNat C.pBV.toNat C.ngBV.toNat
      have := C.hpwsL; omega), C.hpwsB]
  obtain ⟨hgeP, _, hyInL, hProbSp⟩ :=
    prob_split_hdr_xy_tail C.hn1 C.hnM C.hp1 C.hpM C.hng C.hpwsL (base := C.probPtr)
  obtain ⟨hgeO, _, hyOutL, _⟩ :=
    prob_split_hdr_xy_tail C.hn1 C.hnM C.hp1 C.hpM C.hng (by rw [P.houtWs'L]; exact C.hpwsL)
      (base := C.workPtr + 64#64)
  have hnp : C.nBV.toNat * C.pBV.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul C.hnM C.hpM
  have hyAddrIn : C.probPtr + 64#64 + C.nBV * C.pBV * 8#64 =
      C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hnM := C.hnM; have hpM := C.hpM; unfold bwenMaxDim at hnM hpM hnp
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hyAddrOut : C.workPtr + 64#64 + 64#64 + C.nBV * C.pBV * 8#64 =
      C.workPtr + 64#64 + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hnM := C.hnM; have hpM := C.hpM; unfold bwenMaxDim at hnM hpM hnp
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hwLenFin : wPtr ≠ 0#64 → C.wws.length = C.nBV.toNat ∧
      ∀ i : Fin C.nBV.toNat, f64IsFinite (C.wws.getD i.val 0#64) = true := fun hne => by
    have hw : spcHasWeights C.cflags = true := by rw [← P.hwPtrIff]; exact bne_iff_ne.mpr hne
    exact ⟨(C.hwwsEq hw).2, P.hwFin hw⟩
  unfold applyS6Exit
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mCur hmCur
      by_cases hnullY : lPtr = 0#64 ∨ C.workPtr + 16#64 = 0#64 ∨
          C.probPtr + 64#64 + C.nBV * C.pBV * 8#64 = 0#64 ∨
          C.workPtr + 64#64 + 64#64 + C.nBV * C.pBV * 8#64 = 0#64
      · have ⟨_, _, _, _, hOutAll⟩ := apply_rejoin_prob (base := C.workPtr + 64#64)
          (hdrWs := outWs'.take 8)
          (tailWs := outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat))
          (by rw [List.length_take]; omega) hxCurL hyOutL C.hnM C.hpM
        have hOutAllL : (outWs'.take 8 ++ xOutCur ++
            (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat ++
            outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)).length * 8 =
            C.pb.length := by
          rw [List.length_append, List.length_append, List.length_append, List.length_take,
            List.length_drop, hyOutL, hxCurL, C.hpLenEq, ← C.hpwsL, ← P.houtWs'L]; omega
        have hmErr : (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
            cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
            cell64 (C.workPtr + 16#64) 0#64 ⋆ cell64 (C.workPtr + 24#64) maxE ⋆
            cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
            cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
            cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
            cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
            bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
            array64 (C.workPtr + 64#64) (outWs'.take 8 ++ xOutCur ++
              (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat ++
              outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
            bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
              (C.wb.drop (64 + C.pb.length)) ⋆ R) mCur := by
          rw [← hpwsB_mem, hProbSp, P.hCondSplit, ← hOutAll]
          exact sep_cast hmCur (by fperm)
        refine head_wp_call (vs := (lPtr, wPtr, C.probPtr + 64#64 + C.nBV * C.pBV * 8#64,
          C.workPtr + 64#64 + 64#64 + C.nBV * C.pBV * 8#64, nAndB, C.workPtr + 16#64, ())) rfl
          (hApplyVec _ mCur _ X ⟨fun _ => ?_, fun h1 h2 h3 h4 _ _ _ _ => by
            rcases hnullY with h | h | h | h
            · exact absurd h h1
            · exact absurd h h4
            · exact absurd h h2
            · exact absurd h h3⟩)
        clear hPrev hSumLe hmL hmCur
        sym =>
          fsteps_nogrp
          tactic =>
            exact wp_err5_cells C.hworkNe C.hworkAl C.hwl C.hfit hOutAllL C.hwb60 hmErr hQ
      · have hlNeY : lPtr ≠ 0#64 := fun h => hnullY (Or.inl h)
        have heNeY : C.workPtr + 16#64 ≠ 0#64 := fun h => hnullY (Or.inr (Or.inl h))
        have hyInNe : C.probPtr + 64#64 + C.nBV * C.pBV * 8#64 ≠ 0#64 :=
          fun h => hnullY (Or.inr (Or.inr (Or.inl h)))
        have hyOutNe : C.workPtr + 64#64 + 64#64 + C.nBV * C.pBV * 8#64 ≠ 0#64 :=
          fun h => hnullY (Or.inr (Or.inr (Or.inr h)))
        have ha24 : C.workPtr + 16#64 + 8#64 = C.workPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
        have hFrameY : (array64 (C.workPtr + 64#64 + 64#64 + C.nBV * C.pBV * 8#64)
            ((outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
            cell64 (C.workPtr + 16#64) 0#64 ⋆ cell64 (C.workPtr + 16#64 + 8#64) maxE ⋆
            array64 lPtr C.lws ⋆
            array64 (C.probPtr + 64#64 + C.nBV * C.pBV * 8#64)
              ((C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
            (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
            (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
             cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
             cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
             cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
             cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
             cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
             array64 (C.probPtr + 64#64) ((C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)) ⋆
             array64 (C.workPtr + 64#64 + 64#64) xOutCur ⋆
             (array64 C.condPtr (C.cws.take 8) ⋆
               (if spcHasNormalM C.cflags then
                 array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
                   if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)) ⋆
             array64 C.probPtr (C.pws.take 8) ⋆
             array64 (C.probPtr + BitVec.ofNat 64
               (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
               (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
             array64 (C.workPtr + 64#64) (outWs'.take 8) ⋆
             array64 (C.workPtr + 64#64 + BitVec.ofNat 64
               (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
               (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
             bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
               (C.wb.drop (64 + C.pb.length)) ⋆ R)) mCur := by
          rw [ha24, hyAddrIn, hyAddrOut]; exact sep_cast hmCur (by fperm)
        refine head_wp_call (vs := (lPtr, wPtr, C.probPtr + 64#64 + C.nBV * C.pBV * 8#64,
          C.workPtr + 64#64 + 64#64 + C.nBV * C.pBV * 8#64, nAndB, C.workPtr + 16#64, ())) rfl
          (hApplyVec _ mCur _ X ⟨fun hbad => by
              rcases hbad with h | h | h | h | h | h | h | h <;>
                first | exact absurd h hlNeY | exact absurd h hyInNe
                      | exact absurd h hyOutNe | exact absurd h heNeY
                      | (rw [P.hnAndBEq.1] at h; have := C.hn1; have := C.hnM; omega)
                      | (rw [P.hnAndBEq.2] at h; have := C.hbM; omega)
                      | (rw [P.hnAndBEq.1, P.hnAndBEq.2] at h; have := C.hbn; omega),
            fun _ _ _ _ _ _ _ _ =>
              ⟨C.lws, C.wws, (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat,
               (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat, 0#64, maxE, _,
               hFrameY, by rw [P.hnAndBEq.1, P.hnAndBEq.2]; exact C.hlwsL,
               by rw [P.hnAndBEq.1]; exact hyInL, by rw [P.hnAndBEq.1]; exact hyOutL,
               by rw [P.hnAndBEq.1]; exact hwLenFin,
               by rw [P.hnAndBEq.1, P.hnAndBEq.2]; exact P.hlFin,
               fun okY yOut' yErrSq maxRow' mY hyOut'L hmY hokY => ?_⟩⟩)
        have hyOut'Ln : yOut'.length = C.nBV.toNat := by rw [P.hnAndBEq.1] at hyOut'L; exact hyOut'L
        let outFinal := outWs'.take 8 ++ xOutCur ++ yOut' ++
          outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)
        have ⟨_, _, _, _, hOFmem⟩ := apply_rejoin_prob (base := C.workPtr + 64#64)
          (hdrWs := outWs'.take 8)
          (tailWs := outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat))
          (by rw [List.length_take]; omega) hxCurL hyOut'Ln C.hnM C.hpM
        have hOFLen8 : outFinal.length * 8 = C.pb.length := by
          dsimp only [outFinal]
          rw [List.length_append, List.length_append, List.length_append, List.length_take,
            List.length_drop, hxCurL, hyOut'Ln, C.hpLenEq, ← C.hpwsL, ← P.houtWs'L]; omega
        have hmYRej : (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
            cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
            cell64 (C.workPtr + 16#64) yErrSq ⋆ cell64 (C.workPtr + 24#64) maxRow' ⋆
            cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
            cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
            cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
            cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
            bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
            array64 (C.workPtr + 64#64) outFinal ⋆
            bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
              (C.wb.drop (64 + C.pb.length)) ⋆ R) mY := by
          rw [ha24, hyAddrIn, hyAddrOut] at hmY
          rw [← hpwsB_mem, hProbSp, P.hCondSplit, ← hOFmem]
          exact sep_cast hmY (by fperm)
        clear hmY hmL
        cases okY
        · clear hPrev hSumLe
          sym =>
            fsteps_nogrp
            tactic =>
              exact wp_err5_cells C.hworkNe C.hworkAl C.hwl C.hfit hOFLen8 C.hwb60 hmYRej hQ
        · obtain ⟨_, _, _, _, _, _, _, hmaxRowLE, hFinY, hSumY, hMaxY⟩ := hokY rfl
          sym =>
            fsteps_nogrp
            fcall hSqrtHi
            fsteps_nogrp
            fcall hSqrtHi
            fsteps_nogrp
            fjoin (fun _ mE =>
              (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
               cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
               cell64 (C.workPtr + 16#64) yErrSq ⋆ cell64 (C.workPtr + 24#64) maxRow' ⋆
               cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
               cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
               cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
               cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
               bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
               array64 (C.workPtr + 64#64) outFinal ⋆
               bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                 (C.wb.drop (64 + C.pb.length)) ⋆ R) mE)
            · tactic =>
                rename_i mE hmE
                exact wp_err5fin_cells C.hworkNe C.hworkAl C.hwl C.hfit hOFLen8 C.hwb60 hmE hQ
            · fsteps_nogrp
              all_goals tactic =>
                first
                | exact sep_cast (by assumption) (by fperm)
                | (rename_i axHi haxSpec ayHi haySpec haxM hayM hmrM
                   have haxF : f64IsFinite axHi = true := (f64IsFinite_iff_expMask axHi).mpr haxM
                   have hayF : f64IsFinite ayHi = true := (f64IsFinite_iff_expMask ayHi).mpr hayM
                   have hmrF : f64IsFinite maxRow' = true :=
                     (f64IsFinite_iff_expMask maxRow').mpr hmrM
                   obtain ⟨_, _, haxNN, haxSq⟩ := haxSpec haxF
                   obtain ⟨_, _, hayNN, haySq⟩ := haySpec hayF
                   refine wp_ret1_cells (sep_cast hmYRej (by fperm)) (fun mFin hmFin => ?_)
                   let owsF : List (BitVec 64) :=
                     [1#64, cholHiBit, axHi, ayHi, 0#64, 64#64, C.plen, maxRow']
                   obtain ⟨hwb'L, _, _, hWorkRej⟩ :=
                     work_rejoin_hdr_body C.hfit (hdrWs' := owsF) (outWs' := outFinal)
                       rfl hOFLen8 C.hwb60 (workPtr := C.workPtr)
                   refine hQ 1#64 (bytes64 owsF ++ bytes64 outFinal ++
                     C.wb.drop (64 + C.pb.length)) mFin hwb'L (Or.inr rfl) ?_ (fun _ => ?_)
                   · rw [← hWorkRej]; exact sep_cast hmFin (by fperm)
                   · exact assemble_apply_witness C.hpl C.hfit C.hwb60 C.hpwsB C.hcwsB C.hpwsL
                       C.hpLenEq P.houtWs'L hxCurL hyOut'Ln C.hn1 C.hnM C.hp1 C.hpM C.hng C.hbM
                       C.hbn P.hnAndBEq P.hwPtrIff C.hmagP C.hverP C.hnP C.hpP C.hngP C.hflP
                       C.htotP P.htailLp P.htailLn P.htailRho P.htailBox P.htailGrp P.hhdrCopy
                       P.htailCopy C.hcLen8 C.hc0 C.hc1 C.hc2 C.hc3 C.hc4 C.hc5 C.hc6 C.hcSz
                       C.hc7 C.hlwsEq C.hlwsL P.hlFin
                       (fun hw => ⟨(C.hwwsEq hw).1, (C.hwwsEq hw).2, P.hwFin hw⟩) P.hnoCap
                       (fun hm => ⟨(C.hmwsEq hm).1, (C.hmwsEq hm).2, P.hmFin hm⟩)
                       P.hWCap P.hCholFin P.hCholOk hPrev hSumLe hmaxENN hmaxRowLE hFinY hSumY
                       hMaxY haxF haxNN haxSq hayF hayNN haySq hmrF)

private theorem array64_col_join {base colBV nBV : BitVec 64} {ws colNew : List (BitVec 64)}
    {n p : Nat} (hlen : ws.length = n * p) (hcol : colBV.toNat < p) (hnEq : nBV.toNat = n)
    (hnewL : colNew.length = n) (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) :
    (array64 (base + colBV * nBV * 8#64) colNew ⋆
      array64 base (ws.take (colBV.toNat * n)) ⋆
      array64 (base + colBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
        ((ws.drop (colBV.toNat * n)).drop n)) =
      array64 base (ws.take (colBV.toNat * n) ++ colNew ++ (ws.drop (colBV.toNat * n)).drop n) := by
  have hcn : colBV.toNat * n ≤ n * p := by
    rw [Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hcol)
  have hnp : n * p ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  unfold bwenMaxDim at hnM hpM hnp
  have htkL : (ws.take (colBV.toNat * n)).length = colBV.toNat * n :=
    List.length_take_of_le (by omega)
  have haddr : base + BitVec.ofNat 64 (8 * (colBV.toNat * n)) = base + colBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have haddr2 : base + BitVec.ofNat 64 (8 * (colBV.toNat * n + n)) =
      base + colBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n) := by
    rw [← haddr, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_append, array64_append, List.length_append, htkL, hnewL, haddr, haddr2]
  fperm

private theorem foldl_range_add_congr (k : Nat) (f g : Nat → Rat) (acc : Rat)
    (h : ∀ j, j < k → f j = g j) :
    (List.range k).foldl (fun a j => a + f j) acc =
      (List.range k).foldl (fun a j => a + g j) acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih acc (fun j hj => h j (by omega)), h k (by omega)]

private theorem finSum_congr_eq {n m : Nat} (h : n = m) (f : Fin n → Rat) (g : Fin m → Rat)
    (hfg : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) : finSum f = finSum g := by
  subst h; exact finSum_congr fun i => hfg i.val i.isLt

private theorem applyLTDiag_cast_eq {n1 n2 b1 b2 : Nat} {hasW1 hasW2 : Bool}
    (lws wws : List (BitVec 64)) (v1 : RVec n1) (v2 : RVec n2)
    (hn : n1 = n2) (hb : b1 = b2) (hw : hasW1 = hasW2)
    (hv : ∀ (r : Nat) (hr : r < n1), v1 ⟨r, hr⟩ = v2 ⟨r, hn ▸ hr⟩)
    (i : Nat) (hi : i < n1) :
    (decodeLowerBand n1 b1 lws).applyLTDiag (decodeDiagWeights n1 hasW1 wws) v1 ⟨i, hi⟩ =
      (decodeLowerBand n2 b2 lws).applyLTDiag (decodeDiagWeights n2 hasW2 wws) v2 ⟨i, hn ▸ hi⟩ := by
  subst hn hb hw
  congr 1; funext r; exact hv r.val r.isLt

public theorem apply_s6_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hApplyVec : Γ.Has "bwen_sc_apply_vec_banded" bwenScApplyVecBandedSpec)
    (C : ApplyCtx) {lPtr wPtr nAndB cholHiBit : BitVec 64}
    {outWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (P : ApplyPostTail C lPtr wPtr nAndB cholHiBit outWs')
    (hm0 : (array64 C.workPtr C.hdrWs ⋆ bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
      array64 (C.workPtr + 64#64) outWs' ⋆
      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length)) (C.wb.drop (64 + C.pb.length)) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = C.wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆ bytes C.workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness C.pb C.cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyS6 C.probPtr C.plen C.workPtr C.wlen C.nBV C.pBV lPtr wPtr nAndB cholHiBit
      (C.workPtr + 64#64)) m0 := by
  have hpwsB_mem : array64 C.probPtr C.pws = bytes C.probPtr C.pb := by
    rw [array64_eq_bytes C.probPtr C.pws (by
      have := bwenProbBytesSize_lt_2_60 C.nBV.toNat C.pBV.toNat C.ngBV.toNat
      have := C.hpwsL; omega), C.hpwsB]
  obtain ⟨hgeP, hxInL, hyInL, hProbSp⟩ :=
    prob_split_hdr_xy_tail C.hn1 C.hnM C.hp1 C.hpM C.hng C.hpwsL (base := C.probPtr)
  obtain ⟨hgeO, hxOut0L, hyOutL, hOutSp⟩ :=
    prob_split_hdr_xy_tail C.hn1 C.hnM C.hp1 C.hpM C.hng (by rw [P.houtWs'L]; exact C.hpwsL)
      (base := C.workPtr + 64#64)
  have hmSplit : (cell64 (C.workPtr + 16#64) (C.hdrWs.getD 2 0#64) ⋆
      cell64 (C.workPtr + 24#64) (C.hdrWs.getD 3 0#64) ⋆
      cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆ cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
      cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
      cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
      cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
      cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
      array64 (C.probPtr + 64#64) ((C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)) ⋆
      array64 (C.workPtr + 64#64 + 64#64) ((outWs'.drop 8).take (C.nBV.toNat * C.pBV.toNat)) ⋆
      array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
      (array64 C.condPtr (C.cws.take 8) ⋆
        (if spcHasNormalM C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
            if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)) ⋆
      array64 C.probPtr (C.pws.take 8) ⋆
      array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
        ((C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
      array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
        (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
      array64 (C.workPtr + 64#64) (outWs'.take 8) ⋆
      array64 (C.workPtr + 64#64 + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
        ((outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
      array64 (C.workPtr + 64#64 + BitVec.ofNat 64
        (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
        (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
        (C.wb.drop (64 + C.pb.length)) ⋆ R) m0 := by
    rw [array64_hdr8_split C.hhdrL, ← hpwsB_mem, hProbSp, P.hCondSplit, hOutSp] at hm0
    exact sep_cast hm0 (by fperm)
  have hwLenFin : wPtr ≠ 0#64 → C.wws.length = C.nBV.toNat ∧
      ∀ i : Fin C.nBV.toNat, f64IsFinite (C.wws.getD i.val 0#64) = true := by
    intro hw
    have hwf : spcHasWeights C.cflags = true := by rw [← P.hwPtrIff]; simp [hw]
    exact ⟨(C.hwwsEq hwf).2, P.hwFin hwf⟩
  unfold applyS6
  sym =>
    fsteps_nogrp
    tactic =>
      let xInAll := (C.pws.drop 8).take (C.nBV.toNat * C.pBV.toNat)
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (col, ()) mL =>
        ∃ (xOutCur : List (BitVec 64)) (eSq maxE : BitVec 64),
          col.toNat ≤ C.pBV.toNat ∧ xOutCur.length = C.nBV.toNat * C.pBV.toNat ∧
          0 ≤ f64ValRat maxE ∧
          (∀ (j : Nat), j < col.toNat → ∀ i : Fin C.nBV.toNat,
            f64IsFinite (xInAll.getD (j * C.nBV.toNat + i.val) 0#64) = true ∧
            f64IsFinite (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64) = true ∧
            (f64ValRat (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64) -
              (decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
                (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
                (fun r => f64ValRat (xInAll.getD (j * C.nBV.toNat + r.val) 0#64)) i).abs ≤
              f64ValRat maxE) ∧
          ((List.range col.toNat).foldl (fun acc j =>
            acc + if _hj : j < C.pBV.toNat then
              normSq (vecSub
                (fun i : Fin C.nBV.toNat =>
                  f64ValRat (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64))
                ((decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
                  (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
                  (fun r => f64ValRat (xInAll.getD (j * C.nBV.toNat + r.val) 0#64))))
            else 0) 0 ≤ f64ValRat eSq) ∧
          (cell64 (C.workPtr + 16#64) eSq ⋆ cell64 (C.workPtr + 24#64) maxE ⋆
            cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
            cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
            cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
            cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
            cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
            cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
            array64 (C.probPtr + 64#64) xInAll ⋆
            array64 (C.workPtr + 64#64 + 64#64) xOutCur ⋆
            array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
            (array64 C.condPtr (C.cws.take 8) ⋆
              (if spcHasNormalM C.cflags then
                array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
                  if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)) ⋆
            array64 C.probPtr (C.pws.take 8) ⋆
            array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
              ((C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
            array64 (C.probPtr + BitVec.ofNat 64
              (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
              (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
            array64 (C.workPtr + 64#64) (outWs'.take 8) ⋆
            array64 (C.workPtr + 64#64 + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
              ((outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
            array64 (C.workPtr + 64#64 + BitVec.ofNat 64
              (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
              (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
            bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
              (C.wb.drop (64 + C.pb.length)) ⋆ R) mL
      refine wp_loop_inv (ts := [i64]) Inv (fun (col, ()) _ => C.pBV.toNat - col.toNat)
        (fun J hJ => by
          sym =>
            fsteps_nogrp
            tactic =>
              refine ⟨(outWs'.drop 8).take (C.nBV.toNat * C.pBV.toNat),
                0#64, 0#64, Nat.zero_le _, hxOut0L, by rw [f64ValRat_zero]; exact Rat.le_refl,
                fun j hj => by simp at hj, by simp [f64ValRat_zero], ?_⟩
              exact sep_cast (by assumption) (by fperm))
        (fun J (col, ()) mL hInv ih => ?_)
      obtain ⟨xOutCur, eSq, maxE, hcolLe, hxCurL, hmaxENN, hPrev, hSumLe, hmL⟩ := hInv
      sym =>
        fstep
        fstep
        · fsteps_nogrp
          tactic =>
            have hcolLt : col.toNat < C.pBV.toNat := by assumption
            let xInCol := (xInAll.drop (col.toNat * C.nBV.toNat)).take C.nBV.toNat
            let xOutCol := (xOutCur.drop (col.toNat * C.nBV.toNat)).take C.nBV.toNat
            have hSpIn := array64_col_split (base := C.probPtr + 64#64) (colBV := col)
              (nBV := C.nBV) (ws := xInAll) hxInL hcolLt rfl C.hnM C.hpM
            have hSpOut := array64_col_split (base := C.workPtr + 64#64 + 64#64) (colBV := col)
              (nBV := C.nBV) (ws := xOutCur) hxCurL hcolLt rfl C.hnM C.hpM
            have hxInColL : xInCol.length = C.nBV.toNat := by
              have h1 : (col.toNat + 1) * C.nBV.toNat ≤ C.pBV.toNat * C.nBV.toNat :=
                Nat.mul_le_mul_right C.nBV.toNat hcolLt
              rw [Nat.succ_mul, Nat.mul_comm C.pBV.toNat C.nBV.toNat] at h1
              dsimp only [xInCol]; rw [List.length_take, List.length_drop, hxInL]; omega
            have hxOutColL : xOutCol.length = C.nBV.toNat := by
              have h1 : (col.toNat + 1) * C.nBV.toNat ≤ C.pBV.toNat * C.nBV.toNat :=
                Nat.mul_le_mul_right C.nBV.toNat hcolLt
              rw [Nat.succ_mul, Nat.mul_comm C.pBV.toNat C.nBV.toNat] at h1
              dsimp only [xOutCol]; rw [List.length_take, List.length_drop, hxCurL]; omega
            let outCurFull := outWs'.take 8 ++ xOutCur ++
              (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat ++
              outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)
            have ⟨_, _, _, _, hOCFmem⟩ := apply_rejoin_prob (base := C.workPtr + 64#64)
              (hdrWs := outWs'.take 8) (xWs := xOutCur)
              (yWs := (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat)
              (tailWs := outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat))
              (by rw [List.length_take]; omega) hxCurL hyOutL C.hnM C.hpM
            have hOCFLen8 : outCurFull.length * 8 = C.pb.length := by
              dsimp only [outCurFull]
              rw [List.length_append, List.length_append, List.length_append, List.length_take,
                List.length_drop, hxCurL, hyOutL, C.hpLenEq, ← C.hpwsL, ← P.houtWs'L]; omega
            by_cases hnullC : lPtr = 0#64 ∨ C.workPtr + 16#64 = 0#64 ∨
                C.probPtr + 64#64 + col * C.nBV * 8#64 = 0#64 ∨
                C.workPtr + 64#64 + 64#64 + col * C.nBV * 8#64 = 0#64
            · refine head_wp_call (vs := (lPtr, wPtr, C.probPtr + 64#64 + col * C.nBV * 8#64,
                C.workPtr + 64#64 + 64#64 + col * C.nBV * 8#64, nAndB, C.workPtr + 16#64, ())) rfl
                (hApplyVec _ mL _ X ⟨fun _ => ?_, fun h1 h2 h3 h4 _ _ _ _ => by
                  rcases hnullC with h | h | h | h
                  · exact absurd h h1
                  · exact absurd h h4
                  · exact absurd h h2
                  · exact absurd h h3⟩)
              sym =>
                fsteps_nogrp
                tactic =>
                  have hmErr : (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
                      cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
                      cell64 (C.workPtr + 16#64) eSq ⋆ cell64 (C.workPtr + 24#64) maxE ⋆
                      cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
                      cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
                      cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
                      cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
                      bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
                      array64 (C.workPtr + 64#64) outCurFull ⋆
                      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                        (C.wb.drop (64 + C.pb.length)) ⋆ R) mL := by
                    rw [← hpwsB_mem, hProbSp, P.hCondSplit, ← hOCFmem]
                    exact sep_cast hmL (by fperm)
                  exact wp_err5col_cells C.hworkNe C.hworkAl C.hwl C.hfit hOCFLen8 C.hwb60 hmErr hQ
            · have hlNeC : lPtr ≠ 0#64 := fun h => hnullC (Or.inl h)
              have heNeC : C.workPtr + 16#64 ≠ 0#64 := fun h => hnullC (Or.inr (Or.inl h))
              have hxInNe : C.probPtr + 64#64 + col * C.nBV * 8#64 ≠ 0#64 :=
                fun h => hnullC (Or.inr (Or.inr (Or.inl h)))
              have hxOutNe : C.workPtr + 64#64 + 64#64 + col * C.nBV * 8#64 ≠ 0#64 :=
                fun h => hnullC (Or.inr (Or.inr (Or.inr h)))
              have ha24 : C.workPtr + 16#64 + 8#64 = C.workPtr + 24#64 := by
                rw [BitVec.add_assoc]; rfl
              have hFrameC : (array64 (C.workPtr + 64#64 + 64#64 + col * C.nBV * 8#64) xOutCol ⋆
                  cell64 (C.workPtr + 16#64) eSq ⋆ cell64 (C.workPtr + 16#64 + 8#64) maxE ⋆
                  array64 lPtr C.lws ⋆
                  array64 (C.probPtr + 64#64 + col * C.nBV * 8#64) xInCol ⋆
                  (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
                  (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
                   cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
                   cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
                   cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
                   cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
                   cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
                   array64 (C.probPtr + 64#64) (xInAll.take (col.toNat * C.nBV.toNat)) ⋆
                   array64 (C.probPtr + 64#64 + col * C.nBV * 8#64 +
                     BitVec.ofNat 64 (8 * C.nBV.toNat))
                     ((xInAll.drop (col.toNat * C.nBV.toNat)).drop C.nBV.toNat) ⋆
                   array64 (C.workPtr + 64#64 + 64#64) (xOutCur.take (col.toNat * C.nBV.toNat)) ⋆
                   array64 (C.workPtr + 64#64 + 64#64 + col * C.nBV * 8#64 +
                     BitVec.ofNat 64 (8 * C.nBV.toNat))
                     ((xOutCur.drop (col.toNat * C.nBV.toNat)).drop C.nBV.toNat) ⋆
                   (array64 C.condPtr (C.cws.take 8) ⋆
                     (if spcHasNormalM C.cflags then
                       array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 +
                         (C.bBV.toNat + 1) * C.nBV.toNat +
                         if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)) ⋆
                   array64 C.probPtr (C.pws.take 8) ⋆
                   array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
                     ((C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
                   array64 (C.probPtr + BitVec.ofNat 64
                     (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
                     (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
                   array64 (C.workPtr + 64#64) (outWs'.take 8) ⋆
                   array64 (C.workPtr + 64#64 +
                     BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
                     ((outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
                   array64 (C.workPtr + 64#64 + BitVec.ofNat 64
                     (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
                     (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
                   bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                     (C.wb.drop (64 + C.pb.length)) ⋆ R)) mL := by
                rw [hSpIn, hSpOut] at hmL; rw [ha24]; exact sep_cast hmL (by fperm)
              refine head_wp_call (vs := (lPtr, wPtr, C.probPtr + 64#64 + col * C.nBV * 8#64,
                C.workPtr + 64#64 + 64#64 + col * C.nBV * 8#64, nAndB, C.workPtr + 16#64, ())) rfl
                (hApplyVec _ mL _ X ⟨fun hbad => by
                    rcases hbad with h | h | h | h | h | h | h | h <;>
                      first | exact absurd h hlNeC | exact absurd h hxInNe
                            | exact absurd h hxOutNe | exact absurd h heNeC
                            | (rw [P.hnAndBEq.1] at h; have := C.hn1; have := C.hnM; omega)
                            | (rw [P.hnAndBEq.2] at h; have := C.hbM; omega)
                            | (rw [P.hnAndBEq.1, P.hnAndBEq.2] at h; have := C.hbn; omega),
                  fun _ _ _ _ _ _ _ _ =>
                    ⟨C.lws, C.wws, xInCol, xOutCol, eSq, maxE, _,
                     hFrameC, by rw [P.hnAndBEq.1, P.hnAndBEq.2]; exact C.hlwsL,
                     by rw [P.hnAndBEq.1]; exact hxInColL, by rw [P.hnAndBEq.1]; exact hxOutColL,
                     by rw [P.hnAndBEq.1]; exact hwLenFin,
                     by rw [P.hnAndBEq.1, P.hnAndBEq.2]; exact P.hlFin,
                     fun okC colNew eSq' maxE' mC hcolNewL hmC hokC => ?_⟩⟩)
              have hcolNewLn : colNew.length = C.nBV.toNat := by
                rw [P.hnAndBEq.1] at hcolNewL; exact hcolNewL
              let xOutNext := xOutCur.take (col.toNat * C.nBV.toNat) ++ colNew ++
                (xOutCur.drop (col.toNat * C.nBV.toNat)).drop C.nBV.toNat
              obtain ⟨hxNextL, hgetCol, hgetPrev⟩ :=
                col_replace_getD hxCurL hcolLt hcolNewLn
              have hJoinOut := array64_col_join (base := C.workPtr + 64#64 + 64#64)
                (colBV := col) (nBV := C.nBV) hxCurL hcolLt rfl hcolNewLn C.hnM C.hpM
              have hmNext : (cell64 (C.workPtr + 16#64) eSq' ⋆ cell64 (C.workPtr + 24#64) maxE' ⋆
                  cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
                  cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
                  cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
                  cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
                  cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
                  cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
                  array64 (C.probPtr + 64#64) xInAll ⋆
                  array64 (C.workPtr + 64#64 + 64#64) xOutNext ⋆
                  array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
                  (array64 C.condPtr (C.cws.take 8) ⋆
                    (if spcHasNormalM C.cflags then
                      array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 +
                        (C.bBV.toNat + 1) * C.nBV.toNat +
                        if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)) ⋆
                  array64 C.probPtr (C.pws.take 8) ⋆
                  array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
                    ((C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
                  array64 (C.probPtr + BitVec.ofNat 64
                    (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
                    (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
                  array64 (C.workPtr + 64#64) (outWs'.take 8) ⋆
                  array64 (C.workPtr + 64#64 +
                    BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat)))
                    ((outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat) ⋆
                  array64 (C.workPtr + 64#64 + BitVec.ofNat 64
                    (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)))
                    (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)) ⋆
                  bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                    (C.wb.drop (64 + C.pb.length)) ⋆ R) mC := by
                rw [ha24] at hmC
                rw [hSpIn, ← hJoinOut]
                exact sep_cast hmC (by fperm)
              clear hmC
              cases okC
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    let outErrFull := outWs'.take 8 ++ xOutNext ++
                      (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat ++
                      outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat)
                    have ⟨_, _, _, _, hOEFmem⟩ := apply_rejoin_prob (base := C.workPtr + 64#64)
                      (hdrWs := outWs'.take 8) (xWs := xOutNext)
                      (yWs := (outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.nBV.toNat)
                      (tailWs := outWs'.drop (8 + C.nBV.toNat * C.pBV.toNat + C.nBV.toNat))
                      (by rw [List.length_take]; omega) hxNextL hyOutL C.hnM C.hpM
                    have hOEFLen8 : outErrFull.length * 8 = C.pb.length := by
                      dsimp only [outErrFull]
                      rw [List.length_append, List.length_append, List.length_append,
                        List.length_take, List.length_drop, hxNextL, hyOutL, C.hpLenEq, ← C.hpwsL,
                        ← P.houtWs'L]; omega
                    have hmErr : (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
                        cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
                        cell64 (C.workPtr + 16#64) eSq' ⋆ cell64 (C.workPtr + 24#64) maxE' ⋆
                        cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
                        cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
                        cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
                        cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
                        bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
                        array64 (C.workPtr + 64#64) outErrFull ⋆
                        bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                          (C.wb.drop (64 + C.pb.length)) ⋆ R) mC := by
                      rw [← hpwsB_mem, hProbSp, P.hCondSplit, ← hOEFmem]
                      exact sep_cast hmNext (by fperm)
                    exact wp_err5col_cells C.hworkNe C.hworkAl C.hwl C.hfit hOEFLen8 C.hwb60
                      hmErr hQ
              · obtain ⟨_, _, _, _, _, _, _, hmaxE'Ge, hFinC, hSumC, hMaxC⟩ := hokC rfl
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h1 : (1 : BitVec 64).toNat = 1 := rfl
                      have hcol1 : (col + (1 : BitVec 64)).toNat = col.toNat + 1 := by
                        have hpM := C.hpM; unfold bwenMaxDim at hpM
                        rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
                      omega
                  · tactic =>
                      have h1 : (1 : BitVec 64).toNat = 1 := rfl
                      have hcol1 : (col + (1 : BitVec 64)).toNat = col.toNat + 1 := by
                        have hpM := C.hpM; unfold bwenMaxDim at hpM
                        rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
                      have hgetInCol : ∀ i : Fin C.nBV.toNat,
                          xInCol.getD i.val 0#64 =
                            xInAll.getD (col.toNat * C.nBV.toNat + i.val) 0#64 := by
                        intro i
                        dsimp only [xInCol]
                        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                          List.getElem?_take_of_lt i.isLt, List.getElem?_drop]
                      refine ⟨xOutNext, eSq', maxE',
                        by omega, hxNextL, Rat.le_trans hmaxENN hmaxE'Ge, ?_, ?_, hmNext⟩
                      · intro j hj i
                        rw [hcol1] at hj
                        by_cases hltj : j < col.toNat
                        · obtain ⟨h1, h2, h3⟩ := hPrev j hltj i
                          rw [hgetPrev j i hltj]
                          exact ⟨h1, h2, Rat.le_trans h3 hmaxE'Ge⟩
                        · have hjeq : j = col.toNat := by omega
                          subst hjeq
                          let hi' : Fin (nAndB &&& 0xFFFFFFFF#64).toNat :=
                            ⟨i.val, by rw [P.hnAndBEq.1]; exact i.isLt⟩
                          have hFinI := hFinC hi'
                          have hMaxI := hMaxC hi'
                          rw [hgetCol i]
                          refine ⟨by rw [← hgetInCol i]; exact hFinI.1, hFinI.2, ?_⟩
                          have hvec := applyLTDiag_cast_eq C.lws C.wws
                            (fun r => f64ValRat (xInCol.getD r.val 0#64))
                            (fun r => f64ValRat (xInAll.getD (col.toNat * C.nBV.toNat + r.val)
                              0#64))
                            P.hnAndBEq.1 P.hnAndBEq.2 P.hwPtrIff
                            (fun r hr => by
                              dsimp only; rw [hgetInCol ⟨r, P.hnAndBEq.1 ▸ hr⟩])
                            i.val (by rw [P.hnAndBEq.1]; exact i.isLt)
                          dsimp only at hMaxI
                          rw [hvec] at hMaxI; exact hMaxI
                      · rw [hcol1, List.range_succ, List.foldl_append]
                        simp only [List.foldl_cons, List.foldl_nil, dite_eq_left hcolLt]
                        have hcongr := foldl_range_add_congr col.toNat
                          (fun j => if _hj : j < C.pBV.toNat then
                            normSq (vecSub
                              (fun i : Fin C.nBV.toNat =>
                                f64ValRat (xOutNext.getD (j * C.nBV.toNat + i.val) 0#64))
                              ((decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
                                (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
                                (fun r => f64ValRat (xInAll.getD (j * C.nBV.toNat + r.val) 0#64))))
                          else 0)
                          (fun j => if _hj : j < C.pBV.toNat then
                            normSq (vecSub
                              (fun i : Fin C.nBV.toNat =>
                                f64ValRat (xOutCur.getD (j * C.nBV.toNat + i.val) 0#64))
                              ((decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
                                (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
                                (fun r => f64ValRat (xInAll.getD (j * C.nBV.toNat + r.val) 0#64))))
                          else 0) 0 (fun j hj => by
                            rw [dite_eq_left (by omega : j < C.pBV.toNat),
                              dite_eq_left (by omega : j < C.pBV.toNat)]
                            congr 1; funext i; unfold vecSub; dsimp only; rw [hgetPrev j i hj])
                        rw [hcongr]
                        have hnormEq : normSq (vecSub
                            (fun i : Fin C.nBV.toNat =>
                              f64ValRat (xOutNext.getD (col.toNat * C.nBV.toNat + i.val) 0#64))
                            ((decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).applyLTDiag
                              (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
                              (fun r => f64ValRat (xInAll.getD (col.toNat * C.nBV.toNat + r.val)
                                0#64)))) =
                            normSq (vecSub (fun i : Fin (nAndB &&& 0xFFFFFFFF#64).toNat =>
                              f64ValRat (colNew.getD i.val 0#64))
                              ((decodeLowerBand (nAndB &&& 0xFFFFFFFF#64).toNat
                                (nAndB >>> 32#64).toNat C.lws).applyLTDiag
                                (decodeDiagWeights (nAndB &&& 0xFFFFFFFF#64).toNat
                                  (wPtr != 0#64) C.wws)
                                (fun r => f64ValRat (xInCol.getD r.val 0#64)))) := by
                          unfold normSq
                          refine finSum_congr_eq P.hnAndBEq.1.symm _ _ fun i hi => ?_
                          unfold vecSub; dsimp only; rw [hgetCol ⟨i, hi⟩]
                          congr 2
                          exact applyLTDiag_cast_eq C.lws C.wws
                            (fun r => f64ValRat (xInAll.getD (col.toNat * C.nBV.toNat + r.val)
                              0#64))
                            (fun r => f64ValRat (xInCol.getD r.val 0#64))
                            P.hnAndBEq.1.symm P.hnAndBEq.2.symm P.hwPtrIff.symm
                            (fun r hr => by dsimp only; rw [hgetInCol ⟨r, hr⟩])
                            i hi
                        rw [hnormEq]
                        exact Rat.le_trans (Rat.add_le_add_right.mpr hSumLe) hSumC
        · tactic =>
            have hge : ¬ col.toNat < C.pBV.toNat := by assumption
            have hcolEq : col.toNat = C.pBV.toNat := by omega
            rw [hcolEq] at hPrev hSumLe
            exact apply_s6_exit_wp hSqrtHi hApplyVec C P hxCurL hmaxENN hPrev hSumLe hmL hQ

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
