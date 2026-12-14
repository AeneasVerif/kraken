/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.Entry`: FrameCalc V2 WP for `bwen_ruq_check_bytes`

Verifies the top-level exported byte-buffer entrypoint `bwen_ruq_check_bytes` against
`bwenRuqCheckBytesSpec` (`<= std3`, `0` sorry, `0` maxHeartbeats), proving full memory safety,
`rc ∈ {0, 1}`, and the standalone non-vacuous `BwenRuqCheckBytesWitness pb cb wb'` on `rc = 1`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Entry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Byte/Word Framing Helpers -/

private theorem bv_add_toNat_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv_mul_toNat_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem getElem_eq_getD_eq (ws : List (BitVec 64)) {i : Nat} (hi : i < ws.length)
    {j : Nat} (hij : i = j) : ws[i]'hi = ws.getD j 0#64 := by
  subst hij; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem bytes64_take (ws : List (BitVec 64)) :
    ∀ k : Nat, (bytes64 ws).take (k * 8) = bytes64 (ws.take k)
  | 0 => by simp [bytes64]
  | k + 1 => by
    cases ws with
    | nil => simp [bytes64]
    | cons w rest =>
      have hlen : (bytes64 [w]).length = 8 := by rw [bytes64_length]; rfl
      have hcons : bytes64 (w :: rest) = bytes64 [w] ++ bytes64 rest := by
        simp [bytes64, List.flatMap_cons]
      have htakeC : (w :: rest).take (k + 1) = w :: rest.take k := rfl
      rw [hcons, htakeC, show bytes64 (w :: rest.take k) = bytes64 [w] ++ bytes64 (rest.take k)
        by simp [bytes64, List.flatMap_cons]]
      rw [show (k + 1) * 8 = 8 + k * 8 by omega, List.take_append, hlen]
      rw [List.take_of_length_le (by rw [hlen]; omega), Nat.add_sub_cancel_left]
      rw [bytes64_take rest k]

private theorem bytes_split_at (p : BitVec 64) (bs : List UInt8) {k : Nat}
    (hk : k ≤ bs.length) (hbig : bs.length < 2 ^ 60) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hsp := eq_append_At p (bs.take k) (bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at hsp
  exact hsp

private theorem array64_split4 (p : BitVec 64) (ws : List (BitVec 64)) (h4 : 4 ≤ ws.length) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       cell64 (p + 16#64) (ws.getD 2 0#64) ⋆ cell64 (p + 24#64) (ws.getD 3 0#64) ⋆
       array64 (p + 32#64) (ws.drop 4)) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at h4 <;> try omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.drop_succ_cons, List.drop_zero, array64_cons]
  have ha1 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3]; fperm

private theorem array64_join4 (p w0 w1 w2 w3 : BitVec 64) (rest : List (BitVec 64)) :
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
     array64 (p + 32#64) rest) =
    array64 p (w0 :: w1 :: w2 :: w3 :: rest) := by
  have h := array64_split4 p (w0 :: w1 :: w2 :: w3 :: rest) (by simp)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.drop_succ_cons, List.drop_zero] using h.symm

private theorem array64_split8 (p : BitVec 64) (ws : List (BitVec 64)) (h8 : 8 ≤ ws.length) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       cell64 (p + 16#64) (ws.getD 2 0#64) ⋆ cell64 (p + 24#64) (ws.getD 3 0#64) ⋆
       cell64 (p + 32#64) (ws.getD 4 0#64) ⋆ cell64 (p + 40#64) (ws.getD 5 0#64) ⋆
       cell64 (p + 48#64) (ws.getD 6 0#64) ⋆ cell64 (p + 56#64) (ws.getD 7 0#64) ⋆
       array64 (p + 64#64) (ws.drop 8)) := by
  have hlen8 : (ws.take 8).length = 8 := by rw [List.length_take]; omega
  have happ := array64_append p (ws.take 8) (ws.drop 8)
  rw [List.take_append_drop, hlen8, array64_hdr8_split hlen8] at happ
  have hg : ∀ i < 8, (ws.take 8).getD i 0#64 = ws.getD i 0#64 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
    hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)] at happ
  rw [happ]

private theorem array64_join8 (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (rest : List (BitVec 64)) :
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
     cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
     cell64 (p + 56#64) w7 ⋆ array64 (p + 64#64) rest) =
    array64 p ([w0, w1, w2, w3, w4, w5, w6, w7] ++ rest) := by
  have happ := array64_append p [w0, w1, w2, w3, w4, w5, w6, w7] rest
  rw [← array64_hdr8_join p w0 w1 w2 w3 w4 w5 w6 w7] at happ
  rw [happ]; fperm

/-! ## 2. Sub-ASTs & Reusable `ruq_fail_err` WP Helpers -/

private c0_subexpr! ePoolHdr from bwen_ruq_check_bytes_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! ePoolBounds from ePoolHdr at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! ePoolFloats from ePoolBounds at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! ePoolTailFlag from ePoolFloats at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT]

private c0_subexpr! eCertHdr from ePoolTailFlag at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! eCertBounds from eCertHdr at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! eCalls from eCertBounds at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF]

private c0_subexpr! eFail1 from bwen_ruq_check_bytes_body at [to_group 1, body 0]
private c0_subexpr! eFail2 from eCalls at [to_jnz 1, jnzF]
private c0_subexpr! eFail3 from eCalls at [to_jnz 1, jnzT, to_jnz 1, jnzF]
private c0_subexpr! eFail4 from eCalls at [to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF]

private theorem fail1_bytes_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {poolPtr certPtr workPtr wlen : BitVec 64} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hwLen : wlen.toNat = wb.length) (hwbBig : wb.length < 2 ^ 60)
    (hMem : (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hFail : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (eFail1 workPtr wlen) mem := by
  unfold eFail1
  by_cases h64 : 64 ≤ wb.length
  · have hsp := bytes_split_at workPtr wb h64 hwbBig
    obtain ⟨ws8, hws8B, hws8L, hws8A⟩ :=
      bytes_mod8_to_array64 (p := workPtr) (bs := wb.take 64)
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    have h8 : ws8.length = 8 := by rw [List.length_take] at hws8L; omega
    have hMemSp : (bytes poolPtr pb ⋆ bytes certPtr cb ⋆
        cell64 workPtr (ws8.getD 0 0#64) ⋆ cell64 (workPtr + 8#64) (ws8.getD 1 0#64) ⋆
        cell64 (workPtr + 16#64) (ws8.getD 2 0#64) ⋆ cell64 (workPtr + 24#64) (ws8.getD 3 0#64) ⋆
        cell64 (workPtr + 32#64) (ws8.getD 4 0#64) ⋆ cell64 (workPtr + 40#64) (ws8.getD 5 0#64) ⋆
        cell64 (workPtr + 48#64) (ws8.getD 6 0#64) ⋆ cell64 (workPtr + 56#64) (ws8.getD 7 0#64) ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) mem := by
      rw [hsp, ← hws8A, array64_hdr8_split h8] at hMem
      exact sep_cast hMem (by fperm)
    clear hMem
    have hPass : ∀ (m' : Mem 64),
        (bytes poolPtr pb ⋆ bytes certPtr cb ⋆
          cell64 workPtr 0#64 ⋆ cell64 (workPtr + 8#64) 1#64 ⋆
          cell64 (workPtr + 16#64) 0#64 ⋆ cell64 (workPtr + 24#64) 0#64 ⋆
          cell64 (workPtr + 32#64) 0#64 ⋆ cell64 (workPtr + 40#64) 0#64 ⋆
          cell64 (workPtr + 48#64) 0#64 ⋆ cell64 (workPtr + 56#64) 0#64 ⋆
          bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' → Q (0#64, ()) m' := fun m' hm' => by
      let wb' := bytes64 [0#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++ wb.drop 64
      have h64b : (bytes64 [0#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).length = 64 := by
        rw [bytes64_length]; rfl
      have hwb'L : wb'.length = wb.length := by simp [wb', h64b]; omega
      have hjoin : (cell64 workPtr 0#64 ⋆ cell64 (workPtr + 8#64) 1#64 ⋆
          cell64 (workPtr + 16#64) 0#64 ⋆ cell64 (workPtr + 24#64) 0#64 ⋆
          cell64 (workPtr + 32#64) 0#64 ⋆ cell64 (workPtr + 40#64) 0#64 ⋆
          cell64 (workPtr + 48#64) 0#64 ⋆ cell64 (workPtr + 56#64) 0#64 ⋆
          bytes (workPtr + 64#64) (wb.drop 64)) = bytes workPtr wb' := by
        have h1 := array64_hdr8_join workPtr 0#64 1#64 0#64 0#64 0#64 0#64 0#64 0#64
        have h2 := array64_eq_bytes workPtr [0#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
          (by decide)
        have h3 := eq_append_At workPtr (bytes64 [0#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64])
          (wb.drop 64) (by rw [h64b, List.length_drop]; omega)
        rw [h64b] at h3
        calc _ = (array64 workPtr [0#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
                  bytes (workPtr + 64#64) (wb.drop 64)) := by rw [← h1]
          _ = bytes workPtr wb' := by rw [h2]; exact h3.symm
      exact hFail wb' m' hwb'L (by rw [← hjoin]; exact sep_cast hm' (by fperm))
    have hNoTouch : Q (0#64, ()) mem := by
      have hjoin : (cell64 workPtr (ws8.getD 0 0#64) ⋆ cell64 (workPtr + 8#64) (ws8.getD 1 0#64) ⋆
          cell64 (workPtr + 16#64) (ws8.getD 2 0#64) ⋆ cell64 (workPtr + 24#64) (ws8.getD 3 0#64) ⋆
          cell64 (workPtr + 32#64) (ws8.getD 4 0#64) ⋆ cell64 (workPtr + 40#64) (ws8.getD 5 0#64) ⋆
          cell64 (workPtr + 48#64) (ws8.getD 6 0#64) ⋆ cell64 (workPtr + 56#64) (ws8.getD 7 0#64) ⋆
          bytes (workPtr + 64#64) (wb.drop 64)) = bytes workPtr wb := by
        rw [hsp, ← hws8A, array64_hdr8_split h8]
      exact hFail wb mem rfl (by rw [← hjoin]; exact sep_cast hMemSp (by fperm))
    sym =>
      fsteps
      · tactic => exact hPass _ (by framecalc)
      · tactic => exact hNoTouch
      · tactic => exact hNoTouch
  · have hlt : wlen.toNat < 64 := by omega
    sym =>
      fsteps
      · tactic => exact hFail wb mem rfl hMem
      · tactic => exact hFail wb mem rfl hMem

private theorem fail_arr_post {poolPtr certPtr workPtr : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (_hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (_hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hwLen : wws.length * 8 = wb.length) (hwbBig : wb.length < 2 ^ 60)
    (h8 : 8 ≤ wws.length) (code : BitVec 64)
    (hm' : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      cell64 workPtr 0#64 ⋆ cell64 (workPtr + 8#64) code ⋆
      cell64 (workPtr + 16#64) 0#64 ⋆ cell64 (workPtr + 24#64) 0#64 ⋆
      cell64 (workPtr + 32#64) 0#64 ⋆ cell64 (workPtr + 40#64) 0#64 ⋆
      cell64 (workPtr + 48#64) 0#64 ⋆ cell64 (workPtr + 56#64) 0#64 ⋆
      array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m')
    (hPost : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m') :
    Q (0#64, ()) m' := by
  let wws' := [0#64, code, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++ wws.drop 8
  have hw'L : wws'.length = wws.length := by simp [wws']; omega
  have hbytesL : (bytes64 wws').length = wb.length := by rw [bytes64_length, hw'L]; omega
  have hjoin := array64_join8 workPtr 0#64 code 0#64 0#64 0#64 0#64 0#64 0#64 (wws.drop 8)
  have heqB := array64_eq_bytes workPtr wws' (by rw [hw'L]; omega)
  exact hPost (bytes64 wws') m' hbytesL
    (by rw [← hpA, ← hcA, ← heqB, ← hjoin]; exact sep_cast hm' (by fperm))

private theorem fail1_arr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {poolPtr certPtr workPtr wlen : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hFail : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (eFail1 workPtr wlen) mem := by
  have hMemSp : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      cell64 workPtr (wws.getD 0 0#64) ⋆ cell64 (workPtr + 8#64) (wws.getD 1 0#64) ⋆
      cell64 (workPtr + 16#64) (wws.getD 2 0#64) ⋆ cell64 (workPtr + 24#64) (wws.getD 3 0#64) ⋆
      cell64 (workPtr + 32#64) (wws.getD 4 0#64) ⋆ cell64 (workPtr + 40#64) (wws.getD 5 0#64) ⋆
      cell64 (workPtr + 48#64) (wws.getD 6 0#64) ⋆ cell64 (workPtr + 56#64) (wws.getD 7 0#64) ⋆
      array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) mem := by
    rw [array64_split8 workPtr wws h8] at hMem; exact sep_cast hMem (by fperm)
  clear hMem
  have h64 : 64 ≤ wlen.toNat := by omega
  unfold eFail1
  sym =>
    fsteps
    tactic => exact fail_arr_post hpB hpA hcB hcA hwLen hwbBig h8 1#64 (by framecalc) hFail

private theorem fail2_arr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {poolPtr certPtr workPtr wlen : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hFail : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (eFail2 workPtr wlen) mem := by
  have hMemSp : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      cell64 workPtr (wws.getD 0 0#64) ⋆ cell64 (workPtr + 8#64) (wws.getD 1 0#64) ⋆
      cell64 (workPtr + 16#64) (wws.getD 2 0#64) ⋆ cell64 (workPtr + 24#64) (wws.getD 3 0#64) ⋆
      cell64 (workPtr + 32#64) (wws.getD 4 0#64) ⋆ cell64 (workPtr + 40#64) (wws.getD 5 0#64) ⋆
      cell64 (workPtr + 48#64) (wws.getD 6 0#64) ⋆ cell64 (workPtr + 56#64) (wws.getD 7 0#64) ⋆
      array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) mem := by
    rw [array64_split8 workPtr wws h8] at hMem; exact sep_cast hMem (by fperm)
  clear hMem
  have h64 : 64 ≤ wlen.toNat := by omega
  unfold eFail2
  sym =>
    fsteps
    tactic => exact fail_arr_post hpB hpA hcB hcA hwLen hwbBig h8 2#64 (by framecalc) hFail

private theorem fail3_arr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {poolPtr certPtr workPtr wlen : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hFail : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (eFail3 workPtr wlen) mem := by
  have hMemSp : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      cell64 workPtr (wws.getD 0 0#64) ⋆ cell64 (workPtr + 8#64) (wws.getD 1 0#64) ⋆
      cell64 (workPtr + 16#64) (wws.getD 2 0#64) ⋆ cell64 (workPtr + 24#64) (wws.getD 3 0#64) ⋆
      cell64 (workPtr + 32#64) (wws.getD 4 0#64) ⋆ cell64 (workPtr + 40#64) (wws.getD 5 0#64) ⋆
      cell64 (workPtr + 48#64) (wws.getD 6 0#64) ⋆ cell64 (workPtr + 56#64) (wws.getD 7 0#64) ⋆
      array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) mem := by
    rw [array64_split8 workPtr wws h8] at hMem; exact sep_cast hMem (by fperm)
  clear hMem
  have h64 : 64 ≤ wlen.toNat := by omega
  unfold eFail3
  sym =>
    fsteps
    tactic => exact fail_arr_post hpB hpA hcB hcA hwLen hwbBig h8 3#64 (by framecalc) hFail

private theorem fail4_arr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {poolPtr certPtr workPtr wlen : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hFail : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (eFail4 workPtr wlen) mem := by
  have hMemSp : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      cell64 workPtr (wws.getD 0 0#64) ⋆ cell64 (workPtr + 8#64) (wws.getD 1 0#64) ⋆
      cell64 (workPtr + 16#64) (wws.getD 2 0#64) ⋆ cell64 (workPtr + 24#64) (wws.getD 3 0#64) ⋆
      cell64 (workPtr + 32#64) (wws.getD 4 0#64) ⋆ cell64 (workPtr + 40#64) (wws.getD 5 0#64) ⋆
      cell64 (workPtr + 48#64) (wws.getD 6 0#64) ⋆ cell64 (workPtr + 56#64) (wws.getD 7 0#64) ⋆
      array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) mem := by
    rw [array64_split8 workPtr wws h8] at hMem; exact sep_cast hMem (by fperm)
  clear hMem
  have h64 : 64 ≤ wlen.toNat := by omega
  unfold eFail4
  sym =>
    fsteps
    tactic => exact fail_arr_post hpB hpA hcB hcA hwLen hwbBig h8 4#64 (by framecalc) hFail

/-! ## 3. Phase 4: Calls (`dedup` → `ebic` → `boltzmann_pips`) & Final Header Write (`eCalls`) -/

private theorem entry_calls_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDedup : Γ.Has "ruq_check_dedup" ruqCheckDedupSpec)
    (hEbic : Γ.Has "ruq_check_ebic" ruqCheckEbicSpec)
    (hBp : Γ.Has "ruq_check_boltzmann_pips" ruqCheckBoltzmannPipsSpec)
    {poolPtr certPtr workPtr wlen mBV bestBV : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hPoolHdr : PoolHdrValid pws) (hCertHdr : CertHdrValid pws cws)
    (hmEq : mBV = cws.getD 2 0#64) (hbestEq : bestBV = cws.getD 3 0#64)
    (hwFit : ruqOutHdrWords + 4 * (cws.getD 2 0#64).toNat + 2 * (pws.getD 4 0#64).toNat + 4 ≤
      wws.length)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hPost : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenRuqCheckBytesWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (eCalls poolPtr certPtr workPtr wlen mBV bestBV) mem := by
  have h8 : 8 ≤ wws.length := by unfold ruqOutHdrWords at hwFit; omega
  have hFail0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hL hm' => hPost 0#64 wb' m' hL (Or.inl rfl) hm' (fun h => by cases h)
  unfold eCalls
  sym =>
    fcall hDedup; rename_i okD hDedSpec; fsteps_nogrp
    · ftactic =>
        have hokD : okD = true := by assumption
        have hDedV : DedupValid pws cws := hDedSpec hokD
        sym =>
          fcall hEbic; rename_i okE wws1 m1 hwws1L hEbicSpec; fsteps_nogrp
          · ftactic =>
              have hokE : okE = true := by assumption
              have hEbV : EbicValid pws cws wws1 := hEbicSpec hokE
              sym =>
                fcall hBp; rename_i okB wws2 m2 hwws2L hBpSpec; fsteps_nogrp
                · ftactic =>
                    have hokB : okB = true := by assumption
                    obtain ⟨P, C, O, hdecP, hdecC, hdecO, hRat⟩ := hBpSpec hokB
                    have h4 : 4 ≤ wws2.length := by omega
                    have hm2Sp : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
                        cell64 workPtr (wws2.getD 0 0#64) ⋆
                        cell64 (workPtr + 8#64) (wws2.getD 1 0#64) ⋆
                        cell64 (workPtr + 16#64) (wws2.getD 2 0#64) ⋆
                        cell64 (workPtr + 24#64) (wws2.getD 3 0#64) ⋆
                        array64 (workPtr + 32#64) (wws2.drop 4) ⋆ R) m2 := by
                      have hcur : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
                          array64 workPtr wws2 ⋆ R) m2 := sep_cast (by assumption) (by fperm)
                      rw [array64_split4 workPtr wws2 h4] at hcur
                      exact sep_cast hcur (by fperm)
                    sym =>
                      fsteps
                      tactic =>
                        let wwsF : List (BitVec 64) :=
                          1#64 :: 0#64 :: mBV :: bestBV :: wws2.drop 4
                        have hwFL : wwsF.length = wws.length := by
                          simp [wwsF, hwws2L, hwws1L]; omega
                        have hjoin4 := array64_join4 workPtr 1#64 0#64 mBV bestBV (wws2.drop 4)
                        have heqB := array64_eq_bytes workPtr wwsF (by rw [hwFL]; omega)
                        have hwb'L : (bytes64 wwsF).length = wb.length := by
                          rw [bytes64_length, hwFL]; omega
                        refine hPost 1#64 (bytes64 wwsF) _ hwb'L (Or.inr rfl) ?_ (fun _ => ?_)
                        · rw [← hpA, ← hcA, ← heqB, ← hjoin4]
                          framecalc
                        obtain ⟨P', hdecP', _, _, hncP', hnpP', hkcP', _⟩ :=
                          decodeRuqPoolWords_of_valid hPoolHdr hDedV
                        rw [hdecP] at hdecP'; cases hdecP'
                        obtain ⟨C', hdecC', hmC', hbestC', _⟩ :=
                          decodeRuqCertWords_of_valid hCertHdr hDedV hnpP' hkcP'
                        rw [hdecC] at hdecC'; cases hdecC'
                        have hmBVeq : mBV = BitVec.ofNat 64 C.mDedup := by
                          rw [hmEq, hmC', BitVec.ofNat_toNat, BitVec.setWidth_eq]
                        have hbestBVeq : bestBV = BitVec.ofNat 64 C.bestIdx.val := by
                          rw [hbestEq, hbestC', BitVec.ofNat_toNat, BitVec.setWidth_eq]
                        let outN := ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps
                        let ows := wwsF.take outN
                        have howsEq : ows =
                            [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
                              (wws2.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps) := by
                          dsimp only [ows, wwsF, outN]
                          rw [hmBVeq, hbestBVeq]
                          unfold ruqOutHdrWords
                          rw [show 8 + 4 * C.mDedup + 2 * P.nComps =
                            (4 + 4 * C.mDedup + 2 * P.nComps) + 1 + 1 + 1 + 1 by omega]
                          simp [List.take_succ_cons]
                        refine ⟨pws, cws, ows, P, C, O, hpB, hdecP, hcB, hdecC, ?_,
                          (bytes64_take wwsF outN).symm, by rw [howsEq]; exact hdecO, hRat⟩
                        rw [hwb'L, ← hwLen]; unfold ruqWorkBytesSize
                        rw [hmC', hncP']; omega
                · ftactic =>
                    exact fail4_arr_wp hpB hpA hcB hcA (by rw [hwws2L, hwws1L, hwLen]) hwlenEq
                      hwbBig (by omega) hwNZ hwAl (sep_cast (by assumption) (by fperm)) hFail0
          · ftactic =>
              exact fail3_arr_wp hpB hpA hcB hcA (by rw [hwws1L, hwLen]) hwlenEq
                hwbBig (by omega) hwNZ hwAl (sep_cast (by assumption) (by fperm)) hFail0
    · ftactic =>
        exact fail2_arr_wp hpB hpA hcB hcA hwLen hwlenEq hwbBig h8 hwNZ hwAl hMem hFail0

/-! ## 4. Phase 3: `RUQ1` Cert Header & Work-Size Validation (`eCertHdr`) -/

private theorem entry_cert_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDedup : Γ.Has "ruq_check_dedup" ruqCheckDedupSpec)
    (hEbic : Γ.Has "ruq_check_ebic" ruqCheckEbicSpec)
    (hBp : Γ.Has "ruq_check_boltzmann_pips" ruqCheckBoltzmannPipsSpec)
    {poolPtr certPtr clen workPtr wlen ncBV npBV kcBV : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hcLen : cws.length * 8 = cb.length) (hclenEq : clen.toNat = cb.length)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60) (hc8 : 8 ≤ cws.length) (hw8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hPoolHdr : PoolHdrValid pws)
    (hncEq : ncBV = pws.getD 4 0#64) (hnpEq : npBV = pws.getD 5 0#64)
    (hkcEq : kcBV = pws.getD 6 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hPost : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenRuqCheckBytesWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (eCertHdr poolPtr certPtr clen workPtr wlen ncBV npBV kcBV) mem := by
  have hFail0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hL hm' => hPost 0#64 wb' m' hL (Or.inl rfl) hm' (fun h => by cases h)
  have hFailArr : wp Γ Q X (eFail1 workPtr wlen) mem :=
    fail1_arr_wp hpB hpA hcB hcA hwLen hwlenEq hwbBig hw8 hwNZ hwAl hMem hFail0
  have hncM : ncBV.toNat ≤ 65536 := by rw [hncEq]; exact hPoolHdr.2.2.2.2.2.2.2.2.1
  have hnpM : npBV.toNat ≤ 4096 := by rw [hnpEq]; exact hPoolHdr.2.2.2.2.2.2.2.2.2.2.1
  have hkcM : kcBV.toNat ≤ 63 := by rw [hkcEq]; exact hPoolHdr.2.2.2.2.2.2.2.2.2.2.2.1
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  unfold eCertHdr
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_ (fun _ _ hm' => hm' ▸ hFailArr)
  intro JsM hJsM
  sym =>
    fsteps_nogrp
    · tactic => exact hJsM () mem rfl
    · tactic => exact hJsM () mem rfl
    · ftactic =>
        have hMag : cws.getD 0 0#64 = ruqCertMagic := by
          rw [← getElem_eq_getD_eq cws (by omega) rfl]; assumption
        have hVer : cws.getD 1 0#64 = ruqWireVer := by
          rw [← getElem_eq_getD_eq cws (by omega) rfl]; assumption
        refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_
          (fun _ _ hm' => hm' ▸ hFailArr)
        intro JsB hJsB
        sym =>
          fsteps_nogrp
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl
          · ftactic => exact hFailArr
          · ftactic =>
              have hmBVeq : cws[2]'(by omega) = cws.getD 2 0#64 :=
                getElem_eq_getD_eq cws (by omega) rfl
              have hbBVeq : cws[3]'(by omega) = cws.getD 3 0#64 :=
                getElem_eq_getD_eq cws (by omega) rfl
              have htolEq : cws[4]'(by omega) = cws.getD 4 0#64 :=
                getElem_eq_getD_eq cws (by omega) rfl
              have hf5Eq : cws[5]'(by omega) = cws.getD 5 0#64 :=
                getElem_eq_getD_eq cws (by omega) rfl
              have hf6Eq : cws[6]'(by omega) = cws.getD 6 0#64 :=
                getElem_eq_getD_eq cws (by omega) rfl
              have hf7Eq : cws[7]'(by omega) = cws.getD 7 0#64 :=
                getElem_eq_getD_eq cws (by omega) rfl
              have hmNZ : cws[2]'(by omega) ≠ 0#64 := by assumption
              have hm1 : 1 ≤ (cws.getD 2 0#64).toNat := by
                rw [← hmBVeq]; have : (cws[2]'(by omega)).toNat ≠ 0 := fun h =>
                  hmNZ (BitVec.eq_of_toNat_eq h)
                omega
              have hmLeNp : (cws.getD 2 0#64).toNat ≤ (pws.getD 5 0#64).toNat := by
                rw [← hmBVeq, ← hnpEq]; omega
              have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat := by
                rw [← hmBVeq, ← hbBVeq]; omega
              have htolF0 : f64IsFinite (cws[4]'(by omega)) = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have htolF : f64IsFinite (cws.getD 4 0#64) = true := by rw [← htolEq]; exact htolF0
              have htol0 : (0 : Rat) ≤ f64ValRat (cws.getD 4 0#64) := by
                rw [← htolEq]
                have hge := (fcmpLeaf_eq_rat_ge htolF0 f64IsFinite_zero_c).mp (by assumption)
                rwa [f64ValRat_zero] at hge
              have hf5 : cws.getD 5 0#64 = 0#64 := by rw [← hf5Eq]; assumption
              have hf6 : cws.getD 6 0#64 = 0#64 := by rw [← hf6Eq]; assumption
              have htot : (cws.getD 7 0#64).toNat = cws.length * 8 := by
                have h : cws[7]'(by omega) = clen := by assumption
                rw [← hf7Eq, h, hclenEq, hcLen]
              have h3n : (3#64 : BitVec 64).toNat = 3 := rfl
              have h8n : (8#64 : BitVec 64).toNat = 8 := rfl
              have hcsz : cws.length * 8 =
                  ruqCertBytesSize (pws.getD 5 0#64).toNat (cws.getD 2 0#64).toNat
                    (pws.getD 6 0#64).toNat := by
                have hcl : clen = ((8#64 + npBV) + (cws[2]'(by omega)) * (3#64 + kcBV)) * 8#64 := by
                  assumption
                have hmM : (cws[2]'(by omega)).toNat ≤ 4096 := by
                  rw [hmBVeq]; rw [← hnpEq] at hmLeNp; omega
                have h1 : (8#64 + npBV).toNat = 8 + npBV.toNat := bv_add_toNat_small (by omega)
                have h2 : (3#64 + kcBV).toNat = 3 + kcBV.toNat := bv_add_toNat_small (by omega)
                have hmulB : (cws[2]'(by omega)).toNat * (3 + kcBV.toNat) ≤ 4096 * 66 :=
                  Nat.mul_le_mul hmM (show 3 + kcBV.toNat ≤ 66 by omega)
                have h3 : ((cws[2]'(by omega)) * (3#64 + kcBV)).toNat =
                    (cws[2]'(by omega)).toNat * (3 + kcBV.toNat) := by
                  rw [bv_mul_toNat_small (by rw [h2]; omega), h2]
                have h4 : ((8#64 + npBV) + (cws[2]'(by omega)) * (3#64 + kcBV)).toNat =
                    8 + npBV.toNat + (cws[2]'(by omega)).toNat * (3 + kcBV.toNat) := by
                  rw [bv_add_toNat_small (by rw [h1, h3]; omega), h1, h3]
                have h5 := congrArg BitVec.toNat hcl
                rw [hclenEq, ← hcLen, bv_mul_toNat_small (by rw [h4, h8n]; omega), h4, h8n] at h5
                rw [hmBVeq, hnpEq, hkcEq] at h5
                unfold ruqCertBytesSize ruqCertHdrWords; exact h5
              have hCertHdr : CertHdrValid pws cws :=
                ⟨hc8, hMag, hVer, hm1, hmLeNp, hbestLt, htolF, htol0, hf5, hf6, htot, hcsz⟩
              have hwGe : (8 + 4 * (cws[2]'(by omega)).toNat + 2 * ncBV.toNat + 4) * 8 ≤
                  wlen.toNat := by assumption
              rw [hmBVeq, hncEq, hwlenEq, ← hwLen] at hwGe
              exact entry_calls_wp hDedup hEbic hBp hpB hpA hcB hcA hwLen hwlenEq hwbBig
                hwNZ hwAl hPoolHdr hCertHdr hmBVeq hbBVeq
                (by unfold ruqOutHdrWords; omega) hMem hPost
          · tactic => exact hJsB () mem rfl
          · tactic => exact hJsB () mem rfl

/-! ## 5. Phase 2: `RUP1` Pool Header Validation (`ePoolHdr`) -/

private theorem entry_pool_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDedup : Γ.Has "ruq_check_dedup" ruqCheckDedupSpec)
    (hEbic : Γ.Has "ruq_check_ebic" ruqCheckEbicSpec)
    (hBp : Γ.Has "ruq_check_boltzmann_pips" ruqCheckBoltzmannPipsSpec)
    {poolPtr plen certPtr clen workPtr wlen pBV ncBV npBV kcBV flagsBV unseenBV kMinBV : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hpLen : pws.length * 8 = pb.length) (hplenEq : plen.toNat = pb.length)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hcLen : cws.length * 8 = cb.length) (hclenEq : clen.toNat = cb.length)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60)
    (hp12 : 12 ≤ pws.length) (hc8 : 8 ≤ cws.length) (hw8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hMag : pws.getD 0 0#64 = ruqPoolMagic) (hVer : pws.getD 1 0#64 = ruqWireVer)
    (hnR1 : 1 ≤ (pws.getD 2 0#64).toNat) (hnRM : (pws.getD 2 0#64).toNat ≤ ruqMaxNRaw)
    (hpEq : pBV = pws.getD 3 0#64) (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ ruqMaxComps)
    (hncEq : ncBV = pws.getD 4 0#64) (hnc1 : 1 ≤ ncBV.toNat) (hncM : ncBV.toNat ≤ ruqMaxComps)
    (hnpEq : npBV = pws.getD 5 0#64) (hnp1 : 1 ≤ npBV.toNat) (hnpM : npBV.toNat ≤ ruqMaxPool)
    (hkcEq : kcBV = pws.getD 6 0#64) (hkM : kcBV.toNat ≤ ruqMaxK)
    (hkNC : kcBV.toNat ≤ ncBV.toNat) (hkP : kcBV.toNat ≤ pBV.toNat)
    (hflEq : flagsBV = pws.getD 7 0#64) (hflMask : (flagsBV &&& ~~~ruqFlagTailBound) = 0#64)
    (hneF : f64IsFinite (pws.getD 8 0#64) = true) (hne2 : (2 : Rat) ≤ f64ValRat (pws.getD 8 0#64))
    (hgaF : f64IsFinite (pws.getD 9 0#64) = true) (hga0 : (0 : Rat) ≤ f64ValRat (pws.getD 9 0#64))
    (hunEq : unseenBV = pws.getD 10 0#64) (hkMinEq : kMinBV = pws.getD 11 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hPost : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenRuqCheckBytesWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (ePoolTailFlag poolPtr plen certPtr clen workPtr wlen
      pBV ncBV npBV kcBV flagsBV unseenBV kMinBV) mem := by
  have hFail0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hL hm' => hPost 0#64 wb' m' hL (Or.inl rfl) hm' (fun h => by cases h)
  have hFailArr : wp Γ Q X (eFail1 workPtr wlen) mem :=
    fail1_arr_wp hpB hpA hcB hcA hwLen hwlenEq hwbBig hw8 hwNZ hwAl hMem hFail0
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  unfold ePoolTailFlag
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem ∧
    (((flagsBV &&& ruqFlagTailBound) != 0#64) →
      f64IsFinite unseenBV = true ∧ (0 : Rat) < f64ValRat unseenBV ∧ kMinBV.toNat ≤ kcBV.toNat) ∧
    ((flagsBV &&& ruqFlagTailBound) = 0#64 → unseenBV = 0#64 ∧ kMinBV.toNat = 0)) ?_ ?_
  · intro JsT hJsT
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hflNZ : (flagsBV &&& 1#64) ≠ 0#64 := by assumption
          refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_
            (fun _ _ hm' => hm' ▸ hFailArr)
          intro JsF hJsF
          sym =>
            fsteps_nogrp
            · tactic => exact hJsF () mem rfl
            · tactic =>
                have hunF : f64IsFinite unseenBV = true :=
                  (f64IsFinite_iff_expMask unseenBV).mpr (by assumption)
                have hunPos : (0 : Rat) < f64ValRat unseenBV :=
                  (fcmpLeaf_gt_zero_iff hunF).mp (by assumption)
                have hkLe : kMinBV.toNat ≤ kcBV.toNat := by omega
                exact hJsT () mem ⟨rfl, fun _ => ⟨hunF, hunPos, hkLe⟩,
                  fun h0 => absurd h0 hflNZ⟩
            · tactic => exact hJsF () mem rfl
            · tactic => exact hJsF () mem rfl
      · ftactic =>
          have hflZ : (flagsBV &&& 1#64) = 0#64 := by assumption
          refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_
            (fun _ _ hm' => hm' ▸ hFailArr)
          intro JsF hJsF
          sym =>
            fsteps_nogrp
            · tactic => exact hJsF () mem rfl
            · tactic => exact hJsF () mem rfl
            · tactic =>
                have hu0 : unseenBV = 0#64 := by
                  rw [hunEq, ← getElem_eq_getD_eq pws (by omega) rfl]; assumption
                have hk0 : kMinBV = 0#64 := by assumption
                exact hJsT () mem ⟨rfl,
                  fun hne => absurd (bne_iff_ne.mp hne) (by
                    rw [ruqFlagTailBound, hflZ]; intro h; exact h rfl),
                  fun _ => ⟨hu0, by rw [hk0]; rfl⟩⟩
  rintro ⟨⟩ m' ⟨hm', htail1, htail0⟩; subst m'
  sym =>
    fsteps_nogrp
    · ftactic => exact hFailArr
    · ftactic =>
        have hpsz : pws.length * 8 =
            ruqPoolBytesSize (pws.getD 3 0#64).toNat (pws.getD 5 0#64).toNat
              (pws.getD 6 0#64).toNat := by
          have hpl : plen = ((12#64 + pBV) + npBV * (2#64 + kcBV)) * 8#64 := by assumption
          have h2n : (2#64 : BitVec 64).toNat = 2 := rfl
          have h8n : (8#64 : BitVec 64).toNat = 8 := rfl
          have h12n : (12#64 : BitVec 64).toNat = 12 := rfl
          unfold ruqMaxComps at hpM; unfold ruqMaxPool at hnpM; unfold ruqMaxK at hkM
          have h1 : (12#64 + pBV).toNat = 12 + pBV.toNat := bv_add_toNat_small (by omega)
          have h2 : (2#64 + kcBV).toNat = 2 + kcBV.toNat := bv_add_toNat_small (by omega)
          have hmulB : npBV.toNat * (2 + kcBV.toNat) ≤ 4096 * 65 :=
            Nat.mul_le_mul hnpM (show 2 + kcBV.toNat ≤ 65 by omega)
          have h3 : (npBV * (2#64 + kcBV)).toNat = npBV.toNat * (2 + kcBV.toNat) := by
            rw [bv_mul_toNat_small (by rw [h2]; omega), h2]
          have h4 : ((12#64 + pBV) + npBV * (2#64 + kcBV)).toNat =
              12 + pBV.toNat + npBV.toNat * (2 + kcBV.toNat) := by
            rw [bv_add_toNat_small (by rw [h1, h3]; omega), h1, h3]
          have h5 := congrArg BitVec.toNat hpl
          rw [hplenEq, ← hpLen,
            bv_mul_toNat_small (by rw [h4, h8n]; omega),
            h4, h8n, hpEq, hnpEq, hkcEq] at h5
          unfold ruqPoolBytesSize ruqPoolHdrWords; exact h5
        have hPoolHdr : PoolHdrValid pws :=
          ⟨hp12, hMag, hVer, hnR1, hnRM, hpEq ▸ hp1, hpEq ▸ hpM, hncEq ▸ hnc1, hncEq ▸ hncM,
           hnpEq ▸ hnp1, hnpEq ▸ hnpM, hkcEq ▸ hkM, hkcEq ▸ hncEq ▸ hkNC, hkcEq ▸ hpEq ▸ hkP,
           hflEq ▸ hflMask, hneF, hne2, hgaF, hga0,
           hflEq ▸ hunEq ▸ hkMinEq ▸ hkcEq ▸ htail1,
           hflEq ▸ hunEq ▸ hkMinEq ▸ htail0, hpsz⟩
        exact entry_cert_hdr_wp hDedup hEbic hBp hpB hpA hcB hcA hcLen hclenEq hwLen hwlenEq
          hwbBig hc8 hw8 hwNZ hwAl hPoolHdr hncEq hnpEq hkcEq hMem hPost

private theorem entry_pool_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDedup : Γ.Has "ruq_check_dedup" ruqCheckDedupSpec)
    (hEbic : Γ.Has "ruq_check_ebic" ruqCheckEbicSpec)
    (hBp : Γ.Has "ruq_check_boltzmann_pips" ruqCheckBoltzmannPipsSpec)
    {poolPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pws cws wws : List (BitVec 64)} {pb cb wb : List UInt8}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hpB : bytes64 pws = pb) (hpA : array64 poolPtr pws = bytes poolPtr pb)
    (hpLen : pws.length * 8 = pb.length) (hplenEq : plen.toNat = pb.length)
    (hcB : bytes64 cws = cb) (hcA : array64 certPtr cws = bytes certPtr cb)
    (hcLen : cws.length * 8 = cb.length) (hclenEq : clen.toNat = cb.length)
    (hwLen : wws.length * 8 = wb.length) (hwlenEq : wlen.toNat = wb.length)
    (hwbBig : wb.length < 2 ^ 60)
    (hp12 : 12 ≤ pws.length) (hc8 : 8 ≤ cws.length) (hw8 : 8 ≤ wws.length)
    (hwNZ : workPtr ≠ 0#64) (hwAl : (workPtr &&& 7#64) = 0#64)
    (hMem : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem)
    (hPost : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenRuqCheckBytesWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (ePoolHdr poolPtr plen certPtr clen workPtr wlen) mem := by
  have hFail0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hL hm' => hPost 0#64 wb' m' hL (Or.inl rfl) hm' (fun h => by cases h)
  have hFailArr : wp Γ Q X (eFail1 workPtr wlen) mem :=
    fail1_arr_wp hpB hpA hcB hcA hwLen hwlenEq hwbBig hw8 hwNZ hwAl hMem hFail0
  unfold ePoolHdr
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_ (fun _ _ hm' => hm' ▸ hFailArr)
  intro JsM hJsM
  sym =>
    fsteps_nogrp
    · tactic => exact hJsM () mem rfl
    · tactic => exact hJsM () mem rfl
    · ftactic =>
        have hMag : pws.getD 0 0#64 = ruqPoolMagic := by
          rw [← getElem_eq_getD_eq pws (by omega) rfl]; assumption
        have hVer : pws.getD 1 0#64 = ruqWireVer := by
          rw [← getElem_eq_getD_eq pws (by omega) rfl]; assumption
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_
              (fun _ _ hm' => hm' ▸ hFailArr)
            intro JsB hJsB
            sym =>
              fsteps_nogrp
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · tactic => exact hJsB () mem rfl
              · ftactic =>
                  have hnREq : pws[2]'(by omega) = pws.getD 2 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hpEq : pws[3]'(by omega) = pws.getD 3 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hncEq : pws[4]'(by omega) = pws.getD 4 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hnpEq : pws[5]'(by omega) = pws.getD 5 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hkcEq : pws[6]'(by omega) = pws.getD 6 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hflEq : pws[7]'(by omega) = pws.getD 7 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hneEq : pws[8]'(by omega) = pws.getD 8 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hgaEq : pws[9]'(by omega) = pws.getD 9 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hunEq : pws[10]'(by omega) = pws.getD 10 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hkMinEq : pws[11]'(by omega) = pws.getD 11 0#64 :=
                    getElem_eq_getD_eq pws (by omega) rfl
                  have hnz2pos : ∀ {x : BitVec 64}, x ≠ 0#64 → 1 ≤ x.toNat := fun {x} h => by
                    have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0); omega
                  have hnR1 : 1 ≤ (pws.getD 2 0#64).toNat := by
                    rw [← hnREq]; exact hnz2pos (by assumption)
                  have hnRM : (pws.getD 2 0#64).toNat ≤ ruqMaxNRaw := by
                    rw [← hnREq]; unfold ruqMaxNRaw; omega
                  have hp1 : 1 ≤ (pws[3]'(by omega)).toNat := hnz2pos (by assumption)
                  have hpM : (pws[3]'(by omega)).toNat ≤ ruqMaxComps := by unfold ruqMaxComps; omega
                  have hnc1 : 1 ≤ (pws[4]'(by omega)).toNat := hnz2pos (by assumption)
                  have hncM : (pws[4]'(by omega)).toNat ≤ ruqMaxComps := by
                    unfold ruqMaxComps; omega
                  have hnp1 : 1 ≤ (pws[5]'(by omega)).toNat := hnz2pos (by assumption)
                  have hnpM : (pws[5]'(by omega)).toNat ≤ ruqMaxPool := by unfold ruqMaxPool; omega
                  have hkM : (pws[6]'(by omega)).toNat ≤ ruqMaxK := by unfold ruqMaxK; omega
                  have hkNC : (pws[6]'(by omega)).toNat ≤ (pws[4]'(by omega)).toNat := by omega
                  have hkP : (pws[6]'(by omega)).toNat ≤ (pws[3]'(by omega)).toNat := by omega
                  have hflMask : ((pws[7]'(by omega)) &&& ~~~ruqFlagTailBound) = 0#64 := by
                    have h : ((pws[7]'(by omega)) &&& 0xFFFFFFFFFFFFFFFE#64) = 0#64 := by assumption
                    exact h
                  refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_
                    (fun _ _ hm' => hm' ▸ hFailArr)
                  intro JsF hJsF
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hneF0 : f64IsFinite (pws[8]'(by omega)) = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        have hneF : f64IsFinite (pws.getD 8 0#64) = true := by
                          rw [← hneEq]; exact hneF0
                        have hne2 : (2 : Rat) ≤ f64ValRat (pws.getD 8 0#64) := by
                          rw [← hneEq]
                          have h := (fcmpLeaf_eq_rat_ge hneF0 f64IsFinite_two_c).mp (by assumption)
                          rwa [f64ValRat_two] at h
                        have hgaF0 : f64IsFinite (pws[9]'(by omega)) = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        have hgaF : f64IsFinite (pws.getD 9 0#64) = true := by
                          rw [← hgaEq]; exact hgaF0
                        have hga0 : (0 : Rat) ≤ f64ValRat (pws.getD 9 0#64) := by
                          rw [← hgaEq]
                          have h := (fcmpLeaf_eq_rat_ge hgaF0 f64IsFinite_zero_c).mp (by assumption)
                          rwa [f64ValRat_zero] at h
                        exact entry_pool_tail_wp hDedup hEbic hBp hpB hpA hpLen hplenEq
                          hcB hcA hcLen hclenEq hwLen hwlenEq hwbBig hp12 hc8 hw8 hwNZ hwAl
                          hMag hVer hnR1 hnRM hpEq hp1 hpM hncEq hnc1 hncM hnpEq hnp1 hnpM
                          hkcEq hkM hkNC hkP hflEq hflMask hneF hne2 hgaF hga0 hunEq hkMinEq
                          hMem hPost
                    · tactic => exact hJsF () mem rfl
                    · tactic => exact hJsF () mem rfl
                    · tactic => exact hJsF () mem rfl
                    · tactic => exact hJsF () mem rfl

/-! ## 6. Top-Level Exported Entrypoint WP (`bwen_ruq_check_bytes_wp`, `<= std3`) -/

/-- `bwen_ruq_check_bytes` satisfies `bwenRuqCheckBytesSpec`
(`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem bwen_ruq_check_bytes_wp (Γ : Env)
    (hDedup : Γ.Has "ruq_check_dedup" ruqCheckDedupSpec)
    (hEbic : Γ.Has "ruq_check_ebic" ruqCheckEbicSpec)
    (hBp : Γ.Has "ruq_check_boltzmann_pips" ruqCheckBoltzmannPipsSpec) :
    ∀ xs m Q X, bwenRuqCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_ruq_check_bytes_body xs m Q X := by
  rintro ⟨poolPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hMem, hplenEq, hclenEq, hwlenEq, hpbBig, hcbBig, hwbBig, hPost⟩
  have hFail0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hL hm' => hPost 0#64 wb' m' hL (Or.inl rfl) hm' (fun h => by cases h)
  have hFailB : wp Γ Q X (eFail1 workPtr wlen) mem :=
    fail1_bytes_wp hwlenEq hwbBig hMem hFail0
  unfold Func.wp bwen_ruq_check_bytes_body
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_ (fun _ _ hm' => hm' ▸ hFailB)
  intro JsN hJsN
  sym =>
    fsteps_nogrp
    · tactic => exact hJsN () mem rfl
    · tactic => exact hJsN () mem rfl
    · tactic => exact hJsN () mem rfl
    · ftactic => exact hFailB
    · ftactic =>
        have hwNZ : workPtr ≠ 0#64 := by assumption
        have hAlAll : (((((poolPtr ||| plen) ||| certPtr) ||| clen) ||| workPtr) ||| wlen)
            &&& 7#64 = 0#64 := by assumption
        have hwlenAl : (wlen &&& 7#64) = 0#64 := bv64_or_and7_zero_right hAlAll
        have hrest1 := bv64_or_and7_zero_left hAlAll
        have hwAl : (workPtr &&& 7#64) = 0#64 := bv64_or_and7_zero_right hrest1
        have hrest2 := bv64_or_and7_zero_left hrest1
        have hclenAl : (clen &&& 7#64) = 0#64 := bv64_or_and7_zero_right hrest2
        have hrest3 := bv64_or_and7_zero_left hrest2
        have hrest4 := bv64_or_and7_zero_left hrest3
        have hplenAl : (plen &&& 7#64) = 0#64 := bv64_or_and7_zero_right hrest4
        refine wp_join_let _ _ (fun (_ : Tup Val []) m' => m' = mem) ?_
          (fun _ _ hm' => hm' ▸ hFailB)
        intro JsS hJsS
        sym =>
          fsteps_nogrp
          · tactic => exact hJsS () mem rfl
          · tactic => exact hJsS () mem rfl
          · tactic => exact hJsS () mem rfl
          · ftactic =>
              have hpMod : pb.length % 8 = 0 := by
                rw [← hplenEq]; exact mod8_of_and7_eq_zero hplenAl
              have hcMod : cb.length % 8 = 0 := by
                rw [← hclenEq]; exact mod8_of_and7_eq_zero hclenAl
              have hwMod : wb.length % 8 = 0 := by
                rw [← hwlenEq]; exact mod8_of_and7_eq_zero hwlenAl
              obtain ⟨pws, hpB, hpLen, hpA⟩ :=
                bytes_mod8_to_array64 (p := poolPtr) hpMod hpbBig
              obtain ⟨cws, hcB, hcLen, hcA⟩ :=
                bytes_mod8_to_array64 (p := certPtr) hcMod hcbBig
              obtain ⟨wws, hwB, hwLen, hwA⟩ :=
                bytes_mod8_to_array64 (p := workPtr) hwMod hwbBig
              have hMemArr : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
                  array64 workPtr wws ⋆ R) mem := by
                rw [hpA, hcA, hwA]; exact hMem
              have h96 : (96 : BitVec 64).toNat = 96 := rfl
              have h64 : (64 : BitVec 64).toNat = 64 := rfl
              have hp12 : 12 ≤ pws.length := by omega
              have hc8 : 8 ≤ cws.length := by omega
              have hw8 : 8 ≤ wws.length := by omega
              exact entry_pool_hdr_wp hDedup hEbic hBp hpB hpA hpLen hplenEq
                hcB hcA hcLen hclenEq hwLen hwlenEq hwbBig hp12 hc8 hw8 hwNZ hwAl
                hMemArr hPost

#assert_std3 bwen_ruq_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Entry
