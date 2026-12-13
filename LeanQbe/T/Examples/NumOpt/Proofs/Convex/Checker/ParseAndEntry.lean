/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `NumOpt.Proofs.Checker.ParseAndEntry`: Wire Parser & Byte Entrypoint WP Proofs (`<= std3`)

Verifies the `BWN1` wire parser and top-level `canon3BufAbi` byte entrypoint of `bwen_checker.h`:
1. `bwen_parse_prob_bytes_wp`: zero-copy `BWN1` parser with exact bidirectional `ProbMem` ↔ `bytes`
   framing via `CheckerHelpers.bwn1_probBuf_split` AND full completeness converse.
2. `bwen_check_bytes_wp`: top-level byte-buffer certification entrypoint producing
   `BwenCheckBytesWitness` on return code `1#64`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Wire, Alignment, & Struct-Slice Helpers -/

private theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hP : P m) (hk : P m → wp Γ Q X e m) : wp Γ Q X e m :=
  hk hP

local macro "clear_dead_joins" : tactic =>
  `(tactic| repeat first
    | clear ‹∀ (_ : PUnit) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val []) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 64]) (_ : Mem 64), _›
    | clear ‹Cont []›
    | clear ‹Cont [Ty.bits 64]›)

private theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem list_take2_eq (ws : List (BitVec 64)) (h : 2 ≤ ws.length) :
    ws.take 2 = [ws.getD 0 0#64, ws.getD 1 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _⟩⟩ <;> simp_all

private theorem decodeProbWords_some_hdr {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧
    pws.getD 0 0#64 = bwenWireMagic ∧
    pws.getD 1 0#64 = bwenWireVersion ∧
    pws.getD 5 0#64 = 0#64 ∧
    1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
    1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
    (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
    bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 4 0#64).toNat ≠ 0 ∧
    (pws.getD 7 0#64).toNat =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ∧
    pws.length * 8 =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat := by
  unfold decodeProbWords at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hge hhdr
      exact ⟨by omega, hhdr⟩
    · cases h

private theorem valid_dims_of_bwenProbBytesSize_ne_zero {n p ng : Nat}
    (h : bwenProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    omega

private theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem bwenProb_ptrs_core (bufPtr nW pW : BitVec 64) :
    let n := nW.toNat; let p := pW.toNat
    let oY := 64#64 + nW * pW * 8#64
    let oLp := oY + nW * 8#64
    let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64
    let oLo := oRho + pW * 8#64
    let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p)) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n)) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p)) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p)) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p)) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p + p)) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p + p + p)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private theorem bwenProb_ptrs_grp (bufPtr nW pW ngW : BitVec 64)
    (hngM : ngW.toNat ≤ bwenMaxDim) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
    let oGp := 64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + n * p + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  have hMax : bwenMaxDim = 1048576 := rfl
  have h1 : ((ngW + 1#64) * 4#64).toNat = (ngW.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, bv64_add_toNat ngW 1#64 (by simp; omega)]
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 ((ngW.toNat + 1) * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), h1]
  have h2 : (ngW * 4#64).toNat = ngW.toNat * 4 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (ngW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), h2]
  have hD1 := bwenAlign8_div8_mul8 ((ngW.toNat + 1) * 4)
  have hD2 := bwenAlign8_div8_mul8 (ngW.toNat * 4)
  dsimp only
  rw [ha1, ha2]
  constructor <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private def bwenProbOfList (ws : List (BitVec 64)) : BwenProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64⟩

private theorem bwenProbOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 13) :
    (bwenProbOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenProbOfList, BwenProbStruct.toWords]

private def bwenCertOutOfList (ws : List (BitVec 64)) : BwenCertOutStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64, ws.getD 8 0#64⟩

private theorem bwenCertOutOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 9) :
    (bwenCertOutOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenCertOutOfList, BwenCertOutStruct.toWords]

private theorem parsedProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧
    pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧
    pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  have hsz' := hsz
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
  dsimp only [bwenWireHdrBytes] at hsz'
  have hlenEq : pws.length =
      if ng = 0 then 8 + n * p + n + 5 * p
      else 8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8 + ng := by
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by dsimp only [ng] at h0; omega
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]; dsimp only [n, p, ng] at *; omega
    · have hgt : ps.nGroups.toNat > 0 := by dsimp only [ng] at h0; omega
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      dsimp only [n, p, ng] at *; omega
  have hCoreGe : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
    by_cases h0 : ng = 0 <;> simp only [h0, ↓reduceIte] at hlenEq <;>
      dsimp only [n, p, ng] at hlenEq <;> omega
  refine ⟨by rw [hxW]; simp; omega, by rw [hyW]; simp; omega, by rw [hlpW]; simp; omega,
    by rw [hlnW]; simp; omega, by rw [hrhoW]; simp; omega, by rw [hloW]; simp; omega,
    by rw [hhiW]; simp; omega, fun hpos _ => ?_⟩
  have hne0 : ng ≠ 0 := by dsimp only [ng]; omega
  simp only [hne0, ↓reduceIte] at hlenEq
  obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
  have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
  have h2 := bwenAlign8_div8_mul8 (ng * 4)
  have hGpLen : ng + 1 ≤ 2 * (bwenAlign8 ((ng + 1) * 4) / 8) := by
    dsimp only [bwenAlign8] at h1 ⊢; omega
  have hGkLen : ng ≤ 2 * (bwenAlign8 (ng * 4) / 8) := by
    dsimp only [bwenAlign8] at h2 ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hgpW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega
  · rw [hgkW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega
  · rw [hgwW, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega

private theorem work_split30 (w : BitVec 64) (rest8 : List (BitVec 64)) (h22 : 22 ≤ rest8.length) :
    array64 (w + 64#64) rest8 =
      (BwenProbMem (w + 64#64) (bwenProbOfList (rest8.take 13)) ⋆
        BwenCertOutMem (w + 168#64) (bwenCertOutOfList ((rest8.drop 13).take 9)) ⋆
        array64 (w + 240#64) (rest8.drop 22)) := by
  have h13 : (rest8.take 13).length = 13 := List.length_take_of_le (by omega)
  have h9 : ((rest8.drop 13).take 9).length = 9 := by simp; omega
  rw [array64_split_at (w + 64#64) rest8 13 (by omega),
    array64_split_at (w + 64#64 + BitVec.ofNat 64 (8 * 13)) (rest8.drop 13) 9 (by simp; omega),
    List.drop_drop]
  have ha1 : w + 64#64 + BitVec.ofNat 64 (8 * 13) = w + 168#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha2 : w + 168#64 + BitVec.ofNat 64 (8 * 9) = w + 240#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]
  dsimp only [BwenProbMem, BwenCertOutMem]
  rw [bwenProbOfList_toWords h13, bwenCertOutOfList_toWords h9]
  ac_rfl

private theorem work_join30 (w : BitVec 64) (hdrWs : List (BitVec 64))
    (ps' : BwenProbStruct) (out' : BwenCertOutStruct) (rest30' : List (BitVec 64))
    (hhdr : hdrWs.length = 8) (h8len : 8 * (30 + rest30'.length) ≤ 2 ^ 64) :
    (array64 w hdrWs ⋆ BwenProbMem (w + 64#64) ps' ⋆
      BwenCertOutMem (w + 168#64) out' ⋆ array64 (w + 240#64) rest30') =
    bytes w (bytes64 (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest30')) := by
  have hlen : (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest30').length = 30 + rest30'.length := by
    simp [hhdr, bwenProbStruct_toWords_length, bwenCertOutStruct_toWords_length]; omega
  rw [← array64_eq_bytes w _ (by omega)]
  dsimp only [BwenProbMem, BwenCertOutMem]
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, hhdr, bwenProbStruct_toWords_length,
    bwenCertOutStruct_toWords_length, sep_assoc]

private theorem work_split3n (w : BitVec 64) (rest30 : List (BitVec 64)) (n : Nat)
    (h3n : 3 * n ≤ rest30.length) :
    array64 (w + 240#64) rest30 =
      (array64 (w + 240#64) (rest30.take (2 * n)) ⋆
        array64 (w + 240#64 + BitVec.ofNat 64 (8 * (2 * n))) ((rest30.drop (2 * n)).take n) ⋆
        array64 (w + 240#64 + BitVec.ofNat 64 (8 * (3 * n))) (rest30.drop (3 * n))) := by
  have ha : w + 240#64 + BitVec.ofNat 64 (8 * (2 * n)) + BitVec.ofNat 64 (8 * n) =
      w + 240#64 + BitVec.ofNat 64 (8 * (3 * n)) := by
    rw [BitVec.add_assoc (w + 240#64), ← BitVec.ofNat_add,
      show 8 * (2 * n) + 8 * n = 8 * (3 * n) by omega]
  rw [array64_split_at (w + 240#64) rest30 (2 * n) (by omega),
    array64_split_at (w + 240#64 + BitVec.ofNat 64 (8 * (2 * n)))
      (rest30.drop (2 * n)) n (by simp; omega),
    List.drop_drop, ha, show 2 * n + n = 3 * n by omega]
  ac_rfl

private theorem work_join3n (w : BitVec 64) (w2nWs thetaWs tailWs : List (BitVec 64)) (n : Nat)
    (hw2 : w2nWs.length = 2 * n) (hth : thetaWs.length = n) :
    (array64 (w + 240#64) w2nWs ⋆
      array64 (w + 240#64 + BitVec.ofNat 64 (8 * (2 * n))) thetaWs ⋆
      array64 (w + 240#64 + BitVec.ofNat 64 (8 * (3 * n))) tailWs) =
    array64 (w + 240#64) (w2nWs ++ thetaWs ++ tailWs) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, hw2, hth, show 2 * n + n = 3 * n by omega, sep_assoc]

private theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

private theorem decodeCertWords_of_words {n p : Nat} {cws : List (BitVec 64)}
    (hlen : cws.length = 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0)
    (htolFin : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64)) :
    ∃ ci : CertInput,
      decodeCertWords n p cws = some ci ∧
      ci.tolBits = cws.getD 0 0#64 ∧
      ci.betaBits = (cws.drop 2).take p := by
  unfold decodeCertWords
  have hge2 : ¬(cws.length < 2) := by omega
  have hne : ¬(cws.length ≠ 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0) :=
    fun hc => hc hlen
  have htol : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) :=
    ⟨htolFin, htolNN⟩
  simp only [hge2, hne, htol, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem mk_bwenCheckBytesWitness {probPtr : BitVec 64}
    {pb cb : List UInt8} {pws cws rest : List (BitVec 64)}
    {ps : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb} {outC : BwenCertOutStruct}
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedProbLayout probPtr pws ps pbP)
    (hVal : ValidatedProb ps pbP P)
    (hcLen : cws.length = 2 + ps.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then ps.n.toNat else 0)
    (herr : outC.errCode = bwenErrOk)
    (hw : UnifiedCertWitness P ((cws.drop 2).take ps.p.toNat)
      (cws.getD 0 0#64) outC.D_lo outC.P_hi outC.gap_hi) :
    let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
      outC.screenedCount, ps.n, ps.p]
    BwenCheckBytesWitness pb cb (bytes64 (ows ++ rest)) := by
  obtain ⟨P', hnE, hpE, hngE, hdecP, hXE, hYE, hCE, hGpE, hGkE⟩ :=
    decodeProbWords_of_parsed_validated hLayout hVal
  have hw' := unifiedCertWitness_congr hnE hpE hngE hXE hYE hCE hGpE hGkE hw
  have hPn : P'.n = ps.n.toNat := hnE.trans hVal.1.symm
  have hPp : P'.p = ps.p.toNat := hpE.trans hVal.2.1.symm
  obtain ⟨ci, hdecC, htolE, hbetaE⟩ := decodeCertWords_of_words
    (n := P'.n) (p := P'.p) (by rw [hPn, hPp]; exact hcLen) hw'.2.1 hw'.2.2.1
  let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p]
  let hdr : OutHdr := ⟨1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p⟩
  refine ⟨pws, cws, ows, P', ci, hdr, hpwsB, hdecP, hcwsB, hdecC,
    (bytes64_take_hdr ows rest rfl).symm, decodeOutHdr_of_words _ _ _ _ _ _ _ _ [],
    rfl, herr, hPn.symm, hPp.symm, ?_⟩
  rw [hbetaE, htolE, hPp]
  exact hw'

private theorem rejoin_w8_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length) (hhl : hdrWs.length = 8)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m') :
    Q (0#64, ()) m' := by
  have hlen : (hdrWs ++ wws.drop 8).length = wws.length := by simp [hhl]; omega
  have hcomb : (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
      bytes workPtr (bytes64 (hdrWs ++ wws.drop 8)) := by
    rw [← array64_eq_bytes workPtr _ (by omega), array64_append, hhl]
  refine hQ 0#64 (bytes64 (hdrWs ++ wws.drop 8)) m'
    (by rw [bytes64_length_eq, hlen]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
  have hm1 : ((array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ R)) m' := sep_cast hm' (by ac_rfl)
  rw [hcomb] at hm1
  exact sep_cast hm1 (by ac_rfl)

private theorem rejoin_w30_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs rest30' : List (BitVec 64)}
    {psP : BwenProbStruct} {out' : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h30 : 30 ≤ wws.length)
    (hhl : hdrWs.length = 8) (hrl : rest30'.length = wws.length - 30)
    (hm' : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
      array64 workPtr hdrWs ⋆ BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) rest30' ⋆ bytes certPtr cb ⋆ R) m') :
    Q (0#64, ()) m' := by
  have hcomb := work_join30 workPtr hdrWs psP out' rest30' hhl (by omega)
  have hlen : (bytes64 (hdrWs ++ psP.toWords ++ out'.toWords ++ rest30')).length = wb.length := by
    rw [bytes64_length_eq]
    simp [hhl, hrl, bwenProbStruct_toWords_length, bwenCertOutStruct_toWords_length]; omega
  refine hQ 0#64 _ m' hlen (Or.inl rfl) ?_ (fun h => nomatch h)
  have hm2 : ((array64 workPtr hdrWs ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆ array64 (workPtr + 240#64) rest30') ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ R)) m' := sep_cast hm' (by ac_rfl)
  rw [hcomb] at hm2
  exact sep_cast hm2 (by ac_rfl)

private def EpilogueInv (certPtr workPtr : BitVec 64)
    (cb : List UInt8) (cws tailWs : List (BitVec 64))
    (psP : BwenProbStruct) (pbP : ProbBufs) (R Rtail0 : Mem 64 → Prop)
    (ok : Bool) (m : Mem 64) : Prop :=
  ∃ (w2n' th' : List (BitVec 64)) (out' : BwenCertOutStruct),
    w2n'.length = 2 * psP.n.toNat ∧
    th'.length = psP.n.toNat ∧
    (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
        bwenErrBadBuf, 0#64, psP.n, psP.p] ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) w2n' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      bytes certPtr cb ⋆ R) m ∧
    (ok = true →
      out'.errCode = bwenErrOk ∧
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat) (cws.getD 0 0#64)
          out'.D_lo out'.P_hi out'.gap_hi)

private theorem finish_check_bytes {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws w2n' th' tailWs : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out' : BwenCertOutStruct}
    {R Rtail0 : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {okC : Bool}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h30 : 30 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLen : cws.length = 2 + psP.p.toNat +
      (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0))
    (hw2L : w2n'.length = 2 * psP.n.toNat) (hthL : th'.length = psP.n.toNat)
    (htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 30)
    (hm' : (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
      array64 workPtr [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi,
        out'.gap_hi, out'.errCode, out'.screenedCount, psP.n, psP.p] ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) w2n' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      bytes certPtr cb ⋆ R) m')
    (hokC : okC = true →
      out'.errCode = bwenErrOk ∧
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat) (cws.getD 0 0#64)
          out'.D_lo out'.P_hi out'.gap_hi) :
    Q (if okC then 1#64 else 0#64, ()) m' := by
  let hdrOut := [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi, out'.gap_hi,
    out'.errCode, out'.screenedCount, psP.n, psP.p]
  let rest30' := w2n' ++ th' ++ tailWs
  have hr30L : rest30'.length = wws.length - 30 := by
    dsimp only [rest30']; simp [hw2L, hthL, htailL]; omega
  have h1 : ((ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
      (array64 workPtr hdrOut ⋆ BwenCertOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 240#64) w2n' ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        bytes certPtr cb ⋆ R)) m' := sep_cast hm' (by ac_rfl)
  have hmP := sep_mono hFromProb0 h1
  rw [hpwsB, sep_emp] at hmP
  have hm3n : ((array64 (workPtr + 240#64) w2n' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
        array64 workPtr hdrOut ⋆ BwenCertOutMem (workPtr + 168#64) out' ⋆
        bytes certPtr cb ⋆ R)) m' := sep_cast hmP (by ac_rfl)
  rw [work_join3n workPtr w2n' th' tailWs psP.n.toNat hw2L hthL] at hm3n
  have hmAll : ((array64 workPtr hdrOut ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) rest30') ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ R)) m' := by
    dsimp only [rest30']; exact sep_cast hm3n (by ac_rfl)
  rw [work_join30 workPtr hdrOut psP out' rest30' rfl (by omega)] at hmAll
  have hwbLen :
      (bytes64 (hdrOut ++ psP.toWords ++ out'.toWords ++ rest30')).length = wb.length := by
    rw [bytes64_length_eq]; simp [hdrOut, hr30L, bwenProbStruct_toWords_length,
      bwenCertOutStruct_toWords_length]; omega
  have hmFin : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      bytes workPtr (bytes64 (hdrOut ++ psP.toWords ++ out'.toWords ++ rest30')) ⋆ R) m' :=
    sep_cast hmAll (by ac_rfl)
  cases okC
  · exact hQ 0#64 _ m' hwbLen (Or.inl rfl) hmFin (fun h => nomatch h)
  · refine hQ 1#64 _ m' hwbLen (Or.inr rfl) hmFin fun _ => ?_
    obtain ⟨herr, P, hVal, hw⟩ := hokC rfl
    have heq : hdrOut ++ psP.toWords ++ out'.toWords ++ rest30' =
        [1#64, out'.D_lo, out'.P_hi, out'.gap_hi, out'.errCode,
          out'.screenedCount, psP.n, psP.p] ++
        (psP.toWords ++ out'.toWords ++ rest30') := by
      dsimp only [hdrOut]; simp [List.append_assoc]
    rw [heq]
    exact mk_bwenCheckBytesWitness hpwsB hcwsB hLayout hVal hcLen herr hw

private def probBufsOfWords (pws : List (BitVec 64)) (n p ng : Nat) : ProbBufs :=
  let offX := 8
  let offY := offX + n * p
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  { xWs := (pws.drop offX).take (n * p)
    yWs := (pws.drop offY).take n
    lpWs := (pws.drop offLp).take p
    lnWs := (pws.drop offLn).take p
    rhoWs := (pws.drop offRho).take p
    loWs := (pws.drop offLo).take p
    hiWs := (pws.drop offHi).take p
    gPtrWs := (unpackU64ToU32
      ((pws.drop offGPtr).take (bwenAlign8 ((ng + 1) * 4) / 8))).take (ng + 1)
    gKindWs := (unpackU64ToU32
      ((pws.drop offGKind).take (bwenAlign8 (ng * 4) / 8))).take ng
    gWws := (pws.drop offGW).take ng }

/-! ## 2. `bwen_parse_prob_bytes_wp` -/

/-- `bwen_parse_prob_bytes` parses a `BWN1` byte buffer into `BwenProb` zero-copy, with exact
bidirectional `ProbMem` ↔ `bytes` framing via `bwn1_probBuf_split` and full completeness. -/
public theorem bwen_parse_prob_bytes_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenParseProbBytesSpec xs m Q X →
      Func.wp Γ bwen_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hbl, hp60, hQ⟩
  unfold Func.wp bwen_parse_prob_bytes_body
  have hRetFalse :
      (bufPtr ≠ 0#64 → probOutPtr ≠ 0#64 → ((bufPtr ||| blen) &&& 7#64) = 0#64 →
        (∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) → False) →
      Q (false, ()) mem := fun hno =>
    hQ false ps0 mem hm
      (fun h1 h2 h3 h4 => False.elim (hno h1 h2 h3 h4)) (fun h => nomatch h)
  by_cases hbuf0 : bufPtr = 0#64
  · subst hbuf0; sym => fsteps; tactic => exact hRetFalse fun h _ _ _ => h rfl
  by_cases hpo0 : probOutPtr = 0#64
  · subst hpo0; sym => fsteps; tactic => exact hRetFalse fun _ h _ _ => h rfl
  by_cases hlt64 : blen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine hRetFalse fun _ _ _ ⟨pws, P, hbp, hdec⟩ => ?_
        have h8 := (decodeProbWords_some_hdr hdec).1
        have hlen : pBs.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
        omega
  by_cases hal : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · have hbl8 : blen.toNat % 8 = 0 := mod8_of_or_and7 bufPtr blen hal
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs (by omega)
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := by omega
    have hpwsGe8 : 8 ≤ pws.length := by omega
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
          pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 hpwsGe8, list_take8_eq pws hpwsGe8]
    have hmArr : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
        array64 probOutPtr [ps0.n, ps0.p, ps0.nGroups, ps0.pX, ps0.pY, ps0.pLamPos,
          ps0.pLamNeg, ps0.pRho, ps0.pLo, ps0.pHi, ps0.pGroupPtr, ps0.pGroupKind,
          ps0.pGroupW] ⋆ R) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1
      dsimp only [BwenProbMem, BwenProbStruct.toWords] at hm1
      exact sep_cast hm1 (by ac_rfl)
    have hBack : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
         BwenProbMem probOutPtr ps' ⋆ R) m' →
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      exact sep_cast hm' (by ac_rfl)
    have hDecSame : ∀ (pws' : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws' = pBs → decodeProbWords pws' = some P → decodeProbWords pws = some P := by
      intro pws' P hb hdec
      have heq : pws' = pws := bytes64_inj (hb.trans hpwsB.symm)
      rwa [← heq]
    clear hm
    sym =>
      fsteps
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
          have hne : pws.getD 0 0#64 ≠ bwenWireMagic := by assumption
          exact hne hhdr.2.1
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
          have hne : pws.getD 1 0#64 ≠ bwenWireVersion := by assumption
          exact hne hhdr.2.2.1
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
          have hne : pws.getD 5 0#64 ≠ 0#64 := by assumption
          exact hne hhdr.2.2.2.1
      · ftactic =>
          let nW := pws.getD 2 0#64
          let pW := pws.getD 3 0#64
          let ngW := pws.getD 4 0#64
          let totW := pws.getD 7 0#64
          refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
            (hSz (nW, pW, ngW, ()) mem _ X ?_)
          dsimp only [bwenProbBytesSizeSpec]
          let expNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
          let expBv := BitVec.ofNat 64 expNat
          have hexpLt : expNat < 2 ^ 60 :=
            bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
          have hexpToNat : expBv.toNat = expNat := toNat_ofNat_lt64 (by omega)
          sym =>
            fsteps
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                have h0 : expBv = 0#64 := by assumption
                have h0n : expNat = 0 := by rw [← hexpToNat, h0]; rfl
                exact hhdr.2.2.2.2.2.2.2.2.2.1 h0n
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                have hne : totW ≠ expBv := by assumption
                exact hne (BitVec.eq_of_toNat_eq
                  (hhdr.2.2.2.2.2.2.2.2.2.2.1.trans hexpToNat.symm))
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                have hne : blen ≠ expBv := by assumption
                have hblEq : blen.toNat = expBv.toNat := by
                  rw [hexpToNat]; dsimp only [expNat, nW, pW, ngW]
                  rw [← hhdr.2.2.2.2.2.2.2.2.2.2.2]; omega
                exact hne (BitVec.eq_of_toNat_eq hblEq)
            · tactic =>
                -- `ng > 0` branch
                have hexpNe : expBv ≠ 0#64 := by assumption
                have hexpNeN : expNat ≠ 0 := fun h0 =>
                  hexpNe (BitVec.eq_of_toNat_eq (by rw [hexpToNat, h0]; rfl))
                obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                  valid_dims_of_bwenProbBytesSize_ne_zero hexpNeN
                have hblEq : blen = expBv := by assumption
                have htotEq : totW = expBv := by assumption
                have hszEq : expNat = pws.length * 8 := by
                  have h1 : blen.toNat = expBv.toNat := congrArg BitVec.toNat hblEq
                  rw [hexpToNat] at h1; omega
                have htotNat : totW.toNat = pws.length * 8 := by
                  rw [htotEq, hexpToNat, hszEq]
                have hngPos : ngW.toNat > 0 := by
                  have h : 0#64 < ngW := by assumption
                  rw [BitVec.lt_def] at h; exact h
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p
                let offLo := offRho + p; let offHi := offLo + p
                let offGPtr := offHi + p
                let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
                let offGW := offGKind + bwenAlign8 (ng * 4) / 8
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX),
                   bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp),
                   bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho),
                   bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi),
                   bufPtr + BitVec.ofNat 64 (8 * offGPtr),
                   bufPtr + BitVec.ofNat 64 (8 * offGKind),
                   bufPtr + BitVec.ofNat 64 (8 * offGW)⟩
                have hLay : ParsedProbLayout bufPtr pws ps' (probBufsOfWords pws n p ng) := by
                  refine ⟨hpwsGe8, by assumption, by assumption, by assumption,
                    rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP,
                    hszEq, htotNat, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                    fun h0 => absurd h0 (by dsimp only [ps']; omega)⟩
                obtain ⟨Rtail, hToProb, hFromProb⟩ :=
                  bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                have hGrp := bwenProb_ptrs_grp bufPtr nW pW ngW (by omega)
                refine hQ true ps' _ ?_ (fun _ _ _ _ => rfl) fun _ =>
                  ⟨hbuf0, hpo0, pws, probBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
                    fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                    fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
                apply hBack
                dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
                  offLn, offRho, offLo, offHi, offGPtr, offGKind, offGW, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.2,
                  ← hGrp.1, ← hGrp.2]
                framecalc
            · tactic =>
                -- `ng = 0` branch
                have hexpNe : expBv ≠ 0#64 := by assumption
                have hexpNeN : expNat ≠ 0 := fun h0 =>
                  hexpNe (BitVec.eq_of_toNat_eq (by rw [hexpToNat, h0]; rfl))
                obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                  valid_dims_of_bwenProbBytesSize_ne_zero hexpNeN
                have hblEq : blen = expBv := by assumption
                have htotEq : totW = expBv := by assumption
                have hszEq : expNat = pws.length * 8 := by
                  have h1 : blen.toNat = expBv.toNat := congrArg BitVec.toNat hblEq
                  rw [hexpToNat] at h1; omega
                have htotNat : totW.toNat = pws.length * 8 := by
                  rw [htotEq, hexpToNat, hszEq]
                have hng0 : ngW.toNat = 0 := by
                  have h : ¬(0#64 < ngW) := by assumption
                  rw [BitVec.lt_def] at h; simp at h; omega
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p
                let offLo := offRho + p; let offHi := offLo + p
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX),
                   bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp),
                   bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho),
                   bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi),
                   0#64, 0#64, 0#64⟩
                have hLay : ParsedProbLayout bufPtr pws ps' (probBufsOfWords pws n p ng) := by
                  refine ⟨hpwsGe8, by assumption, by assumption, by assumption,
                    rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP,
                    hszEq, htotNat, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun hpos => absurd hpos (by dsimp only [ps']; omega),
                    fun _ => ⟨rfl, rfl, rfl⟩⟩
                obtain ⟨Rtail, hToProb, hFromProb⟩ :=
                  bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                refine hQ true ps' _ ?_ (fun _ _ _ _ => rfl) fun _ =>
                  ⟨hbuf0, hpo0, pws, probBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
                    fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                    fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
                apply hBack
                dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
                  offLn, offRho, offLo, offHi, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1]
                framecalc
  · sym => fsteps; tactic => exact hRetFalse fun _ _ h _ => hal h

/-! ## 3. `bwen_check_bytes_wp` -/

private c0_subexpr! checkBytesPostWlenSub from bwen_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! checkBytesRescaleSub from checkBytesPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, entry,
   to_call "bwen_primal_upper", callSkip 1, to_jnz 1, jnzT]

private theorem check_bytes_rescale_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec)
    {certPtr workPtr thPtrW : BitVec 64}
    {cb : List UInt8} {cws w2n1 thTmp0 tailWs betaWs : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb} {out1 : BwenCertOutStruct}
    {R Rtail0 Rfr : Mem 64 → Prop} {m2 : Mem 64}
    {Js : Tup Cont [[.bool]]}
    (hThPtr : thPtrW = workPtr + 240#64 + 2#64 * psP.n * 8#64)
    (hPn : psP.n.toNat = P.n) (hPp : psP.p.toNat = P.p)
    (hThetaTmpAddr : workPtr + 240#64 + 2#64 * psP.n * 8#64 =
      workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hbetaEq : betaWs = cws.drop 2)
    (hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs)
    (hbetaL : betaWs.length = psP.p.toNat)
    (hw2n1 : w2n1.length = 2 * P.n)
    (hthTmp0L : thTmp0.length = psP.n.toNat)
    (hVal : ValidatedProb psP pbP P)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hPhiF : f64IsFinite out1.P_hi = true)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBox : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    {sβ : Fin P.effNg → Rat}
    (hsβ : P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ)
    (hPhiBd : P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤
      f64ValRat out1.P_hi)
    (hRfr : Rfr = (Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        psP.n, psP.p] ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R))
    (hm2 : (ProbMem (workPtr + 64#64) psP pbP ⋆
      array64 (certPtr + 16#64) betaWs ⋆
      array64 (workPtr + 240#64) w2n1 ⋆
      BwenCertOutMem (workPtr + 168#64) out1 ⋆
      (array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆ Rfr)) m2)
    (hJep : ∀ xs m, EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m →
      Js.1 xs m) :
    wp Γ Q X (checkBytesRescaleSub (workPtr + 64#64) (workPtr + 168#64)
      (workPtr + 240#64) thPtrW (cws.getD 0 0#64) (certPtr + 16#64) Js) m2 := by
  subst hThPtr
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  unfold checkBytesRescaleSub
  have hm2U :
      (ProbMem (workPtr + 64#64) psP pbP ⋆
        array64 (certPtr + 16#64) betaWs ⋆
        array64 (workPtr + 240#64) w2n1 ⋆
        array64 (workPtr + 168#64)
          [out1.D_lo, out1.P_hi, out1.gap_hi,
           out1.rad_hi, out1.tmp_lo, out1.tmp_hi,
           out1.certified, out1.screenedCount,
           out1.errCode] ⋆
        (array64 (workPtr + 240#64 +
          BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
          thTmp0 ⋆ Rfr)) m2 := hm2
  sym =>
    fsteps
    ftactic =>
      have hSplitW2 :
          array64 (workPtr + 240#64) w2n1 =
          (array64 (workPtr + 240#64) (w2n1.take P.n) ⋆
            array64 (workPtr + 240#64 +
              BitVec.ofNat 64 (8 * P.n))
              (w2n1.drop P.n)) :=
        array64_split_at (workPtr + 240#64) w2n1 P.n
          (by omega)
      have hRescCall :
          ∃ Rr, (ProbMem (workPtr + 64#64) psP pbP ⋆
            (if certPtr + 16#64 = 0#64 then emp
             else array64 (certPtr + 16#64) betaWs) ⋆
            array64 (workPtr + 240#64) (w2n1.take P.n) ⋆
            array64 (workPtr + 240#64 +
              2#64 * psP.n * 8#64) thTmp0 ⋆
            BwenCertOutMem (workPtr + 168#64) out1 ⋆
            Rr) m2 ∧
          ∀ (th' : List (BitVec 64))
            (out2 : BwenCertOutStruct) (m3 : Mem 64),
            (ProbMem (workPtr + 64#64) psP pbP ⋆
              (if certPtr + 16#64 = 0#64 then emp
               else array64 (certPtr + 16#64) betaWs) ⋆
              array64 (workPtr + 240#64)
                (w2n1.take P.n) ⋆
              array64 (workPtr + 240#64 +
                2#64 * psP.n * 8#64) th' ⋆
              BwenCertOutMem (workPtr + 168#64) out2 ⋆
              Rr) m3 →
            (ProbMem (workPtr + 64#64) psP pbP ⋆
              array64 (certPtr + 16#64) betaWs ⋆
              array64 (workPtr + 240#64) w2n1 ⋆
              array64 (workPtr + 240#64 +
                BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
                th' ⋆
              BwenCertOutMem (workPtr + 168#64) out2 ⋆
              Rfr) m3 := by
        by_cases hb0 : certPtr + 16#64 = 0#64
        · refine ⟨array64 (certPtr + 16#64) betaWs ⋆
            array64 (workPtr + 240#64 +
              BitVec.ofNat 64 (8 * P.n))
              (w2n1.drop P.n) ⋆ Rfr, ?_, ?_⟩
          · simp only [hb0, ↓reduceIte, sep_emp]
            rw [hThetaTmpAddr]
            rw [hSplitW2, hb0] at hm2
            exact sep_cast hm2 (by ac_rfl)
          · intro th' out2 m3 hm3
            simp only [hb0, ↓reduceIte, sep_emp] at hm3
            rw [hThetaTmpAddr] at hm3
            rw [hSplitW2, hb0]
            exact sep_cast hm3 (by ac_rfl)
        · refine ⟨array64 (workPtr + 240#64 +
              BitVec.ofNat 64 (8 * P.n))
              (w2n1.drop P.n) ⋆ Rfr, ?_, ?_⟩
          · simp only [hb0, ↓reduceIte]
            rw [hThetaTmpAddr]
            rw [hSplitW2] at hm2
            exact sep_cast hm2 (by ac_rfl)
          · intro th' out2 m3 hm3
            simp only [hb0, ↓reduceIte] at hm3
            rw [hThetaTmpAddr] at hm3
            rw [hSplitW2]
            exact sep_cast hm3 (by ac_rfl)
      obtain ⟨Rr, hmResc, hUnResc⟩ := hRescCall
      refine head_wp_call
        (vs := (workPtr + 64#64, certPtr + 16#64,
          workPtr + 240#64,
          workPtr + 240#64 + 2#64 * psP.n * 8#64,
          workPtr + 168#64, ())) rfl
        (hRescale (workPtr + 64#64, certPtr + 16#64,
          workPtr + 240#64,
          workPtr + 240#64 + 2#64 * psP.n * 8#64,
          workPtr + 168#64, ()) m2 _ X
          ⟨psP, pbP, P, betaWs, w2n1.take P.n, thTmp0,
            out1, Rr, hmResc, hVal,
            fun _ => by rw [hbetaL, hPp],
            by simp [hw2n1]; omega,
            by rw [hthTmp0L, hPn],
            fun okR th1 out2 m3 hth1L hm3 hokR => ?_⟩)
      have hm3' := hUnResc th1 out2 m3 hm3
      clear hm3 hUnResc hmResc
      cases okR
      · sym =>
          fsteps
          tactic =>
            refine hJep (false, ()) m3 ⟨w2n1, th1, out2,
              by rw [hw2n1, hPn], by rw [hth1L, hPn],
              ?_, fun h => nomatch h⟩
            rw [hSpC]; rw [hRfr] at hm3'
            rw [hbetaEq] at hm3'
            exact sep_cast hm3' (by ac_rfl)
      · obtain ⟨hDloF, _, C, hDloBd, hCb⟩ := hokR rfl
        sym =>
          fstep
          ftactic =>
            refine head_wp_call
              (vs := (out1.P_hi, cws.getD 0 0#64,
                workPtr + 168#64, ())) rfl
              (hFinalize (out1.P_hi, cws.getD 0 0#64,
                workPtr + 168#64, ()) m3 _ X
                ⟨out2,
                  ProbMem (workPtr + 64#64) psP pbP ⋆
                    array64 (certPtr + 16#64) betaWs ⋆
                    array64 (workPtr + 240#64) w2n1 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
                      th1 ⋆ Rfr,
                  sep_cast hm3' (by ac_rfl),
                  fun okF out3 m4 hm4 hokF => ?_⟩)
            sym =>
              fsteps
              tactic =>
                refine hJep (okF, ()) m4 ⟨w2n1, th1, out3,
                  by rw [hw2n1, hPn],
                  by rw [hth1L, hPn], ?_, fun h1 => ?_⟩
                · rw [hSpC]; rw [hRfr] at hm4
                  rw [hbetaEq] at hm4
                  exact sep_cast hm4 (by ac_rfl)
                · obtain ⟨hp3, hd3, _, herr, hgapF,
                    hgapNN, _, _, hSubBd, hgapLe⟩ :=
                    hokF h1
                  rw [hbetaTk]
                  refine ⟨herr, P, hVal,
                    by rw [hbetaL, hPp], htolF, htolNN,
                    hd3 ▸ hDloF, hp3 ▸ hPhiF, hgapF,
                    hgapNN, hgapLe htolF,
                    hp3 ▸ hd3 ▸ hSubBd, hBetaFin, sβ,
                    fun i =>
                      f64ValRat (th1.getD i.val 0#64),
                    C, hBox, hsβ, hp3 ▸ hPhiBd,
                    hd3 ▸ hDloBd, hCb⟩

set_option maxHeartbeats 400000 in
private theorem check_bytes_no_theta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec)
    {probPtr plen certPtr clen workPtr wlen probPtrW outPtrW offW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws rest30 : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 168#64)
    (hW2 : offW = 240#64)
    (_hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (_hwl : wlen.toNat = wb.length)
    (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwwsGe30 : 30 ≤ wws.length) (hcwsL : cws.length = cb.length / 8)
    (hcwsB : bytes64 cws = cb) (hcb8 : cb.length % 8 = 0) (_h8cws : 8 * cws.length ≤ 2 ^ 64)
    (hcwsGe2 : 2 ≤ cws.length) (hrest30L : rest30.length = wws.length - 30)
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (h3nLe : 3 * psP.n.toNat ≤ rest30.length)
    (hHasTheta : (cws.getD 1 0#64 &&& 1#64) = 0#64)
    (hm1 : (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (checkBytesPostWlenSub certPtr clen workPtr probPtrW outPtrW offW psP.n psP.p) m1 := by
  subst hPW hOW hW2
  have hn1 : 1 ≤ psP.n.toNat := hLayout.2.2.2.2.2.2.2.1
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.1
  have hp1 : 1 ≤ psP.p.toNat := hLayout.2.2.2.2.2.2.2.2.2.1
  have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.1
  have hMax : bwenMaxDim = 1048576 := rfl
  have hThetaTmpAddr :
      workPtr + 240#64 + 2#64 * psP.n * 8#64 =
        workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]; congr 1; grind
  have hThetaCertAddr :
      certPtr + 16#64 + psP.p * 8#64 =
        certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]; congr 1; grind
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
  have hBufLens := parsedProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest30.take (2 * psP.n.toNat)
  let thTmp0 := (rest30.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest30.drop (3 * psP.n.toNat)
  have htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat := by
    dsimp only [tailWs]; simp [hrest30L]
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := by dsimp only [w2n0]; simp; omega
  have hthTmp0L : thTmp0.length = psP.n.toNat := by dsimp only [thTmp0]; simp; omega
  unfold checkBytesPostWlenSub
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp
    · tactic =>
        refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
          (hdrWs := hdr2) (psP := psP) (out' := out0) (rest30' := rest30)
          rfl hrest30L ?_
        rw [hSpC]
        dsimp only [BwenProbMem, BwenProbStruct.toWords, hdr2]
        framecalc
    · fstep; fsteps_nogrp
      ftactic =>
        have hclEq : clen = 16#64 + psP.p * 8#64 + 0#64 := by assumption
        have hcLen : cws.length = 2 + psP.p.toNat := by
          have h1 := congrArg BitVec.toNat hclEq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hcLenIf : cws.length = 2 + psP.p.toNat +
            (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) := by
          rw [hHasTheta]; simp [hcLen]
        refine wp_join_group
          (fun (xs : Tup Val [.bool]) m =>
            EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m)
          (fun _ ⟨ok, ⟨⟩⟩ _mEp hEp => ?_) (fun _J _hJ => ?_)
        · -- Epilogue body (verified ONCE for `has_theta = false`!)
          rcases hEp with ⟨w2n', th', out', hw2L, hthL, hmEp, hokEp⟩
          dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords] at hmEp
          cases ok
          · sym =>
              fsteps
              tactic =>
                refine finish_check_bytes (okC := false) (out' := out') hQ hwwsL
                  hw8 hwb60 hwwsGe30 hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L
                  hthL htailL (by omega) ?_ (fun h => nomatch h)
                dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]
                framecalc
          · sym =>
              fsteps
              tactic =>
                refine finish_check_bytes (okC := true) hQ hwwsL hw8 hwb60
                  hwwsGe30 hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L hthL
                  htailL (by omega) ?_ hokEp
                dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]
                framecalc
        · -- `if (!has_theta)` body jumping to epilogue `J`
          let betaWs := cws.drop 2
          have hbetaL : betaWs.length = psP.p.toNat := by
            dsimp only [betaWs]; simp; omega
          have hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs := by
            dsimp only [betaWs]; exact List.take_of_length_le (by simp; omega)
          let outInit : BwenCertOutStruct :=
            ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
              out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩
          refine wp_bind_mem (P :=
              array64 (workPtr + 168#64) [out0.D_lo, out0.P_hi, out0.gap_hi,
                out0.rad_hi, out0.tmp_lo, out0.tmp_hi, out0.certified,
                out0.screenedCount, out0.errCode] ⋆
              (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
                array64 workPtr hdr2 ⋆
                array64 (workPtr + 240#64) w2n0 ⋆
                array64 (workPtr + 240#64 +
                  BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                array64 (workPtr + 240#64 +
                  BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
                array64 (certPtr + 16#64) betaWs ⋆ R)) ?_ fun hmPre => ?_
          · refine sep_cast
                (P := (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
                (array64 workPtr hdr2 ⋆
                  BwenCertOutMem (workPtr + 168#64) out0 ⋆
                  (array64 (workPtr + 240#64) w2n0 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
                  array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
                  array64 (certPtr + 16#64) betaWs ⋆ R)) ?_ (by
                    dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]
                    ac_rfl)
            rw [← work_split3n workPtr rest30 psP.n.toNat h3nLe]
            refine sep_mono hToProb0 ?_
            rw [hpwsB, sep_emp]
            dsimp only [BwenProbMem, BwenProbStruct.toWords, hdr2, betaWs]
            framecalc
          sym =>
            fsteps_nogrp
            fstep; fsteps_nogrp
            fstep; fsteps_nogrp
            ftactic =>
              rename_i mAfterInit hmAfterInit _Jbool _hJbool
              obtain ⟨Rfr, hRfr⟩ : ∃ Rfr : Mem 64 → Prop,
                  Rfr = (Rtail0 ⋆ array64 workPtr hdr2 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                    array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R) := ⟨_, rfl⟩
              have hmS : (ProbMem (workPtr + 64#64) psP pbP ⋆
                  (BwenCertOutMem (workPtr + 168#64) outInit ⋆
                    array64 (workPtr + 240#64) w2n0 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                    array64 (certPtr + 16#64) betaWs ⋆ Rfr)) mAfterInit := by
                rw [hRfr]
                dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, outInit,
                  ivNInfBits, ivPInfBits, bwenErrOk]
                exact sep_cast hmAfterInit (by ac_rfl)
              have hJbad : J () mAfterInit := by
                apply hJ () mAfterInit
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨w2n0, thTmp0,
                      { outInit with errCode := bwenErrBadProb },
                      hw2n0L, hthTmp0L, ?_, fun h => nomatch h⟩
                    rw [hSpC]
                    dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords,
                      outInit, ivNInfBits, ivPInfBits, bwenErrOk,
                      bwenErrBadProb, hdr2, betaWs] at *
                    framecalc
              clear hJ
              refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
                (hValidate (workPtr + 64#64, ()) _ _ X
                  ⟨fun h0 => absurd h0 hprobWorkNe,
                   fun _ => ⟨psP, pbP, _, hmS, fun _ _ => hBufLens,
                     fun okV hokV => ?_⟩⟩)
              cases okV
              · sym => fsteps_nogrp
              · obtain ⟨P, hVal⟩ := hokV.mp rfl
                have hPn : psP.n.toNat = P.n := hVal.1
                have hPp : psP.p.toNat = P.p := hVal.2.1
                sym =>
                  fsteps
                  ftactic =>
                    have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
                      (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
                      (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                    refine head_wp_call
                      (vs := (workPtr + 64#64, certPtr + 16#64,
                        workPtr + 240#64, workPtr + 168#64, ())) rfl
                      (hPrimal (workPtr + 64#64, certPtr + 16#64,
                        workPtr + 240#64, workPtr + 168#64, ()) _ _ X
                        ⟨psP, pbP, P, betaWs, w2n0, outInit,
                          array64 (workPtr + 240#64 +
                            BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
                            thTmp0 ⋆ Rfr,
                          sep_cast hmS (by ac_rfl), hVal,
                          by rw [hbetaL, hPp], by rw [hw2n0L, hPn],
                          fun okPr w2n1 out1 m2 hw2n1 hm2 hokPr => ?_⟩)
                    cases okPr
                    · sym =>
                        fsteps
                        tactic =>
                          refine ⟨w2n1, thTmp0, out1,
                            by rw [hw2n1, hPn], hthTmp0L, ?_,
                            fun h => nomatch h⟩
                          rw [hSpC]; rw [hRfr] at hm2
                          dsimp only [hdr2, betaWs] at hm2
                          exact sep_cast hm2 (by ac_rfl)
                    · obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ := hokPr rfl
                      refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
                      have hJep : ∀ xs m,
                          EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m →
                          (J, ()).1 xs m := by
                        rintro ⟨b, ⟨⟩⟩ m h
                        apply hJ (b, ()) m
                        refine head_wp_jump rfl rfl ?_
                        apply _hJbool (b, ()) m
                        refine head_wp_jump rfl rfl ?_
                        exact _hJ (b, ()) m h
                      fsplit_wp (check_bytes_rescale_wp hRescale hFinalize rfl hPn hPp
                        hThetaTmpAddr hSpC rfl hbetaTk hbetaL hw2n1 hthTmp0L hVal htolF htolNN
                        hPhiF hBetaFin hBox hsβ hPhiBd hRfr hm2 hJep)

set_option maxHeartbeats 400000 in
private theorem check_bytes_has_theta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCheckCert : Γ.Has "bwen_check_cert" bwenCheckCertSpec)
    {probPtr plen certPtr clen workPtr wlen probPtrW outPtrW offW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws rest30 : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 168#64)
    (hW2 : offW = 240#64)
    (_hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (_hwl : wlen.toNat = wb.length)
    (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwwsGe30 : 30 ≤ wws.length) (hcwsL : cws.length = cb.length / 8)
    (hcwsB : bytes64 cws = cb) (hcb8 : cb.length % 8 = 0) (_h8cws : 8 * cws.length ≤ 2 ^ 64)
    (hcwsGe2 : 2 ≤ cws.length) (hrest30L : rest30.length = wws.length - 30)
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (h3nLe : 3 * psP.n.toNat ≤ rest30.length)
    (hHasTheta : (cws.getD 1 0#64 &&& 1#64) ≠ 0#64)
    (hm1 : (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (checkBytesPostWlenSub certPtr clen workPtr probPtrW outPtrW offW psP.n psP.p) m1 := by
  subst hPW hOW hW2
  have hn1 : 1 ≤ psP.n.toNat := hLayout.2.2.2.2.2.2.2.1
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.1
  have hp1 : 1 ≤ psP.p.toNat := hLayout.2.2.2.2.2.2.2.2.2.1
  have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.1
  have hMax : bwenMaxDim = 1048576 := rfl
  have hThetaTmpAddr :
      workPtr + 240#64 + 2#64 * psP.n * 8#64 =
        workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]; congr 1; grind
  have hThetaCertAddr :
      certPtr + 16#64 + psP.p * 8#64 =
        certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]; congr 1; grind
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
  have hBufLens := parsedProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest30.take (2 * psP.n.toNat)
  let thTmp0 := (rest30.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest30.drop (3 * psP.n.toNat)
  have htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat := by
    dsimp only [tailWs]; simp [hrest30L]
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := by dsimp only [w2n0]; simp; omega
  have hthTmp0L : thTmp0.length = psP.n.toNat := by dsimp only [thTmp0]; simp; omega
  unfold checkBytesPostWlenSub
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp
    · tactic =>
        refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
          (hdrWs := hdr2) (psP := psP) (out' := out0) (rest30' := rest30)
          rfl hrest30L ?_
        rw [hSpC]
        dsimp only [BwenProbMem, BwenProbStruct.toWords, hdr2]
        framecalc
    · fstep; fsteps_nogrp
      ftactic =>
        have hclEq : clen = 16#64 + psP.p * 8#64 + psP.n * 8#64 := by assumption
        have hcLen : cws.length = 2 + psP.p.toNat + psP.n.toNat := by
          have h1 := congrArg BitVec.toNat hclEq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          omega
        have hFlagB : ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true :=
          bne_iff_ne.mpr hHasTheta
        have hcLenIf : cws.length = 2 + psP.p.toNat +
            (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) := by
          rw [hFlagB]; simp [hcLen]
        refine wp_join_group
          (fun (xs : Tup Val [.bool]) m =>
            EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m)
          (fun _ ⟨ok, ⟨⟩⟩ _mEp hEp => ?_) (fun _J _hJ => ?_)
        · -- Epilogue body (verified ONCE for `has_theta = true`!)
          rcases hEp with ⟨w2n', th', out', hw2L, hthL, hmEp, hokEp⟩
          dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords] at hmEp
          cases ok
          · sym =>
              fsteps
              tactic =>
                refine finish_check_bytes (okC := false) (out' := out') hQ hwwsL
                  hw8 hwb60 hwwsGe30 hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L
                  hthL htailL (by omega) ?_ (fun h => nomatch h)
                dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]
                framecalc
          · sym =>
              fsteps
              tactic =>
                refine finish_check_bytes (okC := true) hQ hwwsL hw8 hwb60
                  hwwsGe30 hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L hthL
                  htailL (by omega) ?_ hokEp
                dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]
                framecalc
        · -- `else` (`has_theta = true`) body: direct `bwen_check_cert`
          sym =>
            fsteps_nogrp
            ftactic =>
              let betaWs := (cws.drop 2).take psP.p.toNat
              let thetaWs := (cws.drop 2).drop psP.p.toNat
              have hbetaL : betaWs.length = psP.p.toNat := by
                dsimp only [betaWs]; simp; omega
              have hthetaL : thetaWs.length = psP.n.toNat := by
                dsimp only [thetaWs]; simp; omega
              have hSplitC3 : array64 (certPtr + 16#64) (cws.drop 2) =
                  (array64 (certPtr + 16#64) betaWs ⋆
                    array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat))
                      thetaWs) :=
                array64_split_at (certPtr + 16#64) (cws.drop 2) psP.p.toNat
                  (by simp; omega)
              refine wp_bind_mem (P := ProbMem (workPtr + 64#64) psP pbP ⋆
                  array64 (certPtr + 16#64) betaWs ⋆
                  array64 (certPtr + 16#64 + psP.p * 8#64) thetaWs ⋆
                  array64 (workPtr + 240#64) w2n0 ⋆
                  BwenCertOutMem (workPtr + 168#64) out0 ⋆
                  (Rtail0 ⋆ array64 workPtr hdr2 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                    array64 (workPtr + 240#64 +
                      BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                    array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R))
                  ?_ fun hmCC => ?_
              · rw [hThetaCertAddr]
                refine sep_cast
                    (P := (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
                    (array64 workPtr hdr2 ⋆
                      BwenCertOutMem (workPtr + 168#64) out0 ⋆
                      (array64 (workPtr + 240#64) w2n0 ⋆
                        array64 (workPtr + 240#64 +
                          BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                        array64 (workPtr + 240#64 +
                          BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
                      array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
                      (array64 (certPtr + 16#64) betaWs ⋆
                        array64 (certPtr + 16#64 +
                          BitVec.ofNat 64 (8 * psP.p.toNat)) thetaWs) ⋆ R))
                    ?_ (by ac_rfl)
                rw [← work_split3n workPtr rest30 psP.n.toNat h3nLe, ← hSplitC3]
                refine sep_mono hToProb0 ?_
                rw [hpwsB, sep_emp]
                dsimp only [BwenProbMem, BwenProbStruct.toWords, hdr2]
                framecalc
              refine head_wp_call
                (vs := (workPtr + 64#64, certPtr + 16#64,
                  certPtr + 16#64 + psP.p * 8#64, cws.getD 0 0#64,
                  workPtr + 240#64, workPtr + 168#64, ())) rfl
                (hCheckCert (workPtr + 64#64, certPtr + 16#64,
                  certPtr + 16#64 + psP.p * 8#64, cws.getD 0 0#64,
                  workPtr + 240#64, workPtr + 168#64, ()) _ _ X
                  ⟨psP, pbP, betaWs, thetaWs, w2n0, out0, _, hmCC, hprobWorkNe,
                    fun _ _ => ⟨hBufLens.1, hBufLens.2.1, hBufLens.2.2.1,
                      hBufLens.2.2.2.1, hBufLens.2.2.2.2.1, hBufLens.2.2.2.2.2.1,
                      hBufLens.2.2.2.2.2.2.1, hbetaL, hthetaL, hw2n0L,
                      hBufLens.2.2.2.2.2.2.2⟩,
                    fun okC w2n2 out3 m4 hw2n2 hm4 hokC => ?_⟩)
              sym =>
                fsteps
                tactic =>
                  refine ⟨w2n2, thTmp0, out3,
                    by rw [hw2n2, hw2n0L], hthTmp0L, ?_, fun h1 => ?_⟩
                  · rw [hSpC, hSplitC3]
                    rw [hThetaCertAddr] at hm4
                    dsimp only [hdr2] at hm4
                    exact sep_cast hm4 (by ac_rfl)
                  · obtain ⟨_, herr, P', hVal', hw'⟩ := hokC h1
                    exact ⟨herr, P', hVal', hw'⟩

private c0_subexpr_slice! checkBytesEntrySlice from bwen_check_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 5, jnzF,
         to_call "bwen_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
         to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]]

set_option maxHeartbeats 400000 in
private theorem check_bytes_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec)
    {probPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (pws cws wws rest30 : List (BitVec 64))
      (psP : BwenProbStruct) (pbP : ProbBufs) (out0 : BwenCertOutStruct)
      (probPtrW outPtrW offW : BitVec 64) (m1 : Mem 64),
      probPtrW = workPtr + 64#64 → outPtrW = workPtr + 168#64 → offW = 240#64 →
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 30 ≤ wws.length →
      cws.length = cb.length / 8 → bytes64 cws = cb → cb.length % 8 = 0 →
      8 * cws.length ≤ 2 ^ 64 → 2 ≤ cws.length → rest30.length = wws.length - 30 →
      bytes certPtr cb = (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)) →
      workPtr + 64#64 ≠ 0#64 → bytes64 pws = pb → ParsedProbLayout probPtr pws psP pbP →
      3 * psP.n.toNat ≤ rest30.length →
      (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1 →
      wp Γ Q X (k probPtrW outPtrW offW psP.n psP.p) m1) :
    wp Γ Q X (checkBytesEntrySlice probPtr plen certPtr clen workPtr wlen k) mem := by
  unfold checkBytesEntrySlice
  by_cases hw0 : workPtr = 0#64
  · subst hw0
    sym =>
      fsteps
      tactic => exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  by_cases hwLt64 : wlen.toNat < 64
  · sym =>
      fsteps
      tactic => exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64
  · have hw8 : wb.length % 8 = 0 := by
      have := mod8_of_or_and7 workPtr wlen hwAl; omega
    obtain ⟨wws, hwwsL, hwwsB⟩ :=
      GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
    have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
    have hwwsGe8 : 8 ≤ wws.length := by omega
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, Rw8, hRw8, hmW8⟩ :
        ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (Rw8 : Mem 64 → Prop),
          Rw8 = (bytes probPtr pb ⋆ bytes certPtr cb ⋆
            array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) ∧
          (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ Rw8) mem := by
      refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
        wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, _, rfl, ?_⟩
      rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
        array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
      exact sep_cast hm (by ac_rfl)
    clear hm
    sym =>
      fsteps
      · tactic =>
          rw [hRw8] at *
          refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 (hdrWs := [0#64, ivNInfBits,
            ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]) rfl ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
      · tactic =>
          rw [hRw8] at *
          refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 (hdrWs := [0#64, ivNInfBits,
            ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]) rfl ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
      · tactic =>
          rw [hRw8] at *
          refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 (hdrWs := [0#64, ivNInfBits,
            ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]) rfl ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
      · tactic =>
          rw [hRw8] at *
          refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 (hdrWs := [0#64, ivNInfBits,
            ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]) rfl ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
      · tactic =>
          rw [hRw8] at *
          refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 (hdrWs := [0#64, ivNInfBits,
            ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]) rfl ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
      · ftactic =>
          rw [hRw8] at *
          have hclGe16 : ¬(clen.toNat < 16) := by assumption
          have hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64 := by assumption
          have hwGe240 : ¬(wlen.toNat < 240) := by omega
          have hwwsGe30 : 30 ≤ wws.length := by omega
          have hcb8 : cb.length % 8 = 0 := by
            have := mod8_of_or_and7 certPtr clen hcAl; omega
          obtain ⟨cws, hcwsL, hcwsB⟩ :=
            GrindCheckers.Common.exists_words64 (cb.length / 8) cb (by omega)
          have h8cws : 8 * cws.length ≤ 2 ^ 64 := by omega
          have hcwsGe2 : 2 ≤ cws.length := by omega
          have hSpC : bytes certPtr cb =
              (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
                array64 (certPtr + 16#64) (cws.drop 2)) := by
            rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws,
              array64_split_at certPtr cws 2 hcwsGe2, list_take2_eq cws hcwsGe2]
          let rest8 := wws.drop 8
          have hrest8Ge22 : 22 ≤ rest8.length := by dsimp only [rest8]; simp; omega
          let hdr1 : List (BitVec 64) :=
            [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
          let ps0 := bwenProbOfList (rest8.take 13)
          let out0 := bwenCertOutOfList ((rest8.drop 13).take 9)
          let rest30 := rest8.drop 22
          have hrest30L : rest30.length = wws.length - 30 := by
            dsimp only [rest30, rest8]; simp
          refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
            (hParse (probPtr, plen, workPtr + 64#64, ()) _ _ X
              ⟨pb, ps0, array64 workPtr hdr1 ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
                array64 (workPtr + 240#64) rest30 ⋆ bytes certPtr cb ⋆ R,
                by
                  refine sep_cast (P := bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr hdr1 ⋆
                      (BwenProbMem (workPtr + 64#64) ps0 ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
                        array64 (workPtr + 240#64) rest30) ⋆ R) ?_ (by ac_rfl)
                  rw [← work_split30 workPtr rest8 hrest8Ge22]
                  dsimp only [hdr1, rest8, ivNInfBits, ivPInfBits, bwenErrBadBuf]
                  framecalc,
                hpl, hpb60, fun okP psP m1 hm1 _ hokP => ?_⟩)
          clear_dead_joins
          cases okP
          · -- `bwen_parse_prob_bytes` returned `false`
            have hm1F : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                  0#64, 0#64, 0#64] ⋆
                BwenCertOutMem (workPtr + 168#64) out0 ⋆
                array64 (workPtr + 240#64) rest30 ⋆ bytes certPtr cb ⋆ R) m1 := by
              dsimp only [hdr1] at hm1
              exact sep_cast hm1 (by ac_rfl)
            clear hm1
            sym =>
              fsteps
              tactic =>
                refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
                  (hdrWs := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb,
                    0#64, 0#64, 0#64]) (psP := psP) (out' := out0) (rest30' := rest30)
                  rfl hrest30L ?_
                dsimp only [bwenErrBadProb]
                framecalc
          · -- `bwen_parse_prob_bytes` returned `true`
            obtain ⟨_, hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
            have hn1 : 1 ≤ psP.n.toNat := hLayout.2.2.2.2.2.2.2.1
            have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.1
            have hp1 : 1 ≤ psP.p.toNat := hLayout.2.2.2.2.2.2.2.2.2.1
            have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.1
            have hMax : bwenMaxDim = 1048576 := rfl
            have hThetaTmpAddr :
                workPtr + 240#64 + 2#64 * psP.n * 8#64 =
                  workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]
              congr 1; grind
            have hThetaCertAddr :
                certPtr + 16#64 + psP.p * 8#64 =
                  certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]
              congr 1; grind
            obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
              bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
            have hBufLens := parsedProbLayout_buf_lens hLayout
            let hdr2 : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
            have hm1T : (bytes probPtr pb ⋆
                array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
                  psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind,
                  psP.pGroupW] ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                  0#64, 0#64, 0#64] ⋆
                BwenCertOutMem (workPtr + 168#64) out0 ⋆
                array64 (workPtr + 240#64) rest30 ⋆
                array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
                array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1 := by
              rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws,
                array64_split_at certPtr cws 2 hcwsGe2, list_take2_eq cws hcwsGe2] at hm1
              dsimp only [BwenProbMem, BwenProbStruct.toWords, hdr1] at hm1
              exact sep_cast hm1 (by ac_rfl)
            clear hm1
            let w2n0 := rest30.take (2 * psP.n.toNat)
            let thTmp0 := (rest30.drop (2 * psP.n.toNat)).take psP.n.toNat
            let tailWs := rest30.drop (3 * psP.n.toNat)
            -- Step `prob->n`, `prob->p`, `work[48]`, `work[56]`, `wlen < off + 3*n*8`,
            -- `tol`, `flags`, `need_clen`, `clen != need_clen`, `beta`, `theta` up to the
            -- `if (!has_theta)` epilogue join point!
            sym =>
              fsteps_nogrp
              fstep; fsteps_nogrp
              fstep; fsteps_nogrp
              · tactic =>
                  refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
                    (hdrWs := hdr2) (psP := psP) (out' := out0) (rest30' := rest30)
                    rfl hrest30L ?_
                  rw [hSpC]
                  dsimp only [BwenProbMem, BwenProbStruct.toWords, hdr2]
                  framecalc
              · ftactic =>
                  have hwGe3n : 240 + 24 * psP.n.toNat ≤ wlen.toNat := by omega
                  have h3nLe : 3 * psP.n.toNat ≤ rest30.length := by omega
                  have htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat := by
                    dsimp only [tailWs]; simp [hrest30L]
                  have hw2n0L : w2n0.length = 2 * psP.n.toNat := by dsimp only [w2n0]; simp; omega
                  have hthTmp0L : thTmp0.length = psP.n.toNat := by
                    dsimp only [thTmp0]; simp; omega
                  exact hK pws cws wws rest30 psP pbP out0 _ _ _ _
                    rfl (by congr 1) rfl
                    hwwsL hw8 hwwsGe30 hcwsL hcwsB hcb8 h8cws hcwsGe2 hrest30L hSpC
                    hprobWorkNe hpwsB hLayout h3nLe (by framecalc)
  · sym =>
      fsteps
      tactic => exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)


/-- Master `bwen_check_bytes` WP theorem (`<= std3`): whenever `bwen_check_bytes` returns `1#64`,
produces `BwenCheckBytesWitness pb cb wb'` carrying BOTH Tier-1 `BwenProblem` optimality gap +
universal dual sphere AND Tier-2 weak-duality gap. -/
public theorem bwen_check_bytes_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckCert : Γ.Has "bwen_check_cert" bwenCheckCertSpec)
    (hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec) :
    ∀ xs m Q X, bwenCheckBytesSpec xs m Q X → Func.wp Γ bwen_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  refine func_wp_eq (checkBytesEntrySlice_eq probPtr plen certPtr clen workPtr wlen) ?_
  refine check_bytes_entry_slice_wp hParse hm hpl hcl hwl hpb60 hcb60 hwb60 hQ ?_
  intro pws cws wws rest30 psP pbP out0 probPtrW outPtrW offW m1
    hPW hOW hW2 hwwsL hw8 hwwsGe30 hcwsL hcwsB hcb8 h8cws hcwsGe2 hrest30L hSpC
    hprobWorkNe hpwsB hLayout h3nLe hm1
  by_cases hHasTheta : (cws.getD 1 0#64 &&& 1#64) = 0#64
  · exact check_bytes_no_theta_wp hValidate hPrimal hRescale hFinalize
      hPW hOW hW2 hpl hcl hwl hcb60 hwb60 hwwsL hw8 hwwsGe30 hcwsL hcwsB hcb8 h8cws hcwsGe2
      hrest30L hSpC hprobWorkNe hpwsB hLayout h3nLe hHasTheta hm1 hQ
  · exact check_bytes_has_theta_wp hCheckCert
      hPW hOW hW2 hpl hcl hwl hcb60 hwb60 hwwsL hw8 hwwsGe30 hcwsL hcwsB hcb8 h8cws hcwsGe2
      hrest30L hSpC hprobWorkNe hpwsB hLayout h3nLe hHasTheta hm1 hQ

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry
