/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.ParseAndEntry`: `BWN2` Parser & `canon3BufAbi` Entrypoint WP Proofs (`<= std3`)

Verifies the `BWN2` sparse CSC wire parser and top-level `canon3BufAbi` byte entrypoint:
1. `bwen_csc_parse_prob_bytes_wp`: zero-copy `BWN2` parser with bidirectional `CscProbMem` ↔ `bytes`
   framing via `CscHelpers.bwn2_probBuf_split`.
2. `bwen_csc_check_bytes_wp`: top-level `canon3BufAbi` sparse CSC checker producing
   `BwenCscCheckBytesWitness pb cb wb'` on return code `1#64`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.ParseAndEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Wire, Alignment, & Work-Buffer Helpers -/

private theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hP : P m) (hk : P m → wp Γ Q X e m) : wp Γ Q X e m :=
  hk hP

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

private theorem valid_dims_of_bwen2ProbBytesSize_ne_zero {n p ng nnz : Nat}
    (h : bwen2ProbBytesSize n p ng nnz ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p ∧ nnz ≤ n * p := by
  unfold bwen2ProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    omega

private theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem bwen2Prob_ptrs_core (bufPtr nW pW nnzW : BitVec 64)
    (hnM : nW.toNat ≤ bwenMaxDim) (hpM : pW.toNat ≤ bwenMaxDim)
    (hnnzLe : nnzW.toNat ≤ nW.toNat * pW.toNat) :
    let n := nW.toNat; let p := pW.toNat; let nnz := nnzW.toNat
    let aR := (nnzW * 4#64 + 7#64) &&& ~~~7#64
    let oRow := 64#64 + (pW + 1#64) * 8#64
    let oVal := oRow + aR
    let oY := oVal + nnzW * 8#64
    let oLp := oY + nW * 8#64
    let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64
    let oLo := oRho + pW * 8#64
    let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    let offRow := 8 + (p + 1)
    let offVal := offRow + bwenAlign8 (nnz * 4) / 8
    let offY := offVal + nnz
    let offLp := offY + n
    let offLn := offLp + p
    let offRho := offLn + p
    let offLo := offRho + p
    let offHi := offLo + p
    let offGp := offHi + p
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oRow = bufPtr + BitVec.ofNat 64 (8 * offRow) ∧
    bufPtr + oVal = bufPtr + BitVec.ofNat 64 (8 * offVal) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * offY) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * offLp) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * offLn) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * offRho) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * offLo) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * offHi) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * offGp) := by
  have hnp : nW.toNat * pW.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  unfold bwenMaxDim at hnM hpM hnp
  have hnnz4 : (nnzW * 4#64).toNat = nnzW.toNat * 4 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have haR : ((nnzW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (nnzW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), hnnz4]
  have hDR := bwenAlign8_div8_mul8 (nnzW.toNat * 4)
  dsimp only; rw [haR]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private theorem bwen2Prob_ptrs_grp (bufPtr nW pW ngW nnzW : BitVec 64)
    (hnM : nW.toNat ≤ bwenMaxDim) (hpM : pW.toNat ≤ bwenMaxDim)
    (hngM : ngW.toNat ≤ bwenMaxDim) (hnnzLe : nnzW.toNat ≤ nW.toNat * pW.toNat) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat; let nnz := nnzW.toNat
    let aR := (nnzW * 4#64 + 7#64) &&& ~~~7#64
    let oGp := 64#64 + (pW + 1#64) * 8#64 + aR + nnzW * 8#64 + nW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  have hnp : nW.toNat * pW.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  unfold bwenMaxDim at hnM hpM hngM hnp
  have hnnz4 : (nnzW * 4#64).toNat = nnzW.toNat * 4 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have haR : ((nnzW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (nnzW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), hnnz4]
  have h1 : ((ngW + 1#64) * 4#64).toNat = (ngW.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, bv64_add_toNat ngW 1#64 (by simp; omega)]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 ((ngW.toNat + 1) * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), h1]
  have h2 : (ngW * 4#64).toNat = ngW.toNat * 4 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (ngW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), h2]
  have hDR := bwenAlign8_div8_mul8 (nnzW.toNat * 4)
  have hD1 := bwenAlign8_div8_mul8 ((ngW.toNat + 1) * 4)
  have hD2 := bwenAlign8_div8_mul8 (ngW.toNat * 4)
  dsimp only; rw [haR, ha1, ha2]
  constructor <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private def bwenCscProbOfList (ws : List (BitVec 64)) : BwenCscProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64,
   ws.getD 12 0#64, ws.getD 13 0#64, ws.getD 14 0#64, ws.getD 15 0#64⟩

private theorem bwenCscProbOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 16) :
    (bwenCscProbOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14,
    _ | ⟨w15, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenCscProbOfList, BwenCscProbStruct.toWords]

private def bwenCertOutOfList (ws : List (BitVec 64)) : BwenCertOutStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64, ws.getD 8 0#64⟩

private theorem bwenCertOutOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 9) :
    (bwenCertOutOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenCertOutOfList, BwenCertOutStruct.toWords]

private theorem bwenCscProbStruct_toWords_length (s : BwenCscProbStruct) :
    s.toWords.length = 16 := rfl

private theorem parsedCscProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pb : CscProbBufs}
    (hlay : ParsedCscProbLayout bufPtr pws ps pb) :
    pb.colPtrWs.length = ps.p.toNat + 1 ∧
    pb.rowIdxWs.length = ps.nnz.toNat ∧
    pb.valsWs.length = ps.nnz.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hnnzLe, hsz, _,
    _, _, _, _, _, _, _, _, _, hcolW, hrowW, hvalW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe] at hsz
  dsimp only [bwen2WireHdrBytes] at hsz
  have hDR := bwenAlign8_div8_mul8 (ps.nnz.toNat * 4)
  have hRowFit : ps.nnz.toNat ≤ 2 * (bwenAlign8 (ps.nnz.toNat * 4) / 8) := by
    unfold bwenAlign8 at hDR ⊢; omega
  have hbaseLen : 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + ps.nnz.toNat +
      ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
    by_cases h0 : ps.nGroups.toNat > 0
    · simp only [h0, ↓reduceIte] at hsz
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4); omega
    · simp only [h0, ↓reduceIte] at hsz; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hpos _ => ?_⟩
  · rw [hcolW, List.length_take, List.length_drop]; omega
  · rw [hrowW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]; omega
  · rw [hvalW, List.length_take, List.length_drop]; omega
  · rw [hyW, List.length_take, List.length_drop]; omega
  · rw [hlpW, List.length_take, List.length_drop]; omega
  · rw [hlnW, List.length_take, List.length_drop]; omega
  · rw [hrhoW, List.length_take, List.length_drop]; omega
  · rw [hloW, List.length_take, List.length_drop]; omega
  · rw [hhiW, List.length_take, List.length_drop]; omega
  · obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
    simp only [hpos, ↓reduceIte] at hsz
    have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
    have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
    have h1F : ps.nGroups.toNat + 1 ≤ 2 * (bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) := by
      unfold bwenAlign8 at h1 ⊢; omega
    have h2F : ps.nGroups.toNat ≤ 2 * (bwenAlign8 (ps.nGroups.toNat * 4) / 8) := by
      unfold bwenAlign8 at h2 ⊢; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hgpW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]; omega
    · rw [hgkW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]; omega
    · rw [hgwW, List.length_take, List.length_drop]; omega

private theorem work_split33 (w : BitVec 64) (rest8 : List (BitVec 64)) (h25 : 25 ≤ rest8.length) :
    array64 (w + 64#64) rest8 =
      (BwenCscProbMem (w + 64#64) (bwenCscProbOfList (rest8.take 16)) ⋆
        BwenCertOutMem (w + 192#64) (bwenCertOutOfList ((rest8.drop 16).take 9)) ⋆
        array64 (w + 264#64) (rest8.drop 25)) := by
  have h16 : (rest8.take 16).length = 16 := List.length_take_of_le (by omega)
  have h9 : ((rest8.drop 16).take 9).length = 9 := by simp; omega
  rw [array64_split_at (w + 64#64) rest8 16 (by omega),
    array64_split_at (w + 64#64 + BitVec.ofNat 64 (8 * 16)) (rest8.drop 16) 9 (by simp; omega),
    List.drop_drop]
  have ha1 : w + 64#64 + BitVec.ofNat 64 (8 * 16) = w + 192#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : w + 192#64 + BitVec.ofNat 64 (8 * 9) = w + 264#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]; dsimp only [BwenCscProbMem, BwenCertOutMem]
  rw [bwenCscProbOfList_toWords h16, bwenCertOutOfList_toWords h9]; ac_rfl

private theorem work_join33 (w : BitVec 64) (hdrWs : List (BitVec 64))
    (ps' : BwenCscProbStruct) (out' : BwenCertOutStruct) (rest33' : List (BitVec 64))
    (hhdr : hdrWs.length = 8) (h8len : 8 * (33 + rest33'.length) ≤ 2 ^ 64) :
    (array64 w hdrWs ⋆ BwenCscProbMem (w + 64#64) ps' ⋆
      BwenCertOutMem (w + 192#64) out' ⋆ array64 (w + 264#64) rest33') =
    bytes w (bytes64 (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest33')) := by
  have hlen : (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest33').length = 33 + rest33'.length := by
    simp [hhdr, bwenCscProbStruct_toWords_length, bwenCertOutStruct_toWords_length]; omega
  rw [← array64_eq_bytes w _ (by omega)]
  dsimp only [BwenCscProbMem, BwenCertOutMem]
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, hhdr, bwenCscProbStruct_toWords_length,
    bwenCertOutStruct_toWords_length, sep_assoc]

private theorem work_split3n (w : BitVec 64) (rest33 : List (BitVec 64)) (n : Nat)
    (h3n : 3 * n ≤ rest33.length) :
    array64 (w + 264#64) rest33 =
      (array64 (w + 264#64) (rest33.take (2 * n)) ⋆
        array64 (w + 264#64 + BitVec.ofNat 64 (8 * (2 * n))) ((rest33.drop (2 * n)).take n) ⋆
        array64 (w + 264#64 + BitVec.ofNat 64 (8 * (3 * n))) (rest33.drop (3 * n))) := by
  have ha : w + 264#64 + BitVec.ofNat 64 (8 * (2 * n)) + BitVec.ofNat 64 (8 * n) =
      w + 264#64 + BitVec.ofNat 64 (8 * (3 * n)) := by
    rw [BitVec.add_assoc (w + 264#64), ← BitVec.ofNat_add,
      show 8 * (2 * n) + 8 * n = 8 * (3 * n) by omega]
  rw [array64_split_at (w + 264#64) rest33 (2 * n) (by omega),
    array64_split_at (w + 264#64 + BitVec.ofNat 64 (8 * (2 * n)))
      (rest33.drop (2 * n)) n (by simp; omega),
    List.drop_drop, ha, show 2 * n + n = 3 * n by omega]
  ac_rfl

private theorem work_join3n (w : BitVec 64) (w2nWs thetaWs tailWs : List (BitVec 64)) (n : Nat)
    (hw2 : w2nWs.length = 2 * n) (hth : thetaWs.length = n) :
    (array64 (w + 264#64) w2nWs ⋆
      array64 (w + 264#64 + BitVec.ofNat 64 (8 * (2 * n))) thetaWs ⋆
      array64 (w + 264#64 + BitVec.ofNat 64 (8 * (3 * n))) tailWs) =
    array64 (w + 264#64) (w2nWs ++ thetaWs ++ tailWs) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, hw2, hth, show 2 * n + n = 3 * n by omega, sep_assoc]

private theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

private theorem decodeCertWords_of_words {n p : Nat} {cws : List (BitVec 64)}
    (hlen : cws.length = 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0)
    (htolFin : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64)) :
    ∃ ci : CertInput, decodeCertWords n p cws = some ci ∧
      ci.tolBits = cws.getD 0 0#64 ∧ ci.betaBits = (cws.drop 2).take p := by
  unfold decodeCertWords
  have hge2 : ¬(cws.length < 2) := by omega
  have hne : ¬(cws.length ≠ 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0) :=
    fun hc => hc hlen
  have htol : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) :=
    ⟨htolFin, htolNN⟩
  simp only [hge2, hne, htol, ↓reduceIte]; exact ⟨_, rfl, rfl, rfl⟩

private theorem mk_bwenCscCheckBytesWitness {probPtr : BitVec 64}
    {pb cb : List UInt8} {pws cws rest : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pbP : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {outC : BwenCertOutStruct}
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedCscProbLayout probPtr pws ps pbP)
    (hVal : ValidatedCscProb ps pbP M P)
    (hcLen : cws.length = 2 + ps.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then ps.n.toNat else 0)
    (herr : outC.errCode = bwenErrOk)
    (hw : UnifiedCertWitness P ((cws.drop 2).take ps.p.toNat)
      (cws.getD 0 0#64) outC.D_lo outC.P_hi outC.gap_hi) :
    let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
      outC.screenedCount, ps.n, ps.p]
    BwenCscCheckBytesWitness pb cb (bytes64 (ows ++ rest)) := by
  obtain ⟨P', hnE, hpE, hngE, hdecP, hXE, hYE, hCE, hGpE, hGkE⟩ :=
    decodeBwn2ProbWords_of_parsed_validated hLayout hVal
  have hw' := unifiedCertWitness_congr hnE hpE hngE hXE hYE hCE hGpE hGkE hw
  have hPn : P'.n = ps.n.toNat := hnE.trans hVal.hn.symm
  have hPp : P'.p = ps.p.toNat := hpE.trans hVal.hp.symm
  obtain ⟨ci, hdecC, htolE, hbetaE⟩ := decodeCertWords_of_words
    (n := P'.n) (p := P'.p) (by rw [hPn, hPp]; exact hcLen) hw'.2.1 hw'.2.2.1
  let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p]
  let hdr : OutHdr := ⟨1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p⟩
  refine ⟨pws, cws, ows, P', ci, hdr, hpwsB, hdecP, hcwsB, hdecC,
    (bytes64_take_hdr ows rest rfl).symm, decodeOutHdr_of_words _ _ _ _ _ _ _ _ [],
    rfl, herr, hPn.symm, hPp.symm, ?_⟩
  rw [hbetaE, htolE, hPp]; exact hw'

private theorem rejoin_w8_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length) (hhl : hdrWs.length = 8)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m') :
    Q (0#64, ()) m' := by
  refine hQ 0#64 (bytes64 (hdrWs ++ wws.drop 8)) m'
    (by rw [bytes64_length_eq, List.length_append, hhl, List.length_drop]; omega)
    (Or.inl rfl) ?_ (fun h => nomatch h)
  have hlen : (hdrWs ++ wws.drop 8).length = wws.length := by simp [hhl]; omega
  rw [← array64_eq_bytes workPtr (hdrWs ++ wws.drop 8) (by omega),
    array64_append workPtr hdrWs (wws.drop 8), hhl]
  exact sep_cast hm' (by ac_rfl)

private theorem rejoin_w33_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs rest33' : List (BitVec 64)}
    {psP : BwenCscProbStruct} {out' : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h33 : 33 ≤ wws.length)
    (hhl : hdrWs.length = 8) (hrl : rest33'.length = wws.length - 33)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr hdrWs ⋆
      BwenCscProbMem (workPtr + 64#64) psP ⋆ BwenCertOutMem (workPtr + 192#64) out' ⋆
      array64 (workPtr + 264#64) rest33' ⋆ R) m') :
    Q (0#64, ()) m' := by
  let ws' := hdrWs ++ psP.toWords ++ out'.toWords ++ rest33'
  refine hQ 0#64 (bytes64 ws') m'
    (by rw [bytes64_length_eq]; dsimp only [ws']
        simp [hhl, hrl, bwenCscProbStruct_toWords_length, bwenCertOutStruct_toWords_length]; omega)
    (Or.inl rfl) ?_ (fun h => nomatch h)
  rw [← work_join33 workPtr hdrWs psP out' rest33' hhl (by omega)]
  exact sep_cast hm' (by ac_rfl)

private theorem finish_csc_check_bytes {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws w2n' th' tailWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {out' : BwenCertOutStruct}
    {R Rtail0 : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {okC : Bool}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h33 : 33 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLenIf : cws.length = 2 + psP.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0)
    (hw2L : w2n'.length = 2 * psP.n.toNat) (hthL : th'.length = psP.n.toNat)
    (htailL : tailWs.length = (wws.length - 33) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 33)
    (hm' : (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
      array64 workPtr [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi, out'.gap_hi,
        out'.errCode, out'.screenedCount, psP.n, psP.p] ⋆
      BwenCertOutMem (workPtr + 192#64) out' ⋆
      array64 (workPtr + 264#64) w2n' ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      bytes certPtr cb ⋆ R) m')
    (hok : okC = true → out'.errCode = bwenErrOk ∧
      ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb psP pbP M P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat)
          (cws.getD 0 0#64) out'.D_lo out'.P_hi out'.gap_hi) :
    Q (if okC then 1#64 else 0#64, ()) m' := by
  let hdrF : List (BitVec 64) :=
    [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi, out'.gap_hi,
      out'.errCode, out'.screenedCount, psP.n, psP.p]
  let rest33' := w2n' ++ th' ++ tailWs
  have hrl : rest33'.length = wws.length - 33 := by
    dsimp only [rest33']; simp [hw2L, hthL, htailL]; omega
  let ws' := hdrF ++ psP.toWords ++ out'.toWords ++ rest33'
  refine hQ (if okC then 1#64 else 0#64) (bytes64 ws') m'
    (by rw [bytes64_length_eq]; dsimp only [ws', hdrF]
        simp [hrl, bwenCscProbStruct_toWords_length, bwenCertOutStruct_toWords_length]; omega)
    (by cases okC <;> simp) ?_ ?_
  · rw [← work_join33 workPtr hdrF psP out' rest33' rfl (by omega)]
    have hm1 : ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
        (bytes certPtr cb ⋆ array64 workPtr hdrF ⋆ BwenCertOutMem (workPtr + 192#64) out' ⋆
          array64 (workPtr + 264#64) rest33' ⋆ R)) m' := by
      rw [← work_join3n workPtr w2n' th' tailWs psP.n.toNat hw2L hthL]
      exact sep_cast hm' (by ac_rfl)
    have hm2 := sep_mono hFromProb0 hm1
    rw [hpwsB, sep_emp] at hm2
    exact sep_cast hm2 (by ac_rfl)
  · intro hrc
    have hokT : okC = true := by cases okC <;> simp at hrc ⊢
    subst hokT
    obtain ⟨herr, M, P, hVal, hw⟩ := hok rfl
    have hwsEq : ws' = [1#64, out'.D_lo, out'.P_hi, out'.gap_hi, out'.errCode,
        out'.screenedCount, psP.n, psP.p] ++ (psP.toWords ++ out'.toWords ++ rest33') := by
      simp only [ws', hdrF, ↓reduceIte, List.append_assoc]
    rw [hwsEq]
    exact mk_bwenCscCheckBytesWitness hpwsB hcwsB hLayout hVal hcLenIf herr hw

/-! ## 2. `bwen_csc_parse_prob_bytes_wp` -/

public theorem bwen_csc_parse_prob_bytes_wp (Γ : Env)
    (hSize : Γ.Has "bwen_csc_prob_bytes_size" bwenCscProbBytesSizeSpec) :
    ∀ xs m Q X, bwenCscParseProbBytesSpec xs m Q X →
      Func.wp Γ bwen_csc_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hblen, hpBs60, hQ⟩
  unfold Func.wp bwen_csc_parse_prob_bytes_body
  have hFalse : Q (false, ()) mem := hQ false ps0 mem hm (fun h => nomatch h)
  by_cases hBuf0 : bufPtr = 0#64
  · subst hBuf0; sym => fsteps; tactic => exact hFalse
  by_cases hProb0 : probOutPtr = 0#64
  · subst hProb0; sym => fsteps; tactic => exact hFalse
  by_cases hLt64 : blen.toNat < 64
  · sym => fsteps; tactic => exact hFalse
  by_cases hAl : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · have hMod8 : pBs.length % 8 = 0 := by
      have := mod8_of_or_and7 bufPtr blen hAl; omega
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs (by omega)
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := by omega
    have h8le : 8 ≤ pws.length := by omega
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          array64 (bufPtr + 64#64) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 h8le, list_take8_eq pws h8le]
    have hmS : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64,
          pws.getD 7 0#64] ⋆
        array64 probOutPtr ps0.toWords ⋆
        Shield (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R)) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenCscProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1; unfold BwenCscProbMem at hm1; unfold Shield
      exact sep_cast hm1 (by ac_rfl)
    have hBack : ∀ (ps' : BwenCscProbStruct) (m' : Mem 64),
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          BwenCscProbMem probOutPtr ps' ⋆
          Shield (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R)) m' →
        (bytes bufPtr pBs ⋆ BwenCscProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
    unfold BwenCscProbStruct.toWords at hmS
    clear hm
    sym =>
      fsteps
      all_goals ftactic => try exact hFalse
      ftactic =>
        let nW := pws.getD 2 0#64
        let pW := pws.getD 3 0#64
        let ngW := pws.getD 4 0#64
        let nnzW := pws.getD 5 0#64
        have hmag : pws.getD 0 0#64 = bwen2WireMagic := by assumption
        have hver : pws.getD 1 0#64 = bwen2WireVersion := by assumption
        have hfl : pws.getD 6 0#64 = 0#64 := by assumption
        refine head_wp_call (vs := (nW, pW, ngW, nnzW, ())) rfl
          (hSize (nW, pW, ngW, nnzW, ()) mem _ X ?_)
        dsimp only [bwenCscProbBytesSizeSpec]
        let expNat := bwen2ProbBytesSize nW.toNat pW.toNat ngW.toNat nnzW.toNat
        let expBv := BitVec.ofNat 64 expNat
        have hexpLt := bwen2ProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat nnzW.toNat
        have hexpBv : expBv.toNat = expNat := by
          dsimp only [expBv]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        sym =>
          fsteps
          all_goals ftactic => try exact hFalse
          · tactic =>
              have hszNe0 : expNat ≠ 0 := by
                have hne : expBv ≠ 0#64 := by assumption
                intro h0; exact hne (BitVec.eq_of_toNat_eq (hexpBv.trans h0))
              have ⟨hn1, hnM, hp1, hpM, hngP, hnnzLe⟩ :=
                valid_dims_of_bwen2ProbBytesSize_ne_zero hszNe0
              have hblenEq : expNat = pws.length * 8 := by
                have hb : blen = expBv := by assumption
                have hbn := congrArg BitVec.toNat hb; rw [hexpBv] at hbn; omega
              have htotEq : (pws.getD 7 0#64).toNat = pws.length * 8 := by
                have ht : pws.getD 7 0#64 = expBv := by assumption
                have htn := congrArg BitVec.toNat ht; rw [hexpBv] at htn; omega
              have hngPos : ngW.toNat > 0 := by
                have h : 0#64 < ngW := by assumption
                rw [BitVec.lt_def] at h; exact h
              have hcore := bwen2Prob_ptrs_core bufPtr nW pW nnzW hnM hpM hnnzLe
              have hgrp := bwen2Prob_ptrs_grp bufPtr nW pW ngW nnzW hnM hpM (by omega) hnnzLe
              let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat; let nnz := nnzW.toNat
              let offCol := 8
              let offRow := offCol + (p + 1)
              let offVal := offRow + bwenAlign8 (nnz * 4) / 8
              let offY := offVal + nnz
              let offLp := offY + n
              let offLn := offLp + p
              let offRho := offLn + p
              let offLo := offRho + p
              let offHi := offLo + p
              let offGPtr := offHi + p
              let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
              let offGW := offGKind + bwenAlign8 (ng * 4) / 8
              let pb : CscProbBufs := {
                colPtrWs := (pws.drop offCol).take (p + 1)
                rowIdxWs := (unpackU64ToU32
                  ((pws.drop offRow).take (bwenAlign8 (nnz * 4) / 8))).take nnz
                valsWs := (pws.drop offVal).take nnz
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
              let ps' : BwenCscProbStruct := {
                n := nW, p := pW, nGroups := ngW, nnz := nnzW
                pColPtr := bufPtr + BitVec.ofNat 64 (8 * offCol)
                pRowIdx := bufPtr + BitVec.ofNat 64 (8 * offRow)
                pVals := bufPtr + BitVec.ofNat 64 (8 * offVal)
                pY := bufPtr + BitVec.ofNat 64 (8 * offY)
                pLamPos := bufPtr + BitVec.ofNat 64 (8 * offLp)
                pLamNeg := bufPtr + BitVec.ofNat 64 (8 * offLn)
                pRho := bufPtr + BitVec.ofNat 64 (8 * offRho)
                pLo := bufPtr + BitVec.ofNat 64 (8 * offLo)
                pHi := bufPtr + BitVec.ofNat 64 (8 * offHi)
                pGroupPtr := bufPtr + BitVec.ofNat 64 (8 * offGPtr)
                pGroupKind := bufPtr + BitVec.ofNat 64 (8 * offGKind)
                pGroupW := bufPtr + BitVec.ofNat 64 (8 * offGW) }
              have hLay : ParsedCscProbLayout bufPtr pws ps' pb :=
                ⟨h8le, hmag, hver, hfl, rfl, rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hnnzLe,
                  hblenEq, htotEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                  fun h0 => absurd h0 (by dsimp only [ps']; omega)⟩
              obtain ⟨Rtail, hTo, hFrom⟩ :=
                bwn2_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
              refine hQ true ps' _ ?_ fun _ =>
                ⟨hBuf0, hProb0, pws, pb, Rtail, hpwsB, hLay,
                  fun m0 hm0 => hTo m0 (by rwa [hpwsB]),
                  fun m0 hm0 => by have := hFrom m0 hm0; rwa [hpwsB] at this⟩
              apply hBack
              unfold BwenCscProbMem BwenCscProbStruct.toWords
              dsimp only [ps', offCol, offRow, offVal, offY, offLp, offLn, offRho, offLo, offHi,
                offGPtr, offGKind, offGW, n, p, ng, nnz]
              rw [← hcore.1, ← hcore.2.1, ← hcore.2.2.1, ← hcore.2.2.2.1, ← hcore.2.2.2.2.1,
                ← hcore.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.2.1,
                ← hcore.2.2.2.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.2.2.2, ← hgrp.1, ← hgrp.2]
              framecalc
          · tactic =>
              have hszNe0 : expNat ≠ 0 := by
                have hne : expBv ≠ 0#64 := by assumption
                intro h0; exact hne (BitVec.eq_of_toNat_eq (hexpBv.trans h0))
              have ⟨hn1, hnM, hp1, hpM, hngP, hnnzLe⟩ :=
                valid_dims_of_bwen2ProbBytesSize_ne_zero hszNe0
              have hblenEq : expNat = pws.length * 8 := by
                have hb : blen = expBv := by assumption
                have hbn := congrArg BitVec.toNat hb; rw [hexpBv] at hbn; omega
              have htotEq : (pws.getD 7 0#64).toNat = pws.length * 8 := by
                have ht : pws.getD 7 0#64 = expBv := by assumption
                have htn := congrArg BitVec.toNat ht; rw [hexpBv] at htn; omega
              have hng0 : ngW.toNat = 0 := by
                have h : ¬(0#64 < ngW) := by assumption
                rw [BitVec.lt_def] at h; simp at h; omega
              have hcore := bwen2Prob_ptrs_core bufPtr nW pW nnzW hnM hpM hnnzLe
              let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat; let nnz := nnzW.toNat
              let offCol := 8
              let offRow := offCol + (p + 1)
              let offVal := offRow + bwenAlign8 (nnz * 4) / 8
              let offY := offVal + nnz
              let offLp := offY + n
              let offLn := offLp + p
              let offRho := offLn + p
              let offLo := offRho + p
              let offHi := offLo + p
              let offGPtr := offHi + p
              let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
              let offGW := offGKind + bwenAlign8 (ng * 4) / 8
              let pb : CscProbBufs := {
                colPtrWs := (pws.drop offCol).take (p + 1)
                rowIdxWs := (unpackU64ToU32
                  ((pws.drop offRow).take (bwenAlign8 (nnz * 4) / 8))).take nnz
                valsWs := (pws.drop offVal).take nnz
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
              let ps' : BwenCscProbStruct := {
                n := nW, p := pW, nGroups := ngW, nnz := nnzW
                pColPtr := bufPtr + BitVec.ofNat 64 (8 * offCol)
                pRowIdx := bufPtr + BitVec.ofNat 64 (8 * offRow)
                pVals := bufPtr + BitVec.ofNat 64 (8 * offVal)
                pY := bufPtr + BitVec.ofNat 64 (8 * offY)
                pLamPos := bufPtr + BitVec.ofNat 64 (8 * offLp)
                pLamNeg := bufPtr + BitVec.ofNat 64 (8 * offLn)
                pRho := bufPtr + BitVec.ofNat 64 (8 * offRho)
                pLo := bufPtr + BitVec.ofNat 64 (8 * offLo)
                pHi := bufPtr + BitVec.ofNat 64 (8 * offHi)
                pGroupPtr := 0#64, pGroupKind := 0#64, pGroupW := 0#64 }
              have hLay : ParsedCscProbLayout bufPtr pws ps' pb :=
                ⟨h8le, hmag, hver, hfl, rfl, rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hnnzLe,
                  hblenEq, htotEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  fun hpos => absurd hpos (by dsimp only [ps']; omega),
                  fun _ => ⟨rfl, rfl, rfl⟩⟩
              obtain ⟨Rtail, hTo, hFrom⟩ :=
                bwn2_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
              refine hQ true ps' _ ?_ fun _ =>
                ⟨hBuf0, hProb0, pws, pb, Rtail, hpwsB, hLay,
                  fun m0 hm0 => hTo m0 (by rwa [hpwsB]),
                  fun m0 hm0 => by have := hFrom m0 hm0; rwa [hpwsB] at this⟩
              apply hBack
              unfold BwenCscProbMem BwenCscProbStruct.toWords
              dsimp only [ps', offCol, offRow, offVal, offY, offLp, offLn, offRho, offLo, offHi,
                n, p, nnz]
              rw [← hcore.1, ← hcore.2.1, ← hcore.2.2.1, ← hcore.2.2.2.1, ← hcore.2.2.2.2.1,
                ← hcore.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.2.1,
                ← hcore.2.2.2.2.2.2.2.2.1]
              framecalc
  · sym => fsteps; tactic => exact hFalse

/-! ## 3. `bwen_csc_check_bytes_wp` -/

private def CscEpilogueInv (certPtr workPtr : BitVec 64) (cb : List UInt8)
    (cws tailWs : List (BitVec 64)) (psP : BwenCscProbStruct) (pbP : CscProbBufs)
    (R Rtail0 : Mem 64 → Prop) (ok : Bool) (m : Mem 64) : Prop :=
  ∃ (w2n' th' : List (BitVec 64)) (out' : BwenCertOutStruct),
    w2n'.length = 2 * psP.n.toNat ∧ th'.length = psP.n.toNat ∧
    (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        psP.n, psP.p] ⋆
      BwenCertOutMem (workPtr + 192#64) out' ⋆
      array64 (workPtr + 264#64) w2n' ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      bytes certPtr cb ⋆ R) m ∧
    (ok = true → out'.errCode = bwenErrOk ∧
      ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb psP pbP M P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat)
          (cws.getD 0 0#64) out'.D_lo out'.P_hi out'.gap_hi)

private c0_subexpr! cscCheckPostWlenSub from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! cscCheckEpilogueSub from cscCheckPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! cscCheckNoThetaCoreSub from cscCheckPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry,
   to_call "bwen_csc_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry]

private c0_subexpr! cscCheckHasThetaCoreSub from cscCheckPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry,
   to_call "bwen_csc_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT, to_group 1, entry]

private c0_subexpr! cscCheckMidSub from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr_slice! cscCheckInitSlice from bwen_csc_check_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! cscCheckMidSlice from cscCheckMidSub at [] cut
  [k at [to_jnz 5, jnzF,
         to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
         to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]]

private theorem csc_check_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr outPtrW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws tailWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs}
    {R Rtail0 : Mem 64 → Prop} {ok : Bool} {mEp : Mem 64}
    (hOW : outPtrW = workPtr + 192#64)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (hwwsGe33 : 33 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLenIf : cws.length = 2 + psP.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0)
    (htailL : tailWs.length = (wws.length - 33) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 33)
    (hEp : CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (cscCheckEpilogueSub workPtr outPtrW ok) mEp := by
  subst hOW
  rcases hEp with ⟨w2n', th', out', hw2L, hthL, hmEp, hokEp⟩
  have hmEpS : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
        bwenErrBadBuf, 0#64, psP.n, psP.p] ⋆
      array64 (workPtr + 192#64) out'.toWords ⋆
      Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
        array64 (workPtr + 264#64) w2n' ⋆
        array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
        array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        bytes certPtr cb ⋆ R)) mEp := by
    unfold BwenCertOutMem at hmEp; unfold Shield; exact sep_cast hmEp (by ac_rfl)
  unfold BwenCertOutStruct.toWords at hmEpS
  clear hmEp
  unfold cscCheckEpilogueSub
  cases ok
  · sym =>
      fsteps
      tactic =>
        refine finish_csc_check_bytes (okC := false) (out' := out') hQ hwwsL hw8 hwb60 hwwsGe33
          hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L hthL htailL h3nLe ?_ (fun h => nomatch h)
        unfold BwenCertOutMem BwenCertOutStruct.toWords; unfold Shield at *; framecalc
  · sym =>
      fsteps
      tactic =>
        refine finish_csc_check_bytes (okC := true) hQ hwwsL hw8 hwb60 hwwsGe33
          hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L hthL htailL h3nLe ?_ hokEp
        unfold BwenCertOutMem BwenCertOutStruct.toWords; unfold Shield at *; framecalc

private theorem csc_check_no_theta_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_csc_rescale_dual" bwenCscRescaleDualSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec)
    {certPtr workPtr probPtrW outPtrW w2nPtrW thTmpPtrW tolW betaPtrW : BitVec 64}
    {cb : List UInt8} {cws w2n0 thTmp0 tailWs betaWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {outInit : BwenCertOutStruct} {R Rtail0 : Mem 64 → Prop} {mInit : Mem 64}
    {Js : Tup Cont [[.bool]]}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : w2nPtrW = workPtr + 264#64)
    (hTh : thTmpPtrW = workPtr + 264#64 + 2#64 * psP.n * 8#64)
    (hTol : tolW = cws.getD 0 0#64) (hBeta : betaPtrW = certPtr + 16#64)
    (hThetaTmpAddr : workPtr + 264#64 + 2#64 * psP.n * 8#64 =
      workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hbetaEq : betaWs = cws.drop 2) (hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs)
    (hbetaL : betaWs.length = psP.p.toNat) (hw2n0L : w2n0.length = 2 * psP.n.toNat)
    (hthTmp0L : thTmp0.length = psP.n.toNat)
    (hVal : ValidatedCscProb psP pbP M P)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hJep : ∀ (ok : Bool) (mEp : Mem 64),
      CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp → Js.1 (ok, ()) mEp)
    (hmInit : (CscProbMem (workPtr + 64#64) psP pbP ⋆
      BwenCertOutMem (workPtr + 192#64) outInit ⋆
      array64 (workPtr + 264#64) w2n0 ⋆
      array64 (certPtr + 16#64) betaWs ⋆
      Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        psP.n, psP.p] ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R) mInit) :
    wp Γ Q X
      (cscCheckNoThetaCoreSub probPtrW outPtrW w2nPtrW thTmpPtrW tolW betaPtrW Js) mInit := by
  subst hPW hOW hW2 hTh hTol hBeta
  have hPn := hVal.hn; have hPp := hVal.hp
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let betaOptMem : Mem 64 → Prop :=
    if certPtr + 16#64 = 0#64 then array64 (certPtr + 16#64) betaWs else emp
  have hBetaOptEq :
      array64 (certPtr + 16#64) betaWs =
        ((if certPtr + 16#64 = 0#64 then emp
          else array64 (certPtr + 16#64) betaWs) ⋆ betaOptMem) := by
    dsimp only [betaOptMem]
    by_cases h0 : certPtr + 16#64 = 0#64 <;> simp [h0, sep_emp, emp_sep]
  unfold cscCheckNoThetaCoreSub
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ())) rfl
    (hPrimal (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ()) _ _ X
      ⟨psP, pbP, M, P, betaWs, w2n0, outInit,
        Rtail0 ⋆ array64 workPtr hdr2 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R,
        by dsimp only [hdr2]; exact sep_cast hmInit (by ac_rfl),
        hVal, by omega, by omega, fun okP w2n1 out1 m2 hw2n1L hm2 hokP => ?_⟩)
  cases okP
  · sym =>
      fsteps
      tactic =>
        refine hJep false _ ⟨w2n1, thTmp0, out1, by omega, hthTmp0L, ?_, fun h => nomatch h⟩
        rw [hSpC, ← hbetaEq]; dsimp only [hdr2] at hm2; exact sep_cast hm2 (by ac_rfl)
  · obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ := hokP rfl
    have hm2U : (array64 (workPtr + 192#64) out1.toWords ⋆
        Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
          array64 (workPtr + 264#64) w2n1 ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R)) m2 := by
      unfold BwenCertOutMem at hm2; unfold Shield; exact sep_cast hm2 (by ac_rfl)
    unfold BwenCertOutStruct.toWords at hm2U
    sym =>
      fsteps
      ftactic =>
        have hw2Sp := array64_split_at (workPtr + 264#64) w2n1 P.n (by omega)
        refine head_wp_call
          (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64,
            workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)), workPtr + 192#64, ()))
          (by simp only [vals, Arg.val]
              exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext hThetaTmpAddr rfl))))
          (hRescale (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64,
            workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)), workPtr + 192#64, ())
            m2 _ X ⟨psP, pbP, M, P, betaWs, w2n1.take P.n, thTmp0, out1,
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n) ⋆ Rtail0 ⋆
              array64 workPtr hdr2 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
              array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ betaOptMem ⋆ R,
            by rw [hw2Sp, hBetaOptEq] at hm2; exact sep_cast hm2 (by ac_rfl),
            hVal, fun _ => by omega, by simp [hw2n1L]; omega, by omega,
            fun okR th1 out2 m3 hth1L hm3 hokR => ?_⟩)
        have hm3W : (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
            BwenCertOutMem (workPtr + 192#64) out2 ⋆ array64 (workPtr + 264#64) w2n1 ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th1 ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
            bytes certPtr cb ⋆ R) m3 := by
          rw [hSpC, ← hbetaEq, hw2Sp, hBetaOptEq]; exact sep_cast hm3 (by ac_rfl)
        cases okR
        · sym =>
            fsteps
            tactic =>
              exact hJep false _ ⟨w2n1, th1, out2, by omega, by omega, hm3W, fun h => nomatch h⟩
        · obtain ⟨hDloF, _, C, hDloBd, hCb⟩ := hokR rfl
          sym =>
            fstep
            ftactic =>
              refine head_wp_call (vs := (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ())) rfl
                (hFinalize (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ()) m3 _ X ⟨out2,
                  CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
                    array64 (workPtr + 264#64) w2n1 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th1 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                    bytes certPtr cb ⋆ R,
                  sep_cast hm3W (by ac_rfl), fun okF out3 m4 hm4 hokF => ?_⟩)
              sym =>
                fsteps
                tactic =>
                  refine hJep okF _ ⟨w2n1, th1, out3, by omega, by omega,
                    sep_cast hm4 (by ac_rfl), fun hT => ?_⟩
                  obtain ⟨hp3, hd3, _, hErr3, hGapF, hGapNN, _, _, hDiff, hGapLe⟩ := hokF hT
                  rw [hbetaTk]
                  refine ⟨hErr3, M, P, hVal, by omega, htolF, htolNN, hd3 ▸ hDloF, hp3 ▸ hPhiF,
                    hGapF, hGapNN, hGapLe htolF, hp3 ▸ hd3 ▸ hDiff, hBetaFin, sβ,
                    fun i => f64ValRat (th1.getD i.val 0#64), C, hBox, hsβ, hp3 ▸ hPhiBd,
                    hd3 ▸ hDloBd, hCb⟩

private theorem csc_check_has_theta_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec)
    {certPtr workPtr probPtrW outPtrW w2nPtrW tolW betaPtrW thCertPtrW : BitVec 64}
    {cb : List UInt8} {cws w2n0 thTmp0 tailWs betaWs thCertWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {outInit : BwenCertOutStruct} {R Rtail0 : Mem 64 → Prop} {mInit : Mem 64}
    {Js : Tup Cont [[.bool]]}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : w2nPtrW = workPtr + 264#64)
    (hTol : tolW = cws.getD 0 0#64) (hBeta : betaPtrW = certPtr + 16#64)
    (hTh : thCertPtrW = certPtr + 16#64 + psP.p * 8#64)
    (hThetaCertAddr : certPtr + 16#64 + psP.p * 8#64 =
      certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat))
    (hCertSplitBeta : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) betaWs ⋆
        array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs))
    (hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs)
    (hbetaL : betaWs.length = psP.p.toNat) (hthCertL : thCertWs.length = psP.n.toNat)
    (hw2n0L : w2n0.length = 2 * psP.n.toNat) (hthTmp0L : thTmp0.length = psP.n.toNat)
    (hVal : ValidatedCscProb psP pbP M P)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hJep : ∀ (ok : Bool) (mEp : Mem 64),
      CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp → Js.1 (ok, ()) mEp)
    (hmInit : (CscProbMem (workPtr + 64#64) psP pbP ⋆
      BwenCertOutMem (workPtr + 192#64) outInit ⋆
      array64 (workPtr + 264#64) w2n0 ⋆
      array64 (certPtr + 16#64) betaWs ⋆
      array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆
      Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        psP.n, psP.p] ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R) mInit) :
    wp Γ Q X
      (cscCheckHasThetaCoreSub probPtrW outPtrW w2nPtrW tolW betaPtrW thCertPtrW Js) mInit := by
  subst hPW hOW hW2 hTol hBeta hTh
  have hPn := hVal.hn; have hPp := hVal.hp
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let betaOptMem : Mem 64 → Prop :=
    if certPtr + 16#64 = 0#64 then array64 (certPtr + 16#64) betaWs else emp
  have hBetaOptEq :
      array64 (certPtr + 16#64) betaWs =
        ((if certPtr + 16#64 = 0#64 then emp
          else array64 (certPtr + 16#64) betaWs) ⋆ betaOptMem) := by
    dsimp only [betaOptMem]
    by_cases h0 : certPtr + 16#64 = 0#64 <;> simp [h0, sep_emp, emp_sep]
  unfold cscCheckHasThetaCoreSub
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ())) rfl
    (hPrimal (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ()) _ _ X
      ⟨psP, pbP, M, P, betaWs, w2n0, outInit,
        Rtail0 ⋆ array64 workPtr hdr2 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆ R,
        by dsimp only [hdr2]; exact sep_cast hmInit (by ac_rfl),
        hVal, by omega, by omega, fun okP w2n1 out1 m2 hw2n1L hm2 hokP => ?_⟩)
  cases okP
  · sym =>
      fsteps
      tactic =>
        refine hJep false _ ⟨w2n1, thTmp0, out1, by omega, hthTmp0L, ?_, fun h => nomatch h⟩
        rw [hCertSplitBeta]; dsimp only [hdr2] at hm2; exact sep_cast hm2 (by ac_rfl)
  · obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ := hokP rfl
    have hm2U : (array64 (workPtr + 192#64) out1.toWords ⋆
        Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
          array64 (workPtr + 264#64) w2n1 ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆ R)) m2 := by
      unfold BwenCertOutMem at hm2; unfold Shield; exact sep_cast hm2 (by ac_rfl)
    unfold BwenCertOutStruct.toWords at hm2U
    sym =>
      fsteps
      ftactic =>
        refine head_wp_call
          (vs := (workPtr + 64#64, certPtr + 16#64,
            certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat), workPtr + 192#64, ()))
          (by simp only [vals, Arg.val]
              exact Prod.ext rfl (Prod.ext rfl (Prod.ext hThetaCertAddr rfl)))
          (hDual (workPtr + 64#64, certPtr + 16#64,
            certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat), workPtr + 192#64, ())
            m2 _ X ⟨psP, pbP, M, P, betaWs, thCertWs, out1,
            array64 (workPtr + 264#64) w2n1 ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
              array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ betaOptMem ⋆ R,
            by rw [hBetaOptEq] at hm2; exact sep_cast hm2 (by ac_rfl),
            hVal, fun _ => by omega, by omega, fun okD out2 m3 hEqD hokD => ?_⟩)
        have hm3W : (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
            BwenCertOutMem (workPtr + 192#64) out2 ⋆ array64 (workPtr + 264#64) w2n1 ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
            bytes certPtr cb ⋆ R) m3 := by
          have hm3 := hEqD.2.2.2.2.2
          rw [hCertSplitBeta, hBetaOptEq]; exact sep_cast hm3 (by ac_rfl)
        cases okD
        · sym =>
            fsteps
            tactic =>
              exact hJep false _ ⟨w2n1, thTmp0, out2, by omega, hthTmp0L, hm3W, fun h => nomatch h⟩
        · obtain ⟨hDloF, _, C, hDloBd, hCb⟩ := hokD rfl
          sym =>
            fstep
            ftactic =>
              refine head_wp_call (vs := (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ())) rfl
                (hFinalize (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ()) m3 _ X ⟨out2,
                  CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆ array64 workPtr hdr2 ⋆
                    array64 (workPtr + 264#64) w2n1 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                    bytes certPtr cb ⋆ R,
                  sep_cast hm3W (by ac_rfl), fun okF out3 m4 hm4 hokF => ?_⟩)
              sym =>
                fsteps
                tactic =>
                  refine hJep okF _ ⟨w2n1, thTmp0, out3, by omega, hthTmp0L,
                    sep_cast hm4 (by ac_rfl), fun hT => ?_⟩
                  obtain ⟨hp3, hd3, _, hErr3, hGapF, hGapNN, _, _, hDiff, hGapLe⟩ := hokF hT
                  rw [hbetaTk]
                  refine ⟨hErr3, M, P, hVal, by omega, htolF, htolNN, hd3 ▸ hDloF, hp3 ▸ hPhiF,
                    hGapF, hGapNN, hGapLe htolF, hp3 ▸ hd3 ▸ hDiff, hBetaFin, sβ,
                    fun i => f64ValRat (thCertWs.getD i.val 0#64), C, hBox, hsβ, hp3 ▸ hPhiBd,
                    hd3 ▸ hDloBd, hCb⟩

private theorem csc_check_no_theta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "bwen_csc_validate_prob" bwenCscValidateProbSpec)
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_csc_rescale_dual" bwenCscRescaleDualSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec)
    {probPtr certPtr clen workPtr probPtrW outPtrW offW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws rest33 : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : offW = 264#64)
    (hcl : clen.toNat = cb.length)
    (_hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwwsGe33 : 33 ≤ wws.length) (hcwsL : cws.length = cb.length / 8)
    (hcwsB : bytes64 cws = cb) (hcb8 : cb.length % 8 = 0) (_hcwsGe2 : 2 ≤ cws.length)
    (hrest33L : rest33.length = wws.length - 33)
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (h3nLe : 3 * psP.n.toNat ≤ rest33.length)
    (hHasTheta : (cws.getD 1 0#64 &&& 1#64) = 0#64)
    (hm1 : (bytes probPtr pb ⋆
        BwenCscProbMem (workPtr + 64#64) psP ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 192#64) out0 ⋆
        array64 (workPtr + 264#64) rest33 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (cscCheckPostWlenSub certPtr clen workPtr probPtrW outPtrW offW psP.n psP.p) m1 := by
  subst hPW hOW hW2
  have hn1 : 1 ≤ psP.n.toNat := hLayout.2.2.2.2.2.2.2.2.1
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.1
  have hp1 : 1 ≤ psP.p.toNat := hLayout.2.2.2.2.2.2.2.2.2.2.1
  have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.2.1
  unfold bwenMaxDim at hnM hpM
  have hThetaTmpAddr :
      workPtr + 264#64 + 2#64 * psP.n * 8#64 =
        workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]; congr 1; grind
  let betaOptMem : Mem 64 → Prop :=
    if certPtr + 16#64 = 0#64 then array64 (certPtr + 16#64) (cws.drop 2) else emp
  have hBetaOptEq :
      array64 (certPtr + 16#64) (cws.drop 2) =
        ((if certPtr + 16#64 = 0#64 then emp
          else array64 (certPtr + 16#64) (cws.drop 2)) ⋆ betaOptMem) := by
    dsimp only [betaOptMem]
    by_cases h0 : certPtr + 16#64 = 0#64 <;> simp [h0, sep_emp, emp_sep]
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn2_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
  have hBufLens := parsedCscProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest33.take (2 * psP.n.toNat)
  let thTmp0 := (rest33.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest33.drop (3 * psP.n.toNat)
  have htailL : tailWs.length = (wws.length - 33) - 3 * psP.n.toNat := by
    dsimp only [tailWs]; simp [hrest33L]
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := by dsimp only [w2n0]; simp; omega
  have hthTmp0L : thTmp0.length = psP.n.toNat := by dsimp only [thTmp0]; simp; omega
  unfold cscCheckPostWlenSub
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp
    · tactic =>
        refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
          (hdrWs := hdr2) (psP := psP) (out' := out0) (rest33' := rest33) rfl hrest33L ?_
        rw [hSpC]; dsimp only [hdr2]; framecalc
    · fstep; fsteps_nogrp
      ftactic =>
        have hclEq : clen = 16#64 + psP.p * 8#64 + 0#64 := by assumption
        have hcLen : cws.length = 2 + psP.p.toNat := by
          have h1 := congrArg BitVec.toNat hclEq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.add_mod_mod, Nat.mod_add_mod] at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hcLenIf : cws.length = 2 + psP.p.toNat +
            (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) := by
          rw [hHasTheta]; simp [hcLen]
        let betaWs := cws.drop 2
        have hbetaL : betaWs.length = psP.p.toNat := by dsimp only [betaWs]; simp; omega
        have hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs := by
          dsimp only [betaWs]; exact List.take_of_length_le (by simp; omega)
        let outInit : BwenCertOutStruct :=
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
            out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩
        refine wp_bind_mem (P :=
            array64 (workPtr + 192#64) [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
              out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
            Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
              array64 workPtr hdr2 ⋆
              array64 (workPtr + 264#64) w2n0 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
              bytes certPtr cb ⋆ R)) ?_ fun hmPre => ?_
        · unfold Shield
          refine sep_cast
              (P := (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
                (array64 workPtr hdr2 ⋆ BwenCertOutMem (workPtr + 192#64) out0 ⋆
                  (array64 (workPtr + 264#64) w2n0 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
                  bytes certPtr cb ⋆ R)) ?_ (by
                unfold BwenCertOutMem BwenCertOutStruct.toWords; ac_rfl)
          rw [← work_split3n workPtr rest33 psP.n.toNat h3nLe, hSpC]
          refine sep_mono hToProb0 ?_
          rw [hpwsB, sep_emp]; dsimp only [hdr2]; framecalc
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin (fun (ok, ()) mEp =>
              CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp)
            · rename_i ok mEp hEp
              exact csc_check_epilogue_wp rfl hwwsL hw8 hwb60 hwwsGe33 hpwsB hcwsB hLayout
                hFromProb0 hcLenIf htailL (by omega) hEp hQ
            · rename_i mInit hmInit _J _hJ
              unfold Shield at hmInit
              refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
                (hValidate (workPtr + 64#64, ()) mInit _ X
                  ⟨fun h => absurd h hprobWorkNe, fun _ =>
                    ⟨psP, pbP, BwenCertOutMem (workPtr + 192#64) outInit ⋆ Rtail0 ⋆
                      array64 workPtr hdr2 ⋆ array64 (workPtr + 264#64) w2n0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                      bytes certPtr cb ⋆ R,
                      by unfold BwenCertOutMem BwenCertOutStruct.toWords
                         dsimp only [outInit, ivNInfBits, ivPInfBits, bwenErrOk]; framecalc,
                      fun _ _ _ => hBufLens, fun okV hokV => ?_⟩⟩)
              cases okV
              · have hmBad : (array64 (workPtr + 192#64) [ivNInfBits, ivPInfBits, ivPInfBits,
                    ivPInfBits, out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk] ⋆
                    Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
                      array64 workPtr hdr2 ⋆ array64 (workPtr + 264#64) w2n0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                      bytes certPtr cb ⋆ R)) mInit := by
                  unfold Shield; dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
                  exact sep_cast hmInit (by ac_rfl)
                clear hmInit
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
                      hw2n0L, hthTmp0L, ?_, fun h => nomatch h⟩
                    unfold BwenCertOutMem BwenCertOutStruct.toWords; unfold Shield at *
                    dsimp only [outInit, bwenErrBadProb, hdr2] at *; framecalc
              · obtain ⟨M, P, hVal⟩ := hokV rfl
                have hPn := hVal.hn; have hPp := hVal.hp
                have hmVal : (array64 (workPtr + 192#64) [ivNInfBits, ivPInfBits, ivPInfBits,
                    ivPInfBits, out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk] ⋆
                    Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
                      array64 workPtr hdr2 ⋆ array64 (workPtr + 264#64) w2n0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                      bytes certPtr cb ⋆ R)) mInit := by
                  unfold Shield; dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
                  exact sep_cast hmInit (by ac_rfl)
                clear hmInit
                sym =>
                  fsteps_nogrp
                  fstep; fsteps_nogrp
                  fjoin0_same
                  · fsteps
                    tactic =>
                      refine ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
                        hw2n0L, hthTmp0L, ?_, fun h => nomatch h⟩
                      unfold BwenCertOutMem BwenCertOutStruct.toWords; unfold Shield at *
                      dsimp only [outInit, bwenErrBadProb, hdr2] at *; framecalc
                  · fsteps_nogrp
                    ftactic =>
                      have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
                        (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                      sym =>
                        fsteps
                        ftactic =>
                          unfold Shield at hmVal
                          refine csc_check_no_theta_core_wp (tailWs := tailWs) (R := R)
                            (Rtail0 := Rtail0) (outInit := outInit) hPrimal hRescale hFinalize rfl
                            rfl rfl rfl rfl rfl hThetaTmpAddr hSpC rfl hbetaTk hbetaL hw2n0L
                            hthTmp0L hVal htolF htolNN (fun ok mEp hEp => by
                              apply (by assumption : ∀ xs m, _ → _)
                              sym => fsteps; tactic => exact hEp) ?_
                          rw [hSpC] at hmVal; unfold BwenCertOutMem BwenCertOutStruct.toWords
                          dsimp only [betaWs, outInit, hdr2] at hmVal ⊢
                          exact sep_cast hmVal (by ac_rfl)

private theorem csc_check_has_theta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "bwen_csc_validate_prob" bwenCscValidateProbSpec)
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec)
    {probPtr certPtr clen workPtr probPtrW outPtrW offW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws rest33 : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : offW = 264#64)
    (hcl : clen.toNat = cb.length)
    (_hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwwsGe33 : 33 ≤ wws.length) (hcwsL : cws.length = cb.length / 8)
    (hcwsB : bytes64 cws = cb) (hcb8 : cb.length % 8 = 0) (_hcwsGe2 : 2 ≤ cws.length)
    (hrest33L : rest33.length = wws.length - 33)
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (h3nLe : 3 * psP.n.toNat ≤ rest33.length)
    (hHasTheta : (cws.getD 1 0#64 &&& 1#64) ≠ 0#64)
    (hm1 : (bytes probPtr pb ⋆
        BwenCscProbMem (workPtr + 64#64) psP ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 192#64) out0 ⋆
        array64 (workPtr + 264#64) rest33 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (cscCheckPostWlenSub certPtr clen workPtr probPtrW outPtrW offW psP.n psP.p) m1 := by
  subst hPW hOW hW2
  have hn1 : 1 ≤ psP.n.toNat := hLayout.2.2.2.2.2.2.2.2.1
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.1
  have hp1 : 1 ≤ psP.p.toNat := hLayout.2.2.2.2.2.2.2.2.2.2.1
  have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.2.1
  unfold bwenMaxDim at hnM hpM
  have hThetaCertAddr :
      certPtr + 16#64 + psP.p * 8#64 = certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]; congr 1; grind
  let betaWs := (cws.drop 2).take psP.p.toNat
  let thCertWs := (cws.drop 2).drop psP.p.toNat
  let betaOptMem : Mem 64 → Prop :=
    if certPtr + 16#64 = 0#64 then array64 (certPtr + 16#64) betaWs else emp
  have hBetaOptEq :
      array64 (certPtr + 16#64) betaWs =
        ((if certPtr + 16#64 = 0#64 then emp
          else array64 (certPtr + 16#64) betaWs) ⋆ betaOptMem) := by
    dsimp only [betaOptMem]
    by_cases h0 : certPtr + 16#64 = 0#64 <;> simp [h0, sep_emp, emp_sep]
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn2_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
  have hBufLens := parsedCscProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest33.take (2 * psP.n.toNat)
  let thTmp0 := (rest33.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest33.drop (3 * psP.n.toNat)
  have htailL : tailWs.length = (wws.length - 33) - 3 * psP.n.toNat := by
    dsimp only [tailWs]; simp [hrest33L]
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := by dsimp only [w2n0]; simp; omega
  have hthTmp0L : thTmp0.length = psP.n.toNat := by dsimp only [thTmp0]; simp; omega
  unfold cscCheckPostWlenSub
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp
    · tactic =>
        refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
          (hdrWs := hdr2) (psP := psP) (out' := out0) (rest33' := rest33) rfl hrest33L ?_
        rw [hSpC]; dsimp only [hdr2]; framecalc
    · fstep; fsteps_nogrp
      ftactic =>
        have hclEq : clen = 16#64 + psP.p * 8#64 + psP.n * 8#64 := by assumption
        have hcLen : cws.length = 2 + psP.p.toNat + psP.n.toNat := by
          have h1 := congrArg BitVec.toNat hclEq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.add_mod_mod, Nat.mod_add_mod] at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hBne : ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hHasTheta
        have hcLenIf : cws.length = 2 + psP.p.toNat +
            (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) := by
          simp only [hBne, ↓reduceIte]; exact hcLen
        have hbetaL : betaWs.length = psP.p.toNat := by dsimp only [betaWs]; simp; omega
        have hthCertL : thCertWs.length = psP.n.toNat := by dsimp only [thCertWs]; simp; omega
        have hCertSplitBeta : bytes certPtr cb =
            (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
              array64 (certPtr + 16#64) betaWs ⋆
              array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs) := by
          rw [hSpC, array64_split_at (certPtr + 16#64) (cws.drop 2) psP.p.toNat (by simp; omega)]
          dsimp only [betaWs, thCertWs]; ac_rfl
        let outInit : BwenCertOutStruct :=
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
            out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩
        refine wp_bind_mem (P :=
            array64 (workPtr + 192#64) [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
              out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
            Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
              array64 workPtr hdr2 ⋆
              array64 (workPtr + 264#64) w2n0 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
              bytes certPtr cb ⋆ R)) ?_ fun hmPre => ?_
        · unfold Shield
          refine sep_cast
              (P := (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
                (array64 workPtr hdr2 ⋆ BwenCertOutMem (workPtr + 192#64) out0 ⋆
                  (array64 (workPtr + 264#64) w2n0 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
                  bytes certPtr cb ⋆ R)) ?_ (by
                unfold BwenCertOutMem BwenCertOutStruct.toWords; ac_rfl)
          rw [← work_split3n workPtr rest33 psP.n.toNat h3nLe, hSpC]
          refine sep_mono hToProb0 ?_
          rw [hpwsB, sep_emp]; dsimp only [hdr2]; framecalc
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin (fun (ok, ()) mEp =>
              CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp)
            · rename_i ok mEp hEp
              exact csc_check_epilogue_wp rfl hwwsL hw8 hwb60 hwwsGe33 hpwsB hcwsB hLayout
                hFromProb0 hcLenIf htailL (by omega) hEp hQ
            · rename_i mInit hmInit _J _hJ
              unfold Shield at hmInit
              refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
                (hValidate (workPtr + 64#64, ()) mInit _ X
                  ⟨fun h => absurd h hprobWorkNe, fun _ =>
                    ⟨psP, pbP, BwenCertOutMem (workPtr + 192#64) outInit ⋆ Rtail0 ⋆
                      array64 workPtr hdr2 ⋆ array64 (workPtr + 264#64) w2n0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                      bytes certPtr cb ⋆ R,
                      by unfold BwenCertOutMem BwenCertOutStruct.toWords
                         dsimp only [outInit, ivNInfBits, ivPInfBits, bwenErrOk]; framecalc,
                      fun _ _ _ => hBufLens, fun okV hokV => ?_⟩⟩)
              cases okV
              · have hmBad : (array64 (workPtr + 192#64) [ivNInfBits, ivPInfBits, ivPInfBits,
                    ivPInfBits, out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk] ⋆
                    Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
                      array64 workPtr hdr2 ⋆ array64 (workPtr + 264#64) w2n0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                      bytes certPtr cb ⋆ R)) mInit := by
                  unfold Shield; dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
                  exact sep_cast hmInit (by ac_rfl)
                clear hmInit
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
                      hw2n0L, hthTmp0L, ?_, fun h => nomatch h⟩
                    unfold BwenCertOutMem BwenCertOutStruct.toWords; unfold Shield at *
                    dsimp only [outInit, bwenErrBadProb, hdr2] at *; framecalc
              · obtain ⟨M, P, hVal⟩ := hokV rfl
                have hPn := hVal.hn; have hPp := hVal.hp
                have hmVal : (array64 (workPtr + 192#64) [ivNInfBits, ivPInfBits, ivPInfBits,
                    ivPInfBits, out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk] ⋆
                    Shield (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
                      array64 workPtr hdr2 ⋆ array64 (workPtr + 264#64) w2n0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
                      bytes certPtr cb ⋆ R)) mInit := by
                  unfold Shield; dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
                  exact sep_cast hmInit (by ac_rfl)
                clear hmInit
                sym =>
                  fsteps_nogrp
                  fstep; fsteps_nogrp
                  fjoin0_same
                  · fsteps
                    tactic =>
                      refine ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
                        hw2n0L, hthTmp0L, ?_, fun h => nomatch h⟩
                      unfold BwenCertOutMem BwenCertOutStruct.toWords; unfold Shield at *
                      dsimp only [outInit, bwenErrBadProb, hdr2] at *; framecalc
                  · fsteps_nogrp
                    ftactic =>
                      have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
                        (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                      sym =>
                        fsteps
                        ftactic =>
                          unfold Shield at hmVal
                          refine csc_check_has_theta_core_wp (tailWs := tailWs) (R := R)
                            (Rtail0 := Rtail0) (outInit := outInit) hPrimal hDual hFinalize rfl rfl
                            rfl rfl rfl rfl hThetaCertAddr hCertSplitBeta rfl hbetaL hthCertL
                            hw2n0L hthTmp0L hVal htolF htolNN (fun ok mEp hEp => by
                              apply (by assumption : ∀ xs m, _ → _)
                              sym => fsteps; tactic => exact hEp) ?_
                          rw [hCertSplitBeta] at hmVal
                          unfold BwenCertOutMem BwenCertOutStruct.toWords
                          dsimp only [outInit, hdr2] at hmVal ⊢
                          exact sep_cast hmVal (by ac_rfl)

private theorem csc_check_init_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (wws : List (BitVec 64)) (m0 : Mem 64),
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
        bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m0 →
      wp Γ Q X k m0) :
    wp Γ Q X (cscCheckInitSlice workPtr wlen k) mem := by
  unfold cscCheckInitSlice
  by_cases hw0 : workPtr = 0#64
  · subst hw0
    sym => fsteps; tactic => exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  by_cases hwLt64 : wlen.toNat < 64
  · sym => fsteps; tactic => exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64
  · have hw8 : wb.length % 8 = 0 := by have := mod8_of_or_and7 workPtr wlen hwAl; omega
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
      ftactic =>
        rw [hRw8] at *
        exact hK wws _ hwwsL hw8 hwwsGe8
          (by dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc)
  · sym => fsteps; tactic => exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)

private theorem csc_check_mid_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_csc_parse_prob_bytes" bwenCscParseProbBytesSpec)
    {probPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {wws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0) (hwwsGe8 : 8 ≤ wws.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
      0#64, 0#64, 0#64] ⋆
      bytes probPtr pb ⋆ bytes certPtr cb ⋆
      array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m0)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (pws cws rest33 : List (BitVec 64))
      (psP : BwenCscProbStruct) (pbP : CscProbBufs) (out0 : BwenCertOutStruct)
      (probPtrW outPtrW offW : BitVec 64) (m1 : Mem 64),
      probPtrW = workPtr + 64#64 → outPtrW = workPtr + 192#64 → offW = 264#64 →
      33 ≤ wws.length →
      cws.length = cb.length / 8 → bytes64 cws = cb → cb.length % 8 = 0 →
      2 ≤ cws.length → rest33.length = wws.length - 33 →
      bytes certPtr cb = (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)) →
      workPtr + 64#64 ≠ 0#64 → bytes64 pws = pb → ParsedCscProbLayout probPtr pws psP pbP →
      3 * psP.n.toNat ≤ rest33.length →
      (bytes probPtr pb ⋆
        BwenCscProbMem (workPtr + 64#64) psP ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 192#64) out0 ⋆
        array64 (workPtr + 264#64) rest33 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1 →
      wp Γ Q X (k probPtrW outPtrW offW psP.n psP.p) m1) :
    wp Γ Q X (cscCheckMidSlice probPtr plen certPtr clen workPtr wlen k) m0 := by
  have hRet0Hdr : Q (0#64, ()) m0 :=
    rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 rfl (sep_cast hm0 (by ac_rfl))
  unfold cscCheckMidSlice
  sym =>
    fsteps
    all_goals ftactic => try exact hRet0Hdr
    ftactic =>
      have hclGe16 : ¬(clen.toNat < 16) := by assumption
      have hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64 := by assumption
      have hwGe264 : ¬(wlen.toNat < 264) := by omega
      have hwwsGe33 : 33 ≤ wws.length := by omega
      have hcb8 : cb.length % 8 = 0 := by have := mod8_of_or_and7 certPtr clen hcAl; omega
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
      have hrest8Ge25 : 25 ≤ rest8.length := by dsimp only [rest8]; simp; omega
      let hdr1 : List (BitVec 64) :=
        [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
      let ps0 := bwenCscProbOfList (rest8.take 16)
      let out0 := bwenCertOutOfList ((rest8.drop 16).take 9)
      let rest33 := rest8.drop 25
      have hrest33L : rest33.length = wws.length - 33 := by
        dsimp only [rest33, rest8]; rw [List.length_drop, List.length_drop]; omega
      refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
        (hParse (probPtr, plen, workPtr + 64#64, ()) _ _ X
          ⟨pb, ps0, array64 workPtr hdr1 ⋆ BwenCertOutMem (workPtr + 192#64) out0 ⋆
            array64 (workPtr + 264#64) rest33 ⋆ bytes certPtr cb ⋆ R,
            by
              refine sep_cast (P := bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr hdr1 ⋆
                  (BwenCscProbMem (workPtr + 64#64) ps0 ⋆ BwenCertOutMem (workPtr + 192#64) out0 ⋆
                    array64 (workPtr + 264#64) rest33) ⋆ R) ?_ (by ac_rfl)
              rw [← work_split33 workPtr rest8 hrest8Ge25]
              dsimp only [hdr1, rest8]; exact sep_cast hm0 (by ac_rfl),
            hpl, hpb60, fun okP psP m1 hm1 hokP => ?_⟩)
      cases okP
      · have hm1F : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
            0#64, 0#64, 0#64] ⋆
            Shield (bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆
              BwenCertOutMem (workPtr + 192#64) out0 ⋆
              array64 (workPtr + 264#64) rest33 ⋆ bytes certPtr cb ⋆ R)) m1 := by
          unfold Shield; dsimp only [hdr1] at hm1; exact sep_cast hm1 (by ac_rfl)
        clear hm1
        sym =>
          fsteps
          tactic =>
            refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
              (hdrWs := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb,
                0#64, 0#64, 0#64]) (psP := psP) (out' := out0) (rest33' := rest33)
              rfl hrest33L ?_
            unfold Shield at *; dsimp only [bwenErrBadProb]; framecalc
      · obtain ⟨_, hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
        have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.1
        unfold bwenMaxDim at hnM
        let hdr2 : List (BitVec 64) :=
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
        have hm1T : (array64 (workPtr + 64#64) psP.toWords ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
              0#64, 0#64, 0#64] ⋆
            Shield (bytes probPtr pb ⋆ BwenCertOutMem (workPtr + 192#64) out0 ⋆
              array64 (workPtr + 264#64) rest33 ⋆
              array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
              array64 (certPtr + 16#64) (cws.drop 2) ⋆ R)) m1 := by
          rw [hSpC] at hm1; unfold BwenCscProbMem at hm1; unfold Shield; dsimp only [hdr1] at hm1
          exact sep_cast hm1 (by ac_rfl)
        unfold BwenCscProbStruct.toWords at hm1T
        clear hm1
        sym =>
          fsteps_nogrp
          fstep; fsteps_nogrp
          fstep; fsteps_nogrp
          · tactic =>
              refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
                (hdrWs := hdr2) (psP := psP) (out' := out0) (rest33' := rest33) rfl hrest33L ?_
              rw [hSpC]; unfold BwenCscProbMem BwenCscProbStruct.toWords; unfold Shield at *
              dsimp only [hdr2]; framecalc
          · ftactic =>
              have hwGe3n : 264 + 24 * psP.n.toNat ≤ wlen.toNat := by omega
              have h3nLe : 3 * psP.n.toNat ≤ rest33.length := by omega
              exact hK pws cws rest33 psP pbP out0 _ _ _ _
                rfl (by congr 1) rfl hwwsGe33 hcwsL hcwsB hcb8 hcwsGe2 hrest33L hSpC
                hprobWorkNe hpwsB hLayout h3nLe
                (by unfold BwenCscProbMem BwenCscProbStruct.toWords; unfold Shield at *; framecalc)

public theorem bwen_csc_check_bytes_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_csc_validate_prob" bwenCscValidateProbSpec)
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hRescale : Γ.Has "bwen_csc_rescale_dual" bwenCscRescaleDualSpec)
    (hParse : Γ.Has "bwen_csc_parse_prob_bytes" bwenCscParseProbBytesSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec) :
    ∀ xs m Q X, bwenCscCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_csc_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  refine func_wp_eq (cscCheckInitSlice_eq probPtr plen certPtr clen workPtr wlen) ?_
  refine csc_check_init_slice_wp hm hwl hwb60 hQ ?_
  intro wws m0 hwwsL hw8 hwwsGe8 hm0
  change wp Γ Q X (cscCheckMidSub probPtr plen certPtr clen workPtr wlen) m0
  rw [cscCheckMidSlice_eq probPtr plen certPtr clen workPtr wlen]
  refine csc_check_mid_slice_wp hParse hpl hcl hwl hpb60 hcb60 hwb60 hwwsL hw8 hwwsGe8 hm0 hQ ?_
  intro pws cws rest33 psP pbP out0 probPtrW outPtrW offW m1
    hPW hOW hW2 hwwsGe33 hcwsL hcwsB hcb8 hcwsGe2 hrest33L hSpC
    hprobWorkNe hpwsB hLayout h3nLe hm1
  by_cases hHasTheta : (cws.getD 1 0#64 &&& 1#64) = 0#64
  · exact csc_check_no_theta_wp hValidate hPrimal hRescale hFinalize
      hPW hOW hW2 hcl hcb60 hwb60 hwwsL hw8 hwwsGe33 hcwsL hcwsB hcb8 hcwsGe2
      hrest33L hSpC hprobWorkNe hpwsB hLayout h3nLe hHasTheta hm1 hQ
  · exact csc_check_has_theta_wp hValidate hPrimal hDual hFinalize
      hPW hOW hW2 hcl hcb60 hwb60 hwwsL hw8 hwwsGe33 hcwsL hcwsB hcb8 hcwsGe2
      hrest33L hSpC hprobWorkNe hpwsB hLayout h3nLe hHasTheta hm1 hQ

#assert_std3 bwen_csc_parse_prob_bytes_wp
#assert_std3 bwen_csc_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.ParseAndEntry
