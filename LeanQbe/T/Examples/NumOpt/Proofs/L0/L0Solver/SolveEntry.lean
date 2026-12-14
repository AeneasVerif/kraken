/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.SolveEntry`: Master Byte Entrypoint WP Proof (`<= std3`)

Verifies `bwen_l0_vsolv_solve_and_check_bytes` against `bwenL0VsolvSolveAndCheckBytesSpec`:
1. Bidirectional `work` slab framing (`l0_work_slab_split`) carving `hdr[8]`, `beta_best[p]`,
   `BwenProb`, `BwenL0VsolvState`, `work_2n[2*n]`, `beta_cand[p]`, `theta_cand[n]`, `r_cand[n]`,
   `cur_assign[stride]`, and `stack_buf[(p+2)*stride]` directly from `bytes workPtr wBs`.
2. Reuses `bwn1_probBuf_split` and `decodeProbWords_of_parsed_validated` for `BWN1` parsing.
3. Calls `bwen_l0_vsolv_dfs_core` and packages the returned `beta_best` into
   `BwenL0VsolvBytesWitness` whenever `rc = 1#64`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.SolveEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Byte/Word Framing & Work-Slab Split Helpers -/

private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

private theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hp : P m) (hk : ∀ m0, P m0 → wp Γ Q X e m0) : wp Γ Q X e m := hk m hp

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length < 2 ^ 64) :
    bytes a bs = (bytes a (bs.take k) ⋆ bytes (a + BitVec.ofNat 64 k) (bs.drop k)) := by
  have h1 := eq_append_At a (bs.take k) (bs.drop k) (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1
  exact h1

private theorem bytes_bytes64_eq_array64 (a : BitVec 64) (ws : List (BitVec 64))
    (hfit : 8 * ws.length ≤ 2 ^ 64 := by omega) :
    bytes a (bytes64 ws) = array64 a ws :=
  (array64_eq_bytes a ws hfit).symm

private theorem bytes64_take_eq : ∀ (ws : List (BitVec 64)) (k : Nat),
    bytes64 (ws.take k) = (bytes64 ws).take (8 * k)
  | [], _ => by simp [bytes64]
  | _, 0 => by simp [bytes64]
  | w :: tl, k + 1 => by
    change Int.toBytes 8 w.toInt ++ bytes64 (tl.take k) =
      (Int.toBytes 8 w.toInt ++ bytes64 tl).take (8 * (k + 1))
    have h8 : (Int.toBytes 8 w.toInt).length = 8 := by simp [Int.toBytes]
    rw [List.take_append, h8, show 8 * (k + 1) - 8 = 8 * k by omega,
      List.take_of_length_le (l := Int.toBytes 8 w.toInt) (by omega), bytes64_take_eq tl k]

private theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8)
    (h64 : bs.length ≤ 2 ^ 64 := by omega) :
    bytes a bs = array (t := i8) a (bs.map fun b => BitVec.ofNat 8 b.toNat) := by
  induction bs generalizing a with
  | nil => rw [List.map_nil, bytes_nil, array_nil]
  | cons b tl ih =>
    rw [List.map_cons, array_i8_cons, ← ih (a + 1) (by simp at h64; omega)]
    have h1 : bytes a (b :: tl) = (bytes a [b] ⋆ bytes (a + 1) tl) :=
      eq_append_At a [b] tl (by simp at h64 ⊢; omega)
    rw [h1]; congr 1
    have h2 : Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt = [b] := by
      cases b with | ofBitVec bv =>
      simp only [Int.toBytes, List.cons.injEq, and_true]
      apply congrArg UInt8.ofBitVec; apply BitVec.eq_of_toNat_eq
      have hbv : bv.toNat < 256 := bv.isLt
      have hti : (bv.toInt.take 8).toNat = bv.toNat := by
        simp only [Int.take, BitVec.toInt_eq_toNat_cond]; split <;> omega
      simp [hti]
    unfold bytes; exact congrArg (fun l => Eq (l.At a)) h2.symm

private theorem bytes_of_array_i8 (a : BitVec 64) (xs : List (BitVec 8))
    (h64 : xs.length ≤ 2 ^ 64 := by omega) :
    array (t := i8) a xs = bytes a (xs.map fun b => UInt8.ofNat b.toNat) := by
  rw [bytes_eq_array_i8 a _ (by simp; omega)]; congr 1
  rw [List.map_map]; symm
  refine List.map_id'' (fun b => ?_) xs
  apply BitVec.eq_of_toNat_eq; simp

private theorem bytes_to_array64_of_mod8 {a : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64 := by omega) :
    ∃ ws : List (BitVec 64), ws.length = bs.length / 8 ∧ bytes64 ws = bs ∧
      bytes a bs = array64 a ws := by
  obtain ⟨ws, hlen, hws⟩ := GrindCheckers.Common.exists_words64 (bs.length / 8) bs (by omega)
  exact ⟨ws, hlen, hws, by rw [← hws, bytes_bytes64_eq_array64 a ws (by omega)]⟩

private theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

private theorem bytes64_drop_hdr_take_beta {p : Nat} (hdrWs betaWs : List (BitVec 64))
    (tailBs : List UInt8) (hhdr : hdrWs.length = 8) (hp : betaWs.length = p) :
    ((bytes64 hdrWs ++ bytes64 betaWs ++ tailBs).drop bwenOutHdrBytes).take (8 * p) =
      bytes64 betaWs := by
  have h1 : (bytes64 hdrWs).length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdr]; rfl
  have h2 : (bytes64 betaWs).length = 8 * p := by
    rw [bytes64_length_eq, hp]
  rw [List.append_assoc, ← h1, List.drop_left, ← h2, List.take_left]

private theorem bwenL0VsolvWorkBytes_ge_168 {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0VsolvMaxP) :
    168 ≤ bwenL0VsolvWorkBytes n p := by
  unfold bwenL0VsolvWorkBytes bwenAlign8 bwenOutHdrBytes
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > l0VsolvMaxP) = false := by
    simp [show n ≠ 0 by omega, show p ≠ 0 by omega,
      show ¬(n > bwenMaxDim) by omega, show ¬(p > l0VsolvMaxP) by omega]
  rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem hdr_init_word6_zero {wBs' : List UInt8} {ows hdr : List (BitVec 64)}
    (h6 : hdr.getD 6 0#64 = 0#64)
    (htake : wBs'.take bwenOutHdrBytes = bytes64 hdr)
    (hows : bytes64 ows = wBs'.take bwenOutHdrBytes) :
    ows.getD 6 0#64 = 0#64 := by
  have heq : ows = hdr := Solver.SolveEntry.bytes64_inj (hows.trans htake)
  rw [heq]; exact h6

private theorem bwenL0VsolvRelaxedCompletePre_unpack {pBs cBs : List UInt8} {wLen : Nat}
    (h : BwenL0VsolvRelaxedCompletePre pBs cBs wLen) :
    ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0),
      bytes64 pws = pBs ∧ bytes64 cws = cBs ∧ decodeProbWords pws = some P ∧
      cws.length = 3 + P.p ∧
      f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      bwenL0VsolvWorkBytes P.n P.p ≤ wLen ∧ wLen % 8 = 0 ∧
      2 ^ (P.p + 1) - 1 ≤ l0VsolvEffMaxNodes (cws.getD 1 0#64) ∧
      L0LeafAnyCompletePre P lam0 hl0 (f64ValRat (cws.getD 0 0#64))
        (l0VsolvEffLeafIters (cws.getD 2 0#64)) := by
  rcases h with hPos | hBox | hRsc
  · rcases hPos with ⟨pws, cws, P, lam0, loVal, hiVal, hlo, hhi, hcurv, R, M_lam0,
      hpws, hcws, hdec, hl0, hReg, hcLen, htF, htNN, hlam, hwLe, hw8, hBud, hFl, hIt⟩
    exact ⟨pws, cws, P, lam0, hl0, hpws, hcws, hdec, hcLen, htF, htNN, hlam, hwLe, hw8, hBud,
      Or.inl ⟨loVal, hiVal, hlo, hhi, hcurv, R, M_lam0, hReg, hFl, hIt⟩⟩
  · rcases hBox with ⟨pws, cws, P, lam0, hl0, hpws, hcws, hdec, hcLen, htF, htNN, hlam,
      hwLe, hw8, hBud, hPre⟩
    exact ⟨pws, cws, P, lam0, hl0, hpws, hcws, hdec, hcLen, htF, htNN, hlam, hwLe, hw8, hBud,
      Or.inr (Or.inl hPre)⟩
  · rcases hRsc with ⟨pws, cws, P, lam0, hl0, hpws, hcws, hdec, hcLen, htF, htNN, hlam,
      hwLe, hw8, hBud, hPre⟩
    exact ⟨pws, cws, P, lam0, hl0, hpws, hcws, hdec, hcLen, htF, htNN, hlam, hwLe, hw8, hBud,
      Or.inr (Or.inr hPre)⟩

private def AlignCompletePre (probPtr plen cfgPtr clen workPtr wlen : BitVec 64)
    (pBs cBs : List UInt8) (wLen : Nat) : Prop :=
  probPtr ≠ 0#64 ∧ cfgPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧
  ((probPtr ||| plen) &&& 7#64) = 0#64 ∧
  ((cfgPtr ||| clen) &&& 7#64) = 0#64 ∧
  ((workPtr ||| wlen) &&& 7#64) = 0#64 ∧
  BwenL0VsolvRelaxedCompletePre pBs cBs wLen

private theorem bwenL0VsolvCompletePre_dims {pBs cBs : List UInt8} {wLen : Nat}
    (h : BwenL0VsolvRelaxedCompletePre pBs cBs wLen) :
    ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb),
      bytes64 pws = pBs ∧ bytes64 cws = cBs ∧ decodeProbWords pws = some P ∧
      1 ≤ P.n ∧ P.n ≤ bwenMaxDim ∧ 1 ≤ P.p ∧ P.p ≤ l0VsolvMaxP ∧
      (pws.getD 2 0#64).toNat = P.n ∧ (pws.getD 3 0#64).toNat = P.p ∧
      cws.length = 3 + P.p ∧ cBs.length = 24 + P.p * 8 ∧
      168 ≤ bwenL0VsolvWorkBytes P.n P.p ∧ bwenL0VsolvWorkBytes P.n P.p ≤ wLen := by
  obtain ⟨pws, cws, P, _, hL0, hpws, hcws, hdec, hcLen, _, _, _, hwLe, _, _, _⟩ :=
    bwenL0VsolvRelaxedCompletePre_unpack h
  have hd := Solver.SolveEntry.decodeProbWords_some_dims hdec
  have hcBsL : cBs.length = 24 + P.p * 8 := by
    rw [← hcws, bytes64_length_eq, hcLen]; omega
  exact ⟨pws, cws, P, hpws, hcws, hdec, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hL0.2.2.1, hd.2.1, hd.2.2.1, hcLen, hcBsL,
    bwenL0VsolvWorkBytes_ge_168 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hL0.2.2.1, hwLe⟩

/-- Carves the full `bwen_l0_vsolv_solve_and_check_bytes` work slab into header, `beta_best`,
`BwenProb`, `BwenL0VsolvState`, `work_2n`, `beta_cand`, `theta_cand`, `r_cand`, `cur_assign`,
`stack_buf`, and tail — and rejoins any updated contents back into `bytes workPtr wBs'`! -/
private theorem l0_work_slab_split {workPtr : BitVec 64} {wBs : List UInt8} {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0VsolvMaxP)
    (hwLe : bwenL0VsolvWorkBytes n p ≤ wBs.length) (hw60 : wBs.length < 2 ^ 60)
    (hwMod : wBs.length % 8 = 0) :
    let stride := bwenAlign8 p
    let oBeta := bwenOutHdrBytes
    let oProb := oBeta + p * 8
    let oSt := oProb + bwenAlign8 104
    let oW2n := oSt + bwenAlign8 160
    let oBCand := oW2n + 2 * n * 8
    let oTCand := oBCand + p * 8
    let oRCand := oTCand + n * 8
    let oCur := oRCand + n * 8
    let oStk := oCur + stride
    let oEnd := oStk + (p + 2) * stride
    ∃ (hdrWs betaWs probWs stWs w2nWs bcWs tcWs rcWs : List (BitVec 64))
      (curBs stkBs : List (BitVec 8)) (tailBs : List UInt8),
      hdrWs.length = 8 ∧ betaWs.length = p ∧ probWs.length = 13 ∧ stWs.length = 20 ∧
      w2nWs.length = 2 * n ∧ bcWs.length = p ∧ tcWs.length = n ∧ rcWs.length = n ∧
      curBs.length = stride ∧ stkBs.length = (p + 2) * stride ∧
      tailBs.length = wBs.length - oEnd ∧
      (bytes workPtr wBs =
        (array64 workPtr hdrWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oBeta) betaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oProb) probWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) stWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2nWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bcWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tcWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rcWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curBs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkBs ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs)) ∧
      (∀ (hdr' beta' prob' st' w2n' bc' tc' rc' : List (BitVec 64))
         (cur' stk' : List (BitVec 8)),
        hdr'.length = 8 → beta'.length = p → prob'.length = 13 → st'.length = 20 →
        w2n'.length = 2 * n → bc'.length = p → tc'.length = n → rc'.length = n →
        cur'.length = stride → stk'.length = (p + 2) * stride →
        ∃ wBs' : List UInt8,
          wBs'.length = wBs.length ∧
          wBs'.take bwenOutHdrBytes = bytes64 hdr' ∧
          (wBs'.drop bwenOutHdrBytes).take (8 * p) = bytes64 beta' ∧
          bytes workPtr wBs' =
            (array64 workPtr hdr' ⋆
              array64 (workPtr + BitVec.ofNat 64 oBeta) beta' ⋆
              array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
              array64 (workPtr + BitVec.ofNat 64 oSt) st' ⋆
              array64 (workPtr + BitVec.ofNat 64 oW2n) w2n' ⋆
              array64 (workPtr + BitVec.ofNat 64 oBCand) bc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oTCand) tc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oRCand) rc' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oCur) cur' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stk' ⋆
              bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs)) := by
  intro stride oBeta oProb oSt oW2n oBCand oTCand oRCand oCur oStk oEnd
  have hNeedEq : bwenL0VsolvWorkBytes n p = oEnd :=
    bwenL0VsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM
  have hEndLe : oEnd ≤ wBs.length := by omega
  have h104 : bwenAlign8 104 = 104 := rfl
  have h160 : bwenAlign8 160 = 160 := rfl
  have h64 : bwenOutHdrBytes = 64 := rfl
  -- Convert full `wBs` into `wWs : List (BitVec 64)` first, then slice cleanly!
  obtain ⟨wWs, hwWsL, hwBytes, hWarr⟩ := bytes_to_array64_of_mod8 (a := workPtr) hwMod
  have hCurDiv : stride % 8 = 0 := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStkDiv : ((p + 2) * stride) % 8 = 0 := by
    rw [Nat.mul_mod, hCurDiv]; simp
  let n0 := 8
  let n1 := p
  let n2 := 13
  let n3 := 20
  let n4 := 2 * n
  let n5 := p
  let n6 := n
  let n7 := n
  let hdrWs := wWs.take n0
  let r1 := wWs.drop n0
  let betaWs := r1.take n1
  let r2 := r1.drop n1
  let probWs := r2.take n2
  let r3 := r2.drop n2
  let stWs := r3.take n3
  let r4 := r3.drop n3
  let w2nWs := r4.take n4
  let r5 := r4.drop n4
  let bcWs := r5.take n5
  let r6 := r5.drop n5
  let tcWs := r6.take n6
  let r7 := r6.drop n6
  let rcWs := r7.take n7
  let r8 := r7.drop n7
  let curBytes := (wBs.drop oCur).take stride
  let stkBytes := (wBs.drop oStk).take ((p + 2) * stride)
  let tailBs := wBs.drop oEnd
  have hcurB_len : curBytes.length = stride := by
    simp [curBytes]; omega
  have hstkB_len : stkBytes.length = (p + 2) * stride := by
    simp [stkBytes]; omega
  have htailB_len : tailBs.length = wBs.length - oEnd := by
    simp [tailBs]
  let curBs := curBytes.map fun b => BitVec.ofNat 8 b.toNat
  let stkBs := stkBytes.map fun b => BitVec.ofNat 8 b.toNat
  have hwordsLe : oCur / 8 ≤ wWs.length := by omega
  have hoCur8 : 8 * (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) = oCur := by
    dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, oCur, oRCand, oTCand, oBCand, oW2n, oSt, oProb,
      oBeta, bwenOutHdrBytes]; omega
  -- Helper: split `wBs` at `oCur`, `oStk`, `oEnd`
  have hSplitBytes : bytes workPtr wBs =
      (bytes workPtr (wBs.take oCur) ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curBs ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkBs ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs) := by
    rw [bytes_split_at workPtr wBs oCur (by omega) (by omega),
      bytes_split_at (workPtr + BitVec.ofNat 64 oCur) (wBs.drop oCur) stride
        (by simp; omega) (by simp; omega),
      bytes_split_at (workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride)
        ((wBs.drop oCur).drop stride) ((p + 2) * stride)
        (by simp; omega) (by simp; omega)]
    simp only [List.drop_drop]
    have hA1 : workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride =
        workPtr + BitVec.ofNat 64 oStk := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hA2 : workPtr + BitVec.ofNat 64 oStk + BitVec.ofNat 64 ((p + 2) * stride) =
        workPtr + BitVec.ofNat 64 oEnd := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hA1, hA2]
    dsimp only [curBs, stkBs]
    rw [← bytes_eq_array_i8 _ curBytes (by omega), ← bytes_eq_array_i8 _ stkBytes (by omega)]
    dsimp only [curBytes, stkBytes, tailBs, oStk, oEnd]
    ac_rfl
  have hTakeCur : bytes workPtr (wBs.take oCur) =
      array64 workPtr (wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)) := by
    rw [← bytes_bytes64_eq_array64 workPtr _ (by simp; omega)]; congr 1
    have h1 := bytes64_take_eq wWs (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)
    rw [hwBytes, hoCur8] at h1; exact h1.symm
  -- Split the `8`-segment prefix `array64` cleanly:
  have hPrefixSplit : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : List (BitVec 64)),
      a0.length = 8 → a1.length = p → a2.length = 13 → a3.length = 20 →
      a4.length = 2 * n → a5.length = p → a6.length = n → a7.length = n →
      array64 workPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7) =
        (array64 workPtr a0 ⋆
          array64 (workPtr + BitVec.ofNat 64 oBeta) a1 ⋆
          array64 (workPtr + BitVec.ofNat 64 oProb) a2 ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) a3 ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) a4 ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) a5 ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) a6 ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) a7) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
    repeat rw [array64_append]
    simp only [List.length_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    have hEq1 : 8 * 8 = oBeta := rfl
    have hEq2 : 8 * (8 + p) = oProb := by dsimp only [oProb, oBeta, bwenOutHdrBytes]; omega
    have hEq3 : 8 * (8 + p + 13) = oSt := by
      dsimp only [oSt, oProb, oBeta, bwenOutHdrBytes]; omega
    have hEq4 : 8 * (8 + p + 13 + 20) = oW2n := by
      dsimp only [oW2n, oSt, oProb, oBeta, bwenOutHdrBytes]; omega
    have hEq5 : 8 * (8 + p + 13 + 20 + 2 * n) = oBCand := by
      dsimp only [oBCand, oW2n, oSt, oProb, oBeta, bwenOutHdrBytes]; omega
    have hEq6 : 8 * (8 + p + 13 + 20 + 2 * n + p) = oTCand := by
      dsimp only [oTCand, oBCand, oW2n, oSt, oProb, oBeta, bwenOutHdrBytes]; omega
    have hEq7 : 8 * (8 + p + 13 + 20 + 2 * n + p + n) = oRCand := by
      dsimp only [oRCand, oTCand, oBCand, oW2n, oSt, oProb, oBeta, bwenOutHdrBytes]; omega
    rw [hEq1, hEq2, hEq3, hEq4, hEq5, hEq6, hEq7]
  have hJoinPrefix : hdrWs ++ betaWs ++ probWs ++ stWs ++ w2nWs ++ bcWs ++ tcWs ++ rcWs =
      wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) := by
    dsimp only [hdrWs, betaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs, r1, r2, r3, r4, r5, r6, r7]
    have hstep : ∀ (xs : List (BitVec 64)) (a b : Nat),
        xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
      intro xs a b
      rw [← List.take_append_drop a (xs.take (a + b)), List.take_take,
        Nat.min_eq_left (Nat.le_add_right a b), List.drop_take]
      simp
    simp only [List.drop_drop]
    repeat rw [hstep]
  refine ⟨hdrWs, betaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs, curBs, stkBs, tailBs,
    by simp [hdrWs, n0]; omega, by simp [betaWs, r1, n1]; omega,
    by simp [probWs, r2, r1, n2]; omega, by simp [stWs, r3, r2, r1, n3]; omega,
    by simp [w2nWs, r4, r3, r2, r1, n4]; omega, by simp [bcWs, r5, r4, r3, r2, r1, n5]; omega,
    by simp [tcWs, r6, r5, r4, r3, r2, r1, n6]; omega,
    by simp [rcWs, r7, r6, r5, r4, r3, r2, r1, n7]; omega,
    by simp [curBs, hcurB_len], by simp [stkBs, hstkB_len], htailB_len, ?_, ?_⟩
  · rw [hSplitBytes, hTakeCur, ← hJoinPrefix,
      hPrefixSplit hdrWs betaWs probWs stWs w2nWs bcWs tcWs rcWs
        (by simp [hdrWs, n0]; omega) (by simp [betaWs, r1, n1]; omega)
        (by simp [probWs, r2, r1, n2]; omega) (by simp [stWs, r3, r2, r1, n3]; omega)
        (by simp [w2nWs, r4, r3, r2, r1, n4]; omega) (by simp [bcWs, r5, r4, r3, r2, r1, n5]; omega)
        (by simp [tcWs, r6, r5, r4, r3, r2, r1, n6]; omega)
        (by simp [rcWs, r7, r6, r5, r4, r3, r2, r1, n7]; omega)]
  · intro hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk'
      hh' hb' hp' hst' hw2' hbc' htc' hrc' hcur' hstk'
    let prefWs := hdr' ++ beta' ++ prob' ++ st' ++ w2n' ++ bc' ++ tc' ++ rc'
    let curB' := cur'.map fun b => UInt8.ofNat b.toNat
    let stkB' := stk'.map fun b => UInt8.ofNat b.toNat
    let wBs' := bytes64 prefWs ++ curB' ++ stkB' ++ tailBs
    have hprefL : (bytes64 prefWs).length = oCur := by
      rw [bytes64_length_eq]; dsimp only [prefWs]
      simp only [List.length_append, hh', hb', hp', hst', hw2', hbc', htc', hrc']
      omega
    have hcurBL : curB'.length = stride := by simp [curB', hcur']
    have hstkBL : stkB'.length = (p + 2) * stride := by simp [stkB', hstk']
    have hlen' : wBs'.length = wBs.length := by
      dsimp only [wBs']; simp only [List.length_append, hprefL, hcurBL, hstkBL, htailB_len]
      omega
    refine ⟨wBs', hlen', ?_, ?_, ?_⟩
    · dsimp only [wBs', prefWs]
      simp only [bytes64_append, List.append_assoc]
      have h1 : (bytes64 hdr').length = bwenOutHdrBytes := by rw [bytes64_length_eq, hh']; rfl
      rw [← h1, List.take_left]
    · dsimp only [wBs', prefWs]
      simp only [bytes64_append, List.append_assoc]
      have h1 : (bytes64 hdr').length = bwenOutHdrBytes := by rw [bytes64_length_eq, hh']; rfl
      have h2 : (bytes64 beta').length = 8 * p := by rw [bytes64_length_eq, hb']
      rw [← h1, List.drop_left, ← h2, List.take_left]
    · dsimp only [wBs']
      have hA1 : workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride =
          workPtr + BitVec.ofNat 64 oStk := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hA2 : workPtr + BitVec.ofNat 64 oStk + BitVec.ofNat 64 ((p + 2) * stride) =
          workPtr + BitVec.ofNat 64 oEnd := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [bytes_split_at workPtr _ oCur (by simp [hprefL, hcurBL, hstkBL, htailB_len])
            (by simp [hprefL, hcurBL, hstkBL, htailB_len]; omega)]
      have hTake1 : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).take oCur = bytes64 prefWs := by
        simp only [List.append_assoc]; rw [← hprefL, List.take_left]
      have hDrop1 : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).drop oCur =
          curB' ++ stkB' ++ tailBs := by
        simp only [List.append_assoc]; rw [← hprefL, List.drop_left]
      rw [hTake1, hDrop1,
        bytes_split_at (workPtr + BitVec.ofNat 64 oCur) _ stride
          (by simp [hcurBL, hstkBL, htailB_len]) (by simp [hcurBL, hstkBL, htailB_len]; omega)]
      have hTake2 : (curB' ++ stkB' ++ tailBs).take stride = curB' := by
        simp only [List.append_assoc]; rw [← hcurBL, List.take_left]
      have hDrop2 : (curB' ++ stkB' ++ tailBs).drop stride = stkB' ++ tailBs := by
        simp only [List.append_assoc]; rw [← hcurBL, List.drop_left]
      rw [hTake2, hDrop2, hA1,
        bytes_split_at (workPtr + BitVec.ofNat 64 oStk) _ ((p + 2) * stride)
          (by simp [hstkBL, htailB_len]) (by simp [hstkBL, htailB_len]; omega)]
      have hTake3 : (stkB' ++ tailBs).take ((p + 2) * stride) = stkB' := by
        rw [← hstkBL, List.take_left]
      have hDrop3 : (stkB' ++ tailBs).drop ((p + 2) * stride) = tailBs := by
        rw [← hstkBL, List.drop_left]
      rw [hTake3, hDrop3, hA2,
        bytes_bytes64_eq_array64 workPtr prefWs (by rw [← bytes64_length_eq]; omega),
        hPrefixSplit hdr' beta' prob' st' w2n' bc' tc' rc' hh' hb' hp' hst' hw2' hbc' htc' hrc',
        ← bytes_of_array_i8 _ cur' (by omega), ← bytes_of_array_i8 _ stk' (by omega)]
      ac_rfl

private theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

private def bwenProbStruct_ofWords (ws : List (BitVec 64)) : BwenProbStruct :=
  { n := ws.getD 0 0#64, p := ws.getD 1 0#64, nGroups := ws.getD 2 0#64,
    pX := ws.getD 3 0#64, pY := ws.getD 4 0#64, pLamPos := ws.getD 5 0#64,
    pLamNeg := ws.getD 6 0#64, pRho := ws.getD 7 0#64, pLo := ws.getD 8 0#64,
    pHi := ws.getD 9 0#64, pGroupPtr := ws.getD 10 0#64,
    pGroupKind := ws.getD 11 0#64, pGroupW := ws.getD 12 0#64 }

private theorem bwenProbStruct_ofWords_toWords (ws : List (BitVec 64)) (h : ws.length = 13) :
    (bwenProbStruct_ofWords ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  rfl

private theorem unifiedProb_eq_of_fields {P' P : UnifiedProb}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (hy : ∀ i, P'.y i = P.y ⟨i.val, by omega⟩)
    (hc : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
          P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
          P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
          P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
          P'.hi j = P.hi ⟨j.val, by omega⟩)
    (hgp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hgk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
          P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) :
    P' = P := by
  cases P'; cases P; simp only at hn hp hng; subst hn hp hng
  congr 1
  · funext i j; exact hX i j
  · funext i; exact hy i
  · funext j; exact (hc j).1
  · funext j; exact (hc j).2.1
  · funext j; exact (hc j).2.2.1
  · funext j; exact (hc j).2.2.2.1
  · funext j; exact (hc j).2.2.2.2
  · funext k; exact hgp k
  · funext g; exact (hgk g).1
  · funext g; exact (hgk g).2

private theorem parsedProbLayout_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz
  unfold bwenWireHdrBytes at hsz
  have h1 : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
    split at hsz <;> omega
  refine ⟨by rw [hxW]; simp; omega, by rw [hyW]; simp; omega, by rw [hlpW]; simp; omega,
    by rw [hlnW]; simp; omega, by rw [hrhoW]; simp; omega, by rw [hloW]; simp; omega,
    by rw [hhiW]; simp; omega, fun hgp _ => ?_⟩
  rcases hgPos hgp with ⟨_, _, _, hgP, hgK, hgW⟩
  simp only [hgp, ↓reduceIte] at hsz
  have ha1 : (ps.nGroups.toNat + 1) * 4 ≤ bwenAlign8 ((ps.nGroups.toNat + 1) * 4) := by
    unfold bwenAlign8; omega
  have ha2 : ps.nGroups.toNat * 4 ≤ bwenAlign8 (ps.nGroups.toNat * 4) := by
    unfold bwenAlign8; omega
  have hm1 : bwenAlign8 ((ps.nGroups.toNat + 1) * 4) % 8 = 0 := by unfold bwenAlign8; omega
  have hm2 : bwenAlign8 (ps.nGroups.toNat * 4) % 8 = 0 := by unfold bwenAlign8; omega
  have hle1 : bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 ≤
      pws.length - (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat) := by omega
  have hle2 : bwenAlign8 (ps.nGroups.toNat * 4) / 8 ≤
      pws.length - (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat +
        bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) := by omega
  refine ⟨by rw [hgP]; simp [unpackU64ToU32_length]; omega,
    by rw [hgK]; simp [unpackU64ToU32_length]; omega,
    by rw [hgW]; simp; omega⟩

/-! ## 2. Structural Sub-AST (`l0PostSlabSub`) & Post-Slab WP (`l0_post_slab_wp`) -/

private c0_subexpr! l0PostSlabSub from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 4, jnzF,
   to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_l0_vsolv_work_bytes", callSkip 1, to_jnz 3, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! l0Parse2Sub from l0PostSlabSub at
  [to_group 1]

private c0_subexpr! l0PostValSub from l0PostSlabSub at
  [to_group 1, entry, to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_validate_prob", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! l0EpilogueSub from l0PostValSub at
  [to_call "bwen_l0_vsolv_dfs_core", callSkip 1]

set_option maxHeartbeats 400000 in
private theorem l0_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr stPtr hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64} {okD : Bool}
    {stF : BwenL0VsolvStateStruct} {Rfin : Mem 64 → Prop} {mF : Mem 64}
    (hmF : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) mF)
    (hQ : ∀ (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, stF.bestPHi, stF.maxGapHi,
         stF.cert.errCode, stF.nodesExplored, hw6, hw7]
      (array64 workPtr hdrOut ⋆ BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) m' →
      Q (rc, ()) m') :
    wp Γ Q X (l0EpilogueSub workPtr stPtr okD) mF := by
  unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords at hmF
  simp only [List.cons_append, List.nil_append] at hmF
  unfold l0EpilogueSub
  cases okD <;> (
    sym =>
      fsteps
      tactic =>
        unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords
        simp only [List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true]
        framecalc)

set_option maxHeartbeats 400000 in
private theorem l0_post_val_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr w2nPtr
      bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11 sw12 sw13
      sw14 sw15 sw16 sw17 sw18 sw19 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaW w2nW bcW tcW rcW : List (BitVec 64)} {curB stkB : List (BitVec 8)}
    {Rrest : Mem 64 → Prop} {m2 : Mem 64}
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0ValidProb P lam0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hbL : betaW.length = P.p) (hw2L : w2nW.length = 2 * P.n)
    (hbcL : bcW.length = P.p) (htcL : tcW.length = P.n) (hrcL : rcW.length = P.n)
    (hcurL : curB.length = bwenAlign8 P.p) (hstkL : stkB.length = (P.p + 2) * bwenAlign8 P.p)
    (hm2 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13,
        sw14, sw15, sw16, sw17, sw18, sw19] ⋆
      array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
      array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      OpaqueFrame Rrest) m2)
    (hQ : ∀ (okD : Bool) (stF : BwenL0VsolvStateStruct) (sbF : L0VsolvBufs) (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, stF.bestPHi, stF.maxGapHi,
         stF.cert.errCode, stF.nodesExplored, hw6, hw7]
      L0VsolvBufsWf P.n P.p sbF →
      stF.pBetaBest = betaBestPtr ∧ stF.pBetaCand = bCandPtr ∧ stF.pThetaCand = tCandPtr ∧
      stF.pRCand = rCandPtr ∧ stF.pWork2n = w2nPtr ∧ stF.pCurAssign = curAssignPtr ∧
      stF.pStackBuf = stackBufPtr →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrOut ⋆ BwenL0VsolvStateMem stPtr stF ⋆
        array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
        array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
        array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
        array (t := i8) stackBufPtr sbF.stackBs ⋆ OpaqueFrame Rrest) m' →
      (okD = true →
        f64IsFinite stF.bestPHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sbF.betaBestWs.getD j.val 0#64) = true) ∧
        let β_best : RVec P.p := fun j => f64ValRat (sbF.betaBestWs.getD j.val 0#64)
        P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat stF.bestPHi ∧
        ∀ β : RVec P.p, P.BoxFeas β →
          unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
      (∀ (hl0 : L0ValidProb P lam0),
        2 ^ (P.p + 1) - 1 ≤ maxNodes.toNat →
        L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) (l0VsolvEffLeafIters flags) →
        okD = true) →
      Q (rc, ()) m') :
    wp Γ Q X (l0PostValSub workPtr tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr
      w2nPtr bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr) m2 := by
  let stInit : BwenL0VsolvStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := 0#64, tmp_hi := 0#64, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pBetaBest := betaBestPtr, pBetaCand := bCandPtr, pThetaCand := tCandPtr,
      pRCand := rCandPtr, pWork2n := w2nPtr, pCurAssign := curAssignPtr,
      pStackBuf := stackBufPtr, bestPHi := ivPInfBits, minDLo := ivNInfBits,
      maxGapHi := ivPInfBits, nodesExplored := 0#64 }
  let sbInit : L0VsolvBufs :=
    { betaBestWs := betaW, betaCandWs := bcW, thetaCandWs := tcW, rCandWs := rcW,
      w2nWs := w2nW, curAssignBs := curB, stackBs := stkB }
  let Rst : Mem 64 → Prop :=
    ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
      array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆ OpaqueFrame Rrest
  have hm2St : (array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12,
      sw13, sw14, sw15, sw16, sw17, sw18, sw19] ⋆ OpaqueFrame Rst) m2 := by
    unfold OpaqueFrame; dsimp only [Rst]; exact sep_cast hm2 (by ac_rfl)
  clear hm2
  unfold l0PostValSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ())) rfl
        (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ()) _ _ X
          ⟨ps2, pb2, P, lam0, lam0Ws, stInit, sbInit,
            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rrest,
            by suffices h1 : (BwenL0VsolvStateMem stPtr stInit ⋆ OpaqueFrame Rst) _ by
                 unfold OpaqueFrame at h1; dsimp only [Rst] at h1
                 unfold L0VsolvStateMem; dsimp only [stInit, sbInit]
                 exact sep_cast h1 (by ac_rfl)
               unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords
               simp only [List.cons_append, List.nil_append]
               dsimp only [stInit, ivNInfBits, ivPInfBits]; framecalc,
            hValP, hL0P, ⟨hbL, hbcL, htcL, hrcL, hw2L, hcurL, hstkL⟩, hlam0L, hlamVal,
            htolF, htolNN, fun okD stF sbF mF hWfF hPtF hmF hokD hDfsComp => ?_⟩)
      let Rfin : Mem 64 → Prop :=
        ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
          array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
          array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
          array (t := i8) stackBufPtr sbF.stackBs ⋆ OpaqueFrame Rrest
      have hmFEp : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) mF := by
        unfold L0VsolvStateMem at hmF
        rw [hPtF.1, hPtF.2.1, hPtF.2.2.1, hPtF.2.2.2.1, hPtF.2.2.2.2.1,
          hPtF.2.2.2.2.2.1, hPtF.2.2.2.2.2.2] at hmF
        dsimp only [stInit] at hmF
        unfold OpaqueFrame; dsimp only [Rfin]; exact sep_cast hmF (by ac_rfl)
      have hQEp : ∀ (m' : Mem 64),
          (array64 workPtr [if okD then 1#64 else 0#64, stF.minDLo, stF.bestPHi, stF.maxGapHi,
             stF.cert.errCode, stF.nodesExplored, hw6, hw7] ⋆
            BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) m' →
          Q (if okD then 1#64 else 0#64, ()) m' := by
        intro m' hm'
        refine hQ okD stF sbF m' hWfF hPtF ?_ hokD hDfsComp
        unfold OpaqueFrame at hm'; dsimp only [Rfin] at hm'
        exact sep_cast hm' (by ac_rfl)
      fsplit_wp (l0_epilogue_wp hmFEp hQEp)

set_option maxHeartbeats 500000 in
private theorem l0_parse2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen workPtr tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr w2nPtr
      bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11 sw12 sw13
      sw14 sw15 sw16 sw17 sw18 sw19 : BitVec 64}
    {n p wLen : Nat} {pBs : List UInt8}
    {pws1 cws lam0Ws betaW probW w2nW bcW tcW rcW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {RcfgTail : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hprobAlign : (plen &&& 7#64) = 0#64)
    (hprobPtrWNe0 : probPtrW ≠ 0#64) (hlam0PtrNe0 : lam0Ptr ≠ 0#64)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : (pws1.getD 2 0#64).toNat = n) (hpEq1 : (pws1.getD 3 0#64).toNat = p)
    (hTolEq : tol = cws.getD 0 0#64)
    (hMaxNodesEq : maxNodes.toNat = l0VsolvEffMaxNodes (cws.getD 1 0#64))
    (hFlagsEq : flags = cws.getD 2 0#64)
    (hLam0Eq : lam0Ws = cws.drop 3)
    (hlam0L : lam0Ws.length = p) (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hbL : betaW.length = p) (hpL : probW.length = 13) (hw2L : w2nW.length = 2 * n)
    (hbcL : bcW.length = p) (htcL : tcW.length = n) (hrcL : rcW.length = n)
    (hcurL : curB.length = bwenAlign8 p) (hstkL : stkB.length = (p + 2) * bwenAlign8 p)
    (hm0 : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13,
        sw14, sw15, sw16, sw17, sw18, sw19] ⋆
      array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
      array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      OpaqueFrame RcfgTail) m0)
    (hQ : ∀ (rc : BitVec 64) (hdr' beta' prob' st' w2n' bc' tc' rc' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      hdr'.length = 8 → beta'.length = p → prob'.length = 13 → st'.length = 20 →
      w2n'.length = 2 * n → bc'.length = p → tc'.length = n → rc'.length = n →
      cur'.length = bwenAlign8 p → stk'.length = (p + 2) * bwenAlign8 p →
      (bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdr' ⋆ array64 betaBestPtr beta' ⋆ array64 probPtrW prob' ⋆
        array64 stPtr st' ⋆ array64 w2nPtr w2n' ⋆ array64 bCandPtr bc' ⋆
        array64 tCandPtr tc' ⋆ array64 rCandPtr rc' ⋆
        array (t := i8) curAssignPtr cur' ⋆ array (t := i8) stackBufPtr stk' ⋆
        OpaqueFrame RcfgTail) m1 →
      (rc = 1#64 →
        ∃ (pws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p) (pHiBit : BitVec 64),
          bytes64 pws = pBs ∧ decodeProbWords pws = some P ∧ L0ValidProb P lam0 ∧ P.p = p ∧
          (∀ j : Fin P.p,
            f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
            f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
          hdr'.getD 0 0#64 = 1#64 ∧ hdr'.getD 2 0#64 = pHiBit ∧ f64IsFinite pHiBit = true ∧
          (∀ j : Fin P.p, f64IsFinite (beta'.getD j.val 0#64) = true) ∧
          let β_best : RVec P.p := fun j => f64ValRat (beta'.getD j.val 0#64)
          P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
          ∀ β : RVec P.p, P.BoxFeas β →
            unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
      (BwenL0VsolvRelaxedCompletePre pBs (bytes64 cws) wLen → rc = 1#64) →
      Q (rc, ()) m1) :
    wp Γ Q X (l0Parse2Sub probPtr plen workPtr tol flags maxNodes lam0Ptr betaBestPtr probPtrW
      stPtr w2nPtr bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr) m0 := by
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let stW : List (BitVec 64) :=
    [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13,
     sw14, sw15, sw16, sw17, sw18, sw19]
  let Rslab : Mem 64 → Prop :=
    array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ array64 stPtr stW ⋆
      array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
      array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆ OpaqueFrame RcfgTail
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    unfold OpaqueFrame; dsimp only [Rslab, hdrW, stW]; exact sep_cast hm0 (by ac_rfl)
  clear hm0
  unfold l0Parse2Sub
  sym =>
    fstep
    ftactic =>
      have hJbad : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64),
          prob'.length = 13 →
          (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rslab) m1 →
          ¬BwenL0VsolvRelaxedCompletePre pBs (bytes64 cws) wLen → J () m1 := by
        intro prob' m1 hp' hm1 hNoComp
        unfold OpaqueFrame at hm1; dsimp only [Rslab] at hm1
        let Rjb : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆ array64 probPtrW prob' ⋆
            array64 stPtr stW ⋆ array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆
            array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
            array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
            OpaqueFrame RcfgTail
        have hm1Pack : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
            OpaqueFrame Rjb) m1 := by
          unfold OpaqueFrame; dsimp only [Rjb, hdrW] at *; exact sep_cast hm1 (by ac_rfl)
        clear hm1
        apply hJ () m1
        sym =>
          fsteps
          tactic =>
            let hdrErr : List (BitVec 64) := [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7]
            refine hQ 0#64 hdrErr betaW prob' stW w2nW bcW tcW rcW curB stkB _ (Or.inl rfl)
              rfl hbL hp' rfl hw2L hbcL htcL hrcL hcurL hstkL ?_ (fun h => by cases h)
              (fun hC => absurd hC hNoComp)
            suffices h1 : (array64 workPtr hdrErr ⋆ OpaqueFrame Rjb) _ by
              unfold OpaqueFrame at h1; dsimp only [Rjb] at h1; exact sep_cast h1 (by ac_rfl)
            dsimp only [hdrErr]; framecalc
      clear hJ
      refine head_wp_call (vs := (probPtr, plen, probPtrW, ())) rfl
        (hParse (probPtr, plen, probPtrW, ()) _ _ X
          ⟨pBs, bwenProbStruct_ofWords probW, OpaqueFrame Rslab,
            by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords probW hpL]; exact hmSlab,
            hpLen.symm, hp60, fun okP2 ps2 m2 hm2 hokP2Comp hokP2 => ?_⟩)
      cases okP2
      · sym =>
          fsteps_nogrp
          tactic =>
            unfold BwenProbMem at hm2
            refine hJbad ps2.toWords m2 rfl hm2 fun hC => ?_
            obtain ⟨pws, _, P, hpws, _, hdec, _⟩ := bwenL0VsolvCompletePre_dims hC
            exact Bool.noConfusion
              (hokP2Comp hprobPtrWNe0 hprobAlign ⟨pws, P, hpws, hdec⟩)
      obtain ⟨_, pws2, pb2, _, hPws2, hLay2, _, _⟩ := hokP2 rfl
      have hpwsEq : pws2 = pws1 := bytes64_inj (hPws2.trans hPws1.symm)
      have hn2Eq : ps2.n.toNat = n := by rw [hLay2.2.2.2.2.1, hpwsEq, hnEq1]
      have hp2Eq : ps2.p.toNat = p := by rw [hLay2.2.2.2.2.2.1, hpwsEq, hpEq1]
      obtain ⟨Rtail, hCarve0, hUnCarve0⟩ := bwn1_probBuf_split (R := emp) hLay2
      have hCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
          (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m →
          (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m := by
        intro Rf m hm; rw [← hPws2] at hm
        have hm' : ((bytes probPtr (bytes64 pws2) ⋆ BwenProbMem probPtrW ps2 ⋆ emp) ⋆ Rf) m := by
          rw [sep_emp]; exact sep_cast hm (by ac_rfl)
        exact sep_cast (sep_mono hCarve0 hm') (by ac_rfl)
      have hUnCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
          (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
          (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m := by
        intro Rf m hm
        have hm' : ((ProbMem probPtrW ps2 pb2 ⋆ Rtail) ⋆ Rf) m := sep_cast hm (by ac_rfl)
        have hm'' := sep_mono hUnCarve0 hm'
        rw [sep_emp, hPws2] at hm''
        exact sep_cast hm'' (by ac_rfl)
      have hm2Carved := hCarveAny hm2
      have hps2Lens : ps2.n.toNat ≤ bwenMaxDim → ps2.p.toNat ≤ bwenMaxDim →
          pb2.xWs.length = ps2.n.toNat * ps2.p.toNat ∧ pb2.yWs.length = ps2.n.toNat ∧
          pb2.lpWs.length = ps2.p.toNat ∧ pb2.lnWs.length = ps2.p.toNat ∧
          pb2.rhoWs.length = ps2.p.toNat ∧ pb2.loWs.length = ps2.p.toNat ∧
          pb2.hiWs.length = ps2.p.toNat ∧ lam0Ws.length = ps2.p.toNat ∧
          (ps2.nGroups.toNat > 0 → ps2.nGroups.toNat ≤ ps2.p.toNat →
            pb2.gPtrWs.length = ps2.nGroups.toNat + 1 ∧
            pb2.gKindWs.length = ps2.nGroups.toNat ∧ pb2.gWws.length = ps2.nGroups.toNat) := by
        intro _ _
        have hL := parsedProbLayout_lens hLay2
        exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.1, by rw [hp2Eq]; exact hlam0L, hL.2.2.2.2.2.2.2⟩
      let RvalRest : Mem 64 → Prop :=
        Rtail ⋆ array64 workPtr hdrW ⋆ array64 stPtr stW ⋆
          array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
          array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
          array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
          OpaqueFrame RcfgTail
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (probPtrW, lam0Ptr, ())) rfl
            (hValL0 (probPtrW, lam0Ptr, ()) m2 _ X
              ⟨ps2, pb2, lam0Ws, OpaqueFrame RvalRest,
                by unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, RvalRest] at hm2Carved ⊢
                   exact sep_cast hm2Carved (by ac_rfl),
                hps2Lens, fun okV hokVComp hokV => ?_⟩)
          cases okV
          · sym =>
              fsteps_nogrp
              tactic =>
                have hm2Back := hUnCarveAny hm2Carved
                unfold BwenProbMem at hm2Back
                refine hJbad ps2.toWords m2 rfl hm2Back fun hC => ?_
                obtain ⟨pws', cws', P', lam0', hL0', hpws', hcws', hdec', _, _, _, hlam',
                  _, _, _, _⟩ := bwenL0VsolvRelaxedCompletePre_unpack hC
                have hpwsEq' : pws' = pws2 := bytes64_inj (hpws'.trans hPws2.symm)
                have hcwsEq' : cws' = cws := bytes64_inj hcws'
                subst hpwsEq'; subst hcwsEq'
                have hVal' : ValidatedProb ps2 pb2 P' :=
                  Solver.SolveEntry.validatedProb_of_parsed_decode hLay2 hdec'
                    (by rw [hPws2]; exact hpNoWrap)
                have hlamW : ∀ j : Fin P'.p,
                    f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
                    f64ValRat (lam0Ws.getD j.val 0#64) = lam0' j := fun j => by
                  have hget : lam0Ws.getD j.val 0#64 = cws'.getD (3 + j.val) 0#64 := by
                    rw [hLam0Eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
                  rw [hget]; exact hlam' j
                exact Bool.noConfusion
                  (hokVComp hprobPtrWNe0 hlam0PtrNe0 ⟨P', lam0', hVal', hL0', hlamW⟩)
          obtain ⟨P, lam0, hValP, hL0P, hlamVal⟩ := hokV rfl
          have hPnEq : P.n = n := by rw [← hValP.1, hn2Eq]
          have hPpEq : P.p = p := by rw [← hValP.2.1, hp2Eq]
          let Rrest : Mem 64 → Prop := Rtail ⋆ OpaqueFrame RcfgTail
          have hm2Val : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
              array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12,
                sw13, sw14, sw15, sw16, sw17, sw18, sw19] ⋆
              array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
              array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
              array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
              OpaqueFrame Rrest) m2 := by
            unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, Rrest, hdrW, stW] at *
            exact sep_cast hm2Carved (by ac_rfl)
          have hQPost : ∀ (okD : Bool) (stF : BwenL0VsolvStateStruct) (sbF : L0VsolvBufs)
              (m' : Mem 64),
              L0VsolvBufsWf P.n P.p sbF →
              stF.pBetaBest = betaBestPtr ∧ stF.pBetaCand = bCandPtr ∧
              stF.pThetaCand = tCandPtr ∧ stF.pRCand = rCandPtr ∧
              stF.pWork2n = w2nPtr ∧ stF.pCurAssign = curAssignPtr ∧
              stF.pStackBuf = stackBufPtr →
              (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                array64 workPtr [if okD then 1#64 else 0#64, stF.minDLo, stF.bestPHi, stF.maxGapHi,
                  stF.cert.errCode, stF.nodesExplored, hw6, hw7] ⋆
                BwenL0VsolvStateMem stPtr stF ⋆
                array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
                array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
                array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
                array (t := i8) stackBufPtr sbF.stackBs ⋆ OpaqueFrame Rrest) m' →
              (okD = true →
                f64IsFinite stF.bestPHi = true ∧
                (∀ j : Fin P.p, f64IsFinite (sbF.betaBestWs.getD j.val 0#64) = true) ∧
                let β_best : RVec P.p := fun j => f64ValRat (sbF.betaBestWs.getD j.val 0#64)
                P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat stF.bestPHi ∧
                ∀ β : RVec P.p, P.BoxFeas β →
                  unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
              (∀ (hl0 : L0ValidProb P lam0),
                2 ^ (P.p + 1) - 1 ≤ maxNodes.toNat →
                L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) (l0VsolvEffLeafIters flags) →
                okD = true) →
              Q (if okD then 1#64 else 0#64, ()) m' := by
            intro okD stF sbF m' hWfF _ hm' hokD hDfsComp
            unfold OpaqueFrame at hm'; dsimp only [Rrest] at hm'
            let hdrOut : List (BitVec 64) :=
              [if okD then 1#64 else 0#64, stF.minDLo, stF.bestPHi, stF.maxGapHi,
               stF.cert.errCode, stF.nodesExplored, hw6, hw7]
            have h1 : (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆
                (array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrOut ⋆
                  BwenL0VsolvStateMem stPtr stF ⋆
                  array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
                  array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
                  array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
                  array (t := i8) stackBufPtr sbF.stackBs ⋆ OpaqueFrame RcfgTail)) m' :=
              sep_cast hm' (by ac_rfl)
            have h2 := hUnCarveAny h1
            unfold BwenProbMem BwenL0VsolvStateMem at h2
            cases okD
            · refine hQ 0#64 hdrOut sbF.betaBestWs ps2.toWords stF.toWords sbF.w2nWs
                sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.curAssignBs sbF.stackBs m'
                (Or.inl rfl) rfl (by rw [← hPpEq]; exact hWfF.1) rfl rfl
                (by rw [← hPnEq]; exact hWfF.2.2.2.2.1) (by rw [← hPpEq]; exact hWfF.2.1)
                (by rw [← hPnEq]; exact hWfF.2.2.1) (by rw [← hPnEq]; exact hWfF.2.2.2.1)
                (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.1)
                (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2)
                (sep_cast h2 (by ac_rfl)) (fun h => by cases h) (fun hC => ?_)
              obtain ⟨pws', cws', P', lam0', hl0', hpws', hcws', hdec', _, _, _, hlam',
                _, _, hBud, hAny⟩ := bwenL0VsolvRelaxedCompletePre_unpack hC
              have hpwsEq' : pws' = pws2 := bytes64_inj (hpws'.trans hPws2.symm)
              have hcwsEq' : cws' = cws := bytes64_inj hcws'
              subst hpwsEq'; subst hcwsEq'
              have hDecP : decodeProbWords pws' = some P :=
                Solver.SolveEntry.decodeProbWords_of_parsed_validated_eq hLay2 hValP
              have hPEq : P' = P := Option.some.inj (hdec'.symm.trans hDecP)
              subst hPEq
              have hLamEq : lam0' = lam0 := funext fun j => by
                have hget : lam0Ws.getD j.val 0#64 = cws'.getD (3 + j.val) 0#64 := by
                  rw [hLam0Eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
                rw [← (hlam' j).2, ← hget, (hlamVal j).2]
              subst hLamEq
              rw [← hTolEq, ← hFlagsEq] at hAny
              rw [← hMaxNodesEq] at hBud
              exact Bool.noConfusion (hDfsComp hl0' hBud hAny)
            · obtain ⟨hPHiF, hBetaF, hBox, hObj, hOpt⟩ := hokD rfl
              exact hQ 1#64 hdrOut sbF.betaBestWs ps2.toWords stF.toWords sbF.w2nWs
                sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.curAssignBs sbF.stackBs m'
                (Or.inr rfl) rfl (by rw [← hPpEq]; exact hWfF.1) rfl rfl
                (by rw [← hPnEq]; exact hWfF.2.2.2.2.1) (by rw [← hPpEq]; exact hWfF.2.1)
                (by rw [← hPnEq]; exact hWfF.2.2.1) (by rw [← hPnEq]; exact hWfF.2.2.2.1)
                (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.1)
                (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2)
                (sep_cast h2 (by ac_rfl))
                (fun _ =>
                  have hDec : decodeProbWords pws2 = some P :=
                    Solver.SolveEntry.decodeProbWords_of_parsed_validated_eq hLay2 hValP
                  ⟨pws2, P, lam0, stF.bestPHi, hPws2, hDec, hL0P, hPpEq, hlamVal,
                    rfl, rfl, hPHiF, hBetaF, hBox, hObj, hOpt⟩)
                (fun _ => rfl)
          have hCallPost := l0_post_val_wp (X := X) (flags := flags) (maxNodes := maxNodes)
            hDfs hValP hL0P (by rw [hPpEq]; exact hlam0L)
            hlamVal htolF htolNN (by rw [hPpEq]; exact hbL) (by rw [hPnEq]; exact hw2L)
            (by rw [hPpEq]; exact hbcL) (by rw [hPnEq]; exact htcL)
            (by rw [hPnEq]; exact hrcL) (by rw [hPpEq]; exact hcurL)
            (by rw [hPpEq]; exact hstkL) hm2Val hQPost
          clear hm2Carved hm2Val
          sym =>
            fsteps_nogrp
            ftactic => fsplit_wp hCallPost

set_option maxHeartbeats 400000 in
private theorem l0_post_slab_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr a104 a160 nBV pBV tol flags maxNodes : BitVec 64}
    {pBs cBs wBsCur : List UInt8} {pws1 cws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (ha104 : a104 = 104#64) (ha160 : a160 = 160#64)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hprobAlign : (plen &&& 7#64) = 0#64)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBsCur.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : nBV = pws1.getD 2 0#64) (hpEq1 : pBV = pws1.getD 3 0#64)
    (hn1 : 1 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0VsolvMaxP)
    (hwGeNeed : bwenL0VsolvWorkBytes nBV.toNat pBV.toNat ≤ wBsCur.length)
    (hwMod8 : wBsCur.length % 8 = 0) (hw60 : wBsCur.length < 2 ^ 60)
    (hcwsB : bytes64 cws = cBs) (hcwsL : cws.length = 3 + pBV.toNat)
    (htolEq : cws.getD 0 0#64 = tol)
    (hMaxNodesEq : maxNodes.toNat = l0VsolvEffMaxNodes (cws.getD 1 0#64))
    (hFlagsEq : flags = cws.getD 2 0#64)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBsCur.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0VsolvBytesWitness pBs cBs wOut) →
      (BwenL0VsolvRelaxedCompletePre pBs cBs wBsCur.length → rc = 1#64) →
      Q (rc, ()) m') :
    wp Γ Q X (l0PostSlabSub probPtr plen cfgPtr workPtr a104 a160
      nBV pBV tol flags maxNodes) m0 := by
  subst ha104 ha160
  let n := nBV.toNat
  let p := pBV.toNat
  let stride := bwenAlign8 p
  let oBeta := bwenOutHdrBytes
  let oProb := oBeta + p * 8
  let oSt := oProb + bwenAlign8 104
  let oW2n := oSt + bwenAlign8 160
  let oBCand := oW2n + 2 * n * 8
  let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8
  let oCur := oRCand + n * 8
  let oStk := oCur + stride
  let oEnd := oStk + (p + 2) * stride
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 cfgPtr (cws.take 3) ⋆ array64 (cfgPtr + 24#64) (cws.drop 3)) := by
    rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws (by unfold l0VsolvMaxP at hpM; omega),
      array64_split_at cfgPtr cws 3 (by omega)]
  let lam0Ws := cws.drop 3
  have hlam0L : lam0Ws.length = p := by dsimp only [lam0Ws, p]; simp; omega
  obtain ⟨hdrW, betaW, probW, stW, w2nW, bcW, tcW, rcW, curB, stkB, tailB,
    hhL, hbL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcurL, hstkL, _, hSlabSplit, hSlabRejoin⟩ :=
    l0_work_slab_split (workPtr := workPtr) (wBs := wBsCur) hn1 hnM hp1 hpM hwGeNeed hw60 hwMod8
  rcases hdrW with _ | ⟨hw0, _ | ⟨hw1, _ | ⟨hw2, _ | ⟨hw3, _ | ⟨hw4, _ | ⟨hw5, _ | ⟨hw6,
    _ | ⟨hw7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhL
  rcases stW with _ | ⟨sw0, _ | ⟨sw1, _ | ⟨sw2, _ | ⟨sw3, _ | ⟨sw4, _ | ⟨sw5, _ | ⟨sw6,
    _ | ⟨sw7, _ | ⟨sw8, _ | ⟨sw9, _ | ⟨sw10, _ | ⟨sw11, _ | ⟨sw12, _ | ⟨sw13, _ | ⟨sw14,
    _ | ⟨sw15, _ | ⟨sw16, _ | ⟨sw17, _ | ⟨sw18, _ | ⟨sw19, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hstL
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let stW : List (BitVec 64) :=
    [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13,
     sw14, sw15, sw16, sw17, sw18, sw19]
  have hhL : hdrW.length = 8 := rfl
  have hstL : stW.length = 20 := rfl
  have hRetSlab : ∀ (rc : BitVec 64) (hdr' beta' prob' st' w2n' bc' tc' rc' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      hdr'.length = 8 → beta'.length = p → prob'.length = 13 → st'.length = 20 →
      w2n'.length = 2 * n → bc'.length = p → tc'.length = n → rc'.length = n →
      cur'.length = stride → stk'.length = (p + 2) * stride →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdr' ⋆
        array64 (workPtr + BitVec.ofNat 64 oBeta) beta' ⋆
        array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
        array64 (workPtr + BitVec.ofNat 64 oSt) st' ⋆
        array64 (workPtr + BitVec.ofNat 64 oW2n) w2n' ⋆
        array64 (workPtr + BitVec.ofNat 64 oBCand) bc' ⋆
        array64 (workPtr + BitVec.ofNat 64 oTCand) tc' ⋆
        array64 (workPtr + BitVec.ofNat 64 oRCand) rc' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oCur) cur' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stk' ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R) m1 →
      (rc = 1#64 →
        ∃ (pws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p) (pHiBit : BitVec 64),
          bytes64 pws = pBs ∧ decodeProbWords pws = some P ∧ L0ValidProb P lam0 ∧
          P.p = p ∧
          (∀ j : Fin P.p,
            f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
            f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
          hdr'.getD 0 0#64 = 1#64 ∧ hdr'.getD 2 0#64 = pHiBit ∧ f64IsFinite pHiBit = true ∧
          (∀ j : Fin P.p, f64IsFinite (beta'.getD j.val 0#64) = true) ∧
          let β_best : RVec P.p := fun j => f64ValRat (beta'.getD j.val 0#64)
          P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
          ∀ β : RVec P.p, P.BoxFeas β →
            unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
      (BwenL0VsolvRelaxedCompletePre pBs cBs wBsCur.length → rc = 1#64) →
      Q (rc, ()) m1 := by
    intro rc hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk' m1 hrc hh' hb' hp' hst' hw2' hbc'
      htc' hrc' hcur' hstk' hm1 hWit hComp
    obtain ⟨wBs', hL', hTakeH, hTakeB, hEq'⟩ :=
      hSlabRejoin hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk'
        hh' hb' hp' hst' hw2' hbc' htc' hrc' hcur' hstk'
    refine hQ rc wBs' m1 hL' hrc ?_ (fun h1 => ?_) hComp
    · dsimp only [oBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCur, oStk, oEnd, stride, n, p]
        at hm1 ⊢
      rw [hEq']; exact sep_cast hm1 (by ac_rfl)
    obtain ⟨pws, P, lam0, pHiBit, hpws, hdec, hL0, hPpEq, hlamC, h0, h2, hpF, hbF, hBox, hObj,
      hOpt⟩ := hWit h1
    refine ⟨pws, cws, hdr', beta', P, lam0, tol, pHiBit, hpws, hcwsB, hTakeH.symm,
      by rw [hPpEq]; exact hTakeB.symm, hdec, hL0, by omega, htolEq, htolF, htolNN, hlamC, hh', h0,
      h2, hpF, by omega, hbF, hBox, hObj, hOpt⟩
  have hOffEqs :
      workPtr + 64 = workPtr + BitVec.ofNat 64 oBeta ∧
      workPtr + (64 + pBV * 8) = workPtr + BitVec.ofNat 64 oProb ∧
      workPtr + (64 + pBV * 8 + 104#64) = workPtr + BitVec.ofNat 64 oSt ∧
      workPtr + (64 + pBV * 8 + 104#64 + 160#64) = workPtr + BitVec.ofNat 64 oW2n ∧
      workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8) =
        workPtr + BitVec.ofNat 64 oBCand ∧
      workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8) =
        workPtr + BitVec.ofNat 64 oTCand ∧
      workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8 +
          nBV * 8) = workPtr + BitVec.ofNat 64 oRCand ∧
      workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8 +
          nBV * 8 + nBV * 8) = workPtr + BitVec.ofNat 64 oCur ∧
      workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8 +
          nBV * 8 + nBV * 8 + ((pBV + 7) &&& ~~~7)) =
        workPtr + BitVec.ofNat 64 oStk := by
    have hStrEq : ((pBV + 7#64) &&& ~~~7#64).toNat = stride :=
      bwenAlign8_bv_eq pBV (by unfold l0VsolvMaxP at hpM; omega)
    have hStrBound : stride ≤ 4104 := by
      dsimp only [stride]; unfold bwenAlign8 l0VsolvMaxP at *; omega
    unfold bwenMaxDim at hnM; unfold l0VsolvMaxP at hpM
    have h104 : bwenAlign8 104 = 104 := rfl
    have h160 : bwenAlign8 160 = 160 := rfl
    have hoProb : oProb = 64 + p * 8 := rfl
    have hoSt : oSt = oProb + 104 := by dsimp only [oSt]; rw [h104]
    have hoW2n : oW2n = oSt + 160 := by dsimp only [oW2n]; rw [h160]
    have hoBC : oBCand = oW2n + 2 * n * 8 := rfl
    have hoTC : oTCand = oBCand + p * 8 := rfl
    have hoRC : oRCand = oTCand + n * 8 := rfl
    have hoCur : oCur = oRCand + n * 8 := rfl
    have hoStk : oStk = oCur + stride := rfl
    have hp8 : (pBV * 8#64).toNat = p * 8 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    have hn8 : (nBV * 8#64).toNat = n * 8 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    have h2n8 : (2#64 * nBV * 8#64).toNat = 2 * n * 8 := by
      rw [BitVec.toNat_mul, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have step : ∀ {x y : BitVec 64} {a b : Nat},
        x.toNat = a → y.toNat = b → a + b < 2 ^ 64 → (x + y).toNat = a + b := by
      intro x y a b hx hy h; rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt h]
    have t1 : (64#64 + pBV * 8#64).toNat = oProb := step rfl hp8 (by omega)
    have t2 : (64#64 + pBV * 8#64 + 104#64).toNat = oSt := by
      rw [hoSt]; exact step t1 rfl (by omega)
    have t3 : (64#64 + pBV * 8#64 + 104#64 + 160#64).toNat = oW2n := by
      rw [hoW2n]; exact step t2 rfl (by omega)
    have t4 : (64#64 + pBV * 8#64 + 104#64 + 160#64 + 2#64 * nBV * 8#64).toNat = oBCand :=
      step t3 h2n8 (by omega)
    have t5 : (64#64 + pBV * 8#64 + 104#64 + 160#64 + 2#64 * nBV * 8#64 + pBV * 8#64).toNat =
        oTCand := step t4 hp8 (by omega)
    have t6 : (64#64 + pBV * 8#64 + 104#64 + 160#64 + 2#64 * nBV * 8#64 + pBV * 8#64 +
        nBV * 8#64).toNat = oRCand := step t5 hn8 (by omega)
    have t7 : (64#64 + pBV * 8#64 + 104#64 + 160#64 + 2#64 * nBV * 8#64 + pBV * 8#64 +
        nBV * 8#64 + nBV * 8#64).toNat = oCur := step t6 hn8 (by omega)
    have t8 : (64#64 + pBV * 8#64 + 104#64 + 160#64 + 2#64 * nBV * 8#64 + pBV * 8#64 +
        nBV * 8#64 + nBV * 8#64 + ((pBV + 7#64) &&& ~~~7#64)).toNat = oStk :=
      step t7 hStrEq (by omega)
    have mk : ∀ {x : BitVec 64} {a : Nat}, x.toNat = a → a < 2 ^ 64 →
        workPtr + x = workPtr + BitVec.ofNat 64 a := by
      intro x a hx ha; congr 1; apply BitVec.eq_of_toNat_eq
      rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    exact ⟨rfl, mk t1 (by omega), mk t2 (by omega), mk t3 (by omega), mk t4 (by omega),
      mk t5 (by omega), mk t6 (by omega), mk t7 (by omega), mk t8 (by omega)⟩
  let RcfgTail : Mem 64 → Prop :=
    array64 cfgPtr (cws.take 3) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
  have hm0Pack : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
      array64 (cfgPtr + 24#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 (workPtr + BitVec.ofNat 64 oSt) [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9,
        sw10, sw11, sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19] ⋆
      array64 (workPtr + BitVec.ofNat 64 oBeta) betaW ⋆
      array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
      OpaqueFrame RcfgTail) m0 := by
    unfold OpaqueFrame; dsimp only [RcfgTail]
    rw [hSlabSplit, hCfgSplit] at hm0
    dsimp only [oBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCur, oStk, oEnd, stride, n, p,
      lam0Ws, hdrW, stW] at hm0 ⊢
    exact sep_cast hm0 (by ac_rfl)
  clear hm0
  have hProbWNe0 : workPtr + BitVec.ofNat 64 oProb ≠ 0#64 := by
    refine Solver.SolveEntry.ptr_add_ne_zero (len := wBsCur.length) ?_ ?_ hwNoWrap
    · dsimp only [oProb, oBeta, bwenOutHdrBytes]; omega
    · have hoEndLe : oEnd ≤ wBsCur.length := by
        have h1 : oEnd = bwenL0VsolvWorkBytes n p := by
          dsimp only [oEnd, oStk, oCur, oRCand, oTCand, oBCand, oW2n, oSt, oProb, oBeta, stride]
          unfold bwenL0VsolvWorkBytes bwenOutHdrBytes bwenAlign8
          have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > l0VsolvMaxP) = false := by
            dsimp only [n, p]
            simp [show nBV.toNat ≠ 0 by omega, show pBV.toNat ≠ 0 by omega,
              show ¬(nBV.toNat > bwenMaxDim) by omega, show ¬(pBV.toNat > l0VsolvMaxP) by omega]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h1]; exact hwGeNeed
      dsimp only [oEnd, oStk, oCur, oRCand, oTCand, oBCand, oW2n, oSt, oProb, oBeta, stride]
        at hoEndLe ⊢
      omega
  have hLam0Ne0 : cfgPtr + 24#64 ≠ 0#64 := by
    have hcLen : cBs.length = 24 + p * 8 := by
      rw [← hcwsB, bytes64_length_eq, hcwsL]; dsimp only [p]; omega
    exact Solver.SolveEntry.ptr_add_ne_zero (off := 24) (len := cBs.length)
      (by omega) (by omega) hcNoWrap
  have hCallP2 := l0_parse2_wp (X := X) (flags := flags) (maxNodes := maxNodes) (cws := cws)
    (wLen := wBsCur.length) hParse hValL0 hDfs hpLen hp60 hprobAlign hProbWNe0 hLam0Ne0
    hpNoWrap hPws1 (by rw [← hnEq1]) (by rw [← hpEq1]) htolEq.symm hMaxNodesEq hFlagsEq rfl
    hlam0L htolF htolNN hbL hpL hw2L hbcL htcL hrcL hcurL hstkL hm0Pack
    (fun rc hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk' m1 hrc hh' hb' hp' hst'
        hw2' hbc' htc' hrc' hcur' hstk' hm1 hWit hComp =>
      hRetSlab rc hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk' m1 hrc hh' hb' hp'
        hst' hw2' hbc' htc' hrc' hcur' hstk'
        (by unfold OpaqueFrame at hm1; dsimp only [RcfgTail] at hm1
            rw [hCfgSplit]; exact sep_cast hm1 (by ac_rfl))
        (fun h1 => by
          obtain ⟨pws, P, lam0, pHiBit, hpws, hdec, hL0, hPpEq, hlamV, h0, h2, hpF, hbF, hBox,
            hObj, hOpt⟩ := hWit h1
          exact ⟨pws, P, lam0, pHiBit, hpws, hdec, hL0, hPpEq,
            fun j => by
              have h1 := hlamV j
              have h2 : cws.getD (3 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
                simp [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_drop]
              rw [h2]; exact h1,
            h0, h2, hpF, hbF, hBox, hObj, hOpt⟩)
        (by rw [← hcwsB]; exact hComp))
  unfold l0PostSlabSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hOffEqs.1, hOffEqs.2.1, hOffEqs.2.2.1, hOffEqs.2.2.2.1, hOffEqs.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2]
      fsplit_wp hCallP2

/-! ## 3. `bwen_l0_vsolv_solve_and_check_bytes_wp` -/

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have hb : (b &&& 7#64) = 0#64 := by
    ext i hi
    have hi' := congrArg (fun x : BitVec 64 => x[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
    cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all
  exact toNat_mod8_of_and7 b hb

private c0_subexpr! l0PostTempParseSub from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 4, jnzF, to_call "bwen_l0_parse_prob_arena"]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
private theorem l0_post_temp_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen a104 a160 tmpProbPtr : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_l0_vsolv_work_bytes" bwenL0VsolvWorkBytesSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (ha104 : a104 = 104#64) (ha160 : a160 = 160#64) (htmpPtr : tmpProbPtr = workPtr + 64#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hprobAlign : (plen &&& 7#64) = 0#64)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hcGe24 : 24 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0VsolvBytesWitness pBs cBs wOut) →
      (BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → rc = 1#64) →
      Q (rc, ()) m') :
    wp Γ Q X (l0PostTempParseSub probPtr plen cfgPtr clen workPtr wlen a104 a160
      tmpProbPtr) m0 := by
  subst ha104 ha160 htmpPtr
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ :
      ∃ tmpProb0 : List (BitVec 64), tmpProb0.length = 13 ∧
        bytes64 tmpProb0 = (wBs.drop 64).take 104 ∧
        bytes (workPtr + 64#64) (wBs.drop 64) =
          (array64 (workPtr + 64#64) tmpProb0 ⋆ bytes (workPtr + 168#64) (wBs.drop 168)) := by
    obtain ⟨tw, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr + 64#64)
      (bs := (wBs.drop 64).take 104)
      (by simp [Nat.min_eq_left (by omega : 104 ≤ wBs.length - 64)]) (by simp; omega)
    refine ⟨tw, by simp [Nat.min_eq_left (by omega : 104 ≤ wBs.length - 64)] at hL; exact hL,
      hB, ?_⟩
    rw [bytes_split_at (workPtr + 64#64) (wBs.drop 64) 104 (by simp; omega)
      (by simp; omega), hA, List.drop_drop]
    have h168 : workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 := by bv_omega
    rw [h168]
  have hRet0Tmp : ∀ (hdr tmpP : List (BitVec 64)) (m1 : Mem 64),
      hdr.length = 8 → tmpP.length = 13 →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdr ⋆ array64 (workPtr + 64#64) tmpP ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 →
      ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
      Q (0#64, ()) m1 := by
    intro hdr tmpP m1 hL hTL hm1 hNoComp
    let wBs' := bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168
    have hlen' : wBs'.length = wBs.length := by
      dsimp only [wBs']
      simp only [List.length_append, bytes64_length_eq, hL, hTL, List.length_drop]; omega
    refine hQ 0#64 wBs' m1 hlen' (Or.inl rfl) ?_ (fun h => by cases h)
      (fun hC => absurd hC hNoComp)
    have h1 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
    have h2 : (bytes64 tmpP).length = 104 := by rw [bytes64_length_eq, hTL]
    rw [bytes_split_at workPtr wBs' 64 (by omega) (by omega)]
    have ht1 : wBs'.take 64 = bytes64 hdr := by
      dsimp only [wBs']; rw [List.append_assoc, ← h1, List.take_left]
    have hd1 : wBs'.drop 64 = bytes64 tmpP ++ wBs.drop 168 := by
      dsimp only [wBs']; rw [List.append_assoc, ← h1, List.drop_left]
    rw [ht1, hd1,
      bytes_split_at (workPtr + 64#64) (bytes64 tmpP ++ wBs.drop 168) 104
        (by simp [h2]) (by simp [h2]; omega),
      ← h2, List.take_left, List.drop_left, h2,
      bytes_bytes64_eq_array64 workPtr hdr (by omega),
      bytes_bytes64_eq_array64 (workPtr + 64#64) tmpP (by omega)]
    have h168 : workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 := by bv_omega
    rw [h168]; exact sep_cast hm1 (by ac_rfl)
  have hmParse1 :
      (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
        (array64 workPtr initHdr ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
    rw [hTmpSplit] at hm0; dsimp only [initHdr]; exact sep_cast hm0 (by ac_rfl)
  clear hm0
  unfold l0PostTempParseSub
  sym =>
    ftactic =>
      refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
        (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
          ⟨pBs, bwenProbStruct_ofWords tmpProb0, _,
            by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords tmpProb0 htmpL]
               exact hmParse1,
            hpLen.symm, hp60, fun okP1 ps1 m1 hm1 hokP1Comp hokP1 => ?_⟩)
      unfold BwenProbMem at hm1
      let Rtp : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
      have hm1Pack : (array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
          OpaqueFrame Rtp) m1 := by
        unfold OpaqueFrame; dsimp only [Rtp]; exact sep_cast hm1 (by ac_rfl)
      dsimp only [initHdr] at hm1Pack
      clear hm1
      cases okP1
      · let Rtp1 : Mem 64 → Prop := array64 (workPtr + 64#64) ps1.toWords ⋆ OpaqueFrame Rtp
        have hm1W : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
            0#64, 0#64, 0#64] ⋆ OpaqueFrame Rtp1) m1 := by
          unfold OpaqueFrame; dsimp only [Rtp1]; exact sep_cast hm1Pack (by ac_rfl)
        clear hm1Pack
        sym =>
          fsteps
          tactic =>
            let hErr : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64]
            refine hRet0Tmp hErr ps1.toWords _ rfl rfl ?_ fun hC => ?_
            · suffices h1 : (array64 workPtr hErr ⋆ OpaqueFrame Rtp1) _ by
                unfold OpaqueFrame at h1; dsimp only [Rtp1] at h1
                unfold OpaqueFrame at h1; dsimp only [Rtp] at h1; exact sep_cast h1 (by ac_rfl)
              dsimp only [hErr]; framecalc
            · obtain ⟨pws, _, P, hpws, _, hdec, _⟩ := bwenL0VsolvCompletePre_dims hC
              have hw64Ne0 : workPtr + 64#64 ≠ 0#64 :=
                Solver.SolveEntry.ptr_add_ne_zero (off := 64) (len := wBs.length)
                  (by omega) (by omega) hwNoWrap
              exact Bool.noConfusion
                (hokP1Comp hw64Ne0 hprobAlign ⟨pws, P, hpws, hdec⟩)
      obtain ⟨_, pws1, _, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
      have hCompDims1 : BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
          ∃ P : UnifiedProb,
            ps1.n.toNat = P.n ∧ ps1.p.toNat = P.p ∧
            1 ≤ P.n ∧ P.n ≤ bwenMaxDim ∧ 1 ≤ P.p ∧ P.p ≤ l0VsolvMaxP ∧
            cBs.length = 24 + P.p * 8 ∧
            168 ≤ bwenL0VsolvWorkBytes P.n P.p ∧ bwenL0VsolvWorkBytes P.n P.p ≤ wBs.length := by
        intro hC
        obtain ⟨pws, _, P, hpws, _, _, hn1, hnM, hp1, hpM, hn2, hp2, _, hcB, h168, hwL⟩ :=
          bwenL0VsolvCompletePre_dims hC
        have hpEq : pws = pws1 := bytes64_inj (hpws.trans hPws1.symm)
        subst hpEq
        exact ⟨P, by rw [hLay1.2.2.2.2.1, hn2], by rw [hLay1.2.2.2.2.2.1, hp2],
          hn1, hnM, hp1, hpM, hcB, h168, hwL⟩
      unfold BwenProbStruct.toWords at hm1Pack
      sym =>
        fsteps
        fcall hWorkBytes
        fsteps_nogrp
        · tactic =>
            let hN : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
            refine hRet0Tmp hN ps1.toWords _ rfl rfl ?_ fun hC => ?_
            · suffices h1 : (array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                  OpaqueFrame Rtp) _ by
                unfold OpaqueFrame at h1; dsimp only [Rtp] at h1; exact sep_cast h1 (by ac_rfl)
              dsimp only [hN]; unfold BwenProbStruct.toWords; framecalc
            · obtain ⟨P, hnE, hpE, _, _, _, hpM, hcB, h168, hwL⟩ := hCompDims1 hC
              have hLt64 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat < 2 ^ 64 :=
                Nat.lt_trans (bwenL0VsolvWorkBytes_lt_2_50 _ _) (by decide)
              first
              | (have h0 : BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat) =
                    0#64 := (by assumption)
                 have h0n := congrArg BitVec.toNat h0
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64] at h0n
                 change bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat = 0 at h0n
                 rw [hnE, hpE] at h0n; omega)
              | (have hlt : wlen.toNat <
                    (BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat)).toNat :=
                    (by assumption)
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64, hnE, hpE] at hlt; omega)
              | (have hne : clen ≠ 24#64 + ps1.p * 8#64 := (by assumption)
                 apply hne; apply BitVec.eq_of_toNat_eq
                 unfold l0VsolvMaxP at hpM
                 simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpE]
                 rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        · tactic =>
            let hN : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
            refine hRet0Tmp hN ps1.toWords _ rfl rfl ?_ fun hC => ?_
            · suffices h1 : (array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                  OpaqueFrame Rtp) _ by
                unfold OpaqueFrame at h1; dsimp only [Rtp] at h1; exact sep_cast h1 (by ac_rfl)
              dsimp only [hN]; unfold BwenProbStruct.toWords; framecalc
            · obtain ⟨P, hnE, hpE, _, _, _, hpM, hcB, h168, hwL⟩ := hCompDims1 hC
              have hLt64 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat < 2 ^ 64 :=
                Nat.lt_trans (bwenL0VsolvWorkBytes_lt_2_50 _ _) (by decide)
              first
              | (have h0 : BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat) =
                    0#64 := (by assumption)
                 have h0n := congrArg BitVec.toNat h0
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64] at h0n
                 change bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat = 0 at h0n
                 rw [hnE, hpE] at h0n; omega)
              | (have hlt : wlen.toNat <
                    (BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat)).toNat :=
                    (by assumption)
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64, hnE, hpE] at hlt; omega)
              | (have hne : clen ≠ 24#64 + ps1.p * 8#64 := (by assumption)
                 apply hne; apply BitVec.eq_of_toNat_eq
                 unfold l0VsolvMaxP at hpM
                 simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpE]
                 rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        · tactic =>
            let hN : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
            refine hRet0Tmp hN ps1.toWords _ rfl rfl ?_ fun hC => ?_
            · suffices h1 : (array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                  OpaqueFrame Rtp) _ by
                unfold OpaqueFrame at h1; dsimp only [Rtp] at h1; exact sep_cast h1 (by ac_rfl)
              dsimp only [hN]; unfold BwenProbStruct.toWords; framecalc
            · obtain ⟨P, hnE, hpE, _, _, _, hpM, hcB, h168, hwL⟩ := hCompDims1 hC
              have hLt64 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat < 2 ^ 64 :=
                Nat.lt_trans (bwenL0VsolvWorkBytes_lt_2_50 _ _) (by decide)
              first
              | (have h0 : BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat) =
                    0#64 := (by assumption)
                 have h0n := congrArg BitVec.toNat h0
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64] at h0n
                 change bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat = 0 at h0n
                 rw [hnE, hpE] at h0n; omega)
              | (have hlt : wlen.toNat <
                    (BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat)).toNat :=
                    (by assumption)
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64, hnE, hpE] at hlt; omega)
              | (have hne : clen ≠ 24#64 + ps1.p * 8#64 := (by assumption)
                 apply hne; apply BitVec.eq_of_toNat_eq
                 unfold l0VsolvMaxP at hpM
                 simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpE]
                 rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        · ftactic =>
            have hNeedNe0 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat ≠ 0 := by
              intro h0
              have hne : BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat) ≠
                  0#64 := by assumption
              rw [h0] at hne; exact hne rfl
            have hn1 : 1 ≤ ps1.n.toNat := by
              by_cases h : ps1.n.toNat = 0
              · exact absurd (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inl h)) hNeedNe0
              · omega
            have hp1 : 1 ≤ ps1.p.toNat := by
              by_cases h : ps1.p.toNat = 0
              · exact absurd (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h))) hNeedNe0
              · omega
            have hnM : ps1.n.toNat ≤ bwenMaxDim := by
              by_cases h : ps1.n.toNat > bwenMaxDim
              · exact absurd (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl h))))
                  hNeedNe0
              · omega
            have hpM : ps1.p.toNat ≤ l0VsolvMaxP := by
              by_cases h : ps1.p.toNat > l0VsolvMaxP
              · exact absurd (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr h))))
                  hNeedNe0
              · omega
            have hNeedLt64 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat < 2 ^ 64 :=
              Nat.lt_trans (bwenL0VsolvWorkBytes_lt_2_50 _ _) (by decide)
            have hwLeNeed : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat ≤ wBs.length := by
              have h1 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat % 2 ^ 64 ≤ wlen.toNat :=
                by assumption
              rw [Nat.mod_eq_of_lt hNeedLt64] at h1; omega
            have hcEqLen : cBs.length = 24 + ps1.p.toNat * 8 := by
              have h1 : clen = 24 + ps1.p * 8 := by assumption
              have h2 := congrArg BitVec.toNat h1
              unfold l0VsolvMaxP at hpM
              simp only [BitVec.toNat_add, BitVec.toNat_mul] at h2
              have h24 : (24 : BitVec 64).toNat = 24 := rfl
              have h8 : (8 : BitVec 64).toNat = 8 := rfl
              rw [h24, h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
              omega
            obtain ⟨cws, hcwsL, hcwsB, hCarr⟩ := bytes_to_array64_of_mod8 (a := cfgPtr) hcMod8
              (by omega)
            have hcwsLen3p : cws.length = 3 + ps1.p.toNat := by omega
            have hCfgSplit : bytes cfgPtr cBs =
                (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64] ⋆
                  array64 (cfgPtr + 24#64) (cws.drop 3)) := by
              rw [hCarr, array64_split_at cfgPtr cws 3 (by omega)]
              have htk3 : cws.take 3 = [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64] := by
                rcases cws with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _⟩⟩⟩
                · simp at hcwsLen3p; omega
                · simp at hcwsLen3p; omega
                · simp at hcwsLen3p; omega
                · rfl
              rw [htk3]
            let hN : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
            let Rcf : Mem 64 → Prop :=
              bytes probPtr pBs ⋆ array64 (cfgPtr + 24#64) (cws.drop 3) ⋆
                array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
            refine wp_with_mem (P := array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64,
                cws.getD 2 0#64] ⋆ OpaqueFrame Rcf) ?_ (fun mCur hmCfg => ?_)
            · suffices h1 : (array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                  OpaqueFrame Rtp) _ by
                unfold OpaqueFrame at h1 ⊢; dsimp only [Rtp, Rcf] at h1 ⊢
                rw [hCfgSplit] at h1; exact sep_cast h1 (by ac_rfl)
              dsimp only [hN]; unfold BwenProbStruct.toWords; framecalc
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJbadTol : ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → J () mCur := by
                  intro hNoComp
                  let RtolErr : Mem 64 → Prop :=
                    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                      array64 (workPtr + 64#64) ps1.toWords ⋆
                      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
                  have hmTolErr : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                      bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆ OpaqueFrame RtolErr) mCur := by
                    unfold OpaqueFrame at hmCfg ⊢; dsimp only [Rcf, RtolErr, hN] at hmCfg ⊢
                    rw [hCfgSplit]; exact sep_cast hmCfg (by ac_rfl)
                  apply hJ () mCur
                  sym =>
                    fsteps
                    tactic =>
                      let hErr : List (BitVec 64) :=
                        [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, ps1.n, ps1.p]
                      refine hRet0Tmp hErr ps1.toWords _ rfl rfl ?_ hNoComp
                      suffices h1 : (array64 workPtr hErr ⋆ OpaqueFrame RtolErr) _ by
                        unfold OpaqueFrame at h1; dsimp only [RtolErr] at h1
                        exact sep_cast h1 (by ac_rfl)
                      dsimp only [hErr]; framecalc
                clear hJ
                sym =>
                  fsteps_nogrp
                  · fstep
                    ftactic =>
                      have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
                        (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                      have hJmax : ∀ maxNodes : BitVec 64,
                          maxNodes.toNat = l0VsolvEffMaxNodes (cws.getD 1 0#64) →
                          J (maxNodes, ()) mCur := by
                        intro maxNodes hMaxEq
                        apply hJ (maxNodes, ()) mCur
                        let wBsCur : List UInt8 := bytes64 hN ++ bytes64 ps1.toWords ++ wBs.drop 168
                        have hwCurL : wBsCur.length = wBs.length := by
                          dsimp only [wBsCur]
                          simp only [List.length_append, bytes64_length_eq,
                            bwenProbStruct_toWords_length, List.length_drop,
                            show hN.length = 8 from rfl]
                          omega
                        have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                            bytes workPtr wBsCur ⋆ R) mCur := by
                          have hWcurEq : bytes workPtr wBsCur =
                              (array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                                bytes (workPtr + 168#64) (wBs.drop 168)) := by
                            have h1 : (bytes64 hN).length = 64 := by
                              rw [bytes64_length_eq, show hN.length = 8 from rfl]
                            have h2 : (bytes64 ps1.toWords).length = 104 := by
                              rw [bytes64_length_eq, bwenProbStruct_toWords_length]
                            rw [bytes_split_at workPtr wBsCur 64 (by omega) (by omega)]
                            have ht1 : wBsCur.take 64 = bytes64 hN := by
                              dsimp only [wBsCur]; rw [List.append_assoc, ← h1, List.take_left]
                            have hd1 : wBsCur.drop 64 = bytes64 ps1.toWords ++ wBs.drop 168 := by
                              dsimp only [wBsCur]; rw [List.append_assoc, ← h1, List.drop_left]
                            rw [ht1, hd1,
                              bytes_split_at (workPtr + 64#64) _ 104
                                (by simp [h2]) (by simp [h2]; omega),
                              ← h2, List.take_left, List.drop_left, h2,
                              bytes_bytes64_eq_array64 workPtr hN (by simp [hN]),
                              bytes_bytes64_eq_array64 (workPtr + 64#64) ps1.toWords
                                (by rw [bwenProbStruct_toWords_length]; decide)]
                            have h168 : workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 :=
                              by bv_omega
                            rw [h168]; ac_rfl
                          unfold OpaqueFrame at hmCfg; dsimp only [Rcf] at hmCfg
                          rw [hWcurEq, hCfgSplit]; exact sep_cast hmCfg (by ac_rfl)
                        have hCallSlab := l0_post_slab_wp (X := X) (flags := cws.getD 2 0#64)
                          (maxNodes := maxNodes) hParse hValL0 hDfs rfl rfl
                          hpLen hp60 hprobAlign hpNoWrap (hwCurL.symm ▸ hwNoWrap) hcNoWrap
                          hPws1 hLay1.2.2.2.2.1 hLay1.2.2.2.2.2.1 hn1 hnM hp1 hpM
                          (hwCurL.symm ▸ hwLeNeed) (hwCurL.symm ▸ hwMod8) (hwCurL.symm ▸ hw60)
                          hcwsB hcwsLen3p rfl hMaxEq rfl htolF htolNN hmCur
                          (fun rc wOut m' hL' hrc hm' hw hComp =>
                            hQ rc wOut m' (hL'.trans hwCurL) hrc hm' hw (hwCurL ▸ hComp))
                        exact hCallSlab
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have h0 : cws.getD 1 0#64 = 0#64 := by assumption
                            unfold l0VsolvEffMaxNodes; rw [ite_eq_left h0]; rfl
                        · tactic =>
                            have hne : cws.getD 1 0#64 ≠ 0#64 := by assumption
                            unfold l0VsolvEffMaxNodes; rw [ite_eq_right hne]
                  all_goals
                    tactic =>
                      intro hC
                      obtain ⟨_, cws', _, _, _, _, hcws', _, _, htolF', htolNN', _, _, _, _, _⟩ :=
                        bwenL0VsolvRelaxedCompletePre_unpack hC
                      have hcEq : cws' = cws := bytes64_inj (hcws'.trans hcwsB.symm)
                      subst hcEq
                      first
                      | exact ((f64IsFinite_iff_expMask _).mp htolF') (by assumption)
                      | exact Bool.noConfusion
                          (((fcmpLeaf_ge_zero_iff htolF').mpr htolNN').symm.trans
                            (by assumption) : true = false)

private c0_subexpr! l0PostHdrInitSub from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private theorem and7_zero_of_mod8 (x : BitVec 64) (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]; exact h

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
private theorem l0_post_hdr_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mInit : Mem 64}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_l0_vsolv_work_bytes" bwenL0VsolvWorkBytesSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0)
    (hmInit : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) mInit)
    (hRetInit : ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → Q (0#64, ()) mInit)
    (hQ : ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
      wBs'.length = wBs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
      (rc = 1#64 → BwenL0VsolvBytesWitness pBs cBs wBs') →
      (BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → rc = 1#64) →
      Q (rc, ()) m') :
    wp Γ Q X (l0PostHdrInitSub probPtr plen cfgPtr clen workPtr wlen) mInit := by
  unfold l0PostHdrInitSub
  have hFailBranch : ∀ (hBad : clen.toNat < 24 ∨ (plen &&& 7#64) ≠ 0#64 ∨
      (clen &&& 7#64) ≠ 0#64 ∨ wlen.toNat < 168), Q (0#64, ()) mInit := by
    intro hBad
    refine hRetInit fun hC => ?_
    obtain ⟨pws, cws, _, hpws, hcws, _, _, _, _, _, _, _, _, hcB, h168, hwLe⟩ :=
      bwenL0VsolvCompletePre_dims hC
    have hpMod : plen.toNat % 8 = 0 := by
      have hl : pBs.length = 8 * pws.length := by rw [← hpws, bytes64_length_eq]
      omega
    have hcMod : clen.toNat % 8 = 0 := by omega
    rcases hBad with h | h | h | h
    · omega
    · exact h (and7_zero_of_mod8 plen hpMod)
    · exact h (and7_zero_of_mod8 clen hcMod)
    · omega
  sym =>
    fsteps_nogrp
    · tactic => exact hFailBranch (Or.inl (by assumption))
    · tactic => exact hFailBranch (Or.inr (Or.inl (by assumption)))
    · tactic => exact hFailBranch (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact hFailBranch (Or.inr (Or.inr (Or.inr (by assumption))))
    · ftactic =>
        have hprobAlign : (plen &&& 7#64) = 0#64 := by assumption
        have hwGe168 : 168 ≤ wBs.length := by
          have h1 : 168 ≤ wlen.toNat := by assumption
          omega
        have hcGe24 : 24 ≤ cBs.length := by
          have h1 : ¬(clen.toNat < 24) := by assumption
          omega
        have hcMod8 : cBs.length % 8 = 0 := by
          have h1 := toNat_mod8_of_and7 clen (by assumption); omega
        have hmNext : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
            bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
            bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mInit := by
          unfold OpaqueFrame at hmInit; exact sep_cast hmInit (by ac_rfl)
        exact (l0_post_temp_parse_wp (X := X) hParse hWorkBytes hValL0 hDfs rfl rfl rfl
          hpLen.symm hcLen.symm hwLen.symm hp60 hc60 hw60 hprobAlign
          hpNoWrap hwNoWrap hcNoWrap hwMod8 hwGe168 hcGe24 hcMod8 hmNext hQ)

/-- Arena `BWN1` parser WP proof for `bwen_l0_parse_prob_arena` (`<= std3`), reusing
`Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp` directly via definitional body equality! -/
public theorem bwen_l0_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0ParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_parse_prob_arena_body xs m Q X :=
  Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp Γ hSz

set_option maxRecDepth 2000 in
set_option maxHeartbeats 500000 in
/-- Master `hRun`-free arena `bwen_l0_verified_solve_arena` WP theorem (`<= std3`): guarantees
`rc = 1#64` directly from `BwenL0VsolvCompletePre` with ZERO pointer `NULL`/alignment checks! -/
public theorem bwen_l0_verified_solve_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_l0_vsolv_work_bytes" bwenL0VsolvWorkBytesSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec) :
    ∀ xs m Q X, bwenL0VerifiedSolveArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_verified_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
      hpNoWrap, hwNoWrap, hcNoWrap, hQ⟩
  unfold Func.wp bwen_l0_verified_solve_arena_body
  have hRet0Same : ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → Q (0#64, ()) mem :=
    fun hNo =>
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h) (fun hC => False.elim (hNo hC))
  have hFailW : wlen.toNat < 64 ∨ (wlen &&& 7#64) ≠ 0#64 → Q (0#64, ()) mem := by
    intro hBad
    refine hRet0Same fun hC => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h168, hwLe⟩ :=
      bwenL0VsolvCompletePre_dims hC
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw8, _, _⟩ :=
      bwenL0VsolvRelaxedCompletePre_unpack hC
    rcases hBad with hlt | hal
    · omega
    · exact hal (and7_zero_of_mod8 wlen (by omega))
  sym =>
    fsteps_nogrp
    · tactic => exact hFailW (Or.inl (by assumption))
    · tactic => exact hFailW (Or.inr (by assumption))
    · ftactic =>
        have hwGe64 : 64 ≤ wBs.length := by
          have h1 : ¬(wlen.toNat < 64) := by assumption
          omega
        have hwMod8 : wBs.length % 8 = 0 := by
          have h1 := toNat_mod8_of_and7 wlen (by assumption); omega
        obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ :
            ∃ hdr0 : List (BitVec 64), hdr0.length = 8 ∧
              bytes64 hdr0 = wBs.take 64 ∧
              bytes workPtr wBs =
                (array64 workPtr hdr0 ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
          obtain ⟨hw0, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr)
            (bs := wBs.take 64) (by simp [Nat.min_eq_left hwGe64]) (by simp; omega)
          refine ⟨hw0, by simp [Nat.min_eq_left hwGe64] at hL; exact hL, hB, ?_⟩
          rw [bytes_split_at workPtr wBs 64 hwGe64 (by omega), hA]
        rcases hdr0 with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6,
          _ | ⟨h7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhdr0L
        let hdr0 : List (BitVec 64) := [h0, h1, h2, h3, h4, h5, h6, h7]
        have hhdr0L : hdr0.length = 8 := rfl
        have hRet0Hdr : ∀ (hdr : List (BitVec 64)) (m0 : Mem 64),
            hdr.length = 8 →
            (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
              array64 workPtr hdr ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0 →
            ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → Q (0#64, ()) m0 := by
          intro hdr m0 hL hm0 hNo
          let wBs' := bytes64 hdr ++ wBs.drop 64
          have hlen' : wBs'.length = wBs.length := by
            dsimp only [wBs']; rw [List.length_append, bytes64_length_eq, hL, List.length_drop]
            omega
          have ht : wBs'.take 64 = bytes64 hdr := by
            dsimp only [wBs']
            have h64 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
            rw [← h64, List.take_left]
          refine hQ 0#64 wBs' m0 hlen' (Or.inl rfl) ?_ (fun h => by cases h)
            (fun hC => False.elim (hNo hC))
          have hsp := bytes_split_at workPtr wBs' 64 (by omega) (by omega)
          have hd : wBs'.drop 64 = wBs.drop 64 := by
            dsimp only [wBs']
            have h64 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
            rw [← h64, List.drop_left]
          rw [hsp, ht, hd, bytes_bytes64_eq_array64 workPtr hdr (by omega)]
          exact sep_cast hm0 (by ac_rfl)
        let Rh0 : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
        have hmH0 : (array64 workPtr hdr0 ⋆ OpaqueFrame Rh0) mem := by
          unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by ac_rfl)
        dsimp only [hdr0] at hmH0
        clear hm hRet0Same hFailW hHdrSplit
        let initHdr : List (BitVec 64) :=
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
        have hCont : ∀ mInit, (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) mInit →
            wp Γ Q X (l0PostHdrInitSub probPtr plen cfgPtr clen workPtr wlen) mInit := by
          intro mInit hmInit
          have hRetInit : ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → Q (0#64, ()) mInit :=
            fun hNo => hRet0Hdr initHdr mInit rfl (by
              unfold OpaqueFrame at hmInit; dsimp only [Rh0] at hmInit
              exact sep_cast hmInit (by ac_rfl)) hNo
          exact l0_post_hdr_init_wp hParse hWorkBytes hValL0 hDfs hpLen hcLen hwLen
            hp60 hc60 hw60 hpNoWrap hwNoWrap hcNoWrap hwMod8 hmInit hRetInit hQ
        clear hParse hWorkBytes hValL0 hDfs hQ hRet0Hdr hpLen hcLen hwLen hp60 hc60 hw60
          hpNoWrap hwNoWrap hcNoWrap hwGe64 hwMod8 hhdr0L
        sym =>
          fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep
          fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep
          fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep
          ftactic =>
            have hJ0 : ∀ mInit, (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) mInit → J () mInit :=
              fun mInit hmInit => hJ () mInit (hCont mInit hmInit)
            clear hJ hCont
            sym =>
              fsteps_nogrp
              tactic =>
                dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc

set_option maxHeartbeats 600000 in
/-- Thin C/ABI wrapper `bwen_l0_vsolv_solve_and_check_bytes` WP proof (`<= std3`), delegating to
`bwen_l0_verified_solve_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_l0_vsolv_solve_and_check_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_verified_solve_arena" bwenL0VerifiedSolveArenaSpec) :
    ∀ xs m Q X, bwenL0VsolvSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
      hpNoWrap, hwNoWrap, hcNoWrap, hQ⟩
  unfold Func.wp bwen_l0_vsolv_solve_and_check_bytes_body
  have hRet0Same :
      ¬AlignCompletePre probPtr plen cfgPtr clen workPtr wlen pBs cBs wBs.length →
      Q (0#64, ()) mem := fun hNoAlign =>
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
      (fun h1 h2 h3 h4 h5 h6 hC => False.elim (hNoAlign ⟨h1, h2, h3, h4, h5, h6, hC⟩))
      (fun ⟨ows, hows, hne0⟩ hrep _ =>
        False.elim (hne0 (Solver.SolveEntry.zero_hdr_word6_of_replicate hrep hows)))
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0Same fun ⟨_, _, h, _⟩ => h rfl
  by_cases hwLt64 : wlen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine hRet0Same fun ⟨_, _, _, _, _, _, hC⟩ => ?_
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h168, hwLe⟩ :=
          bwenL0VsolvCompletePre_dims hC
        omega
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0Same fun ⟨_, _, _, _, _, h, _⟩ => hwAl h
  replace hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hwGe64 : 64 ≤ wBs.length := by omega
  have hwMod8 : wBs.length % 8 = 0 := by have := mod8_of_or_and7 workPtr wlen hwAl; omega
  obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ :
      ∃ hdr0 : List (BitVec 64), hdr0.length = 8 ∧
        bytes64 hdr0 = wBs.take 64 ∧
        bytes workPtr wBs =
          (array64 workPtr hdr0 ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
    obtain ⟨hw0w, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr)
      (bs := wBs.take 64) (by simp [Nat.min_eq_left hwGe64]) (by simp; omega)
    refine ⟨hw0w, by simp [Nat.min_eq_left hwGe64] at hL; exact hL, hB, ?_⟩
    rw [bytes_split_at workPtr wBs 64 hwGe64 (by omega), hA]
  rcases hdr0 with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6,
    _ | ⟨h7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhdr0L
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hRet0Init : ∀ m',
      (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) m' →
      ¬AlignCompletePre probPtr plen cfgPtr clen workPtr wlen pBs cBs wBs.length →
      Q (0#64, ()) m' := by
    intro m' hm' hNoAlign
    unfold OpaqueFrame at hm'; dsimp only [Rh0] at hm'
    let wBs' := bytes64 initHdr ++ wBs.drop 64
    have hlen' : wBs'.length = wBs.length := by
      dsimp only [wBs', initHdr]; rw [List.length_append, bytes64_length_eq, List.length_drop]
      simp; omega
    have ht : wBs'.take 64 = bytes64 initHdr := by
      dsimp only [wBs']
      have h64 : (bytes64 initHdr).length = 64 := by rw [bytes64_length_eq]; rfl
      rw [← h64, List.take_left]
    refine hQ 0#64 wBs' m' hlen' (Or.inl rfl) ?_ (fun h => by cases h)
      (fun h1 h2 h3 h4 h5 h6 hC => False.elim (hNoAlign ⟨h1, h2, h3, h4, h5, h6, hC⟩))
      (fun ⟨ows, hows, hne0⟩ _ _ =>
        False.elim (hne0 (hdr_init_word6_zero (hdr := initHdr) rfl ht hows)))
    have hsp := bytes_split_at workPtr wBs' 64 (by omega) (by omega)
    have hd : wBs'.drop 64 = wBs.drop 64 := by
      dsimp only [wBs']
      have h64 : (bytes64 initHdr).length = 64 := by rw [bytes64_length_eq]; rfl
      rw [← h64, List.drop_left]
    rw [hsp, ht, hd, bytes_bytes64_eq_array64 workPtr initHdr (by decide)]
    exact sep_cast hm' (by ac_rfl)
  have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by ac_rfl)
  clear hRet0Same hHdrSplit
  by_cases hp0 : probPtr = 0#64
  · clear hm; subst hp0
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_ fun ⟨hpNe, _, _, _, _, _, _⟩ => hpNe rfl
        dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
  by_cases hc0 : cfgPtr = 0#64
  · clear hm; subst hc0
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_ fun ⟨_, hcNe, _, _, _, _, _⟩ => hcNe rfl
        dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
  by_cases hcLt24 : clen.toNat < 24
  · clear hm
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_ fun ⟨_, _, _, _, _, _, hC⟩ => ?_
        · dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcB, _, _⟩ :=
            bwenL0VsolvCompletePre_dims hC
          omega
  by_cases hpAl : ((probPtr ||| plen) &&& 7#64) ≠ 0#64
  · clear hm
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_ fun ⟨_, _, _, hpAl', _, _, _⟩ => hpAl hpAl'
        dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
  by_cases hcAl : ((cfgPtr ||| clen) &&& 7#64) ≠ 0#64
  · clear hm
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_ fun ⟨_, _, _, _, hcAl', _, _⟩ => hcAl hcAl'
        dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
  clear hmH0 hRet0Init
  replace hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
  replace hcAl : ((cfgPtr ||| clen) &&& 7#64) = 0#64 := Classical.not_not.mp hcAl
  sym =>
    fsteps
    ftactic =>
      exact head_wp_call (vs := (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())) rfl
        (hArena (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) mem _ X
          ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
            hpNoWrap, hwNoWrap, hcNoWrap,
            fun rc wBs' m' hL h01 hm' hWit hComp =>
              hQ rc wBs' m' hL h01 hm' hWit (fun _ _ _ _ _ _ hC => hComp hC)
                (fun _ _ hC => hComp hC)⟩)

#assert_std3 bwen_l0_parse_prob_arena_wp
#assert_std3 bwen_l0_verified_solve_arena_wp
#assert_std3 bwen_l0_vsolv_solve_and_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.SolveEntry
