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
2. Reuses `bwn1_probBuf_split` and `decodeProbWords_of_parsed_validated_eq` for `BWN1` parsing.
3. Calls `bwen_l0_vsolv_dfs_core` and packages the returned `beta_best` into
   `BwenL0VsolvBytesWitness` whenever `rc = 1#64`.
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
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers.Kit (bv64_addr_zero list_lt wp_jnz_f
  wp_jnz_t wp_ld_f64_eq wp_ld_i64_eq)
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry (bytes64_append bytes64_inj
  parsedProbLayout_buf_lens)

/-! ## 1. Pure Byte/Word Framing, Fixed-Length List Sets, & Work-Slab Split Helpers -/

private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

private def initOutHdr : List (BitVec 64) :=
  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]

private theorem le64_of_lt60 {n : Nat} (h : n < 2 ^ 60) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))

private theorem split4 {α : Type} {ws : List α} {k : Nat} (h : ws.length = k + 4) :
    ∃ a b c d tl, ws = a :: b :: c :: d :: tl ∧ tl.length = k := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
  · nomatch h
  · exact absurd h (Nat.ne_of_lt (Nat.lt_add_left k (by decide : 1 < 4)))
  · exact absurd h (Nat.ne_of_lt (Nat.lt_add_left k (by decide : 2 < 4)))
  · exact absurd h (Nat.ne_of_lt (Nat.lt_add_left k (by decide : 3 < 4)))
  · exact ⟨a, b, c, d, tl, rfl, Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))⟩

private theorem list_set8_eq (ws : List (BitVec 64)) (h : ws.length = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    ((((((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7) =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  obtain ⟨_, _, _, _, t1, rfl, h1⟩ := split4 (k := 4) h
  obtain ⟨_, _, _, _, t2, rfl, h2⟩ := split4 (k := 0) h1
  rw [List.eq_nil_of_length_eq_zero h2]; dsimp only [List.set]

private theorem list_set6_of_len8 (ws : List (BitVec 64)) (h : ws.length = 8)
    (v0 v1 v2 v3 v4 v5 : BitVec 64) :
    ((((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5) =
      [v0, v1, v2, v3, v4, v5, ws.getD 6 0#64, ws.getD 7 0#64] := by
  obtain ⟨_, _, _, _, t1, rfl, h1⟩ := split4 (k := 4) h
  obtain ⟨_, _, _, _, t2, rfl, h2⟩ := split4 (k := 0) h1
  rw [List.eq_nil_of_length_eq_zero h2]; dsimp only [List.set]; rfl

private theorem list_set20_eq (ws : List (BitVec 64)) (h : ws.length = 20)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : BitVec 64) :
    ((((((((((((((((((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set
      6 v6).set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13 v13).set
      14 v14).set 15 v15).set 16 v16).set 17 v17).set 18 v18).set 19 v19) =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18,
       v19] := by
  obtain ⟨_, _, _, _, t1, rfl, h1⟩ := split4 (k := 16) h
  obtain ⟨_, _, _, _, t2, rfl, h2⟩ := split4 (k := 12) h1
  obtain ⟨_, _, _, _, t3, rfl, h3⟩ := split4 (k := 8) h2
  obtain ⟨_, _, _, _, t4, rfl, h4⟩ := split4 (k := 4) h3
  obtain ⟨_, _, _, _, t5, rfl, h5⟩ := split4 (k := 0) h4
  rw [List.eq_nil_of_length_eq_zero h5]; dsimp only [List.set]

private theorem bytes64_take_eq : ∀ (ws : List (BitVec 64)) (k : Nat),
    bytes64 (ws.take k) = (bytes64 ws).take (8 * k)
  | [], _ => by simp [bytes64]
  | _, 0 => by simp [bytes64]
  | w :: tl, k + 1 => by
    change Int.toBytes 8 w.toInt ++ bytes64 (tl.take k) =
      (Int.toBytes 8 w.toInt ++ bytes64 tl).take (8 * (k + 1))
    have h8 : (Int.toBytes 8 w.toInt).length = 8 := by simp [Int.toBytes]
    have hle : (Int.toBytes 8 w.toInt).length ≤ 8 * (k + 1) := by
      rw [h8, Nat.mul_succ]; exact Nat.le_add_left 8 (8 * k)
    rw [List.take_append, h8, show 8 * (k + 1) - 8 = 8 * k by rw [Nat.mul_succ, Nat.add_sub_cancel],
      List.take_of_length_le hle, bytes64_take_eq tl k]

private theorem bytes_of_array_i8 (a : BitVec 64) (xs : List (BitVec 8))
    (h64 : xs.length ≤ 2 ^ 64) :
    array (t := i8) a xs = bytes a (xs.map UInt8.ofBitVec) := by
  rw [← FC.RegionBytes.byteArr_eq_bytes a _ (by rw [List.length_map]; exact h64)]
  dsimp only [FC.RegionBytes.byteArr]; rw [List.map_map]
  exact congrArg (array a) (List.map_id'' (fun _ => rfl) xs).symm

private theorem bytes_to_array64_of_mod8 {a : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64) :
    ∃ ws : List (BitVec 64), ws.length = bs.length / 8 ∧ bytes64 ws = bs ∧
      bytes a bs = array64 a ws := by
  have hmul : 8 * (bs.length / 8) = bs.length :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  obtain ⟨ws, hlen, hws⟩ := GrindCheckers.Common.exists_words64 (bs.length / 8) bs hmul.symm
  exact ⟨ws, hlen, hws, by
    rw [← hws, ← array64_eq_bytes a ws (by rw [hlen, hmul]; exact h64)]⟩

private theorem work_hdr_split {workPtr : BitVec 64} {wBs : List UInt8}
    (hwGe64 : 64 ≤ wBs.length) (hw64 : wBs.length ≤ 2 ^ 64) :
    ∃ hdr0 : List (BitVec 64), hdr0.length = 8 ∧
      bytes workPtr wBs = (array64 workPtr hdr0 ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
  have htkL : (wBs.take 64).length = 64 := List.length_take_of_le hwGe64
  obtain ⟨hw0, hL, _, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr) (bs := wBs.take 64)
    (by rw [htkL]) (by rw [htkL]; decide)
  exact ⟨hw0, by rw [htkL] at hL; exact hL,
    by rw [bytes_prefix workPtr wBs 64 hwGe64 hw64, hA]⟩

private theorem work_hdr_rejoin {workPtr : BitVec 64} {wBs : List UInt8} {hdr : List (BitVec 64)}
    (hwGe64 : 64 ≤ wBs.length) (hw64 : wBs.length ≤ 2 ^ 64) (hL : hdr.length = 8) :
    let wBs' := bytes64 hdr ++ wBs.drop 64
    wBs'.length = wBs.length ∧ wBs'.take 64 = bytes64 hdr ∧
    bytes workPtr wBs' = (array64 workPtr hdr ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
  intro wBs'
  have h64 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
  have hlen' : wBs'.length = wBs.length := by
    dsimp only [wBs']; rw [List.length_append, h64, List.length_drop]
    exact Nat.add_sub_of_le hwGe64
  refine ⟨hlen', by dsimp only [wBs']; rw [← h64, List.take_left], ?_⟩
  rw [bytes_append_split workPtr (bytes64 hdr) (wBs.drop 64) 64 h64 (hlen'.symm ▸ hw64),
    ← array64_eq_bytes workPtr hdr (by rw [hL]; decide)]

private theorem work_hdr_tmp_rejoin {workPtr : BitVec 64} {wBs : List UInt8}
    {hdr tmpP : List (BitVec 64)} (hwGe168 : 168 ≤ wBs.length) (hw64 : wBs.length ≤ 2 ^ 64)
    (hL : hdr.length = 8) (hTL : tmpP.length = 13) :
    let wBs' := bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168
    wBs'.length = wBs.length ∧
    bytes workPtr wBs' = (array64 workPtr hdr ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168)) := by
  intro wBs'
  have h1 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
  have h2 : (bytes64 tmpP).length = 104 := by rw [bytes64_length_eq, hTL]
  have hlen' : wBs'.length = wBs.length := by
    dsimp only [wBs']; rw [List.length_append, List.length_append, h1, h2, List.length_drop]
    exact Nat.add_sub_of_le hwGe168
  refine ⟨hlen', ?_⟩
  have h1Fit : (bytes64 hdr ++ (bytes64 tmpP ++ wBs.drop 168)).length ≤ 2 ^ 64 := by
    rw [← List.append_assoc]; change wBs'.length ≤ 2 ^ 64; rw [hlen']; exact hw64
  have htail64 : (bytes64 tmpP ++ wBs.drop 168).length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ _) (List.length_append ▸ h1Fit)
  dsimp only [wBs']
  rw [List.append_assoc,
    bytes_append_split workPtr (bytes64 hdr) _ 64 h1 h1Fit,
    bytes_append_split (workPtr + 64#64) (bytes64 tmpP) _ 104 h2 htail64,
    ← array64_eq_bytes workPtr hdr (by rw [hL]; decide),
    ← array64_eq_bytes (workPtr + 64#64) tmpP (by rw [hTL]; decide),
    BitVec.add_assoc, show (64#64 : BitVec 64) + BitVec.ofNat 64 104 = 168#64 from rfl]
  ac_rfl

private theorem bwenL0VsolvWorkBytes_ge_168 {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0VsolvMaxP) :
    168 ≤ bwenL0VsolvWorkBytes n p := by
  rw [bwenL0VsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM]
  have h0 : 168 ≤ bwenOutHdrBytes + p * 8 + bwenAlign8 104 :=
    Nat.add_le_add_right (Nat.le_add_right 64 (p * 8)) 104
  exact Nat.le_trans h0 (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))))

private theorem hdr_init_word6_zero {wBs' : List UInt8} {ows hdr : List (BitVec 64)}
    (h6 : hdr.getD 6 0#64 = 0#64)
    (htake : wBs'.take bwenOutHdrBytes = bytes64 hdr)
    (hows : bytes64 ows = wBs'.take bwenOutHdrBytes) :
    ows.getD 6 0#64 = 0#64 :=
  bytes64_inj (hows.trans htake) ▸ h6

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
    rw [← hcws, bytes64_length_eq, hcLen, Nat.mul_add, Nat.mul_comm 8 P.p]
  exact ⟨pws, cws, P, hpws, hcws, hdec, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hL0.2.2.1, hd.2.1, hd.2.2.1, hcLen, hcBsL,
    bwenL0VsolvWorkBytes_ge_168 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hL0.2.2.1, hwLe⟩

private theorem list_take_drop_take {α : Type} (xs : List α) (a b : Nat) :
    xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
  rw [← List.take_append_drop a (xs.take (a + b)), List.take_take,
    Nat.min_eq_left (Nat.le_add_right a b), List.drop_take, Nat.add_sub_cancel_left]

/-- Carves the full `bwen_l0_vsolv_solve_and_check_bytes` work slab into header, `beta_best`,
`BwenProb`, `BwenL0VsolvState`, `work_2n`, `beta_cand`, `theta_cand`, `r_cand`, `cur_assign`,
`stack_buf`, and tail — and rejoins any updated contents back into `bytes workPtr wBs'`. -/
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
  have hw64 : wBs.length ≤ 2 ^ 64 := le64_of_lt60 hw60
  have hEndLe : oEnd ≤ wBs.length := by
    dsimp only [oEnd, oStk, oCur, oRCand, oTCand, oBCand, oW2n, oSt, oProb, oBeta, stride]
    rw [← bwenL0VsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM]; exact hwLe
  have hoStkLe : oStk ≤ wBs.length := Nat.le_trans (Nat.le_add_right _ _) hEndLe
  have hoCurLe : oCur ≤ wBs.length := Nat.le_trans (Nat.le_add_right _ _) hoStkLe
  obtain ⟨wWs, _, hwBytes, _⟩ := bytes_to_array64_of_mod8 (a := workPtr) hwMod hw64
  have hEq1 : 8 * 8 = oBeta := rfl
  have hEq2 : 8 * (8 + p) = oProb := by
    dsimp only [oProb, oBeta, bwenOutHdrBytes]; rw [Nat.mul_add, Nat.mul_comm 8 p]
  have hEq3 : 8 * (8 + p + 13) = oSt := by rw [Nat.mul_add, hEq2]; rfl
  have hEq4 : 8 * (8 + p + 13 + 20) = oW2n := by rw [Nat.mul_add, hEq3]; rfl
  have hEq5 : 8 * (8 + p + 13 + 20 + 2 * n) = oBCand := by
    rw [Nat.mul_add, hEq4, Nat.mul_comm 8 (2 * n)]
  have hEq6 : 8 * (8 + p + 13 + 20 + 2 * n + p) = oTCand := by
    rw [Nat.mul_add, hEq5, Nat.mul_comm 8 p]
  have hEq7 : 8 * (8 + p + 13 + 20 + 2 * n + p + n) = oRCand := by
    rw [Nat.mul_add, hEq6, Nat.mul_comm 8 n]
  have hoCur8 : 8 * (8 + p + 13 + 20 + 2 * n + p + n + n) = oCur := by
    rw [Nat.mul_add, hEq7, Nat.mul_comm 8 n]
  let tailBs := wBs.drop oEnd
  have htailL : tailBs.length = wBs.length - oEnd := List.length_drop
  have hA1 : workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride =
      workPtr + BitVec.ofNat 64 oStk := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA2 : workPtr + BitVec.ofNat 64 oStk + BitVec.ofNat 64 ((p + 2) * stride) =
      workPtr + BitVec.ofNat 64 oEnd := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hBuild : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : List (BitVec 64)) (c s : List (BitVec 8)),
      a0.length = 8 → a1.length = p → a2.length = 13 → a3.length = 20 →
      a4.length = 2 * n → a5.length = p → a6.length = n → a7.length = n →
      c.length = stride → s.length = (p + 2) * stride →
      let wBs' := bytes64 (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7) ++
        c.map UInt8.ofBitVec ++ s.map UInt8.ofBitVec ++ tailBs
      wBs'.length = wBs.length ∧
      wBs'.take bwenOutHdrBytes = bytes64 a0 ∧
      (wBs'.drop bwenOutHdrBytes).take (8 * p) = bytes64 a1 ∧
      bytes workPtr wBs' =
        (array64 workPtr a0 ⋆
          array64 (workPtr + BitVec.ofNat 64 oBeta) a1 ⋆
          array64 (workPtr + BitVec.ofNat 64 oProb) a2 ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) a3 ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) a4 ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) a5 ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) a6 ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) a7 ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) c ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) s ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 c s ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hc hs
    let prefWs := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7
    let cB := c.map UInt8.ofBitVec
    let sB := s.map UInt8.ofBitVec
    intro wBs'
    have hwBs'Def : wBs' = bytes64 prefWs ++ cB ++ sB ++ tailBs := rfl
    have hprefW : prefWs.length = 8 + p + 13 + 20 + 2 * n + p + n + n := by
      dsimp only [prefWs]; simp only [List.length_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    have hprefL : (bytes64 prefWs).length = oCur := by
      rw [bytes64_length_eq, hprefW]; exact hoCur8
    have hcBL : cB.length = stride := by rw [List.length_map, hc]
    have hsBL : sB.length = (p + 2) * stride := by rw [List.length_map, hs]
    have hlen' : wBs'.length = wBs.length := by
      rw [hwBs'Def]; simp only [List.length_append, hprefL, hcBL, hsBL, htailL]
      exact Nat.add_sub_of_le hEndLe
    have hhB : (bytes64 a0).length = bwenOutHdrBytes := by rw [bytes64_length_eq, ha0]; rfl
    have hbB : (bytes64 a1).length = 8 * p := by rw [bytes64_length_eq, ha1]
    refine ⟨hlen', ?_, ?_, ?_⟩
    · dsimp only [wBs']; simp only [bytes64_append, List.append_assoc]
      rw [← hhB, List.take_left]
    · dsimp only [wBs']; simp only [bytes64_append, List.append_assoc]
      rw [← hhB, List.drop_left, ← hbB, List.take_left]
    · have h1Fit : (bytes64 prefWs ++ (cB ++ (sB ++ tailBs))).length ≤ 2 ^ 64 := by
        rw [← List.append_assoc, ← List.append_assoc, ← hwBs'Def, hlen']; exact hw64
      have h2Fit : (cB ++ (sB ++ tailBs)).length ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.le_add_left _ _) (List.length_append ▸ h1Fit)
      have h3Fit : (sB ++ tailBs).length ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.le_add_left _ _) (List.length_append ▸ h2Fit)
      have hpref64 : 8 * prefWs.length ≤ 2 ^ 64 := by
        rw [← bytes64_length_eq, hprefL]; exact Nat.le_trans hoCurLe hw64
      have hc64 : c.length ≤ 2 ^ 64 := by
        rw [← List.length_map (f := UInt8.ofBitVec)]
        exact Nat.le_trans (Nat.le_add_right _ _) (List.length_append ▸ h2Fit)
      have hs64 : s.length ≤ 2 ^ 64 := by
        rw [← List.length_map (f := UInt8.ofBitVec)]
        exact Nat.le_trans (Nat.le_add_right _ _) (List.length_append ▸ h3Fit)
      change bytes workPtr (bytes64 prefWs ++ cB ++ sB ++ tailBs) = _
      rw [List.append_assoc (bytes64 prefWs), List.append_assoc (bytes64 prefWs),
        List.append_assoc cB,
        bytes_append_split workPtr (bytes64 prefWs) _ oCur hprefL h1Fit,
        bytes_append_split (workPtr + BitVec.ofNat 64 oCur) cB _ stride hcBL h2Fit, hA1,
        bytes_append_split (workPtr + BitVec.ofNat 64 oStk) sB _ ((p + 2) * stride) hsBL h3Fit,
        hA2, ← array64_eq_bytes workPtr prefWs hpref64,
        ← bytes_of_array_i8 _ c hc64, ← bytes_of_array_i8 _ s hs64]
      dsimp only [prefWs]
      repeat rw [array64_append]
      simp only [List.length_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6,
        hEq1, hEq2, hEq3, hEq4, hEq5, hEq6, hEq7]
      ac_rfl
  let hdrWs := wWs.take 8; let r1 := wWs.drop 8
  let betaWs := r1.take p; let r2 := r1.drop p
  let probWs := r2.take 13; let r3 := r2.drop 13
  let stWs := r3.take 20; let r4 := r3.drop 20
  let w2nWs := r4.take (2 * n); let r5 := r4.drop (2 * n)
  let bcWs := r5.take p; let r6 := r5.drop p
  let tcWs := r6.take n; let r7 := r6.drop n
  let rcWs := r7.take n
  let curBytes := (wBs.drop oCur).take stride
  let stkBytes := (wBs.drop oStk).take ((p + 2) * stride)
  let curBs := curBytes.map UInt8.toBitVec
  let stkBs := stkBytes.map UInt8.toBitVec
  have hSumLe : 8 + (p + (13 + (20 + (2 * n + (p + (n + n)))))) ≤ wWs.length := by
    have h8w : 8 * (8 + (p + (13 + (20 + (2 * n + (p + (n + n))))))) ≤ 8 * wWs.length := by
      have hbw : 8 * wWs.length = wBs.length := by rw [← bytes64_length_eq, hwBytes]
      have ha : 8 + (p + (13 + (20 + (2 * n + (p + (n + n)))))) =
          8 + p + 13 + 20 + 2 * n + p + n + n := by ac_rfl
      rw [ha, hoCur8, hbw]; exact hoCurLe
    exact Nat.le_of_mul_le_mul_left h8w (by decide : 0 < 8)
  have h1Le : p + (13 + (20 + (2 * n + (p + (n + n))))) ≤ r1.length :=
    List.length_drop ▸ Nat.le_sub_of_add_le' hSumLe
  have h2Le : 13 + (20 + (2 * n + (p + (n + n)))) ≤ r2.length :=
    List.length_drop ▸ Nat.le_sub_of_add_le' h1Le
  have h3Le : 20 + (2 * n + (p + (n + n))) ≤ r3.length :=
    List.length_drop ▸ Nat.le_sub_of_add_le' h2Le
  have h4Le : 2 * n + (p + (n + n)) ≤ r4.length :=
    List.length_drop ▸ Nat.le_sub_of_add_le' h3Le
  have h5Le : p + (n + n) ≤ r5.length := List.length_drop ▸ Nat.le_sub_of_add_le' h4Le
  have h6Le : n + n ≤ r6.length := List.length_drop ▸ Nat.le_sub_of_add_le' h5Le
  have h7Le : n ≤ r7.length := List.length_drop ▸ Nat.le_sub_of_add_le' h6Le
  have hhdrL : hdrWs.length = 8 :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hSumLe)
  have hbetaL : betaWs.length = p :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h1Le)
  have hprobL : probWs.length = 13 :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h2Le)
  have hstL : stWs.length = 20 :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h3Le)
  have hw2nL : w2nWs.length = 2 * n :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h4Le)
  have hbcL : bcWs.length = p :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h5Le)
  have htcL : tcWs.length = n :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h6Le)
  have hrcL : rcWs.length = n := List.length_take_of_le h7Le
  have hcurL : curBs.length = stride := by
    dsimp only [curBs, curBytes]; rw [List.length_map, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hoStkLe)
  have hstkL : stkBs.length = (p + 2) * stride := by
    dsimp only [stkBs, stkBytes]; rw [List.length_map, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hEndLe)
  have hwBsId : bytes64 (hdrWs ++ betaWs ++ probWs ++ stWs ++ w2nWs ++ bcWs ++ tcWs ++ rcWs) ++
      curBs.map UInt8.ofBitVec ++ stkBs.map UInt8.ofBitVec ++ tailBs = wBs := by
    have hJoin : hdrWs ++ betaWs ++ probWs ++ stWs ++ w2nWs ++ bcWs ++ tcWs ++ rcWs =
        wWs.take (8 + p + 13 + 20 + 2 * n + p + n + n) := by
      dsimp only [hdrWs, betaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs,
        r1, r2, r3, r4, r5, r6, r7]
      simp only [List.drop_drop]
      repeat rw [list_take_drop_take]
    have h1 : bytes64 (wWs.take (8 + p + 13 + 20 + 2 * n + p + n + n)) = wBs.take oCur := by
      rw [bytes64_take_eq, hwBytes, hoCur8]
    have hcMap : curBs.map UInt8.ofBitVec = curBytes := by
      dsimp only [curBs]; rw [List.map_map]; exact List.map_id'' (fun _ => rfl) curBytes
    have hsMap : stkBs.map UInt8.ofBitVec = stkBytes := by
      dsimp only [stkBs]; rw [List.map_map]; exact List.map_id'' (fun _ => rfl) stkBytes
    rw [hJoin, h1, hcMap, hsMap]
    dsimp only [curBytes, stkBytes, tailBs, oStk, oEnd]
    rw [list_take_drop_take, list_take_drop_take, List.take_append_drop]
  refine ⟨hdrWs, betaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs, curBs, stkBs, tailBs,
    hhdrL, hbetaL, hprobL, hstL, hw2nL, hbcL, htcL, hrcL, hcurL, hstkL, htailL, ?_, ?_⟩
  · have hF := (hBuild hdrWs betaWs probWs stWs w2nWs bcWs tcWs rcWs curBs stkBs
      hhdrL hbetaL hprobL hstL hw2nL hbcL htcL hrcL hcurL hstkL).2.2.2
    rwa [hwBsId] at hF
  · intro hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk'
      hh' hb' hp' hst' hw2' hbc' htc' hrc' hcur' hstk'
    exact ⟨_, hBuild hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk'
      hh' hb' hp' hst' hw2' hbc' htc' hrc' hcur' hstk'⟩

private noncomputable def bwenProbStruct_ofWords (ws : List (BitVec 64)) : BwenProbStruct :=
  { n := ws.getD 0 0#64, p := ws.getD 1 0#64, nGroups := ws.getD 2 0#64,
    pX := ws.getD 3 0#64, pY := ws.getD 4 0#64, pLamPos := ws.getD 5 0#64,
    pLamNeg := ws.getD 6 0#64, pRho := ws.getD 7 0#64, pLo := ws.getD 8 0#64,
    pHi := ws.getD 9 0#64, pGroupPtr := ws.getD 10 0#64,
    pGroupKind := ws.getD 11 0#64, pGroupW := ws.getD 12 0#64 }

private theorem bwenProbStruct_ofWords_toWords (ws : List (BitVec 64)) (h : ws.length = 13) :
    (bwenProbStruct_ofWords ws).toWords = ws := by
  obtain ⟨_, _, _, _, t1, rfl, h1⟩ := split4 (k := 9) h
  obtain ⟨_, _, _, _, t2, rfl, h2⟩ := split4 (k := 5) h1
  obtain ⟨_, _, _, _, t3, rfl, h3⟩ := split4 (k := 1) h2
  rcases t3 with _ | ⟨_, tl⟩
  · nomatch h3
  · rw [List.eq_nil_of_length_eq_zero (Nat.succ.inj h3)]; rfl

private theorem and7_zero_of_mod8 (x : BitVec 64) (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem toNat_24_add_mul8 {p : BitVec 64} (hp : p.toNat ≤ l0VsolvMaxP) :
    (24#64 + p * 8#64).toNat = 24 + p.toNat * 8 := by
  have hp8 : (p * 8#64).toNat = p.toNat * 8 := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp) (by decide))]
  rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, hp8,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp) 24) (by decide))]

private theorem valid_dims_of_l0WorkBytes_ne_zero {n p : Nat}
    (h : bwenL0VsolvWorkBytes n p ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ l0VsolvMaxP :=
  ⟨Nat.pos_of_ne_zero fun h0 => h (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inl h0)),
   Nat.not_lt.mp fun hgt =>
     h (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))),
   Nat.pos_of_ne_zero fun h0 => h (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h0))),
   Nat.not_lt.mp fun hgt =>
     h (bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr hgt))))⟩

private theorem cws_fit64 {m p : Nat} (hm : m = 3 + p) (hp : p ≤ l0VsolvMaxP) :
    8 * m ≤ 2 ^ 64 :=
  hm ▸ Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp 3)) (by decide)

private theorem app9_congr {α : Type}
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → α)
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 : BitVec 64}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5)
    (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) :
    f a1 a2 a3 a4 a5 a6 a7 a8 a9 = f b1 b2 b3 b4 b5 b6 b7 b8 b9 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

/-! ## 2. Structural Sub-AST Slices (`5` Total) & Thin WP Helpers -/

private theorem hdr_slot_addr (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64 = base + BitVec.ofNat 64 (8 * i) :=
  BitVec.add_zero _

private theorem wp_st_i64_len {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (n i : Nat)
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hlen : xs.length = n) (hi : i < n)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → (xs.set i v.val).length = n →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val (hlen ▸ hi) hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst) (by rw [List.length_set, hlen])⟩

private theorem wp_st_f64_len {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (n i : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hlen : xs.length = n) (hi : i < n)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → (xs.set i v.val).length = n →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val (hlen ▸ hi) hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst) (by rw [List.length_set, hlen])⟩

private theorem wp_st_i64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private c0_subexpr_slice! l0EntrySlice from bwen_l0_verified_solve_arena_body at [] cut
  [k at [to_jnz 2, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! l0HdrTempSlice from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0] cut
  [k at [to_jnz 4, jnzF,
         to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
         to_group 1, body 0, to_group 1, body 0,
         to_call "bwen_l0_vsolv_work_bytes", callSkip 1, to_jnz 3, jnzF,
         to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0,
         to_group 1]]

private c0_subexpr_slice! l0Parse2Slice from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 4, jnzF,
   to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_l0_vsolv_work_bytes", callSkip 1, to_jnz 3, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0,
   to_group 1] cut
  [k at [entry, to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
         to_call "bwen_l0_vsolv_validate_prob", callSkip 1, to_jnz 1, jnzT]]

private c0_subexpr_slice! l0PostValSlice from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 4, jnzF,
   to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_l0_vsolv_work_bytes", callSkip 1, to_jnz 3, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0,
   to_group 1, entry, to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_validate_prob", callSkip 1, to_jnz 1, jnzT] cut
  [k at [to_call "bwen_l0_vsolv_dfs_core", callSkip 1]]

private c0_subexpr! l0EpilogueSub from bwen_l0_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 4, jnzF,
   to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_l0_vsolv_work_bytes", callSkip 1, to_jnz 3, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0,
   to_group 1, entry, to_call "bwen_l0_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_dfs_core", callSkip 1]

private theorem l0_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr stPtr : BitVec 64} {hdrW : List (BitVec 64)} {okD : Bool}
    {stF : BwenL0VsolvStateStruct} {Rfin : Mem 64 → Prop} {mF : Mem 64}
    (hhL : hdrW.length = 8)
    (hmF : (array64 workPtr hdrW ⋆ BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) mF)
    (hQ : ∀ (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, stF.bestPHi, stF.maxGapHi,
         stF.cert.errCode, stF.nodesExplored, hdrW.getD 6 0#64, hdrW.getD 7 0#64]
      (array64 workPtr hdrOut ⋆ BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) m' →
      Q (rc, ()) m') :
    wp Γ Q X (l0EpilogueSub workPtr stPtr okD) mF := by
  unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords at hmF
  simp only [List.cons_append, List.nil_append] at hmF
  dsimp only [l0EpilogueSub]
  c0_hstep
  have hAfterTern : J (if okD then 1#64 else 0#64, ()) mF := by
    apply hJ (if okD then 1#64 else 0#64, ()) mF
    have hmF' : (array64 workPtr hdrW ⋆
        (array64 stPtr [stF.cert.D_lo, stF.cert.P_hi, stF.cert.gap_hi, stF.cert.rad_hi,
          stF.cert.tmp_lo, stF.cert.tmp_hi, stF.cert.certified, stF.cert.screenedCount,
          stF.cert.errCode, stF.pBetaBest, stF.pBetaCand, stF.pThetaCand, stF.pRCand,
          stF.pWork2n, stF.pCurAssign, stF.pStackBuf, stF.bestPHi, stF.minDLo,
          stF.maxGapHi, stF.nodesExplored] ⋆ OpaqueFrame Rfin)) mF := fperm% hmF
    fsteps_straight; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 0 hmF' (hdr_slot_addr _ 0) hhL (by decide) fun _ hm1 h1 => ?_
    fsteps_straight; clear Jw hJw
    refine wp_ld_f64_eq stPtr _ 17 stF.minDLo (fperm% hm1) rfl (list_lt 20 rfl (by decide)) rfl ?_
    fsteps_straight; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
    refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
    refine wp_st_i64_len 8 1 hm1 (hdr_slot_addr _ 1) h1 (by decide) fun _ hm2 h2 => ?_
    fsteps_straight; clear J2 hJ2 J1 hJ1
    refine wp_ld_f64_eq stPtr _ 16 stF.bestPHi (fperm% hm2) rfl (list_lt 20 rfl (by decide)) rfl ?_
    fsteps_straight; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
    refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
    refine wp_st_i64_len 8 2 hm2 (hdr_slot_addr _ 2) h2 (by decide) fun _ hm3 h3 => ?_
    fsteps_straight; clear J2 hJ2 J1 hJ1
    refine wp_ld_f64_eq stPtr _ 18 stF.maxGapHi (fperm% hm3) rfl (list_lt 20 rfl (by decide)) rfl ?_
    fsteps_straight; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
    refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
    refine wp_st_i64_len 8 3 hm3 (hdr_slot_addr _ 3) h3 (by decide) fun _ hm4 h4 => ?_
    fsteps_straight; clear J2 hJ2 J1 hJ1
    refine wp_ld_i64_eq stPtr _ 8 stF.cert.errCode (fperm% hm4) rfl
      (list_lt 20 rfl (by decide)) rfl ?_
    fsteps_straight; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 4 hm4 (hdr_slot_addr _ 4) h4 (by decide) fun _ hm5 h5 => ?_
    fsteps_straight; clear Jw hJw
    refine wp_ld_i64_eq stPtr _ 19 stF.nodesExplored (fperm% hm5) rfl
      (list_lt 20 rfl (by decide)) rfl ?_
    fsteps_straight; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 5 hm5 (hdr_slot_addr _ 5) h5 (by decide) fun m6 hm6 _ => ?_
    dsimp only [Arg.val] at hm6; rw [list_set6_of_len8 hdrW hhL] at hm6
    fsteps_straight; clear Jw hJw
    have hm6' : (array64 workPtr [if okD then 1#64 else 0#64, stF.minDLo, stF.bestPHi,
        stF.maxGapHi, stF.cert.errCode, stF.nodesExplored, hdrW.getD 6 0#64, hdrW.getD 7 0#64] ⋆
        BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) m6 := by
      unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords
      exact fperm% hm6
    c0_hstep
    have hRet : J (if okD then 1#64 else 0#64, ()) m6 := by
      apply hJ (if okD then 1#64 else 0#64, ()) m6
      fsteps_straight; exact hQ m6 hm6'
    clear hJ
    cases okD
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hRet
    · refine wp_jnz_t rfl ?_; fsteps_straight; exact hRet
  clear hJ
  cases okD
  · refine wp_jnz_f rfl ?_; fsteps_straight; exact hAfterTern
  · refine wp_jnz_t rfl ?_; fsteps_straight; exact hAfterTern

private theorem l0_post_val_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr w2nPtr
      bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {stW lam0Ws betaW w2nW bcW tcW rcW : List (BitVec 64)} {curB stkB : List (BitVec 8)}
    {Rf : Mem 64 → Prop} {m2 : Mem 64}
    {k : Val .bool → Expr Val Cont [i64]}
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0ValidProb P lam0)
    (hstL : stW.length = 20) (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hbL : betaW.length = P.p) (hw2L : w2nW.length = 2 * P.n)
    (hbcL : bcW.length = P.p) (htcL : tcW.length = P.n) (hrcL : rcW.length = P.n)
    (hcurL : curB.length = bwenAlign8 P.p) (hstkL : stkB.length = (P.p + 2) * bwenAlign8 P.p)
    (hm2 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆ array64 stPtr stW ⋆
      array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
      array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      OpaqueFrame Rf) m2)
    (hk : ∀ (okD : Bool) (stF : BwenL0VsolvStateStruct) (sbF : L0VsolvBufs) (mF : Mem 64),
      L0VsolvBufsWf P.n P.p sbF →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0VsolvStateMem stPtr stF ⋆
        array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
        array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
        array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
        array (t := i8) stackBufPtr sbF.stackBs ⋆ OpaqueFrame Rf) mF →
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
      wp Γ Q X (k okD) mF) :
    wp Γ Q X (l0PostValSlice tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr
      w2nPtr bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr k) m2 := by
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
      array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆
      array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆ OpaqueFrame Rf
  have hm2St : (array64 stPtr stW ⋆ OpaqueFrame Rst) m2 := by
    unfold OpaqueFrame; dsimp only [Rst]; exact fperm% hm2
  clear hm2
  dsimp only [l0PostValSlice]; fsteps_straight
  refine wp_st_f64_len 20 0 hm2St (bv64_addr_zero _) hstL (by decide) fun _ hm0 h0 => ?_
  fsteps_straight; refine wp_st_f64_len 20 1 hm0 rfl h0 (by decide) fun _ hm1 h1 => ?_
  fsteps_straight; refine wp_st_f64_len 20 2 hm1 rfl h1 (by decide) fun _ hm2 h2 => ?_
  fsteps_straight; refine wp_st_f64_len 20 3 hm2 rfl h2 (by decide) fun _ hm3 h3 => ?_
  fsteps_straight; refine wp_st_f64_len 20 4 hm3 rfl h3 (by decide) fun _ hm4 h4 => ?_
  fsteps_straight; refine wp_st_f64_len 20 5 hm4 rfl h4 (by decide) fun _ hm5 h5 => ?_
  fsteps_straight; refine wp_st_i64_len 20 6 hm5 rfl h5 (by decide) fun _ hm6 h6 => ?_
  fsteps_straight; refine wp_st_i64_len 20 7 hm6 rfl h6 (by decide) fun _ hm7 h7 => ?_
  fsteps_straight; refine wp_st_i64_len 20 8 hm7 rfl h7 (by decide) fun _ hm8 h8 => ?_
  fsteps_straight; refine wp_st_i64_len 20 9 hm8 rfl h8 (by decide) fun _ hm9 h9 => ?_
  fsteps_straight; refine wp_st_i64_len 20 10 hm9 rfl h9 (by decide) fun _ hm10 h10 => ?_
  fsteps_straight; refine wp_st_i64_len 20 11 hm10 rfl h10 (by decide) fun _ hm11 h11 => ?_
  fsteps_straight; refine wp_st_i64_len 20 12 hm11 rfl h11 (by decide) fun _ hm12 h12 => ?_
  fsteps_straight; refine wp_st_i64_len 20 13 hm12 rfl h12 (by decide) fun _ hm13 h13 => ?_
  fsteps_straight; refine wp_st_i64_len 20 14 hm13 rfl h13 (by decide) fun _ hm14 h14 => ?_
  fsteps_straight; refine wp_st_i64_len 20 15 hm14 rfl h14 (by decide) fun _ hm15 h15 => ?_
  fsteps_straight; refine wp_st_f64_len 20 16 hm15 rfl h15 (by decide) fun _ hm16 h16 => ?_
  fsteps_straight; refine wp_st_f64_len 20 17 hm16 rfl h16 (by decide) fun _ hm17 h17 => ?_
  fsteps_straight; refine wp_st_f64_len 20 18 hm17 rfl h17 (by decide) fun _ hm18 h18 => ?_
  fsteps_straight; refine wp_st_i64_len 20 19 hm18 rfl h18 (by decide) fun m19 hm19 _ => ?_
  dsimp only [Arg.val] at hm19; rw [list_set20_eq stW hstL] at hm19; fsteps_straight
  have hmDfs : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stInit sbInit ⋆ OpaqueFrame Rf) m19 := by
    have h1 : (BwenL0VsolvStateMem stPtr stInit ⋆ OpaqueFrame Rst) m19 := by
      unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords
      exact hm19
    unfold OpaqueFrame at h1; dsimp only [Rst] at h1
    unfold L0VsolvStateMem; dsimp only [stInit, sbInit]; exact fperm% h1
  refine head_wp_call (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ())) rfl
    (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ()) m19 _ X
      ⟨ps2, pb2, P, lam0, lam0Ws, stInit, sbInit, OpaqueFrame Rf,
        hmDfs, hValP, hL0P, ⟨hbL, hbcL, htcL, hrcL, hw2L, hcurL, hstkL⟩, hlam0L, hlamVal,
        htolF, htolNN, fun okD stF sbF mF hWfF hPtF hmF hokD hDfsComp => ?_⟩)
  unfold L0VsolvStateMem at hmF
  rw [hPtF.1, hPtF.2.1, hPtF.2.2.1, hPtF.2.2.2.1, hPtF.2.2.2.2.1,
    hPtF.2.2.2.2.2.1, hPtF.2.2.2.2.2.2] at hmF
  dsimp only [stInit] at hmF
  exact hk okD stF sbF mF hWfF (fperm% hmF) hokD hDfsComp

private theorem l0_parse2_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen workPtr lam0Ptr probPtrW : BitVec 64}
    {n p wLen : Nat} {pBs : List UInt8}
    {pws1 cws lam0Ws hdrW probW : List (BitVec 64)}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    {k : Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hprobAlign : (plen &&& 7#64) = 0#64)
    (hprobPtrWNe0 : probPtrW ≠ 0#64) (hlam0PtrNe0 : lam0Ptr ≠ 0#64)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : (pws1.getD 2 0#64).toNat = n) (hpEq1 : (pws1.getD 3 0#64).toNat = p)
    (hLam0Eq : lam0Ws = cws.drop 3) (hhL : hdrW.length = 8)
    (hlam0L : lam0Ws.length = p) (hpL : probW.length = 13)
    (hm0 : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr hdrW ⋆ OpaqueFrame Rrest) m0)
    (hFail : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64),
      prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr (hdrW.set 4 1#64) ⋆
        array64 probPtrW prob' ⋆ OpaqueFrame Rrest) m1 →
      ¬BwenL0VsolvRelaxedCompletePre pBs (bytes64 cws) wLen →
      Q (0#64, ()) m1)
    (hOk : ∀ (pws2 : List (BitVec 64)) (ps2 : BwenProbStruct) (pb2 : ProbBufs)
      (P : UnifiedProb) (lam0 : RVec P.p) (Rtail : Mem 64 → Prop) (m2 : Mem 64),
      bytes64 pws2 = pBs → ParsedProbLayout probPtr pws2 ps2 pb2 →
      ValidatedProb ps2 pb2 P → L0ValidProb P lam0 → P.n = n → P.p = p →
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
      (∀ {Rf : Mem 64 → Prop} {m : Mem 64},
        (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
        (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m) →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrW ⋆ Rtail ⋆ OpaqueFrame Rrest) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X (l0Parse2Slice probPtr plen workPtr lam0Ptr probPtrW k) m0 := by
  let Rslab : Mem 64 → Prop :=
    array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rrest
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    unfold OpaqueFrame; dsimp only [Rslab]; exact fperm% hm0
  clear hm0
  dsimp only [l0Parse2Slice]
  c0_hstep
  have hJbad : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64),
      prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rslab) m1 →
      ¬BwenL0VsolvRelaxedCompletePre pBs (bytes64 cws) wLen → J () m1 := by
    intro prob' m1 hp' hm1 hNoComp
    unfold OpaqueFrame at hm1; dsimp only [Rslab] at hm1
    let Rjb : Mem 64 → Prop :=
      bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rrest
    have hm1Pack : (array64 workPtr hdrW ⋆ OpaqueFrame Rjb) m1 := by
      unfold OpaqueFrame; dsimp only [Rjb] at *; exact fperm% hm1
    clear hm1
    apply hJ () m1; fsteps_straight
    refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_at 4 hm1Pack (hdr_slot_addr _ 4) (list_lt 8 hhL (by decide)) fun m2 hm2 => ?_
    fsteps_straight; clear Jw hJw; dsimp only [Arg.val] at hm2
    refine hFail prob' m2 hp' ?_ hNoComp
    unfold OpaqueFrame at hm2; dsimp only [Rjb] at hm2; exact fperm% hm2
  clear hJ
  fsteps_straight
  refine head_wp_call (vs := (probPtr, plen, probPtrW, ())) rfl
    (hParse (probPtr, plen, probPtrW, ()) m0 _ X
      ⟨pBs, bwenProbStruct_ofWords probW, OpaqueFrame Rslab,
        by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords probW hpL]; exact hmSlab,
        hpLen.symm, hp60, fun okP2 ps2 m2 hm2 hokP2Comp hokP2 => ?_⟩)
  cases okP2
  · refine wp_jnz_f rfl ?_; fsteps_straight
    unfold BwenProbMem at hm2
    refine hJbad ps2.toWords m2 rfl hm2 fun hC => ?_
    obtain ⟨pws, _, P, hpws, _, hdec, _⟩ := bwenL0VsolvCompletePre_dims hC
    exact Bool.noConfusion (hokP2Comp hprobPtrWNe0 hprobAlign ⟨pws, P, hpws, hdec⟩)
  refine wp_jnz_t rfl ?_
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
      rw [sep_emp]; exact fperm% hm
    exact fperm% (sep_mono hCarve0 hm')
  have hUnCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
      (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
      (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m := by
    intro Rf m hm
    have hm'' := sep_mono hUnCarve0 (fperm% hm : ((ProbMem probPtrW ps2 pb2 ⋆ Rtail) ⋆ Rf) m)
    rw [sep_emp, hPws2] at hm''; exact fperm% hm''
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
    have hL := parsedProbLayout_buf_lens hLay2
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.1, by rw [hp2Eq]; exact hlam0L, hL.2.2.2.2.2.2.2⟩
  let RvalRest : Mem 64 → Prop := Rtail ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rrest
  fsteps_straight
  refine head_wp_call (vs := (probPtrW, lam0Ptr, ())) rfl
    (hValL0 (probPtrW, lam0Ptr, ()) m2 _ X
      ⟨ps2, pb2, lam0Ws, OpaqueFrame RvalRest,
        by unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, RvalRest] at hm2Carved ⊢
           exact fperm% hm2Carved,
        hps2Lens, fun okV hokVComp hokV => ?_⟩)
  cases okV
  · refine wp_jnz_f rfl ?_; fsteps_straight
    have hm2Back := hUnCarveAny hm2Carved
    unfold BwenProbMem at hm2Back
    refine hJbad ps2.toWords m2 rfl hm2Back fun hC => ?_
    obtain ⟨pws', cws', P', lam0', hL0', hpws', hcws', hdec', _, _, _, hlam',
      _, _, _, _⟩ := bwenL0VsolvRelaxedCompletePre_unpack hC
    have hpwsEq' : pws' = pws2 := bytes64_inj (hpws'.trans hPws2.symm)
    have hcwsEq' : cws' = cws := bytes64_inj hcws'
    subst hpwsEq'; subst hcwsEq'
    have hVal' : ValidatedProb ps2 pb2 P' :=
      Solver.SolveEntry.validatedProb_of_parsed_decode hLay2 hdec' (by rw [hPws2]; exact hpNoWrap)
    have hlamW : ∀ j : Fin P'.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0' j := fun j => by
      have hget : lam0Ws.getD j.val 0#64 = cws'.getD (3 + j.val) 0#64 := by
        rw [hLam0Eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hget]; exact hlam' j
    exact Bool.noConfusion (hokVComp hprobPtrWNe0 hlam0PtrNe0 ⟨P', lam0', hVal', hL0', hlamW⟩)
  refine wp_jnz_t rfl ?_
  obtain ⟨P, lam0, hValP, hL0P, hlamVal⟩ := hokV rfl
  unfold OpaqueFrame at hm2Carved; dsimp only [Rslab] at hm2Carved
  exact hOk pws2 ps2 pb2 P lam0 Rtail m2 hPws2 hLay2 hValP hL0P
    (by rw [← hValP.1, hn2Eq]) (by rw [← hValP.2.1, hp2Eq]) hlamVal
    (fun hm => hUnCarveAny hm) (fperm% hm2Carved)

private theorem l0_slab_offsets_eq (workPtr nBV pBV : BitVec 64)
    (hpM : pBV.toNat ≤ l0VsolvMaxP) :
    let n := nBV.toNat; let p := pBV.toNat; let stride := bwenAlign8 p
    let oBeta := bwenOutHdrBytes
    let oProb := oBeta + p * 8
    let oSt := oProb + bwenAlign8 104
    let oW2n := oSt + bwenAlign8 160
    let oBCand := oW2n + 2 * n * 8
    let oTCand := oBCand + p * 8
    let oRCand := oTCand + n * 8
    let oCur := oRCand + n * 8
    let oStk := oCur + stride
    workPtr + 64 = workPtr + BitVec.ofNat 64 oBeta ∧
    workPtr + (64 + pBV * 8) = workPtr + BitVec.ofNat 64 oProb ∧
    workPtr + (64 + pBV * 8 + 104#64) = workPtr + BitVec.ofNat 64 oSt ∧
    workPtr + (64 + pBV * 8 + 104#64 + 160#64) = workPtr + BitVec.ofNat 64 oW2n ∧
    workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8) =
      workPtr + BitVec.ofNat 64 oBCand ∧
    workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8) =
      workPtr + BitVec.ofNat 64 oTCand ∧
    workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8 + nBV * 8) =
      workPtr + BitVec.ofNat 64 oRCand ∧
    workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8 +
        nBV * 8 + nBV * 8) = workPtr + BitVec.ofNat 64 oCur ∧
    workPtr + (64 + pBV * 8 + 104#64 + 160#64 + 2 * nBV * 8 + pBV * 8 +
        nBV * 8 + nBV * 8 + ((pBV + 7) &&& ~~~7)) = workPtr + BitVec.ofNat 64 oStk := by
  have hAlign : ((pBV + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 pBV.toNat) :=
    Solver.SolveEntry.bwenAlign8_bv_eq' pBV
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7) (by decide))
  dsimp only [bwenOutHdrBytes]
  rw [show bwenAlign8 104 = 104 from rfl, show bwenAlign8 160 = 160 from rfl, hAlign]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, GrindCheckers.Common.bv64_ofNat_toNat]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem l0_post_slab_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr tol flags maxNodes : BitVec 64}
    {n p : Nat} {pBs cBs wBsCur : List UInt8}
    {pws1 cws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hValL0 : Γ.Has "bwen_l0_vsolv_validate_prob" bwenL0VsolvValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_vsolv_dfs_core" bwenL0VsolvDfsCoreSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hprobAlign : (plen &&& 7#64) = 0#64)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBsCur.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : (pws1.getD 2 0#64).toNat = n) (hpEq1 : (pws1.getD 3 0#64).toNat = p)
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0VsolvMaxP)
    (hwGeNeed : bwenL0VsolvWorkBytes n p ≤ wBsCur.length)
    (hwMod8 : wBsCur.length % 8 = 0) (hw60 : wBsCur.length < 2 ^ 60)
    (hcwsB : bytes64 cws = cBs) (hcwsL : cws.length = 3 + p)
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
    wp Γ Q X (l0Parse2Slice probPtr plen workPtr (cfgPtr + 24#64)
      (workPtr + BitVec.ofNat 64 oProb)
      (l0PostValSlice tol flags maxNodes (cfgPtr + 24#64)
        (workPtr + BitVec.ofNat 64 oBeta) (workPtr + BitVec.ofNat 64 oProb)
        (workPtr + BitVec.ofNat 64 oSt) (workPtr + BitVec.ofNat 64 oW2n)
        (workPtr + BitVec.ofNat 64 oBCand) (workPtr + BitVec.ofNat 64 oTCand)
        (workPtr + BitVec.ofNat 64 oRCand) (workPtr + BitVec.ofNat 64 oCur)
        (workPtr + BitVec.ofNat 64 oStk)
        (fun okD => l0EpilogueSub workPtr (workPtr + BitVec.ofNat 64 oSt) okD))) m0 := by
  intro stride oBeta oProb oSt oW2n oBCand oTCand oRCand oCur oStk
  let oEnd := oStk + (p + 2) * stride
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 cfgPtr (cws.take 3) ⋆ array64 (cfgPtr + 24#64) (cws.drop 3)) := by
    rw [← hcwsB, ← array64_eq_bytes cfgPtr cws (cws_fit64 hcwsL hpM),
      array64_split_at cfgPtr cws 3 (hcwsL ▸ Nat.le_add_right 3 p)]
  let lam0Ws := cws.drop 3
  have hlam0L : lam0Ws.length = p := by
    dsimp only [lam0Ws]; rw [List.length_drop, hcwsL, Nat.add_sub_cancel_left]
  obtain ⟨hdrW, betaW, probW, stW, w2nW, bcW, tcW, rcW, curB, stkB, tailB,
    hhL, hbL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcurL, hstkL, _, hSlabSplit, hSlabRejoin⟩ :=
    l0_work_slab_split (workPtr := workPtr) (wBs := wBsCur) hn1 hnM hp1 hpM hwGeNeed hw60 hwMod8
  let betaBestPtr := workPtr + BitVec.ofNat 64 oBeta
  let probPtrW := workPtr + BitVec.ofNat 64 oProb
  let stPtr := workPtr + BitVec.ofNat 64 oSt
  let w2nPtr := workPtr + BitVec.ofNat 64 oW2n
  let bCandPtr := workPtr + BitVec.ofNat 64 oBCand
  let tCandPtr := workPtr + BitVec.ofNat 64 oTCand
  let rCandPtr := workPtr + BitVec.ofNat 64 oRCand
  let curAssignPtr := workPtr + BitVec.ofNat 64 oCur
  let stackBufPtr := workPtr + BitVec.ofNat 64 oStk
  let lam0Ptr := cfgPtr + 24#64
  have hRetSlab : ∀ (rc : BitVec 64) (hdr' beta' prob' st' w2n' bc' tc' rc' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      hdr'.length = 8 → beta'.length = p → prob'.length = 13 → st'.length = 20 →
      w2n'.length = 2 * n → bc'.length = p → tc'.length = n → rc'.length = n →
      cur'.length = stride → stk'.length = (p + 2) * stride →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdr' ⋆ array64 betaBestPtr beta' ⋆ array64 probPtrW prob' ⋆
        array64 stPtr st' ⋆ array64 w2nPtr w2n' ⋆ array64 bCandPtr bc' ⋆
        array64 tCandPtr tc' ⋆ array64 rCandPtr rc' ⋆
        array (t := i8) curAssignPtr cur' ⋆ array (t := i8) stackBufPtr stk' ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R) m1 →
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
      (BwenL0VsolvRelaxedCompletePre pBs cBs wBsCur.length → rc = 1#64) →
      Q (rc, ()) m1 := by
    intro rc hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk' m1 hrc hh' hb' hp' hst' hw2' hbc'
      htc' hrc' hcur' hstk' hm1 hWit hComp
    obtain ⟨wBs', hL', hTakeH, hTakeB, hEq'⟩ :=
      hSlabRejoin hdr' beta' prob' st' w2n' bc' tc' rc' cur' stk'
        hh' hb' hp' hst' hw2' hbc' htc' hrc' hcur' hstk'
    refine hQ rc wBs' m1 hL' hrc ?_ (fun h1 => ?_) hComp
    · dsimp only [betaBestPtr, probPtrW, stPtr, w2nPtr, bCandPtr, tCandPtr, rCandPtr,
        curAssignPtr, stackBufPtr, oBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCur, oStk,
        oEnd, stride] at hm1 ⊢
      rw [hEq']; exact fperm% hm1
    obtain ⟨pws, P, lam0, pHiBit, hpws, hdec, hL0, hPpEq, hlamV, h0, h2, hpF, hbF, hBox, hObj,
      hOpt⟩ := hWit h1
    have hlamC : ∀ j : Fin P.p,
        f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j := fun j => by
      have hget : cws.getD (3 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
        simp [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hget]; exact hlamV j
    exact ⟨pws, cws, hdr', beta', P, lam0, tol, pHiBit, hpws, hcwsB, hTakeH.symm,
      hPpEq ▸ hTakeB.symm, hdec, hL0, hPpEq.symm ▸ hcwsL, htolEq, htolF, htolNN, hlamC, hh', h0,
      h2, hpF, hPpEq.symm ▸ hb', hbF, hBox, hObj, hOpt⟩
  have hProbWNe0 : probPtrW ≠ 0#64 := by
    have hoEndEq : oEnd = bwenL0VsolvWorkBytes n p :=
      (bwenL0VsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM).symm
    have hProbLtSt : oProb < oSt := Nat.lt_add_of_pos_right (by decide : 0 < bwenAlign8 104)
    have hStLeEnd : oSt ≤ oEnd :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _))))))
    exact Solver.SolveEntry.ptr_add_ne_zero (len := wBsCur.length)
      (Nat.add_pos_left (by decide : 0 < 64) (p * 8))
      (Nat.lt_of_lt_of_le hProbLtSt (Nat.le_trans hStLeEnd (hoEndEq ▸ hwGeNeed))) hwNoWrap
  have hLam0Ne0 : lam0Ptr ≠ 0#64 := by
    have hcLen : cBs.length = 24 + 8 * p := by
      rw [← hcwsB, bytes64_length_eq, hcwsL, Nat.mul_add]
    exact Solver.SolveEntry.ptr_add_ne_zero (off := 24) (len := cBs.length)
      (by decide) (hcLen ▸ Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hp1)) hcNoWrap
  let RparseRest : Mem 64 → Prop :=
    array64 stPtr stW ⋆ array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆
      array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      array64 cfgPtr (cws.take 3) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
  have hm0Pack : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr hdrW ⋆ OpaqueFrame RparseRest) m0 := by
    unfold OpaqueFrame; dsimp only [RparseRest, betaBestPtr, probPtrW, stPtr, w2nPtr, bCandPtr,
      tCandPtr, rCandPtr, curAssignPtr, stackBufPtr, lam0Ptr]
    rw [hSlabSplit, hCfgSplit] at hm0; exact fperm% hm0
  clear hm0
  refine l0_parse2_slice_wp (cws := cws) (wLen := wBsCur.length)
    hParse hValL0 hpLen hp60 hprobAlign hProbWNe0 hLam0Ne0 hpNoWrap hPws1
    hnEq1 hpEq1 rfl hhL hlam0L hpL hm0Pack
    (fun prob' m1 hp' hm1 hNoComp => ?_)
    (fun pws2 ps2 pb2 P lam0 Rtail m2 hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal hUnCarve hm2 => ?_)
  · refine hRetSlab 0#64 (hdrW.set 4 1#64) betaW prob' stW w2nW bcW tcW rcW curB stkB m1
      (Or.inl rfl) (by rw [List.length_set]; exact hhL) hbL hp' hstL hw2L hbcL htcL hrcL
      hcurL hstkL ?_ (fun h => nomatch h) (fun hC => absurd (hcwsB ▸ hC) hNoComp)
    unfold OpaqueFrame at hm1; dsimp only [RparseRest, lam0Ptr, lam0Ws] at hm1
    rw [hCfgSplit]; exact fperm% hm1
  · let RpostRf : Mem 64 → Prop :=
      array64 workPtr hdrW ⋆ Rtail ⋆ array64 cfgPtr (cws.take 3) ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
    have hm2Val : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 stPtr stW ⋆ array64 betaBestPtr betaW ⋆ array64 bCandPtr bcW ⋆
        array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆ array64 w2nPtr w2nW ⋆
        array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
        OpaqueFrame RpostRf) m2 := by
      unfold OpaqueFrame at hm2 ⊢; dsimp only [RparseRest, RpostRf] at hm2 ⊢
      exact fperm% hm2
    refine l0_post_val_slice_wp hDfs hValP hL0P hstL (hPpEq ▸ hlam0L) hlamVal htolF htolNN
      (hPpEq ▸ hbL) (hPnEq ▸ hw2L) (hPpEq ▸ hbcL) (hPnEq ▸ htcL) (hPnEq ▸ hrcL)
      (hPpEq ▸ hcurL) (hPpEq ▸ hstkL) hm2Val
      fun okD stF sbF mF hWfF hmF hokD hDfsComp => ?_
    let Rfin : Mem 64 → Prop :=
      ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
        array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
        array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
        array (t := i8) stackBufPtr sbF.stackBs ⋆ Rtail ⋆ array64 cfgPtr (cws.take 3) ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
    have hmFEp : (array64 workPtr hdrW ⋆ BwenL0VsolvStateMem stPtr stF ⋆ OpaqueFrame Rfin) mF := by
      unfold OpaqueFrame at hmF ⊢; dsimp only [RpostRf, Rfin] at hmF ⊢; exact fperm% hmF
    refine l0_epilogue_wp hhL hmFEp fun m' hm' => ?_
    unfold OpaqueFrame at hm'; dsimp only [Rfin] at hm'
    let hdrOut : List (BitVec 64) :=
      [if okD then 1#64 else 0#64, stF.minDLo, stF.bestPHi, stF.maxGapHi,
       stF.cert.errCode, stF.nodesExplored, hdrW.getD 6 0#64, hdrW.getD 7 0#64]
    have hUn := hUnCarve (fperm% hm' : (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆
      (array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrOut ⋆ BwenL0VsolvStateMem stPtr stF ⋆
        array64 betaBestPtr sbF.betaBestWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
        array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
        array64 w2nPtr sbF.w2nWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
        array (t := i8) stackBufPtr sbF.stackBs ⋆ array64 cfgPtr (cws.take 3) ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R)) m')
    unfold BwenProbMem BwenL0VsolvStateMem at hUn
    have hmOut : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdrOut ⋆ array64 betaBestPtr sbF.betaBestWs ⋆
        array64 probPtrW ps2.toWords ⋆ array64 stPtr stF.toWords ⋆
        array64 w2nPtr sbF.w2nWs ⋆ array64 bCandPtr sbF.betaCandWs ⋆
        array64 tCandPtr sbF.thetaCandWs ⋆ array64 rCandPtr sbF.rCandWs ⋆
        array (t := i8) curAssignPtr sbF.curAssignBs ⋆
        array (t := i8) stackBufPtr sbF.stackBs ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R) m' := by
      dsimp only [lam0Ptr, lam0Ws] at hUn; rw [hCfgSplit]; exact fperm% hUn
    cases okD
    · refine hRetSlab 0#64 hdrOut sbF.betaBestWs ps2.toWords stF.toWords sbF.w2nWs
        sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.curAssignBs sbF.stackBs m'
        (Or.inl rfl) rfl (hPpEq ▸ hWfF.1) rfl rfl
        (hPnEq ▸ hWfF.2.2.2.2.1) (hPpEq ▸ hWfF.2.1) (hPnEq ▸ hWfF.2.2.1) (hPnEq ▸ hWfF.2.2.2.1)
        (by dsimp only [stride]; rw [← hPpEq]; exact hWfF.2.2.2.2.2.1)
        (by dsimp only [stride]; rw [← hPpEq]; exact hWfF.2.2.2.2.2.2)
        hmOut (fun h => nomatch h) fun hC => ?_
      obtain ⟨pws', cws', P', lam0', hl0', hpws', hcws', hdec', _, _, _, hlam',
        _, _, hBud, hAny⟩ := bwenL0VsolvRelaxedCompletePre_unpack hC
      have hpwsEq' : pws' = pws2 := bytes64_inj (hpws'.trans hPws2.symm)
      have hcwsEq' : cws' = cws := bytes64_inj (hcws'.trans hcwsB.symm)
      subst hpwsEq'; subst hcwsEq'
      have hDecP : decodeProbWords pws' = some P :=
        Solver.SolveEntry.decodeProbWords_of_parsed_validated_eq hLay2 hValP
      have hPEq : P' = P := Option.some.inj (hdec'.symm.trans hDecP)
      subst hPEq
      have hLamEq : lam0' = lam0 := funext fun j => by
        have hget : lam0Ws.getD j.val 0#64 = cws'.getD (3 + j.val) 0#64 := by
          simp [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [← (hlam' j).2, ← hget, (hlamVal j).2]
      subst hLamEq
      rw [htolEq, ← hFlagsEq] at hAny; rw [← hMaxNodesEq] at hBud
      exact Bool.noConfusion (hDfsComp hl0' hBud hAny)
    · obtain ⟨hPHiF, hBetaF, hBox, hObj, hOpt⟩ := hokD rfl
      exact hRetSlab 1#64 hdrOut sbF.betaBestWs ps2.toWords stF.toWords sbF.w2nWs
        sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.curAssignBs sbF.stackBs m'
        (Or.inr rfl) rfl (hPpEq ▸ hWfF.1) rfl rfl
        (hPnEq ▸ hWfF.2.2.2.2.1) (hPpEq ▸ hWfF.2.1) (hPnEq ▸ hWfF.2.2.1) (hPnEq ▸ hWfF.2.2.2.1)
        (by dsimp only [stride]; rw [← hPpEq]; exact hWfF.2.2.2.2.2.1)
        (by dsimp only [stride]; rw [← hPpEq]; exact hWfF.2.2.2.2.2.2)
        hmOut
        (fun _ => ⟨pws2, P, lam0, stF.bestPHi, hPws2,
          Solver.SolveEntry.decodeProbWords_of_parsed_validated_eq hLay2 hValP,
          hL0P, hPpEq, hlamVal, rfl, rfl, hPHiF, hBetaF, hBox, hObj, hOpt⟩)
        (fun _ => rfl)

/-! ## 3. Header-Init, Temp-Parse, & Entrypoint WP Theorems -/

private theorem l0_hdr_temp_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val f64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_parse_prob_arena" bwenL0ParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_l0_vsolv_work_bytes" bwenL0VsolvWorkBytesSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64) (hwMod8 : wBs.length % 8 = 0)
    (hm0 : (array64 workPtr initOutHdr ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hRetInit : ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → Q (0#64, ()) m0)
    (hRet0 : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
      Q (0#64, ()) m')
    (hk : ∀ (n p : Nat) (tol flags maxNodes : BitVec 64)
      (wBsCur : List UInt8) (pws1 cws : List (BitVec 64)) (m3 : Mem 64),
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
      (plen &&& 7#64) = 0#64 → wBsCur.length = wBs.length →
      bytes64 pws1 = pBs → (pws1.getD 2 0#64).toNat = n → (pws1.getD 3 0#64).toNat = p →
      1 ≤ n → n ≤ bwenMaxDim → 1 ≤ p → p ≤ l0VsolvMaxP →
      bwenL0VsolvWorkBytes n p ≤ wBsCur.length →
      wBsCur.length % 8 = 0 → wBsCur.length < 2 ^ 60 →
      bytes64 cws = cBs → cws.length = 3 + p →
      cws.getD 0 0#64 = tol → maxNodes.toNat = l0VsolvEffMaxNodes (cws.getD 1 0#64) →
      flags = cws.getD 2 0#64 → f64IsFinite tol = true → 0 ≤ f64ValRat tol →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m3 →
      wp Γ Q X (k tol flags maxNodes (cfgPtr + 24#64)
        (workPtr + BitVec.ofNat 64 oBeta) (workPtr + BitVec.ofNat 64 oProb)
        (workPtr + BitVec.ofNat 64 oSt) (workPtr + BitVec.ofNat 64 oW2n)
        (workPtr + BitVec.ofNat 64 oBCand) (workPtr + BitVec.ofNat 64 oTCand)
        (workPtr + BitVec.ofNat 64 oRCand) (workPtr + BitVec.ofNat 64 oCur)
        (workPtr + BitVec.ofNat 64 oStk)) m3) :
    wp Γ Q X (l0HdrTempSlice probPtr plen cfgPtr clen workPtr wlen k) m0 := by
  dsimp only [l0HdrTempSlice]
  have hFailBranch : clen.toNat < 24 ∨ (plen &&& 7#64) ≠ 0#64 ∨
      (clen &&& 7#64) ≠ 0#64 ∨ wlen.toNat < 168 → Q (0#64, ()) m0 := by
    intro hBad
    refine hRetInit fun hC => ?_
    obtain ⟨pws, cws, _, hpws, hcws, _, _, _, _, _, _, _, _, hcB, h168, hwLe⟩ :=
      bwenL0VsolvCompletePre_dims hC
    have hpMod : plen.toNat % 8 = 0 := by
      rw [hpLen, ← hpws, bytes64_length_eq, Nat.mul_mod_right]
    have hcMod : clen.toNat % 8 = 0 := by
      rw [hcLen, ← hcws, bytes64_length_eq, Nat.mul_mod_right]
    rcases hBad with h | h | h | h
    · exact Nat.not_lt.mpr (hcLen.symm ▸ hcB.symm ▸ Nat.le_add_right 24 _) h
    · exact h (and7_zero_of_mod8 plen hpMod)
    · exact h (and7_zero_of_mod8 clen hcMod)
    · exact Nat.not_lt.mpr (hwLen.symm ▸ Nat.le_trans h168 hwLe) h
  fsteps_straight
  fguard => hclenLt _
  · fsteps_straight; exact hFailBranch (Or.inl hclenLt)
  fsteps_straight
  fguard => hpAlNe hprobAlign
  · fsteps_straight; exact hFailBranch (Or.inr (Or.inl hpAlNe))
  fsteps_straight
  fguard => hcAlNe hcAlEq
  · fsteps_straight; exact hFailBranch (Or.inr (Or.inr (Or.inl hcAlNe)))
  fsteps_straight
  have h168 : (64#64 + (104#64 + 7#64 &&& ~~~7#64)).toNat = 168 := by decide
  fguard => hwLt168 hwGe168Bv
  · fsteps_straight; rw [h168] at hwLt168; exact hFailBranch (Or.inr (Or.inr (Or.inr hwLt168)))
  fsteps_straight; rw [h168] at hwGe168Bv
  have hwGe168 : 168 ≤ wBs.length := hwLen ▸ hwGe168Bv
  have hcMod8 : cBs.length % 8 = 0 := hcLen ▸ toNat_mod8_of_and7 clen hcAlEq
  have hw64 : wBs.length ≤ 2 ^ 64 := le64_of_lt60 hw60
  have h104Le : 104 ≤ (wBs.drop 64).length := List.length_drop ▸ Nat.le_sub_of_add_le' hwGe168
  have htk104L : ((wBs.drop 64).take 104).length = 104 := List.length_take_of_le h104Le
  obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ :
      ∃ tmpProb0 : List (BitVec 64), tmpProb0.length = 13 ∧
        bytes64 tmpProb0 = (wBs.drop 64).take 104 ∧
        bytes (workPtr + 64#64) (wBs.drop 64) =
          (array64 (workPtr + 64#64) tmpProb0 ⋆ bytes (workPtr + 168#64) (wBs.drop 168)) := by
    obtain ⟨tw, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr + 64#64)
      (bs := (wBs.drop 64).take 104) (by rw [htk104L]) (by rw [htk104L]; decide)
    refine ⟨tw, by rw [htk104L] at hL; exact hL, hB, ?_⟩
    have hd64 : (wBs.drop 64).length ≤ 2 ^ 64 :=
      List.length_drop ▸ Nat.le_trans (Nat.sub_le _ _) hw64
    rw [bytes_prefix (workPtr + 64#64) (wBs.drop 64) 104 h104Le hd64, hA, List.drop_drop,
      BitVec.add_assoc, show (64#64 : BitVec 64) + BitVec.ofNat 64 104 = 168#64 from rfl]
  have hRet0Tmp : ∀ (hdr tmpP : List (BitVec 64)) (m1 : Mem 64),
      hdr.length = 8 → tmpP.length = 13 →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdr ⋆ array64 (workPtr + 64#64) tmpP ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 →
      ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
      Q (0#64, ()) m1 := by
    intro hdr tmpP m1 hL hTL hm1 hNoComp
    obtain ⟨hlen', hEq⟩ := work_hdr_tmp_rejoin (workPtr := workPtr) hwGe168 hw64 hL hTL
    exact hRet0 _ m1 hlen' (by rw [hEq]; exact fperm% hm1) hNoComp
  have hmParse1 :
      (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
        (array64 workPtr initOutHdr ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
    rw [hTmpSplit] at hm0; exact fperm% hm0
  clear hm0 hFailBranch
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
      ⟨pBs, bwenProbStruct_ofWords tmpProb0, _,
        by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords tmpProb0 htmpL]
           exact hmParse1,
        hpLen, hp60, fun okP1 ps1 m1 hm1 hokP1Comp hokP1 => ?_⟩)
  unfold BwenProbMem at hm1
  let Rtp : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
  have hm1Pack : (array64 workPtr initOutHdr ⋆ (array64 (workPtr + 64#64) ps1.toWords ⋆
      OpaqueFrame Rtp)) m1 := by
    unfold OpaqueFrame; dsimp only [Rtp]; exact fperm% hm1
  dsimp only [initOutHdr] at hm1Pack
  clear hm1
  cases okP1
  · refine wp_jnz_f rfl ?_; fsteps_straight
    refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_at 4 hm1Pack (hdr_slot_addr _ 4) (list_lt 8 rfl (by decide)) fun m2 hm2 => ?_
    fsteps_straight; clear Jw hJw
    dsimp only [List.set, Arg.val] at hm2
    refine hRet0Tmp [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64]
      ps1.toWords m2 rfl rfl
      (by unfold OpaqueFrame at hm2; dsimp only [Rtp] at hm2; exact fperm% hm2) fun hC => ?_
    obtain ⟨pws, _, P, hpws, _, hdec, _⟩ := bwenL0VsolvCompletePre_dims hC
    have hw64Ne0 : workPtr + 64#64 ≠ 0#64 :=
      Solver.SolveEntry.ptr_add_ne_zero (off := 64) (len := wBs.length)
        (by decide) (Nat.lt_of_lt_of_le (by decide : 64 < 168) hwGe168) hwNoWrap
    exact Bool.noConfusion (hokP1Comp hw64Ne0 hprobAlign ⟨pws, P, hpws, hdec⟩)
  refine wp_jnz_t rfl ?_
  obtain ⟨_, pws1, _, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
  have hCompDims1 : BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
      ∃ P : UnifiedProb,
        ps1.n.toNat = P.n ∧ ps1.p.toNat = P.p ∧ P.p ≤ l0VsolvMaxP ∧
        cBs.length = 24 + P.p * 8 ∧
        168 ≤ bwenL0VsolvWorkBytes P.n P.p ∧ bwenL0VsolvWorkBytes P.n P.p ≤ wBs.length := by
    intro hC
    obtain ⟨pws, _, P, hpws, _, _, _, _, _, hpM, hn2, hp2, _, hcB, h168, hwL⟩ :=
      bwenL0VsolvCompletePre_dims hC
    have hpEq : pws = pws1 := bytes64_inj (hpws.trans hPws1.symm)
    subst hpEq
    exact ⟨P, by rw [hLay1.2.2.2.2.1, hn2], by rw [hLay1.2.2.2.2.2.1, hp2], hpM, hcB, h168, hwL⟩
  fsteps_straight
  refine wp_ld_i64_eq (workPtr + 64#64) ps1.toWords 0 ps1.n (fperm% hm1Pack)
    (bv64_addr_zero _) (list_lt 13 (bwenProbStruct_toWords_length ps1) (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq (workPtr + 64#64) ps1.toWords 1 ps1.p (fperm% hm1Pack)
    rfl (list_lt 13 (bwenProbStruct_toWords_length ps1) (by decide)) rfl ?_
  fsteps_straight; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_at 6 hm1Pack (hdr_slot_addr _ 6) (list_lt 8 rfl (by decide)) fun _ hm2 => ?_
  dsimp only [List.set, Arg.val] at hm2; fsteps_straight; clear Jw hJw
  refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_at 7 hm2 (hdr_slot_addr _ 7) (list_lt 8 rfl (by decide)) fun m3 hm3 => ?_
  dsimp only [List.set, Arg.val] at hm3; fsteps_straight; clear Jw hJw
  let hN : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  have hm3' : (array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
      OpaqueFrame Rtp) m3 := fperm% hm3
  clear hm1Pack hm2 hm3
  let needBV : BitVec 64 := BitVec.ofNat 64 (bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat)
  have hNeedLt64 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat < 2 ^ 64 :=
    Nat.lt_trans (bwenL0VsolvWorkBytes_lt_2_50 _ _) (by decide)
  have hBadNeed :
      (needBV = 0#64 ∨ wlen.toNat < needBV.toNat ∨ clen ≠ 24#64 + ps1.p * 8#64) →
      Q (0#64, ()) m3 := by
    intro hBad
    refine hRet0Tmp hN ps1.toWords m3 rfl rfl
      (by unfold OpaqueFrame at hm3'; dsimp only [Rtp] at hm3'; exact fperm% hm3') fun hC => ?_
    obtain ⟨P, hnE, hpE, hpM, hcB, h168, hwL⟩ := hCompDims1 hC
    have hNeedToNat : needBV.toNat = bwenL0VsolvWorkBytes P.n P.p := by
      dsimp only [needBV]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt64, hnE, hpE]
    rcases hBad with h0 | hlt | hne
    · have h0n : bwenL0VsolvWorkBytes P.n P.p = 0 := hNeedToNat ▸ congrArg BitVec.toNat h0
      rw [h0n] at h168; exact absurd h168 (by decide)
    · rw [hNeedToNat] at hlt; exact Nat.not_lt.mpr (hwLen.symm ▸ hwL) hlt
    · exact hne (BitVec.eq_of_toNat_eq
        (by rw [toNat_24_add_mul8 (hpE.symm ▸ hpM), hpE, ← hcB, hcLen]))
  refine head_wp_call (vs := (ps1.n, ps1.p, ())) rfl
    (hWorkBytes (ps1.n, ps1.p, ()) m3 _ X ?_)
  dsimp only [bwenL0VsolvWorkBytesSpec]
  fsteps_straight
  fguard => hNeed0 hNeedNe0Bv
  · fsteps_straight; exact hBadNeed (Or.inl hNeed0)
  fsteps_straight
  fguard => hwLtNeed hwGeNeedBv
  · fsteps_straight; exact hBadNeed (Or.inr (Or.inl hwLtNeed))
  fsteps_straight
  fguard => hclenNe hclenEq
  · fsteps_straight; exact hBadNeed (Or.inr (Or.inr hclenNe))
  have hNeedNe0 : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat ≠ 0 := fun h0 => by
    rw [h0] at hNeedNe0Bv; exact hNeedNe0Bv rfl
  obtain ⟨hn1, hnM, hp1, hpM⟩ := valid_dims_of_l0WorkBytes_ne_zero hNeedNe0
  have hwLeNeed : bwenL0VsolvWorkBytes ps1.n.toNat ps1.p.toNat ≤ wBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt64, hwLen] at hwGeNeedBv
    exact hwGeNeedBv
  have hcEqLen : cBs.length = 24 + ps1.p.toNat * 8 := by
    rw [← hcLen, hclenEq, toNat_24_add_mul8 hpM]
  obtain ⟨cws, hcwsL, hcwsB, hCarr⟩ :=
    bytes_to_array64_of_mod8 (a := cfgPtr) hcMod8 (le64_of_lt60 hc60)
  have hcwsLen3p : cws.length = 3 + ps1.p.toNat := by
    rw [hcwsL, hcEqLen, show 24 + ps1.p.toNat * 8 = (3 + ps1.p.toNat) * 8 by rw [Nat.add_mul]]
    exact Nat.mul_div_cancel (3 + ps1.p.toNat) (by decide : 0 < 8)
  have h3LeCws : 3 ≤ cws.length := hcwsLen3p ▸ Nat.le_add_right 3 ps1.p.toNat
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64] ⋆
        array64 (cfgPtr + 24#64) (cws.drop 3)) := by
    rw [hCarr, array64_split_at cfgPtr cws 3 h3LeCws]
    have htk3 : cws.take 3 = [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64] := by
      rcases cws with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _⟩⟩⟩
      · nomatch h3LeCws
      · nomatch h3LeCws
      · nomatch h3LeCws
      · rfl
    rw [htk3]
  let Rcf : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ array64 (cfgPtr + 24#64) (cws.drop 3) ⋆
      array64 workPtr hN ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
  have hmCfg : (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64] ⋆
      OpaqueFrame Rcf) m3 := by
    unfold OpaqueFrame at hm3' ⊢; dsimp only [Rtp, Rcf] at hm3' ⊢
    rw [hCfgSplit] at hm3'; exact fperm% hm3'
  clear hm3'
  fsteps_straight
  refine wp_ld_i64_eq cfgPtr _ 0 (cws.getD 0 0#64) hmCfg (hdr_slot_addr _ 0)
    (list_lt 3 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq cfgPtr _ 1 (cws.getD 1 0#64) hmCfg (hdr_slot_addr _ 1)
    (list_lt 3 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq cfgPtr _ 2 (cws.getD 2 0#64) hmCfg (hdr_slot_addr _ 2)
    (list_lt 3 rfl (by decide)) rfl ?_
  fsteps_straight
  c0_hstep
  have hJbadTol : ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → J () m3 := by
    intro hNoComp
    let RtolErr : Mem 64 → Prop :=
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 (workPtr + 64#64) ps1.toWords ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
    have hmTolErr : (array64 workPtr hN ⋆ OpaqueFrame RtolErr) m3 := by
      unfold OpaqueFrame at hmCfg ⊢; dsimp only [Rcf, RtolErr] at hmCfg ⊢
      rw [hCfgSplit]; exact fperm% hmCfg
    apply hJ () m3; fsteps_straight
    refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_at 4 hmTolErr (hdr_slot_addr _ 4) (list_lt 8 rfl (by decide)) fun m4 hm4 => ?_
    fsteps_straight; clear Jw hJw
    dsimp only [hN, List.set, Arg.val] at hm4
    refine hRet0Tmp [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, ps1.n, ps1.p]
      ps1.toWords m4 rfl rfl ?_ hNoComp
    unfold OpaqueFrame at hm4; dsimp only [RtolErr] at hm4; exact fperm% hm4
  clear hJ
  have hBadTolNeg :
      ((cws.getD 0 0#64 &&& 9218868437227405312#64) = 9218868437227405312#64 ∨
        fcmpLeaf .ge .d (cws.getD 0 0#64) 0#64 = false) →
      ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length := by
    intro hBad hC
    obtain ⟨_, cws', _, _, _, _, hcws', _, _, htolF', htolNN', _, _, _, _, _⟩ :=
      bwenL0VsolvRelaxedCompletePre_unpack hC
    have hcEq : cws' = cws := bytes64_inj (hcws'.trans hcwsB.symm)
    subst hcEq
    rcases hBad with hInf | hNeg
    · exact ((f64IsFinite_iff_expMask _).mp htolF') hInf
    · exact Bool.noConfusion (((fcmpLeaf_ge_zero_iff htolF').mpr htolNN').symm.trans hNeg)
  fsteps_straight
  fguard => hTolMask hTolInf
  · fsteps_straight
    fguard => hTolGe0 hTolLt0
    · have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
        (f64IsFinite_iff_expMask _).mpr hTolMask
      have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) := (fcmpLeaf_ge_zero_iff htolF).mp hTolGe0
      fsteps_straight
      c0_hstep
      have hJmax : ∀ maxNodes : BitVec 64,
          maxNodes.toNat = l0VsolvEffMaxNodes (cws.getD 1 0#64) → J (maxNodes, ()) m3 := by
        intro maxNodes hMaxEq
        apply hJ (maxNodes, ()) m3
        let wBsCur : List UInt8 := bytes64 hN ++ bytes64 ps1.toWords ++ wBs.drop 168
        obtain ⟨hwCurL, hWcurEq⟩ := work_hdr_tmp_rejoin (workPtr := workPtr) hwGe168 hw64
          (show hN.length = 8 from rfl) (bwenProbStruct_toWords_length ps1)
        have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m3 := by
          unfold OpaqueFrame at hmCfg; dsimp only [Rcf] at hmCfg
          rw [hWcurEq, hCfgSplit]; exact fperm% hmCfg
        have hOff := l0_slab_offsets_eq workPtr ps1.n ps1.p hpM
        fsteps_straight
        have hkEq := app9_congr
          (fun b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
            wp Γ Q X (k (cws.getD 0 0#64) (cws.getD 2 0#64) maxNodes (cfgPtr + 24#64)
              b1 b2 b3 b4 b5 b6 b7 b8 b9) m3)
          hOff.1 hOff.2.1 hOff.2.2.1 hOff.2.2.2.1 hOff.2.2.2.2.1 hOff.2.2.2.2.2.1
          hOff.2.2.2.2.2.2.1 hOff.2.2.2.2.2.2.2.1 hOff.2.2.2.2.2.2.2.2
        exact hkEq.mpr (hk ps1.n.toNat ps1.p.toNat (cws.getD 0 0#64) (cws.getD 2 0#64) maxNodes
          wBsCur pws1 cws m3 hprobAlign hwCurL hPws1 (congrArg BitVec.toNat hLay1.2.2.2.2.1).symm
          (congrArg BitVec.toNat hLay1.2.2.2.2.2.1).symm hn1 hnM hp1 hpM (hwCurL.symm ▸ hwLeNeed)
          (hwCurL.symm ▸ hwMod8) (hwCurL.symm ▸ hw60) hcwsB hcwsLen3p rfl hMaxEq rfl htolF htolNN
          hmCur)
      clear hJ
      fsteps_straight
      fguard => h0 hne
      · fsteps_straight
        exact hJmax _ (by unfold l0VsolvEffMaxNodes; rw [ite_eq_left h0]; rfl)
      · fsteps_straight
        exact hJmax _ (by unfold l0VsolvEffMaxNodes; rw [ite_eq_right hne])
    · fsteps_straight; exact hJbadTol (hBadTolNeg (Or.inr hTolLt0))
  · fsteps_straight; exact hJbadTol (hBadTolNeg (Or.inl hTolInf))

private theorem l0_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Expr Val Cont [i64]}
    (hwLen : wlen.toNat = wBs.length) (hw60 : wBs.length < 2 ^ 60)
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hRet0 : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
      Q (0#64, ()) m')
    (hk : ∀ mInit, wBs.length % 8 = 0 →
      (array64 workPtr initOutHdr ⋆ bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mInit →
      (¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → Q (0#64, ()) mInit) →
      wp Γ Q X k mInit) :
    wp Γ Q X (l0EntrySlice workPtr wlen k) mem := by
  dsimp only [l0EntrySlice]
  have hw64 : wBs.length ≤ 2 ^ 64 := le64_of_lt60 hw60
  have hFailW : wlen.toNat < 64 ∨ (wlen &&& 7#64) ≠ 0#64 → Q (0#64, ()) mem := by
    intro hBad
    refine hRet0 wBs mem rfl hm fun hC => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h168, hwLe⟩ :=
      bwenL0VsolvCompletePre_dims hC
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw8, _, _⟩ :=
      bwenL0VsolvRelaxedCompletePre_unpack hC
    rcases hBad with hlt | hal
    · exact Nat.not_lt.mpr
        (hwLen.symm ▸ Nat.le_trans (by decide : 64 ≤ 168) (Nat.le_trans h168 hwLe)) hlt
    · exact hal (and7_zero_of_mod8 wlen (hwLen.symm ▸ hw8))
  fsteps_straight
  fguard => hwLt64 hwGe64Bv
  · fsteps_straight; exact hFailW (Or.inl hwLt64)
  fsteps_straight
  fguard => hwAlNe hwAlEq
  · fsteps_straight; exact hFailW (Or.inr hwAlNe)
  have hwGe64 : 64 ≤ wBs.length := hwLen ▸ hwGe64Bv
  have hwMod8 : wBs.length % 8 = 0 := hwLen ▸ toNat_mod8_of_and7 wlen hwAlEq
  obtain ⟨hdr0, hhdr0L, hHdrSplit⟩ := work_hdr_split (workPtr := workPtr) hwGe64 hw64
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  have hmH0 : (array64 workPtr hdr0 ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact fperm% hm
  fsteps_straight; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_len 8 0 hmH0 (hdr_slot_addr _ 0) hhdr0L (by decide) fun _ hm1 h1 => ?_
  fsteps_straight; clear Jw hJw; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
  refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
  refine wp_st_i64_len 8 1 hm1 (hdr_slot_addr _ 1) h1 (by decide) fun _ hm2 h2 => ?_
  fsteps_straight; clear J2 hJ2 J1 hJ1; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
  refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
  refine wp_st_i64_len 8 2 hm2 (hdr_slot_addr _ 2) h2 (by decide) fun _ hm3 h3 => ?_
  fsteps_straight; clear J2 hJ2 J1 hJ1; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
  refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
  refine wp_st_i64_len 8 3 hm3 (hdr_slot_addr _ 3) h3 (by decide) fun _ hm4 h4 => ?_
  fsteps_straight; clear J2 hJ2 J1 hJ1; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_len 8 4 hm4 (hdr_slot_addr _ 4) h4 (by decide) fun _ hm5 h5 => ?_
  fsteps_straight; clear Jw hJw; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_len 8 5 hm5 (hdr_slot_addr _ 5) h5 (by decide) fun _ hm6 h6 => ?_
  fsteps_straight; clear Jw hJw; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_len 8 6 hm6 (hdr_slot_addr _ 6) h6 (by decide) fun _ hm7 h7 => ?_
  fsteps_straight; clear Jw hJw; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
  refine wp_st_i64_len 8 7 hm7 (hdr_slot_addr _ 7) h7 (by decide) fun m8 hm8 _ => ?_
  fsteps_straight; clear Jw hJw; dsimp only [Arg.val] at hm8; rw [list_set8_eq _ hhdr0L] at hm8
  unfold OpaqueFrame at hm8; dsimp only [Rh0] at hm8
  refine hk m8 hwMod8 (fperm% hm8) fun hNo => ?_
  obtain ⟨hlen', _, hEq⟩ := work_hdr_rejoin (workPtr := workPtr) hwGe64 hw64
    (show initOutHdr.length = 8 from rfl)
  exact hRet0 _ m8 hlen' (by rw [hEq]; exact fperm% hm8) hNo

private theorem l0_arena_slices_eq (probPtr plen cfgPtr clen workPtr wlen : Val i64) :
    bwen_l0_verified_solve_arena_body Val Cont
      (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) =
    l0EntrySlice workPtr wlen
      (l0HdrTempSlice probPtr plen cfgPtr clen workPtr wlen
        (fun tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr w2nPtr
             bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr =>
          l0Parse2Slice probPtr plen workPtr lam0Ptr probPtrW
            (l0PostValSlice tol flags maxNodes lam0Ptr betaBestPtr probPtrW stPtr
              w2nPtr bCandPtr tCandPtr rCandPtr curAssignPtr stackBufPtr
              (fun okD => l0EpilogueSub workPtr stPtr okD)))) := rfl

/-- Arena `BWN1` parser WP proof for `bwen_l0_parse_prob_arena` (`<= std3`), reusing
`Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp` directly via definitional body equality! -/
public theorem bwen_l0_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0ParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_parse_prob_arena_body xs m Q X :=
  Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp Γ hSz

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
  refine func_wp_eq (l0_arena_slices_eq probPtr plen cfgPtr clen workPtr wlen) ?_
  have hRet0 : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      ¬BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length →
      Q (0#64, ()) m' := fun wOut m' hL hm' hNo =>
    hQ 0#64 wOut m' hL (Or.inl rfl) hm' (fun h => nomatch h) (fun hC => absurd hC hNo)
  refine l0_entry_slice_wp hwLen hw60 hm hRet0 fun mInit hwMod8 hmInit hRetInit => ?_
  refine l0_hdr_temp_slice_wp hParse hWorkBytes hpLen hcLen hwLen
    hp60 hc60 hw60 hwNoWrap hwMod8 hmInit hRetInit hRet0
    fun n p tol flags maxNodes wBsCur pws1 cws m3 hpAlEq hwCurL hPws1 hnEq1 hpEq1
        hn1 hnM hp1 hpM hwGeNeed hwCurMod8 hwCur60 hcwsB hcwsL htolEq hMaxEq hFlagsEq
        htolF htolNN hmCur => ?_
  exact l0_post_slab_wp hParse hValL0 hDfs hpLen.symm hp60 hpAlEq hpNoWrap
    (hwCurL.symm ▸ hwNoWrap) hcNoWrap hPws1 hnEq1 hpEq1 hn1 hnM hp1 hpM hwGeNeed
    hwCurMod8 hwCur60 hcwsB hcwsL htolEq hMaxEq hFlagsEq htolF htolNN hmCur
    fun rc wOut m' hL' hrc hm' hw hComp =>
      hQ rc wOut m' (hL'.trans hwCurL) hrc hm' hw (hwCurL ▸ hComp)

/-- Thin C/ABI wrapper `bwen_l0_vsolv_solve_and_check_bytes` WP proof (`<= std3`), delegating to
`bwen_l0_verified_solve_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_l0_vsolv_solve_and_check_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_verified_solve_arena" bwenL0VerifiedSolveArenaSpec) :
    ∀ xs m Q X, bwenL0VsolvSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
      hpNoWrap, hwNoWrap, hcNoWrap, hQ⟩
  refine func_wp_eq rfl ?_
  dsimp only [bwen_l0_vsolv_solve_and_check_bytes_body]
  have hw64 : wBs.length ≤ 2 ^ 64 := le64_of_lt60 hw60
  have hRet0Same :
      ¬AlignCompletePre probPtr plen cfgPtr clen workPtr wlen pBs cBs wBs.length →
      Q (0#64, ()) mem := fun hNoAlign =>
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => nomatch h)
      (fun h1 h2 h3 h4 h5 h6 hC => False.elim (hNoAlign ⟨h1, h2, h3, h4, h5, h6, hC⟩))
      (fun ⟨ows, hows, hne0⟩ hrep _ =>
        False.elim (hne0 (Solver.SolveEntry.zero_hdr_word6_of_replicate hrep hows)))
  fsteps_straight
  fguard => hw0 _
  · fsteps_straight; exact hRet0Same fun ⟨_, _, h, _⟩ => h hw0
  fsteps_straight
  fguard => hwLt64 hwGe64Bv
  · fsteps_straight
    refine hRet0Same fun ⟨_, _, _, _, _, _, hC⟩ => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h168, hwLe⟩ :=
      bwenL0VsolvCompletePre_dims hC
    exact Nat.not_lt.mpr
      (hwLen.symm ▸ Nat.le_trans (by decide : 64 ≤ 168) (Nat.le_trans h168 hwLe)) hwLt64
  fsteps_straight
  fguard => hwAlNe _
  · fsteps_straight; exact hRet0Same fun ⟨_, _, _, _, _, h, _⟩ => hwAlNe h
  have hwGe64 : 64 ≤ wBs.length := hwLen ▸ hwGe64Bv
  obtain ⟨hdr0, hhdr0L, hHdrSplit⟩ := work_hdr_split (workPtr := workPtr) hwGe64 hw64
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  have hmH0 : (array64 workPtr hdr0 ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact fperm% hm
  clear hRet0Same hHdrSplit
  fsteps_straight
  c0_hstep
  have hBadArgs :
      ¬AlignCompletePre probPtr plen cfgPtr clen workPtr wlen pBs cBs wBs.length → J () mem := by
    intro hNoAlign
    apply hJ () mem
    fsteps_straight; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 0 hmH0 (hdr_slot_addr _ 0) hhdr0L (by decide) fun _ hm1 h1 => ?_
    fsteps_straight; clear Jw hJw; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
    refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
    refine wp_st_i64_len 8 1 hm1 (hdr_slot_addr _ 1) h1 (by decide) fun _ hm2 h2 => ?_
    fsteps_straight; clear J2 hJ2 J1 hJ1; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
    refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
    refine wp_st_i64_len 8 2 hm2 (hdr_slot_addr _ 2) h2 (by decide) fun _ hm3 h3 => ?_
    fsteps_straight; clear J2 hJ2 J1 hJ1; refine wp_group_unit fun J1 hJ1 => ?_; fsteps_straight
    refine wp_group_unit fun J2 hJ2 => ?_; fsteps_straight
    refine wp_st_i64_len 8 3 hm3 (hdr_slot_addr _ 3) h3 (by decide) fun _ hm4 h4 => ?_
    fsteps_straight; clear J2 hJ2 J1 hJ1; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 4 hm4 (hdr_slot_addr _ 4) h4 (by decide) fun _ hm5 h5 => ?_
    fsteps_straight; clear Jw hJw; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 5 hm5 (hdr_slot_addr _ 5) h5 (by decide) fun _ hm6 h6 => ?_
    fsteps_straight; clear Jw hJw; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 6 hm6 (hdr_slot_addr _ 6) h6 (by decide) fun _ hm7 h7 => ?_
    fsteps_straight; clear Jw hJw; refine wp_group_unit fun Jw hJw => ?_; fsteps_straight
    refine wp_st_i64_len 8 7 hm7 (hdr_slot_addr _ 7) h7 (by decide) fun m8 hm8 _ => ?_
    fsteps_straight; clear Jw hJw; dsimp only [Arg.val] at hm8; rw [list_set8_eq _ hhdr0L] at hm8
    unfold OpaqueFrame at hm8; dsimp only [Rh0] at hm8
    obtain ⟨hlen', ht, hEq⟩ := work_hdr_rejoin (workPtr := workPtr) hwGe64 hw64
      (show initOutHdr.length = 8 from rfl)
    refine hQ 0#64 _ m8 hlen' (Or.inl rfl) ?_ (fun h => nomatch h)
      (fun h1 h2 h3 h4 h5 h6 hC => False.elim (hNoAlign ⟨h1, h2, h3, h4, h5, h6, hC⟩))
      (fun ⟨ows, hows, hne0⟩ _ _ =>
        False.elim (hne0 (hdr_init_word6_zero (hdr := initOutHdr) rfl ht hows)))
    rw [hEq]; exact fperm% hm8
  clear hJ; fsteps_straight
  fguard => hp0 _
  · fsteps_straight; exact hBadArgs fun ⟨hpNe, _⟩ => hpNe hp0
  fsteps_straight
  fguard => hc0 _
  · fsteps_straight; exact hBadArgs fun ⟨_, hcNe, _⟩ => hcNe hc0
  fsteps_straight
  fguard => hcLt24 _
  · fsteps_straight; refine hBadArgs fun ⟨_, _, _, _, _, _, hC⟩ => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcB, _, _⟩ := bwenL0VsolvCompletePre_dims hC
    exact Nat.not_lt.mpr (hcLen.symm ▸ hcB.symm ▸ Nat.le_add_right 24 _) hcLt24
  fsteps_straight
  fguard => hpAlNe _
  · fsteps_straight; exact hBadArgs fun ⟨_, _, _, hpAl', _⟩ => hpAlNe hpAl'
  fsteps_straight
  fguard => hcAlNe _
  · fsteps_straight; exact hBadArgs fun ⟨_, _, _, _, hcAl', _⟩ => hcAlNe hcAl'
  fsteps_straight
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
