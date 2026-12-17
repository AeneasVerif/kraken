/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveCore
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryPost
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Solver.Tier2SolveEntryPost`: Tier-2 Post-Parse WP Proofs (`<= std3`)

Tier-2 counterpart of `SolveEntryPost`: propagates BOTH `Tier1SolveConverges` AND
`Tier2SolveConverges` through `post_parse_tier2_wp` (`bwen_vsolv_solve_and_check_bytes`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore hiding bwenVsolvCfgMem_eq_cells
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Tier-2 Byte-Level Convergence Witness, Spec & Rejoin Helpers -/

@[expose] public def Tier12SolveConverges (P : UnifiedProb) (tolBits : BitVec 64) (K : Nat)
    (betaWs : List (BitVec 64)) : Prop :=
  Tier1SolveConverges P tolBits K betaWs ∧ Tier2SolveConverges P tolBits K betaWs

/-- **Master Byte-Level Tier-2 Convergence Witness for `bwen_vsolv_solve_and_check_bytes`:**
Holds UNCONDITIONALLY (both `rc = 1#64` early-certified AND `rc = 0#64` max-iters exit!) across
Group LASSO, Sparse-Group LASSO, Elitist LASSO, and heterogeneous Tier-2 block mixes
(`P.ng > 0`)! -/
@[expose] public def BwenVsolvTier2ConvergeWitness (pb ab wb' : List UInt8) : Prop :=
  ∀ (pws aws : List (BitVec 64)) (P : UnifiedProb),
    bytes64 pws = pb → decodeProbWords pws = some P → bytes64 aws = ab →
    ∃ betaWs : List (BitVec 64),
      betaWs.length = P.p ∧
      bytes64 betaWs = (wb'.drop bwenOutHdrBytes).take (8 * P.p) ∧
      Tier12SolveConverges P (vsolvEffTolBits aws) (vsolvEffMaxIters aws) betaWs

/-- Arena Tier-2 rate-refined byte-entrypoint spec for `bwen_verified_solve_arena` (zero pointer
`NULL`/alignment hypotheses). -/
@[expose] public def bwenVerifiedSolveArenaTier2Spec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wb = List.replicate wb.length 0 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          BwenVsolvTier2ConvergeWitness pb ab wb') →
        (workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          (wlen &&& 7#64) = 0#64 →
          (plen &&& 7#64) = 0#64 →
          (alen ≠ 0#64 → (alen &&& 7#64) = 0#64) →
          ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
            bytes64 pws = pb → decodeProbWords pws = some P →
            bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
            ∃ ows : List (BitVec 64),
              bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
        Q (rc, ()) m'

/-- Tier-2 rate-refined byte-entrypoint spec for `bwen_vsolv_solve_and_check_bytes`. -/
@[expose] public def bwenVsolvSolveAndCheckBytesTier2Spec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wb = List.replicate wb.length 0 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          BwenVsolvTier2ConvergeWitness pb ab wb') →
        (workPtr ≠ 0#64 → probPtr ≠ 0#64 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          ((workPtr ||| wlen) &&& 7#64) = 0#64 →
          ((probPtr ||| plen) &&& 7#64) = 0#64 →
          (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
          ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
            bytes64 pws = pb → decodeProbWords pws = some P →
            bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
            ∃ ows : List (BitVec 64),
              bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
        Q (rc, ()) m'

public abbrev SolvePostQT2 (probPtr plen auxPtr alen workPtr wlen : BitVec 64)
    (pb ab wb : List UInt8) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
    wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
    (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
    (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
    ((∃ ows : List (BitVec 64),
        bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
      wb = List.replicate wb.length 0 →
      workPtr.toNat + wb.length < 2 ^ 64 →
      probPtr.toNat + pb.length < 2 ^ 64 →
      BwenVsolvTier2ConvergeWitness pb ab wb') →
    (workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
      (wlen &&& 7#64) = 0#64 → (plen &&& 7#64) = 0#64 →
      (alen ≠ 0#64 → (alen &&& 7#64) = 0#64) →
      ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws = pb → decodeProbWords pws = some P →
        bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
        ∃ ows : List (BitVec 64),
          bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
    Q (rc, ()) m'

@[expose] public def PostSolveInvT2 (workPtr auxPtr probPtrW cfgPtrW stPtrW : BitVec 64)
    (ab : List UInt8) (ps : BwenProbStruct) (pbP : ProbBufs) (cfg : BwenVsolvCfgStruct)
    (R RprobTail Rtail : Mem 64 → Prop) (finalCert : Bool) (m : Mem 64) : Prop :=
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  ∃ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs),
    VsolvPtrsAt workPtr n p ng st' ∧
    VsolvBufsWf n p ng st' sb' ∧
    (ProbMem probPtrW ps pbP ⋆ RprobTail ⋆ array64 workPtr zeroOutHdr ⋆
      BwenVsolvCfgMem cfgPtrW cfg ⋆ VsolvStateMem stPtrW st' sb' ⋆
      Rtail ⋆ bytes auxPtr ab ⋆ R) m ∧
    (finalCert = true →
      ∃ P : UnifiedProb, ValidatedProb ps pbP P ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) ∧
    (cfgPtrW ≠ 0#64 →
      ∀ P : UnifiedProb, ValidatedProb ps pbP P →
        Tier12SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs)

public theorem ret0PostQ_of_solvePostQT2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q) :
    Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q := by
  intro wb' m' hwbL hm' hEq hNoC3
  refine hQ 0#64 wb' m' hwbL (Or.inl rfl) hm' (fun h => nomatch h)
    (fun ⟨ows, hows, hne⟩ hrep _ _ => ?_)
    (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 pws P hbp hdec hwb))
  rcases hEq with rfl | htake
  · exact absurd (zero_hdr_word6_of_replicate hrep hows) hne
  · rw [htake] at hows; have heq : ows = zeroOutHdr := bytes64_inj hows
    rw [heq] at hne; exact absurd rfl hne

public theorem rejoin_unzeroed_ret0_t2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m)
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m :=
  rejoin_unzeroed_ret0_gen (ret0PostQ_of_solvePostQT2 hQ) hm hNoC3

public theorem rejoin_w8_ret0_t2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hm' : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m')
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m' :=
  rejoin_w8_ret0_gen (ret0PostQ_of_solvePostQT2 hQ) hwwsL hw8 hwb60 h8 hm' hNoC3

public theorem rejoin_slab_ret0_t2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wwsZ : List (BitVec 64)} {n p ng : Nat}
    {ps' : BwenProbStruct} {cfg' : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs}
    {R Rtail : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZL : wwsZ.length * 8 = wb.length) (hwf : VsolvBufsWf n p ng st' sb')
    (hRevRaw : SlabRevRawHyp workPtr wwsZ n p ng Rtail)
    (hm' :
      let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ array64 workPtr zeroOutHdr ⋆
        BwenProbMem (workPtr + BitVec.ofNat 64 off) ps' ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (off + 104)) cfg' ⋆
        BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (off + 104 + 32)) st' ⋆
        VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail ⋆ R) m')
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m' :=
  rejoin_slab_ret0_gen (ret0PostQ_of_solvePostQT2 hQ) hwwsZL hwf hRevRaw hm' hNoC3

public theorem finish_solve_and_check_t2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {ps : BwenProbStruct} {pbP : ProbBufs} {cfg : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {finalCert : Bool}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZL : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws ps pbP)
    (hneed : bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wb.length)
    (htolEq : cfg.tol = vsolvEffTolBits aws)
    (hmaxEq : bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws)
    (hFromProb : FromProbHyp probPtr workPtr pb ps pbP RprobTail)
    (hRevState : SlabRevStateHyp workPtr wwsZ ps.n.toNat ps.p.toNat ps.nGroups.toNat Rtail)
    (hwf : VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb')
    (hptrs : VsolvPtrsAt workPtr ps.n.toNat ps.p.toNat ps.nGroups.toNat st')
    (hm' :
      let hdrAndOut := bwenOutHdrBytes + ps.p.toNat * 8 + ps.n.toNat * 8 + bwenAlign8 ps.p.toNat
      (ProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps pbP ⋆ RprobTail ⋆
        array64 workPtr [if finalCert then 1#64 else 0#64, st'.cert.D_lo, st'.cert.P_hi,
          st'.cert.gap_hi, st'.iters, st'.cert.screenedCount, ps.n, ps.p] ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
        VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆
        Rtail ⋆ bytes auxPtr ab ⋆ R) m')
    (hCert : finalCert = true →
      ∃ P : UnifiedProb, ValidatedProb ps pbP P ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi)
    (hConv :
      let hdrAndOut := bwenOutHdrBytes + ps.p.toNat * 8 + ps.n.toNat * 8 + bwenAlign8 ps.p.toNat
      workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ≠ 0#64 →
      ∀ P : UnifiedProb, ValidatedProb ps pbP P →
        Tier12SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) :
    Q (if finalCert then 1#64 else 0#64, ()) m' := by
  let hdrAndOut := bwenOutHdrBytes + ps.p.toNat * 8 + ps.n.toNat * 8 + bwenAlign8 ps.p.toNat
  let hdrWs' : List (BitVec 64) :=
    [if finalCert then 1#64 else 0#64, st'.cert.D_lo, st'.cert.P_hi,
      st'.cert.gap_hi, st'.iters, st'.cert.screenedCount, ps.n, ps.p]
  have hm1 : ((ProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps pbP ⋆ RprobTail) ⋆
      (array64 workPtr hdrWs' ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
        VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆
        Rtail ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [hdrAndOut, hdrWs'] at hm' ⊢; exact sep_cast hm' (by fperm)
  have hm2 := sep_mono hFromProb hm1
  rw [sep_emp] at hm2
  have hm3 : ((array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
      VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆ Rtail) ⋆
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [hdrAndOut, hdrWs'] at hm2 ⊢; exact sep_cast hm2 (by fperm)
  obtain ⟨⟨wb', hwbL, htake, hbeta⟩, hmWb⟩ := sep_map_exists
    (P' := fun (s : { wb' : List UInt8 // wb'.length = wwsZ.length * 8 ∧
        wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
        (wb'.drop bwenOutHdrBytes).take (8 * ps.p.toNat) = bytes64 sb'.betaWs }) =>
      bytes workPtr s.val)
    (fun mW hmW =>
      let ⟨wb', hwbL, hmWb', htake, hbeta⟩ := hRevState hdrWs' ps cfg st' sb' mW rfl hwf hptrs hmW
      ⟨⟨wb', hwbL, htake, hbeta⟩, hmWb'⟩)
    hm3
  have hrc01 : (if finalCert then 1#64 else 0#64) = 0#64 ∨
      (if finalCert then 1#64 else 0#64) = 1#64 := by cases finalCert <;> simp
  refine hQ (if finalCert then 1#64 else 0#64) wb' m' (by omega) hrc01
    (sep_cast hmWb (by fperm)) ?_ ?_ ?_
  · intro hrc1
    have hfc : finalCert = true := by
      cases finalCert
      · exact nomatch hrc1
      · rfl
    obtain ⟨P, hVal, hw⟩ := hCert hfc
    have hdecP := decodeProbWords_of_parsed_validated_eq hLayout hVal
    let hdr : OutHdr := ⟨1#64, st'.cert.D_lo, st'.cert.P_hi, st'.cert.gap_hi,
      st'.iters, st'.cert.screenedCount, ps.n, ps.p⟩
    have hhdrEq : hdrWs' = [1#64, st'.cert.D_lo, st'.cert.P_hi, st'.cert.gap_hi,
        st'.iters, st'.cert.screenedCount, ps.n, ps.p] := by dsimp only [hdrWs']; rw [hfc]; rfl
    refine ⟨pws, aws, hdrWs', sb'.betaWs, P, hdr, hpwsB, hdecP, hawsB, htake.symm,
      by rw [hhdrEq]; exact decodeOutHdr_of_words _ _ _ _ _ _ _ _ [], rfl, hVal.1, hVal.2.1,
      by rw [hwf.1, hVal.2.1], by rw [← hVal.2.1, hbeta], ?_⟩
    rw [← htolEq]; exact hw
  · intro _ _ hwNoWrap _ pws' aws' P' hpB' hdecP' haB'
    have hpEq : pws' = pws := bytes64_inj (hpB'.trans hpwsB.symm)
    have haEq : aws' = aws := bytes64_inj (haB'.trans hawsB.symm)
    subst hpEq; subst haEq
    have hVal' : ValidatedProb ps pbP P' :=
      validatedProb_of_parsed_decode hLayout hdecP' (by rwa [hpwsB])
    have hn1 := hLayout.2.2.2.2.2.2.2.1; have hnM := hLayout.2.2.2.2.2.2.2.2.1
    have hp1 := hLayout.2.2.2.2.2.2.2.2.2.1; have hpM := hLayout.2.2.2.2.2.2.2.2.2.2.1
    have hngP := hLayout.2.2.2.2.2.2.2.2.2.2.2.1
    have hcfgNe : workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ≠ 0#64 :=
      (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneed hwNoWrap).2.1
    refine ⟨sb'.betaWs, by rw [hwf.1, hVal'.2.1], by rw [← hVal'.2.1, hbeta], ?_⟩
    rw [← htolEq, ← hmaxEq]; exact hConv hcfgNe P' hVal'
  · intro _ _ _ _ _ pws' P' hpB' hdecP' _
    have hpEq : pws' = pws := bytes64_inj (hpB'.trans hpwsB.symm)
    subst hpEq
    have hdims := decodeProbWords_some_dims hdecP'
    have hnEq : ps.n = BitVec.ofNat 64 P'.n := by
      apply BitVec.eq_of_toNat_eq
      rw [hLayout.2.2.2.2.1, hdims.2.1, toNat_ofNat_lt64]
      have := hdims.2.2.2.2.2.1; unfold bwenMaxDim at this; omega
    exact ⟨hdrWs', htake.symm, by dsimp only [hdrWs']; exact hnEq⟩

/-! ## 2. Post-Parse Tier-2 WP Proofs (`post_parse_tier2_wp`) -/

public section
c0_subexpr! postParseSubT2 from bwen_verified_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0,
   to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
   to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_call "bwen_vsolv_parse_prob_arena", callSkip 1, to_jnz 1, jnzT]

end

private theorem epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {R RprobTail Rtail : Mem 64 → Prop} {fcF : Bool} {mEp : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hEp : PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail fcF mEp) :
    wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fcF) mEp := by
  unfold epilogueSub
  rcases hPtrs with ⟨hPDef, hCDef, hSDef⟩
  rcases hEp with ⟨stF, sbF, hptrsF, hwfF, hmEp, hCertF, hConvF⟩
  obtain ⟨RstF, hStF⟩ := vsolv_open_hdr stPtrWork stF sbF
  have hmEpOpen : (array64 workPtr zeroOutHdr ⋆ array64 stPtrWork (stWords stF) ⋆
      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
        OpaqueFrame RstF ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mEp := by
    rw [hStF] at hmEp; unfold OpaqueFrame; exact sep_cast hmEp (by fperm [OpaqueFrame])
  dsimp only [zeroOutHdr, stWords] at hmEpOpen
  clear hmEp
  cases fcF <;> (
    sym =>
      fsteps
      tactic =>
        refine finish_solve_and_check_t2 hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW.1 hCfgW.2
          hFromProbP hRevStateP hwfF hptrsF ?_ hCertF (fun hne => hConvF (hCDef ▸ hne))
        dsimp only; rw [← hPDef, ← hCDef, ← hSDef, hStF]
        unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc)

public theorem post_solve_tier2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (_hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {fc : Bool} {m3 : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hm3 : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      VsolvStateMem stPtrWork st2 sb2 ⋆
      (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb psP pbP P →
      Tier12SolveConverges P cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 :=
  post_solve_core_wp_gen hScreen hPins hCheckVal hRefr hRescale Tier12SolveConverges
    (fun hV hw => ⟨tier1SolveConverges_of_cert_validated hV hw, tier2SolveConverges_of_cert hw⟩)
    hLayout hnM hpM hptrs2 hwf2 hm3 hok2 hconv2 fun _ hEp =>
      epilogue_wp hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW hPtrs hFromProbP hRevStateP hEp

public theorem post_parse_tier2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreTier2Spec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg0 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwl : wlen.toNat = wb.length) (hwAl : (wlen &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hngP : psP.nGroups.toNat ≤ psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hSlabRevRaw : SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm1 : (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
        BwenVsolvStateMem stPtrWork st0 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        bytes auxPtr ab ⋆ R)) m1) :
    wp Γ Q X (postParseSubT2 auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m1 := by
  have hBufLens := parsedProbLayout_buf_lens hLayout
  change wp Γ Q X
    (postParseSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork) m1
  refine post_parse_wp_cont hInit (ret0PostQ_of_solvePostQT2 hQ) hwl hwAl hwwsZ8 hpwsB
    hn1 hnM hp1 hpM hngP hneedP hAlenAws hAuxArrEq hPtrs hprobWorkNe hwf0 hToProb hSlabRevRaw hm1
    fun cfgW st1 sbW mWS hst0 hCfgW hptrs1 hwfW hmCore =>
      hCore (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
        ⟨psP, pbP, cfgW, st1, sbW, _, hmCore, hprobWorkNe, hst0, fun _ _ => hBufLens, hwfW,
          fun fc st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
            hwf2 hm3 hok2 hconv2 =>
            post_solve_tier2_wp hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ
              hwwsZ8 hpwsB hawsB hLayout hneedP hnM hpM ⟨hCfgW.1, hCfgW.2.1⟩ hPtrs hFromProbP
              hRevStateP (vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9'
                hp10' hp11')
              hwf2 hm3
              (fun hfc => let ⟨P, hVal, _, _, _, _, _, _, hw⟩ := hok2 hfc; ⟨P, hVal, hw⟩) hconv2⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry
