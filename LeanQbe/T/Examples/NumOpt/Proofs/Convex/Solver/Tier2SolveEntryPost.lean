/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveCore
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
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

public theorem rejoin_unzeroed_ret0_t2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m)
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m :=
  hQ 0#64 wb m rfl (Or.inl rfl) hm (fun h => nomatch h)
    (fun ⟨_, hows, hne⟩ hrep _ _ => absurd (zero_hdr_word6_of_replicate hrep hows) hne)
    (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 pws P hbp hdec hwb))

public theorem rejoin_w8_ret0_t2 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hm' : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m')
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m' := by
  have hlen : (zeroOutHdr ++ wws.drop 8).length = wws.length := by simp [zeroOutHdr]; omega
  have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
      bytes workPtr (bytes64 (zeroOutHdr ++ wws.drop 8)) := by
    rw [← array64_eq_bytes workPtr _ (by omega), array64_append]; rfl
  refine hQ 0#64 (bytes64 (zeroOutHdr ++ wws.drop 8)) m'
    (by rw [bytes64_length_eq, hlen]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
    (fun ⟨ows, hows, hne⟩ _ _ _ => ?_)
    (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 pws P hbp hdec hwb))
  · have hm1 : ((array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := sep_cast hm' (by fperm)
    rw [hcomb] at hm1; exact sep_cast hm1 (by fperm)
  · rw [bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at hows
    have heq : ows = zeroOutHdr := bytes64_inj hows
    rw [heq] at hne; exact absurd rfl hne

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
    Q (0#64, ()) m' := by
  let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
  have hm1 : ((array64 workPtr zeroOutHdr ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 off) ps' ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (off + 104)) cfg' ⋆
      BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (off + 104 + 32)) st' ⋆
      VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) ⋆
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [off] at hm' ⊢; exact sep_cast hm' (by fperm)
  obtain ⟨⟨wb', hwbL, htake⟩, hmWb⟩ := sep_map_exists
    (P' := fun (s : { wb' : List UInt8 // wb'.length = wwsZ.length * 8 ∧
        wb'.take bwenOutHdrBytes = bytes64 zeroOutHdr }) => bytes workPtr s.val)
    (fun mW hmW =>
      let ⟨wb', hwbL, hmWb', htake, _⟩ := hRevRaw zeroOutHdr ps' cfg' st' sb' mW rfl hwf hmW
      ⟨⟨wb', hwbL, htake⟩, hmWb'⟩)
    hm1
  refine hQ 0#64 wb' m' (by omega) (Or.inl rfl) (sep_cast hmWb (by fperm)) (fun h => nomatch h)
    (fun ⟨ows, hows, hne⟩ _ _ _ => ?_)
    (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 pws P hbp hdec hwb))
  rw [htake] at hows; have heq : ows = zeroOutHdr := bytes64_inj hows
  rw [heq] at hne; exact absurd rfl hne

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

private c0_subexpr! postInitSub from postParseSubT2 at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_vsolv_init_state_arena", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! postSolveSub from postInitSub at
  [to_group 1, body 0, to_call "bwen_vsolv_solve_core", callSkip 1]

private c0_subexpr! epilogueSub from postSolveSub at
  [to_group 1, body 0]

private c0_subexpr! pinFallbackSub from postSolveSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_call "bwen_cert_screen", callSkip 1, to_group 1, entry,
   to_call "bwen_vsolv_apply_screen_pins", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_call "bwen_check_cert_validated", callSkip 1, to_jnz 1, jnzF]


local macro "TailMem" w:term:max a:term:max ab:term:max r:term:max rp:term:max rt:term:max :
    term =>
  `($rp ⋆ array64 $w zeroOutHdr ⋆ $rt ⋆ bytes $a $ab ⋆ $r)

local macro "CfgSt" w:term:max a:term:max pw:term:max cw:term:max sw:term:max ab:term:max
    ps:term:max pb:term:max cfg:term:max st:term:max sb:term:max r:term:max rp:term:max
    rt:term:max m:term:max : term =>
  `((ProbMem $pw $ps $pb ⋆ BwenVsolvCfgMem $cw $cfg ⋆ VsolvStateMem $sw $st $sb ⋆
    ($rp ⋆ array64 $w zeroOutHdr ⋆ $rt ⋆ bytes $a $ab ⋆ $r)) $m)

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

private theorem pin_fallback_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    {workPtr auxPtr probPtrWork cfgPtrWork stPtrWork jExit : BitVec 64}
    {savedDlo savedPhi savedGap savedRad savedCert savedErr : BitVec 64}
    {ab : List UInt8} {psP : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb}
    {cfgW : BwenVsolvCfgStruct} {st4 : BwenVsolvStateStruct} {sb2 sb6 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {Js2 : Tup Cont [[i64]]} {m6 : Mem 64}
    (hVal : ValidatedProb psP pbP P)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st4)
    (hwf6 : VsolvBufsWf P.n P.p P.ng st4 sb6)
    (hbp6 : sb6.betaPrevWs = sb2.betaWs) (hsb2L : sb2.betaWs.length = psP.p.toNat)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hm6P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st4 sb6
      R RprobTail Rtail m6)
    (hwCore : UnifiedCertWitness P sb2.betaWs cfgW.tol savedDlo savedPhi savedGap)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P', ValidatedProb psP pbP P' →
      Tier12SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs)
    (hConvCert : ∀ (bWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P bWs cfgW.tol Dlo Phi ghi →
      ∀ P', ValidatedProb psP pbP P' →
        Tier12SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) bWs)
    (hJs2 : ∀ (j' : BitVec 64) (m : Mem 64),
      PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        R RprobTail Rtail true m → Js2.1 (j', ()) m) :
    wp Γ Q X (pinFallbackSub psP.n psP.p probPtrWork cfgPtrWork stPtrWork jExit
      savedDlo savedPhi savedGap savedRad savedCert savedErr Js2) m6 := by
  unfold pinFallbackSub
  have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
  have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
  have hwf6P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st4 sb6 := by
    rwa [hPn, hPp, hPng]
  obtain ⟨Rtr0, hTr0⟩ := vsolv_split_theta_rtmp stPtrWork st4 sb6
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ psP.n.toNat ∧
      ∃ rtL : List (BitVec 64), rtL.length = psP.n.toNat ∧
        CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st4
          { sb6 with rTmpWs := rtL } R RprobTail Rtail ml)
    (fun (i, ()) _ => psP.n.toNat - i.toNat)
    (fun Jt0 hJt0 => ?_) (fun Jt0 (i, ()) ml hinvt0 iht0 => ?_)
  · sym =>
      fsteps_nogrp
      tactic => exact ⟨Nat.zero_le _, sb6.rTmpWs, hwf6P.2.2.2.2.2.2.2.2.2.2, hm6P⟩
  · rcases hinvt0 with ⟨hiLe, rtL, hrtL, hml⟩
    have hmlO : (array64 stPtrWork (stWords st4) ⋆ array64 st4.pTheta sb6.thetaWs ⋆
        array64 st4.pRTmp rtL ⋆
        OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          OpaqueFrame Rtr0 ⋆ TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
      rw [hTr0 sb6.thetaWs rtL] at hml; unfold OpaqueFrame stWords
      exact sep_cast hml (by fperm [OpaqueFrame])
    dsimp only [stWords] at hmlO; clear hml
    have hth6L : sb6.thetaWs.length = psP.n.toNat := hwf6P.2.1
    sym =>
      fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < psP.n.toNat := by omega
          have hnMax : bwenMaxDim = 1048576 := rfl
          rw [bv64_add1_toNat i (by omega)]; omega
      · tactic =>
          have hiLt : i.toNat < psP.n.toNat := by omega
          have hnMax : bwenMaxDim = 1048576 := rfl
          have hi1 := bv64_add1_toNat i (by omega)
          refine ⟨by rw [hi1]; omega,
            rtL.set i.toNat (sb6.thetaWs[i.toNat]'(by omega)), by simp [hrtL], ?_⟩
          rw [hTr0 sb6.thetaWs _]; unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc
      · ftactic =>
          let sb6b : VsolvBufs := { sb6 with rTmpWs := rtL }
          have hwf6b : VsolvBufsWf P.n P.p P.ng st4 sb6b :=
            ⟨hwf6.1, hwf6.2.1, hwf6.2.2.1, hwf6.2.2.2.1, hwf6.2.2.2.2.1, hwf6.2.2.2.2.2.1,
             hwf6.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.2.1,
             hwf6.2.2.2.2.2.2.2.2.2.1, hPn ▸ hrtL⟩
          have hm6bP : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
              st4 sb6b R RprobTail Rtail ml := by
            rw [hTr0 sb6.thetaWs rtL]; unfold OpaqueFrame at hmlO
            exact sep_cast hmlO (by fperm [OpaqueFrame])
          clear hmlO
          obtain ⟨_, hm6Rd⟩ := vsolv_open_st_rd hm6bP; dsimp only [stWords] at hm6Rd
          sym =>
            fsteps
            ftactic =>
              clear hm6Rd
              obtain ⟨Rrf, hRf⟩ := vsolv_split_refr stPtrWork st4 sb6b
              have hm6Rf : (ProbMem probPtrWork psP pbP ⋆ array64 st4.pBeta sb6b.betaWs ⋆
                  array64 st4.pR sb6b.rWs ⋆ (Rrf ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                    TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
                rw [hRf sb6b.rWs] at hm6bP; exact sep_cast hm6bP (by fperm)
              refine head_wp_call (vs := (probPtrWork, st4.pBeta, st4.pR, ())) rfl
                (hRefr (probPtrWork, st4.pBeta, st4.pR, ()) ml _ X
                  ⟨psP, pbP, P, sb6b.betaWs, sb6b.rWs, _, hm6Rf, hVal, hwf6b.1,
                    hwf6b.2.2.2.2.2.2.1, fun rWs1 m7 hr1L hm7 _ => ?_⟩)
              let sb7 : VsolvBufs := { sb6b with rWs := rWs1 }
              have hwf7 : VsolvBufsWf P.n P.p P.ng st4 sb7 :=
                ⟨hwf6b.1, hwf6b.2.1, hwf6b.2.2.1, hwf6b.2.2.2.1, hwf6b.2.2.2.2.1,
                 hwf6b.2.2.2.2.2.1, hr1L, hwf6b.2.2.2.2.2.2.2.1, hwf6b.2.2.2.2.2.2.2.2.1,
                 hwf6b.2.2.2.2.2.2.2.2.2.1, hwf6b.2.2.2.2.2.2.2.2.2.2⟩
              have hm7P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
                  st4 sb7 R RprobTail Rtail m7 := by
                rw [hRf rWs1]; exact sep_cast hm7 (by fperm)
              clear hm7
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun (xs : Tup Val [.bool]) m =>
                      ∃ (stR : BwenVsolvStateStruct) (sbR : VsolvBufs),
                        VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stR ∧
                        VsolvBufsWf P.n P.p P.ng stR sbR ∧ sbR.betaPrevWs = sb2.betaWs ∧
                        CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
                          stR sbR R RprobTail Rtail m ∧
                        (xs.1 = true → UnifiedCertWitness P sbR.betaWs cfgW.tol
                          stR.cert.D_lo stR.cert.P_hi stR.cert.gap_hi))
                    (fun _ ⟨pc, ⟨⟩⟩ mR hR => ?_) (fun _Jr hJr => ?_)
                  · rcases hR with ⟨stR, sbR, hptrsR, hwfR, hbpR, hmR, hCertR⟩
                    have hwfRP : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat
                        stR sbR := by rwa [hPn, hPp, hPng]
                    cases pc
                    rotate_left 1
                    · sym =>
                        fsteps
                        tactic =>
                          refine hJs2 jExit _ ⟨stR, sbR, hptrsR, hwfRP, sep_cast hmR (by fperm),
                            fun _ => ⟨P, hVal, hCertR rfl⟩,
                            fun _ => hConvCert sbR.betaWs _ _ _ (hCertR rfl)⟩
                    obtain ⟨Rrb, hRb⟩ := vsolv_split_rollback stPtrWork stR sbR
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group
                          (fun (_ : Tup Val [i64, i64]) m =>
                            PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP
                              pbP cfgW R RprobTail Rtail true m)
                          (fun _ ⟨jFin, _, ⟨⟩⟩ mFin hFin => hJs2 jFin mFin hFin)
                          (fun _Jrb hJrb => ?_)
                        sym =>
                          fsteps_nogrp
                          ftactic => {
                        refine wp_loop_inv (ts := [i64])
                          (fun (j, ()) mlB => j.toNat ≤ psP.p.toNat ∧
                            ∃ bL : List (BitVec 64), bL.length = psP.p.toNat ∧
                              (∀ k, k < j.toNat → bL.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
                              CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
                                cfgW stR { sbR with betaWs := bL } R RprobTail Rtail mlB)
                          (fun (j, ()) _ => psP.p.toNat - j.toNat)
                          (fun J4 hJ4 => ?_) (fun J4 (j, ()) mlB hinv4 ih4 => ?_)
                        · sym =>
                            fsteps_nogrp
                            tactic =>
                              exact ⟨Nat.zero_le _, sbR.betaWs, hwfRP.1,
                                fun _ hk => absurd hk (Nat.not_lt_zero _), hmR⟩
                        · rcases hinv4 with ⟨hjLe, bL, hbL, hbEq, hmlB⟩
                          have hmlO : (array64 stPtrWork (stWords stR) ⋆ array64 stR.pBeta bL ⋆
                              array64 stR.pBetaPrev sb2.betaWs ⋆
                              OpaqueFrame (ProbMem probPtrWork psP pbP ⋆
                                BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rrb ⋆
                                TailMem workPtr auxPtr ab R RprobTail Rtail)) mlB := by
                            rw [hRb bL, hbpR] at hmlB; unfold OpaqueFrame stWords
                            exact sep_cast hmlB (by fperm [OpaqueFrame])
                          dsimp only [stWords] at hmlO; clear hmlB
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hjLt : j.toNat < psP.p.toNat := by omega
                                have hpMax : bwenMaxDim = 1048576 := rfl
                                rw [bv64_add1_toNat j (by omega)]; omega
                            · tactic =>
                                have hjLt : j.toNat < psP.p.toNat := by omega
                                have hpMax : bwenMaxDim = 1048576 := rfl
                                have hj1 := bv64_add1_toNat j (by omega)
                                refine ⟨by rw [hj1]; omega,
                                  bL.set j.toNat (sb2.betaWs[j.toNat]'(by omega)), by simp [hbL],
                                  ?_, ?_⟩
                                · intro k hk; rw [hj1] at hk
                                  by_cases hkj : k = j.toNat
                                  · subst hkj
                                    rw [GrindCheckers.Common.getD_eq_getElem _ _ _
                                        (by simp [hbL]; omega),
                                      List.getElem_set_self,
                                      GrindCheckers.Common.getD_eq_getElem sb2.betaWs _ _
                                        (by rw [hsb2L]; omega)]
                                  · rw [GrindCheckers.Common.getD_eq_getElem _ _ _
                                        (by simp [hbL]; omega),
                                      List.getElem_set_ne (by omega),
                                      ← GrindCheckers.Common.getD_eq_getElem _ _ _ (by omega)]
                                    exact hbEq k (by omega)
                                · rw [hRb _, hbpR]; unfold OpaqueFrame at *
                                  dsimp only [stWords] at *; framecalc
                            · ftactic =>
                                have hbFull : bL = sb2.betaWs :=
                                  list_eq_of_getD (by rw [hbL, hsb2L]) fun k hk =>
                                    hbEq k (by omega)
                                subst hbFull
                                let sbRb : VsolvBufs := { sbR with betaWs := sb2.betaWs }
                                have hmlRb : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork
                                    ab psP pbP cfgW stR sbRb R RprobTail Rtail mlB := by
                                  rw [hRb sb2.betaWs, hbpR]; unfold OpaqueFrame at hmlO
                                  dsimp only [sbRb] at *
                                  exact sep_cast hmlO (by fperm [OpaqueFrame])
                                clear hmlO
                                let Rtr2 : Mem 64 → Prop :=
                                  array64 stR.pBeta sbRb.betaWs ⋆
                                  array (t := i8) stR.pScreen sbRb.scrBs ⋆
                                  array64 stR.pColNorm2 sbRb.cn2Ws ⋆
                                  array64 stR.pColNormHi sbRb.cnhWs ⋆
                                  array64 stR.pGrpFrob sbRb.gfrobWs ⋆
                                  array64 stR.pR sbRb.rWs ⋆
                                  array64 stR.pWork2n sbRb.w2nWs ⋆
                                  array64 stR.pBetaPrev sbRb.betaPrevWs ⋆
                                  array64 stR.pBetaTmp sbRb.betaTmpWs
                                have hTr2 : ∀ (c' : BwenCertOutStruct)
                                    (thWs' rTmpWs' : List (BitVec 64)),
                                    VsolvStateMem stPtrWork { stR with cert := c' }
                                      { sbRb with thetaWs := thWs', rTmpWs := rTmpWs' } =
                                    (array64 stPtrWork (stWords { stR with cert := c' }) ⋆
                                      array64 stR.pTheta thWs' ⋆ array64 stR.pRTmp rTmpWs' ⋆
                                      OpaqueFrame Rtr2) := fun c' thWs' rTmpWs' => by
                                  unfold VsolvStateMem OpaqueFrame stWords
                                  rw [vsolv_st_words_eq]; dsimp only [Rtr2]; fperm
                                refine wp_loop_inv (ts := [i64])
                                  (fun (i2, ()) mlC => i2.toNat ≤ psP.n.toNat ∧
                                    ∃ thL : List (BitVec 64), thL.length = psP.n.toNat ∧
                                      CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab
                                        psP pbP cfgW stR { sbRb with thetaWs := thL }
                                        R RprobTail Rtail mlC)
                                  (fun (i2, ()) _ => psP.n.toNat - i2.toNat)
                                  (fun J5 hJ5 => ?_) (fun J5 (i2, ()) mlC hinv5 ih5 => ?_)
                                · sym =>
                                    fsteps_nogrp
                                    tactic => exact ⟨Nat.zero_le _, sbRb.thetaWs, hwfRP.2.1, hmlRb⟩
                                · rcases hinv5 with ⟨hi2Le, thL, hthL, hmlC⟩
                                  have hmlCO : (array64 stPtrWork (stWords stR) ⋆
                                      array64 stR.pTheta thL ⋆ array64 stR.pRTmp sbRb.rTmpWs ⋆
                                      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆
                                        BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rtr2 ⋆
                                        TailMem workPtr auxPtr ab R RprobTail Rtail)) mlC := by
                                    rw [hTr2 stR.cert thL sbRb.rTmpWs] at hmlC
                                    unfold OpaqueFrame stWords
                                    exact sep_cast hmlC (by fperm [OpaqueFrame])
                                  dsimp only [stWords] at hmlCO; clear hmlC
                                  have hrtRbL : sbRb.rTmpWs.length = psP.n.toNat :=
                                    hwfRP.2.2.2.2.2.2.2.2.2.2
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hi2Lt : i2.toNat < psP.n.toNat := by omega
                                        have hnMax : bwenMaxDim = 1048576 := rfl
                                        rw [bv64_add1_toNat i2 (by omega)]; omega
                                    · tactic =>
                                        have hi2Lt : i2.toNat < psP.n.toNat := by omega
                                        have hnMax : bwenMaxDim = 1048576 := rfl
                                        have hi21 := bv64_add1_toNat i2 (by omega)
                                        refine ⟨by rw [hi21]; omega,
                                          thL.set i2.toNat (sbRb.rTmpWs[i2.toNat]'(by omega)),
                                          by simp [hthL], ?_⟩
                                        rw [hTr2 stR.cert _ sbRb.rTmpWs]; unfold OpaqueFrame at *
                                        dsimp only [stWords] at *; framecalc
                                    · tactic =>
                                        let sbFin : VsolvBufs := { sbRb with thetaWs := thL }
                                        let certFin : BwenCertOutStruct :=
                                          { stR.cert with
                                            D_lo := savedDlo, P_hi := savedPhi,
                                            gap_hi := savedGap, rad_hi := savedRad,
                                            certified := savedCert, errCode := savedErr }
                                        let stFin : BwenVsolvStateStruct :=
                                          { stR with cert := certFin }
                                        refine ⟨stFin, sbFin, hptrsR,
                                          ⟨hsb2L, hthL, hwfRP.2.2⟩, ?_,
                                          fun _ => ⟨P, hVal, hwCore⟩, hconv2⟩
                                        rw [hTr2 certFin thL sbRb.rTmpWs]; unfold OpaqueFrame at *
                                        dsimp only [stWords, stFin, certFin] at *; framecalc
                          }
                  · obtain ⟨_, hm7Rd'⟩ := vsolv_open_st_rd hm7P
                    dsimp only [stWords] at hm7Rd'
                    sym =>
                      fsteps
                      ftactic =>
                        clear hm7Rd'
                        obtain ⟨Rrs, hRs⟩ := vsolv_split_rescale stPtrWork st4 sb7
                        have hm7Rs : (ProbMem probPtrWork psP pbP ⋆
                            (if st4.pBeta = 0#64 then emp else array64 st4.pBeta sb7.betaWs) ⋆
                            array64 st4.pR sb7.rWs ⋆ array64 st4.pTheta sb7.thetaWs ⋆
                            BwenCertOutMem stPtrWork st4.cert ⋆
                            (Rrs ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                              TailMem workPtr auxPtr ab R RprobTail Rtail)) m7 := by
                          rw [hRs sb7.thetaWs st4.cert] at hm7P; exact sep_cast hm7P (by fperm)
                        refine head_wp_call
                          (vs := (probPtrWork, st4.pBeta, st4.pR, st4.pTheta, stPtrWork, ())) rfl
                          (hRescale (probPtrWork, st4.pBeta, st4.pR, st4.pTheta, stPtrWork, ()) m7
                            _ X ⟨psP, pbP, P, sb7.betaWs, sb7.rWs, sb7.thetaWs, st4.cert, _, hm7Rs,
                              hVal, fun _ => hwf7.1, hwf7.2.2.2.2.2.2.1, hwf7.2.1,
                              fun okR th1 out5 m8 hth1L hm8 _ => ?_⟩)
                        let st5 : BwenVsolvStateStruct := { st4 with cert := out5 }
                        let sb8 : VsolvBufs := { sb7 with thetaWs := th1 }
                        have hwf8 : VsolvBufsWf P.n P.p P.ng st5 sb8 :=
                          ⟨hwf7.1, hth1L, hwf7.2.2.1, hwf7.2.2.2.1, hwf7.2.2.2.2.1,
                           hwf7.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.1,
                           hwf7.2.2.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.2.2.1,
                           hwf7.2.2.2.2.2.2.2.2.2.2⟩
                        have hm8P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP
                            pbP cfgW st5 sb8 R RprobTail Rtail m8 := by
                          rw [hRs th1 out5]; exact sep_cast hm8 (by fperm)
                        clear hm8
                        cases okR
                        · sym =>
                            fsteps
                            tactic =>
                              exact ⟨st5, sb8, hptrs2, hwf8, hbp6, hm8P, fun h => nomatch h⟩
                        obtain ⟨_, hm8Rd⟩ := vsolv_open_cfg_st_rd hm8P
                        dsimp only [stWords] at hm8Rd
                        sym =>
                          fsteps
                          ftactic =>
                            clear hm8Rd
                            obtain ⟨Rcc2, hCc2⟩ := vsolv_split_checkVal stPtrWork st5 sb8
                            have hm8CC : (ProbMem probPtrWork psP pbP ⋆
                                array64 st5.pBeta sb8.betaWs ⋆
                                array64 st5.pTheta sb8.thetaWs ⋆
                                array64 st5.pWork2n sb8.w2nWs ⋆
                                BwenCertOutMem stPtrWork st5.cert ⋆ (Rcc2 ⋆
                                  BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                  TailMem workPtr auxPtr ab R RprobTail Rtail)) m8 := by
                              rw [hCc2 sb8.w2nWs st5.cert] at hm8P
                              exact sep_cast hm8P (by fperm)
                            refine head_wp_call
                              (vs := (probPtrWork, st5.pBeta, st5.pTheta, cfgW.tol, st5.pWork2n,
                                stPtrWork, ())) rfl
                              (hCheckVal (probPtrWork, st5.pBeta, st5.pTheta, cfgW.tol, st5.pWork2n,
                                stPtrWork, ()) m8 _ X
                                ⟨psP, pbP, P, sb8.betaWs, sb8.thetaWs, sb8.w2nWs, st5.cert, _,
                                  hm8CC, hVal, hwf8.1, hwf8.2.1, hwf8.2.2.2.2.2.2.2.1,
                                  fun okC2 w2n2 out6 m9 hw2n2L hm9 hokC2 => ?_⟩)
                            let st6 : BwenVsolvStateStruct := { st5 with cert := out6 }
                            let sb9 : VsolvBufs := { sb8 with w2nWs := w2n2 }
                            have hwf9 : VsolvBufsWf P.n P.p P.ng st6 sb9 :=
                              ⟨hwf8.1, hwf8.2.1, hwf8.2.2.1, hwf8.2.2.2.1, hwf8.2.2.2.2.1,
                               hwf8.2.2.2.2.2.1, hwf8.2.2.2.2.2.2.1, hw2n2L,
                               hwf8.2.2.2.2.2.2.2.2.1, hwf8.2.2.2.2.2.2.2.2.2.1,
                               hwf8.2.2.2.2.2.2.2.2.2.2⟩
                            sym =>
                              fsteps
                              tactic =>
                                refine ⟨st6, sb9, hptrs2, hwf9, hbp6, ?_,
                                  fun h1 => (hokC2 h1).2.2.2.2.2⟩
                                rw [hCc2 w2n2 out6]; exact sep_cast hm9 (by fperm)

private theorem post_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
    (hm3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2 sb2
      R RprobTail Rtail m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb psP pbP P →
      Tier12SolveConverges P cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 := by
  unfold postSolveSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m =>
          PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
            R RprobTail Rtail fc m)
        (fun _ mEp hEp => ?_) (fun Jep hJep => ?_)
      · fsplit_wp (epilogue_wp hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW hPtrs
          hFromProbP hRevStateP hEp)
      · have hPostInit : PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
            cfgW R RprobTail Rtail fc m3 :=
          ⟨st2, sb2, hptrs2, hwf2, sep_cast hm3 (by fperm), hok2, hconv2⟩
        cases fc
        · sym => fsteps; tactic => exact hPostInit
        obtain ⟨P, hVal, hwCore⟩ := hok2 rfl
        have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
        have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
        have hConvCert : ∀ (bWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
            UnifiedCertWitness P bWs cfgW.tol Dlo Phi ghi →
            ∀ P', ValidatedProb psP pbP P' →
              Tier12SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) bWs := by
          intro bWs Dlo Phi ghi hw' P' hVal'
          have h1 := decodeProbWords_of_parsed_validated_eq hLayout hVal
          have h2 := decodeProbWords_of_parsed_validated_eq hLayout hVal'
          rw [h1, Option.some.injEq] at h2; subst h2
          exact ⟨tier1SolveConverges_of_cert_validated hVal hw', tier2SolveConverges_of_cert hw'⟩
        obtain ⟨Rst3, hSt3⟩ := vsolv_split_bprev_scr stPtrWork st2 sb2
        have hm3Open : (cell64 cfgPtrWork cfgW.tol ⋆ cell64 (cfgPtrWork + 8#64) cfgW.maxIters ⋆
            cell (t := i32) (cfgPtrWork + 16#64) cfgW.enableScreen ⋆
            cell (t := i32) (cfgPtrWork + 20#64) cfgW.checkFreq ⋆
            cell (t := i32) (cfgPtrWork + 24#64) cfgW.warmStart ⋆
            cell (t := i32) (cfgPtrWork + 28#64) cfgW.reserved ⋆
            array64 stPtrWork (stWords st2) ⋆
            OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ array64 workPtr zeroOutHdr ⋆
              array64 st2.pBeta sb2.betaWs ⋆ array64 st2.pBetaPrev sb2.betaPrevWs ⋆
              array (t := i8) st2.pScreen sb2.scrBs ⋆ OpaqueFrame Rst3 ⋆ Rtail ⋆
              bytes auxPtr ab ⋆ R)) m3 := by
          rw [bwenVsolvCfgMem_eq_cells, hSt3] at hm3
          unfold OpaqueFrame stWords; exact sep_cast hm3 (by fperm [OpaqueFrame])
        dsimp only [stWords] at hm3Open
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join0_same True (fun _ _ => ?_) (fun Jws _ => ?_)
              rotate_left 1
              · sym =>
                  fsteps_nogrp
                  · tactic => exact hPostInit
                  · tactic => trivial
                  · tactic => trivial
              sym =>
                fsteps_nogrp
                · ftactic => {
                    clear hm3Open
                    refine wp_loop_inv (ts := [i64])
                      (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                        ∃ (bpWs : List (BitVec 64)) (scrBs : List (BitVec 8)),
                          bpWs.length = psP.p.toNat ∧ scrBs.length = psP.p.toNat ∧
                          (∀ k, k < j.toNat → bpWs.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
                          CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2
                            { sb2 with betaPrevWs := bpWs, scrBs := scrBs } R RprobTail Rtail ml)
                      (fun (j, ()) _ => psP.p.toNat - j.toNat)
                      (fun J3 hJ3 => ?_) (fun J3 (j, ()) ml hinv3 ih3 => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨Nat.zero_le _, sb2.betaPrevWs, sb2.scrBs,
                            hwf2.2.2.2.2.2.2.2.2.1, hwf2.2.2.1,
                            fun _ hk => absurd hk (Nat.not_lt_zero _), hm3⟩
                    · rcases hinv3 with ⟨hjLe, bpWs, scrBs, hbpL, hscL, hbpEq, hml⟩
                      have hmlO : (array64 stPtrWork (stWords st2) ⋆ array64 st2.pBeta sb2.betaWs ⋆
                          array64 st2.pBetaPrev bpWs ⋆ array (t := i8) st2.pScreen scrBs ⋆
                          OpaqueFrame (ProbMem probPtrWork psP pbP ⋆
                            BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rst3 ⋆
                            TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
                        rw [hSt3] at hml; unfold OpaqueFrame stWords
                        exact sep_cast hml (by fperm [OpaqueFrame])
                      dsimp only [stWords] at hmlO; clear hml
                      have hsb2L : sb2.betaWs.length = psP.p.toNat := hwf2.1
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hjLt : j.toNat < psP.p.toNat := by omega
                            have hpMax : bwenMaxDim = 1048576 := rfl
                            rw [bv64_add1_toNat j (by omega)]; omega
                        · tactic =>
                            have hjLt : j.toNat < psP.p.toNat := by omega
                            have hpMax : bwenMaxDim = 1048576 := rfl
                            have hj1 := bv64_add1_toNat j (by omega)
                            refine ⟨by rw [hj1]; omega,
                              bpWs.set j.toNat (sb2.betaWs[j.toNat]'(by rw [hwf2.1]; omega)),
                              scrBs.set j.toNat 0#8, by simp [hbpL], by simp [hscL], ?_, ?_⟩
                            · intro k hk; rw [hj1] at hk
                              by_cases hkj : k = j.toNat
                              · subst hkj
                                rw [GrindCheckers.Common.getD_eq_getElem _ _ _
                                      (by simp [hbpL]; omega),
                                  List.getElem_set_self,
                                  GrindCheckers.Common.getD_eq_getElem sb2.betaWs _ _
                                    (by rw [hwf2.1]; omega)]
                              · rw [GrindCheckers.Common.getD_eq_getElem _ _ _
                                      (by simp [hbpL]; omega),
                                  List.getElem_set_ne (by omega),
                                  ← GrindCheckers.Common.getD_eq_getElem _ _ _ (by omega)]
                                exact hbpEq k (by omega)
                            · rw [hSt3]; unfold OpaqueFrame at *
                              dsimp only [stWords] at *; framecalc
                        · ftactic =>
                            have hbpFull : bpWs = sb2.betaWs :=
                              list_eq_of_getD (by rw [hbpL, hwf2.1]) fun k hk => hbpEq k (by omega)
                            subst hbpFull
                            let sb3 : VsolvBufs :=
                              { sb2 with betaPrevWs := sb2.betaWs, scrBs := scrBs }
                            have hml3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork
                                ab psP pbP cfgW st2 sb3 R RprobTail Rtail ml := by
                              rw [hSt3]; unfold OpaqueFrame at hmlO
                              exact sep_cast hmlO (by fperm [OpaqueFrame])
                            clear hmlO; obtain ⟨_, hm3Rd⟩ := vsolv_open_st_rd hml3
                            dsimp only [stWords] at hm3Rd
                            sym =>
                              fsteps
                              ftactic =>
                                clear hm3Rd
                                obtain ⟨Rscr, hScr⟩ := vsolv_split_screen stPtrWork st2 sb3
                                have hmScr : (ProbMem probPtrWork psP pbP ⋆
                                    array64 st2.pTheta sb3.thetaWs ⋆
                                    array64 st2.pColNormHi sb3.cnhWs ⋆
                                    array (t := i8) st2.pScreen sb3.scrBs ⋆
                                    BwenCertOutMem stPtrWork st2.cert ⋆ (Rscr ⋆
                                      BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                      TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
                                  rw [hScr sb3.scrBs st2.cert] at hml3
                                  exact sep_cast hml3 (by fperm)
                                refine head_wp_call
                                  (vs := (probPtrWork, st2.pTheta, st2.pColNormHi, st2.pScreen,
                                    stPtrWork, ())) rfl
                                  (hScreen (probPtrWork, st2.pTheta, st2.pColNormHi, st2.pScreen,
                                    stPtrWork, ()) ml _ X
                                    ⟨psP, pbP, P, sb3.thetaWs, sb3.cnhWs, sb3.scrBs,
                                      st2.cert, _, hmScr,
                                      hVal, by rw [hwf2.2.1, hPn], by rw [hwf2.2.2.2.2.1, hPp],
                                      by rw [hscL, hPp],
                                      fun cnt scrBs4 out3 m4 hsc4L hDlo3 hPhi3 hGap3
                                          _ _ _ _ hm4 _ => ?_⟩)
                                let st3 : BwenVsolvStateStruct := { st2 with cert := out3 }
                                let sb4 : VsolvBufs := { sb3 with scrBs := scrBs4 }
                                have hwf4 : VsolvBufsWf P.n P.p P.ng st3 sb4 := by
                                  rcases hwf2 with ⟨h1, h2, _, h4, h5, h6, h7, h8, _, h10, h11⟩
                                  rw [hPn, hPp, hPng] at *
                                  exact ⟨h1, h2, hsc4L, h4, h5, h6, h7, h8, h1, h10, h11⟩
                                have hm4P : (ProbMem probPtrWork psP pbP ⋆
                                    VsolvStateMem stPtrWork st3 sb4 ⋆
                                    (BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                      TailMem workPtr auxPtr ab R RprobTail Rtail)) m4 := by
                                  rw [hScr scrBs4 out3]; exact sep_cast hm4 (by fperm)
                                clear hm4
                                sym =>
                                  fsteps_nogrp
                                  ftactic => {
                                refine wp_join_group
                                  (fun (_ : Tup Val [i64]) m =>
                                    PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork stPtrWork
                                      ab psP pbP cfgW R RprobTail Rtail true m)
                                  (fun _ _ m1 h1 => hJep m1 h1)
                                  (fun Js1 hJs1 => ?_)
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine head_wp_call (vs := (probPtrWork, stPtrWork, ())) rfl
                                      (hPins (probPtrWork, stPtrWork, ()) m4 _ X
                                        ⟨psP, pbP, P, st3, sb4, _, hm4P, hVal, hwf4,
                                          fun ch sb5 m5 _ _ _ _ _ _ hbp5 _ _ hChEq hwf5 hm5 => ?_⟩)
                                    have hwf5P : VsolvBufsWf psP.n.toNat psP.p.toNat
                                        psP.nGroups.toNat st3 sb5 := by rwa [hPn, hPp, hPng]
                                    cases ch
                                    · have hb5E : sb5.betaWs = sb2.betaWs := hChEq rfl
                                      sym =>
                                        fsteps
                                        tactic =>
                                          refine ⟨st3, sb5, hptrs2, hwf5P,
                                            sep_cast hm5 (by fperm), ?_, ?_⟩
                                          · intro _; refine ⟨P, hVal, ?_⟩
                                            dsimp only [st3]; rw [hb5E, hDlo3, hPhi3, hGap3]
                                            exact hwCore
                                          · intro hcfgNe P' hVal'; rw [hb5E]
                                            exact hconv2 hcfgNe P' hVal'
                                    obtain ⟨_, hm5Rd⟩ := vsolv_open_st_cfg_rd hm5
                                    dsimp only [stWords] at hm5Rd
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group
                                          (fun (_ : Tup Val [i64]) m =>
                                            PostSolveInvT2 workPtr auxPtr probPtrWork cfgPtrWork
                                              stPtrWork ab psP pbP cfgW R RprobTail Rtail true m)
                                          (fun _ ⟨j2, ⟨⟩⟩ m2 h2 => hJs1 (j2, ()) m2 h2)
                                          (fun Js2 hJs2 => ?_)
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            clear hm5Rd
                                            obtain ⟨Rcc1, hCc1⟩ :=
                                              vsolv_split_checkVal stPtrWork st3 sb5
                                            have hm5CC : (ProbMem probPtrWork psP pbP ⋆
                                                array64 st3.pBeta sb5.betaWs ⋆
                                                array64 st3.pTheta sb5.thetaWs ⋆
                                                array64 st3.pWork2n sb5.w2nWs ⋆
                                                BwenCertOutMem stPtrWork st3.cert ⋆
                                                (Rcc1 ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                                  TailMem workPtr auxPtr ab R RprobTail Rtail))
                                                m5 := by
                                              rw [hCc1 sb5.w2nWs st3.cert] at hm5
                                              exact sep_cast hm5 (by fperm)
                                            refine head_wp_call
                                              (vs := (probPtrWork, st3.pBeta, st3.pTheta, cfgW.tol,
                                                st3.pWork2n, stPtrWork, ())) rfl
                                              (hCheckVal (probPtrWork, st3.pBeta, st3.pTheta,
                                                cfgW.tol, st3.pWork2n, stPtrWork, ()) m5 _ X
                                                ⟨psP, pbP, P, sb5.betaWs, sb5.thetaWs, sb5.w2nWs,
                                                  st3.cert, _, hm5CC, hVal, hwf5.1, hwf5.2.1,
                                                  hwf5.2.2.2.2.2.2.2.1,
                                                  fun okC1 w2n1 out4 m6 hw2n1L hm6 hokC1 => ?_⟩)
                                            let st4 : BwenVsolvStateStruct :=
                                              { st3 with cert := out4 }
                                            let sb6 : VsolvBufs := { sb5 with w2nWs := w2n1 }
                                            have hwf6 : VsolvBufsWf P.n P.p P.ng st4 sb6 :=
                                              ⟨hwf5.1, hwf5.2.1, hwf5.2.2.1, hwf5.2.2.2.1,
                                               hwf5.2.2.2.2.1, hwf5.2.2.2.2.2.1,
                                               hwf5.2.2.2.2.2.2.1, hw2n1L,
                                               hwf5.2.2.2.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.2.2.2.1,
                                               hwf5.2.2.2.2.2.2.2.2.2.2⟩
                                            have hm6P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork
                                                stPtrWork ab psP pbP cfgW st4 sb6 R RprobTail Rtail
                                                m6 := by
                                              rw [hCc1 w2n1 out4]; exact sep_cast hm6 (by fperm)
                                            clear hm6
                                            cases okC1
                                            · sym =>
                                                fstep
                                                ftactic =>
                                                  have hwCore3 : UnifiedCertWitness P sb2.betaWs
                                                      cfgW.tol out3.D_lo out3.P_hi out3.gap_hi := by
                                                    rw [hDlo3, hPhi3, hGap3]; exact hwCore
                                                  exact pin_fallback_wp hRefr hRescale hCheckVal
                                                    hVal (st4 := st4) hptrs2 hwf6 hbp5 hwf2.1
                                                    hnM hpM hm6P hwCore3 hconv2 hConvCert
                                                    (Js2 := (Js2, ()))
                                                    fun j' m' h' => hJs2 (j', ()) m' h'
                                            · sym =>
                                                fsteps
                                                tactic =>
                                                  have hwC1 := (hokC1 rfl).2.2.2.2.2
                                                  have hwf6P : VsolvBufsWf psP.n.toNat psP.p.toNat
                                                      psP.nGroups.toNat st4 sb6 := by
                                                    rwa [hPn, hPp, hPng]
                                                  refine ⟨st4, sb6, hptrs2, hwf6P,
                                                    sep_cast hm6P (by fperm),
                                                    fun _ => ⟨P, hVal, hwC1⟩,
                                                    fun _ => hConvCert sb6.betaWs _ _ _ hwC1⟩
                                  }
                  }
                · tactic => exact hPostInit
          · tactic => exact hPostInit

private theorem post_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreTier2Spec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg3 : BwenVsolvCfgStruct}
    {st1 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m2 : Mem 64}
    (hQ : SolvePostQT2 probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hCfg3 : CfgAfterAux aws cfg3)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64) (hst0 : stPtrWork ≠ 0#64)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1)
    (hwf0 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sb0)
    (hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
      array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2) :
    wp Γ Q X (postInitSub auxPtr alen workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork) m2 := by
  unfold postInitSub
  let Rws : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs),
          CfgAfterAux aws cfgW ∧ VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW ∧
          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
            array64 auxPtr aws ⋆ OpaqueFrame Rws) m)
        (fun _ mWS hWS => ?_) (fun _Jws hJws => ?_)
      rotate_left 1
      · have hpMax : bwenMaxDim = 1048576 := rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgeP : 24 + psP.p.toNat * 8 ≤ alen.toNat := by omega
              have hSpAux1 : array64 auxPtr aws =
                  (array64 auxPtr (aws.take 3) ⋆
                    array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                    array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                      (aws.drop (3 + psP.p.toNat))) := by
                rw [array64_split_at auxPtr aws 3 (by omega),
                  array64_split_at (auxPtr + BitVec.ofNat 64 (8 * 3))
                    (aws.drop 3) psP.p.toNat (by simp; omega),
                  List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                  show 8 * 3 + 8 * psP.p.toNat = 8 * (3 + psP.p.toNat) by omega,
                  show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl]
                fperm
              let cfgW1 : BwenVsolvCfgStruct := { cfg3 with warmStart := 1#32 }
              rw [bwenVsolvCfgMem_eq_cells] at hm2S
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                      ∃ betaWsL : List (BitVec 64), betaWsL.length = psP.p.toNat ∧
                        (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                          VsolvStateMem stPtrWork st1 { sb0 with betaWs := betaWsL } ⋆
                          array64 auxPtr aws ⋆ OpaqueFrame Rws) ml)
                    (fun (j, ()) _ => psP.p.toNat - j.toNat)
                    (fun J1 hJ1 => ?_) (fun J1 (j, ()) ml hinv1 ih1 => ?_)
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        refine ⟨Nat.zero_le _, sb0.betaWs, hwf0.1, ?_⟩
                        rw [bwenVsolvCfgMem_eq_cells]; framecalc
                  · rcases hinv1 with ⟨hjLe, betaWsL, hbL, hml⟩
                    obtain ⟨RstB, hStB⟩ := vsolv_split_beta stPtrWork st1 sb0
                    have hmlO : (array64 stPtrWork (stWords st1) ⋆ array64 st1.pBeta betaWsL ⋆
                        array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                        OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆ OpaqueFrame RstB ⋆
                          array64 auxPtr (aws.take 3) ⋆
                          array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                            (aws.drop (3 + psP.p.toNat)) ⋆ OpaqueFrame Rws)) ml := by
                      rw [hStB, hSpAux1] at hml; unfold OpaqueFrame stWords
                      exact sep_cast hml (by fperm [OpaqueFrame])
                    dsimp only [stWords] at hmlO
                    clear hml
                    have hAuxL : ((aws.drop 3).take psP.p.toNat).length = psP.p.toNat := by
                      simp; omega
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hjLt : j.toNat < psP.p.toNat := by omega
                          rw [bv64_add1_toNat j (by omega)]; omega
                      · tactic =>
                          have hjLt : j.toNat < psP.p.toNat := by omega
                          have hj1 := bv64_add1_toNat j (by omega)
                          refine ⟨by rw [hj1]; omega,
                            betaWsL.set j.toNat
                              (((aws.drop 3).take psP.p.toNat)[j.toNat]'(by omega)),
                            by simp [hbL], ?_⟩
                          rw [hStB, hSpAux1]; unfold OpaqueFrame at *
                          dsimp only [stWords] at *; framecalc
                      · ftactic =>
                          let sbW1 : VsolvBufs := { sb0 with betaWs := betaWsL }
                          have hwfW1 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat
                              st1 sbW1 :=
                            ⟨hbL, hwf0.2.1, hwf0.2.2.1, hwf0.2.2.2.1, hwf0.2.2.2.2.1,
                             hwf0.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.1,
                             hwf0.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.1,
                             hwf0.2.2.2.2.2.2.2.2.2.2⟩
                          have hmlB : (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                              VsolvStateMem stPtrWork st1 sbW1 ⋆ array64 auxPtr aws ⋆
                              OpaqueFrame Rws) ml := by
                            rw [hStB, hSpAux1]; unfold OpaqueFrame at hmlO
                            exact sep_cast hmlO (by fperm [OpaqueFrame])
                          clear hmlO
                          sym =>
                            fstep; fsteps_nogrp
                            · ftactic =>
                                have hgeN : 24 + psP.p.toNat * 8 + psP.n.toNat * 8 ≤
                                    alen.toNat := by omega
                                have hSpAux2 : array64 auxPtr aws =
                                    (array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                      array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                                        ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                      array64 (auxPtr + BitVec.ofNat 64
                                          (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                        (aws.drop (3 + psP.p.toNat + psP.n.toNat))) := by
                                  rw [array64_split_at auxPtr aws (3 + psP.p.toNat) (by omega),
                                    array64_split_at _ (aws.drop (3 + psP.p.toNat)) psP.n.toNat
                                      (by simp; omega), List.drop_drop, BitVec.add_assoc,
                                    ← BitVec.ofNat_add, show 8 * (3 + psP.p.toNat) +
                                      8 * psP.n.toNat = 8 * (3 + psP.p.toNat + psP.n.toNat) by
                                      omega]
                                  fperm
                                let cfgW2 : BwenVsolvCfgStruct := { cfgW1 with warmStart := 2#32 }
                                rw [bwenVsolvCfgMem_eq_cells] at hmlB
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_loop_inv (ts := [i64])
                                      (fun (i, ()) ml2 => i.toNat ≤ psP.n.toNat ∧
                                        ∃ thWsL : List (BitVec 64), thWsL.length = psP.n.toNat ∧
                                          (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                            VsolvStateMem stPtrWork st1
                                              { sbW1 with thetaWs := thWsL } ⋆
                                            array64 auxPtr aws ⋆ OpaqueFrame Rws) ml2)
                                      (fun (i, ()) _ => psP.n.toNat - i.toNat)
                                      (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml2 hinv2 ih2 => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          refine ⟨Nat.zero_le _, sbW1.thetaWs, hwfW1.2.1, ?_⟩
                                          rw [bwenVsolvCfgMem_eq_cells]; framecalc
                                    · rcases hinv2 with ⟨hiLe, thWsL, hthL, hml2⟩
                                      obtain ⟨RstT, hStT⟩ := vsolv_split_theta stPtrWork st1 sbW1
                                      have hml2O : (array64 stPtrWork (stWords st1) ⋆
                                          array64 st1.pTheta thWsL ⋆
                                          array64 (auxPtr + 24#64 + psP.p * 8#64)
                                            ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                          OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                            OpaqueFrame RstT ⋆
                                            array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                            array64 (auxPtr + BitVec.ofNat 64
                                                (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                              (aws.drop (3 + psP.p.toNat + psP.n.toNat)) ⋆
                                            OpaqueFrame Rws)) ml2 := by
                                        rw [hStT, hSpAux2] at hml2
                                        rw [aux_theta_base_eq auxPtr psP.p hpM]
                                        unfold OpaqueFrame stWords
                                        exact sep_cast hml2 (by fperm [OpaqueFrame, stWords])
                                      dsimp only [stWords] at hml2O; clear hml2
                                      have hAuxL2 : ((aws.drop (3 + psP.p.toNat)).take
                                          psP.n.toNat).length = psP.n.toNat := by simp; omega
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hiLt : i.toNat < psP.n.toNat := by omega
                                            rw [bv64_add1_toNat i (by omega)]; omega
                                        · tactic =>
                                            have hiLt : i.toNat < psP.n.toNat := by omega
                                            have hi1 := bv64_add1_toNat i (by omega)
                                            refine ⟨by rw [hi1]; omega, thWsL.set i.toNat
                                              (((aws.drop (3 + psP.p.toNat)).take
                                                psP.n.toNat)[i.toNat]'(by omega)),
                                              by simp [hthL], ?_⟩
                                            rw [hStT, hSpAux2,
                                              ← aux_theta_base_eq auxPtr psP.p hpM]
                                            unfold OpaqueFrame at *
                                            dsimp only [stWords] at *; framecalc
                                        · tactic =>
                                            let sbW2 : VsolvBufs := { sbW1 with thetaWs := thWsL }
                                            have hwfW2 : VsolvBufsWf psP.n.toNat psP.p.toNat
                                                psP.nGroups.toNat st1 sbW2 :=
                                              ⟨hwfW1.1, hthL, hwfW1.2.2.1, hwfW1.2.2.2.1,
                                               hwfW1.2.2.2.2.1, hwfW1.2.2.2.2.2.1,
                                               hwfW1.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.1,
                                               hwfW1.2.2.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.2.2.1,
                                               hwfW1.2.2.2.2.2.2.2.2.2.2⟩
                                            refine ⟨cfgW2, sbW2, hCfg3, hwfW2, ?_⟩
                                            rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
                                            unfold OpaqueFrame at hml2O
                                            exact sep_cast hml2O (by fperm [OpaqueFrame])
                            · tactic => exact ⟨cfgW1, sbW1, hCfg3, hwfW1, hmlB⟩
          · tactic => exact ⟨cfg3, sb0, hCfg3, hwf0, hm2S⟩
      rcases hWS with ⟨cfgW, sbW, hCfgW, hwfW, hmWS⟩
      unfold OpaqueFrame Rws at hmWS
      have hmCore : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st1 sbW
          R RprobTail Rtail mWS := by
        rw [← hAuxArrEq] at hmWS
        have hm1 : ((bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ emp) ⋆
            (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
              array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS := by
          rw [sep_emp]; exact sep_cast hmWS (by fperm)
        exact sep_cast (sep_mono (fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0)) hm1) (by fperm)
      clear hmWS; have hBufLens := parsedProbLayout_buf_lens hLayout
      sym =>
        fsteps
        ftactic =>
          refine head_wp_call (vs := (probPtrWork, cfgPtrWork, stPtrWork, ())) rfl
            (hCore (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
              ⟨psP, pbP, cfgW, st1, sbW, _, hmCore, hprobWorkNe, hst0, fun _ _ => hBufLens, hwfW,
                fun fc st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
                  hwf2 hm3 hok2 hconv2 => ?_⟩)
          have hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 :=
            vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
          fsplit_wp (post_solve_wp hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ
            hwwsZ8 hpwsB hawsB
            hLayout hneedP hnM hpM hCfgW hPtrs hFromProbP hRevStateP hptrs2 hwf2 hm3
            (fun hfc => let ⟨P, hVal, _, _, _, _, _, _, hw⟩ := hok2 hfc; ⟨P, hVal, hw⟩) hconv2)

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
  unfold postParseSubT2
  let Rblk6 : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆
    BwenVsolvStateMem stPtrWork st0 ⋆
    VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆ R
  have hmB6 : (cell64 cfgPtrWork cfg0.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg0.maxIters ⋆
      cell (t := i32) (cfgPtrWork + 16#64) cfg0.enableScreen ⋆
      cell (t := i32) (cfgPtrWork + 20#64) cfg0.checkFreq ⋆
      cell (t := i32) (cfgPtrWork + 24#64) cfg0.warmStart ⋆
      cell (t := i32) (cfgPtrWork + 28#64) cfg0.reserved ⋆
      array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m1 := by
    rw [bwenVsolvCfgMem_eq_cells, hAuxArrEq] at hm1
    unfold OpaqueFrame Rblk6; exact sep_cast hm1 (by fperm)
  clear hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ cfg1 : BwenVsolvCfgStruct, cfg1.tol = vsolvEffTolBits aws ∧
          cfg1.maxIters = 5000#64 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg1 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ8 hJ8 => ?_) (fun _J8 hJ8 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge8 : (8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h1 : 1 ≤ aws.length := by change 8 ≤ alen.toNat at hge8; omega
              refine ⟨⟨aws.getD 0 0#64, 5000#64, 1#32, 10#32, 0#32, 0#32⟩,
                vsolv_eff_tol_ge8 h1, rfl, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells,
                GrindCheckers.Common.getD_eq_getElem aws 0 0#64 (by omega)]
              framecalc
          · tactic =>
              have hlt8 : ¬(8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h0 : aws.length = 0 := by change ¬(8 ≤ alen.toNat) at hlt8; omega
              refine ⟨⟨vsolvDefaultTolBits, 5000#64, 1#32, 10#32, 0#32, 0#32⟩,
                vsolv_eff_tol_lt8 h0, rfl, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells]; dsimp only [vsolvDefaultTolBits]; framecalc
      rcases hJ8 with ⟨cfg1, htol1, hmax1, hmJ8⟩
      rw [bwenVsolvCfgMem_eq_cells] at hmJ8
      refine wp_join0
        (fun m => ∃ cfg2 : BwenVsolvCfgStruct, CfgAfterAux aws cfg2 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg2 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ16 hJ16 => ?_) (fun _J16 hJ16 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have hposN : (0 : BitVec 64).toNat < (aws[1]'(by omega)).toNat := by assumption
              have hpos : (0#64 : BitVec 64) < aws.getD 1 0#64 := by
                rw [← h1E, BitVec.lt_def]; exact hposN
              refine ⟨{ cfg1 with maxIters := aws.getD 1 0#64 },
                ⟨htol1, vsolv_eff_max_ge16_pos _ h2 hpos rfl⟩, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells, ← h1E]; framecalc
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have h0 : aws.getD 1 0#64 = 0#64 := by
                have hn : (aws[1]'(by omega)).toNat ≤ 0 := by omega
                rw [← h1E]; apply BitVec.eq_of_toNat_eq
                change (aws[1]'(by omega)).toNat = 0; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_ge16_zero cfg1 h2 h0 hmax1⟩, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells]; exact hmJ8
          · tactic =>
              have hlt16 : ¬(16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have hlt2 : aws.length < 2 := by change ¬(16 ≤ alen.toNat) at hlt16; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_lt16 cfg1 hlt2 hmax1⟩, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells]; exact hmJ8
      rcases hJ16 with ⟨cfg2, hCfg2, hmJ16⟩
      rw [bwenVsolvCfgMem_eq_cells] at hmJ16
      refine wp_join0
        (fun m => ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ24 hJ24 => ?_) (fun _J24 hJ24 => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have hge24 : (24 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h3 : 3 ≤ aws.length := by change 24 ≤ alen.toNat at hge24; omega
              have hMk : ∀ (e c : BitVec 32) m',
                  (cell64 cfgPtrWork cfg2.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg2.maxIters ⋆
                    cell (t := i32) (cfgPtrWork + 16#64) e ⋆
                    cell (t := i32) (cfgPtrWork + 20#64) c ⋆
                    cell (t := i32) (cfgPtrWork + 24#64) cfg2.warmStart ⋆
                    cell (t := i32) (cfgPtrWork + 28#64) cfg2.reserved ⋆
                    array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' →
                  ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
                    (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' :=
                fun e c _ hm' => ⟨⟨cfg2.tol, cfg2.maxIters, e, c, cfg2.warmStart, cfg2.reserved⟩,
                  ⟨hCfg2.1, hCfg2.2⟩,
                  by rw [bwenVsolvCfgMem_eq_cells]; exact sep_cast hm' (by fperm)⟩
              sym =>
                fsteps
                · tactic =>
                    exact hMk 1#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 1#32 cfg2.checkFreq _ (by framecalc)
                · tactic =>
                    exact hMk 0#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 0#32 cfg2.checkFreq _ (by framecalc)
          · tactic => exact ⟨cfg2, hCfg2, by rw [bwenVsolvCfgMem_eq_cells]; exact hmJ16⟩
      rcases hJ24 with ⟨cfg3, hCfg3, hmJ24⟩
      unfold OpaqueFrame Rblk6 at hmJ24
      have hmInit : (BwenProbMem probPtrWork psP ⋆ BwenVsolvStateMem stPtrWork st0 ⋆
          (bytes probPtr pb ⋆ array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
            VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
            array64 auxPtr aws ⋆ R)) mJ24 := sep_cast hmJ24 (by fperm)
      clear hmJ24
      sym =>
        fsteps
        ftactic =>
          by_cases hst0 : stPtrWork = 0#64
          · refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
              (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
                ⟨fun _ => ?_, fun _ h => absurd hst0 h⟩)
            sym =>
              fsteps
              tactic =>
                refine rejoin_slab_ret0_t2 hQ hwwsZ8 (hwf0 st0) hSlabRevRaw
                  (by rw [← hAuxArrEq, hPtrs.1, hPtrs.2.1, hPtrs.2.2] at hmInit
                      exact sep_cast hmInit (by fperm))
                  fun hwNW _ _ _ _ _ _ _ _ _ =>
                    (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneedP hwNW).2.2
                      (hPtrs.2.2 ▸ hst0)
          refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
            (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
              ⟨fun h => by rcases h with h | h <;> contradiction,
               fun _ _ => ⟨psP, st0, _, hmInit, fun okI st1 m2 hm2 hCompI hokI => ?_⟩⟩)
          cases okI
          · exact absurd (hCompI hwAl hn1 hnM hp1 hpM hngP (by omega)) Bool.false_ne_true
          have hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 :=
            vsolvPtrsAt_of_initLayout (hokI rfl).2.2.2.2.2.2.2
          have hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
              array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
                array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2 := by
            rw [vsolvStateMem_eq_of_ptrs hptrs1]; unfold OpaqueFrame
            exact sep_cast hm2 (by fperm)
          clear hm2
          sym =>
            fstep
            ftactic =>
              fsplit_wp (post_init_wp hCore hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ
                hwwsZ8 hpwsB
                hawsB hLayout hneedP hnM hpM hAlenAws hAuxArrEq hCfg3 hPtrs hprobWorkNe
                hst0 hToProb hFromProbP hRevStateP hptrs1 (hwf0 st1) hm2S)


end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry
