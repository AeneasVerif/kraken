/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.GapSafeScreen
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CertScreen
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.VerifiedSolveCore
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.SglBisectAlpha
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.RescaleDual
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CheckCert
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ParseAndEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SizingAndInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlasKernels
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrimalLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.PrecomputeNorms
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.MonotoneCcd
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2Elitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2Sgl
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.BlockCycleAndPins
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryPost
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.ScreenSound`: Certified Gap-Safe `screen[0..p)` Soundness (`<= std3`)

Proves that whenever `bwen_verified_solve_arena` returns `rc = 1#64`, the output screening bytes
`screen[0..p)` written at `work[64 + 8*p + 8*n .. 64 + 8*p + 8*n + p)` carry a verified
`ScreenFlagCert` certificate (`BwenVsolvScreenBytesWitness`), implying for EVERY
`[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`) and EVERY global minimizer `(β*, s*)` of `P` over `R^p`:
- `screen[j] = 1` (`BWEN_SCREEN_ZERO`) → `β* j = 0`
- `screen[j] = 2` (`BWEN_SCREEN_LO`) → `∃ l, P.lo j = some l ∧ β* j = ofRat l`
- `screen[j] = 3` (`BWEN_SCREEN_HI`) → `∃ h, P.hi j = some h ∧ β* j = ofRat h`

Packages `bwenVerifiedSolverScreenEnv` and `bwenVerifiedSolverScreenModule_ok` (`58` fns, `<= std3`)
on the exact same `Src.VerifiedSolver.bwenVerifiedSolverMod` with zero edits to `*Specs.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.ScreenSound

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.SglBisectAlpha
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.RescaleDual
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrecomputeNorms
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.MonotoneCcd
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Elitist
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Sgl
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.ArenaInit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Certified Gap-Safe Screening Byte Witness & Arena Contract -/

/-- Certified Gap-Safe screening property for a `p`-byte `scrBs` output buffer relative to `P`:
holds whenever `P` is a Tier-1 problem (`gKind = .bwen ∨ gWeight = 0`) and carries an explicit
universal dual-sphere certificate `(θ, rad, βScr, sScr, C)` witnessing
`ScreenFlagCert P θ rad scrBs`. -/
@[expose] public def UnifiedScreenCert (P : UnifiedProb) (scrBs : List (BitVec 8)) : Prop :=
  (∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) →
    ∃ (θ : RVec P.n) (rad : Rat) (βScr : RVec P.p) (sScr : Fin P.effNg → Rat)
      (C : Fin P.effNg → Rat),
      0 ≤ rad ∧ P.BoxFeas βScr ∧ P.NormBounds βScr sScr ∧
      (∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
      2 * (P.unifiedObj βScr sScr - (dot P.y θ - (1 / 2) * normSq θ - finSum C)) ≤
        ratSq rad ∧
      ScreenFlagCert P θ rad scrBs

/-- Byte-level certified optimality + Gap-Safe `screen[0..p)` witness for
`bwen_verified_solve_arena`. -/
@[expose] public def BwenVsolvScreenBytesWitness (pb ab wb' : List UInt8) : Prop :=
  ∃ (pws aws ows betaWs : List (BitVec 64)) (scrBs : List (BitVec 8))
    (P : UnifiedProb) (hdr : OutHdr),
    bytes64 pws = pb ∧
    decodeProbWords pws = some P ∧
    bytes64 aws = ab ∧
    bytes64 ows = wb'.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    hdr.status = 1#64 ∧ hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
    betaWs.length = P.p ∧
    bytes64 betaWs = (wb'.drop bwenOutHdrBytes).take (8 * P.p) ∧
    scrBs.length = P.p ∧
    scrBs.map UInt8.ofBitVec =
      (wb'.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
    UnifiedCertWitness P betaWs (vsolvEffTolBits aws) hdr.D_lo hdr.P_hi hdr.gap_hi ∧
    UnifiedScreenCert P scrBs

/-- Strengthened `bwen_verified_solve_arena` contract delivering `BwenVsolvScreenBytesWitness`
on `rc = 1#64`. -/
@[expose] public def bwenVerifiedSolveArenaScreenSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenVsolvScreenBytesWitness pb ab wb') →
        Q (rc, ()) m'

/-! ## 2. Memory-Uniqueness `screen[0..p)` Byte Extraction & Screening Certificate Helpers -/

private theorem array_i8_eq_bytes (a : BitVec 64) (bs : List (BitVec 8))
    (hfit : bs.length ≤ 2 ^ 64) :
    array (t := i8) a bs = bytes a (bs.map UInt8.ofBitVec) := by
  have hmap : (bs.map UInt8.ofBitVec).map UInt8.toBitVec = bs := by
    induction bs with
    | nil => rfl
    | cons b rest ih => rw [List.map_cons, List.map_cons, ih (by simp at hfit; omega)]
  have h := LeanQbe.T.FC.RegionBytes.byteArr_eq_bytes a (bs.map UInt8.ofBitVec) (by simp [hfit])
  unfold LeanQbe.T.FC.RegionBytes.byteArr at h; rwa [hmap] at h

private theorem slab_screen_bytes_eq {workPtr : BitVec 64} {wb' : List UInt8}
    {scrBs : List (BitVec 8)} {oScreen p : Nat} {Rf : Mem 64 → Prop} {mW : Mem 64}
    (hwb60 : wb'.length < 2 ^ 60) (hfit : oScreen + p ≤ wb'.length) (hscrL : scrBs.length = p)
    (hmWb : bytes workPtr wb' mW)
    (hmScr : (array (t := i8) (workPtr + BitVec.ofNat 64 oScreen) scrBs ⋆ Rf) mW) :
    scrBs.map UInt8.ofBitVec = (wb'.drop oScreen).take p := by
  have h1 : bytes workPtr wb' =
      (bytes workPtr (wb'.take oScreen) ⋆
       bytes (workPtr + BitVec.ofNat 64 oScreen) ((wb'.drop oScreen).take p) ⋆
       bytes (workPtr + BitVec.ofNat 64 (oScreen + p)) (wb'.drop (oScreen + p))) := by
    have ha := eq_append_At workPtr (wb'.take oScreen) (wb'.drop oScreen) (by simp; omega)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at ha
    have hb := eq_append_At (workPtr + BitVec.ofNat 64 oScreen) ((wb'.drop oScreen).take p)
      ((wb'.drop oScreen).drop p) (by simp; omega)
    rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop,
      BitVec.add_assoc, ← BitVec.ofNat_add] at hb
    dsimp only [bytes]; rw [ha, hb]; sep_perm
  rw [h1] at hmWb
  have hmWbMid : (Eq (((wb'.drop oScreen).take p).At (workPtr + BitVec.ofNat 64 oScreen)) ⋆
      (bytes workPtr (wb'.take oScreen) ⋆
        bytes (workPtr + BitVec.ofNat 64 (oScreen + p)) (wb'.drop (oScreen + p)))) mW :=
    sep_cast hmWb (by dsimp only [bytes]; sep_perm)
  have hlenTake : ((wb'.drop oScreen).take p).length = p := by simp; omega
  have hload1 := loadBytes_sep_At (by rw [hlenTake]; omega) hmWbMid
  rw [hlenTake] at hload1
  rw [array_i8_eq_bytes _ _ (by omega)] at hmScr
  dsimp only [bytes] at hmScr
  have hlenMap : (scrBs.map UInt8.ofBitVec).length = p := by simp [hscrL]
  have hload2 := loadBytes_sep_At (by rw [hlenMap]; omega) hmScr
  rw [hlenMap] at hload2
  exact Option.some.inj (hload2.symm.trans hload1)

private theorem unifiedScreenCert_replicate_zero {P : UnifiedProb} {betaWs : List (BitVec 64)}
    {tol Dlo Phi ghi : BitVec 64} {θ : RVec P.n} {C : Fin P.effNg → Rat}
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi)
    (_hD : f64ValRat Dlo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) :
    UnifiedScreenCert P (List.replicate P.p 0#8) := by
  intro _
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, sβ, _, _, hβ, hsβ, _, _, _⟩
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let gVal := P.unifiedObj β sβ - (dot P.y θ - (1 / 2) * normSq θ - finSum C)
  let rad := 1 + 2 * gVal.abs
  have hradNN : 0 ≤ rad := by
    have := rat_abs_nonneg gVal; dsimp only [rad]; grind
  have hsq : 2 * gVal ≤ ratSq rad := by
    have habs : gVal ≤ gVal.abs := rat_le_abs gVal
    have hnn : 0 ≤ gVal.abs := rat_abs_nonneg gVal
    have h1 : 0 ≤ ratSq (2 * gVal.abs) := ratSq_nonneg _
    dsimp only [rad]; unfold ratSq at h1 ⊢; grind
  exact ⟨θ, rad, β, sβ, C, hradNN, hβ, hsβ, hC, hsq, P.screenFlagCert_replicate_zero θ rad⟩

private theorem unifiedScreenCert_of_screenFlagCert {P : UnifiedProb} {betaWs : List (BitVec 64)}
    {tol Dlo Phi ghi radBit : BitVec 64} {θ : RVec P.n} {C : Fin P.effNg → Rat}
    {scrBs : List (BitVec 8)}
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi)
    (hD : f64ValRat Dlo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g))
    (hradNN : 0 ≤ f64ValRat radBit)
    (hradSq : 2 * f64ValRat ghi ≤ ratSq (f64ValRat radBit))
    (hCert : (∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) →
      ScreenFlagCert P θ (f64ValRat radBit) scrBs) :
    UnifiedScreenCert P scrBs := by
  intro hbwen
  rcases hw with ⟨_, _, _, _, _, _, _, _, hsub, _, sβ, _, _, hβ, hsβ, hPhi, _, _⟩
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hgapLe : P.unifiedObj β sβ - (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤
      f64ValRat ghi := by grind
  exact ⟨θ, f64ValRat radBit, β, sβ, C, hradNN, hβ, hsβ, hC, by grind, hCert hbwen⟩

/-! ## 3. Post-Solve Screening & Epilogue WP Proofs -/

private abbrev ScreenPostQ (probPtr auxPtr workPtr : BitVec 64)
    (pb ab wb : List UInt8) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
    wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
    (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
    (rc = 1#64 → BwenVsolvScreenBytesWitness pb ab wb') →
    Q (rc, ()) m'

private theorem ret0PostQ_of_screenPostQ {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : ScreenPostQ probPtr auxPtr workPtr pb ab wb R Q) :
    Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q :=
  fun wb' m' hwbL hm' _ _ => hQ 0#64 wb' m' hwbL (Or.inl rfl) hm' (fun h => nomatch h)

private def PostSolveScreenInv (workPtr auxPtr probPtrW cfgPtrW stPtrW : BitVec 64)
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
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi ∧
        UnifiedScreenCert P sb'.scrBs)

private theorem epilogue_screen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr auxPtr workPtr probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {R RprobTail Rtail : Mem 64 → Prop} {fcF : Bool} {mEp : Mem 64}
    (hQ : ScreenPostQ probPtr auxPtr workPtr pb ab wb R Q)
    (hwb60 : wb.length < 2 ^ 60)
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (htolEq : cfgW.tol = vsolvEffTolBits aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hEp : PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail fcF mEp) :
    wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fcF) mEp := by
  unfold epilogueSub
  rcases hPtrs with ⟨hPDef, hCDef, hSDef⟩
  rcases hEp with ⟨stF, sbF, hptrsF, hwfF, hmEp, hCertF⟩
  obtain ⟨RstF, hStF⟩ := vsolv_open_hdr stPtrWork stF sbF
  have hmEpOpen : (array64 workPtr zeroOutHdr ⋆ array64 stPtrWork (stWords stF) ⋆
      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
        OpaqueFrame RstF ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mEp := by
    rw [hStF] at hmEp; unfold OpaqueFrame at hmEp ⊢; exact sep_cast hmEp (by sep_perm)
  dsimp only [zeroOutHdr, stWords] at hmEpOpen
  clear hmEp
  let hdrAndOut := bwenOutHdrBytes + psP.p.toNat * 8 + psP.n.toNat * 8 + bwenAlign8 psP.p.toNat
  have hFinish : ∀ (m' : Mem 64),
      (ProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) psP pbP ⋆ RprobTail ⋆
        array64 workPtr [if fcF then 1#64 else 0#64, stF.cert.D_lo, stF.cert.P_hi,
          stF.cert.gap_hi, stF.iters, stF.cert.screenedCount, psP.n, psP.p] ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfgW ⋆
        VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) stF sbF ⋆
        Rtail ⋆ bytes auxPtr ab ⋆ R) m' →
      Q (if fcF then 1#64 else 0#64, ()) m' := by
    intro m' hm'
    let hdrWs' : List (BitVec 64) :=
      [if fcF then 1#64 else 0#64, stF.cert.D_lo, stF.cert.P_hi,
        stF.cert.gap_hi, stF.iters, stF.cert.screenedCount, psP.n, psP.p]
    have hm1 : ((ProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) psP pbP ⋆ RprobTail) ⋆
        (array64 workPtr hdrWs' ⋆
          BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfgW ⋆
          VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) stF sbF ⋆
          Rtail ⋆ bytes auxPtr ab ⋆ R)) m' := by
      dsimp only [hdrWs'] at hm' ⊢; exact sep_cast hm' (by sep_perm)
    have hm2 := sep_mono hFromProbP hm1
    rw [sep_emp] at hm2
    have hm3 : ((array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) psP ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfgW ⋆
        VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) stF sbF ⋆ Rtail) ⋆
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := by
      dsimp only [hdrAndOut, hdrWs'] at hm2 ⊢; exact sep_cast hm2 (by sep_perm)
    have hfitScr : bwenOutHdrBytes + 8 * psP.p.toNat + 8 * psP.n.toNat + psP.p.toNat ≤
        wb.length := by
      have hn1 := hLayout.2.2.2.2.2.2.2.1; have hnM := hLayout.2.2.2.2.2.2.2.2.1
      have hp1 := hLayout.2.2.2.2.2.2.2.2.2.1; have hpM := hLayout.2.2.2.2.2.2.2.2.2.2.1
      have hngP := hLayout.2.2.2.2.2.2.2.2.2.2.2.1
      have hwbEq := bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hngP
      dsimp only [bwenOutHdrBytes, bwenAlign8] at hwbEq ⊢; omega
    obtain ⟨⟨wb', hwbL, htake, hbeta, hscr⟩, hmWb⟩ := sep_map_exists
      (P' := fun (s : { wb' : List UInt8 // wb'.length = wwsZ.length * 8 ∧
          wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
          (wb'.drop bwenOutHdrBytes).take (8 * psP.p.toNat) = bytes64 sbF.betaWs ∧
          sbF.scrBs.map UInt8.ofBitVec =
            (wb'.drop (bwenOutHdrBytes + 8 * psP.p.toNat + 8 * psP.n.toNat)).take psP.p.toNat }) =>
        bytes workPtr s.val)
      (fun mW hmW => by
        obtain ⟨wb', hwbL, hmWb', htake, hbeta⟩ :=
          hRevStateP hdrWs' psP cfgW stF sbF mW rfl hwfF hptrsF hmW
        have hmScrW : (array (t := i8)
            (workPtr + BitVec.ofNat 64 (bwenOutHdrBytes + 8 * psP.p.toNat + 8 * psP.n.toNat))
            sbF.scrBs ⋆
          (array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) psP ⋆
            BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfgW ⋆
            BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) stF ⋆
            array64 stF.pBeta sbF.betaWs ⋆ array64 stF.pTheta sbF.thetaWs ⋆
            array64 stF.pColNorm2 sbF.cn2Ws ⋆ array64 stF.pColNormHi sbF.cnhWs ⋆
            array64 stF.pGrpFrob sbF.gfrobWs ⋆ array64 stF.pR sbF.rWs ⋆
            array64 stF.pWork2n sbF.w2nWs ⋆ array64 stF.pBetaPrev sbF.betaPrevWs ⋆
            array64 stF.pBetaTmp sbF.betaTmpWs ⋆ array64 stF.pRTmp sbF.rTmpWs ⋆ Rtail)) mW := by
          unfold VsolvStateMem at hmW
          have hscrPtr : stF.pScreen =
              workPtr + BitVec.ofNat 64 (bwenOutHdrBytes + 8 * psP.p.toNat + 8 * psP.n.toNat) := by
            have hp := hptrsF.2.2.1
            rwa [show psP.p.toNat * 8 = 8 * psP.p.toNat by omega,
                 show psP.n.toNat * 8 = 8 * psP.n.toNat by omega] at hp
          rw [hscrPtr] at hmW; exact sep_cast hmW (by sep_perm)
        have hscrEq := slab_screen_bytes_eq (by omega) (by omega) hwfF.2.2.1 hmWb' hmScrW
        exact ⟨⟨wb', hwbL, htake, hbeta, hscrEq⟩, hmWb'⟩)
      hm3
    have hrc01 : (if fcF then 1#64 else 0#64) = 0#64 ∨
        (if fcF then 1#64 else 0#64) = 1#64 := by cases fcF <;> simp
    refine hQ (if fcF then 1#64 else 0#64) wb' m' (by omega) hrc01
      (sep_cast hmWb (by sep_perm)) ?_
    intro hrc1
    have hfc : fcF = true := by
      cases fcF
      · exact nomatch hrc1
      · rfl
    obtain ⟨P, hVal, hw, hScrCert⟩ := hCertF hfc
    have hdecP := decodeProbWords_of_parsed_validated_eq hLayout hVal
    let hdr : OutHdr := ⟨1#64, stF.cert.D_lo, stF.cert.P_hi, stF.cert.gap_hi,
      stF.iters, stF.cert.screenedCount, psP.n, psP.p⟩
    have hhdrEq : hdrWs' = [1#64, stF.cert.D_lo, stF.cert.P_hi, stF.cert.gap_hi,
        stF.iters, stF.cert.screenedCount, psP.n, psP.p] := by dsimp only [hdrWs']; rw [hfc]; rfl
    refine ⟨pws, aws, hdrWs', sbF.betaWs, sbF.scrBs, P, hdr, hpwsB, hdecP, hawsB, htake.symm,
      by rw [hhdrEq]; exact decodeOutHdr_of_words _ _ _ _ _ _ _ _ [], rfl, hVal.1, hVal.2.1,
      by rw [hwfF.1, hVal.2.1], by rw [← hVal.2.1, hbeta], by rw [hwfF.2.2.1, hVal.2.1],
      by rw [← hVal.1, ← hVal.2.1]; exact hscr, by rw [← htolEq]; exact hw, hScrCert⟩
  cases fcF <;> (
    sym =>
      fsteps
      tactic =>
        refine hFinish _ ?_
        rw [← hPDef, ← hCDef, ← hSDef, hStF]
        unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc)

private theorem pin_fallback_screen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
    (hm6P : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      VsolvStateMem stPtrWork st4 sb6 ⋆
      (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m6)
    (hwCore : UnifiedCertWitness P sb2.betaWs cfgW.tol savedDlo savedPhi savedGap)
    (hScr6 : UnifiedScreenCert P sb6.scrBs)
    (hJs2 : ∀ (j' : BitVec 64) (m : Mem 64),
      PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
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
        (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          VsolvStateMem stPtrWork st4 { sb6 with rTmpWs := rtL } ⋆
          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) ml)
    (fun (i, ()) _ => psP.n.toNat - i.toNat)
    (fun Jt0 hJt0 => ?_) (fun Jt0 (i, ()) ml hinvt0 iht0 => ?_)
  · sym => fsteps_nogrp; tactic =>
      exact ⟨Nat.zero_le _, sb6.rTmpWs, hwf6P.2.2.2.2.2.2.2.2.2.2, hm6P⟩
  · rcases hinvt0 with ⟨hiLe, rtL, hrtL, hml⟩
    have hmlO : (array64 stPtrWork (stWords st4) ⋆ array64 st4.pTheta sb6.thetaWs ⋆
        array64 st4.pRTmp rtL ⋆
        OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
          OpaqueFrame Rtr0 ⋆
          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R))) ml := by
      rw [hTr0 sb6.thetaWs rtL] at hml; unfold OpaqueFrame stWords at hml ⊢
      exact sep_cast hml (by sep_perm)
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
          refine ⟨by rw [hi1]; omega, rtL.set i.toNat (sb6.thetaWs[i.toNat]'(by omega)),
            by simp [hrtL], ?_⟩
          rw [hTr0 sb6.thetaWs _]; unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc
      · ftactic =>
          let sb6b : VsolvBufs := { sb6 with rTmpWs := rtL }
          have hwf6b : VsolvBufsWf P.n P.p P.ng st4 sb6b :=
            ⟨hwf6.1, hwf6.2.1, hwf6.2.2.1, hwf6.2.2.2.1, hwf6.2.2.2.2.1, hwf6.2.2.2.2.2.1,
             hwf6.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.2.1,
             hwf6.2.2.2.2.2.2.2.2.2.1, hPn ▸ hrtL⟩
          have hm6bP : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
              VsolvStateMem stPtrWork st4 sb6b ⋆
              (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) ml := by
            rw [hTr0 sb6.thetaWs rtL]; unfold OpaqueFrame at hmlO ⊢
            exact sep_cast hmlO (by sep_perm)
          clear hmlO; obtain ⟨_, hm6Rd⟩ := vsolv_open_st_rd hm6bP; dsimp only [stWords] at hm6Rd
          sym =>
            fsteps
            ftactic =>
              clear hm6Rd
              obtain ⟨Rrf, hRf⟩ := vsolv_split_refr stPtrWork st4 sb6b
              have hm6Rf : (ProbMem probPtrWork psP pbP ⋆ array64 st4.pBeta sb6b.betaWs ⋆
                  array64 st4.pR sb6b.rWs ⋆ (Rrf ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                    (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                      bytes auxPtr ab ⋆ R))) ml := by
                rw [hRf sb6b.rWs] at hm6bP; exact sep_cast hm6bP (by sep_perm)
              refine head_wp_call (vs := (probPtrWork, st4.pBeta, st4.pR, ())) rfl
                (hRefr (probPtrWork, st4.pBeta, st4.pR, ()) ml _ X
                  ⟨psP, pbP, P, sb6b.betaWs, sb6b.rWs, _, hm6Rf, hVal, hwf6b.1,
                    hwf6b.2.2.2.2.2.2.1, fun rWs1 m7 hr1L hm7 _ => ?_⟩)
              let sb7 : VsolvBufs := { sb6b with rWs := rWs1 }
              have hwf7 : VsolvBufsWf P.n P.p P.ng st4 sb7 :=
                ⟨hwf6b.1, hwf6b.2.1, hwf6b.2.2.1, hwf6b.2.2.2.1, hwf6b.2.2.2.2.1,
                 hwf6b.2.2.2.2.2.1, hr1L, hwf6b.2.2.2.2.2.2.2.1, hwf6b.2.2.2.2.2.2.2.2.1,
                 hwf6b.2.2.2.2.2.2.2.2.2.1, hwf6b.2.2.2.2.2.2.2.2.2.2⟩
              have hm7P : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                  VsolvStateMem stPtrWork st4 sb7 ⋆
                  (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m7 := by
                rw [hRf rWs1]; exact sep_cast hm7 (by sep_perm)
              clear hm7
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun (xs : Tup Val [.bool]) m =>
                      ∃ (stR : BwenVsolvStateStruct) (sbR : VsolvBufs),
                        VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stR ∧
                        VsolvBufsWf P.n P.p P.ng stR sbR ∧ sbR.betaPrevWs = sb2.betaWs ∧
                        sbR.scrBs = sb6.scrBs ∧
                        (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                          VsolvStateMem stPtrWork stR sbR ⋆
                          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R))
                          m ∧
                        (xs.1 = true → UnifiedCertWitness P sbR.betaWs cfgW.tol
                          stR.cert.D_lo stR.cert.P_hi stR.cert.gap_hi))
                    (fun _ ⟨pc, ⟨⟩⟩ mR hR => ?_) (fun _Jr hJr => ?_)
                  · rcases hR with ⟨stR, sbR, hptrsR, hwfR, hbpR, hscrR, hmR, hCertR⟩
                    have hwfRP : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stR sbR := by
                      rwa [hPn, hPp, hPng]
                    cases pc
                    rotate_left 1
                    · sym =>
                        fsteps
                        tactic =>
                          exact hJs2 jExit _ ⟨stR, sbR, hptrsR, hwfRP, sep_cast hmR (by sep_perm),
                            fun _ => ⟨P, hVal, hCertR rfl, hscrR ▸ hScr6⟩⟩
                    obtain ⟨Rrb, hRb⟩ := vsolv_split_rollback stPtrWork stR sbR
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group
                          (fun (_ : Tup Val [i64, i64]) m =>
                            PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab
                              psP pbP cfgW R RprobTail Rtail true m)
                          (fun _ ⟨jFin, _, ⟨⟩⟩ mFin hFin => hJs2 jFin mFin hFin)
                          (fun _Jrb hJrb => ?_)
                        sym =>
                          fsteps_nogrp
                          ftactic => {
                        refine wp_loop_inv (ts := [i64])
                          (fun (j, ()) mlB => j.toNat ≤ psP.p.toNat ∧
                            ∃ bL : List (BitVec 64), bL.length = psP.p.toNat ∧
                              (∀ k, k < j.toNat → bL.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
                              (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                VsolvStateMem stPtrWork stR { sbR with betaWs := bL } ⋆
                                (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                  bytes auxPtr ab ⋆ R)) mlB)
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
                                (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                  bytes auxPtr ab ⋆ R))) mlB := by
                            rw [hRb bL, hbpR] at hmlB; unfold OpaqueFrame at hmlB ⊢
                            exact sep_cast hmlB (by sep_perm)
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
                                  list_eq_of_getD (by rw [hbL, hsb2L]) fun k hk => hbEq k (by omega)
                                subst hbFull
                                let sbRb : VsolvBufs := { sbR with betaWs := sb2.betaWs }
                                have hmlRb : (ProbMem probPtrWork psP pbP ⋆
                                    BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                    VsolvStateMem stPtrWork stR sbRb ⋆
                                    (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                      bytes auxPtr ab ⋆ R)) mlB := by
                                  rw [hRb sb2.betaWs, hbpR]; unfold OpaqueFrame at hmlO ⊢
                                  dsimp only [sbRb] at *; exact sep_cast hmlO (by sep_perm)
                                clear hmlO
                                let Rtr2 : Mem 64 → Prop :=
                                  array64 stR.pBeta sbRb.betaWs ⋆
                                  array (t := i8) stR.pScreen sbRb.scrBs ⋆
                                  array64 stR.pColNorm2 sbRb.cn2Ws ⋆
                                  array64 stR.pColNormHi sbRb.cnhWs ⋆
                                  array64 stR.pGrpFrob sbRb.gfrobWs ⋆
                                  array64 stR.pR sbRb.rWs ⋆ array64 stR.pWork2n sbRb.w2nWs ⋆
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
                                  rw [vsolv_st_words_eq]; dsimp only [Rtr2]; sep_perm
                                refine wp_loop_inv (ts := [i64])
                                  (fun (i2, ()) mlC => i2.toNat ≤ psP.n.toNat ∧
                                    ∃ thL : List (BitVec 64), thL.length = psP.n.toNat ∧
                                      (ProbMem probPtrWork psP pbP ⋆
                                        BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                        VsolvStateMem stPtrWork stR { sbRb with thetaWs := thL } ⋆
                                        (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                          bytes auxPtr ab ⋆ R)) mlC)
                                  (fun (i2, ()) _ => psP.n.toNat - i2.toNat)
                                  (fun J5 hJ5 => ?_) (fun J5 (i2, ()) mlC hinv5 ih5 => ?_)
                                · sym => fsteps_nogrp; tactic =>
                                    exact ⟨Nat.zero_le _, sbRb.thetaWs, hwfRP.2.1, hmlRb⟩
                                · rcases hinv5 with ⟨hi2Le, thL, hthL, hmlC⟩
                                  have hmlCO : (array64 stPtrWork (stWords stR) ⋆
                                      array64 stR.pTheta thL ⋆ array64 stR.pRTmp sbRb.rTmpWs ⋆
                                      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆
                                        BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rtr2 ⋆
                                        (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                          bytes auxPtr ab ⋆ R))) mlC := by
                                    rw [hTr2 stR.cert thL sbRb.rTmpWs] at hmlC
                                    unfold OpaqueFrame stWords at hmlC ⊢
                                    exact sep_cast hmlC (by sep_perm)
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
                                        refine ⟨stFin, sbFin, hptrsR, ⟨hsb2L, hthL, hwfRP.2.2⟩,
                                          ?_, fun _ => ⟨P, hVal, hwCore, hscrR ▸ hScr6⟩⟩
                                        rw [hTr2 certFin thL sbRb.rTmpWs]; unfold OpaqueFrame at *
                                        dsimp only [stWords, stFin, certFin] at *; framecalc
                          }
                  · obtain ⟨_, hm7Rd'⟩ := vsolv_open_st_rd hm7P; dsimp only [stWords] at hm7Rd'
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
                              (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                bytes auxPtr ab ⋆ R))) m7 := by
                          rw [hRs sb7.thetaWs st4.cert] at hm7P; exact sep_cast hm7P (by sep_perm)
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
                        have hm8P : (ProbMem probPtrWork psP pbP ⋆
                            BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st5 sb8 ⋆
                            (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                              bytes auxPtr ab ⋆ R)) m8 := by
                          rw [hRs th1 out5]; exact sep_cast hm8 (by sep_perm)
                        clear hm8
                        cases okR
                        · sym =>
                            fsteps
                            tactic =>
                              exact ⟨st5, sb8, hptrs2, hwf8, hbp6, rfl, hm8P, fun h => nomatch h⟩
                        obtain ⟨_, hm8Rd⟩ := vsolv_open_cfg_st_rd hm8P
                        dsimp only [stWords] at hm8Rd
                        sym =>
                          fsteps
                          ftactic =>
                            clear hm8Rd
                            obtain ⟨Rcc2, hCc2⟩ := vsolv_split_checkVal stPtrWork st5 sb8
                            have hm8CC : (ProbMem probPtrWork psP pbP ⋆
                                array64 st5.pBeta sb8.betaWs ⋆ array64 st5.pTheta sb8.thetaWs ⋆
                                array64 st5.pWork2n sb8.w2nWs ⋆ BwenCertOutMem stPtrWork st5.cert ⋆
                                (Rcc2 ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                  (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                    bytes auxPtr ab ⋆ R))) m8 := by
                              rw [hCc2 sb8.w2nWs st5.cert] at hm8P
                              exact sep_cast hm8P (by sep_perm)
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
                                refine ⟨st6, sb9, hptrs2, hwf9, hbp6, rfl, ?_,
                                  fun h1 => (hokC2 h1).2.2.2.2.2⟩
                                rw [hCc2 w2n2 out6]; exact sep_cast hm9 (by sep_perm)

private theorem post_solve_screen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenFlagCertSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {auxPtr workPtr probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {ab : List UInt8}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {fc : Bool} {m3 : Mem 64}
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hm3 : (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
      VsolvStateMem stPtrWork st2 sb2 ⋆
      (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        ((cfgW.warmStart ≠ 2#32 ∨ st2.iters ≠ 0#64) → ColNormHiOk P sb2.cnhWs) ∧
        (f64IsFinite st2.cert.rad_hi = true →
          0 ≤ f64ValRat st2.cert.rad_hi ∧
          2 * f64ValRat st2.cert.gap_hi ≤ ratSq (f64ValRat st2.cert.rad_hi)) ∧
        (∀ i : Fin P.n, f64IsFinite (sb2.thetaWs.getD i.val 0#64) = true) ∧
        (let θ : RVec P.n := fun i => f64ValRat (sb2.thetaWs.getD i.val 0#64)
         ∃ C : Fin P.effNg → Rat,
           f64ValRat st2.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
           ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi ∧
        sb2.scrBs = List.replicate P.p 0#8)
    (hEpQ : ∀ mEp, PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
      cfgW R RprobTail Rtail fc mEp →
      wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fc) mEp) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 := by
  unfold postSolveSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
          cfgW R RprobTail Rtail fc m)
        (fun _ mEp hEp => hEpQ mEp hEp) (fun Jep hJep => ?_)
      have hPostInit : PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP
          pbP cfgW R RprobTail Rtail fc m3 :=
        ⟨st2, sb2, hptrs2, hwf2, sep_cast hm3 (by sep_perm), fun hfc => by
          obtain ⟨P, hVal, _, _, _, ⟨C, hD, hC⟩, hw, hscr0⟩ := hok2 hfc
          exact ⟨P, hVal, hw, hscr0 ▸ unifiedScreenCert_replicate_zero hw hD hC⟩⟩
      cases fc
      · sym => fsteps; tactic => exact hPostInit
      obtain ⟨P, hVal, hCnh2, hRad2, hThF2, ⟨C2, hD2, hC2⟩, hwCore, _⟩ := hok2 rfl
      have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
      have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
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
        rw [SolveEntry.bwenVsolvCfgMem_eq_cells, hSt3] at hm3
        unfold OpaqueFrame at hm3 ⊢; exact sep_cast hm3 (by sep_perm)
      dsimp only [stWords] at hm3Open
      sym =>
        fsteps_nogrp
        · -- `enable_screen != 0u`: join `!(warm_start == 2u && iters == 0ULL)`
          ftactic =>
            refine wp_join0_same (cfgW.warmStart ≠ 2#32 ∨ st2.iters ≠ 0#64)
              (fun _ hNotFast => ?_) (fun Jws _ => ?_)
            rotate_left 1
            · sym =>
                fsteps_nogrp
                · tactic => exact hPostInit
                · tactic => exact Or.inr (by assumption)
                · tactic => exact Or.inl (by assumption)
            have hCnhOk : ColNormHiOk P sb2.cnhWs := hCnh2 hNotFast
            sym =>
              fsteps_nogrp
              · -- `iv_is_finite(rad_hi)` is true -> snapshot `beta_prev`, zero `screen`, screen!
                ftactic => {
                  have hRadF : f64IsFinite st2.cert.rad_hi = true :=
                    (f64IsFinite_iff_expMask st2.cert.rad_hi).mpr (by assumption)
                  obtain ⟨hRadNN, hRadSq⟩ := hRad2 hRadF
                  clear hm3Open
                  refine wp_loop_inv (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                      ∃ (bpWs : List (BitVec 64)) (scrBs : List (BitVec 8)),
                        bpWs.length = psP.p.toNat ∧ scrBs.length = psP.p.toNat ∧
                        (∀ k, k < j.toNat → bpWs.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
                        (∀ k, k < j.toNat → scrBs.getD k 0#8 = 0#8) ∧
                        (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                          VsolvStateMem stPtrWork st2
                            { sb2 with betaPrevWs := bpWs, scrBs := scrBs } ⋆
                          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                            bytes auxPtr ab ⋆ R)) ml)
                    (fun (j, ()) _ => psP.p.toNat - j.toNat)
                    (fun J3 hJ3 => ?_) (fun J3 (j, ()) ml hinv3 ih3 => ?_)
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        exact ⟨Nat.zero_le _, sb2.betaPrevWs, sb2.scrBs,
                          hwf2.2.2.2.2.2.2.2.2.1, hwf2.2.2.1,
                          fun _ hk => absurd hk (Nat.not_lt_zero _),
                          fun _ hk => absurd hk (Nat.not_lt_zero _), hm3⟩
                  · rcases hinv3 with ⟨hjLe, bpWs, scrBs, hbpL, hscL, hbpEq, hscEq, hml⟩
                    have hmlO : (array64 stPtrWork (stWords st2) ⋆ array64 st2.pBeta sb2.betaWs ⋆
                        array64 st2.pBetaPrev bpWs ⋆ array (t := i8) st2.pScreen scrBs ⋆
                        OpaqueFrame (ProbMem probPtrWork psP pbP ⋆
                          BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rst3 ⋆
                          (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                            bytes auxPtr ab ⋆ R))) ml := by
                      rw [hSt3] at hml; unfold OpaqueFrame at hml ⊢
                      exact sep_cast hml (by sep_perm)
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
                            scrBs.set j.toNat 0#8, by simp [hbpL], by simp [hscL], ?_, ?_, ?_⟩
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
                          · intro k hk; rw [hj1] at hk
                            by_cases hkj : k = j.toNat
                            · subst hkj; rw [getD_set_self scrBs j.toNat 0#8 0#8 (by omega)]
                            · rw [getD_set_ne scrBs j.toNat k 0#8 0#8 hkj]; exact hscEq k (by omega)
                          · rw [hSt3]; unfold OpaqueFrame at *
                            dsimp only [stWords] at *; framecalc
                      · ftactic =>
                          have hbpFull : bpWs = sb2.betaWs :=
                            list_eq_of_getD (by rw [hbpL, hwf2.1]) fun k hk => hbpEq k (by omega)
                          have hscFull : scrBs = List.replicate P.p 0#8 := by
                            refine List.ext_getElem (by rw [hscL, List.length_replicate, hPp])
                              fun idx hi1 hi2 => ?_
                            have h1 := hscEq idx (by omega)
                            rw [getD_eq_getElem scrBs idx 0#8 hi1] at h1
                            rw [List.getElem_replicate]; exact h1
                          subst hbpFull; subst hscFull
                          let sb3 : VsolvBufs :=
                            { sb2 with betaPrevWs := sb2.betaWs, scrBs := List.replicate P.p 0#8 }
                          have hml3 : (ProbMem probPtrWork psP pbP ⋆
                              BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st2 sb3 ⋆
                              (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                bytes auxPtr ab ⋆ R)) ml := by
                            rw [hSt3]; unfold OpaqueFrame at hmlO ⊢
                            exact sep_cast hmlO (by sep_perm)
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
                                    (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                      bytes auxPtr ab ⋆ R))) ml := by
                                rw [hScr sb3.scrBs st2.cert] at hml3
                                exact sep_cast hml3 (by sep_perm)
                              refine head_wp_call
                                (vs := (probPtrWork, st2.pTheta, st2.pColNormHi, st2.pScreen,
                                  stPtrWork, ())) rfl
                                (hScreen (probPtrWork, st2.pTheta, st2.pColNormHi, st2.pScreen,
                                  stPtrWork, ()) ml _ X
                                  ⟨psP, pbP, P, sb3.thetaWs, sb3.cnhWs, sb3.scrBs,
                                    st2.cert, _, hmScr, hVal, by rw [hwf2.2.1, hPn],
                                    by rw [hwf2.2.2.2.2.1, hPp], List.length_replicate,
                                    fun cnt scrBs4 out3 m4 hsc4L hDlo3 hPhi3 hGap3
                                        _ _ _ _ hm4 hFlagCert => ?_⟩)
                              let st3 : BwenVsolvStateStruct := { st2 with cert := out3 }
                              let sb4 : VsolvBufs := { sb3 with scrBs := scrBs4 }
                              have hScrCert4 : UnifiedScreenCert P scrBs4 :=
                                unifiedScreenCert_of_screenFlagCert hwCore hD2 hC2 hRadNN hRadSq
                                  fun hbwen => hFlagCert hbwen hThF2 hRadF hRadNN
                                    hCnhOk.2 (P.screenFlagCert_replicate_zero _ _)
                              have hwf4 : VsolvBufsWf P.n P.p P.ng st3 sb4 := by
                                rcases hwf2 with ⟨h1, h2, _, h4, h5, h6, h7, h8, _, h10, h11⟩
                                rw [hPn, hPp, hPng] at *
                                exact ⟨h1, h2, hsc4L, h4, h5, h6, h7, h8, h1, h10, h11⟩
                              have hm4P : (ProbMem probPtrWork psP pbP ⋆
                                  VsolvStateMem stPtrWork st3 sb4 ⋆
                                  (BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                    (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                      bytes auxPtr ab ⋆ R))) m4 := by
                                rw [hScr scrBs4 out3]; exact sep_cast hm4 (by sep_perm)
                              clear hm4
                              sym =>
                                fsteps_nogrp
                                ftactic => {
                              refine wp_join_group
                                (fun (_ : Tup Val [i64]) m =>
                                  PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork
                                    ab psP pbP cfgW R RprobTail Rtail true m)
                                (fun _ _ m1 h1 => hJep m1 h1)
                                (fun Js1 hJs1 => ?_)
                              sym =>
                                fsteps
                                ftactic =>
                                  refine head_wp_call (vs := (probPtrWork, stPtrWork, ())) rfl
                                    (hPins (probPtrWork, stPtrWork, ()) m4 _ X
                                      ⟨psP, pbP, P, st3, sb4, _, hm4P, hVal, hwf4,
                                        fun ch sb5 m5 _ hscr5 _ _ _ _ hbp5 _ _ hChEq hwf5
                                            hm5 => ?_⟩)
                                  have hwf5P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat
                                      st3 sb5 := by rwa [hPn, hPp, hPng]
                                  cases ch
                                  · have hb5E : sb5.betaWs = sb2.betaWs := hChEq rfl
                                    sym =>
                                      fsteps
                                      tactic =>
                                        refine ⟨st3, sb5, hptrs2, hwf5P, sep_cast hm5 (by sep_perm),
                                          fun _ => ⟨P, hVal, ?_, hscr5 ▸ hScrCert4⟩⟩
                                        dsimp only [st3]; rw [hb5E, hDlo3, hPhi3, hGap3]
                                        exact hwCore
                                  obtain ⟨_, hm5Rd⟩ := vsolv_open_st_cfg_rd hm5
                                  dsimp only [stWords] at hm5Rd
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group
                                        (fun (_ : Tup Val [i64]) m =>
                                          PostSolveScreenInv workPtr auxPtr probPtrWork cfgPtrWork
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
                                                (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                                  bytes auxPtr ab ⋆ R))) m5 := by
                                            rw [hCc1 sb5.w2nWs st3.cert] at hm5
                                            exact sep_cast hm5 (by sep_perm)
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
                                             hwf5.2.2.2.2.1, hwf5.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.1,
                                             hw2n1L, hwf5.2.2.2.2.2.2.2.2.1,
                                             hwf5.2.2.2.2.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.2.2.2.2⟩
                                          have hm6P : (ProbMem probPtrWork psP pbP ⋆
                                              BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                              VsolvStateMem stPtrWork st4 sb6 ⋆
                                              (RprobTail ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆
                                                bytes auxPtr ab ⋆ R)) m6 := by
                                            rw [hCc1 w2n1 out4]; exact sep_cast hm6 (by sep_perm)
                                          clear hm6
                                          cases okC1
                                          · sym =>
                                              fstep
                                              ftactic =>
                                                have hwCore3 : UnifiedCertWitness P sb2.betaWs
                                                    cfgW.tol out3.D_lo out3.P_hi out3.gap_hi := by
                                                  rw [hDlo3, hPhi3, hGap3]; exact hwCore
                                                exact pin_fallback_screen_wp hRefr hRescale
                                                  hCheckVal hVal (st4 := st4) hptrs2 hwf6 hbp5
                                                  hwf2.1 hnM hpM hm6P hwCore3 (hscr5 ▸ hScrCert4)
                                                  (Js2 := (Js2, ()))
                                                  fun j' m' h' => hJs2 (j', ()) m' h'
                                          · sym =>
                                              fsteps
                                              tactic =>
                                                have hwC1 := (hokC1 rfl).2.2.2.2.2
                                                have hwf6P : VsolvBufsWf psP.n.toNat psP.p.toNat
                                                    psP.nGroups.toNat st4 sb6 := by
                                                  rwa [hPn, hPp, hPng]
                                                exact ⟨st4, sb6, hptrs2, hwf6P,
                                                  sep_cast hm6P (by sep_perm),
                                                  fun _ => ⟨P, hVal, hwC1, hscr5 ▸ hScrCert4⟩⟩
                                }
                }
              · tactic => exact hPostInit
        · tactic => exact hPostInit

/-- Master arena `bwen_verified_solve_arena` WP theorem for certified Gap-Safe screening
(`<= std3`): reuses `bwen_verified_solve_arena_entry_wp` verbatim! -/
public theorem bwen_verified_solve_arena_screen_wp (Γ : Env)
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenFlagCertSpec)
    (hParse : Γ.Has "bwen_vsolv_parse_prob_arena" bwenVsolvParseProbArenaSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hInit : Γ.Has "bwen_vsolv_init_state_arena" bwenVsolvInitStateArenaSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreScreenSpec) :
    ∀ xs m Q X, bwenVerifiedSolveArenaScreenSpec xs m Q X →
      Func.wp Γ bwen_verified_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  refine bwen_verified_solve_arena_entry_wp hProbSz hParse hWorkBytes hInit
    hm hpl hal hwl hpb60 hab60 hwb60 (ret0PostQ_of_screenPostQ hQ)
    fun pws aws wwsZ psP pbP cfgW st1 sbW RprobTail Rtail probPtrWork cfgPtrWork stPtrWork mWS
      _ hwwsZ8 hpwsB hawsB hLayout _ hnM _ hpM _ hneedP hPtrs hprobWorkNe hst0 hCfgW hptrs1 hwfW
      hFromProbP hRevStateP hmCore => ?_
  have hBufLens := parsedProbLayout_buf_lens hLayout
  exact hCore (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
    ⟨psP, pbP, cfgW, st1, sbW, _, hmCore, hprobWorkNe, hst0, fun _ _ => hBufLens, hwfW,
      fun fc st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11' hwf2 hm3 hok2 =>
        post_solve_screen_wp hScreen hPins hCheckVal hRefr hRescale hnM hpM
          (vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11')
          hwf2 hm3
          (fun hfc =>
            let ⟨P, hV, _, _, hCnh, hRad, hThF, hDual, hw, hscr⟩ := hok2 hfc
            ⟨P, hV, hCnh, hRad, hThF, hDual, hw, hscr⟩)
          fun _ hEp =>
            epilogue_screen_wp hQ hwb60 hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW.1 hPtrs
              hFromProbP hRevStateP hEp⟩

/-! ## 4. Closed 58-Function `ModuleOk` for Certified Gap-Safe Screening (`<= std3`) -/

@[expose] public def checkerScreenEntrySpecs : List SpecEntry :=
  [ ⟨"bwen_sgl_term_sq", [f64, f64, f64, f64, f64], [f64], bwenSglTermSqSpec, true⟩,
    ⟨"bwen_sgl_bisect_alpha", [i64, i64, i64, f64, i64], [f64], bwenSglBisectAlphaSpec, true⟩,
    ⟨"bwen_rescale_kaczmarz_project", [i64, i64, i64], [], bwenRescaleKaczmarzProjectSpec, true⟩,
    ⟨"bwen_rescale_compute_alpha", [i64, i64, i64], [f64], bwenRescaleComputeAlphaSpec, true⟩,
    ⟨"bwen_rescale_dual_for_beta", [i64, i64, i64, i64, i64], [.bool],
      bwenRescaleDualForBetaSpec, true⟩,
    ⟨"bwen_rescale_dual", [i64, i64, i64, i64], [.bool], bwenRescaleDualSpec, true⟩,
    ⟨"bwen_check_cert_validated", [i64, i64, i64, f64, i64, i64], [.bool],
      bwenCheckCertValidatedSpec, true⟩,
    ⟨"bwen_check_cert", [i64, i64, i64, f64, i64, i64], [.bool], bwenCheckCertSpec, true⟩,
    ⟨"bwen_cert_screen", [i64, i64, i64, i64, i64], [i64],
      specOr bwenCertScreenSpec bwenCertScreenFlagCertSpec, true⟩,
    ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩,
    ⟨"bwen_check_work_bytes", [i64], [i64], bwenCheckWorkBytesSpec, true⟩,
    ⟨"bwen_finalize_gap", [f64, f64, i64], [.bool], bwenFinalizeGapSpec, true⟩,
    ⟨"bwen_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenCheckBytesSpec, true⟩ ]

@[expose] public def bwenCheckerScreenSpecs : List SpecEntry :=
  (iv64Specs ++ checkerCoreSpecs) ++ checkerScreenEntrySpecs

@[expose] public def verifiedSolverScreenSpecs : List SpecEntry :=
  [ ⟨"bwen_vsolv_work_bytes", [i64, i64, i64], [i64], bwenVsolvWorkBytesSpec, true⟩,
    ⟨"bwen_vsolv_dot", [i64, i64, i64], [f64], bwenVsolvDotSpec, true⟩,
    ⟨"bwen_vsolv_axpy", [i64, i64, f64, i64], [], bwenVsolvAxpySpec, true⟩,
    ⟨"bwen_vsolv_refresh_residual", [i64, i64, i64], [], bwenVsolvRefreshResidualSpec, true⟩,
    ⟨"bwen_vsolv_primal_lower", [i64, i64, i64], [f64], bwenVsolvPrimalLowerSpec, true⟩,
    ⟨"bwen_vsolv_precompute_norms", [i64, i64], [.bool], bwenVsolvPrecomputeNormsSpec, true⟩,
    ⟨"bwen_vsolv_monotone_ccd_cycle", [i64, i64, i64, i64], [f64],
      bwenVsolvMonotoneCcdCycleSpec, true⟩,
    ⟨"bwen_vsolv_update_group_elitist", [i64, i64, i64], [f64],
      bwenVsolvUpdateGroupElitistSpec, true⟩,
    ⟨"bwen_vsolv_sgl_bisect_t", [i64, i64, i64, f64, f64], [f64],
      bwenVsolvSglBisectTSpec, true⟩,
    ⟨"bwen_vsolv_update_group_sgl", [i64, i64, i64], [f64],
      bwenVsolvUpdateGroupSglSpec, true⟩,
    ⟨"bwen_vsolv_monotone_block_cycle", [i64, i64], [f64],
      bwenVsolvMonotoneBlockCycleSpec, true⟩,
    ⟨"bwen_vsolv_apply_screen_pins", [i64, i64], [.bool],
      bwenVsolvApplyScreenPinsSpec, true⟩,
    ⟨"bwen_vsolv_init_state", [i64, i64, i64, i64], [.bool], bwenVsolvInitStateSpec, true⟩,
    ⟨"bwen_vsolv_safeguarded_start", [i64, i64, i64], [.bool],
      bwenVsolvSafeguardedStartSpec, true⟩,
    ⟨"bwen_vsolv_solve_core", [i64, i64, i64], [.bool],
      specOr bwenVsolvSolveCoreSpec bwenVsolvSolveCoreScreenSpec, true⟩,
    ⟨"bwen_vsolv_parse_prob_arena", [i64, i64, i64], [.bool],
      bwenVsolvParseProbArenaSpec, true⟩,
    ⟨"bwen_vsolv_init_state_arena", [i64, i64, i64, i64], [.bool],
      bwenVsolvInitStateArenaSpec, true⟩,
    ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaScreenSpec, true⟩,
    ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenVsolvSolveAndCheckBytesSpec, true⟩ ]

@[expose] public def bwenVerifiedSolverScreenSpecs : List SpecEntry :=
  bwenCheckerScreenSpecs ++ verifiedSolverScreenSpecs

@[expose] public def bwenVerifiedSolverScreenEnv : Env :=
  Env.ofTable bwenVerifiedSolverScreenSpecs

private theorem checkerScreenEntryCert :
    SegCert (iv64Specs ++ checkerCoreSpecs) checkerEntryFns checkerScreenEntrySpecs := by
  intro Γ hPre hEnt
  have hIv := hPre.left
  have hCore := hPre.right
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in iv64Specs
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivLo : "f64_div_lo", f64DivLoSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in iv64Specs
  has_spec hProbSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCore in checkerCoreSpecs
  has_spec hValP : "bwen_validate_prob", bwenValidateProbSpec from hCore in checkerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hCore in checkerCoreSpecs
  has_spec hPrim : "bwen_primal_upper", bwenPrimalUpperSpec from hCore in checkerCoreSpecs
  has_spec hDual : "bwen_dual_lower", bwenDualLowerSpec from hCore in checkerCoreSpecs
  has_spec hSglTerm : "bwen_sgl_term_sq", bwenSglTermSqSpec from hEnt in checkerScreenEntrySpecs
  has_spec hSglBis : "bwen_sgl_bisect_alpha", bwenSglBisectAlphaSpec
    from hEnt in checkerScreenEntrySpecs
  has_spec hKacz : "bwen_rescale_kaczmarz_project", bwenRescaleKaczmarzProjectSpec
    from hEnt in checkerScreenEntrySpecs
  has_spec hAlpha : "bwen_rescale_compute_alpha", bwenRescaleComputeAlphaSpec
    from hEnt in checkerScreenEntrySpecs
  has_spec hRescaleFB : "bwen_rescale_dual_for_beta", bwenRescaleDualForBetaSpec
    from hEnt in checkerScreenEntrySpecs
  has_spec hChkVal : "bwen_check_cert_validated", bwenCheckCertValidatedSpec
    from hEnt in checkerScreenEntrySpecs
  has_spec hChk : "bwen_check_cert", bwenCheckCertSpec from hEnt in checkerScreenEntrySpecs
  has_spec hParseP : "bwen_parse_prob_bytes", bwenParseProbBytesSpec
    from hEnt in checkerScreenEntrySpecs
  has_spec hFinalize : "bwen_finalize_gap", bwenFinalizeGapSpec
    from hEnt in checkerScreenEntrySpecs
  exact ⟨SpecEntry.Impl.of (bwen_sgl_term_sq_wp Γ hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sgl_bisect_alpha_wp Γ hDn hAddHi hSubHi hMulHi hDivLo hSqrtHi
      hDot hSglTerm),
    SpecEntry.Impl.of (bwen_rescale_kaczmarz_project_wp Γ hDot),
    SpecEntry.Impl.of (bwen_rescale_compute_alpha_wp Γ hDn hDivLo hDot hPure hSglBis),
    SpecEntry.Impl.of (bwen_rescale_dual_for_beta_wp Γ hSubLo hMulHi hDual hKacz hAlpha),
    SpecEntry.Impl.of (bwen_rescale_dual_wp Γ hRescaleFB),
    SpecEntry.Impl.of (bwen_check_cert_validated_wp Γ hSubHi hMulHi hSqrtHi hPrim hDual),
    SpecEntry.Impl.of (bwen_check_cert_wp Γ hValP hChkVal),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_cert_screen_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi hDot hPure)
      (bwen_cert_screen_flag_cert_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi
        hDot hPure)),
    SpecEntry.Impl.of (bwen_parse_prob_bytes_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_check_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
    SpecEntry.Impl.of (bwen_check_bytes_wp Γ hValP hPrim hRescaleFB hChk hParseP hFinalize),
    trivial⟩

private theorem verifiedSolverScreenCert :
    SegCert bwenCheckerScreenSpecs verifiedSolverFns verifiedSolverScreenSpecs := by
  intro Γ hChk hSat
  have hIv := hChk.left.left
  have hCoreC := hChk.left.right
  have hEntC := hChk.right
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hSqrtLo : "f64_sqrt_lo", f64SqrtLoSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hProbSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCoreC in checkerCoreSpecs
  has_spec hValidate : "bwen_validate_prob", bwenValidateProbSpec from hCoreC in checkerCoreSpecs
  has_spec hPrimal : "bwen_primal_upper", bwenPrimalUpperSpec from hCoreC in checkerCoreSpecs
  has_spec hRescale : "bwen_rescale_dual_for_beta", bwenRescaleDualForBetaSpec
    from hEntC in checkerScreenEntrySpecs
  has_spec hCheckVal : "bwen_check_cert_validated", bwenCheckCertValidatedSpec
    from hEntC in checkerScreenEntrySpecs
  has_spec hScreenOr : "bwen_cert_screen", specOr bwenCertScreenSpec bwenCertScreenFlagCertSpec
    from hEntC in checkerScreenEntrySpecs
  have hScreen := has_of_specOr_left hScreenOr
  have hScreenCert := has_of_specOr_right hScreenOr
  has_spec hWorkBytes : "bwen_vsolv_work_bytes", bwenVsolvWorkBytesSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hDotV : "bwen_vsolv_dot", bwenVsolvDotSpec from hSat in verifiedSolverScreenSpecs
  has_spec hAxpy : "bwen_vsolv_axpy", bwenVsolvAxpySpec from hSat in verifiedSolverScreenSpecs
  has_spec hRefr : "bwen_vsolv_refresh_residual", bwenVsolvRefreshResidualSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hPrimLo : "bwen_vsolv_primal_lower", bwenVsolvPrimalLowerSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hPreNorm : "bwen_vsolv_precompute_norms", bwenVsolvPrecomputeNormsSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hCcd : "bwen_vsolv_monotone_ccd_cycle", bwenVsolvMonotoneCcdCycleSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hElit : "bwen_vsolv_update_group_elitist", bwenVsolvUpdateGroupElitistSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hBisectT : "bwen_vsolv_sgl_bisect_t", bwenVsolvSglBisectTSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hSgl : "bwen_vsolv_update_group_sgl", bwenVsolvUpdateGroupSglSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hMonoBlk : "bwen_vsolv_monotone_block_cycle", bwenVsolvMonotoneBlockCycleSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hPins : "bwen_vsolv_apply_screen_pins", bwenVsolvApplyScreenPinsSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hSafeStart : "bwen_vsolv_safeguarded_start", bwenVsolvSafeguardedStartSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hCoreOr : "bwen_vsolv_solve_core",
    specOr bwenVsolvSolveCoreSpec bwenVsolvSolveCoreScreenSpec
    from hSat in verifiedSolverScreenSpecs
  have hCore := has_of_specOr_left hCoreOr
  have hCoreScr := has_of_specOr_right hCoreOr
  has_spec hParseArena : "bwen_vsolv_parse_prob_arena", bwenVsolvParseProbArenaSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hInitArena : "bwen_vsolv_init_state_arena", bwenVsolvInitStateArenaSpec
    from hSat in verifiedSolverScreenSpecs
  has_spec hArenaOr : "bwen_verified_solve_arena",
    specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaScreenSpec
    from hSat in verifiedSolverScreenSpecs
  have hArena := has_of_specOr_left hArenaOr
  exact ⟨SpecEntry.Impl.of (bwen_vsolv_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_dot_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_axpy_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_refresh_residual_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_primal_lower_wp Γ hAddLo hAddHi hSubLo hMulLo hMulHi
      hDivHi hSqrtLo),
    SpecEntry.Impl.of (bwen_vsolv_precompute_norms_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi
      hDotV),
    SpecEntry.Impl.of (bwen_vsolv_monotone_ccd_cycle_wp Γ hDotV hAxpy hRefr),
    SpecEntry.Impl.of (bwen_vsolv_update_group_elitist_wp Γ hDotV hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_sgl_bisect_t_wp Γ),
    SpecEntry.Impl.of (bwen_vsolv_update_group_sgl_wp Γ hDotV hAxpy hElit hBisectT),
    SpecEntry.Impl.of (bwen_vsolv_monotone_block_cycle_wp Γ hRefr hCcd hElit hSgl),
    SpecEntry.Impl.of (bwen_vsolv_apply_screen_pins_wp Γ hAxpy),
    SpecEntry.Impl.of (bwen_vsolv_init_state_wp Γ hWorkBytes),
    SpecEntry.Impl.of (bwen_vsolv_safeguarded_start_wp Γ hPrimal hRescale hCheckVal hRefr hPrimLo),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_vsolv_solve_core_wp Γ hValidate hRescale hCheckVal hRefr hPreNorm hMonoBlk hSafeStart)
      (bwen_vsolv_solve_core_screen_wp Γ hValidate hRescale hCheckVal hRefr hPreNorm
        hMonoBlk hSafeStart)),
    SpecEntry.Impl.of (bwen_vsolv_parse_prob_arena_wp Γ hProbSz),
    SpecEntry.Impl.of (bwen_vsolv_init_state_arena_wp Γ hWorkBytes),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_verified_solve_arena_wp Γ hProbSz hRescale hCheckVal hScreen hParseArena hWorkBytes
        hRefr hPreNorm hPins hInitArena hCore)
      (bwen_verified_solve_arena_screen_wp Γ hProbSz hRescale hCheckVal hScreenCert hParseArena
        hWorkBytes hRefr hPins hInitArena hCoreScr)),
    SpecEntry.Impl.of (bwen_vsolv_solve_and_check_bytes_wp Γ hArena),
    trivial⟩

private theorem bwenCheckerScreenSpecs_sigs :
    bwenCheckerScreenSpecs.map SpecEntry.sig = bwenCheckerSpecs.map SpecEntry.sig := rfl

private theorem bwenVerifiedSolverScreenSpecs_names :
    bwenVerifiedSolverScreenSpecs.map SpecEntry.name =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.name := by
  have h1 : bwenVerifiedSolverScreenSpecs.map SpecEntry.name =
      bwenVerifiedSolverSpecs.map SpecEntry.name := rfl
  exact h1.trans bwenVerifiedSolverSpecs_names

public theorem bwenVerifiedSolverScreenTableImpl (Γ : Env)
    (hSat : Γ.Sat bwenVerifiedSolverScreenSpecs) :
    TableImpl Γ Src.VerifiedSolver.bwenVerifiedSolverMod.fns bwenVerifiedSolverScreenSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left.left.left
  have h2 := checkerCoreCert Γ hSat.left.left.left hSat.left.left.right
  have hPre := TableImpl.append_sigs h1 iv64Specs_sigs h2
  have hChk : TableImpl Γ Src.Checker.bwenCheckerMod.fns bwenCheckerScreenSpecs := by
    rw [bwenCheckerFns_eq]
    exact TableImpl.append_sigs hPre
      (by simp [List.map_append, iv64Specs_sigs, checkerCoreSpecs_sigs])
      (checkerScreenEntryCert Γ hSat.left.left hSat.left.right)
  have hSol := verifiedSolverScreenCert Γ hSat.left hSat.right
  rw [bwenVerifiedSolverFns_eq]
  exact TableImpl.append_sigs hChk (bwenCheckerScreenSpecs_sigs.trans bwenCheckerSpecs_sigs) hSol

/-- **Closed 58-Function `ModuleOk` for Certified Gap-Safe Screening (`<= std3`):** -/
public theorem bwenVerifiedSolverScreenModule_ok :
    ModuleOk bwenVerifiedSolverScreenEnv Src.VerifiedSolver.bwenVerifiedSolverMod :=
  ModuleOk.ofCanonicalTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverMod_allWf
    bwenVerifiedSolverScreenSpecs_names bwenVerifiedSolverScreenTableImpl

private theorem bwenVerifiedSolverScreenSpecs_nodup :
    (bwenVerifiedSolverScreenSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenVerifiedSolverMod_checkAcyclicTrie
    bwenVerifiedSolverScreenSpecs_names

public theorem bwenVerifiedSolverScreenEnv_has_verified_solve_arena :
    bwenVerifiedSolverScreenEnv.Has "bwen_verified_solve_arena"
      bwenVerifiedSolveArenaScreenSpec := by
  have hSat : bwenVerifiedSolverScreenEnv.Sat bwenVerifiedSolverScreenSpecs :=
    Env.Sat.ofTable bwenVerifiedSolverScreenSpecs_nodup (fun _ h => h)
  have hOr : bwenVerifiedSolverScreenEnv.Has "bwen_verified_solve_arena"
      (specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaScreenSpec) :=
    Env.Sat.has
      (e := ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
        specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaScreenSpec, true⟩)
      hSat (by simp [bwenVerifiedSolverScreenSpecs, verifiedSolverScreenSpecs]) (by xfree)
  exact has_of_specOr_right hOr

#assert_std3 bwen_verified_solve_arena_screen_wp
#assert_std3 bwenVerifiedSolverScreenModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.ScreenSound
