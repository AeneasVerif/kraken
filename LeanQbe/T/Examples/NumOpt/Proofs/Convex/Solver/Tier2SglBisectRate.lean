/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglAssemble
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglTStarMath
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2SglBisectRate`: Rate-Refined WP for SGL Bisection (`<= std3`)

Refines `bwen_vsolv_sgl_bisect_t` (`bwen_verified_solver.h:615-652`, `<= std3`) to deliver
`SglBisectRes`, plus shared SGL framing & scalar-prox WP helpers reused by `Tier2SglRate`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglTStarMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Rate-Refined SGL Contracts (`BisectT` & `UpdateGroupSgl`) -/

/-- Coordinatewise `zj = Lg * β_j + grad_neg[j - g0]` accuracy predicate on `[g0, hi)`. -/
@[expose] public def SglGradOk {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (lg : BitVec 64) (Lg : Rat) (betaWs gradWs : List (BitVec 64)) (hi : Nat) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < hi →
    f64IsFinite (betaWs.getD j.val 0#64) = true ∧
    f64IsFinite (gradWs.getD j.val 0#64) = true ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d lg)
      (unpackFloat .d (betaWs.getD j.val 0#64))).isNaN = false ∧
    (UnpackedFloat.add .binary64
      (unpackFloat .d (f64Mul lg (betaWs.getD j.val 0#64)))
      (unpackFloat .d (gradWs.getD j.val 0#64))).isNaN = false ∧
    f64IsFinite (sglZjWord lg betaWs gradWs j.val) = true ∧
    (f64ValRat (sglZjWord lg betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z ∧
    (f64ValRat (sglZjWord lg betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z ∧
    (f64ValRat (sglZjWord lg betaWs gradWs j.val)).abs ≤ pow2Z 403

/-- Rate-refined contract for `bwen_vsolv_sgl_bisect_t` delivering `SglBisectRes`. -/
@[expose] public def bwenVsolvSglBisectTRateSpec : Spec [i64, i64, i64, f64, f64] [f64] :=
  fun (probPtr, stPtr, g, lg, tHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∃ hg : g.toNat < P.effNg,
      let gF : Fin P.effNg := ⟨g.toNat, hg⟩
      ∀ tStar : BitVec 64,
        (∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
          P.gKind gF = .groupSgl →
          0 < P.gWeight gF →
          2 ≤ P.g1 gF - P.g0 gF →
          f64IsFinite lg = true → f64ValRat lg = Lg → 0 ≤ Lg → Lg ≤ Reg.L_max →
          f64IsFinite tHi = true → 0 < f64ValRat tHi → f64ValRat tHi ≤ pow2Z 480 →
          (Reg.γ_sgl_rel < 1 →
            f64ValRat tHi ≤ (101 / 100) * Reg.T0_sgl +
              (1 / 2) * (Reg.M_w / Reg.ρMin) * Reg.γ_sgl_rel ∧
            aEx ≤ f64ValRat tHi +
              ((1 / 2) * Reg.T0_sgl + (1 / 2) * (Reg.M_w / Reg.ρMin)) * Reg.γ_sgl_rel) →
          let β : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
          P.BoxFeas β → (∀ c : Fin P.p, (β c).abs ≤ Reg.M_β) →
          0 ≤ aEx → aEx < bEx → bEx ≤ Reg.T0_sgl →
          bEx - aEx = Reg.T0_sgl / pow2Nat 100 →
          P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx →
          (0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx) →
          SglGradOk Reg gF lg Lg sb.betaWs sb.betaTmpWs (P.g1 gF) →
          SglBisectRes Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi
            sb.betaWs sb.betaTmpWs aEx bEx tStar) →
        Q (tStar, ()) m

public theorem bwenVsolvSglBisectTRateSpec_implies {xs m Q X}
    (h : bwenVsolvSglBisectTSpec xs m Q X) :
    bwenVsolvSglBisectTRateSpec xs m Q X := by
  rcases xs with ⟨probPtr, stPtr, g, lg, tHi, ⟨⟩⟩
  rcases h with ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  exact ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, fun tStar _ => hQ tStar⟩

/-- Rate-refined contract for `bwen_vsolv_update_group_sgl` delivering `Tier2GroupStepOk`
whenever `P.gKind g = .groupSgl`. -/
@[expose] public def bwenVsolvUpdateGroupSglRateSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, stPtr, g, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∃ hg : g.toNat < P.effNg,
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        (P.gKind ⟨g.toNat, hg⟩ = .groupSgl →
          Tier2GroupStepOk P ⟨g.toNat, hg⟩ sb.cn2Ws sb.gfrobWs
            sb.betaWs sb.rWs sb'.betaWs sb'.rWs) →
        Q (md, ()) m'

public theorem bwenVsolvUpdateGroupSglRateSpec_implies {xs m Q X}
    (h : bwenVsolvUpdateGroupSglSpec xs m Q X) :
    bwenVsolvUpdateGroupSglRateSpec xs m Q X := by
  rcases xs with ⟨probPtr, stPtr, g, ⟨⟩⟩
  rcases h with ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  exact ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg,
    fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hm' _ =>
      hQ md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hm'⟩

/-! ## 2. Join Combinators, Heap Views & Call Wrappers -/

public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

public theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

public theorem gPtr_bounds (P : UnifiedProb) (g : Nat) (hg : g < P.effNg) :
    P.g0 ⟨g, hg⟩ < P.g1 ⟨g, hg⟩ ∧ P.g1 ⟨g, hg⟩ ≤ P.p :=
  ⟨P.hgPtrMono ⟨g, hg⟩, P.g1_le_p ⟨g, hg⟩⟩

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

public theorem valid_grp_all {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    let gF : Fin P.effNg := ⟨g.toNat, hg⟩
    (ps.nGroups = 0#64 →
      (0#64 : BitVec 64).toNat = P.g0 gF ∧ ps.p.toNat = P.g1 gF ∧
      P.gKind gF = .bwen ∧ P.gWeight gF = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < P.ng ∧ g.toNat < pb.gPtrWs.length ∧ g.toNat + 1 < pb.gPtrWs.length ∧
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      (g + 1#64).toNat = g.toNat + 1 ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 gF ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 gF ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind gF) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight gF) := by
  intro gF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    have hG0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hP0
    have hc : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [gF, hg0])
    have hs : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, gF, hg0]
    exact ⟨by unfold UnifiedProb.g0; rw [hc, P.hgPtr0]; rfl,
      by unfold UnifiedProb.g1; rw [hs, P.hgPtrLast, hPp],
      (hG0.2.2 gF).1, (hG0.2.2 gF).2⟩
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    have hpM := P.hp.2; have hngP := P.hng
    have hadd : (g + 1#64).toNat = g.toNat + 1 :=
      bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
    have hkd := hGpos.2 gF
    exact ⟨hglt, by omega, by omega, by omega, by omega, hadd,
      hGpos.1 gF.castSucc, hGpos.1 gF.succ, hkd.1, hkd.2.1, hkd.2.2⟩

private theorem col_addr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjnLt : j.toNat * P.n < 2 ^ 41 := by
    have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]

private theorem col_fit {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

private theorem colSlice_getD {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) (i : Fin n) :
    ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]

private theorem betaTmp_addr_eq (base g0 : BitVec 64) {p : Nat}
    (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    base + g0 * 8#64 = base + BitVec.ofNat 64 (8 * g0.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  unfold bwenMaxDim at hpM
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mul_comm 8]

public theorem bv64_step_le {j g1 : BitVec 64} {p : Nat}
    (hj : j.toNat < g1.toNat) (hg1 : g1.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    (j + 1).toNat = j.toNat + 1 ∧
    g1.toNat - (j + 1).toNat < g1.toNat - j.toNat ∧
    (j + 1).toNat ≤ g1.toNat := by
  have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
  refine ⟨h1, ?_, ?_⟩ <;> (rw [h1]; omega)

public theorem take_append_pk_len {xs pk : List (BitVec 64)} {g0 p : Nat}
    (hxs : xs.length = p) (hg0 : g0 ≤ p) (hpk : pk.length = (xs.drop g0).length) :
    (xs.take g0 ++ pk).length = p := by
  rw [List.length_append, List.length_take_of_le (by omega), hpk, List.length_drop, hxs]; omega

public theorem take_append_set_getD {xs : List (BitVec 64)} {g0 j k : Nat} {v : BitVec 64}
    (hg0j : g0 ≤ j) (hj : j < xs.length) :
    (xs.take g0 ++ (xs.drop g0).set (j - g0) v).getD k 0#64 =
      if k = j then v else xs.getD k 0#64 := by
  have htl : (xs.take g0).length = g0 := List.length_take_of_le (by omega)
  have hdl : (xs.drop g0).length = xs.length - g0 := List.length_drop
  by_cases hlt : k < g0
  · have hne : k ≠ j := by omega
    simp only [hne, ↓reduceIte]
    rw [getD_eq_getElem _ _ _ (by rw [List.length_append, htl, List.length_set, hdl]; omega),
      List.getElem_append_left (by rw [htl]; exact hlt), List.getElem_take,
      getElem_eq_getD xs 0#64 (by omega) rfl]
  · by_cases hklen : k < xs.length
    · rw [getD_eq_getElem _ _ _ (by rw [List.length_append, htl, List.length_set, hdl]; omega),
        List.getElem_append_right (by rw [htl]; omega)]
      simp only [htl]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, List.getElem_set_self]
      · have hne : j - g0 ≠ k - g0 := by omega
        simp only [hkj, ↓reduceIte]
        rw [List.getElem_set_ne hne, List.getElem_drop]
        exact getElem_eq_getD xs 0#64 (by omega) (by omega)
    · have hne : k ≠ j := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [List.length_append, htl, List.length_set, hdl]; omega),
        List.getElem?_eq_none (by omega)]

public theorem drop_getD_sub {xs : List (BitVec 64)} {g0 j : Nat}
    (hg0j : g0 ≤ j) (hj : j < xs.length) :
    (xs.drop g0)[j - g0]'(by rw [List.length_drop]; omega) = xs.getD j 0#64 := by
  rw [List.getElem_drop]
  exact getElem_eq_getD xs 0#64 (by omega) (by omega)

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq hVal hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

@[expose] public def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

@[expose] public def BwenVsolvStateTailSgl (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    Mem 64 → Prop :=
  BwenCertOutMem stPtr st.cert ⋆
  cell64 (stPtr + 80#64) st.pTheta ⋆ cell64 (stPtr + 88#64) st.pScreen ⋆
  cell64 (stPtr + 104#64) st.pColNormHi ⋆ cell64 (stPtr + 128#64) st.pWork2n ⋆
  cell64 (stPtr + 136#64) st.pBetaPrev ⋆ cell64 (stPtr + 152#64) st.pRTmp ⋆
  cell64 (stPtr + 160#64) st.iters

private theorem bwenVsolvStateMem_split_sgl (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       cell64 (stPtr + 112#64) st.pGrpFrob ⋆ cell64 (stPtr + 120#64) st.pR ⋆
       cell64 (stPtr + 144#64) st.pBetaTmp ⋆ BwenVsolvStateTailSgl stPtr st) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenVsolvStateTailSgl BwenCertOutMem
  rw [array64_append, bwenCertOutStruct_toWords_length]
  have h12 : array64 (stPtr + BitVec.ofNat 64 (8 * 9))
      [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
       st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] =
      (cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 80#64) st.pTheta ⋆
       cell64 (stPtr + 88#64) st.pScreen ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       cell64 (stPtr + 104#64) st.pColNormHi ⋆ cell64 (stPtr + 112#64) st.pGrpFrob ⋆
       cell64 (stPtr + 120#64) st.pR ⋆ cell64 (stPtr + 128#64) st.pWork2n ⋆
       cell64 (stPtr + 136#64) st.pBetaPrev ⋆ cell64 (stPtr + 144#64) st.pBetaTmp ⋆
       cell64 (stPtr + 152#64) st.pRTmp ⋆ cell64 (stPtr + 160#64) st.iters) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; ac_rfl
  rw [h12]; ac_rfl

@[expose] public def SglMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs betaTmpWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
  VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := betaTmpWs } ⋆ R

@[expose] public def SglGradTail (stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (rWs betaTmpPre : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  BwenVsolvStateTailSgl stPtr st ⋆
  array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
  array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
  array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp betaTmpPre ⋆
  array64 st.pRTmp sb.rTmpWs ⋆ R

public theorem sgl_view_hdr {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        VsolvStateMem stPtr st
          { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := betaTmpWs } ⋆ R)) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem sgl_view_grp_pos {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m) (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        VsolvStateMem stPtr st
          { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := betaTmpWs } ⋆ R)) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

public theorem sgl_view_grad (g0 : BitVec 64) {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs rWs betaTmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {p : Nat}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hbtL : betaTmpWs.length = p) (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
      cell64 (stPtr + 112#64) st.pGrpFrob ⋆ cell64 (stPtr + 120#64) st.pR ⋆
      cell64 (stPtr + 144#64) st.pBetaTmp ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 (st.pBetaTmp + g0 * 8#64) (betaTmpWs.drop g0.toNat) ⋆
      OpaqueFrame (SglGradTail stPtr ps pb st sb rWs (betaTmpWs.take g0.toNat) R)) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_sgl] at hm
  rw [array64_split_at st.pBetaTmp betaTmpWs g0.toNat (by omega)] at hm
  rw [betaTmp_addr_eq st.pBetaTmp g0 hg0 hpM]
  unfold OpaqueFrame SglGradTail; exact sep_cast hm (by ac_rfl)

public theorem sgl_of_grad (g0 : BitVec 64) {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs' rWs betaTmpPre betaTmpPost : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {p : Nat}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
      cell64 (stPtr + 112#64) st.pGrpFrob ⋆ cell64 (stPtr + 120#64) st.pR ⋆
      cell64 (stPtr + 144#64) st.pBetaTmp ⋆
      array64 st.pBeta betaWs' ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 (st.pBetaTmp + g0 * 8#64) betaTmpPost ⋆
      OpaqueFrame (SglGradTail stPtr ps pb st sb rWs betaTmpPre R)) m)
    (hpreL : betaTmpPre.length = g0.toNat) (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    SglMem probPtr stPtr ps pb st sb betaWs' rWs (betaTmpPre ++ betaTmpPost) R m := by
  unfold OpaqueFrame SglGradTail at hm
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem
  rw [bwenVsolvStateMem_split_sgl, array64_append, hpreL, ← betaTmp_addr_eq st.pBetaTmp g0 hg0 hpM]
  exact sep_cast hm (by ac_rfl)

public theorem dot_sgl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR, ps.n, ()))
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ r : BitVec 64,
      ((∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
        2 * finSum (fun i : Fin P.n =>
            (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) +
          2 * (P.n : Rat) * eta64 < pow2Z 900 →
        f64IsFinite r = true ∧
        (f64ValRat r - dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
          2 * (P.n : Rat) * u64 *
            finSum (fun i : Fin P.n =>
              (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) +
          2 * (P.n : Rat) * eta64) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R, hm, ?_, ?_, ?_, ?_, fun r hAcc _ => ?_⟩
  · intro mR hmR
    refine ⟨probMem_col_slice
        (R := VsolvStateMem stPtr st { sb with betaWs, rWs, betaTmpWs } ⋆ R)
        (by unfold SglMem at hmR; exact sep_cast hmR (by ac_rfl)) hVal hj, ?_⟩
    unfold SglMem VsolvStateMem at hmR
    exact ⟨ProbMem probPtr ps pb ⋆ BwenVsolvStateMem stPtr st ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
      array64 st.pBetaTmp betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R,
      sep_cast hmR (by ac_rfl)⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega
  · refine hk r fun hrFin h900 => ?_
    have hXfin : ∀ i : Fin ps.n.toNat,
        f64IsFinite (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite (rWs.getD i.val 0#64) = true := fun i => by
      have hiP : i.val < P.n := hPn ▸ i.isLt
      rw [colSlice_getD hfit ⟨i.val, hiP⟩]
      exact ⟨(hX ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩).1, hrFin ⟨i.val, hiP⟩⟩
    have hEqAbs : finSum (fun i : Fin ps.n.toNat =>
          (f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) *
            f64ValRat (rWs.getD i.val 0#64)).abs) =
        finSum (fun i : Fin P.n =>
          (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) := by
      have aux : ∀ (m : Nat) (hm : m = P.n)
          (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only
        rw [colSlice_getD hfit ⟨i.val, hPn ▸ i.isLt⟩, (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hEqDot : dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64))
          (fun i => f64ValRat (rWs.getD i.val 0#64)) =
        dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (rWs.getD i.val 0#64)) := by
      unfold dot UnifiedProb.col
      have aux : ∀ (m : Nat) (hm : m = P.n)
          (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only
        rw [colSlice_getD hfit ⟨i.val, hPn ▸ i.isLt⟩, (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hres := hAcc (hPn.symm ▸ hnM) hXfin (by rw [hEqAbs, hPn]; exact h900)
    rw [hEqDot, hEqAbs, hPn] at hres
    exact ⟨hres.1, hres.2.1⟩

public theorem axpy_sgl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr stPtr j scale : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, i64]}
    {k : Tup Val [] → Expr Val Cont rs}
    (hargs : vals args = (st.pR, ps.pX + j * ps.n * 8#64, scale, ps.n, ()))
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      rWs'.length = P.n →
      SglMem probPtr stPtr ps pb st sb betaWs rWs' betaTmpWs R m' →
      (∀ i : Fin P.n, f64IsFinite scale = true → f64IsFinite (rWs.getD i.val 0#64) = true →
        rWs'.getD i.val 0#64 =
          f64Fma scale (pb.xWs.getD (j.toNat * P.n + i.val) 0#64) (rWs.getD i.val 0#64)) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rrest : Mem 64 → Prop :=
    BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    BwenVsolvStateMem stPtr st ⋆
    array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hmAx : (array64 st.pR rWs ⋆
      array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) m := by
    rw [col_addr_eq hVal hj]
    unfold SglMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    by omega, by simp [List.length_take, List.length_drop, hPn]; omega,
    by unfold bwenMaxDim at hnM; omega, fun rWs' m' hrL' hm' hfma => ?_⟩
  have hmRe : SglMem probPtr stPtr ps pb st sb betaWs rWs' betaTmpWs R m' := by
    rw [col_addr_eq hVal hj] at hm'
    unfold SglMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by ac_rfl)
  refine hk rWs' m' (by omega) hmRe fun i hsF hrF => ?_
  have h1 := hfma ⟨i.val, hPn.symm ▸ i.isLt⟩ hsF
    (by rw [colSlice_getD hfit i]; exact (hX i ⟨j.toNat, hj⟩).1) hrF
  rwa [colSlice_getD hfit i] at h1

public theorem bisect_sgl_rate_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBisect : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTRateSpec)
    {probPtr stPtr g lg tHi : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, stPtr, g, lg, tHi, ()))
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P)
    (hWf : VsolvBufsWf P.n P.p P.ng st { sb with betaWs, rWs, betaTmpWs })
    (hg : g.toNat < P.effNg)
    (hk : ∀ tStar : BitVec 64,
      let gF : Fin P.effNg := ⟨g.toNat, hg⟩
      (∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
        P.gKind gF = .groupSgl → 0 < P.gWeight gF → 2 ≤ P.g1 gF - P.g0 gF →
        f64IsFinite lg = true → f64ValRat lg = Lg → 0 ≤ Lg → Lg ≤ Reg.L_max →
        f64IsFinite tHi = true → 0 < f64ValRat tHi → f64ValRat tHi ≤ pow2Z 480 →
        (Reg.γ_sgl_rel < 1 →
          f64ValRat tHi ≤ (101 / 100) * Reg.T0_sgl +
            (1 / 2) * (Reg.M_w / Reg.ρMin) * Reg.γ_sgl_rel ∧
          aEx ≤ f64ValRat tHi +
            ((1 / 2) * Reg.T0_sgl + (1 / 2) * (Reg.M_w / Reg.ρMin)) * Reg.γ_sgl_rel) →
        let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
        P.BoxFeas β → (∀ c : Fin P.p, (β c).abs ≤ Reg.M_β) →
        0 ≤ aEx → aEx < bEx → bEx ≤ Reg.T0_sgl →
        bEx - aEx = Reg.T0_sgl / pow2Nat 100 →
        P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx →
        (0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx) →
        SglGradOk Reg gF lg Lg betaWs betaTmpWs (P.g1 gF) →
        SglBisectRes Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi
          betaWs betaTmpWs aEx bEx tStar) →
      wp Γ Q X (k (tStar, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_sgl_bisect_t" args k) m := by
  refine head_wp_call hargs ?_
  exact hBisect _ m _ X ⟨ps, pb, P, st, { sb with betaWs, rWs, betaTmpWs }, R,
    hm, hVal, hWf, hg, fun tStar hRes => hk tStar hRes⟩

/-! ## 3. Inline Group-Accessor & Scalar-Prox Join Lemmas -/

public theorem wp_bwen_grp_start {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g0 : BitVec 64), g0.toNat = P.g0 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g0, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g0, ()) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    (fun J (g0, ()) h => hk J g0 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := sgl_view_hdr hm
    sym => fsteps; tactic => exact ((valid_grp_all hVal hg).1 hng0).1
  · obtain ⟨_, h1, _, _, _, _, hEq, _, _, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := sgl_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]; exact hEq

public theorem wp_bwen_grp_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g1 : BitVec 64), g1.toNat = P.g1 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g1, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g1, ()) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (fun J (g1, ()) h => hk J g1 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := sgl_view_hdr hm
    sym => fsteps; tactic => exact ((valid_grp_all hVal hg).1 hng0).2.1
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq, _, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := sgl_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]; exact hEq

public theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [f64]) (gw : BitVec 64),
      f64IsFinite gw = true → f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩ →
      (0 < P.gWeight ⟨g.toNat, hg⟩ → gw = pb.gWws.getD g.toNat 0#64) →
      wp Γ Q X (k (J, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[f64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load f64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same
    (fun (gw, ()) => f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩ ∧
      (0 < P.gWeight ⟨g.toNat, hg⟩ → gw = pb.gWws.getD g.toNat 0#64))
    (fun J (gw, ()) h => hk J gw h.1 h.2.1 h.2.2) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have h0 := (valid_grp_all hVal hg).1 hng0
    have hH := sgl_view_hdr hm
    sym =>
      fsteps
      tactic =>
        exact ⟨f64IsFinite_zero, by change f64ValRat 0#64 = _; rw [f64ValRat_zero, h0.2.2.2],
          fun h => by grind⟩
  · obtain ⟨_, _, _, _, h4, _, _, _, _, hgwF, hgwV⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := sgl_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [getElem_eq_getD pb.gWws 0#64 (by omega) rfl]
        exact ⟨hgwF, hgwV, fun _ => rfl⟩

public theorem not_iv_is_nan_of_fin {x : BitVec 64} (hf : f64IsFinite x = true) :
    ¬((9218868437227405312 : Nat) < x.toNat % 2 ^ 63) := by
  intro hlt
  have hltBV : ivExpMask < (x &&& ivAbsMask) := by
    rw [BitVec.lt_def]; unfold ivAbsMask; rw [f64AbsBits_toNat]; exact hlt
  have hnan := (f64IsNaN_iff x).mpr hltBV
  have hnot := isFloatNaN_of_f64IsFinite_true hf
  rw [hnot] at hnan; cases hnan

public theorem decodeLoBound_none_of_not_fin {w : BitVec 64} {opt : Option Rat}
    (hd : decodeLoBound w = some opt) (hnf : f64IsFinite w = false) : opt = none := by
  unfold decodeLoBound at hd
  simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hd
  split at hd
  · exact (Option.some.inj hd).symm
  · cases hd

public theorem decodeHiBound_none_of_not_fin {w : BitVec 64} {opt : Option Rat}
    (hd : decodeHiBound w = some opt) (hnf : f64IsFinite w = false) : opt = none := by
  unfold decodeHiBound at hd
  simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hd
  split at hd
  · exact (Option.some.inj hd).symm
  · cases hd

public theorem loSat_zero_of_not_gt {w : BitVec 64} {opt : Option Rat}
    (hd : decodeLoBound w = some opt) (hng : fcmpLeaf .gt .d w 0#64 = false) : loSat opt 0 := by
  cases opt with
  | none => trivial
  | some v =>
    have ⟨hf, hv⟩ := decodeLoBound_some_some hd
    unfold loSat
    by_cases hle : v ≤ 0
    · exact hle
    · exfalso
      have hgt : fcmpLeaf .gt .d w 0#64 = true :=
        (fcmpLeaf_gt_zero_iff hf).mpr (by rw [hv]; grind)
      rw [hgt] at hng; cases hng

public theorem hiSat_zero_of_not_lt {w : BitVec 64} {opt : Option Rat}
    (hd : decodeHiBound w = some opt) (hnl : fcmpLeaf .lt .d w 0#64 = false) : hiSat opt 0 := by
  cases opt with
  | none => trivial
  | some v =>
    have ⟨hf, hv⟩ := decodeHiBound_some_some hd
    unfold hiSat
    by_cases hle : 0 ≤ v
    · exact hle
    · exfalso
      have hltF : fcmpLeaf .lt .d w 0#64 = true :=
        (fcmpLeaf_eq_rat_lt hf f64IsFinite_zero).mpr (by rw [hv, f64ValRat_zero]; grind)
      rw [hltF] at hnl; cases hnl

public theorem fcmp_ne_false_valRat_eq {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hne : fcmpLeaf .ne .d a b = false) : f64ValRat a = f64ValRat b := by
  by_cases h : f64ValRat a = f64ValRat b
  · exact h
  · exfalso
    have ht : fcmpLeaf .ne .d a b = true := (fcmpLeaf_eq_rat_ne ha hb).mpr h
    rw [ht] at hne; cases hne

public theorem optClamp_eq_unifiedZeroClamp (P : UnifiedProb) (j : Fin P.p) :
    optClamp (P.lo j) (P.hi j) 0 = unifiedZeroClamp P j := by
  unfold optClamp unifiedZeroClamp
  have hbox := P.hbox j
  cases hlo : P.lo j with
  | none =>
    cases hhi : P.hi j with
    | none => rfl
    | some h => rfl
  | some l =>
    cases hhi : P.hi j with
    | none => rfl
    | some h =>
      rw [hlo, hhi] at hbox
      unfold optBoundLe at hbox
      have hle : l ≤ h := of_decide_eq_true hbox
      unfold ratClamp; dsimp only
      split <;> split <;> grind

public theorem f64IsFinite_iff_le_expMask (w : BitVec 64) :
    f64IsFinite w = true ↔ (w &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
  f64IsFinite_iff_expMask w

c0_subexpr! sglProxEntrySub from bwen_vsolv_update_group_elitist_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_jnz, jnzT, to_group, body 0, to_call "bwen_vsolv_dot", callSkip 1,
   to_group, entry]

/-- Reusable FrameCalc discharge of inlined `bwen_vsolv_scalar_prox_step` under
`ProxInputsOptGoodOrInf` (covers BOTH finite `aJ > 0` AND `+∞` overflow `aJ = 0x7FF0...0`!). -/
public theorem sgl_prox_entry_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aJ cJ lpJ lnJ loJ hiJ : BitVec 64} {Jprox : Cont [f64]} {m1 : Mem 64}
    (hJprox : ∀ xs,
      (ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
        xs.1 = vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ) →
      Jprox xs m1) :
    wp Γ Q X (sglProxEntrySub aJ cJ lpJ lnJ loJ hiJ (Jprox, ())) m1 := by
  unfold sglProxEntrySub
  sym =>
    fsteps_nogrp
    · -- Branch `aJ > 0.0`
      ftactic =>
        have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := by assumption
        refine wp_join_same_eb (ts := [f64])
          (fun (xUnc, ()) =>
            ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
              f64IsFinite xUnc = true ∧
              xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
                      else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                        f64Div (f64Add cJ lnJ) aJ
                      else 0#64))
          (fun Jx hJx => ?_) (fun _ (xUnc, ()) hxUnc => ?_)
        · sym =>
            fsteps_nogrp
            · tactic =>
                rename_i numSub hnumSub hqPos
                revert r hqPos; intro qPos hqPos
                intro hGood
                have hgt : fcmpLeaf .gt .d cJ lpJ = true := by assumption
                rcases hGood with ⟨hcF, _, _, hlpF, _, _, _, hBrP, _⟩ |
                  ⟨rfl, hcF, hlpF, _, _, _, hBrP, _⟩
                · have ⟨hsubNN, _, hdivNN, hqF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
                  have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN
                  rw [hnumEq] at hqPos
                  have hqEq := floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
                  rw [hqEq]; simp only [hgt, ↓reduceIte]; exact ⟨hqF, trivial⟩
                · have ⟨hsubNN, hsubF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
                  have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN
                  rw [hnumEq] at hqPos
                  have ⟨hdivNN, hqF, _⟩ := f64Div_posInf_zero hsubF
                  have hqEq := floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
                  rw [hqEq]; simp only [hgt, ↓reduceIte]; exact ⟨hqF, trivial⟩
            · ftactic =>
                have hgtF : fcmpLeaf .gt .d cJ lpJ = false := by assumption
                refine wp_join_same_eb (ts := [f64])
                  (fun (xUnc2, ()) =>
                    ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
                      f64IsFinite xUnc2 = true ∧
                      xUnc2 = (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                                 f64Div (f64Add cJ lnJ) aJ
                               else 0#64))
                  (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) hx2 => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i numAdd hnumAdd hqNeg
                        revert r hqNeg; intro qNeg hqNeg
                        intro hGood
                        have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true := by assumption
                        rcases hGood with ⟨hcF, _, _, _, hlnF, _, _, _, hBrN⟩ |
                          ⟨rfl, hcF, _, hlnF, _, _, _, hBrN⟩
                        · have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
                            rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
                          have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                            have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt
                            rwa [ivSignMask, f64ValRat_neg] at this
                          have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
                          have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
                          rw [hnumEq] at hqNeg
                          have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
                          rw [hqEq]; simp only [hlt, ↓reduceIte]; exact ⟨hqF, trivial⟩
                        · have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
                            rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
                          have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                            have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt
                            rwa [ivSignMask, f64ValRat_neg] at this
                          have ⟨haddNN, haddF⟩ := hBrN hltR
                          have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
                          rw [hnumEq] at hqNeg
                          have ⟨hdivNN, hqF, _⟩ := f64Div_posInf_zero haddF
                          have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
                          rw [hqEq]; simp only [hlt, ↓reduceIte]; exact ⟨hqF, trivial⟩
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := by assumption
                        intro _; simp only [hltF, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨f64IsFinite_zero, rfl⟩
                · peel_blocks; sym =>
                    fsteps_nogrp
                    tactic =>
                      intro hGood; simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
                      exact hx2 hGood
        · peel_blocks
          refine wp_join_same_eb (ts := [f64])
            (fun (cl, ()) =>
              ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
                cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
                      else if fcmpLeaf .gt .d xUnc hiJ then hiJ
                      else xUnc))
            (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
          · refine wp_join0_same_eb (¬ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ)
              (fun Jnan hJnan => ?_) (fun _ hNotGood => ?_)
            · sym =>
                fsteps_nogrp
                · tactic => intro hGood; exact not_iv_is_nan_of_fin (hxUnc hGood).1 (by assumption)
                · tactic =>
                    intro hGood
                    rcases hGood with h1 | h2
                    · exact h1.2.2.2.2.2.1 (by assumption)
                    · exact h2.2.2.2.2.1 (by assumption)
                · tactic =>
                    intro hGood
                    rcases hGood with h1 | h2
                    · exact h1.2.2.2.2.2.2.1 (by assumption)
                    · exact h2.2.2.2.2.2.1 (by assumption)
                · tactic =>
                    have hlt : fcmpLeaf .lt .d xUnc loJ = true := by assumption
                    intro _; simp only [hlt, ↓reduceIte]
                · tactic =>
                    have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                    have hgt : fcmpLeaf .gt .d xUnc hiJ = true := by assumption
                    intro _; simp only [hltF, hgt, Bool.false_eq_true, ↓reduceIte]
                · tactic =>
                    have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                    have hgtF : fcmpLeaf .gt .d xUnc hiJ = false := by assumption
                    intro _; simp only [hltF, hgtF, Bool.false_eq_true, ↓reduceIte]
            · peel_blocks; sym =>
                fsteps_nogrp; tactic => intro hGood; exact absurd hGood hNotGood
          · peel_blocks; sym =>
              fsteps_nogrp
              tactic =>
                intro hGood
                unfold vsolvScalarProxStep
                simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hcl hGood, (hxUnc hGood).2]
    · -- Branch `!(aJ > 0.0)`: unreachable under `ProxInputsOptGoodOrInf`
      ftactic =>
        have haGtFalse : fcmpLeaf .gt .d aJ 0#64 = false := by assumption
        refine wp_join_same_eb (ts := [f64]) (fun _ => True)
          (fun Jcl0 hJcl0 => ?_) (fun _ (cl0, ()) _ => ?_)
        · refine wp_join0_same_eb True (fun Jnan0 hJnan0 => ?_) (fun _ _ => ?_)
          · sym => fsteps_nogrp <;> tactic => trivial
          · peel_blocks; sym => fsteps_nogrp; tactic => trivial
        · peel_blocks; sym =>
            fsteps_nogrp
            tactic =>
              intro hGood
              rcases hGood with hFin | ⟨rfl, _⟩
              · have hgt := (fcmpLeaf_gt_zero_iff hFin.2.1).mpr hFin.2.2.1
                rw [hgt] at haGtFalse; cases haGtFalse
              · have hgt : fcmpLeaf .gt .d 0x7FF0000000000000#64 0#64 = true := by decide
                rw [hgt] at haGtFalse; cases haGtFalse

/-! ## 4. Rate-Refined WP Proof for `bwen_vsolv_sgl_bisect_t` -/

public theorem sumSq_le_pow2Z1020 {k : Nat} {S accVal : Rat}
    (hk : k ≤ bwenMaxDim) (hSnn : 0 ≤ S) (hSbd : S ≤ (k : Rat) * pow2Z 920)
    (hHi : accVal ≤ ratPow (1 + u64) (k + 1) * S + (k : Rat) * (2 * eta64)) :
    accVal ≤ pow2Z 1020 := by
  have hpowLe2 : ratPow (1 + u64) (k + 1) ≤ 2 := by
    have haux : ∀ m : Nat, m ≤ bwenMaxDim + 1 →
        ratPow (1 + u64) m ≤ 1 + (3 / 2) * (m : Rat) * u64 := by
      intro m; induction m with
      | zero => intro _; rw [ratPow_zero]; grind
      | succ m ih =>
        intro hm
        have hle := ih (by omega)
        rw [ratPow_succ]
        have hmul := Rat.mul_le_mul_of_nonneg_left hle (by have := u64_pos; grind : 0 ≤ 1 + u64)
        have hm20 : (m : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z (m := m) (by omega)
        have hmu : (m : Rat) * u64 ≤ 1 / 4 := by
          have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt u64_pos)
            hm20 u64_le_pow2Z_z (c := -33) (by omega)
          have h2 := pow2Z_le_of_le (show (-33 : Int) ≤ -(2 : Nat) by omega)
          rw [pow2Z_neg_nat_eq 2 (by omega)] at h2; grind
        have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m))
          (Rat.le_of_lt u64_pos)) (Rat.le_of_lt u64_pos)
        have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
        have hu1 : (1 + u64) * (1 + (3 / 2) * (m : Rat) * u64) =
            1 + ((3 / 2) * (m : Rat) + 1) * u64 + (3 / 2) * ((m : Rat) * u64) * u64 := by grind
        have h32 : (3 / 2) * ((m : Rat) * u64) * u64 ≤ (1 / 2) * u64 := by
          have := Rat.mul_le_mul_of_nonneg_right hmu (Rat.le_of_lt u64_pos); grind
        rw [hcast]; grind
    have h1 := haux (k + 1) (by omega)
    have hk20 : ((k + 1 : Nat) : Rat) ≤ pow2Z 21 := by
      have h20 : (k : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hk
      have h1_20 : (1 : Rat) ≤ pow2Z 20 := Rat.le_trans (by decide : (1 : Rat) ≤ pow2Z 0)
        (pow2Z_le_of_le (by omega))
      have h21 : 2 * pow2Z 20 = pow2Z 21 := by rw [← pow2Z_add_one]; rfl
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]; grind
    have h2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k + 1)) (Rat.le_of_lt u64_pos)
      hk20 u64_le_pow2Z_z (c := -32) (by omega)
    have h3 := pow2Z_le_of_le (show (-32 : Int) ≤ -(2 : Nat) by omega)
    rw [pow2Z_neg_nat_eq 2 (by omega)] at h3; grind
  have hk20 := dim_le_pow2Z20_z hk
  have hS940 : S ≤ pow2Z 940 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hk20 (Rat.le_of_lt (pow2Z_pos 920))
    rw [← pow2Z_add] at hm; exact Rat.le_trans hSbd hm
  have h1 := Rat.mul_le_mul_of_nonneg_right hpowLe2 hSnn
  have h2 := Rat.mul_le_mul_of_nonneg_left hS940 (by decide : (0 : Rat) ≤ 2)
  have h2_941 : 2 * pow2Z 940 = pow2Z 941 := by rw [← pow2Z_add_one]; rfl
  have hke : (k : Rat) * (2 * eta64) ≤ pow2Z 941 := by
    have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt eta64_pos)
      hk20 eta64_le_pow2Z_z (c := -1055) (by omega)
    have hb := pow2Z_le_of_le (show (-1055 : Int) ≤ 940 by omega)
    have hc : 2 * pow2Z 940 = pow2Z 941 := by rw [← pow2Z_add_one]; rfl
    grind
  have h942 : 2 * pow2Z 941 = pow2Z 942 := by rw [← pow2Z_add_one]; rfl
  have h942_1020 := pow2Z_le_of_le (show (942 : Int) ≤ 1020 by omega)
  grind

private theorem sgl_bisect_step_tiny_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (pb : ProbBufs) {LgW gwW tHi loT hiT tmW : BitVec 64}
    {betaWs gradWs : List (BitVec 64)} {aEx bEx : Rat} {bi : Nat}
    (hInv : SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT hiT bi)
    (hhiLt : f64ValRat hiT < pow2Z (-398))
    (htmF : f64IsFinite tmW = true) (hloLt : f64ValRat loT < f64ValRat tmW)
    (htmLt : f64ValRat tmW < f64ValRat hiT) (b : Bool) :
    let loT' := if b then tmW else loT
    let hiT' := if b then hiT else tmW
    SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT' hiT' (bi + 1) := by
  intro loT' hiT'
  rcases hInv with ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  have hTiny : SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx (f64ValRat hiT) := by
    rcases hMode with ⟨hge, _⟩ | ht
    · exfalso; grind
    · exact ht
  rcases hTiny with ⟨_, hW⟩
  cases b <;> dsimp only [loT', hiT']
  · refine ⟨hloF, htmF, hloNN, by grind, by grind, Or.inr ⟨by grind, ?_⟩⟩
    rcases hW with ⟨ht, hle⟩ | ⟨tmHit, h1, h2, h3, hle, h4, h5⟩
    · exact Or.inl ⟨ht, by grind⟩
    · exact Or.inr ⟨tmHit, h1, h2, h3, by grind, h4, h5⟩
  · refine ⟨htmF, hhiF, by grind, by grind, hhiThi, Or.inr ⟨hhiLt, hW⟩⟩

/-- Bundled precondition hypothesis for `bwen_vsolv_sgl_bisect_t_rate_wp`. -/
private def BisectPre (P : UnifiedProb) (gF : Fin P.effNg) (R : Tier2BlockRegime P)
    (lg tHi : BitVec 64) (betaWs gradWs : List (BitVec 64)) (Lg aEx bEx : Rat) : Prop :=
  P.gKind gF = .groupSgl ∧ 0 < P.gWeight gF ∧ 2 ≤ P.g1 gF - P.g0 gF ∧
  f64IsFinite lg = true ∧ f64ValRat lg = Lg ∧ 0 ≤ Lg ∧ Lg ≤ R.L_max ∧
  f64IsFinite tHi = true ∧ 0 < f64ValRat tHi ∧ f64ValRat tHi ≤ pow2Z 480 ∧
  (R.γ_sgl_rel < 1 →
    f64ValRat tHi ≤ (101 / 100) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel ∧
    aEx ≤ f64ValRat tHi + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) ∧
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  P.BoxFeas β ∧ (∀ c : Fin P.p, (β c).abs ≤ R.M_β) ∧
  0 ≤ aEx ∧ aEx < bEx ∧ bEx ≤ R.T0_sgl ∧ bEx - aEx = R.T0_sgl / pow2Nat 100 ∧
  P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx ∧
  (0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx) ∧
  SglGradOk R gF lg Lg betaWs gradWs (P.g1 gF)

private def BisectInnerInv (P : UnifiedProb) (gF : Fin P.effNg) (pb : ProbBufs)
    (lg gwW tHi loT hiT tmW : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (x2 : BitVec 64) (jNat : Nat) : Prop :=
  ∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
    BisectPre P gF Reg lg tHi betaWs gradWs Lg aEx bEx →
    f64IsFinite loT = true → f64IsFinite hiT = true →
    0 ≤ f64ValRat loT → f64ValRat loT ≤ f64ValRat hiT → f64ValRat hiT ≤ f64ValRat tHi →
    pow2Z (-398) ≤ f64ValRat hiT →
    tmW = f64Mul 0x3FE0000000000000#64 (f64Add loT hiT) →
    f64ValRat tmW < f64ValRat hiT →
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let k := jNat - P.g0 gF
    let S := rangeSum (P.g0 gF) jNat (fun c : Fin P.p =>
      ratSq (f64ValRat (sglXFlWord pb lg gwW tmW betaWs gradWs c.val)))
    f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧
    0 ≤ S ∧ S ≤ (k : Rat) * pow2Z 920 ∧
    ratPow (1 - u64) (k + 1) * S - (k : Rat) * eta64 ≤ f64ValRat x2 ∧
    f64ValRat x2 ≤ ratPow (1 + u64) (k + 1) * S + (k : Rat) * (2 * eta64) ∧
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jNat →
      (f64ValRat (sglXFlWord pb lg gwW tmW betaWs gradWs c.val) -
        P.sglProxCoord gF Lg β c (f64ValRat tmW)).abs ≤
        f64ValRat tmW * ((Reg.δ_z + 15 * u64 * (Reg.M_z + Reg.δ_z)) / Reg.wMin) + eta64)

public theorem rangeSum_step_succ {p : Nat} (f : Fin p → Rat) {g0 j : Nat}
    (hg0j : g0 ≤ j) (hjp : j < p) :
    rangeSum g0 (j + 1) f = rangeSum g0 j f + f ⟨j, hjp⟩ := by
  unfold rangeSum
  have hc : finSum (fun c : Fin p => if g0 ≤ c.val ∧ c.val < j + 1 then f c else 0) =
      finSum (fun c : Fin p =>
        (if g0 ≤ c.val ∧ c.val < j then f c else 0) +
        (if c = ⟨j, hjp⟩ then f ⟨j, hjp⟩ else 0)) :=
    finSum_congr fun c => by
      by_cases he : c = ⟨j, hjp⟩
      · subst he
        have h1 : g0 ≤ j ∧ j < j + 1 := ⟨hg0j, Nat.lt_succ_self _⟩
        simp only [h1, ↓reduceIte]; grind
      · have hne : c.val ≠ j := fun h => he (Fin.ext h)
        by_cases hr : g0 ≤ c.val ∧ c.val < j
        · have hr' : g0 ≤ c.val ∧ c.val < j + 1 := ⟨hr.1, by omega⟩
          simp only [hr, hr', he, ↓reduceIte]; grind
        · have hr' : ¬(g0 ≤ c.val ∧ c.val < j + 1) := by omega
          simp only [hr, hr', he, ↓reduceIte]; grind
  rw [hc, finSum_add, finSum_ite_eq]

private theorem bisect_inner_step_pure {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {lg gwW tHi loT hiT tmW x2 p1 zj qW a1 aJ xjV sqW x2' : BitVec 64}
    {betaWs gradWs : List (BitVec 64)} {jF : Fin P.p}
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (hInv : BisectInnerInv P gF pb lg gwW tHi loT hiT tmW betaWs gradWs x2 jF.val)
    (hp1Rel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d lg)
      (unpackFloat .d (betaWs.getD jF.val 0#64))) p1)
    (hzjRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d p1)
      (unpackFloat .d (gradWs.getD jF.val 0#64))) zj)
    (hqRel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d gwW)
      (unpackFloat .d tmW)) qW)
    (ha1Rel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d lg)
      (unpackFloat .d (pb.rhoWs.getD jF.val 0#64))) a1)
    (haJRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a1)
      (unpackFloat .d qW)) aJ)
    (hProx : ProxInputsOptGoodOrInf zj aJ (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64)
      (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) →
      xjV = vsolvScalarProxStep zj aJ (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64)
        (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64))
    (hsqRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d xjV)
      (unpackFloat .d xjV)) sqW)
    (hx2Rel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d x2)
      (unpackFloat .d sqW)) x2') :
    BisectInnerInv P gF pb lg gwW tHi loT hiT tmW betaWs gradWs x2' (jF.val + 1) := by
  intro Reg Lg aEx bEx hPre hloF hhiF hloNN hlohi hhiThi hhiGe htmEq htmLt
  have hPrev := hInv Reg Lg aEx bEx hPre hloF hhiF hloNN hlohi hhiThi hhiGe htmEq htmLt
  rcases hPre with ⟨hkind, hgwPos, _, hlgF, hlgV, hLgNN, hLgLe, _, _, htHi480, _,
    hBox, hβBd, _, _, _, _, _, _, hGrad⟩
  rcases hPrev with ⟨hx2F, hx2NN, hSnn, hSbd, hLo, hHi, hErrPrev⟩
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (Rat.le_trans hhiThi htHi480)
  rcases hmid with ⟨_, _, _, htmF, _, _, htm400⟩
  rw [← htmEq] at htmF htm400
  have htmLo : pow2Z (-400) ≤ f64ValRat tmW := htm400 hhiGe
  have htmHi : f64ValRat tmW ≤ pow2Z 480 :=
    Rat.le_trans (Rat.le_of_lt htmLt) (Rat.le_trans hhiThi htHi480)
  have hGj := hGrad jF hj0 hj1
  have hp1Eq : p1 = f64Mul lg (betaWs.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hp1Rel hGj.2.2.1
  rw [hp1Eq] at hzjRel
  have hzjEq : zj = sglZjWord lg betaWs gradWs jF.val :=
    floatResultRel_eq_pack_of_res_not_nan hzjRel hGj.2.2.2.1
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hc := sgl_bisect_coord_pure Reg gF hkind hgwPos hlgF (hlgV ▸ hLgNN) (hlgV ▸ hLgLe)
    hgwF hgwV htmF htmLo htmHi hBox hβBd hGj.2.2.2.2.1 (hlgV.symm ▸ hGj.2.2.2.2.2.1)
    hGj.2.2.2.2.2.2.1 hGj.2.2.2.2.2.2.2 hC.2.2.2.2.1 hC.2.2.2.2.2.1
    hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2
  rcases hc with ⟨hqNN, _, ha1NN, _, haJNN, _, _, hGood, hxjF, _, hxjErrA, hxjErrB, hxj460⟩
  rw [hlgV] at hxjErrB
  have hqEq : qW = f64Div gwW tmW := floatResultRel_eq_pack_of_res_not_nan hqRel hqNN
  have ha1Eq : a1 = f64Add lg (pb.rhoWs.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan ha1Rel ha1NN
  rw [ha1Eq, hqEq] at haJRel
  have haJEq : aJ = f64Add (f64Add lg (pb.rhoWs.getD jF.val 0#64)) (f64Div gwW tmW) :=
    floatResultRel_eq_pack_of_res_not_nan haJRel haJNN
  have hxjEq : xjV = sglXFlWord pb lg gwW tmW betaWs gradWs jF.val := by
    rw [hzjEq, haJEq] at hProx; exact hProx (Or.inl hGood)
  rw [hxjEq] at hsqRel
  have hkLt : jF.val - P.g0 gF < bwenMaxDim := by have := P.hp.2; omega
  have hss := sgl_sumSq_step_pure hkLt hx2F hx2NN hxjF hxj460 hSnn hSbd hLo hHi
  rcases hss with ⟨hsqNN, _, _, hx2'NN, hx2'F, hx2'NN', hS'nn, hS'bd, hLo', hHi'⟩
  have hsqEq := floatResultRel_eq_pack_of_res_not_nan hsqRel hsqNN
  rw [hsqEq] at hx2Rel
  have hx2'Eq := floatResultRel_eq_pack_of_res_not_nan hx2Rel hx2'NN
  have hkEq : jF.val + 1 - P.g0 gF = (jF.val - P.g0 gF) + 1 := by omega
  have hSeq := rangeSum_step_succ (fun c : Fin P.p =>
    ratSq (f64ValRat (sglXFlWord pb lg gwW tmW betaWs gradWs c.val))) hj0 jF.isLt
  rw [hx2'Eq, hkEq, hSeq]
  refine ⟨hx2'F, hx2'NN', hS'nn, hS'bd, hLo', hHi', fun c hc0 hc1 => ?_⟩
  by_cases hcj : c = jF
  · subst hcj; exact hxjErrB
  · have hlt : c.val < jF.val := by have : c.val ≠ jF.val := fun h => hcj (Fin.ext h); omega
    exact hErrPrev c hc0 hlt

private theorem bisect_outer_step_pure {P : UnifiedProb} (gF : Fin P.effNg) (pb : ProbBufs)
    {lg gwW tHi loT hiT sumW tmW x2 rt loT' hiT' : BitVec 64}
    {betaWs gradWs : List (BitVec 64)} {bi : Nat}
    (hInv : ∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
      BisectPre P gF Reg lg tHi betaWs gradWs Lg aEx bEx →
      SglBisectInv Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi betaWs gradWs aEx bEx loT hiT bi)
    (hgwEq : 0 < P.gWeight gF → gwW = pb.gWws.getD gF.val 0#64)
    (hsumRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
      (unpackFloat .d hiT)) sumW)
    (htmRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d sumW)) tmW)
    (hnotLe : fcmpLeaf .le .d tmW loT = false)
    (hnotGe : fcmpLeaf .ge .d tmW hiT = false)
    (hInner : BisectInnerInv P gF pb lg gwW tHi loT hiT tmW betaWs gradWs x2 (P.g1 gF))
    (hrtRel : floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d x2)) rt)
    (hUpd : loT' = (if fcmpLeaf .gt .d rt tmW then tmW else loT) ∧
            hiT' = (if fcmpLeaf .gt .d rt tmW then hiT else tmW)) :
    ∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
      BisectPre P gF Reg lg tHi betaWs gradWs Lg aEx bEx →
      SglBisectInv Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi betaWs gradWs
        aEx bEx loT' hiT' (bi + 1) := by
  intro Reg Lg aEx bEx hPre
  have hI := hInv Reg Lg aEx bEx hPre
  rcases hPre with ⟨hkind, hgwPos, hsz2, hlgF, hlgV, hLgNN, hLgLe, htHiF, htHiPos, htHi480,
    htHiγ, hBox, hβBd, ha0, hab, hbT0, hdiff, hbOk, haOk, hGrad⟩
  have hgwE := hgwEq hgwPos
  rcases hI with ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (Rat.le_trans hhiThi htHi480)
  rcases hmid with ⟨hsumNN, _, htmNN, htmF, _, _, _⟩
  have hsumEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hsumNN
  rw [hsumEq] at htmRel
  have htmEq : tmW = f64Mul 0x3FE0000000000000#64 (f64Add loT hiT) :=
    floatResultRel_eq_pack_of_res_not_nan htmRel htmNN
  rw [← htmEq] at htmF
  have hloLt : f64ValRat loT < f64ValRat tmW := by
    by_cases hlt : f64ValRat loT < f64ValRat tmW
    · exact hlt
    · exfalso
      have h := (fcmpLeaf_eq_rat_le htmF hloF).mpr (by grind)
      rw [h] at hnotLe; cases hnotLe
  have htmLt : f64ValRat tmW < f64ValRat hiT := by
    by_cases hlt : f64ValRat tmW < f64ValRat hiT
    · exact hlt
    · exfalso
      have h := (fcmpLeaf_eq_rat_ge htmF hhiF).mpr (by grind)
      rw [h] at hnotGe; cases hnotGe
  have hI' : SglBisectInv Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi betaWs gradWs
      aEx bEx loT hiT bi := ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  by_cases hhiGe : pow2Z (-398) ≤ f64ValRat hiT
  · have hIn := hInner Reg Lg aEx bEx
      ⟨hkind, hgwPos, hsz2, hlgF, hlgV, hLgNN, hLgLe, htHiF, htHiPos, htHi480,
        htHiγ, hBox, hβBd, ha0, hab, hbT0, hdiff, hbOk, haOk, hGrad⟩
      hloF hhiF hloNN hlohi hhiThi hhiGe htmEq htmLt
    rcases hIn with ⟨hx2F, hx2NN, hSnn, hSbd, hLo, hHi, hErr⟩
    have hx2Le : f64ValRat x2 ≤ pow2Z 1020 :=
      sumSq_le_pow2Z1020 (Nat.le_trans (P.blockSize_le_p gF) P.hp.2) hSnn hSbd hHi
    have hrtNN := (fsqrt_finite_of_nonneg hx2F hx2NN).1
    have hrtEq : rt = f64Sqrt x2 := floatResultRel_eq_pack_of_res_not_nan hrtRel hrtNN
    rw [hUpd.1, hUpd.2, hrtEq]
    refine sgl_bisect_step_pure Reg gF hkind hgwPos hsz2 pb hlgV hLgNN hLgLe hBox hβBd
      ha0 hab hbT0 hbOk haOk htHi480 hI' htmEq hloLt htmLt fun _ => ?_
    rw [← hgwE]; exact ⟨hx2F, hx2NN, hx2Le, hErr, hLo, hHi⟩
  · rw [hUpd.1, hUpd.2]
    exact sgl_bisect_step_tiny_pure Reg gF pb hI' (by grind) htmF hloLt htmLt
      (fcmpLeaf .gt .d rt tmW)

private def BisectBreakInv (P : UnifiedProb) (gF : Fin P.effNg) (pb : ProbBufs)
    (lg tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (loT hiT : BitVec 64) (bi : Nat) : Prop :=
  ∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
    BisectPre P gF Reg lg tHi betaWs gradWs Lg aEx bEx →
    SglBisectInv Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi betaWs gradWs aEx bEx loT hiT bi ∧
    (bi = 52 ∨
      let tm := f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)
      f64ValRat tm ≤ f64ValRat loT ∨ f64ValRat hiT ≤ f64ValRat tm ∨ f64ValRat tm ≤ 0)

private def BisectOuterInv (P : UnifiedProb) (gF : Fin P.effNg) (pb : ProbBufs)
    (lg tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (loT hiT : BitVec 64) (bi : Nat) : Prop :=
  ∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
    BisectPre P gF Reg lg tHi betaWs gradWs Lg aEx bEx →
    SglBisectInv Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi betaWs gradWs aEx bEx loT hiT bi

set_option maxHeartbeats 300000 in
/-- `bwen_vsolv_sgl_bisect_t` satisfies `bwenVsolvSglBisectTRateSpec` (`<= std3`). -/
public theorem bwen_vsolv_sgl_bisect_t_rate_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvSglBisectTRateSpec xs m Q X →
      Func.wp Γ bwen_vsolv_sgl_bisect_t_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, lg, tHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  unfold Func.wp bwen_vsolv_sgl_bisect_t_body
  dsimp only
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hWf with ⟨hbL, _, _, _, _, _, _, _, _, hbtL, _⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  clear hm
  sym =>
    fsteps_nogrp
    · -- Main path: `t_hi` finite & `t_hi > 0.0`
      ftactic =>
        refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
        refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
        refine wp_bwen_grp_weight hm0 hVal hg fun _ gw hgwF hgwV hgwEq => ?_
        have hg01 : g0.toNat < g1.toNat := by omega
        have hg1p : g1.toNat ≤ P.p := by omega
        have hG0 := sgl_view_grad g0 hm0 hbtL (by omega) hpM
        have hdropL : (sb.betaTmpWs.drop g0.toNat).length = P.p - g0.toNat := by
          simp [List.length_drop, hbtL]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_break_state
              (brkTs := [f64, f64, i32]) (lpTs := [f64, f64, i32])
              (fun x => x)
              (fun (loT, hiT, bi, ()) mlB => mlB = mem ∧
                BisectBreakInv P gF pb lg tHi sb.betaWs sb.betaTmpWs loT hiT bi.toNat)
              (fun x => x) (fun (_, _, bi, ()) => 52 - bi.toNat)
              (fun (loT, hiT, bi, ()) mlL => mlL = mem ∧ bi.toNat ≤ 52 ∧
                BisectOuterInv P gF pb lg tHi sb.betaWs sb.betaTmpWs loT hiT bi.toNat)
              (fun B (loT, hiT, bi, ()) mlB hB => ?_)
              (fun B L (loT, hiT, bi, ()) mlL hB ihL hinvL => ?_)
              (fun B L hB hL => ?_)
            · -- Break block: `return 0.5 * (lo_t + hi_t)`
              rcases hB with ⟨rfl, hInvB⟩
              sym =>
                fsteps
                tactic =>
                  intro Reg Lg aEx bEx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
                    h14 h15 h16 h17 h18 h19 h20
                  obtain ⟨sumW, hsumRel, htStarRel⟩ : ∃ x : BitVec 64,
                      floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
                        (unpackFloat .d hiT)) x ∧
                      floatResultRel .d (UnpackedFloat.mul .binary64
                        (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d x)) r :=
                    ⟨_, by assumption, by assumption⟩
                  have ⟨hI, hEx⟩ := hInvB Reg Lg aEx bEx
                    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                      h14, h15, h16, h17, h18, h19, h20⟩
                  have ⟨hsNN, hmNN, hRes⟩ := sgl_bisect_exit_pure Reg gF pb h17 h10
                    (fun hγ => (h11 hγ).1) hI hEx
                  have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hsNN
                  rw [hsEq] at htStarRel
                  have htEq := floatResultRel_eq_pack_of_res_not_nan htStarRel hmNN
                  rw [htEq]; exact hRes
            · -- Outer loop body: `while (bi < 52u)`
              clear hQ
              rcases hinvL with ⟨rfl, hbiLe, hInvL⟩
              sym =>
                fsteps_nogrp
                · -- `tm <= lo_t` -> break
                  tactic =>
                    obtain ⟨sumW, hsumRel, htmRel⟩ : ∃ x : BitVec 64,
                        floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
                          (unpackFloat .d hiT)) x ∧
                        floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d x)) r :=
                      ⟨_, by assumption, by assumption⟩
                    have hleT : fcmpLeaf .le .d r loT = true := by assumption
                    refine ⟨rfl, fun Reg Lg aEx bEx hPre => ?_⟩
                    have hI := hInvL Reg Lg aEx bEx hPre
                    have hmid := sgl_midpoint_err hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
                      (Rat.le_trans hI.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1)
                    have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hmid.1
                    rw [hsEq] at htmRel
                    have htmEq := floatResultRel_eq_pack_of_res_not_nan htmRel hmid.2.2.1
                    rw [htmEq] at hleT
                    exact ⟨hI, Or.inr (Or.inl ((fcmpLeaf_eq_rat_le hmid.2.2.2.1 hI.1).mp hleT))⟩
                · -- `tm >= hi_t` -> break
                  tactic =>
                    obtain ⟨sumW, hsumRel, htmRel⟩ : ∃ x : BitVec 64,
                        floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
                          (unpackFloat .d hiT)) x ∧
                        floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d x)) r :=
                      ⟨_, by assumption, by assumption⟩
                    have hgeT : fcmpLeaf .ge .d r hiT = true := by assumption
                    refine ⟨rfl, fun Reg Lg aEx bEx hPre => ?_⟩
                    have hI := hInvL Reg Lg aEx bEx hPre
                    have hmid := sgl_midpoint_err hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
                      (Rat.le_trans hI.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1)
                    have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hmid.1
                    rw [hsEq] at htmRel
                    have htmEq := floatResultRel_eq_pack_of_res_not_nan htmRel hmid.2.2.1
                    rw [htmEq] at hgeT
                    exact ⟨hI, Or.inr (Or.inr (Or.inl
                      ((fcmpLeaf_eq_rat_ge hmid.2.2.2.1 hI.2.1).mp hgeT)))⟩
                · -- Inner loop `while (j < g1)` (read-only!)
                  ftactic =>
                    have hbiLt : bi.toNat < 52 := by assumption
                    obtain ⟨sumW, hsumRel, htmRel⟩ : ∃ x : BitVec 64,
                        floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
                          (unpackFloat .d hiT)) x ∧
                        floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d x)) r :=
                      ⟨_, by assumption, by assumption⟩
                    have hnotLe : fcmpLeaf .le .d r loT = false := by assumption
                    have hnotGe : fcmpLeaf .ge .d r hiT = false := by assumption
                    let tmW : BitVec 64 := r
                    refine wp_loop_inv_same (ts := [f64, i64])
                      (fun (x2, j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
                        BisectInnerInv P gF pb lg gw tHi loT hiT tmW
                          sb.betaWs sb.betaTmpWs x2 j.toNat)
                      (fun (_, j, ()) => g1.toNat - j.toNat)
                      (fun J2 hJ2 => ?_) (fun J2 (x2, j, ()) hinv2 ih2 => ?_)
                    · sym =>
                        fsteps
                        tactic =>
                          refine ⟨Nat.le_refl _, by omega,
                            fun Reg Lg aEx bEx _ _ _ _ _ _ _ _ _ => ?_⟩
                          have hg0F : g0.toNat = P.g0 gF := hg0
                          have h0v : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                          rw [hg0F, Nat.sub_self, rangeSum_empty _, h0v]
                          exact ⟨f64IsFinite_zero, by grind, Rat.le_refl, by grind,
                            by grind, by grind, fun c h1 h2 => by omega⟩
                    · rcases hinv2 with ⟨hg0j, hjg1, hIn⟩
                      have hsub : (j - g0).toNat = j.toNat - g0.toNat := by bv_omega
                      sym =>
                        fsteps_nogrp
                        · -- Inner loop body (`j < g1`)
                          ftactic =>
                            have hjLt : j.toNat < g1.toNat := by assumption
                            have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
                            let jF : Fin P.p := ⟨j.toNat, hjp⟩
                            rename_i p1 hp1Rel zj hzjRel a1 ha1Rel qW hqRel haJRel
                            let aJ : BitVec 64 := r
                            have hbG : sb.betaWs[j.toNat]'(hbL.symm ▸ hjp) =
                                sb.betaWs.getD jF.val 0#64 :=
                              getElem_eq_getD sb.betaWs 0#64 (hbL.symm ▸ hjp) rfl
                            have hbtG : (sb.betaTmpWs.drop g0.toNat)[j.toNat - g0.toNat]'(by
                                rw [hdropL]; exact Nat.sub_lt_sub_right hg0j hjp) =
                                sb.betaTmpWs.getD jF.val 0#64 :=
                              drop_getD_sub hg0j (hbtL.symm ▸ hjp)
                            have hrhoG : pb.rhoWs[j.toNat]'(hrhoL.symm ▸ hjp) =
                                pb.rhoWs.getD jF.val 0#64 :=
                              getElem_eq_getD pb.rhoWs 0#64 (hrhoL.symm ▸ hjp) rfl
                            have hlpG : pb.lpWs[j.toNat]'(hlpL.symm ▸ hjp) =
                                pb.lpWs.getD jF.val 0#64 :=
                              getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hjp) rfl
                            have hlnG : pb.lnWs[j.toNat]'(hlnL.symm ▸ hjp) =
                                pb.lnWs.getD jF.val 0#64 :=
                              getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hjp) rfl
                            have hloG : pb.loWs[j.toNat]'(hloL.symm ▸ hjp) =
                                pb.loWs.getD jF.val 0#64 :=
                              getElem_eq_getD pb.loWs 0#64 (hloL.symm ▸ hjp) rfl
                            have hhiG : pb.hiWs[j.toNat]'(hhiL.symm ▸ hjp) =
                                pb.hiWs.getD jF.val 0#64 :=
                              getElem_eq_getD pb.hiWs 0#64 (hhiL.symm ▸ hjp) rfl
                            refine wp_join_same_eb (ts := [f64])
                              (fun (xjV, ()) =>
                                ProxInputsOptGoodOrInf zj aJ (pb.lpWs.getD jF.val 0#64)
                                  (pb.lnWs.getD jF.val 0#64) (pb.loWs.getD jF.val 0#64)
                                  (pb.hiWs.getD jF.val 0#64) →
                                  xjV = vsolvScalarProxStep zj aJ (pb.lpWs.getD jF.val 0#64)
                                    (pb.lnWs.getD jF.val 0#64) (pb.loWs.getD jF.val 0#64)
                                    (pb.hiWs.getD jF.val 0#64))
                              (fun Jprox hJprox => ?_) (fun _ (xjV, ()) hProx => ?_)
                            · clear hG0 hm0
                              rw [hlpG, hlnG, hloG, hhiG]
                              exact sgl_prox_entry_wp hJprox
                            · peel_blocks; sym =>
                                fsteps
                                · tactic =>
                                    have h1 := bv64_add1_toNat j
                                      (by unfold bwenMaxDim at hpM; omega)
                                    rw [h1]; omega
                                · tactic =>
                                    let x2' : BitVec 64 := r
                                    obtain ⟨sqW, hsqRel, hx2Rel⟩ : ∃ sqW : BitVec 64,
                                        floatResultRel .d (UnpackedFloat.mul .binary64
                                          (unpackFloat .d xjV) (unpackFloat .d xjV)) sqW ∧
                                        floatResultRel .d (UnpackedFloat.add .binary64
                                          (unpackFloat .d x2) (unpackFloat .d sqW)) x2' :=
                                      ⟨_, by assumption, by assumption⟩
                                    have h1 := bv64_add1_toNat j
                                      (by unfold bwenMaxDim at hpM; omega)
                                    rw [h1]
                                    rw [hbG] at hp1Rel; rw [hbtG] at hzjRel; rw [hrhoG] at ha1Rel
                                    have hStep : BisectInnerInv P gF pb lg gw tHi loT hiT tmW
                                        sb.betaWs sb.betaTmpWs x2' (jF.val + 1) :=
                                      bisect_inner_step_pure hVal gF hgwF hgwV
                                        (hg0 ▸ hg0j) (hg1 ▸ hjLt)
                                        hIn hp1Rel hzjRel hqRel ha1Rel haJRel hProx hsqRel hx2Rel
                                    exact ⟨by omega, by omega, hStep⟩
                        · -- Inner loop exit (`!(j < g1)`): update `lo_t`/`hi_t`, `bi++`
                          ftactic =>
                            have hg1F : g1.toNat = P.g1 gF := hg1
                            have hjEq : j.toNat = P.g1 gF := by omega
                            rw [hjEq] at hIn
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_same_eb (ts := [f64, f64])
                                  (fun (loT', hiT', ()) =>
                                    ∃ rt : BitVec 64,
                                      floatResultRel .d (UnpackedFloat.sqrt .binary64
                                        (unpackFloat .d x2)) rt ∧
                                      loT' = (if fcmpLeaf .gt .d rt tmW then tmW else loT) ∧
                                      hiT' = (if fcmpLeaf .gt .d rt tmW then hiT else tmW))
                                  (fun Jup hJup => ?_) (fun _ (loT', hiT', ()) hUpd => ?_)
                                · sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hrt : floatResultRel .d (UnpackedFloat.sqrt .binary64
                                            (unpackFloat .d x2)) r := by assumption
                                        have ht : fcmpLeaf .gt .d r tmW = true := by assumption
                                        exact ⟨r, hrt, by simp only [ht, ↓reduceIte]; rfl,
                                          by simp only [ht, ↓reduceIte]⟩
                                    · tactic =>
                                        have hrt : floatResultRel .d (UnpackedFloat.sqrt .binary64
                                            (unpackFloat .d x2)) r := by assumption
                                        have hf : fcmpLeaf .gt .d r tmW = false := by assumption
                                        exact ⟨r, hrt,
                                          by simp only [hf, Bool.false_eq_true, ↓reduceIte],
                                          by simp only [hf, Bool.false_eq_true, ↓reduceIte]; rfl⟩
                                · peel_blocks; sym =>
                                    fsteps
                                    · tactic => bv_omega
                                    · tactic =>
                                        rcases hUpd with ⟨rt, hrtRel, hloU, hhiU⟩
                                        refine ⟨rfl, by bv_omega, ?_⟩
                                        have hbi1 : (bi + 1).toNat = bi.toNat + 1 := by bv_omega
                                        rw [hbi1]
                                        exact bisect_outer_step_pure gF pb hInvL hgwEq
                                          hsumRel htmRel hnotLe hnotGe hIn hrtRel ⟨hloU, hhiU⟩
                · -- `!(tm > 0.0)` -> break
                  tactic =>
                    obtain ⟨sumW, hsumRel, htmRel⟩ : ∃ x : BitVec 64,
                        floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
                          (unpackFloat .d hiT)) x ∧
                        floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d x)) r :=
                      ⟨_, by assumption, by assumption⟩
                    have hnotGt : fcmpLeaf .gt .d r 0#64 = false := by assumption
                    refine ⟨rfl, fun Reg Lg aEx bEx hPre => ?_⟩
                    have hI := hInvL Reg Lg aEx bEx hPre
                    have hmid := sgl_midpoint_err hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
                      (Rat.le_trans hI.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1)
                    have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hmid.1
                    rw [hsEq] at htmRel
                    have htmEq := floatResultRel_eq_pack_of_res_not_nan htmRel hmid.2.2.1
                    rw [htmEq] at hnotGt
                    have hle0 : f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)) ≤ 0 := by
                      by_cases hle : f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)) ≤ 0
                      · exact hle
                      · exfalso
                        have h := (fcmpLeaf_gt_zero_iff hmid.2.2.2.1).mpr (by grind)
                        rw [h] at hnotGt; cases hnotGt
                    exact ⟨hI, Or.inr (Or.inr (Or.inr hle0))⟩
                · -- `!(bi < 52u)` -> break
                  tactic =>
                    have hbi52 : bi.toNat = 52 := by bv_omega
                    exact ⟨rfl, fun Reg Lg aEx bEx hPre =>
                      ⟨hInvL Reg Lg aEx bEx hPre, Or.inl hbi52⟩⟩
            · -- Outer loop entry
              sym =>
                fsteps
                tactic =>
                  refine ⟨rfl, by decide, fun Reg Lg aEx bEx hPre => ?_⟩
                  rcases hPre with ⟨_, _, _, _, _, _, _, htHiF, htHiPos, _, htHiγ, _, _,
                    ha0, hab, _, _, _, _, _⟩
                  exact sgl_bisect_init_pure Reg gF pb (by grind) htHiF (Rat.le_of_lt htHiPos)
                    (fun hγ => (htHiγ hγ).2)
    · -- Early exit 1 (`!(t_hi > 0.0)`): unreachable under `BisectPre`
      tactic =>
        intro Reg Lg aEx bEx _ _ _ _ _ _ _ htHiF htHiPos _ _ _ _ _ _ _ _ _ _ _
        have hgt := (fcmpLeaf_gt_zero_iff htHiF).mpr htHiPos
        have hf : fcmpLeaf .gt .d tHi 0#64 = false := by assumption
        rw [hgt] at hf; cases hf
    · -- Early exit 2 (`!iv_is_finite(t_hi)`): unreachable under `BisectPre`
      tactic =>
        intro Reg Lg aEx bEx _ _ _ _ _ _ _ htHiF _ _ _ _ _ _ _ _ _ _ _ _
        have hne := (f64IsFinite_iff_le_expMask tHi).mp htHiF
        have heq : (tHi &&& 9218868437227405312#64) = 9218868437227405312#64 := by assumption
        exact absurd heq hne

#assert_std3 bwen_vsolv_sgl_bisect_t_rate_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate
