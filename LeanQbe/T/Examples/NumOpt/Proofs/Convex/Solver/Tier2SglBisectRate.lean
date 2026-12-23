/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglAssemble
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglTStarMath
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2SglBisectRate`: Rate-Refined WP for SGL Bisection (`<= std3`)

Refines `bwen_vsolv_sgl_bisect_t` (`bwen_verified_solver.h:615-652`, `<= std3`) to deliver
`SglBisectRes`, plus shared SGL framing & scalar-prox WP helpers reused by `Tier2SglRate`.
-/

set_option autoImplicit false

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
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit (betaTmp_addr_eq bv64_addr_idx
  bv64_addr_idx4 colSlice_getD eq_of_le_of_not_ult list_lt lt_of_lt_succ_ne
  lt_pow64_sub1_of_lt_dim nat_sub_succ_lt r_1pu_nn r_add_le r_al r_an r_ar r_le_add_r r_le_lt
  r_lt_le r_ml r_mn r_mr r_nadd r_nadd_q r_nle r_nmul r_nn r_qle r_qle_n r_qlt_n r_qmul_q r_qnn
  r_sub_le r_tr r_two_mul r_u_nn wp_jnz_f wp_jnz_split wp_jnz_t)

/-! ## 0. Zero-Bloat Local Arithmetic & Separation Helpers -/

private theorem valid_ng_pos' {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hneN : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  exact Nat.pos_of_ne_zero (hPng ▸ hneN)

private theorem col_fit' {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {j : BitVec 64} (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hj
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1
  exact hxL.symm ▸ h1

private theorem col_addr_eq' {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {j : BitVec 64} (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hPn : ps.n.toNat = P.n := hVal.1
  have hjM : j.toNat ≤ bwenMaxDim := Nat.le_trans (Nat.le_of_lt hj) P.hp.2
  have hjn : j.toNat * P.n ≤ 1048576 * 1048576 := Nat.mul_le_mul hjM P.hn.2
  have hjnLt : j.toNat * P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
  have h8jn : j.toNat * P.n * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjn) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjnLt, Nat.mod_eq_of_lt h8jn,
    Nat.mul_comm 8 (j.toNat * P.n), Nat.mod_eq_of_lt h8jn]

private theorem probMem_col_slice' {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq' hVal hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit' hVal hj)] at hm
  rw [sep_comm (BwenProbMem probPtr ps)] at hm
  simp only [sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem bv32_add1_lt52 {bi : BitVec 32} (h : bi.toNat < 52) :
    (bi + 1#32).toNat = bi.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide))

private theorem bv64_sub_toNat_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le h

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
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg
      exact Nat.lt_one_iff.mp hg
    have hG0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hP0
    have hc : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [gF, hg0])
    have hs : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, gF, hg0]
    exact ⟨by unfold UnifiedProb.g0; rw [hc, P.hgPtr0]; rfl,
      by unfold UnifiedProb.g1; rw [hs, P.hgPtrLast, hPp],
      (hG0.2.2 gF).1, (hG0.2.2 gF).2⟩
  · intro hne
    have hPpos := valid_ng_pos' hVal hne
    have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; exact hg
    have hadd : (g + 1#64).toNat = g.toNat + 1 :=
      bv64_add1_toNat g (lt_pow64_sub1_of_lt_dim hglt (Nat.le_trans P.hng P.hp.2))
    have hkd := hGpos.2 gF
    exact ⟨hglt, hlens.1.symm ▸ Nat.lt_succ_of_lt hglt,
      hlens.1.symm ▸ Nat.add_lt_add_right hglt 1, hlens.2.1.symm ▸ hglt,
      hlens.2.2.symm ▸ hglt, hadd, hGpos.1 gF.castSucc, hGpos.1 gF.succ,
      hkd.1, hkd.2.1, hkd.2.2⟩

public theorem bv64_step_le {j g1 : BitVec 64} {p : Nat}
    (hj : j.toNat < g1.toNat) (hg1 : g1.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    (j + 1).toNat = j.toNat + 1 ∧
    g1.toNat - (j + 1).toNat < g1.toNat - j.toNat ∧
    (j + 1).toNat ≤ g1.toNat := by
  have h1 := bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim (Nat.lt_of_lt_of_le hj hg1) hpM)
  exact ⟨h1, h1 ▸ nat_sub_succ_lt hj, h1 ▸ hj⟩

public theorem take_append_pk_len {xs pk : List (BitVec 64)} {g0 p : Nat}
    (hxs : xs.length = p) (hg0 : g0 ≤ p) (hpk : pk.length = (xs.drop g0).length) :
    (xs.take g0 ++ pk).length = p := by
  rw [List.length_append, List.length_take_of_le (hxs.symm ▸ hg0), hpk, List.length_drop, hxs]
  exact Nat.add_sub_cancel' hg0

public theorem take_append_set_getD {xs : List (BitVec 64)} {g0 j k : Nat} {v : BitVec 64}
    (hg0j : g0 ≤ j) (hj : j < xs.length) :
    (xs.take g0 ++ (xs.drop g0).set (j - g0) v).getD k 0#64 =
      if k = j then v else xs.getD k 0#64 := by
  have hg0Le : g0 ≤ xs.length := Nat.le_trans hg0j (Nat.le_of_lt hj)
  have htl : (xs.take g0).length = g0 := List.length_take_of_le hg0Le
  have hdl : (xs.drop g0).length = xs.length - g0 := List.length_drop
  have htot : (xs.take g0 ++ (xs.drop g0).set (j - g0) v).length = xs.length := by
    rw [List.length_append, htl, List.length_set, hdl, Nat.add_sub_cancel' hg0Le]
  by_cases hlt : k < g0
  · have hne : k ≠ j := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hg0j)
    simp only [hne, ↓reduceIte]
    have hkxs : k < xs.length := Nat.lt_of_lt_of_le hlt hg0Le
    rw [getD_eq_getElem _ _ _ (htot.symm ▸ hkxs),
      List.getElem_append_left (htl.symm ▸ hlt), List.getElem_take,
      getElem_eq_getD xs 0#64 hkxs rfl]
  · have hg0k : g0 ≤ k := Nat.le_of_not_lt hlt
    by_cases hklen : k < xs.length
    · rw [getD_eq_getElem _ _ _ (htot.symm ▸ hklen),
        List.getElem_append_right (htl.symm ▸ hg0k)]
      simp only [htl]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, List.getElem_set_self]
      · have hne : j - g0 ≠ k - g0 := fun heq => hkj (by
          have := congrArg (· + g0) heq
          rw [Nat.sub_add_cancel hg0j, Nat.sub_add_cancel hg0k] at this
          exact this.symm)
        simp only [hkj, ↓reduceIte]
        rw [List.getElem_set_ne hne, List.getElem_drop]
        exact getElem_eq_getD xs 0#64 (by rw [Nat.add_sub_cancel' hg0k]; exact hklen)
          (Nat.add_sub_cancel' hg0k)
    · have hne : k ≠ j := fun h => hklen (h ▸ hj)
      simp only [hne, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (htot.symm ▸ Nat.le_of_not_lt hklen),
        List.getElem?_eq_none (Nat.le_of_not_lt hklen)]

public theorem drop_getD_sub {xs : List (BitVec 64)} {g0 j : Nat}
    (hg0j : g0 ≤ j) (hj : j < xs.length) :
    (xs.drop g0)[j - g0]'(by rw [List.length_drop]; exact Nat.sub_lt_sub_right hg0j hj) =
      xs.getD j 0#64 := by
  rw [List.getElem_drop]
  exact getElem_eq_getD xs 0#64 (by rw [Nat.add_sub_cancel' hg0j]; exact hj)
    (Nat.add_sub_cancel' hg0j)

@[expose] public def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

@[expose] public def BwenVsolvStateTailSgl (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    Mem 64 → Prop :=
  BwenCertOutMem stPtr st.cert ⋆
  cell64 (stPtr + 80#64) st.pTheta ⋆ cell64 (stPtr + 88#64) st.pScreen ⋆
  cell64 (stPtr + 104#64) st.pColNormHi ⋆ cell64 (stPtr + 128#64) st.pWork2n ⋆
  cell64 (stPtr + 136#64) st.pBetaPrev ⋆ cell64 (stPtr + 152#64) st.pRTmp ⋆
  cell64 (stPtr + 160#64) st.iters

private theorem sep_arr12_split {C c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Mem 64 → Prop} :
    (C ⋆ (c0 ⋆ (c1 ⋆ (c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (c8 ⋆ (c9 ⋆ (c10 ⋆ c11)))))))))))) =
      (c0 ⋆ c3 ⋆ c5 ⋆ c6 ⋆ c9 ⋆ (C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ c7 ⋆ c8 ⋆ c10 ⋆ c11)) := by
  -- Pull c0, c3, c5, c6, c9 to front cleanly using sep_assoc / sep_comm
  have h1 : (C ⋆ (c0 ⋆ (c1 ⋆ (c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆
        (c6 ⋆ (c7 ⋆ (c8 ⋆ (c9 ⋆ (c10 ⋆ c11)))))))))))) =
      (c0 ⋆ (C ⋆ c1 ⋆ c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (c8 ⋆ (c9 ⋆ (c10 ⋆ c11)))))))))) := by
    rw [← sep_assoc C c0, sep_comm C c0, sep_assoc c0 C, ← sep_assoc C c1,
      ← sep_assoc (C ⋆ c1) c2]
  have h2 : (C ⋆ c1 ⋆ c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (c8 ⋆ (c9 ⋆ (c10 ⋆ c11))))))))) =
      (c3 ⋆ (C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (c8 ⋆ (c9 ⋆ (c10 ⋆ c11)))))))) := by
    let Q := C ⋆ c1 ⋆ c2
    change (Q ⋆ (c3 ⋆ (c4 ⋆ _))) = (c3 ⋆ (Q ⋆ c4 ⋆ _))
    rw [← sep_assoc Q c3, sep_comm Q c3, sep_assoc c3 Q, ← sep_assoc Q c4]
  have h3 : (C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (c8 ⋆ (c9 ⋆ (c10 ⋆ c11))))))) =
      (c5 ⋆ c6 ⋆ (C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ c7 ⋆ c8 ⋆ (c9 ⋆ (c10 ⋆ c11)))) := by
    let Q := C ⋆ c1 ⋆ c2 ⋆ c4
    change (Q ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (c8 ⋆ _))))) = (c5 ⋆ c6 ⋆ (Q ⋆ c7 ⋆ c8 ⋆ _))
    rw [← sep_assoc c5 c6, ← sep_assoc Q (c5 ⋆ c6), sep_comm Q (c5 ⋆ c6), sep_assoc (c5 ⋆ c6) Q,
      ← sep_assoc Q c7, ← sep_assoc (Q ⋆ c7) c8]
  have h4 : (C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ c7 ⋆ c8 ⋆ (c9 ⋆ (c10 ⋆ c11))) =
      (c9 ⋆ (C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ c7 ⋆ c8 ⋆ c10 ⋆ c11)) := by
    let Q := C ⋆ c1 ⋆ c2 ⋆ c4 ⋆ c7 ⋆ c8
    change (Q ⋆ (c9 ⋆ (c10 ⋆ c11))) = (c9 ⋆ (Q ⋆ c10 ⋆ c11))
    rw [← sep_assoc Q c9, sep_comm Q c9, sep_assoc c9 Q, ← sep_assoc Q c10]
  rw [h1, h2, h3, h4]
  simp only [sep_assoc]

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
      (cell64 (stPtr + 72#64) st.pBeta ⋆ (cell64 (stPtr + 80#64) st.pTheta ⋆
       (cell64 (stPtr + 88#64) st.pScreen ⋆ (cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       (cell64 (stPtr + 104#64) st.pColNormHi ⋆ (cell64 (stPtr + 112#64) st.pGrpFrob ⋆
       (cell64 (stPtr + 120#64) st.pR ⋆ (cell64 (stPtr + 128#64) st.pWork2n ⋆
       (cell64 (stPtr + 136#64) st.pBetaPrev ⋆ (cell64 (stPtr + 144#64) st.pBetaTmp ⋆
       (cell64 (stPtr + 152#64) st.pRTmp ⋆ cell64 (stPtr + 160#64) st.iters))))))))))) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [h12]; exact sep_arr12_split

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

private theorem sep_hdr_eq {P0 X Y LP LN RH LO HI G V R : Mem 64 → Prop} :
    ((P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ V ⋆ R) =
      (P0 ⋆ (X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G ⋆ V ⋆ R)) := by
  have h1 : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) =
      (P0 ⋆ (X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G)) := by
    rw [sep_assoc P0 X, sep_assoc P0 (X ⋆ Y), sep_assoc P0 (X ⋆ Y ⋆ LP),
      sep_assoc P0 (X ⋆ Y ⋆ LP ⋆ LN), sep_assoc P0 (X ⋆ Y ⋆ LP ⋆ LN ⋆ RH),
      sep_assoc P0 (X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO), sep_assoc P0 (X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI)]
  rw [h1, sep_assoc P0 _ V, sep_assoc P0 _ R]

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
  unfold OpaqueFrame; exact sep_hdr_eq ▸ hm

private theorem sep_grp_pos_eq {P0 X Y LP LN RH LO HI GP GK GW V R : Mem 64 → Prop} :
    ((P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ (GP ⋆ GK ⋆ GW)) ⋆ V ⋆ R) =
      (P0 ⋆ GP ⋆ GK ⋆ GW ⋆ (X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ V ⋆ R)) := by
  rw [sep_hdr_eq]
  let S := X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI
  let G := GP ⋆ GK ⋆ GW
  change (P0 ⋆ (S ⋆ G ⋆ V ⋆ R)) = (P0 ⋆ GP ⋆ GK ⋆ GW ⋆ (S ⋆ V ⋆ R))
  rw [sep_comm S G, sep_assoc G S V, sep_assoc G (S ⋆ V) R, ← sep_assoc P0 G,
    ← sep_assoc P0 (GP ⋆ GK) GW, ← sep_assoc P0 GP GK]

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
  unfold OpaqueFrame; exact sep_grp_pos_eq ▸ hm

private theorem sep_grad_perm {P0 X Y LP LN RH LO HI G C0 C1 C2 C3 C4 ST B Th Sc Cn2 Cnh Gf
    R0 W2n Bp BtPre BtPost Rt R : Mem 64 → Prop} :
    ((P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆
      ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ ST) ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ R0 ⋆ W2n ⋆ Bp ⋆
        (BtPre ⋆ BtPost) ⋆ Rt) ⋆ R) =
      (P0 ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B ⋆ Cn2 ⋆ Gf ⋆ BtPost ⋆
        (X ⋆ Y ⋆ G ⋆ ST ⋆ Th ⋆ Sc ⋆ Cnh ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre ⋆ Rt ⋆ R)) := by
  -- 1. Factor ProbMem into (P0 ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI) ⋆ (X ⋆ Y ⋆ G)
  have hProb : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) =
      ((P0 ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI) ⋆ (X ⋆ Y ⋆ G)) := by
    let XY := X ⋆ Y
    let L5 := LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI
    have hL5 : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI) = (P0 ⋆ XY ⋆ L5) := by
      simp only [XY, L5, sep_assoc]
    have hL5' : (P0 ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI) = (P0 ⋆ L5) := by
      simp only [L5, sep_assoc]
    rw [hL5, hL5', sep_assoc P0 XY L5, sep_comm XY L5, ← sep_assoc P0 L5 XY,
      sep_assoc (P0 ⋆ L5) XY G]
  -- 2. Factor `VsolvStateMem` into active SGL pointers/arrays + tail frame.
  have hSt : ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ ST) ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ R0 ⋆ W2n ⋆ Bp ⋆
      (BtPre ⋆ BtPost) ⋆ Rt) =
      ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B ⋆ Cn2 ⋆ Gf ⋆ BtPost) ⋆
        (ST ⋆ Th ⋆ Sc ⋆ Cnh ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre ⋆ Rt)) := by
    let C := C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4
    change (C ⋆ ST ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ R0 ⋆ W2n ⋆ Bp ⋆ (BtPre ⋆ BtPost) ⋆ Rt) =
      ((C ⋆ B ⋆ Cn2 ⋆ Gf ⋆ BtPost) ⋆ (ST ⋆ Th ⋆ Sc ⋆ Cnh ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre ⋆ Rt))
    rw [sep_assoc C ST B, sep_comm ST B, ← sep_assoc C B ST,
      sep_assoc (C ⋆ B) ST Th, sep_assoc (C ⋆ B) (ST ⋆ Th) Sc,
      sep_assoc (C ⋆ B) (ST ⋆ Th ⋆ Sc) Cn2, sep_comm (ST ⋆ Th ⋆ Sc) Cn2,
      ← sep_assoc (C ⋆ B) Cn2 (ST ⋆ Th ⋆ Sc),
      sep_assoc (C ⋆ B ⋆ Cn2) (ST ⋆ Th ⋆ Sc) Cnh,
      sep_assoc (C ⋆ B ⋆ Cn2) (ST ⋆ Th ⋆ Sc ⋆ Cnh) Gf, sep_comm (ST ⋆ Th ⋆ Sc ⋆ Cnh) Gf,
      ← sep_assoc (C ⋆ B ⋆ Cn2) Gf (ST ⋆ Th ⋆ Sc ⋆ Cnh)]
    let H := C ⋆ B ⋆ Cn2 ⋆ Gf
    let T := ST ⋆ Th ⋆ Sc ⋆ Cnh
    change (H ⋆ T ⋆ R0 ⋆ W2n ⋆ Bp ⋆ (BtPre ⋆ BtPost) ⋆ Rt) =
      ((H ⋆ BtPost) ⋆ (T ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre ⋆ Rt))
    rw [sep_assoc H T R0, sep_assoc H (T ⋆ R0) W2n, sep_assoc H (T ⋆ R0 ⋆ W2n) Bp,
      ← sep_assoc (H ⋆ (T ⋆ R0 ⋆ W2n ⋆ Bp)) BtPre BtPost,
      sep_assoc H (T ⋆ R0 ⋆ W2n ⋆ Bp) BtPre,
      sep_assoc H (T ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre) BtPost,
      sep_comm (T ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre) BtPost,
      ← sep_assoc H BtPost (T ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre),
      sep_assoc (H ⋆ BtPost) (T ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre) Rt]
  -- 3. Combine (PA ⋆ PT) ⋆ (SA ⋆ ST) ⋆ R = (PA ⋆ SA) ⋆ (PT ⋆ ST ⋆ R)
  rw [hProb, hSt]
  let PA := P0 ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI
  let PT := X ⋆ Y ⋆ G
  let SA := C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B ⋆ Cn2 ⋆ Gf ⋆ BtPost
  let ST' := ST ⋆ Th ⋆ Sc ⋆ Cnh ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre ⋆ Rt
  have hComb : ((PA ⋆ PT) ⋆ (SA ⋆ ST') ⋆ R) = ((PA ⋆ SA) ⋆ (PT ⋆ ST' ⋆ R)) := by
    rw [← sep_assoc (PA ⋆ PT) SA ST', sep_assoc PA PT SA, sep_comm PT SA,
      ← sep_assoc PA SA PT, sep_assoc (PA ⋆ SA) PT ST', sep_assoc (PA ⋆ SA) (PT ⋆ ST') R]
  have hL : (PA ⋆ SA) =
      (P0 ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B ⋆ Cn2 ⋆ Gf ⋆ BtPost) := by
    simp only [PA, SA, sep_assoc]
  have hR : (PT ⋆ ST' ⋆ R) = (X ⋆ Y ⋆ G ⋆ ST ⋆ Th ⋆ Sc ⋆ Cnh ⋆ R0 ⋆ W2n ⋆ Bp ⋆ BtPre ⋆ Rt ⋆ R) := by
    simp only [PT, ST', sep_assoc]
  rw [hComb, hL, hR]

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
  rw [array64_split_at st.pBetaTmp betaTmpWs g0.toNat (hbtL.symm ▸ hg0)] at hm
  rw [betaTmp_addr_eq st.pBetaTmp g0 hg0 hpM]
  unfold OpaqueFrame SglGradTail
  exact sep_grad_perm ▸ hm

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
  exact sep_grad_perm.symm ▸ hm

private theorem sep_pull_r_vsolv {PM S B Th Sc Cn2 Cnh Gf R0 W2n Bp Bt Rt R : Mem 64 → Prop} :
    (PM ⋆ (S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ R0 ⋆ W2n ⋆ Bp ⋆ Bt ⋆ Rt) ⋆ R) =
      (R0 ⋆ (PM ⋆ S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ W2n ⋆ Bp ⋆ Bt ⋆ Rt ⋆ R)) := by
  let A := S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf
  let Z := W2n ⋆ Bp ⋆ Bt ⋆ Rt
  have h1 : (S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ R0 ⋆ W2n ⋆ Bp ⋆ Bt ⋆ Rt) = (A ⋆ R0 ⋆ Z) := by
    simp only [A, Z, sep_assoc]
  have h2 : (PM ⋆ S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ W2n ⋆ Bp ⋆ Bt ⋆ Rt ⋆ R) =
      (PM ⋆ A ⋆ Z ⋆ R) := by
    simp only [A, Z, sep_assoc]
  rw [h1, h2, ← sep_assoc PM (A ⋆ R0) Z, ← sep_assoc PM A R0, sep_comm (PM ⋆ A) R0,
    sep_assoc R0 (PM ⋆ A) Z, sep_assoc R0 (PM ⋆ A ⋆ Z) R]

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
  have hfit := col_fit' hVal hj
  have hdropGe : P.n ≤ pb.xWs.length - j.toNat * P.n := Nat.le_sub_of_add_le' hfit
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R, hm, ?_, ?_, ?_, ?_, fun r hAcc _ => ?_⟩
  · intro mR hmR
    refine ⟨probMem_col_slice' (by unfold SglMem at hmR; rwa [sep_assoc] at hmR) hVal hj, ?_⟩
    unfold SglMem VsolvStateMem at hmR
    exact ⟨_, sep_pull_r_vsolv ▸ hmR⟩
  · rw [List.length_take, List.length_drop, Nat.min_eq_left hdropGe, hPn]
  · exact hrL.trans hPn.symm
  · exact hPn ▸ Nat.lt_of_le_of_lt hnM (by decide)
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

private theorem sep_axpy_perm {P0 Xcol Xpre Xpost Ptail S B Th Sc Cn2 Cnh Gf R0 W2n Bp Bt Rt R :
    Mem 64 → Prop} :
    ((P0 ⋆ (Xcol ⋆ (Xpre ⋆ Xpost)) ⋆ Ptail) ⋆
      (S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆ R0 ⋆ W2n ⋆ Bp ⋆ Bt ⋆ Rt) ⋆ R) =
      (R0 ⋆ Xcol ⋆
        (P0 ⋆ Xpre ⋆ Xpost ⋆ Ptail ⋆ S ⋆ B ⋆ Th ⋆ Sc ⋆ Cn2 ⋆ Cnh ⋆ Gf ⋆
          W2n ⋆ Bp ⋆ Bt ⋆ Rt ⋆ R)) := by
  have h1 : (P0 ⋆ (Xcol ⋆ (Xpre ⋆ Xpost)) ⋆ Ptail) = (Xcol ⋆ (P0 ⋆ Xpre ⋆ Xpost ⋆ Ptail)) := by
    rw [← sep_assoc P0 Xcol (Xpre ⋆ Xpost), sep_comm P0 Xcol, sep_assoc Xcol P0 (Xpre ⋆ Xpost),
      ← sep_assoc P0 Xpre Xpost, sep_assoc Xcol (P0 ⋆ Xpre ⋆ Xpost) Ptail]
  rw [h1, sep_pull_r_vsolv]
  simp only [sep_assoc]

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
  have hfit := col_fit' hVal hj
  have hdropGe : P.n ≤ pb.xWs.length - j.toNat * P.n := Nat.le_sub_of_add_le' hfit
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Ptail : Mem 64 → Prop :=
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws)
  let Rrest : Mem 64 → Prop :=
    BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆ Ptail ⋆
    BwenVsolvStateMem stPtr st ⋆
    array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hPfold : ∀ rW : List (BitVec 64),
      SglMem probPtr stPtr ps pb st sb betaWs rW betaTmpWs R =
      (array64 st.pR rW ⋆
        array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) := by
    intro rW
    rw [col_addr_eq' hVal hj]
    unfold SglMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    have hPtailEq : (BwenProbMem probPtr ps ⋆
        (array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
            ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
          (array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
            array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
              (pb.xWs.drop (j.toNat * P.n + P.n)))) ⋆
        array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws)) =
        (BwenProbMem probPtr ps ⋆
          (array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
              ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
            (array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
              array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
                (pb.xWs.drop (j.toNat * P.n + P.n)))) ⋆ Ptail) := by
      simp only [Ptail, sep_assoc]
    rw [hPtailEq]; exact sep_axpy_perm
  have hmAx := (hPfold rWs) ▸ hm
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    hrL.trans hPn.symm, by rw [List.length_take, List.length_drop, Nat.min_eq_left hdropGe, hPn],
    hPn ▸ Nat.lt_of_le_of_lt hnM (by decide), fun rWs' m' hrL' hm' hfma => ?_⟩
  refine hk rWs' m' (hrL'.trans hPn) ((hPfold rWs').symm ▸ hm') fun i hsF hrF => ?_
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

private theorem wp_ld_hdr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {F : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ F) m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) hm, hk⟩

private theorem sep_ext5_0 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m := by
  simp only [sep_assoc] at h; exact h

private theorem sep_ext5_1 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_ext5_3 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (D ⋆ ((A ⋆ B ⋆ C) ⋆ E)) m := by
  rw [sep_comm (A ⋆ B ⋆ C) D, sep_assoc] at h; exact h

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
    fsteps_straight
    refine wp_ld_hdr 2 ps.nGroups hH rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
    fsteps_straight
    exact hJ (0#64, ()) ((valid_grp_all hVal hg).1 hng0).1
  · obtain ⟨_, h1, _, _, _, _, hEq, _, _, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := sgl_view_grp_pos hm hng0
    fsteps_straight
    refine wp_ld_hdr 2 ps.nGroups (sep_ext5_0 hmP) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
    fsteps_straight
    refine wp_ld_hdr 10 ps.pGroupPtr (sep_ext5_0 hmP) rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_load (addr := ps.pGroupPtr + BitVec.ofNat 64 (4 * g.toNat))
      (bv64_addr_idx4 ps.pGroupPtr g) (loadVal_array (t := i32) (by decide) h1 (sep_ext5_1 hmP)) ?_
    fsteps_straight
    refine hJ _ ?_
    dsimp only; rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 h1 rfl]; exact hEq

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
    fsteps_straight
    refine wp_ld_hdr 2 ps.nGroups hH rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
    fsteps_straight
    refine wp_ld_hdr 1 ps.p hH rfl (by decide) rfl ?_
    fsteps_straight
    exact hJ (ps.p, ()) ((valid_grp_all hVal hg).1 hng0).2.1
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq, _, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := sgl_view_grp_pos hm hng0
    fsteps_straight
    refine wp_ld_hdr 2 ps.nGroups (sep_ext5_0 hmP) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
    fsteps_straight
    refine wp_ld_hdr 10 ps.pGroupPtr (sep_ext5_0 hmP) rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_load (addr := ps.pGroupPtr + BitVec.ofNat 64 (4 * (g.toNat + 1)))
      ((bv64_addr_idx4 ps.pGroupPtr (g + 1#64)).trans (by rw [hadd]))
      (loadVal_array (t := i32) (by decide) h2 (sep_ext5_1 hmP)) ?_
    fsteps_straight
    refine hJ _ ?_
    dsimp only; rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 h2 rfl]; exact hEq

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
    fsteps_straight
    refine wp_ld_hdr 2 ps.nGroups hH rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
    fsteps_straight
    exact hJ (0#64, ()) ⟨f64IsFinite_zero,
      by change f64ValRat 0#64 = _; rw [f64ValRat_zero, h0.2.2.2],
      fun h => absurd (h0.2.2.2 ▸ h) (by decide)⟩
  · obtain ⟨_, _, _, _, h4, _, _, _, _, hgwF, hgwV⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := sgl_view_grp_pos hm hng0
    fsteps_straight
    refine wp_ld_hdr 2 ps.nGroups (sep_ext5_0 hmP) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
    fsteps_straight
    refine wp_ld_hdr 12 ps.pGroupW (sep_ext5_0 hmP) rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_load (addr := ps.pGroupW + BitVec.ofNat 64 (8 * g.toNat))
      (bv64_addr_idx ps.pGroupW g) (loadVal_array64 h4 (sep_ext5_3 hmP)) ?_
    fsteps_straight
    refine hJ _ ?_
    rw [getElem_eq_getD pb.gWws 0#64 h4 rfl]
    exact ⟨hgwF, hgwV, fun _ => rfl⟩

public theorem not_iv_is_nan_of_fin {x : BitVec 64} (hf : f64IsFinite x = true) :
    ¬((9218868437227405312 : Nat) < x.toNat % 2 ^ 63) := by
  intro hlt
  have hltBV : ivExpMask < (x &&& ivAbsMask) := by
    rw [BitVec.lt_def]; unfold ivAbsMask; rw [f64AbsBits_toNat]; exact hlt
  have hnan := (f64IsNaN_iff x).mpr hltBV
  have hnot := isFloatNaN_of_f64IsFinite_true hf
  rw [hnot] at hnan; cases hnan

private theorem not_iv_is_nan_u {x : BitVec 64}
    (h : ¬((9218868437227405312 : Nat) < x.toNat % 2 ^ 63))
    (hB : decide (9218868437227405312 < (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat) = true) : False := by
  have h1 := decide_eq_true_iff.mp hB
  have h2 : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := f64AbsBits_toNat x
  exact h (h2 ▸ h1)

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
        (fcmpLeaf_gt_zero_iff hf).mpr (hv.symm ▸ Rat.not_le.mp hle)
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
        (fcmpLeaf_eq_rat_lt hf f64IsFinite_zero).mpr
          (by rw [hv, f64ValRat_zero]; exact Rat.not_le.mp hle)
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
      split
      · split
        · rename_i hlt; exact absurd hlt (Rat.not_lt.mpr hle)
        · rfl
      · rfl

public theorem f64IsFinite_iff_le_expMask (w : BitVec 64) :
    f64IsFinite w = true ↔ (w &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
  f64IsFinite_iff_expMask w

c0_subexpr! sglProxEntrySub from bwen_vsolv_update_group_elitist_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_jnz, jnzT, to_group, body 0, to_call "bwen_vsolv_dot", callSkip 1,
   to_group, entry]

/-- Reusable direct `O(1)` discharge of inlined `bwen_vsolv_scalar_prox_step` under
`ProxInputsOptGoodOrInf` (covers BOTH finite `aJ > 0` AND `+∞` overflow `aJ = 0x7FF0...0`!). -/
public theorem sgl_prox_entry_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aJ cJ lpJ lnJ loJ hiJ : BitVec 64} {Jprox : Cont [f64]} {m1 : Mem 64}
    (hJprox : ∀ xs,
      (ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
        xs.1 = vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ) →
      Jprox xs m1) :
    wp Γ Q X (sglProxEntrySub aJ cJ lpJ lnJ loJ hiJ (Jprox, ())) m1 := by
  dsimp only [sglProxEntrySub]
  fsteps_straight
  refine wp_jnz_split (fun haGt0 => ?_) (fun haGtFalse => ?_)
  · dsimp only [Arg.val] at haGt0
    change fcmpLeaf .gt .d aJ 0#64 = true at haGt0
    fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun (xUnc, ()) =>
        ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
          f64IsFinite xUnc = true ∧
          xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
                  else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                    f64Div (f64Add cJ lnJ) aJ
                  else 0#64))
      (fun Jx hJx => ?_) (fun _ (xUnc, ()) hxUnc => ?_)
    · fsteps_straight
      refine wp_jnz_split (fun hgt => ?_) (fun hgtF => ?_)
      · dsimp only [Arg.val] at hgt
        refine head_wp_fsub_d rfl rfl fun numSub hnumSub => ?_
        refine head_wp_fdiv_d rfl rfl fun qPos hqPos => ?_
        fsteps_straight
        refine hJx (qPos, ()) fun hGood => ?_
        dsimp only [Arg.val] at hnumSub hqPos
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
      · dsimp only [Arg.val] at hgtF
        fsteps_straight
        refine wp_join_same_eb (ts := [f64])
          (fun (xUnc2, ()) =>
            ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
              f64IsFinite xUnc2 = true ∧
              xUnc2 = (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                         f64Div (f64Add cJ lnJ) aJ
                       else 0#64))
          (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) hx2 => ?_)
        · fsteps_straight
          refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
          · dsimp only [Arg.val] at hlt
            change fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true at hlt
            refine head_wp_fadd_d rfl rfl fun numAdd hnumAdd => ?_
            refine head_wp_fdiv_d rfl rfl fun qNeg hqNeg => ?_
            fsteps_straight
            refine hJx2 (qNeg, ()) fun hGood => ?_
            dsimp only [Arg.val] at hnumAdd hqNeg
            rcases hGood with ⟨hcF, _, _, _, hlnF, _, _, _, hBrN⟩ |
              ⟨rfl, hcF, _, hlnF, _, _, _, hBrN⟩
            · have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
                rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
              have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                have h := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt
                rwa [ivSignMask, f64ValRat_neg] at h
              have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
              have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
              rw [hnumEq] at hqNeg
              have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
              rw [hqEq]; simp only [hlt, ↓reduceIte]; exact ⟨hqF, trivial⟩
            · have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
                rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
              have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                have h := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt
                rwa [ivSignMask, f64ValRat_neg] at h
              have ⟨haddNN, haddF⟩ := hBrN hltR
              have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
              rw [hnumEq] at hqNeg
              have ⟨hdivNN, hqF, _⟩ := f64Div_posInf_zero haddF
              have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
              rw [hqEq]; simp only [hlt, ↓reduceIte]; exact ⟨hqF, trivial⟩
          · dsimp only [Arg.val] at hltF
            change fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false at hltF
            fsteps_straight
            refine hJx2 (0#64, ()) fun _ => ?_
            simp only [hltF, Bool.false_eq_true, ↓reduceIte]
            exact ⟨f64IsFinite_zero, trivial⟩
        · fsteps_straight
          refine hJx (xUnc2, ()) fun hGood => ?_
          simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
          exact hx2 hGood
    · fsteps_straight
      refine wp_join_same_eb (ts := [f64])
        (fun (cl, ()) =>
          ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ →
            cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
                  else if fcmpLeaf .gt .d xUnc hiJ then hiJ
                  else xUnc))
        (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
      · refine wp_join0_same_eb (¬ProxInputsOptGoodOrInf cJ aJ lpJ lnJ loJ hiJ)
          (fun Jnan hJnan => ?_) (fun _ hNotGood => ?_)
        · fsteps_straight
          refine wp_jnz_split
            (fun h => by fsteps_straight; exact hJnan fun hG =>
              not_iv_is_nan_u (not_iv_is_nan_of_fin (hxUnc hG).1) h) (fun _ => ?_)
          fsteps_straight
          refine wp_jnz_split (fun h => by
            fsteps_straight; exact hJnan fun hG => by
              rcases hG with h1 | h2
              · exact not_iv_is_nan_u h1.2.2.2.2.2.1 h
              · exact not_iv_is_nan_u h2.2.2.2.2.1 h) (fun _ => ?_)
          fsteps_straight
          refine wp_jnz_split (fun h => by
            fsteps_straight; exact hJnan fun hG => by
              rcases hG with h1 | h2
              · exact not_iv_is_nan_u h1.2.2.2.2.2.2.1 h
              · exact not_iv_is_nan_u h2.2.2.2.2.2.1 h) (fun _ => ?_)
          fsteps_straight
          refine wp_jnz_split (fun hlt => by
            dsimp only [Arg.val] at hlt
            fsteps_straight; exact hJcl (loJ, ()) fun _ => by simp only [hlt, ↓reduceIte])
            (fun hltF => ?_)
          dsimp only [Arg.val] at hltF
          fsteps_straight
          refine wp_jnz_split (fun hgt => by
            dsimp only [Arg.val] at hgt
            fsteps_straight
            exact hJcl (hiJ, ()) fun _ => by simp only [hltF, hgt, Bool.false_eq_true, ↓reduceIte])
            (fun hgtF => by
              dsimp only [Arg.val] at hgtF
              fsteps_straight
              exact hJcl (xUnc, ()) fun _ => by
                simp only [hltF, hgtF, Bool.false_eq_true, ↓reduceIte])
        · fsteps_straight
          exact hJcl _ fun hGood => absurd hGood hNotGood
      · fsteps_straight
        refine hJprox (cl, ()) fun hGood => ?_
        unfold vsolvScalarProxStep
        simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hcl hGood, (hxUnc hGood).2]
  · dsimp only [Arg.val] at haGtFalse
    change fcmpLeaf .gt .d aJ 0#64 = false at haGtFalse
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun _ => True)
      (fun Jcl0 hJcl0 => ?_) (fun _ (cl0, ()) _ => ?_)
    · refine wp_join0_same_eb True (fun Jnan0 hJnan0 => ?_)
        (fun _ _ => by fsteps_straight; exact hJcl0 _ trivial)
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJnan0 trivial) (fun _ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJnan0 trivial) (fun _ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJnan0 trivial) (fun _ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJcl0 _ trivial) (fun _ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJcl0 _ trivial)
        (fun _ => by fsteps_straight; exact hJcl0 _ trivial)
    · fsteps_straight
      refine hJprox (cl0, ()) fun hGood => ?_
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
      | zero =>
        intro _; rw [ratPow_zero]
        have h0 : (3 / 2 : Rat) * ((0 : Nat) : Rat) * u64 = 0 := by
          rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul]
        rw [h0, Rat.add_zero]; exact Rat.le_refl
      | succ m ih =>
        intro hm
        have hle := ih (Nat.le_of_succ_le hm)
        rw [ratPow_succ]
        have hmul := r_ml hle r_1pu_nn
        have hm20 : (m : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z (m := m) (Nat.le_of_succ_le_succ hm)
        have hmu : (m : Rat) * u64 ≤ 1 / 4 := by
          have h1 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := m)) r_u_nn
            hm20 u64_le_pow2Z_z (c := -33) (by decide)
          have h2 := pow2Z_le_of_le (show (-33 : Int) ≤ -(2 : Nat) by decide)
          rw [pow2Z_neg_nat_eq 2 (by decide)] at h2
          exact r_tr h1 h2
        have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
          rw [Rat.natCast_add]; rfl
        have hu1 : (1 + u64) * (1 + (3 / 2) * (m : Rat) * u64) =
            1 + ((3 / 2) * (m : Rat) + 1) * u64 + (3 / 2) * ((m : Rat) * u64) * u64 := by
          rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.one_mul,
            ← Rat.add_assoc, ← Rat.add_assoc]
          congr 1
          rw [Rat.mul_comm u64 ((3 / 2) * (m : Rat) * u64), Rat.mul_assoc (3 / 2 : Rat)]
        have h32 : (3 / 2) * ((m : Rat) * u64) * u64 ≤ (1 / 2) * u64 := by
          have h1 := r_ml hmu (r_qnn 3 2 rfl)
          rw [r_qmul_q 3 2 1 4 3 8 rfl] at h1
          exact r_mr (r_tr h1 (r_qle 3 8 1 2 rfl)) r_u_nn
        have hrhs : 1 + ((3 / 2) * (m : Rat) + 1) * u64 + (1 / 2) * u64 =
            1 + (3 / 2) * ((m : Rat) + 1) * u64 := by
          rw [Rat.add_assoc, ← Rat.add_mul, Rat.mul_add, Rat.mul_one,
            Rat.add_assoc ((3 / 2) * (m : Rat)), r_nadd_q 1 1 2 3 rfl]
        rw [hcast]
        exact r_tr hmul (hu1 ▸ hrhs ▸ r_al h32)
    have h1 := haux (k + 1) (Nat.add_le_add_right hk 1)
    have hk20 : ((k + 1 : Nat) : Rat) ≤ pow2Z 21 := by
      have h20 : (k : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hk
      have h1_20 : (1 : Rat) ≤ pow2Z 20 := r_tr (by decide : (1 : Rat) ≤ pow2Z 0)
        (pow2Z_le_of_le (by decide))
      have h21 : 2 * pow2Z 20 = pow2Z 21 := by rw [← pow2Z_add_one]; rfl
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [hcast, ← h21, r_two_mul]; exact r_add_le h20 h1_20
    have h2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k + 1)) r_u_nn
      hk20 u64_le_pow2Z_z (c := -32) (by decide)
    have h3 : pow2Z (-32) ≤ 1 / 4 := by
      have h := pow2Z_le_of_le (show (-32 : Int) ≤ -(2 : Nat) by decide)
      rwa [pow2Z_neg_nat_eq 2 (by decide)] at h
    have h4 : (3 / 2 : Rat) * (((k + 1 : Nat) : Rat) * u64) ≤ 1 := by
      have h := r_ml (r_tr h2 h3) (r_qnn 3 2 rfl)
      rw [r_qmul_q 3 2 1 4 3 8 rfl] at h
      exact r_tr h (r_qle_n 3 8 1 rfl)
    rw [Rat.mul_assoc (3 / 2 : Rat)] at h1
    exact r_tr h1 (r_tr (r_al h4) (by rw [r_nadd 1 1 2 rfl]; exact Rat.le_refl))
  have hk20 := dim_le_pow2Z20_z hk
  have hS940 : S ≤ pow2Z 940 := by
    have hm := r_mr hk20 (Rat.le_of_lt (pow2Z_pos 920))
    rw [← pow2Z_add] at hm; exact r_tr hSbd hm
  have h1 := r_mr hpowLe2 hSnn
  have h2 := r_ml hS940 (r_nle 0 2 rfl)
  have h2_941 : 2 * pow2Z 940 = pow2Z 941 := by rw [← pow2Z_add_one]; rfl
  have hke : (k : Rat) * (2 * eta64) ≤ pow2Z 941 := by
    have ha := pow2Z_mul_le_z (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt eta64_pos)
      hk20 eta64_le_pow2Z_z (c := -1055) (by decide)
    have hb := pow2Z_le_of_le (show (-1055 : Int) ≤ 940 by decide)
    have heq : (k : Rat) * (2 * eta64) = 2 * ((k : Rat) * eta64) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (k : Rat) 2, Rat.mul_assoc]
    rw [heq, ← h2_941]; exact r_ml (r_tr ha hb) (r_nle 0 2 rfl)
  have h942 : 2 * pow2Z 941 = pow2Z 942 := by rw [← pow2Z_add_one]; rfl
  have h942_1020 := pow2Z_le_of_le (show (942 : Int) ≤ 1020 by decide)
  have hsum : ratPow (1 + u64) (k + 1) * S + (k : Rat) * (2 * eta64) ≤ pow2Z 941 + pow2Z 941 :=
    r_add_le (r_tr h1 (h2_941 ▸ h2)) hke
  rw [← r_two_mul, h942] at hsum
  exact r_tr hHi (r_tr hsum h942_1020)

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
    · exact absurd hhiLt (Rat.not_lt.mpr hge)
    · exact ht
  rcases hTiny with ⟨_, hW⟩
  cases b <;> dsimp only [loT', hiT']
  · refine ⟨hloF, htmF, hloNN, Rat.le_of_lt hloLt, r_tr (Rat.le_of_lt htmLt) hhiThi,
      Or.inr ⟨r_le_lt (Rat.le_of_lt htmLt) hhiLt, ?_⟩⟩
    rcases hW with ⟨ht, hle⟩ | ⟨tmHit, h1, h2, h3, hle, h4, h5⟩
    · exact Or.inl ⟨ht, r_tr (Rat.le_of_lt htmLt) hle⟩
    · exact Or.inr ⟨tmHit, h1, h2, h3, r_tr (Rat.le_of_lt htmLt) hle, h4, h5⟩
  · refine ⟨htmF, hhiF, r_tr hloNN (Rat.le_of_lt hloLt), Rat.le_of_lt htmLt, hhiThi,
      Or.inr ⟨hhiLt, hW⟩⟩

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
        simp only [hg0j, Nat.lt_succ_self, Nat.lt_irrefl, and_self, and_false, ↓reduceIte,
          Rat.zero_add]
      · have hne : c.val ≠ j := fun h => he (Fin.ext h)
        by_cases hr : g0 ≤ c.val ∧ c.val < j
        · have hr' : g0 ≤ c.val ∧ c.val < j + 1 := ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩
          simp only [hr, hr', he, ↓reduceIte, Rat.add_zero]
        · have hr' : ¬(g0 ≤ c.val ∧ c.val < j + 1) := fun h =>
            hr ⟨h.1, lt_of_lt_succ_ne h.2 hne⟩
          simp only [hr, hr', he, ↓reduceIte, Rat.add_zero]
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
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (r_tr hhiThi htHi480)
  rcases hmid with ⟨_, _, _, htmF, _, _, htm400⟩
  rw [← htmEq] at htmF htm400
  have htmLo : pow2Z (-400) ≤ f64ValRat tmW := htm400 hhiGe
  have htmHi : f64ValRat tmW ≤ pow2Z 480 :=
    r_tr (Rat.le_of_lt htmLt) (r_tr hhiThi htHi480)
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
  have hkLt : jF.val - P.g0 gF < bwenMaxDim :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le jF.isLt P.hp.2)
  have hss := sgl_sumSq_step_pure hkLt hx2F hx2NN hxjF hxj460 hSnn hSbd hLo hHi
  rcases hss with ⟨hsqNN, _, _, hx2'NN, hx2'F, hx2'NN', hS'nn, hS'bd, hLo', hHi'⟩
  have hsqEq := floatResultRel_eq_pack_of_res_not_nan hsqRel hsqNN
  rw [hsqEq] at hx2Rel
  have hx2'Eq := floatResultRel_eq_pack_of_res_not_nan hx2Rel hx2'NN
  have hkEq : jF.val + 1 - P.g0 gF = (jF.val - P.g0 gF) + 1 := Nat.sub_add_comm hj0
  have hSeq := rangeSum_step_succ (fun c : Fin P.p =>
    ratSq (f64ValRat (sglXFlWord pb lg gwW tmW betaWs gradWs c.val))) hj0 jF.isLt
  rw [hx2'Eq, hkEq, hSeq]
  refine ⟨hx2'F, hx2'NN', hS'nn, hS'bd, hLo', hHi', fun c hc0 hc1 => ?_⟩
  by_cases hcj : c = jF
  · subst hcj; exact hxjErrB
  · have hlt : c.val < jF.val := lt_of_lt_succ_ne hc1 (fun h => hcj (Fin.ext h))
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
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (r_tr hhiThi htHi480)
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
      have h := (fcmpLeaf_eq_rat_le htmF hloF).mpr (Rat.not_lt.mp hlt)
      rw [h] at hnotLe; cases hnotLe
  have htmLt : f64ValRat tmW < f64ValRat hiT := by
    by_cases hlt : f64ValRat tmW < f64ValRat hiT
    · exact hlt
    · exfalso
      have h := (fcmpLeaf_eq_rat_ge htmF hhiF).mpr (Rat.not_lt.mp hlt)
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
    exact sgl_bisect_step_tiny_pure Reg gF pb hI' (Rat.not_le.mp hhiGe) htmF hloLt htmLt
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

private def GradFlat (probPtr stPtr g0 : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs betaTmpWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
  cell64 (stPtr + 112#64) st.pGrpFrob ⋆ cell64 (stPtr + 120#64) st.pR ⋆
  cell64 (stPtr + 144#64) st.pBetaTmp ⋆
  array64 st.pBeta betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
  array64 st.pGrpFrob sb.gfrobWs ⋆
  array64 (st.pBetaTmp + g0 * 8#64) (betaTmpWs.drop g0.toNat) ⋆
  OpaqueFrame (SglGradTail stPtr ps pb st sb rWs (betaTmpWs.take g0.toNat) R)

private theorem sep_pull_l1 {A B T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ T) m) : (B ⋆ (A ⋆ T)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h

private theorem sep_pull_l2 {A B C T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ T) m) : (B ⋆ (A ⋆ (C ⋆ T))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l3 {A B C D T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ T) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ T)))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l4 {A B C D E T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ T) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ T))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l5 {A B C D E F T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ T) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ T)))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l9 {A B C1 C2 C3 C4 C5 C6 C7 C8 T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ T) m) :
    (B ⋆ (A ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (C8 ⋆ T)))))))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l10 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ T) m) :
    (B ⋆ (A ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (C8 ⋆ (C9 ⋆ T))))))))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l11 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ T) m) :
    (B ⋆ (A ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (C8 ⋆ (C9 ⋆ (C10 ⋆ T)))))))))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l12 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 T : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ T) m) :
    (B ⋆ (A ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (C8 ⋆ (C9 ⋆ (C10 ⋆ (C11 ⋆ T)))))))))))))
      m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l13 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 T : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12 ⋆ T) m) :
    (B ⋆ (A ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (C8 ⋆ (C9 ⋆ (C10 ⋆ (C11 ⋆
      (C12 ⋆ T)))))))))))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_pull_l14 {A B C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 C13 T : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ C9 ⋆ C10 ⋆ C11 ⋆ C12 ⋆ C13 ⋆ T) m) :
    (B ⋆ (A ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (C8 ⋆ (C9 ⋆ (C10 ⋆ (C11 ⋆ (C12 ⋆
      (C13 ⋆ T))))))))))))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem wp_gf_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold GradFlat at hf; simp only [sep_assoc] at hf
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) hf, hk⟩

private theorem wp_gf_ld_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = stPtr + 72#64) (hk : wp Γ Q X (k st.pBeta) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨st.pBeta, ha ▸ loadVal_cell (t := i64) (by decide) (sep_pull_l9 hf), hk⟩

private theorem wp_gf_ld_st_betaTmp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = stPtr + 144#64) (hk : wp Γ Q X (k st.pBetaTmp) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨st.pBetaTmp, ha ▸ loadVal_cell (t := i64) (by decide) (sep_pull_l5 hf), hk⟩

private theorem wp_gf_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pBeta j)) ▸ loadVal_array64 hj (sep_pull_l4 hf), hk⟩

private theorem wp_gf_ld_grad {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBetaTmp + g0 * 8#64 + idx * 8#64)
    (hi : idx.toNat < (betaTmpWs.drop g0.toNat).length)
    (hk : wp Γ Q X (k ((betaTmpWs.drop g0.toNat)[idx.toNat]'hi)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨(betaTmpWs.drop g0.toNat)[idx.toNat]'hi,
    (ha.trans (bv64_addr_idx (st.pBetaTmp + g0 * 8#64) idx)) ▸
      loadVal_array64 hi (sep_pull_l1 hf), hk⟩

private theorem wp_gf_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pRho j)) ▸ loadVal_array64 hj (sep_pull_l12 hf), hk⟩

private theorem wp_gf_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamPos j)) ▸ loadVal_array64 hj (sep_pull_l14 hf), hk⟩

private theorem wp_gf_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamNeg j)) ▸ loadVal_array64 hj (sep_pull_l13 hf), hk⟩

private theorem wp_gf_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (sep_pull_l11 hf), hk⟩

private theorem wp_gf_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr g0 : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GradFlat probPtr stPtr g0 ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (sep_pull_l10 hf), hk⟩

private c0_subexpr_slice! bisectPreSlice from bwen_vsolv_sgl_bisect_t_body at []
  cut [k at [to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0,
    to_group]]

private c0_subexpr_slice! bisectOuterSlice from bwen_vsolv_sgl_bisect_t_body at
  [to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group]
  cut [k at [entry, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT,
    to_group]]

private c0_subexpr_slice! bisectInnerSlice from bwen_vsolv_sgl_bisect_t_body at
  [to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group,
   entry, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group]
  cut [k at [body 0, to_jnz, jnzT, to_group]]

private c0_subexpr_slice! bisectInnerProxSub from bwen_vsolv_sgl_bisect_t_body at
  [to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group,
   entry, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group,
   body 0, to_jnz, jnzT, to_group]
  cut []

private theorem bisect_decomp (probPtr stPtr g : Val i64) (lg tHi : Val f64) :
    bwen_vsolv_sgl_bisect_t_body Val Cont (probPtr, stPtr, g, lg, tHi, ()) =
      bisectPreSlice probPtr stPtr g tHi fun g0 g1 gw gradNeg =>
        bisectOuterSlice tHi fun L loT hiT bi tmW =>
          bisectInnerSlice probPtr stPtr lg g0 g1 gw gradNeg L loT hiT bi tmW
            bisectInnerProxSub := rfl

private theorem bisect_inner_prox_wp {Γ : Env} {Q : Post [f64]} {X : XPost} {m : Mem 64}
    {J2 : Cont [f64, i64]} {x2 j zj aJ lpJ lnJ loJ hiJ : BitVec 64}
    (hCont : ∀ (xjV sqW x2' : BitVec 64),
      (ProxInputsOptGoodOrInf zj aJ lpJ lnJ loJ hiJ →
        xjV = vsolvScalarProxStep zj aJ lpJ lnJ loJ hiJ) →
      floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d xjV)
        (unpackFloat .d xjV)) sqW →
      floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d x2)
        (unpackFloat .d sqW)) x2' →
      J2 (x2', j + 1#64, ()) m) :
    wp Γ Q X (bisectInnerProxSub (J2, ()) x2 j zj aJ lpJ lnJ loJ hiJ) m := by
  dsimp only [bisectInnerProxSub]
  refine wp_join_same_eb (ts := [f64])
    (fun (xjV, ()) =>
      ProxInputsOptGoodOrInf zj aJ lpJ lnJ loJ hiJ →
        xjV = vsolvScalarProxStep zj aJ lpJ lnJ loJ hiJ)
    (fun Jprox hJprox => sgl_prox_entry_wp hJprox)
    (fun _ (xjV, ()) hProx => ?_)
  fsteps_straight
  rename_i sqW hsqRel hx2Rel
  revert r hx2Rel; intro x2' hx2Rel
  exact hCont xjV sqW x2' hProx hsqRel hx2Rel

private theorem bisect_inner_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 : BitVec 64} {lg gw tHi loT hiT tmW : BitVec 64} {bi : BitVec 32}
    {L : Cont [f64, f64, i32]} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {gF : Fin P.effNg} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {mlL : Mem 64}
    {k : Tup Cont [[f64, i64]] → Val f64 → Val i64 → Val f64 → Val f64 → Val f64 → Val f64 →
      Val f64 → Val f64 → Expr Val Cont [f64]}
    (hVal : ValidatedProb ps pb P)
    (hbL : sb.betaWs.length = P.p) (hbtL : sb.betaTmpWs.length = P.p)
    (hg0 : g0.toNat = P.g0 gF) (hg1 : g1.toNat = P.g1 gF)
    (hg01 : g0.toNat < g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hgwEq : 0 < P.gWeight gF → gw = pb.gWws.getD gF.val 0#64)
    (hbiLt : bi.toNat < 52)
    (hG0 : GradFlat probPtr stPtr g0 ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mlL)
    (hInvL : BisectOuterInv P gF pb lg tHi sb.betaWs sb.betaTmpWs loT hiT bi.toNat)
    {sumW : BitVec 64}
    (hsumRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
      (unpackFloat .d hiT)) sumW)
    (htmRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d sumW)) tmW)
    (hnotLe : fcmpLeaf .le .d tmW loT = false) (hnotGe : fcmpLeaf .ge .d tmW hiT = false)
    (ihL : ∀ (loT' hiT' : BitVec 64) (bi' : BitVec 32),
      52 - bi'.toNat < 52 - bi.toNat → bi'.toNat ≤ 52 →
      BisectOuterInv P gF pb lg tHi sb.betaWs sb.betaTmpWs loT' hiT' bi'.toNat →
      L (loT', hiT', bi', ()) mlL)
    (hk : ∀ (J2 : Cont [f64, i64]) (x2 j zj aJ lpJ lnJ loJ hiJ : BitVec 64),
      (∀ (xjV sqW x2' : BitVec 64),
        (ProxInputsOptGoodOrInf zj aJ lpJ lnJ loJ hiJ →
          xjV = vsolvScalarProxStep zj aJ lpJ lnJ loJ hiJ) →
        floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d xjV)
          (unpackFloat .d xjV)) sqW →
        floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d x2)
          (unpackFloat .d sqW)) x2' →
        J2 (x2', j + 1#64, ()) mlL) →
      wp Γ Q X (k (J2, ()) x2 j zj aJ lpJ lnJ loJ hiJ) mlL) :
    wp Γ Q X
      (bisectInnerSlice probPtr stPtr lg g0 g1 gw (st.pBetaTmp + g0 * 8#64)
        (L, ()) loT hiT bi tmW k) mlL := by
  dsimp only [bisectInnerSlice]
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdropL : (sb.betaTmpWs.drop g0.toNat).length = P.p - g0.toNat := by
    rw [List.length_drop, hbtL]
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (x2, j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      BisectInnerInv P gF pb lg gw tHi loT hiT tmW sb.betaWs sb.betaTmpWs x2 j.toNat)
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (x2, j, ()) hinv2 ih2 => ?_)
  · fsteps_straight
    refine hJ2 (0#64, g0, ()) ⟨Nat.le_refl _, Nat.le_of_lt hg01,
      fun Reg Lg aEx bEx _ _ _ _ _ _ _ _ _ => ?_⟩
    have h0v : f64ValRat 0#64 = 0 := f64ValRat_zero
    rw [hg0, Nat.sub_self, rangeSum_empty _, h0v]
    simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    exact ⟨f64IsFinite_zero, Rat.le_refl, Rat.le_refl, Rat.le_refl,
      by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]; exact Rat.le_refl,
      Rat.le_refl, fun c h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · rcases hinv2 with ⟨hg0j, hjg1, hIn⟩
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
      have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
      let jF : Fin P.p := ⟨j.toNat, hjp⟩
      have hsub : (j - g0).toNat = j.toNat - g0.toNat := bv64_sub_toNat_of_le hg0j
      have hsubLt : (j - g0).toNat < (sb.betaTmpWs.drop g0.toNat).length :=
        hsub.symm ▸ hdropL.symm ▸ Nat.sub_lt_sub_right hg0j hjp
      fsteps_straight
      refine wp_gf_ld_st_beta hG0 rfl ?_
      fsteps_straight
      refine wp_gf_ld_beta j hG0 rfl (hbL.symm ▸ hjp) ?_
      fsteps_straight
      rename_i hp1Rel; revert r hp1Rel; intro p1 hp1Rel
      refine wp_gf_ld_grad (j - g0) hG0 rfl hsubLt ?_
      fsteps_straight
      rename_i hzjRel; revert r hzjRel; intro zj hzjRel
      refine wp_gf_ld_prob 7 ps.pRho hG0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_gf_ld_rho j hG0 rfl (hrhoL.symm ▸ hjp) ?_
      fsteps_straight
      rename_i a1 ha1Rel qW hqRel haJRel; revert r haJRel; intro aJ haJRel
      refine wp_gf_ld_prob 5 ps.pLamPos hG0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_gf_ld_lp j hG0 rfl (hlpL.symm ▸ hjp) ?_
      fsteps_straight
      refine wp_gf_ld_prob 6 ps.pLamNeg hG0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_gf_ld_ln j hG0 rfl (hlnL.symm ▸ hjp) ?_
      fsteps_straight
      refine wp_gf_ld_prob 8 ps.pLo hG0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_gf_ld_lo j hG0 rfl (hloL.symm ▸ hjp) ?_
      fsteps_straight
      refine wp_gf_ld_prob 9 ps.pHi hG0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_gf_ld_hi j hG0 rfl (hhiL.symm ▸ hjp) ?_
      fsteps_straight
      have hbG : sb.betaWs[j.toNat]'(hbL.symm ▸ hjp) = sb.betaWs.getD jF.val 0#64 :=
        getElem_eq_getD sb.betaWs 0#64 (hbL.symm ▸ hjp) rfl
      have hbtG : (sb.betaTmpWs.drop g0.toNat)[(j - g0).toNat]'hsubLt =
          sb.betaTmpWs.getD jF.val 0#64 := by
        simp only [hsub]; exact drop_getD_sub hg0j (hbtL.symm ▸ hjp)
      have hrhoG : pb.rhoWs[j.toNat]'(hrhoL.symm ▸ hjp) = pb.rhoWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.rhoWs 0#64 (hrhoL.symm ▸ hjp) rfl
      have hlpG : pb.lpWs[j.toNat]'(hlpL.symm ▸ hjp) = pb.lpWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hjp) rfl
      have hlnG : pb.lnWs[j.toNat]'(hlnL.symm ▸ hjp) = pb.lnWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hjp) rfl
      have hloG : pb.loWs[j.toNat]'(hloL.symm ▸ hjp) = pb.loWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.loWs 0#64 (hloL.symm ▸ hjp) rfl
      have hhiG : pb.hiWs[j.toNat]'(hhiL.symm ▸ hjp) = pb.hiWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.hiWs 0#64 (hhiL.symm ▸ hjp) rfl
      rw [hbG] at hp1Rel; rw [hbtG] at hzjRel; rw [hrhoG] at ha1Rel
      rw [hlpG, hlnG, hloG, hhiG]
      refine hk J2 x2 j zj aJ _ _ _ _ fun xjV sqW x2' hProx hsqRel hx2Rel => ?_
      have hstep := bv64_step_le hjLt hg1p hpM
      have hStep : BisectInnerInv P gF pb lg gw tHi loT hiT tmW
          sb.betaWs sb.betaTmpWs x2' (jF.val + 1) :=
        bisect_inner_step_pure hVal gF hgwF hgwV (hg0 ▸ hg0j) (hg1 ▸ hjLt)
          hIn hp1Rel hzjRel hqRel ha1Rel haJRel hProx hsqRel hx2Rel
      exact ih2 (x2', j + 1#64, ()) hstep.2.1
        ⟨hstep.1 ▸ Nat.le_trans hg0j (Nat.le_succ _), hstep.2.2, hstep.1 ▸ hStep⟩
    · have hjEq : j.toNat = P.g1 gF := eq_of_le_of_not_ult hg1 (hg1 ▸ hjg1) hjGeB
      rw [hjEq] at hIn
      fsteps_straight
      refine wp_join_same_eb (ts := [f64, f64])
        (fun (loT', hiT', ()) =>
          ∃ rt : BitVec 64,
            floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d x2)) rt ∧
            loT' = (if fcmpLeaf .gt .d rt tmW then tmW else loT) ∧
            hiT' = (if fcmpLeaf .gt .d rt tmW then hiT else tmW))
        (fun Jup hJup => ?_) (fun _ (loT', hiT', ()) hUpd => ?_)
      · fsteps_straight
        rename_i hrt; revert r hrt; intro rt hrt
        refine wp_jnz_split (fun ht => ?_) (fun hf => ?_)
        · dsimp only [Arg.val] at ht; fsteps_straight
          exact hJup (tmW, hiT, ()) ⟨rt, hrt, by simp only [ht, ↓reduceIte],
            by simp only [ht, ↓reduceIte]⟩
        · dsimp only [Arg.val] at hf; fsteps_straight
          exact hJup (loT, tmW, ()) ⟨rt, hrt,
            by simp only [hf, Bool.false_eq_true, ↓reduceIte],
            by simp only [hf, Bool.false_eq_true, ↓reduceIte]⟩
      · fsteps_straight
        have hbi1 := bv32_add1_lt52 hbiLt
        rcases hUpd with ⟨rt, hrtRel, hloU, hhiU⟩
        refine ihL loT' hiT' (bi + 1#32) (by rw [hbi1]; exact nat_sub_succ_lt hbiLt)
          (hbi1 ▸ hbiLt) ?_
        rw [hbi1]
        exact bisect_outer_step_pure gF pb hInvL hgwEq hsumRel htmRel hnotLe hnotGe hIn hrtRel
          ⟨hloU, hhiU⟩

private theorem bisect_outer_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {P : UnifiedProb} {gF : Fin P.effNg} {pb : ProbBufs} {lg tHi : BitVec 64}
    {betaWs gradWs : List (BitVec 64)} {mem : Mem 64}
    {k : Tup Cont [[f64, f64, i32]] → Val f64 → Val f64 → Val i32 → Val f64 → Expr Val Cont [f64]}
    (hQ : ∀ tStar : BitVec 64,
      (∀ (Reg : Tier2BlockRegime P) (Lg aEx bEx : Rat),
        BisectPre P gF Reg lg tHi betaWs gradWs Lg aEx bEx →
        SglBisectRes Reg gF pb lg (pb.gWws.getD gF.val 0#64) tHi betaWs gradWs aEx bEx tStar) →
      Q (tStar, ()) mem)
    (hk : ∀ (L : Cont [f64, f64, i32]) (loT hiT : BitVec 64) (bi : BitVec 32)
      (sumW tmW : BitVec 64),
      bi.toNat < 52 →
      BisectOuterInv P gF pb lg tHi betaWs gradWs loT hiT bi.toNat →
      floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d loT)
        (unpackFloat .d hiT)) sumW →
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d sumW)) tmW →
      fcmpLeaf .le .d tmW loT = false → fcmpLeaf .ge .d tmW hiT = false →
      (∀ (loT' hiT' : BitVec 64) (bi' : BitVec 32),
        52 - bi'.toNat < 52 - bi.toNat → bi'.toNat ≤ 52 →
        BisectOuterInv P gF pb lg tHi betaWs gradWs loT' hiT' bi'.toNat →
        L (loT', hiT', bi', ()) mem) →
      wp Γ Q X (k (L, ()) loT hiT bi tmW) mem) :
    wp Γ Q X (bisectOuterSlice tHi k) mem := by
  dsimp only [bisectOuterSlice]
  refine wp_while_break_state
    (brkTs := [f64, f64, i32]) (lpTs := [f64, f64, i32])
    (fun x => x)
    (fun (loT, hiT, bi, ()) mlB => mlB = mem ∧
      BisectBreakInv P gF pb lg tHi betaWs gradWs loT hiT bi.toNat)
    (fun x => x) (fun (_, _, bi, ()) => 52 - bi.toNat)
    (fun (loT, hiT, bi, ()) mlL => mlL = mem ∧ bi.toNat ≤ 52 ∧
      BisectOuterInv P gF pb lg tHi betaWs gradWs loT hiT bi.toNat)
    (fun B (loT, hiT, bi, ()) mlB hB => ?_)
    (fun B L (loT, hiT, bi, ()) mlL hB ihL hinvL => ?_)
    (fun B L hB hL => ?_)
  · rcases hB with ⟨rfl, hInvB⟩
    fsteps_straight
    rename_i sumW hsumRel htStarRel; revert r htStarRel; intro tStar htStarRel
    refine hQ tStar fun Reg Lg aEx bEx hPre => ?_
    have ⟨hI, hEx⟩ := hInvB Reg Lg aEx bEx hPre
    have ⟨hsNN, hmNN, hRes⟩ := sgl_bisect_exit_pure Reg gF pb hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.1 (fun hγ => (hPre.2.2.2.2.2.2.2.2.2.2.1 hγ).1) hI hEx
    have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hsNN
    rw [hsEq] at htStarRel
    have htEq := floatResultRel_eq_pack_of_res_not_nan htStarRel hmNN
    rw [htEq]; exact hRes
  · clear hQ
    rcases hinvL with ⟨hmlEq, hbiLe, hInvL⟩; subst hmlEq
    fsteps_straight
    refine wp_jnz_split (fun hbiLtB => ?_) (fun hbiGeB => ?_)
    · have hbiLt : bi.toNat < 52 := decide_eq_true_iff.mp hbiLtB
      fsteps_straight
      rename_i sumW hsumRel htmRel; revert r htmRel; intro tmW htmRel
      refine wp_jnz_split (fun hleT => ?_) (fun hnotLe => ?_)
      · dsimp only [Arg.val] at hleT; fsteps_straight
        refine hB (loT, hiT, bi, ()) mlL ⟨rfl, fun Reg Lg aEx bEx hPre => ?_⟩
        have hI := hInvL Reg Lg aEx bEx hPre
        have hmid := sgl_midpoint_err hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
          (r_tr hI.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1)
        have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hmid.1
        rw [hsEq] at htmRel
        have htmEq := floatResultRel_eq_pack_of_res_not_nan htmRel hmid.2.2.1
        rw [htmEq] at hleT
        exact ⟨hI, Or.inr (Or.inl ((fcmpLeaf_eq_rat_le hmid.2.2.2.1 hI.1).mp hleT))⟩
      · dsimp only [Arg.val] at hnotLe; fsteps_straight
        refine wp_jnz_split (fun hgeT => ?_) (fun hnotGe => ?_)
        · dsimp only [Arg.val] at hgeT; fsteps_straight
          refine hB (loT, hiT, bi, ()) mlL ⟨rfl, fun Reg Lg aEx bEx hPre => ?_⟩
          have hI := hInvL Reg Lg aEx bEx hPre
          have hmid := sgl_midpoint_err hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
            (r_tr hI.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1)
          have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hmid.1
          rw [hsEq] at htmRel
          have htmEq := floatResultRel_eq_pack_of_res_not_nan htmRel hmid.2.2.1
          rw [htmEq] at hgeT
          exact ⟨hI, Or.inr (Or.inr (Or.inl ((fcmpLeaf_eq_rat_ge hmid.2.2.2.1 hI.2.1).mp hgeT)))⟩
        · dsimp only [Arg.val] at hnotGe; fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun hnotGt => ?_)
          · exact hk L loT hiT bi sumW tmW hbiLt hInvL hsumRel htmRel hnotLe hnotGe
              (fun loT' hiT' bi' hlt hle hI' => ihL (loT', hiT', bi', ()) mlL hlt ⟨rfl, hle, hI'⟩)
          · dsimp only [Arg.val] at hnotGt
            change fcmpLeaf .gt .d tmW 0#64 = false at hnotGt
            fsteps_straight
            refine hB (loT, hiT, bi, ()) mlL ⟨rfl, fun Reg Lg aEx bEx hPre => ?_⟩
            have hI := hInvL Reg Lg aEx bEx hPre
            have hmid := sgl_midpoint_err hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
              (r_tr hI.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1)
            have hsEq := floatResultRel_eq_pack_of_res_not_nan hsumRel hmid.1
            rw [hsEq] at htmRel
            have htmEq := floatResultRel_eq_pack_of_res_not_nan htmRel hmid.2.2.1
            rw [htmEq] at hnotGt
            have hle0 : f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)) ≤ 0 := by
              by_cases hle : f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)) ≤ 0
              · exact hle
              · exfalso
                have h := (fcmpLeaf_gt_zero_iff hmid.2.2.2.1).mpr (Rat.not_le.mp hle)
                exact Bool.noConfusion (h.symm.trans hnotGt)
            exact ⟨hI, Or.inr (Or.inr (Or.inr hle0))⟩
    · have hbi52 : bi.toNat = 52 :=
        Nat.le_antisymm hbiLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hbiGeB))
      fsteps_straight
      exact hB (loT, hiT, bi, ()) mlL ⟨rfl, fun Reg Lg aEx bEx hPre =>
        ⟨hInvL Reg Lg aEx bEx hPre, Or.inl hbi52⟩⟩
  · fsteps_straight
    refine hL (0#64, tHi, 0#32, ()) mem ⟨rfl, by decide, fun Reg Lg aEx bEx hPre => ?_⟩
    rcases hPre with ⟨_, _, _, _, _, _, _, htHiF, htHiPos, _, htHiγ, _, _,
      ha0, hab, _, _, _, _, _⟩
    exact sgl_bisect_init_pure Reg gF pb (r_le_lt ha0 hab) htHiF
      (Rat.le_of_lt htHiPos) (fun hγ => (htHiγ hγ).2)

/-- `bwen_vsolv_sgl_bisect_t` satisfies `bwenVsolvSglBisectTRateSpec` (`<= std3`). -/
public theorem bwen_vsolv_sgl_bisect_t_rate_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvSglBisectTRateSpec xs m Q X →
      Func.wp Γ bwen_vsolv_sgl_bisect_t_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, lg, tHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  unfold Func.wp
  rw [bisect_decomp]
  dsimp only [bisectPreSlice]
  rcases hWf with ⟨hbL, _, _, _, _, _, _, _, _, hbtL, _⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  clear hm
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun hnf => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hngt => ?_)
    · fsteps_straight
      refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
      refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
      refine wp_bwen_grp_weight hm0 hVal hg fun _ gw hgwF hgwV hgwEq => ?_
      have hg01 : g0.toNat < g1.toNat := hg0.symm ▸ hg1.symm ▸ hgBd.1
      have hg1p : g1.toNat ≤ P.p := hg1.symm ▸ hgBd.2
      have hG0 : GradFlat probPtr stPtr g0 ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem :=
        sgl_view_grad g0 hm0 hbtL (Nat.le_trans (Nat.le_of_lt hg01) hg1p) P.hp.2
      fsteps_straight
      refine wp_gf_ld_st_betaTmp hG0 rfl ?_
      fsteps_straight
      refine bisect_outer_wp (gF := gF) (pb := pb) (lg := lg) (tHi := tHi)
        (betaWs := sb.betaWs) (gradWs := sb.betaTmpWs)
        (fun tStar hRes => hQ tStar fun Reg Lg aEx bEx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          h13 h14 h15 h16 h17 h18 h19 h20 =>
          hRes Reg Lg aEx bEx ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
            h14, h15, h16, h17, h18, h19, h20⟩)
        (fun L loT hiT bi sumW tmW hbiLt hInvL hsumRel htmRel hnotLe hnotGe ihL =>
          bisect_inner_wp hVal hbL hbtL hg0 hg1 hg01 hg1p hgwF hgwV hgwEq hbiLt hG0 hInvL
            hsumRel htmRel hnotLe hnotGe ihL
            (fun J2 x2 j zj aJ lpJ lnJ loJ hiJ hCont => bisect_inner_prox_wp hCont))
    · fsteps_straight
      refine hQ 0#64 fun Reg Lg aEx bEx _ _ _ _ _ _ _ htHiF htHiPos _ _ _ _ _ _ _ _ _ _ _ => ?_
      dsimp only [Arg.val] at hngt
      change fcmpLeaf .gt .d tHi 0#64 = false at hngt
      have hgt := (fcmpLeaf_gt_zero_iff htHiF).mpr htHiPos
      rw [hgt] at hngt; cases hngt
  · fsteps_straight
    refine hQ 0#64 fun Reg Lg aEx bEx _ _ _ _ _ _ _ htHiF _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    dsimp only [Arg.val] at hnf
    have hne := (f64IsFinite_iff_le_expMask tHi).mp htHiF
    have heq : (tHi &&& 9218868437227405312#64) = 9218868437227405312#64 :=
      bne_eq_false_iff_eq.mp hnf
    exact absurd heq hne

#assert_std3 bwen_vsolv_sgl_bisect_t_rate_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate
