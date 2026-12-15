/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.GroupConjHi`: Direct WP Proof for `bwen_group_conj_hi` (`<= std3`)

Verifies `bwen_group_conj_hi` against `bwenGroupConjHiSpec` across all 5 Tier-1/Tier-2 cases:
1. `BWEN` or `gw = 0`: sums `bwen_coord_conj_hi_p` via `UnifiedProb.blockConj_bwen`.
2. Pure (or `beta = NULL`) `ELITIST`: `m_hi^2 / (2 * gw)` via `elitist_pure_blockConj`.
3. General `ELITIST`: infimal convolution via `UnifiedProb.blockConj_elitist`.
4. Pure (or `beta = NULL`) `GROUP_SGL`: `sqrt(∑ s_j^2) ≤ gw` via
   `UnifiedProb.blockConj_groupSgl_pure`.
5. General `GROUP_SGL`: beta-direction & zero-beta infimal convolution via
   `UnifiedProb.blockConj_groupSgl_infconv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Direct WP & Arithmetic Micro-Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_lt_pow64_add1 {j p : Nat} (hj : j < p) (hp : p ≤ bwenMaxDim) :
    j + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide)

private theorem bv32_add1_toNat_lt6 {t : BitVec 32} (ht : t.toNat < 6) :
    (t + 1#32).toNat = t.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right ht 1) (by decide))

private theorem bv64_eq_of_le_not_ult {j g1 : BitVec 64} (hle : j.toNat ≤ g1.toNat)
    (hF : decide (j.toNat < g1.toNat) = false) : j.toNat = g1.toNat :=
  Nat.le_antisymm hle (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')

private theorem wp_grp_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (by unfold GrpFlat at hf; exact fperm% hf), hk⟩

private theorem wp_grp_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : ([outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
      outL.certified, outL.screenedCount, outL.errCode] :
        List (BitVec 64))[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) (by unfold GrpFlat at hf; exact fperm% hf), hk⟩

private theorem wp_grp_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamPos j)) ▸
      loadVal_array64 hj (by unfold GrpFlat at hf; exact fperm% hf), hk⟩

private theorem wp_grp_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamNeg j)) ▸
      loadVal_array64 hj (by unfold GrpFlat at hf; exact fperm% hf), hk⟩

private theorem wp_grp_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hbetaNe : betaPtr ≠ 0#64)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = betaPtr + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 betaPtr j)) ▸
      loadVal_array64 hj (by
        unfold GrpFlat at hf; simp only [hbetaNe, ↓reduceIte] at hf; exact fperm% hf), hk⟩

private theorem wp_ld_i32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 32)) (j : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) base xs ⋆ R) m) (ha : a.val = base + j * 4#64)
    (hj : j.toNat < xs.length) (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨xs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx4 base j)) ▸ loadVal_array (t := i32) (by decide) hj hm, hk⟩

private theorem wp_ld_f64_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (j : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + j * 8#64)
    (hj : j.toNat < xs.length) (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 base j)) ▸ loadVal_array64 hj hm, hk⟩

/-! ## 2. Group-Accessor & Group/SGL Helpers -/

private theorem valid_ng_zero {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (h0 : ps.nGroups = 0#64) : P.ng = 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  rw [h0] at hPng; exact hPng.symm

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hneN : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  exact Nat.pos_of_ne_zero (hPng ▸ hneN)

private theorem effNg_eq_of_pos {P : UnifiedProb} (hpos : 0 < P.ng) : P.effNg = P.ng := by
  unfold UnifiedProb.effNg
  have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [hneB, Bool.false_eq_true, ↓reduceIte]

private theorem effNg_eq_one_of_zero {P : UnifiedProb} (h0 : P.ng = 0) : P.effNg = 1 := by
  unfold UnifiedProb.effNg; simp only [h0, beq_self_eq_true, ↓reduceIte]

private theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → P.g0 ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  constructor
  · intro h0
    have hP0 := valid_ng_zero hVal h0
    have hg0 : g.toNat = 0 := Nat.lt_one_iff.mp (effNg_eq_one_of_zero hP0 ▸ hg)
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin]; exact P.hgPtr0
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hglt : g.toNat < P.ng := effNg_eq_of_pos hPpos ▸ hg
    exact ⟨hlen.symm ▸ Nat.lt_succ_of_lt hglt,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

private theorem valid_grp_g1 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → P.g1 ⟨g.toNat, hg⟩ = ps.p.toNat) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  constructor
  · intro h0
    have hP0 := valid_ng_zero hVal h0
    have hg0 : g.toNat = 0 := Nat.lt_one_iff.mp (effNg_eq_one_of_zero hP0 ▸ hg)
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg; simp [hP0, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hglt : g.toNat < P.ng := effNg_eq_of_pos hPpos ▸ hg
    exact ⟨hlen.symm ▸ Nat.add_lt_add_right hglt 1,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

private theorem valid_grp_kind_w {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 →
      P.gKind ⟨g.toNat, hg⟩ = .bwen ∧ P.gWeight ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind ⟨g.toNat, hg⟩) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight ⟨g.toNat, hg⟩) := by
  constructor
  · intro h0
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (valid_ng_zero hVal h0)).2.2
      ⟨g.toNat, hg⟩
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hglt : g.toNat < P.ng := effNg_eq_of_pos hPpos ▸ hg
    have hgk := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2 ⟨g.toNat, hg⟩
    exact ⟨hLens.2.1.symm ▸ hglt, hLens.2.2.symm ▸ hglt, hgk.1, hgk.2.1, hgk.2.2⟩

private theorem groupSgl_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v s : RVec P.p) {sqHi normHi : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ s j ∧ v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hsqLe : sqHi ≤ ratSq normHi) (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v (f64ValRat 0#64) := by
  rw [f64ValRat_zero]
  have hsqGw : ratSq normHi ≤ ratSq (P.gWeight g) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hnormLe hnormNN
    have h2 := Rat.mul_le_mul_of_nonneg_left hnormLe (P.hgWeight g)
    unfold ratSq; grind
  exact P.blockConj_groupSgl_pure g v s hkind hsBd (by grind)

private theorem sq_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sqHi sj sqj sqHi' : BitVec 64}
    (hPrev : f64IsFinite sqHi = true →
      ∃ s : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          0 ≤ s k ∧ v k - P.lamPos k ≤ s k ∧ -v k - P.lamNeg k ≤ s k) ∧
        rangeSum g0 j (fun k => ratSq (s k)) ≤ f64ValRat sqHi)
    (hsj : 0 ≤ f64ValRat sj ∧ v ⟨j, hj⟩ - P.lamPos ⟨j, hj⟩ ≤ f64ValRat sj ∧
      -v ⟨j, hj⟩ - P.lamNeg ⟨j, hj⟩ ≤ f64ValRat sj)
    (hMul : f64IsFinite sqj = true →
      f64IsFinite sj = true ∧ f64IsFinite sj = true ∧
      f64ValRat sj * f64ValRat sj ≤ f64ValRat sqj)
    (hAdd : f64IsFinite sqHi' = true →
      f64IsFinite sqHi = true ∧ f64IsFinite sqj = true ∧
      f64ValRat sqHi + f64ValRat sqj ≤ f64ValRat sqHi') :
    f64IsFinite sqHi' = true →
      ∃ s' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          0 ≤ s' k ∧ v k - P.lamPos k ≤ s' k ∧ -v k - P.lamNeg k ≤ s' k) ∧
        rangeSum g0 (j + 1) (fun k => ratSq (s' k)) ≤ f64ValRat sqHi' := by
  intro hf'
  obtain ⟨hfS, hfq, haddLe⟩ := hAdd hf'
  obtain ⟨_, _, hmulLe⟩ := hMul hfq
  obtain ⟨s, hs, hsum⟩ := hPrev hfS
  let s' : RVec P.p := fun k => if k.val = j then f64ValRat sj else s k
  refine ⟨s', ?_, ?_⟩
  · intro k hk1 hk2
    dsimp only [s']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hsj
    · simp only [hkj, ↓reduceIte]
      exact hs k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj)
  · have hEq : (fun k : Fin P.p => ratSq (s' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat sj) else ratSq (s k) := by
      funext k; dsimp only [s']; by_cases hkj : k.val = j <;> simp only [hkj, ↓reduceIte]
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (s k)) (ratSq (f64ValRat sj))]
    change ratSq (f64ValRat sj) ≤ f64ValRat sqj at hmulLe
    grind

private theorem fused_sgl_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {usq uj usqj usq' h2 cj h2' : BitVec 64}
    (hPrev : f64IsFinite usq = true → f64IsFinite h2 = true →
      ∃ u c : RVec P.p,
        rangeSum g0 j (fun k => ratSq (u k)) ≤ f64ValRat usq ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2)
    (hMul : f64IsFinite usqj = true →
      f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAddU : f64IsFinite usq' = true →
      f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq')
    (hCj : f64IsFinite cj = true →
      ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
        (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAddH : f64IsFinite h2' = true →
      f64IsFinite h2 = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2 + f64ValRat cj ≤ f64ValRat h2') :
    f64IsFinite usq' = true → f64IsFinite h2' = true →
      ∃ u' c' : RVec P.p,
        rangeSum g0 (j + 1) (fun k => ratSq (u' k)) ≤ f64ValRat usq' ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2' := by
  intro hfu' hfh'
  obtain ⟨hfu, hfq, haddU⟩ := hAddU hfu'
  obtain ⟨_, _, hmulU⟩ := hMul hfq
  obtain ⟨hfh, hfcj, haddH⟩ := hAddH hfh'
  obtain ⟨u, c, husq, hc, hsum⟩ := hPrev hfu hfh
  let u' : RVec P.p := fun k => if k.val = j then f64ValRat uj else u k
  let c' : RVec P.p := fun k => if k.val = j then f64ValRat cj else c k
  refine ⟨u', c', ?_, ?_, ?_⟩
  · have hEq : (fun k : Fin P.p => ratSq (u' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat uj) else ratSq (u k) := by
      funext k; dsimp only [u']; by_cases hkj : k.val = j <;> simp only [hkj, ↓reduceIte]
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (u k)) (ratSq (f64ValRat uj))]
    change ratSq (f64ValRat uj) ≤ f64ValRat usqj at hmulU
    grind
  · intro k hk1 hk2 z hlo hhi
    dsimp only [u', c']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj hfcj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]
      exact hc k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj) z hlo hhi
  · dsimp only [c']; rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private def GrpPosRest (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R

private theorem grpFlat_split_grp_pos {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      GrpPosRest ps pb ((if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  have hm := mem_of_grpFlat hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold GrpPosRest
  simp only [hne, ↓reduceIte] at hm
  exact fperm% hm

private theorem grp_is_pure_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr betaPtr thetaPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g0, g1, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hk : ∀ (ok : Bool), wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  exact hPure _ m _ X ⟨ps, pb, P,
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
    fperm% hm, hVal, hg01, hg1p, fun ok _ => hk ok⟩

/-! ## 3. Case 4 & Case 5 Sub-ASTs and Modular Direct WP Proofs -/

private abbrev GrpQFlat (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    (f64IsFinite r = true →
      P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
        (f64ValRat r)) →
    Q (r, ()) ml

private abbrev GrpPInf (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    Q (ivPInfBits, ()) ml

private c0_subexpr! bwenGroupConjAfterHeaderSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr_slice! headerSlice from bwen_group_conj_hi_body at [] cut
  [kAfter at [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr_slice! dispatchSlice from bwenGroupConjAfterHeaderSub at [] cut
  [kCase1 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, body 0],
   kCase23 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_group_is_pure", callSkip, to_jnz, jnzT],
   kCase4 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
              to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0],
   kCase5 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
              to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr! case5Loop12Sub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! case5aSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! case5bSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr! case5bFusedSub from case5bSglSub at
  [to_group, body 0, to_jnz, jnzF, to_call "f64_sqrt_hi", callSkip,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private theorem case4_pure_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (case4PureSglSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi) mem := by
  unfold case4PureSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sqHi, j, ()) ml =>
      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sqHi = true →
          ∃ s : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              0 ≤ s k ∧ P.xtVec θ k - P.lamPos k ≤ s k ∧ -P.xtVec θ k - P.lamNeg k ≤ s k) ∧
            rangeSum g0.toNat j.toNat (fun k => ratSq (s k)) ≤ f64ValRat sqHi))
    (fun (_, j, ()) _ => g1.toNat - j.toNat)
    (fun J4 hJ4 => ?_) (fun J4 (sqHi, j, ()) ml hinv4 ih4 => ?_)
  · fsteps_straight
    refine hJ4 (0#64, g0, ()) mem ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
      ⟨fun _ => 0, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩⟩
    rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
  rcases hinv4 with ⟨hjGe, hjLe, outL, hPresL, hfL, hSqInv⟩
  clear hf0
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    fsteps_straight
    refine wp_group_unit fun Jp hJp => ?_; fsteps_straight
    have hJpinf : ∀ outP mP, OutPres out0 outP →
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP → Jp () mP :=
      fun outP mP hP hfP => by apply hJp mP; fsteps_straight; exact hPinf outP mP hP hfP
    clear hJp
    refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_; fsteps_straight
    refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
      fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
    fsteps_straight
    cases ok0
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out0' m0' hPres0' hf0'
    obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0' hNormCtx hS hX
      fun ok out1 m1 hPres1 hf1 hok => ?_
    clear hfL
    fsteps_straight
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out1 m1 hPres1 hf1
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    clear Jp hJpinf
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_grp_ld_prob 5 ps.pLamPos hf1 rfl (by decide) rfl ?_; fsteps_straight
    have hjLp : j.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    refine wp_grp_ld_lp j hf1 rfl hjLp ?_; fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ X fun sp hsp => ?_); fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_grp_ld_prob 6 ps.pLamNeg hf1 rfl (by decide) rfl ?_; fsteps_straight
    have hjLn : j.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    refine wp_grp_ld_ln j hf1 rfl hjLn ?_; fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ X fun sn hsn => ?_); fsteps_straight
    refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
      fun Jbad hJbad => ?_
    fsteps_straight
    refine wp_jnz_split (fun hSpFinB => ?_) (fun _ => by fsteps_straight; exact hJbad)
    fsteps_straight
    refine wp_jnz_split (fun hSnFinB => ?_) (fun _ => by fsteps_straight; exact hJbad)
    clear Jbad hJbad
    have hspF : f64IsFinite sp = true := (f64IsFinite_iff_expMask sp).mpr (bne_iff_ne.mp hSpFinB)
    have hsnF : f64IsFinite sn = true := (f64IsFinite_iff_expMask sn).mpr (bne_iff_ne.mp hSnFinB)
    fsteps_straight
    refine wp_join_same (ts := [f64]) (fun (mx1, ()) => IvMaxSpec sp sn mx1)
      (fun _ (mx1, ()) hmx1 => ?_) (fun Jm1 hJm1 => ?_)
    · fsteps_straight
      refine wp_join_same (ts := [f64]) (fun (sj, ()) => IvMaxSpec 0#64 mx1 sj)
        (fun _ (sj, ()) hsj => ?_) (fun Jm2 hJm2 => ?_)
      · fsteps_straight
        refine head_wp_call rfl (hMulHi _ _ _ X fun sqj hSqj => ?_); fsteps_straight
        refine head_wp_call rfl (hAddHi _ _ _ X fun sqHi' hAdd => ?_); fsteps_straight
        have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
          bv64_add1_toNat j (nat_lt_pow64_add1 hjp hpM)
        have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjp⟩
        have hspLe := (hsp hspF).2.2
        have hsnLe := (hsn hsnF).2.2
        dsimp only [Arg.val] at hspLe hsnLe
        have h0Le : (0 : Rat) ≤ f64ValRat sj := by simpa [f64ValRat_zero] using hsj.2.1
        rw [getElem_eq_getD pb.lpWs 0#64 hjLp rfl, hCj.2.1] at hspLe
        rw [getElem_eq_getD pb.lnWs 0#64 hjLn rfl, hCj.2.2.2.1, f64ValRat_neg] at hsnLe
        refine ih4 (sqHi', j + 1#64, ()) m1 (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨by rw [hj1]; exact Nat.le_succ_of_le hjGe, by rw [hj1]; exact hjLt,
            out1, hPres1, hf1, ?_⟩
        rw [hj1]
        have := hmx1.2.1; have := hmx1.2.2; have := hsj.2.2
        dsimp only [θ] at hloLe hhiGe ⊢
        exact sq_sum_step hjGe hjp hSqInv ⟨h0Le, by grind, by grind⟩ hSqj hAdd
      · fsteps_straight
        refine wp_jnz_f (by decide) ?_; fsteps_straight
        refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hmx1.1)) ?_
        fsteps_straight
        refine wp_group_1 fun Jmx hJmx => ?_; fsteps_straight
        refine wp_jnz_split (fun hgt => ?_) (fun hngt => ?_)
        · fsteps_straight
          exact hJm2 (0#64, ()) ⟨f64IsFinite_zero, Rat.le_refl,
            Rat.le_of_lt ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp hgt)⟩
        · fsteps_straight
          exact hJm2 (mx1, ()) ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero hmx1.1 hngt, Rat.le_refl⟩
    · fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hspF)) ?_
      fsteps_straight
      refine wp_jnz_f (decide_eq_false_iff_not.mpr (not_abs_gt_expMask_of_finite hsnF)) ?_
      fsteps_straight
      refine wp_group_1 fun Jmx hJmx => ?_; fsteps_straight
      refine wp_jnz_split (fun hgt => ?_) (fun hngt => ?_)
      · fsteps_straight
        exact hJm1 (sp, ())
          ⟨hspF, Rat.le_refl, Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hspF hsnF).mp hgt)⟩
      · fsteps_straight
        exact hJm1 (sn, ()) ⟨hsnF, f64_le_of_not_gt hspF hsnF hngt, Rat.le_refl⟩
  · -- Loop 4 exit (`j = g1`)
    have hjEq : j.toNat = g1.toNat := bv64_eq_of_le_not_ult hjLe hGeB
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ X fun normHi hNorm => ?_); fsteps_straight
    refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf outL ml hPresL hfL)
      fun Jbad hJbad => ?_
    fsteps_straight
    refine wp_jnz_split (fun hnFinB => ?_) (fun _ => by fsteps_straight; exact hJbad)
    fsteps_straight
    refine wp_jnz_split (fun hnLeB => ?_) (fun _ => by fsteps_straight; exact hJbad)
    fsteps_straight
    refine hQflat 0#64 outL ml hPresL hfL fun _ => ?_
    have hnF : f64IsFinite normHi = true := (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hnFinB)
    have hnLe : f64ValRat normHi ≤ f64ValRat gw := (fcmpLeaf_eq_rat_le hnF hgwF).mp hnLeB
    obtain ⟨hsqF, _, hnNN, hsqLe⟩ := hNorm hnF
    obtain ⟨s, hs, hsum⟩ := hSqInv hsqF
    rw [hg0Eq, hjEq, hg1Eq] at hsum; rw [hgwV] at hnLe
    exact groupSgl_pure_blockConj P gF (P.xtVec θ) s hKindSgl
      (fun k hk1 hk2 => hs k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2)) hsum hnNN hsqLe hnLe

private theorem case5_loop12_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 etaN inv1mcHi ctHi scaleJ : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hJ5 : Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
      betaWs thetaWs out0 R useBetaDir scaleJ mJ)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X
      (case5Loop12Sub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi
        useBetaDir scaleJ) mJ := by
  unfold case5Loop12Sub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  rcases hJ5 with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jF, h2Hi, ()) ml =>
      g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite h2Hi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi))
    (fun (jF, _, ()) _ => g1.toNat - jF.toNat)
    (fun J12 hJ12 => ?_)
    (fun J12 (jF, h2Hi, ()) ml hinv12 ih12 => ?_)
  · fsteps_straight
    refine hJ12 (g0, 0#64, ()) mJ ⟨Nat.le_refl _, hg01, outJ, hPresJ, hfJ, fun _ =>
      ⟨fun _ => 0, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩⟩
    rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
  rcases hinv12 with ⟨hjGe, hjLe, outL, hPresL, hfL, hH2Inv⟩
  clear hfJ
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : jF.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : jF.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    fsteps_straight
    refine wp_group_unit fun Jp hJp => ?_; fsteps_straight
    have hJpinf : ∀ outP mP, OutPres out0 outP →
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP → Jp () mP :=
      fun outP mP hP hfP => by apply hJp mP; fsteps_straight; exact hPinf outP mP hP hfP
    clear hJp
    refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_; fsteps_straight
    refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
      fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
    fsteps_straight
    cases ok0
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out0' m0' hPres0' hf0'
    obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0' hNormCtx hS hX
      fun ok out1 m1 hPres1 hf1 hok => ?_
    clear hfL
    fsteps_straight
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out1 m1 hPres1 hf1
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    clear Jp hJpinf
    refine wp_join_same (ts := [f64])
      (fun (uj, ()) => f64IsFinite uj = true → f64ValRat uj = u ⟨jF.toNat, hjp⟩)
      (fun _ (uj, ()) hujEq => ?_) (fun Juj hJuj => ?_)
    · fsteps_straight
      refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_; fsteps_straight
      refine head_wp_call rfl (hSubLo _ _ _ X fun wLo hwLo => ?_); fsteps_straight
      refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_; fsteps_straight
      refine head_wp_call rfl (hSubHi _ _ _ X fun wHi hwHi => ?_); fsteps_straight
      refine coord_conj_grp_wp hCoord rfl hf1 hVal hjp fun cj hcj => ?_
      fsteps_straight
      refine wp_jnz_split (fun hcjFinB => ?_)
        (fun _ => by fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
      fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ X fun h2Hi' hAdd => ?_); fsteps_straight
      have hj1 : (jF + 1#64).toNat = jF.toNat + 1 :=
        bv64_add1_toNat jF (nat_lt_pow64_add1 hjp hpM)
      have hcjF := (f64IsFinite_iff_expMask cj).mpr (bne_iff_ne.mp hcjFinB)
      obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
      obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
      obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
      have huE := hujEq hujF
      refine ih12 (jF + 1#64, h2Hi', ()) m1 (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨by rw [hj1]; exact Nat.le_succ_of_le hjGe, by rw [hj1]; exact hjLt,
          out1, hPres1, hf1, ?_⟩
      rw [hj1]
      exact coord_sum_step (v := fun k => P.xtVec θ k - u k) hjGe hjp hH2Inv
        (fun z hlo hhi => hcjBd (P.xtVec θ ⟨jF.toNat, hjp⟩ - u ⟨jF.toNat, hjp⟩) z
          (huE ▸ rat_sub_bracket_lo hwLoLe hloLe) (huE ▸ rat_sub_bracket_hi hwHiGe hhiGe)
          hlo hhi) hAdd
    · fsteps_straight
      cases hdir : useBetaDir
      · refine wp_jnz_f rfl ?_; fsteps_straight
        exact hJuj (0#64, ()) fun _ => by
          rw [f64ValRat_zero, huFalse hdir ⟨jF.toNat, hjp⟩ (hg0Eq ▸ hjGe) (hg1Eq ▸ hjLt)]
      · refine wp_jnz_t rfl ?_; fsteps_straight
        have hjB : jF.toNat < betaWs.length := hbetaLen.symm ▸ hjp
        refine wp_grp_ld_beta jF hbetaNe hf1 rfl hjB ?_; fsteps_straight
        rename_i r hRel
        refine hJuj (r, ()) fun hujF => ?_
        rw [getElem_eq_getD betaWs 0#64 hjB rfl] at hRel
        exact huTrue hdir ⟨jF.toNat, hjp⟩ (hg0Eq ▸ hjGe) (hg1Eq ▸ hjLt) r hRel hujF
  · have hjEq : jF.toNat = g1.toNat := bv64_eq_of_le_not_ult hjLe hGeB
    fsteps_straight
    refine hQflat h2Hi outL ml hPresL hfL fun hfH => ?_
    obtain ⟨c, hc, hsum⟩ := hH2Inv hfH
    rw [hg0Eq, hjEq, hg1Eq] at hsum
    exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl huNorm
      (fun k hk1 hk2 => hc k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2)) hsum

private theorem case5a_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 j0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X (case5aSglSub betaPtr g0 g1 gw bnorm2 j0 (J5, ())) mem := by
  unfold case5aSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_join_same (ts := [f64]) (fun _ => True)
    (fun _ (scale0, ()) _ => ?_) (fun Jsc hJsc => ?_)
  · fsteps_straight
    refine wp_join_same (ts := [i64, f64, i32]) (fun _ => True)
      (fun _ (jB, scaleB, triesB, ()) _ => ?_) (fun Jbrk hJbrk => ?_)
    · -- Loop 5a.3 (`usq_chk`)
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64])
        (fun (jC, usqChk, ()) =>
          g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
          (f64IsFinite usqChk = true →
            rangeSum g0.toNat jC.toNat (fun k : Fin P.p =>
              ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤
              f64ValRat usqChk))
        (fun (jC, _, ()) => g1.toNat - jC.toNat)
        (fun Jc hJc => ?_) (fun Jc (jC, usqChk, ()) hinvC ihC => ?_)
      · fsteps_straight
        refine hJc (g0, 0#64, ()) ⟨Nat.le_refl _, hg01, fun _ => ?_⟩
        rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
      rcases hinvC with ⟨hjGe, hjLe, hUsqInv⟩
      fsteps_straight
      refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
      · have hjLt : jC.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
        have hjp : jC.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
        have hjB : jC.toNat < betaWs.length := hbetaLen.symm ▸ hjp
        fsteps_straight
        refine wp_grp_ld_beta jC hbetaNe hf0 rfl hjB ?_; fsteps_straight
        rename_i uj hRel
        refine head_wp_call rfl (hMulHi _ _ _ X fun usqj hMul => ?_); fsteps_straight
        refine head_wp_call rfl (hAddHi _ _ _ X fun usqChk' hAdd => ?_); fsteps_straight
        have hj1 : (jC + 1#64).toNat = jC.toNat + 1 :=
          bv64_add1_toNat jC (nat_lt_pow64_add1 hjp hpM)
        rw [getElem_eq_getD betaWs 0#64 hjB rfl] at hRel
        refine ihC (jC + 1#64, usqChk', ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨by rw [hj1]; exact Nat.le_succ_of_le hjGe, by rw [hj1]; exact hjLt, ?_⟩
        rw [hj1]; exact beta_dir_usq_step hjGe hjp hUsqInv hRel hMul hAdd
      · have hjEq : jC.toNat = g1.toNat := bv64_eq_of_le_not_ult hjLe hGeB
        fsteps_straight
        refine head_wp_call rfl (hSqrtHi _ _ _ X fun unormChk hSqrt => ?_); fsteps_straight
        refine wp_join_same (ts := [f64])
          (fun (scaleOut, ()) => Case5JoinInv probPtr betaPtr thetaPtr outPtr
            ps pb P gF betaWs thetaWs out0 R true scaleOut mem)
          (fun _ (scaleOut, ()) hSc => by
            fsteps_straight; exact hJ5 (jC, scaleOut, ()) mem (hT.symm ▸ hSc))
          (fun Jso hJso => ?_)
        fsteps_straight
        refine wp_jnz_split (fun hunFinB => ?_) (fun _ => by
          fsteps_straight; exact hJso (0#64, ()) (case5_join_zero true hPres0 hf0))
        fsteps_straight
        refine wp_jnz_split (fun hunLeB => ?_) (fun _ => by
          fsteps_straight; exact hJso (0#64, ()) (case5_join_zero true hPres0 hf0))
        fsteps_straight
        refine hJso (scaleB, ()) ?_
        have hunF := (f64IsFinite_iff_expMask unormChk).mpr (bne_iff_ne.mp hunFinB)
        have hunLe : f64ValRat unormChk ≤ P.gWeight gF := by
          rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp hunLeB
        rw [hg0Eq, hjEq, hg1Eq] at hUsqInv
        exact case5_join_beta_ok hPres0 hf0 hUsqInv hSqrt hunF hunLe
    · -- `while (tries < 6u)` heuristic refinement loop
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64, i32])
        (fun (_, _, tries, ()) => tries.toNat ≤ 6)
        (fun (_, _, tries, ()) => 6 - tries.toNat)
        (fun Jtr hJtr => by
          fsteps_straight; exact hJtr (j0, scale0, 0#32, ()) (by dsimp only; decide))
        (fun Jtr (jT, scaleT, tries, ()) htrLe ihtr => ?_)
      fsteps_straight
      refine wp_jnz_split (fun htLtB => ?_)
        (fun _ => by fsteps_straight; exact hJbrk (jT, scaleT, tries, ()) trivial)
      have htLt : tries.toNat < 6 := decide_eq_true_iff.mp htLtB
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64])
        (fun (jI, _, ()) => jI.toNat ≤ g1.toNat)
        (fun (jI, _, ()) => g1.toNat - jI.toNat)
        (fun Ji hJi => by fsteps_straight; exact hJi (g0, 0#64, ()) hg01)
        (fun Ji (jI, usqI, ()) hjILe ihI => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hjILtB => ?_) (fun _ => ?_)
      · have hjILt : jI.toNat < g1.toNat := decide_eq_true_iff.mp hjILtB
        have hjIp : jI.toNat < P.p := Nat.lt_of_lt_of_le hjILt hg1p
        have hjIB : jI.toNat < betaWs.length := hbetaLen.symm ▸ hjIp
        fsteps_straight
        refine wp_grp_ld_beta jI hbetaNe hf0 rfl hjIB ?_; fsteps_straight
        refine head_wp_call rfl (hMulHi _ _ _ X fun _ _ => ?_); fsteps_straight
        refine head_wp_call rfl (hAddHi _ _ _ X fun usqI' _ => ?_); fsteps_straight
        have hj1 : (jI + 1#64).toNat = jI.toNat + 1 :=
          bv64_add1_toNat jI (nat_lt_pow64_add1 hjIp hpM)
        exact ihI (jI + 1#64, usqI', ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjILt)
          (by dsimp only; rw [hj1]; exact hjILt)
      · fsteps_straight
        refine head_wp_call rfl (hSqrtHi _ _ _ X fun unormHi _ => ?_); fsteps_straight
        refine wp_join0_same_unit (fun _ => ?_) (fun Jcont hJcont => ?_)
        · fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJbrk (jI, 0#64, tries, ()) trivial)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJbrk (jI, 0#64, tries, ()) trivial)
          fsteps_straight
          refine head_wp_call rfl (hDivLo _ _ _ X fun _ _ => ?_); fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun _ _ => ?_); fsteps_straight
          refine head_wp_call rfl (hDn _ _ _ X ?_); fsteps_straight
          have ht1 := bv32_add1_toNat_lt6 htLt
          exact ihtr (jI, _, tries + 1#32, ()) (by dsimp only; rw [ht1]; exact nat_sub_succ_lt htLt)
            (by dsimp only; rw [ht1]; exact htLt)
        · fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJcont)
          fsteps_straight
          refine wp_jnz_split (fun _ => by
            fsteps_straight; exact hJbrk (jI, scaleT, tries, ()) trivial)
            (fun _ => by fsteps_straight; exact hJcont)
  · fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJsc (0#64, ()) trivial)
    fsteps_straight; exact hJsc (_, ()) trivial

private theorem case5b_fused_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi scaleS : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5b : Cont [i64, f64]} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (_hbetaNe : betaPtr ≠ 0#64)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPresL : OutPres out0 outL)
    (hfL : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5b : ∀ (xs : Tup Val [i64, f64]) (mOut : Mem 64),
      Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R false xs.2.1 mOut →
      J5b xs mOut) :
    wp Γ Q X
      (case5bFusedSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi (J5b, ()) scaleS)
      ml := by
  unfold case5bFusedSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (jT, usqT, h2T, ()) ml2 =>
      g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
      ∃ out2, OutPres out0 out2 ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 R ml2 ∧
        (f64IsFinite usqT = true → f64IsFinite h2T = true →
          ∃ u c : RVec P.p,
            rangeSum g0.toNat jT.toNat (fun k => ratSq (u k)) ≤ f64ValRat usqT ∧
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jT.toNat →
              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jT.toNat c ≤ f64ValRat h2T))
    (fun (jT, _, _, ()) _ => g1.toNat - jT.toNat)
    (fun Jt hJt => ?_) (fun Jt (jT, usqT, h2T, ()) ml2 hinvT ihT => ?_)
  · fsteps_straight
    refine hJt (g0, 0#64, 0#64, ()) ml ⟨Nat.le_refl _, hg01, outL, hPresL, hfL, fun _ _ =>
      ⟨fun _ => 0, fun _ => 0, ?_, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩⟩
    · rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
    · rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
  rcases hinvT with ⟨hjGe, hjLe, out2, hPres2, hf2, hFusedInv⟩
  clear hfL
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : jT.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : jT.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    fsteps_straight
    refine wp_group_unit fun Jp hJp => ?_; fsteps_straight
    have hJpinf : ∀ outP mP, OutPres out0 outP →
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP → Jp () mP :=
      fun outP mP hP hfP => by apply hJp mP; fsteps_straight; exact hPinf outP mP hP hfP
    clear hJp
    refine wp_grp_ld_prob 3 ps.pX hf2 rfl (by decide) rfl ?_; fsteps_straight
    refine iv_dot_and_norm_grp_wp hDotNorm rfl hPres2 hf2 hVal hjp hthetaL
      fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
    fsteps_straight
    cases ok0
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out0' m0' hPres0' hf0'
    obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0' hNormCtx hS hX
      fun ok out3 m3 hPres3 hf3 hok => ?_
    clear hf2
    fsteps_straight
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out3 m3 hPres3 hf3
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    clear Jp hJpinf
    refine wp_grp_ld_out_f64 4 out3.tmp_lo hf3 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_grp_ld_out_f64 5 out3.tmp_hi hf3 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_join_same (ts := [f64]) (fun _ => True)
      (fun _ (sm, ()) _ => ?_) (fun Jsm hJsm => ?_)
    · fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun usqj hMulU => ?_); fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ X fun usqT' hAddU => ?_); fsteps_straight
      refine wp_grp_ld_out_f64 4 out3.tmp_lo hf3 rfl (by decide) rfl ?_; fsteps_straight
      refine head_wp_call rfl (hSubLo _ _ _ X fun wLo hwLo => ?_); fsteps_straight
      refine wp_grp_ld_out_f64 5 out3.tmp_hi hf3 rfl (by decide) rfl ?_; fsteps_straight
      refine head_wp_call rfl (hSubHi _ _ _ X fun wHi hwHi => ?_); fsteps_straight
      refine coord_conj_grp_wp hCoord rfl hf3 hVal hjp fun cj hcj => ?_
      fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ X fun h2T' hAddH => ?_); fsteps_straight
      have hj1 : (jT + 1#64).toNat = jT.toNat + 1 :=
        bv64_add1_toNat jT (nat_lt_pow64_add1 hjp hpM)
      refine ihT (jT + 1#64, usqT', h2T', ()) m3
        (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨by rw [hj1]; exact Nat.le_succ_of_le hjGe, by rw [hj1]; exact hjLt,
          out3, hPres3, hf3, ?_⟩
      rw [hj1]
      exact fused_sgl_step hjGe hjp hFusedInv hMulU hAddU
        (fun hcjF z hlo hhi => by
          obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
          obtain ⟨_, _, hwLoLe⟩ := hwLo hwLoF
          obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
          exact hcjBd _ z (rat_sub_bracket_lo hwLoLe hloLe) (rat_sub_bracket_hi hwHiGe hhiGe)
            hlo hhi) hAddH
    · fsteps_straight
      refine wp_grp_ld_prob 5 ps.pLamPos hf3 rfl (by decide) rfl ?_; fsteps_straight
      have hjLp : jT.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
      refine wp_grp_ld_lp jT hf3 rfl hjLp ?_; fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight
        refine wp_grp_ld_prob 5 ps.pLamPos hf3 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_grp_ld_lp jT hf3 rfl hjLp ?_; fsteps_straight
        exact hJsm (_, ()) trivial
      · fsteps_straight
        refine wp_group_1 fun Jsm2 hJsm2 => ?_; fsteps_straight
        refine wp_grp_ld_prob 6 ps.pLamNeg hf3 rfl (by decide) rfl ?_; fsteps_straight
        have hjLn : jT.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
        refine wp_grp_ld_ln jT hf3 rfl hjLn ?_; fsteps_straight
        refine wp_jnz_split (fun _ => ?_)
          (fun _ => by fsteps_straight; exact hJsm (0#64, ()) trivial)
        fsteps_straight
        refine wp_grp_ld_prob 6 ps.pLamNeg hf3 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_grp_ld_ln jT hf3 rfl hjLn ?_; fsteps_straight
        exact hJsm (_, ()) trivial
  · -- Exit Loop 5b.2 (`jT = g1`): `unorm_chk`
    have hjEq : jT.toNat = g1.toNat := bv64_eq_of_le_not_ult hjLe hGeB
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ X fun unormChk hSqrt => ?_); fsteps_straight
    refine wp_jnz_split (fun hunFinB => ?_) (fun _ => by
      fsteps_straight; exact hJ5b (jT, 0#64, ()) ml2 (case5_join_zero false hPres2 hf2))
    fsteps_straight
    refine wp_jnz_split (fun hunLeB => ?_) (fun _ => by
      fsteps_straight; exact hJ5b (jT, 0#64, ()) ml2 (case5_join_zero false hPres2 hf2))
    fsteps_straight
    refine wp_group_1 fun Jret hJret => ?_; fsteps_straight
    refine wp_jnz_split (fun hh2FinB => ?_) (fun _ => by
      fsteps_straight; exact hPinf out2 ml2 hPres2 hf2)
    fsteps_straight
    refine hQflat h2T out2 ml2 hPres2 hf2 fun hh2F => ?_
    have hunF := (f64IsFinite_iff_expMask unormChk).mpr (bne_iff_ne.mp hunFinB)
    have hunLe : f64ValRat unormChk ≤ P.gWeight gF := by
      rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp hunLeB
    obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
    obtain ⟨u, c, husq, hc, hsum⟩ := hFusedInv husqF hh2F
    rw [hg0Eq, hjEq, hg1Eq] at husq hsum
    have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
    exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl
      (Rat.le_trans husq (Rat.le_trans husqLe hsqGw))
      (fun k hk1 hk2 => hc k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2)) hsum

private theorem case5b_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi bnorm2 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (_hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hF : fcmpLeaf .gt .d bnorm2 0#64 = false)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X
      (case5bSglSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi (J5, ())) mem := by
  unfold case5bSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jS, _, ()) ml => jS.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (fun (jS, _, ()) _ => g1.toNat - jS.toNat)
    (fun Js hJs => by fsteps_straight; exact hJs (g0, 0#64, ()) mem ⟨hg01, out0, hPres0, hf0⟩)
    (fun Js (jS, smSq, ()) ml hinvS ihS => ?_)
  rcases hinvS with ⟨hjSLe, outL, hPresL, hfL⟩
  clear hf0
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun _ => ?_)
  · have hjLt : jS.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : jS.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    fsteps_straight
    refine wp_group_unit fun Jp hJp => ?_; fsteps_straight
    have hJpinf : ∀ outP mP, OutPres out0 outP →
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP → Jp () mP :=
      fun outP mP hP hfP => by apply hJp mP; fsteps_straight; exact hPinf outP mP hP hfP
    clear hJp
    refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_; fsteps_straight
    refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
      fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
    fsteps_straight
    cases ok0
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out0' m0' hPres0' hf0'
    obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0' hNormCtx hS hX
      fun ok out1 m1 hPres1 hf1 _ => ?_
    clear hfL
    fsteps_straight
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJpinf out1 m1 hPres1 hf1
    refine wp_jnz_t rfl ?_; fsteps_straight
    clear Jp hJpinf
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_join_same (ts := [f64]) (fun _ => True)
      (fun _ (sm, ()) _ => ?_) (fun Jsm hJsm => ?_)
    · fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun _ _ => ?_); fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ X fun smSq' _ => ?_); fsteps_straight
      have hj1 : (jS + 1#64).toNat = jS.toNat + 1 :=
        bv64_add1_toNat jS (nat_lt_pow64_add1 hjp hpM)
      exact ihS (jS + 1#64, smSq', ()) m1 (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨by rw [hj1]; exact hjLt, out1, hPres1, hf1⟩
    · fsteps_straight
      refine wp_grp_ld_prob 5 ps.pLamPos hf1 rfl (by decide) rfl ?_; fsteps_straight
      have hjLp : jS.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
      refine wp_grp_ld_lp jS hf1 rfl hjLp ?_; fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight
        refine wp_grp_ld_prob 5 ps.pLamPos hf1 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_grp_ld_lp jS hf1 rfl hjLp ?_; fsteps_straight
        exact hJsm (_, ()) trivial
      · fsteps_straight
        refine wp_group_1 fun Jsm2 hJsm2 => ?_; fsteps_straight
        refine wp_grp_ld_prob 6 ps.pLamNeg hf1 rfl (by decide) rfl ?_; fsteps_straight
        have hjLn : jS.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
        refine wp_grp_ld_ln jS hf1 rfl hjLn ?_; fsteps_straight
        refine wp_jnz_split (fun _ => ?_)
          (fun _ => by fsteps_straight; exact hJsm (0#64, ()) trivial)
        fsteps_straight
        refine wp_grp_ld_prob 6 ps.pLamNeg hf1 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_grp_ld_ln jS hf1 rfl hjLn ?_; fsteps_straight
        exact hJsm (_, ()) trivial
  · -- Exit Loop 5b.1: `sm_norm = f64_sqrt_hi(sm_sq)`
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ X fun smNorm _ => ?_); fsteps_straight
    refine wp_join_group (ts := [i64, f64])
      (fun (_, scaleOut, _) mOut =>
        Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R false scaleOut mOut)
      (fun _ xs mOut hInv => by fsteps_straight; exact hJ5 xs mOut (hF.symm ▸ hInv))
      (fun J5b hJ5b => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by
      fsteps_straight; exact hJ5b (jS, 0#64, ()) ml (case5_join_zero false hPresL hfL))
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by
      fsteps_straight; exact hJ5b (jS, 0#64, ()) ml (case5_join_zero false hPresL hfL))
    fsteps_straight
    refine wp_join_same (ts := [f64]) (fun _ => True)
      (fun _ (scaleS, ()) _ => ?_) (fun Jsc hJsc => ?_)
    · fsplit_wp (case5b_fused_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDotNorm hEncPair
        hCoord hVal hbetaNe hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hNormCtx hPresL hfL
        hQflat hPinf)
      exact hJ5b
    · fsteps_straight
      refine wp_jnz_split
        (fun _ => by fsteps_straight; exact hJsc (0x3FF0000000000000#64, ()) trivial)
        (fun _ => ?_)
      fsteps_straight
      refine head_wp_call rfl (hDivLo _ _ _ X fun _ _ => ?_); fsteps_straight
      refine head_wp_call rfl (hDn _ _ _ X ?_); fsteps_straight
      exact hJsc (_, ()) trivial

private theorem case5_gen_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X
      (case5GenSglSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi) mem := by
  unfold case5GenSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat)
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J50 hJ50 => by fsteps_straight; exact hJ50 (0#64, g0, ()) hg01)
    (fun J50 (bnorm2, j, ()) hj50Le ih50 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun _ => ?_)
  · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjB : j.toNat < betaWs.length := hbetaLen.symm ▸ hjp
    fsteps_straight
    refine wp_grp_ld_beta j hbetaNe hf0 rfl hjB ?_; fsteps_straight
    refine wp_grp_ld_beta j hbetaNe hf0 rfl hjB ?_; fsteps_straight
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (nat_lt_pow64_add1 hjp hpM)
    exact ih50 (_, j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      (by dsimp only; rw [hj1]; exact hjLt)
  · fsteps_straight
    refine wp_join_group (ts := [i64, f64])
      (fun (jJ, scaleJ, _) mJ =>
        Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) scaleJ mJ)
      (fun _ (jJ, scaleJ, _) mJ hJ5 =>
        by fsplit_wp (case5_loop12_wp hAddHi hSubLo hSubHi hDotNorm hEncPair hCoord hVal
          hbetaNe hbetaLen hthetaL hg0Eq hg1Eq hKindSgl hNormCtx hJ5 hQflat hPinf))
      (fun J5 hJ5 => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hT => ?_) (fun hF => ?_)
    · fsplit_wp (case5a_sgl_wp (bnorm2 := bnorm2) hDn hAddHi hMulLo hMulHi
        hDivLo hSqrtHi hbetaNe hbetaLen hg0Eq hg1Eq hgwF hgwV hT hPres0 hf0)
      exact hJ5
    · fsplit_wp (case5b_sgl_wp hDn hAddHi hSubLo hSubHi hMulHi hDivLo hSqrtHi
        hDotNorm hEncPair hCoord hVal hbetaNe hbetaLen hthetaL hg0Eq hg1Eq
        hKindSgl hgwF hgwV hF hNormCtx hPres0 hf0 hQflat hPinf)
      exact hJ5

/-! ## 4. Dispatch & Header Direct WP Proofs -/

private theorem bwen_group_conj_dispatch_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr tauHi g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    {kCase1 : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    {kCase23 : Val f64 → Val f64 → Val f64 → Val .bool → Expr Val Cont [f64]}
    {kCase4 : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    {kCase5 : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hTauNN : 0 ≤ f64ValRat tauHi)
    (hTauSq : normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind gF))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hK1 : ∀ etaN inv1mcHi ctHi,
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      (P.gKind gF = .bwen ∨ P.gWeight gF = 0) →
      wp Γ Q X (kCase1 etaN inv1mcHi ctHi) mem)
    (hK23 : ∀ etaN inv1mcHi ctHi (isPure : Bool),
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      P.gKind gF = .elitist → 0 < P.gWeight gF →
      wp Γ Q X (kCase23 etaN inv1mcHi ctHi isPure) mem)
    (hK4 : ∀ etaN inv1mcHi ctHi,
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      P.gKind gF = .groupSgl →
      wp Γ Q X (kCase4 etaN inv1mcHi ctHi) mem)
    (hK5 : ∀ etaN inv1mcHi ctHi,
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      P.gKind gF = .groupSgl → betaPtr ≠ 0#64 →
      wp Γ Q X (kCase5 etaN inv1mcHi ctHi) mem) :
    wp Γ Q X
      (dispatchSlice probPtr betaPtr tauHi ps.n g0 g1 kd gw kCase1 kCase23 kCase4 kCase5) mem := by
  unfold dispatchSlice
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun nuHi hNuHi => ?_); fsteps_straight
  refine head_wp_call rfl (hSubLo _ _ _ X fun denomLo hDenomLo => ?_); fsteps_straight
  refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf out0 mem hPres0 hf0)
    fun Jb1 hJb1 => ?_
  fsteps_straight
  refine wp_jnz_split (fun hdenFinB => ?_) (fun _ => by fsteps_straight; exact hJb1)
  fsteps_straight
  refine wp_jnz_split (fun hdenGtB => ?_) (fun _ => by fsteps_straight; exact hJb1)
  clear Jb1 hJb1; fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ X fun coeffHi hCoeffHi => ?_); fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun nEtaHi hNEtaHi => ?_); fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ X fun etaN hEtaN => ?_); fsteps_straight
  refine head_wp_call rfl (hSubLo _ _ _ X fun oneMcLo hOneMcLo => ?_); fsteps_straight
  refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf out0 mem hPres0 hf0)
    fun Jb2 hJb2 => ?_
  fsteps_straight
  refine wp_jnz_split (fun homcFinB => ?_) (fun _ => by fsteps_straight; exact hJb2)
  fsteps_straight
  refine wp_jnz_split (fun homcGtB => ?_) (fun _ => by fsteps_straight; exact hJb2)
  clear Jb2 hJb2; fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ X fun inv1mcHi hInv1mcHi => ?_); fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun ctHi hCtHi => ?_); fsteps_straight
  refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf out0 mem hPres0 hf0)
    fun Jb3 hJb3 => ?_
  fsteps_straight
  refine wp_jnz_split (fun hinvFinB => ?_) (fun _ => by fsteps_straight; exact hJb3)
  fsteps_straight
  refine wp_jnz_split (fun hetaFinB => ?_) (fun _ => by fsteps_straight; exact hJb3)
  fsteps_straight
  refine wp_jnz_split (fun hctFinB => ?_) (fun _ => by fsteps_straight; exact hJb3)
  clear Jb3 hJb3; fsteps_straight
  have hdenF := (f64IsFinite_iff_expMask denomLo).mpr (bne_iff_ne.mp hdenFinB)
  have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenGtB
  have homcF := (f64IsFinite_iff_expMask oneMcLo).mpr (bne_iff_ne.mp homcFinB)
  have homcPos : 0 < f64ValRat oneMcLo := (fcmpLeaf_gt_zero_iff homcF).mp homcGtB
  have hinvF := (f64IsFinite_iff_expMask inv1mcHi).mpr (bne_iff_ne.mp hinvFinB)
  have hetaNF : f64IsFinite etaN = true :=
    (f64IsFinite_iff_expMask etaN).mpr (bne_iff_ne.mp hetaFinB)
  have hctF : f64IsFinite ctHi = true := (f64IsFinite_iff_expMask ctHi).mpr (bne_iff_ne.mp hctFinB)
  have hOne : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  have hUVal : f64ValRat (4368491638549381120 : BitVec 64) = u64 := f64ValRat_u64
  have hEtaVal : f64ValRat (1 : BitVec 64) = 2 * eta64 := f64ValRat_ivEta
  obtain ⟨_, hnuF, hdenLe⟩ := hDenomLo hdenF; dsimp only [Arg.val] at hdenLe; rw [hOne] at hdenLe
  obtain ⟨hcoeffF, _, hctLe⟩ := hCtHi hctF; dsimp only [Arg.val] at hctLe
  obtain ⟨_, _, _, hinvLe⟩ := hInv1mcHi hinvF; dsimp only [Arg.val] at hinvLe; rw [hOne] at hinvLe
  obtain ⟨_, _, homcLe⟩ := hOneMcLo homcF; dsimp only [Arg.val] at homcLe; rw [hOne] at homcLe
  obtain ⟨_, _, _, hcoeffLe⟩ := hCoeffHi hcoeffF; dsimp only [Arg.val] at hcoeffLe
  obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF; dsimp only [Arg.val] at hetaNLe
  obtain ⟨_, _, hnuLe⟩ := hNuHi hnuF; dsimp only [Arg.val] at hnuLe
  obtain ⟨_, _, hnEtaLe⟩ := hNEtaHi hnEtaF; dsimp only [Arg.val] at hnEtaLe
  have hn53 : ps.n.toNat < 2 ^ 53 := Nat.lt_of_le_of_lt (hPn.symm ▸ hnM) (by decide)
  have hnf := uitofp64_exact_lt_2_53 ps.n.toNat hn53
  have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
  have hnuBd : (P.n : Rat) * u64 ≤ f64ValRat nuHi := by rw [← hnfV, ← hUVal]; exact hnuLe
  have hnEtaBd : (P.n : Rat) * eta64 ≤ f64ValRat nEtaHi := by
    rw [hnfV, hEtaVal] at hnEtaLe
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
    grind
  have hetaNBd : ((P.n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN := by
    have hdiv := Rat.mul_le_mul_of_nonneg_right hnEtaBd
      (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
    have he1 : ((P.n : Rat) * eta64) * (1 / f64ValRat denomLo) =
        ((P.n : Rat) * eta64) / f64ValRat denomLo := by grind
    have he2 : f64ValRat nEtaHi * (1 / f64ValRat denomLo) =
        f64ValRat nEtaHi / f64ValRat denomLo := by grind
    grind
  have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
    Rat.le_trans (rat_div_nonneg (a := (1 : Rat)) (by decide) homcPos) hinvLe
  have hcoeffNN : 0 ≤ f64ValRat coeffHi := by
    have h1 : 0 ≤ f64ValRat nuHi :=
      Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuBd
    exact Rat.le_trans (rat_div_nonneg h1 hdenPos) hcoeffLe
  have hctNN : 0 ≤ f64ValRat ctHi := Rat.le_trans (Rat.mul_nonneg hcoeffNN hTauNN) hctLe
  have hNormCtx : NormDotCtx P.n θ inv1mcHi ctHi etaN :=
    ⟨nuHi, denomLo, coeffHi, oneMcLo, tauHi, hnuBd, hdenLe, hdenPos,
      hcoeffLe, hetaNBd, homcLe, homcPos, hinvLe, hinvNN, hTauNN, hTauSq, hctLe, hctNN⟩
  -- Case 1: `kd == BWEN_KIND_BWEN || gw == 0.0`
  refine wp_join0_same (P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (fun _ hBwenOrZero => hK1 etaN inv1mcHi ctHi hNormCtx hBwenOrZero)
    (fun Jc1 hJc1 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hkd0B => ?_) (fun hkdNe0B => ?_)
  · fsteps_straight; apply hJc1
    left; have hkd0 : kd = 0#32 := beq_iff_eq.mp hkd0B
    rw [hkd0] at hkdDec; unfold decodeBlockKind at hkdDec
    exact (Option.some.inj hkdDec).symm
  fsteps_straight
  refine wp_jnz_split (fun hgw0B => ?_) (fun hgwNe0B => ?_)
  · fsteps_straight; apply hJc1
    right; rw [← hgwV]; exact (fcmpLeaf_eq_zero_iff hgwF).mp hgw0B
  clear Jc1 hJc1
  have hkdNe0 : kd ≠ 0#32 := ne_of_beq_false hkdNe0B
  have hgwNe0 : f64ValRat gw ≠ 0 := fun h0 => by
    have ht := (fcmpLeaf_eq_zero_iff hgwF).mpr h0
    change fcmpLeaf .eq .d gw 0#64 = false at hgwNe0B
    rw [ht] at hgwNe0B; exact Bool.noConfusion hgwNe0B
  have hgwPos : 0 < P.gWeight gF := by
    have := P.hgWeight gF; rw [← hgwV] at this ⊢; grind
  fsteps_straight
  refine grp_is_pure_wp hPure rfl hf0 hVal hg01 hg1p fun isPure => ?_
  fsteps_straight
  refine wp_jnz_split (fun hkd1B => ?_) (fun hkdNe1B => ?_)
  · have hKindEl : P.gKind gF = .elitist := by
      have hkd1 : kd = 1#32 := beq_iff_eq.mp hkd1B
      rw [hkd1] at hkdDec; unfold decodeBlockKind at hkdDec
      exact (Option.some.inj hkdDec).symm
    exact hK23 etaN inv1mcHi ctHi isPure hNormCtx hKindEl hgwPos
  · have hKindSgl : P.gKind gF = .groupSgl := by
      have hkdNe1 : kd ≠ 1#32 := ne_of_beq_false hkdNe1B
      have hkd0 : kd.toNat ≠ 0 := fun h => hkdNe0 (BitVec.eq_of_toNat_eq h)
      have hkd1 : kd.toNat ≠ 1 := fun h => hkdNe1 (BitVec.eq_of_toNat_eq h)
      unfold decodeBlockKind at hkdDec
      cases hk : kd.toNat with
      | zero => exact absurd hk hkd0
      | succ n =>
        cases n with
        | zero => exact absurd hk hkd1
        | succ m =>
          cases m with
          | zero => rw [hk] at hkdDec; exact (Option.some.inj hkdDec).symm
          | succ _ => rw [hk] at hkdDec; cases hkdDec
    fsteps_straight
    refine wp_join0_same_unit (fun _ => hK4 etaN inv1mcHi ctHi hNormCtx hKindSgl)
      fun Jc4 hJc4 => ?_
    fsteps_straight
    cases isPure
    · refine wp_jnz_f rfl ?_; fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJc4)
        (fun hbetaNeB => hK5 etaN inv1mcHi ctHi hNormCtx hKindSgl (ne_of_beq_false hbetaNeB))
    · refine wp_jnz_t rfl ?_; fsteps_straight; exact hJc4

private theorem bwen_group_conj_header_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    {kAfter : Val i64 → Val i64 → Val i64 → Val i32 → Val f64 → Expr Val Cont [f64]}
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) (hgF : gF = ⟨g.toNat, hg⟩)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hK : ∀ g0 g1 kd gw,
      g0.toNat = P.g0 gF → g1.toNat = P.g1 gF →
      decodeBlockKind kd.toNat = some (P.gKind gF) →
      f64IsFinite gw = true → f64ValRat gw = P.gWeight gF →
      wp Γ Q X (kAfter ps.n g0 g1 kd gw) mem) :
    wp Γ Q X (headerSlice probPtr g kAfter) mem := by
  subst hgF
  unfold headerSlice
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngP : P.ng ≤ P.p := P.hng
  have hg0E := valid_grp_g0 hVal hg
  have hg1E := valid_grp_g1 hVal hg
  have hgkE := valid_grp_kind_w hVal hg
  fsteps_straight
  refine wp_grp_ld_prob 0 ps.n hf0 (by simp) (by decide) rfl ?_; fsteps_straight
  -- Join 1: `g0 = bwen_grp_start(prob, g)`
  refine wp_join_same (ts := [i64]) (fun (g0, ()) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    (fun _ (g0, ()) hg0 => ?_) (fun Jg0 hJg0 => ?_)
  · -- Join 2: `g1 = bwen_grp_end(prob, g)`
    fsteps_straight
    refine wp_join_same (ts := [i64]) (fun (g1, ()) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
      (fun _ (g1, ()) hg1 => ?_) (fun Jg1 hJg1 => ?_)
    · -- Join 3: `kd = bwen_grp_kind(prob, g)`
      fsteps_straight
      refine wp_join_same (ts := [i32])
        (fun (kd, ()) => decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hg⟩))
        (fun _ (kd, ()) hkd => ?_) (fun Jkd hJkd => ?_)
      · -- Join 4: `gw = bwen_grp_weight(prob, g)`
        fsteps_straight
        refine wp_join_same (ts := [f64])
          (fun (gw, ()) => f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
          (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => hK g0 g1 kd gw hg0 hg1 hkd hgwF hgwV)
          (fun Jgw hJgw => ?_)
        fsteps_straight
        refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
        · fsteps_straight
          have h0 : ps.nGroups = 0#64 := beq_iff_eq.mp h0B
          exact hJgw (0#64, ()) ⟨f64IsFinite_zero, by rw [f64ValRat_zero, (hgkE.1 h0).2]⟩
        · have hne : ps.nGroups ≠ 0#64 := ne_of_beq_false hneB
          have hPos := grpFlat_split_grp_pos hf0 hne
          have ⟨_, hgwL, _, hgwF, hgwV⟩ := hgkE.2 hne
          fsteps_straight
          refine wp_grp_ld_prob 12 ps.pGroupW hf0 rfl (by decide) rfl ?_; fsteps_straight
          refine wp_ld_f64_arr ps.pGroupW pb.gWws g (fperm% hPos) rfl hgwL ?_; fsteps_straight
          apply hJgw
          rw [getElem_eq_getD pb.gWws 0#64 hgwL rfl]; exact ⟨hgwF, hgwV⟩
      · -- Entry for `kd`
        fsteps_straight
        refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
        · fsteps_straight
          have h0 : ps.nGroups = 0#64 := beq_iff_eq.mp h0B
          apply hJkd; rw [(hgkE.1 h0).1]; rfl
        · have hne : ps.nGroups ≠ 0#64 := ne_of_beq_false hneB
          have hPos := grpFlat_split_grp_pos hf0 hne
          have ⟨hgkL, _, hgkD, _, _⟩ := hgkE.2 hne
          fsteps_straight
          refine wp_grp_ld_prob 11 ps.pGroupKind hf0 rfl (by decide) rfl ?_; fsteps_straight
          refine wp_ld_i32_arr ps.pGroupKind pb.gKindWs g (fperm% hPos) rfl hgkL ?_; fsteps_straight
          apply hJkd; rw [getElem_eq_getD pb.gKindWs 0#32 hgkL rfl]; exact hgkD
    · -- Entry for `g1`
      fsteps_straight
      refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
      · fsteps_straight
        refine wp_grp_ld_prob 1 ps.p hf0 rfl (by decide) rfl ?_; fsteps_straight
        have h0 : ps.nGroups = 0#64 := beq_iff_eq.mp h0B
        exact hJg1 (ps.p, ()) (hg1E.1 h0).symm
      · have hne : ps.nGroups ≠ 0#64 := ne_of_beq_false hneB
        have hPos := grpFlat_split_grp_pos hf0 hne
        have ⟨hgpL, hgpV⟩ := hg1E.2 hne
        have hPpos := valid_ng_pos hVal hne
        have hglt : g.toNat < P.ng := effNg_eq_of_pos hPpos ▸ hg
        have hg1N : (g + 1#64).toNat = g.toNat + 1 :=
          bv64_add1_toNat g (nat_lt_pow64_add1 (Nat.lt_of_lt_of_le hglt hngP) hpM)
        fsteps_straight
        refine wp_grp_ld_prob 10 ps.pGroupPtr hf0 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_ld_i32_arr ps.pGroupPtr pb.gPtrWs (g + 1#64) (fperm% hPos) rfl
          (hg1N.symm ▸ hgpL) ?_; fsteps_straight
        apply hJg1; dsimp only
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (hg1N.symm ▸ hgpL) hg1N]
        exact hgpV
  · -- Entry for `g0`
    fsteps_straight
    refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
    · fsteps_straight
      have h0 : ps.nGroups = 0#64 := beq_iff_eq.mp h0B
      exact hJg0 (0#64, ()) (hg0E.1 h0).symm
    · have hne : ps.nGroups ≠ 0#64 := ne_of_beq_false hneB
      have hPos := grpFlat_split_grp_pos hf0 hne
      have ⟨hgpL, hgpV⟩ := hg0E.2 hne
      fsteps_straight
      refine wp_grp_ld_prob 10 ps.pGroupPtr hf0 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_ld_i32_arr ps.pGroupPtr pb.gPtrWs g (fperm% hPos) rfl hgpL ?_; fsteps_straight
      apply hJg0; dsimp only
      rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgpL rfl]; exact hgpV

/-- `bwen_group_conj_hi` satisfies `bwenGroupConjHiSpec` across all 5 Tier-1/Tier-2 cases. -/
public theorem bwen_group_conj_hi_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenGroupConjHiSpec xs m Q X → Func.wp Γ bwen_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, thetaWs, out0, R, hm, hVal, hbetaL, hthetaL, _hthetaFin,
      _hTauF, hTauNN, hTauSq, hg, hQ⟩
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R :=
    fun r outL ml hPr hf hB =>
      hQ r outL ml ⟨hPr.1, hPr.2.1, hPr.2.2.1, hPr.2.2.2.1, hPr.2.2.2.2.1,
        hPr.2.2.2.2.2.1, hPr.2.2.2.2.2.2, mem_of_grpFlat hf⟩ hB
  have hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R :=
    fun outL ml hPr hf =>
      hQflat ivPInfBits outL ml hPr hf fun hfin => by rw [f64IsFinite_pinf] at hfin; cases hfin
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem :=
    grpFlat_of_mem hm
  refine func_wp_eq (headerSlice_eq probPtr g betaPtr thetaPtr outPtr tauHi) ?_
  refine bwen_group_conj_header_wp hVal hg rfl hf0
    fun g0 g1 kd gw hg0Eq hg1Eq hkdDec hgwF hgwV => ?_
  change wp Γ Q X
    (bwenGroupConjAfterHeaderSub probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw) mem
  rw [dispatchSlice_eq probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw]
  refine bwen_group_conj_dispatch_wp hSubLo hMulHi hDivHi hPure hVal hTauNN hTauSq
    hg0Eq hg1Eq hkdDec hgwF hgwV hPres0 hf0 hPinf ?_ ?_ ?_ ?_
  · intro etaN inv1mcHi ctHi hNormCtx hBwenOrZero
    exact case1_bwen_wp hAddHi hDot hDotNorm hEncPair hCoord hVal hthetaL
      hg0Eq hg1Eq hBwenOrZero hNormCtx hPres0 hf0 hQflat hPinf
  · intro etaN inv1mcHi ctHi isPure hNormCtx hKindEl hgwPos
    exact case2_3_elitist_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi hDotNorm hEncPair hCoord
      hVal hbetaL hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hNormCtx hPres0 hf0 hQflat hPinf
  · intro etaN inv1mcHi ctHi hNormCtx hKindSgl
    exact case4_pure_sgl_wp hAddHi hSubHi hMulHi hSqrtHi hDotNorm hEncPair hVal hthetaL
      hg0Eq hg1Eq hKindSgl hgwF hgwV hNormCtx hPres0 hf0 hQflat hPinf
  · intro etaN inv1mcHi ctHi hNormCtx hKindSgl hbetaNe
    exact case5_gen_sgl_wp hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hSqrtHi hDotNorm
      hEncPair hCoord hVal hbetaNe (hbetaL hbetaNe) hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV
      hNormCtx hPres0 hf0 hQflat hPinf

#assert_std3 bwen_group_conj_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
