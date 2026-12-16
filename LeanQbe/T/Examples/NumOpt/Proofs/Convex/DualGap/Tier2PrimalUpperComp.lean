/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalUpperMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalRegComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2PrimalUpperComp`: Tier-2 `bwen_primal_upper` Completeness (`<= std3`)

Proves `bwen_primal_upper_t2_comp_wp` against `bwenPrimalUpperT2CompSpec` (zero `maxHeartbeats`
overrides, zero `sorry`), reusing `PrimalComp.bwen_primal_upper_comp_wp_cont` verbatim for the
vectorized residual + fit phase and certifying the Tier-2 `BWEN` + `ELITIST` + `GROUP_SGL`
regularizer loop in `puRegSub`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private c0_subexpr! puGrpInnerT2Sub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! puGrpExitT2Sub from puGrpInnerT2Sub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puGrpRidgeAccT2Sub from puGrpInnerT2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! puGrpAccT2Sub from puGrpRidgeAccT2Sub at
  [to_group, body 0]

private c0_subexpr! puGrpL1NegT2Sub from puGrpInnerT2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_group, body 0]

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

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

private theorem bv64_add1_max {j : BitVec 64} {n : Nat} (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) :
    (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_right c h1) (rat_add_le_left b h2)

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

private theorem wp_pu_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (by unfold PuMem at hm; exact fperm% hm), hk⟩

private theorem wp_pu_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = betaPtr + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 betaPtr j)) ▸
      loadVal_array64 hj (by unfold PuMem at hm; exact fperm% hm), hk⟩

private theorem wp_pu_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamPos j)) ▸
      loadVal_array64 hj (by unfold PuMem at hm; exact fperm% hm), hk⟩

private theorem wp_pu_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamNeg j)) ▸
      loadVal_array64 hj (by unfold PuMem at hm; exact fperm% hm), hk⟩

private theorem wp_pu_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pRho j)) ▸
      loadVal_array64 hj (by unfold PuMem at hm; exact fperm% hm), hk⟩

private theorem puMem_grp_pos {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R)) m := by
  unfold PuMem at hm; simp only [hne, ↓reduceIte] at hm; exact fperm% hm

private theorem wp_pu_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (idx : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupPtr + idx * 4#64)
    (hi : idx.toNat < pb.gPtrWs.length) (hk : wp Γ Q X (k (pb.gPtrWs[idx.toNat]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gPtrWs[idx.toNat]'hi, (ha.trans (bv64_addr_idx4 ps.pGroupPtr idx)) ▸
    loadVal_array (t := i32) (by decide) hi (fperm% (puMem_grp_pos hm hne)), hk⟩

private theorem wp_pu_ld_gKind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupKind + g * 4#64)
    (hg : g.toNat < pb.gKindWs.length) (hk : wp Γ Q X (k (pb.gKindWs[g.toNat]'hg)) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gKindWs[g.toNat]'hg, (ha.trans (bv64_addr_idx4 ps.pGroupKind g)) ▸
    loadVal_array (t := i32) (by decide) hg (fperm% (puMem_grp_pos hm hne)), hk⟩

private theorem wp_pu_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupW + g * 8#64)
    (hg : g.toNat < pb.gWws.length) (hk : wp Γ Q X (k (pb.gWws[g.toNat]'hg)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.gWws[g.toNat]'hg, (ha.trans (bv64_addr_idx8 ps.pGroupW g)) ▸
    loadVal_array64 hg (fperm% (puMem_grp_pos hm hne)), hk⟩

private theorem store_f64_arr64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem wp_pu_st_out_phi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * 1))
    (hk : ∀ m', PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m := by
  unfold PuMem at hm
  have hmOut : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ _) m := fperm% hm
  obtain ⟨hok, hst⟩ := store_f64_arr64 (i := 1) v.val (by dsimp only [List.length]; decide) hmOut
  refine ⟨ha ▸ hok, hk _ ?_⟩
  unfold PuMem; exact fperm% (ha ▸ hst)

/-! ## 2. Tier-2 Inner-Block & Full Regularizer WP (`pu_grp_inner_t2_comp_wp`, `pu_reg_t2_comp_wp`)
-/

private theorem finSum_prefix_step_t2 {m : Nat} (g : Nat) (hg : g < m)
    (f1 f2 : Fin m → Rat) (hEq : ∀ k : Fin m, k.val < g → f1 k = f2 k) :
    finSum (fun k : Fin m => if k.val < g + 1 then f2 k else 0) =
      finSum (fun k : Fin m => if k.val < g then f1 k else 0) + f2 ⟨g, hg⟩ := by
  have hc := finSum_add
    (fun k : Fin m => if k.val < g then f1 k else 0)
    (fun k : Fin m => if k = ⟨g, hg⟩ then f2 ⟨g, hg⟩ else 0)
  rw [finSum_ite_eq] at hc; rw [← hc]
  refine finSum_congr fun k => ?_
  by_cases hlt : k.val < g
  · have hne : k ≠ ⟨g, hg⟩ := fun h => by rw [h] at hlt; exact Nat.lt_irrefl g hlt
    simp only [hlt, hne, Nat.lt_succ_of_lt hlt, ↓reduceIte, hEq k hlt, Rat.add_zero]
  · by_cases heq : k = ⟨g, hg⟩
    · subst heq; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Rat.zero_add]
    · have hneV : k.val ≠ g := fun h => heq (Fin.ext h)
      have hnot1 : ¬(k.val < g + 1) :=
        fun h => hneV (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
      simp only [hlt, heq, hnot1, ↓reduceIte, Rat.add_zero]

private theorem pu_grp_exit_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {reg_hi g gw j5a regC l1Hi l2sqHi : BitVec 64} {kd : BitVec 32}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hBoxFeas : P.BoxFeas β) (hgLt : g.toNat < P.effNg)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregF : f64IsFinite regC = true) (hl1F : f64IsFinite l1Hi = true) (hl2F : f64IsFinite l2sqHi =
      true)
    (hregCNN : 0 ≤ f64ValRat regC) (hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hregLo : f64ValRat reg_hi + rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩)
      (fun c => P.penCoord c (β c)) ≤ f64ValRat regC)
    (hregUb : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
      f64ValRat regC ≤
        finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
        rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => P.penCoord c (β c)) +
        (P.g1 ⟨g.toNat,
          hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (g.toNat : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64))
    (hl1Inv : kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => (β c).abs) ≤ f64ValRat l1Hi ∧
      f64ValRat l1Hi ≤ rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => (β c).abs) +
        ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) *
          (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64))
    (hl2Inv : kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c =>
        ratSq (β c)) ≤ f64ValRat l2sqHi ∧
      f64ValRat l2sqHi ≤
        (1 + 16 * ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) * u64) *
          rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => ratSq (β c)) +
        16 * ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) * eta64)
    (hregSnd0 : ∃ sβ : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g.toNat →
        0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
      finSum (fun k : Fin P.effNg =>
        if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤ f64ValRat reg_hi)
    (hJ5 : ∀ (j5' regAfter : BitVec 64),
      f64IsFinite regAfter = true →
      (∃ sβ' : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat + 1 →
          0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ' k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then P.blockPen k β (sβ' k) else 0) ≤
          f64ValRat regAfter) →
      (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat regAfter ≤
          finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then P.blockPen k β (s' k) else 0) +
          (P.g1 ⟨g.toNat,
            hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
          ((g.toNat + 1 : Nat) : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
            128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) →
      J5 (j5', regAfter, g + 1#64, ()) m3) :
    wp Γ Q X (puGrpExitT2Sub (J5, ()) g kd gw j5a regC l1Hi l2sqHi) m3 := by
  unfold puGrpExitT2Sub
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  let Ecoord := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
  let Eblk :=
    128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
  let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
  have hTightNB := t2_tight_normBounds β
  have hsmall := t2_reg_err_small T2
  have hElIff : kd = 1#32 → P.gKind gF = .elitist := fun h => by
    rw [h] at hkdDec; unfold decodeBlockKind at hkdDec; exact (Option.some.inj hkdDec).symm
  have hSglIff : kd = 2#32 → P.gKind gF = .groupSgl := fun h => by
    rw [h] at hkdDec; unfold decodeBlockKind at hkdDec; exact (Option.some.inj hkdDec).symm
  have hBwOf : kd ≠ 1#32 → kd ≠ 2#32 → P.gKind gF = .bwen := fun h1 h2 => by
    unfold decodeBlockKind at hkdDec
    have h1' : kd.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
    have h2' : kd.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
    cases hkd : kd.toNat with
    | zero => rw [hkd] at hkdDec; exact (Option.some.inj hkdDec).symm
    | succ k => cases k with
      | zero => exact absurd hkd h1'
      | succ k' => cases k' with
        | zero => exact absurd hkd h2'
        | succ _ => rw [hkd] at hkdDec; simp at hkdDec
  let P_blk (regAfter : BitVec 64) : Prop :=
    f64IsFinite regAfter = true ∧
    (∃ s_g : Rat, 0 ≤ s_g ∧ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat reg_hi + P.blockPen gF β s_g ≤ f64ValRat regAfter) ∧
    (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
      f64ValRat regAfter ≤
        finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then P.blockPen k β (s' k) else 0) +
        (P.g1 gF : Rat) * Ecoord + ((g.toNat + 1 : Nat) : Rat) * Eblk)
  have hBlkNone : (P.gKind gF = .bwen ∨ P.gWeight gF = 0) → P_blk regC := fun hcond => by
    have hbpEq : ∀ s : Rat, P.blockPen gF β s =
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) := fun s => by
      unfold UnifiedProb.blockPen
      rcases hcond with hbw | hgw0
      · rw [hbw]
      · cases P.gKind gF <;>
          simp only [hgw0, Rat.div_def, Rat.zero_mul, Rat.add_zero]
    refine ⟨hregF, ⟨sTight gF, (hTightNB gF).1, (hTightNB gF).2,
      (hbpEq (sTight gF)).symm ▸ hregLo⟩, fun s' hs' => ?_⟩
    have hstep := finSum_prefix_step_t2 g.toNat hgLt
      (fun k => P.blockPen k β (s' k)) (fun k => P.blockPen k β (s' k)) (fun _ _ => rfl)
    have h := hregUb s' hs'
    have hgCast : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 := Rat.natCast_add _ _
    rw [hstep, hbpEq (s' gF), hgCast, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]
    have hle := rat_add_le_left
      (finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) +
        (P.g1 gF : Rat) * Ecoord + (g.toNat : Rat) * Eblk) hsmall.1
    rw [Rat.add_zero] at hle
    exact Rat.le_trans h hle
  fsteps_straight
  refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
    (fun Jb hJb => ?_) (fun _ (regAfter, ()) ⟨hAF, ⟨s_g, hs0, hsSq, hBlkLo⟩, hBlkUb⟩ => ?_)
  · fsteps_straight
    refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
      (fun Je hJe => ?_) (fun _ hNotEl => ?_)
    · fsteps_straight
      refine wp_jnz_split (fun hkd1B => ?_) (fun hkd1F => by
        fsteps_straight
        exact hJe fun ⟨h1, _⟩ => Bool.false_ne_true (hkd1F.symm.trans (beq_iff_eq.mpr h1)))
      fsteps_straight
      refine wp_jnz_split (fun hgwPB => ?_) (fun hgwPF => by
        fsteps_straight
        exact hJe fun ⟨_, hgwP⟩ =>
          Bool.false_ne_true (hgwPF.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hgwP)))
      have hkd1 : kd = 1#32 := beq_iff_eq.mp hkd1B
      have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwPB
      have hkind := hElIff hkd1
      have hgwP' : 0 < P.gWeight gF := hgwV ▸ hgwP
      have ⟨hl1Lo, hl1Ub⟩ := hl1Inv ⟨hkd1, hgwP⟩
      have hEl :=
        t2_elitist_blk_step T2 hBoxFeas gF hkind hgwP' hgwV hregCNN hregCMax hl1Lo hl1Ub
      fsteps_straight
      refine head_wp_call (vs := (l1Hi, l1Hi, ())) rfl
        (hMulHi (l1Hi, l1Hi, ()) m3 _ X ⟨hl1F, hl1F, hEl.1, fun l1Sq hl1SqF h1Ge h1Le => ?_⟩)
      obtain ⟨hgw950, hEl2⟩ := hEl.2 l1Sq h1Ge h1Le
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (gw, l1Sq, ())) rfl
        (hMulHi (gw, l1Sq, ()) m3 _ X ⟨hgwF, hl1SqF, hgw950, fun gwL1 hgwL1F h2Ge h2Le => ?_⟩)
      obtain ⟨hhalf950, hEl3⟩ := hEl2 gwL1 h2Ge h2Le
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (0x3FE0000000000000#64, gwL1, ())) rfl
        (hMulHi (0x3FE0000000000000#64, gwL1, ()) m3 _ X ⟨f64IsFinite_half, hgwL1F,
          by rw [f64ValRat_half]; exact hhalf950, fun halfGw hhalfF h3Ge h3Le => ?_⟩)
      rw [f64ValRat_half] at h3Ge h3Le
      obtain ⟨hsum950, hEl4⟩ := hEl3 halfGw h3Ge h3Le
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (regC, halfGw, ())) rfl
        (hAddHi (regC, halfGw, ()) m3 _ X ⟨hregF, hhalfF, hsum950,
          fun regAfter hAF h4Ge h4Le => ?_⟩)
      obtain ⟨hElLo, hElUb⟩ := hEl4 regAfter h4Ge h4Le
      dsimp only; fsteps_straight
      refine hJb (regAfter, ()) ⟨hAF, ⟨sTight gF, (hTightNB gF).1, (hTightNB gF).2, ?_⟩,
        fun s' hs' => ?_⟩
      · unfold UnifiedProb.blockPen; rw [hkind, ← Rat.add_assoc]
        exact Rat.le_trans (rat_add_le_right _ hregLo) hElLo
      · have hstep := finSum_prefix_step_t2 g.toNat hgLt
          (fun k => P.blockPen k β (s' k)) (fun k => P.blockPen k β (s' k)) (fun _ _ => rfl)
        have hbp : P.blockPen gF β (s' gF) =
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) +
            (P.gWeight gF / 2) * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) := by
          unfold UnifiedProb.blockPen; rw [hkind]
        have h := hregUb s' hs'
        have hgCast : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 := Rat.natCast_add g.toNat 1
        rw [hstep, hbp, hgCast, Rat.add_mul, Rat.one_mul]
        rw [Rat.add_assoc (f64ValRat regC + _)] at hElUb
        have h1 := Rat.le_trans hElUb (rat_add_le_right Eblk (rat_add_le_right _ h))
        -- rearrange `((P + R + C + G) + W) + E = ((P + (R + W)) + C) + (G + E)`
        let X1 := finSum (fun k : Fin P.effNg =>
          if k.val < g.toNat then P.blockPen k β (s' k) else 0)
        let X2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c))
        let X3 := (P.g1 gF : Rat) * Ecoord
        let X4 := (g.toNat : Rat) * Eblk
        let X5 := (P.gWeight gF / 2) * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
        have hre : (X1 + X2 + X3 + X4) + X5 + Eblk = (X1 + (X2 + X5)) + X3 + (X4 + Eblk) := by
          rw [Rat.add_assoc (X1 + X2 + X3) X4 X5, Rat.add_comm X4 X5,
            ← Rat.add_assoc (X1 + X2 + X3) X5 X4, Rat.add_assoc (X1 + X2) X3 X5, Rat.add_comm X3 X5,
            ← Rat.add_assoc (X1 + X2) X5 X3, Rat.add_assoc X1 X2 X5,
            Rat.add_assoc (X1 + (X2 + X5) + X3) X4 Eblk]
        exact hre ▸ h1
    · dsimp only [Blocks.get] at *; fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
        (fun Jb' hJb' => ?_)
        (fun _ (regAfter, ()) hBlk' => by
          dsimp only [Blocks.get] at *; fsteps_straight; exact hJb (regAfter, ()) hBlk')
      fsteps_straight
      refine wp_jnz_split (fun hkd2B => ?_) (fun hkd2F => by
        fsteps_straight
        refine hJb' (regC, ()) (hBlkNone ?_)
        by_cases h1 : kd = 1#32
        · right
          have hle : f64ValRat gw ≤ 0 := Rat.not_lt.mp fun hp => hNotEl ⟨h1, hp⟩
          exact Rat.le_antisymm (hgwV ▸ hle) (P.hgWeight gF)
        · left
          exact hBwOf h1 fun h2 => Bool.false_ne_true (hkd2F.symm.trans (beq_iff_eq.mpr h2)))
      fsteps_straight
      refine wp_jnz_split (fun hgwPB => ?_) (fun hgwPF => by
        fsteps_straight
        refine hJb' (regC, ()) (hBlkNone (Or.inr ?_))
        by_cases h0 : P.gWeight gF = 0
        · exact h0
        · exfalso
          have hpos : 0 < f64ValRat gw :=
            hgwV.symm ▸ Rat.lt_of_le_of_ne (P.hgWeight gF) (Ne.symm h0)
          exact Bool.false_ne_true (hgwPF.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hpos)))
      have hkd2 : kd = 2#32 := beq_iff_eq.mp hkd2B
      have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwPB
      have hkind := hSglIff hkd2
      have hgwP' : 0 < P.gWeight gF := hgwV ▸ hgwP
      have ⟨hl2Lo, hl2Ub⟩ := hl2Inv ⟨hkd2, hgwP⟩
      have hSgl :=
        t2_sgl_blk_step T2 hBoxFeas gF hkind hgwP' hgwV hregCNN hregCMax hl2Lo hl2Ub
      fsteps_straight
      refine head_wp_call (vs := (l2sqHi, ())) rfl
        (hSqrtHi (l2sqHi, ()) m3 _ X ⟨hl2F, hSgl.1, hSgl.2.1,
          fun sqBit hsqF hsqNN hsqGe hsqUb => ?_⟩)
      obtain ⟨hgw950, hSgl2⟩ := hSgl.2.2 sqBit hsqNN hsqGe hsqUb
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (gw, sqBit, ())) rfl
        (hMulHi (gw, sqBit, ()) m3 _ X ⟨hgwF, hsqF, hgw950, fun gwSq hgwSqF h2Ge h2Le => ?_⟩)
      obtain ⟨hsum950, hSgl3⟩ := hSgl2 gwSq h2Ge h2Le
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (regC, gwSq, ())) rfl
        (hAddHi (regC, gwSq, ()) m3 _ X ⟨hregF, hgwSqF, hsum950,
          fun regAfter hAF h3Ge h3Le => ?_⟩)
      obtain ⟨⟨hsqNN', hsqS2, hSglLo⟩, hSglUb⟩ := hSgl3 regAfter h3Ge h3Le
      dsimp only; fsteps_straight
      refine hJb' (regAfter, ()) ⟨hAF, ⟨f64ValRat sqBit, hsqNN', hsqS2, ?_⟩, fun s' hs' => ?_⟩
      · unfold UnifiedProb.blockPen; rw [hkind, ← Rat.add_assoc]
        exact Rat.le_trans (rat_add_le_right _ hregLo) hSglLo
      · have hstep := finSum_prefix_step_t2 g.toNat hgLt
          (fun k => P.blockPen k β (s' k)) (fun k => P.blockPen k β (s' k)) (fun _ _ => rfl)
        have hbp : P.blockPen gF β (s' gF) =
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) +
            P.gWeight gF * s' gF := by unfold UnifiedProb.blockPen; rw [hkind]
        have h1 := hSglUb (s' gF) (hs' gF).1 (hs' gF).2
        have h2 := hregUb s' hs'
        have hgCast : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 := Rat.natCast_add g.toNat 1
        rw [hstep, hbp, hgCast, Rat.add_mul, Rat.one_mul]
        rw [Rat.add_assoc (f64ValRat regC + _)] at h1
        have h3 := Rat.le_trans h1 (rat_add_le_right Eblk (rat_add_le_right _ h2))
        let X1 := finSum (fun k : Fin P.effNg =>
          if k.val < g.toNat then P.blockPen k β (s' k) else 0)
        let X2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c))
        let X3 := (P.g1 gF : Rat) * Ecoord
        let X4 := (g.toNat : Rat) * Eblk
        let X5 := P.gWeight gF * s' gF
        have hre : (X1 + X2 + X3 + X4) + X5 + Eblk = (X1 + (X2 + X5)) + X3 + (X4 + Eblk) := by
          rw [Rat.add_assoc (X1 + X2 + X3) X4 X5, Rat.add_comm X4 X5,
            ← Rat.add_assoc (X1 + X2 + X3) X5 X4, Rat.add_assoc (X1 + X2) X3 X5, Rat.add_comm X3 X5,
            ← Rat.add_assoc (X1 + X2) X5 X3, Rat.add_assoc X1 X2 X5,
            Rat.add_assoc (X1 + (X2 + X5) + X3) X4 Eblk]
        exact hre ▸ h3
  -- Re-enter Loop 5 with `(j5a, regAfter, g + 1)`
  dsimp only [Blocks.get] at *; fsteps_straight
  refine hJ5 j5a regAfter hAF ?_ hBlkUb
  obtain ⟨sβ, hsβPrev, hsumPrev⟩ := hregSnd0
  let sβ' : Fin P.effNg → Rat := fun k => if k.val = g.toNat then s_g else sβ k
  refine ⟨sβ', fun k hk => ?_, ?_⟩
  · dsimp only [sβ']; by_cases hkg : k.val = g.toNat
    · simp only [hkg, ↓reduceIte]; have hkEq : k = gF := Fin.ext hkg; subst hkEq; exact ⟨hs0, hsSq⟩
    · simp only [hkg, ↓reduceIte]
      exact hsβPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkg)
  · rw [finSum_prefix_step_t2 g.toNat hgLt (fun k => P.blockPen k β (sβ k))
      (fun k => P.blockPen k β (sβ' k)) (fun k hk => by
        dsimp only [sβ']; simp only [Nat.ne_of_lt hk, ↓reduceIte])]
    have hSelf : sβ' gF = s_g := by dsimp only [sβ', gF]; simp only [↓reduceIte]
    dsimp only [gF] at hSelf; rw [hSelf]
    exact Rat.le_trans (rat_add_le_right _ hsumPrev) hBlkLo

private theorem pu_grp_acc_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {gw j5a l1Hi l2sqHi bj reg2 : BitVec 64} {kd : BitVec 32}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {m3 : Mem 64} {J5a : Cont [i64, f64, f64, f64]}
    {gF : Fin P.effNg}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hBoxFeas : P.BoxFeas β)
    (hjGe : P.g0 gF ≤ j5a.toNat) (hjP : j5a.toNat < P.p)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j5a.toNat, hjP⟩)
    (hgwF : f64IsFinite gw = true)
    (hl1F : f64IsFinite l1Hi = true) (hl2F : f64IsFinite l2sqHi = true)
    (hl1Inv : kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤ f64ValRat l1Hi ∧
      f64ValRat l1Hi ≤ rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) +
        ((j5a.toNat - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64))
    (hl2Inv : kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi ∧
      f64ValRat l2sqHi ≤
        (1 + 16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * u64) *
          rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) +
        16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * eta64)
    (hJ5a : ∀ (l1' l2sq' : BitVec 64),
      f64IsFinite l1' = true → f64IsFinite l2sq' = true →
      (kd = 1#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1' ∧
        f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) +
          ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) +
            8 * eta64)) →
      (kd = 2#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq' ∧
        f64ValRat l2sq' ≤
          (1 + 16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * u64) *
            rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) +
          16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * eta64) →
      J5a (j5a + 1#64, reg2, l1', l2sq', ()) m3) :
    wp Γ Q X (puGrpAccT2Sub kd gw (J5a, ()) j5a l1Hi l2sqHi bj reg2) m3 := by
  unfold puGrpAccT2Sub
  let P_grp (l1' l2sq' : BitVec 64) : Prop :=
    f64IsFinite l1' = true ∧ f64IsFinite l2sq' = true ∧
    (kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1' ∧
      f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) +
        ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) +
          8 * eta64)) ∧
    (kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq' ∧
      f64ValRat l2sq' ≤
        (1 + 16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * u64) *
          rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) +
        16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * eta64)
  fsteps_straight
  refine wp_join_same_eb (ts := [f64, f64]) (fun xs => P_grp xs.1 xs.2.1)
    (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1F', hl2F', hl1Inv', hl2Inv'⟩ => ?_)
  · fsteps_straight
    refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
      (fun Je2 hJe2 => ?_) (fun _ hNotEl => ?_)
    · fsteps_straight
      refine wp_jnz_split (fun hkd1B => ?_) (fun hkd1F => by
        fsteps_straight
        exact hJe2 fun ⟨h1, _⟩ => Bool.false_ne_true (hkd1F.symm.trans (beq_iff_eq.mpr h1)))
      fsteps_straight
      refine wp_jnz_split (fun hgwPB => ?_) (fun hgwPF => by
        fsteps_straight
        exact hJe2 fun ⟨_, hgwP⟩ =>
          Bool.false_ne_true (hgwPF.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hgwP)))
      have hkd1 : kd = 1#32 := beq_iff_eq.mp hkd1B
      have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwPB
      have ⟨hl1Lo, hl1Ub⟩ := hl1Inv ⟨hkd1, hgwP⟩
      have hL1 := t2_l1_acc_step T2 hBoxFeas hjGe hjP hbjV hl1Lo hl1Ub
      fsteps_straight
      refine head_wp_call (vs := (l1Hi, bj &&& 0x7FFFFFFFFFFFFFFF#64, ())) rfl
        (hAddHi (l1Hi, bj &&& 0x7FFFFFFFFFFFFFFF#64, ()) m3 _ X
          ⟨hl1F, f64IsFinite_abs_word hbjF, hL1.1, fun l1New hl1NewF hGe hLe => ?_⟩)
      have hRes := hL1.2 l1New hGe hLe
      dsimp only; fsteps_straight
      exact hJc (l1New, l2sqHi, ())
        ⟨hl1NewF, hl2F, fun _ => hRes, fun ⟨hkd2, _⟩ => by rw [hkd1] at hkd2; cases hkd2⟩
    · dsimp only [Blocks.get] at *; fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_grp l1Hi xs.1)
        (fun Jc' hJc' => ?_) (fun _ (l2sq', ()) hP => by
          dsimp only [Blocks.get] at *; fsteps_straight; exact hJc (l1Hi, l2sq', ()) hP)
      fsteps_straight
      refine wp_jnz_split (fun hkd2B => ?_) (fun hkd2F => by
        fsteps_straight
        exact hJc' (l2sqHi, ()) ⟨hl1F, hl2F, fun h => absurd h hNotEl,
          fun ⟨h2, _⟩ =>
            absurd h2 (fun h => Bool.false_ne_true (hkd2F.symm.trans (beq_iff_eq.mpr h)))⟩)
      fsteps_straight
      refine wp_jnz_split (fun hgwPB => ?_) (fun hgwPF => by
        fsteps_straight
        exact hJc' (l2sqHi, ()) ⟨hl1F, hl2F, fun h => absurd h hNotEl,
          fun ⟨_, hgwP⟩ =>
            False.elim
              (Bool.false_ne_true (hgwPF.symm.trans ((fcmpLeaf_gt_zero_iff hgwF).mpr hgwP)))⟩)
      have hkd2 : kd = 2#32 := beq_iff_eq.mp hkd2B
      have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp hgwPB
      have ⟨hl2Lo, hl2Ub⟩ := hl2Inv ⟨hkd2, hgwP⟩
      have hL2 := t2_l2_acc_step T2 hBoxFeas hjGe hjP hbjV hl2Lo hl2Ub
      fsteps_straight
      refine head_wp_call (vs := (bj, bj, ())) rfl
        (hMulHi (bj, bj, ()) m3 _ X ⟨hbjF, hbjF, hL2.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
      obtain ⟨hs950, hAdd⟩ := hL2.2 b2 hb2Ge hb2Le
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (l2sqHi, b2, ())) rfl
        (hAddHi (l2sqHi, b2, ()) m3 _ X ⟨hl2F, hb2F, hs950, fun l2New hl2NewF hGe hLe => ?_⟩)
      have hRes := hAdd l2New hGe hLe
      dsimp only; fsteps_straight
      exact hJc' (l2New, ()) ⟨hl1F, hl2NewF, fun h => absurd h hNotEl, fun _ => hRes⟩
  dsimp only [Blocks.get] at *; fsteps_straight
  exact hJ5a l1' l2sq' hl1F' hl2F' hl1Inv' hl2Inv'

private theorem pu_grp_ridge_acc_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr gw j5a l1Hi l2sqHi bj reg1 : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5a : Cont [i64, f64, f64, f64]}
    {gF : Fin P.effNg}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hjGe : P.g0 gF ≤ j5a.toNat) (hjP : j5a.toNat < P.p)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = f64ValRat (betaWs.getD j5a.toNat 0#64))
    (hgwF : f64IsFinite gw = true)
    (hreg1F : f64IsFinite reg1 = true) (hl1F : f64IsFinite l1Hi = true) (hl2F : f64IsFinite l2sqHi =
      true)
    (hreg1NN : 0 ≤ f64ValRat reg1) (hreg1Max : f64ValRat reg1 ≤ 2 * (T2.M_reg_t2 + 1))
    (hl1Inv : kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
        (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi ∧
      f64ValRat l1Hi ≤ rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
        (f64ValRat (betaWs.getD c.val 0#64)).abs) +
        ((j5a.toNat - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64))
    (hl2Inv : kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
        ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat l2sqHi ∧
      f64ValRat l2sqHi ≤
        (1 + 16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * u64) *
          rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
            ratSq (f64ValRat (betaWs.getD c.val 0#64))) +
        16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * eta64)
    (hJ5a : ∀ (reg2 l1' l2sq' : BitVec 64),
      f64IsFinite reg2 = true → f64IsFinite l1' = true → f64IsFinite l2sq' = true →
      f64ValRat reg1 + (P.rho ⟨j5a.toNat,
        hjP⟩ / 2) * ratSq (f64ValRat (betaWs.getD j5a.toNat 0#64)) ≤ f64ValRat reg2 →
      f64ValRat reg2 ≤ f64ValRat reg1 + (P.rho ⟨j5a.toNat,
        hjP⟩ / 2) * ratSq (f64ValRat (betaWs.getD j5a.toNat 0#64)) +
        28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64 →
      (kd = 1#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
          (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1' ∧
        f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
          (f64ValRat (betaWs.getD c.val 0#64)).abs) +
          ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) +
            8 * eta64)) →
      (kd = 2#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
          ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat l2sq' ∧
        f64ValRat l2sq' ≤
          (1 + 16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * u64) *
            rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
              ratSq (f64ValRat (betaWs.getD c.val 0#64))) +
          16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * eta64) →
      J5a (j5a + 1#64, reg2, l1', l2sq', ()) m3) :
    wp Γ Q X (puGrpRidgeAccT2Sub probPtr kd gw (J5a, ()) j5a l1Hi l2sqHi bj reg1) m3 := by
  unfold puGrpRidgeAccT2Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjRho : j5a.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjP
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cF
  let rhoTerm := (P.rho cF / 2) * ratSq (β cF)
  let P_reg2 (reg2 : BitVec 64) : Prop :=
    f64IsFinite reg2 = true ∧
    f64ValRat reg1 + rhoTerm ≤ f64ValRat reg2 ∧
    f64ValRat reg2 ≤ f64ValRat reg1 + rhoTerm +
      28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64
  fsteps_straight
  refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg2 xs.1)
    (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) ⟨hreg2F, hreg2Lo, hreg2Ub⟩ => ?_)
  · fsteps_straight
    refine wp_pu_ld_prob 7 ps.pRho hm4 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_pu_ld_rho j5a hm4 rfl hjRho ?_; fsteps_straight
    have hgrh := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
    have hrhoF : f64IsFinite (pb.rhoWs[j5a.toNat]'hjRho) = true := hgrh.symm ▸ hCj.2.2.2.2.1
    have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'hjRho) = P.rho cF := hgrh.symm ▸ hCj.2.2.2.2.2.1
    have hrhoPosB : fcmpLeaf .gt .d (pb.rhoWs[j5a.toNat]'hjRho) 0#64 = true :=
      (fcmpLeaf_gt_zero_iff hrhoF).mpr (hrhoV.symm ▸ T2.hρPos cF)
    refine wp_jnz_t hrhoPosB ?_; fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hbjNeF => ?_)
    · have hbjBd : (f64ValRat bj).abs ≤ T2.R.M_β := hbjV ▸ (t2_pen_coord_bd T2 hBoxFeas cF).1
      have hR := t2_reg_rho_add_step T2 (hrhoV.symm ▸ P.hrho cF) (hrhoV.symm ▸ T2.R.hrhoHi cF)
        hbjBd hreg1NN hreg1Max
      fsteps_straight
      refine head_wp_call (vs := (bj, bj, ())) rfl
        (hMulHi (bj, bj, ()) m3 _ X ⟨hbjF, hbjF, hR.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
      obtain ⟨hrb950, hRbStep⟩ := hR.2 b2 hb2Ge hb2Le
      dsimp only; fsteps_straight
      refine wp_pu_ld_prob 7 ps.pRho hm4 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_pu_ld_rho j5a hm4 rfl hjRho ?_; fsteps_straight
      refine head_wp_call (vs := (pb.rhoWs[j5a.toNat]'hjRho, b2, ())) rfl
        (hMulHi (pb.rhoWs[j5a.toNat]'hjRho, b2, ()) m3 _ X ⟨hrhoF, hb2F, hrb950,
          fun rb2 hrbF hrbGe hrbLe => ?_⟩)
      obtain ⟨hhalf950, hHalfStep⟩ := hRbStep rb2 hrbGe hrbLe
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (0x3FE0000000000000#64, rb2, ())) rfl
        (hMulHi (0x3FE0000000000000#64, rb2, ()) m3 _ X ⟨f64IsFinite_half, hrbF,
          by rw [f64ValRat_half]; exact hhalf950, fun hrb2 hhrbF hhrbGe hhrbLe => ?_⟩)
      rw [f64ValRat_half] at hhrbGe hhrbLe
      obtain ⟨hsum950, hAddStep⟩ := hHalfStep hrb2 hhrbGe hhrbLe
      dsimp only; fsteps_straight
      refine head_wp_call (vs := (reg1, hrb2, ())) rfl
        (hAddHi (reg1, hrb2, ()) m3 _ X ⟨hreg1F, hhrbF, hsum950,
          fun reg2 hr2F hr2Ge hr2Le => ?_⟩)
      obtain ⟨hLo2, hUb2⟩ := hAddStep reg2 hr2Ge hr2Le
      rw [hrhoV, hbjV] at hLo2 hUb2
      dsimp only; fsteps_straight
      exact hJr2 (reg2, ()) ⟨hr2F, hLo2, hUb2⟩
    · fsteps_straight
      have hb0 : β cF = 0 := by
        by_cases h0 : β cF = 0
        · exact h0
        · exfalso
          have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr (hbjV.symm ▸ h0)
          exact Bool.false_ne_true (hbjNeF.symm.trans h1)
      have hr0 : rhoTerm = 0 := by
        dsimp only [rhoTerm]; rw [hb0]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]
      have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hnn1 := Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 28) (Rat.le_of_lt u64_pos))
        (Rat.add_nonneg hMreg0 (by decide : (0 : Rat) ≤ 1))
      have hnn2 := Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20)
          (Rat.add_nonneg T2.R.hMρ (by decide : (0 : Rat) ≤ 1)))
        (Rat.le_of_lt eta64_pos)
      refine hJr2 (reg1, ()) ⟨hreg1F, by rw [hr0, Rat.add_zero]; exact Rat.le_refl, ?_⟩
      rw [hr0, Rat.add_zero, Rat.add_assoc]
      have h := rat_add_le_left (f64ValRat reg1) (Rat.add_nonneg hnn1 hnn2)
      rwa [Rat.add_zero] at h
  dsimp only [Blocks.get] at *
  exact pu_grp_acc_t2_comp_wp (gF := gF) T2 hAddHi hMulHi hBoxFeas
    hjGe hjP hbjF hbjV hgwF hl1F hl2F hl1Inv hl2Inv fun l1' l2sq' hl1F' hl2F' hl1Inv' hl2Inv' =>
      hJ5a reg2 l1' l2sq' hreg2F hl1F' hl2F' hreg2Lo hreg2Ub hl1Inv' hl2Inv'

private theorem pu_grp_l1_neg_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j5a regC bj : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Jr1 : Cont [f64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hjP : j5a.toNat < P.p)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = f64ValRat (betaWs.getD j5a.toNat 0#64))
    (hregF : f64IsFinite regC = true)
    (hregCNN : 0 ≤ f64ValRat regC) (hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hLp0 : 0 < f64ValRat (betaWs.getD j5a.toNat 0#64) → P.lamPos ⟨j5a.toNat, hjP⟩ = 0)
    (hJr1 : ∀ reg1 : BitVec 64,
      let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
      let βj := f64ValRat (betaWs.getD j5a.toNat 0#64)
      let l1Term := P.lamPos cF * ratPosPart βj + P.lamNeg cF * ratNegPart βj
      f64IsFinite reg1 = true ∧
      f64ValRat regC + l1Term ≤ f64ValRat reg1 ∧
      f64ValRat reg1 ≤ f64ValRat regC + l1Term +
        20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 →
      Jr1 (reg1, ()) m3) :
    wp Γ Q X (puGrpL1NegT2Sub probPtr j5a regC bj (Jr1, ())) m3 := by
  unfold puGrpL1NegT2Sub
  let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
  let βj := f64ValRat (betaWs.getD j5a.toNat 0#64)
  let l1Term := P.lamPos cF * ratPosPart βj + P.lamNeg cF * ratNegPart βj
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjLn : j5a.toNat < pb.lnWs.length := hlnL.symm ▸ hjP
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cF
  let P_reg1 (reg1 : BitVec 64) : Prop :=
    f64IsFinite reg1 = true ∧ f64ValRat regC + l1Term ≤ f64ValRat reg1 ∧
    f64ValRat reg1 ≤ f64ValRat regC + l1Term + 20 * u64 * (T2.M_reg_t2 + 1) +
      12 * (T2.R.M_ρ + 1) * eta64
  have hReg1Noop : (βj < 0 → P.lamNeg cF = 0) → P_reg1 regC := fun hLn0 => by
    have hl10 : l1Term = 0 := by
      dsimp only [l1Term]; unfold ratPosPart ratNegPart
      by_cases hp : 0 ≤ βj
      · by_cases hn : βj ≤ 0
        · have hz : βj = 0 := Rat.le_antisymm hn hp
          rw [hz]; simp only [Rat.le_refl, ↓reduceIte, show -(0 : Rat) = 0 from rfl,
            Rat.mul_zero, Rat.add_zero]
        · have hpos : 0 < βj := Rat.not_le.mp hn
          rw [ite_eq_left hp, ite_eq_right hn, hLp0 hpos, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
      · have hneg : βj < 0 := Rat.not_le.mp hp
        rw [ite_eq_right hp, ite_eq_left (Rat.le_of_lt hneg), hLn0 hneg,
          Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hnn1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos))
      (Rat.add_nonneg hMreg0 (by decide : (0 : Rat) ≤ 1))
    have hnn2 := Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12)
        (Rat.add_nonneg T2.R.hMρ (by decide : (0 : Rat) ≤ 1)))
      (Rat.le_of_lt eta64_pos)
    refine ⟨hregF, by rw [hl10, Rat.add_zero]; exact Rat.le_refl, ?_⟩
    rw [hl10, Rat.add_zero, Rat.add_assoc]
    have h := rat_add_le_left (f64ValRat regC) (Rat.add_nonneg hnn1 hnn2)
    rwa [Rat.add_zero] at h
  fsteps_straight
  refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
    (fun Jr1' hJr1' => ?_) (fun _ (reg1, ()) hP => by
      dsimp only [Blocks.get] at *; fsteps_straight; exact hJr1 reg1 hP)
  fsteps_straight
  refine wp_jnz_split (fun hltB => ?_) (fun hltF => by
    fsteps_straight
    refine hJr1' (regC, ()) (hReg1Noop fun hlt => False.elim ?_)
    exact Bool.false_ne_true (hltF.symm.trans ((fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt))))
  fsteps_straight
  refine wp_pu_ld_prob 6 ps.pLamNeg hm4 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_pu_ld_ln j5a hm4 rfl hjLn ?_; fsteps_straight
  have hgln := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
  have hlnF : f64IsFinite (pb.lnWs[j5a.toNat]'hjLn) = true := hgln.symm ▸ hCj.2.2.1
  have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'hjLn) = P.lamNeg cF := hgln.symm ▸ hCj.2.2.2.1
  refine wp_jnz_split (fun _ => ?_) (fun hlnGtF => by
    fsteps_straight
    refine hJr1' (regC, ()) (hReg1Noop fun _ => ?_)
    by_cases h0 : P.lamNeg cF = 0
    · exact h0
    · exfalso
      have hpos : 0 < f64ValRat (pb.lnWs[j5a.toNat]'hjLn) :=
        hlnV.symm ▸ Rat.lt_of_le_of_ne (P.hlamNeg cF) (Ne.symm h0)
      exact Bool.false_ne_true (hlnGtF.symm.trans ((fcmpLeaf_gt_zero_iff hlnF).mpr hpos)))
  have hbNeg : βj < 0 := by
    have h := (fcmpLeaf_lt_zero_iff hbjF).mp hltB; rw [hbjV] at h; exact h
  have hnbF : f64IsFinite (bj ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
  have hnbV : f64ValRat (bj ^^^ 0x8000000000000000#64) = -βj := by rw [f64ValRat_neg, hbjV]
  have hnbNN : 0 ≤ f64ValRat (bj ^^^ 0x8000000000000000#64) := by
    rw [hnbV]
    have hs := rat_add_le_right (-βj) (Rat.le_of_lt hbNeg)
    rwa [Rat.add_neg_cancel, Rat.zero_add] at hs
  have hnbLe : f64ValRat (bj ^^^ 0x8000000000000000#64) ≤ T2.R.M_β := by
    rw [hnbV]
    have h1 := (rat_abs_le_iff.mp (t2_pen_coord_bd T2 hBoxFeas cF).1).1
    have h2 := rat_add_le_right T2.R.M_β (rat_add_le_left (-βj) h1)
    rw [Rat.add_comm (-βj) (-T2.R.M_β), Rat.add_assoc, Rat.add_comm (-βj) T2.R.M_β,
      ← Rat.add_assoc (-T2.R.M_β), Rat.neg_add_cancel, Rat.zero_add,
      Rat.add_comm (-βj) βj, Rat.add_neg_cancel, Rat.zero_add] at h2
    exact h2
  have hL1 := t2_reg_l1_add_step T2 (hlnV.symm ▸ P.hlamNeg cF) (hlnV.symm ▸ (T2.R.hlam cF).2)
    hnbNN hnbLe hregCNN hregCMax
  fsteps_straight
  refine wp_pu_ld_prob 6 ps.pLamNeg hm4 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_pu_ld_ln j5a hm4 rfl hjLn ?_; fsteps_straight
  refine head_wp_call (vs := (pb.lnWs[j5a.toNat]'hjLn, bj ^^^ 0x8000000000000000#64, ())) rfl
    (hMulHi (pb.lnWs[j5a.toNat]'hjLn, bj ^^^ 0x8000000000000000#64, ()) m3 _ X
      ⟨hlnF, hnbF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
  obtain ⟨hsum950, hAdd⟩ := hL1.2 prod hpGe hpLe
  dsimp only; fsteps_straight
  refine head_wp_call (vs := (regC, prod, ())) rfl
    (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950, fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
  obtain ⟨hLo1, hUb1⟩ := hAdd reg1 hr1Ge hr1Le
  have hl1Eq : l1Term = f64ValRat (pb.lnWs[j5a.toNat]'hjLn) *
      f64ValRat (bj ^^^ 0x8000000000000000#64) := by
    dsimp only [l1Term]; rw [hlnV, hnbV]; unfold ratPosPart ratNegPart
    rw [ite_eq_right (Rat.not_le.mpr hbNeg), ite_eq_left (Rat.le_of_lt hbNeg),
      Rat.mul_zero, Rat.zero_add]
  dsimp only; fsteps_straight
  exact hJr1' (reg1, ()) ⟨hr1F, hl1Eq ▸ hLo1, hl1Eq ▸ hUb1⟩

private theorem t2_reg1_max_step {M_reg M_ρ Ec Eb bp rj rj1 l1 rhoT rC r1 : Rat} {j g : Nat}
    (hMreg0 : 0 ≤ M_reg) (hMρ0 : 0 ≤ M_ρ) (hrho0 : 0 ≤ rhoT)
    (hEcDef : Ec = 48 * u64 * (M_reg + 1) + 32 * (M_ρ + 1) * eta64)
    (hstep : rj1 = rj + (l1 + rhoT))
    (hNextBd : bp + rj1 ≤ M_reg)
    (hregUb : rC ≤ bp + rj + (j : Rat) * Ec + (g : Rat) * Eb)
    (hExtra : ((j + 1 : Nat) : Rat) * Ec + (g : Rat) * Eb ≤ (1 / 2) * (M_reg + 1))
    (hreg1Ub : r1 ≤ rC + l1 + 20 * u64 * (M_reg + 1) + 12 * (M_ρ + 1) * eta64) :
    r1 ≤ 2 * (M_reg + 1) := by
  have h20 : 20 * u64 * (M_reg + 1) + 12 * (M_ρ + 1) * eta64 ≤ Ec := by
    rw [hEcDef]
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (by decide : (20 : Rat) ≤ 48) (Rat.le_of_lt u64_pos))
      (Rat.add_nonneg hMreg0 (by decide : (0 : Rat) ≤ 1))
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (by decide : (12 : Rat) ≤ 32)
        (Rat.add_nonneg hMρ0 (by decide : (0 : Rat) ≤ 1)))
      (Rat.le_of_lt eta64_pos)
    exact rat_add_le_add h1 h2
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := Rat.natCast_add j 1
  have hd : ((j : Rat) + 1) * Ec = (j : Rat) * Ec + Ec := by rw [Rat.add_mul, Rat.one_mul]
  rw [hcast, hd] at hExtra
  have hl1 : bp + (rj + l1) ≤ M_reg := by
    have h := rat_add_le_left (bp + (rj + l1)) hrho0
    rw [Rat.add_zero] at h
    have heq : bp + (rj + l1) + rhoT = bp + (rj + (l1 + rhoT)) := by
      rw [Rat.add_assoc bp, Rat.add_assoc rj]
    exact Rat.le_trans h (heq ▸ hstep ▸ hNextBd)
  have hr1' : r1 ≤ rC + l1 + Ec := by
    rw [Rat.add_assoc (rC + l1)] at hreg1Ub
    exact Rat.le_trans hreg1Ub (rat_add_le_left (rC + l1) h20)
  have hr2 : r1 ≤ (bp + rj + (j : Rat) * Ec + (g : Rat) * Eb) + l1 + Ec :=
    Rat.le_trans hr1' (rat_add_le_right Ec (rat_add_le_right l1 hregUb))
  have hre : (bp + rj + (j : Rat) * Ec + (g : Rat) * Eb) + l1 + Ec =
      (bp + (rj + l1)) + ((j : Rat) * Ec + Ec + (g : Rat) * Eb) := by
    rw [Rat.add_assoc (bp + rj + (j : Rat) * Ec) ((g : Rat) * Eb) l1,
      Rat.add_comm ((g : Rat) * Eb) l1, ← Rat.add_assoc (bp + rj + (j : Rat) * Ec) l1,
      Rat.add_assoc (bp + rj) ((j : Rat) * Ec) l1, Rat.add_comm ((j : Rat) * Ec) l1,
      ← Rat.add_assoc (bp + rj) l1, Rat.add_assoc bp rj l1,
      Rat.add_assoc (bp + (rj + l1)) ((j : Rat) * Ec),
      Rat.add_assoc (bp + (rj + l1)) (((j : Rat) * Ec) + (g : Rat) * Eb),
      Rat.add_assoc ((j : Rat) * Ec) ((g : Rat) * Eb) Ec,
      Rat.add_comm ((g : Rat) * Eb) Ec, ← Rat.add_assoc ((j : Rat) * Ec) Ec]
  rw [hre] at hr2
  have hsum : r1 ≤ M_reg + (1 / 2) * (M_reg + 1) := Rat.le_trans hr2 (rat_add_le_add hl1 hExtra)
  have hM1 : M_reg ≤ M_reg + 1 := by
    have h := rat_add_le_left M_reg (by decide : (0 : Rat) ≤ 1); rwa [Rat.add_zero] at h
  have hhalf : (1 / 2 : Rat) * (M_reg + 1) ≤ M_reg + 1 := by
    have h12 : (1 / 2 : Rat) ≤ 1 := by
      have h :=
        rat_div_le_div_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (by decide : (0 : Rat) < 2)
      rwa [Rat.div_def (2 : Rat) 2, Rat.mul_inv_cancel 2 (by decide)] at h
    have h := Rat.mul_le_mul_of_nonneg_right h12 (Rat.add_nonneg hMreg0 (by decide : (0 : Rat) ≤ 1))
    rwa [Rat.one_mul] at h
  have h2m : (M_reg + 1) + (M_reg + 1) = 2 * (M_reg + 1) := by
    have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
    rw [h2, Rat.add_mul, Rat.one_mul]
  exact Rat.le_trans hsum (h2m ▸ rat_add_le_add hM1 hhalf)

private theorem pu_grp_inner_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hgLt : g.toNat < P.effNg)
    (hg0Eq : g0.toNat = P.g0 ⟨g.toNat, hgLt⟩) (hg1Eq : g1.toNat = P.g1 ⟨g.toNat, hgLt⟩)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregF0 : f64IsFinite reg_hi = true)
    (hregSnd0 : ∃ sβ : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g.toNat →
        0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k)
          (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ ratSq (sβ k)) ∧
      finSum (fun k : Fin P.effNg => if k.val < g.toNat then
        P.blockPen k (fun c =>
          f64ValRat (betaWs.getD c.val 0#64)) (sβ k) else 0) ≤ f64ValRat reg_hi)
    (hregUb0 : ∀ s' : Fin P.effNg → Rat, P.NormBounds (fun c =>
      f64ValRat (betaWs.getD c.val 0#64)) s' →
      f64ValRat reg_hi ≤
        finSum (fun k : Fin P.effNg => if k.val < g.toNat then
          P.blockPen k (fun c => f64ValRat (betaWs.getD c.val 0#64)) (s' k) else 0) +
        (P.g0 ⟨g.toNat,
          hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (g.toNat : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64))
    (hJ5 : ∀ (j5' regAfter : BitVec 64),
      f64IsFinite regAfter = true →
      (∃ sβ' : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat + 1 →
          0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k)
            (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ ratSq (sβ' k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then
          P.blockPen k (fun c =>
            f64ValRat (betaWs.getD c.val 0#64)) (sβ' k) else 0) ≤ f64ValRat regAfter) →
      (∀ s' : Fin P.effNg → Rat, P.NormBounds (fun c => f64ValRat (betaWs.getD c.val 0#64)) s' →
        f64ValRat regAfter ≤
          finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then
            P.blockPen k (fun c => f64ValRat (betaWs.getD c.val 0#64)) (s' k) else 0) +
          (P.g1 ⟨g.toNat,
            hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
          ((g.toNat + 1 : Nat) : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
            128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) →
      J5 (j5', regAfter, g + 1#64, ()) m3) :
    wp Γ Q X (puGrpInnerT2Sub probPtr betaPtr (J5, ()) reg_hi g g0 g1 kd gw) m3 := by
  unfold puGrpInnerT2Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hVal0 := hVal
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, _, _, _, _, _, _, _, hC, _, _⟩
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hsmall := t2_reg_err_small T2
  have hMreg0 : 0 ≤ T2.M_reg_t2 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  let Ecoord := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
  let Eblk :=
    128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
  let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
  have hTightNB := t2_tight_normBounds β
  let basePref (s : Fin P.effNg → Rat) : Rat :=
    finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s k) else 0)
  have hExtraUb : ∀ (k : Nat), k ≤ P.p → (k : Rat) * Ecoord + (g.toNat : Rat) * Eblk ≤
      (1 / 2) * (T2.M_reg_t2 + 1) := fun k hk => by
    have hgLeP : (g.toNat : Rat) ≤ (P.p : Rat) := by
      have h1 : g.toNat ≤ P.p := by
        have hlt := hgLt; unfold UnifiedProb.effNg at hlt
        by_cases h0 : (P.ng == 0) = true
        · simp only [h0, ↓reduceIte] at hlt
          exact Nat.le_trans (Nat.le_of_lt hlt) P.hp.1
        · simp only [h0] at hlt
          exact Nat.le_trans (Nat.le_of_lt hlt) P.hng
      exact Rat.natCast_le_natCast.mpr h1
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) hsmall.2.1
    have h2 := Rat.mul_le_mul_of_nonneg_right hgLeP hsmall.1
    exact Rat.le_trans (rat_add_le_add h1 h2) hsmall.2.2
  have hregHiNN : 0 ≤ f64ValRat reg_hi := by
    obtain ⟨sβ, hsβ, hsum⟩ := hregSnd0
    have h1 : 0 ≤ basePref sβ := finSum_nonneg fun k => by
      by_cases hk : k.val < g.toNat
      · simp only [hk, ↓reduceIte]
        have hc := rangeSum_nonneg (p := P.p) (g0 := P.g0 k) (g1 := P.g1 k)
          (f := fun c => P.penCoord c (β c)) fun c _ _ => (t2_pen_coord_bd T2 hBoxFeas c).2.1
        unfold UnifiedProb.blockPen; cases P.gKind k with
        | bwen => exact hc
        | elitist =>
          exact Rat.add_nonneg hc (Rat.mul_nonneg
            (rat_div_nonneg (P.hgWeight k) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs))))
        | groupSgl => exact Rat.add_nonneg hc (Rat.mul_nonneg (P.hgWeight k) (hsβ k hk).1)
      · simp only [hk, ↓reduceIte]; exact Rat.le_refl
    exact Rat.le_trans h1 hsum
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, l1Hi, l2sqHi, ()) =>
      P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
      f64IsFinite regC = true ∧ f64IsFinite l1Hi = true ∧ f64IsFinite l2sqHi = true ∧
      f64ValRat reg_hi + rangeSum (P.g0 gF) j5a.toNat (fun c =>
        P.penCoord c (β c)) ≤ f64ValRat regC ∧
      (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat regC ≤ basePref s' + rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) +
          (j5a.toNat : Rat) * Ecoord + (g.toNat : Rat) * Eblk) ∧
      (kd = 1#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤ f64ValRat l1Hi ∧
        f64ValRat l1Hi ≤ rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) +
          ((j5a.toNat - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64)) ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi ∧
        f64ValRat l2sqHi ≤
          (1 + 16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * u64) *
            rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) +
          16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * eta64))
    (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
    (fun J5a hJ5a => by
      fsteps_straight
      refine hJ5a (g0, reg_hi, 0#64, 0#64, ())
        ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ Nat.le_of_lt hg01,
        hregF0, f64IsFinite_zero, f64IsFinite_zero, ?_, ?_, ?_, ?_⟩
      · rw [hg0Eq, rangeSum_empty, Rat.add_zero]; exact Rat.le_refl
      · intro s' hs'; rw [hg0Eq, rangeSum_empty, Rat.add_zero]; exact hregUb0 s' hs'
      · intro _; rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
          show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
        exact ⟨Rat.le_refl, Rat.le_refl⟩
      · intro _; rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
          show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.zero_mul,
          Rat.add_zero]
        exact ⟨Rat.le_refl, Rat.le_refl⟩)
    (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  rcases hinv5a with ⟨hjGe, hjLe, hregF, hl1F, hl2F, hregLo, hregUb, hl1Inv, hl2Inv⟩
  have hPrevSumBd : ∀ m, P.g0 gF ≤ m → m ≤ P.g1 gF →
      basePref sTight + rangeSum (P.g0 gF) m (fun c => P.penCoord c (β c)) ≤ T2.M_reg_t2 :=
        fun m hm0 hm1 => by
    have h1 : rangeSum (P.g0 gF) m (fun c => P.penCoord c (β c)) ≤ P.blockPen gF β (sTight gF) := by
      have hle : rangeSum (P.g0 gF) m (fun c => P.penCoord c (β c)) ≤
          rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) := by
        unfold rangeSum; refine finSum_le fun c => ?_
        by_cases h1 : P.g0 gF ≤ c.val ∧ c.val < m
        · have hcLt : c.val < P.g1 gF := Nat.lt_of_lt_of_le h1.2 hm1
          simp only [h1, hcLt, and_self, ↓reduceIte]; exact Rat.le_refl
        · simp only [h1, ↓reduceIte]
          by_cases h2 : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [h2, and_self, ↓reduceIte]; exact (t2_pen_coord_bd T2 hBoxFeas c).2.1
          · simp only [h2, ↓reduceIte]; exact Rat.le_refl
      unfold UnifiedProb.blockPen; cases P.gKind gF with
      | bwen => exact hle
      | elitist =>
        have hnn := Rat.mul_nonneg (rat_div_nonneg (P.hgWeight gF) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)))
        have h := rat_add_le_left (rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c))) hnn
        rw [Rat.add_zero] at h; exact Rat.le_trans hle h
      | groupSgl =>
        have h := rat_add_le_left (rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)))
          (Rat.mul_nonneg (P.hgWeight gF) (hTightNB gF).1)
        rw [Rat.add_zero] at h; exact Rat.le_trans hle h
    have hstep := finSum_prefix_step_t2 g.toNat hgLt
      (fun k => P.blockPen k β (sTight k)) (fun k => P.blockPen k β (sTight k)) (fun _ _ => rfl)
    have hnext := (t2_prefix_blockPen_le_M_reg T2 hBoxFeas (g.toNat + 1)).2
    rw [hstep] at hnext
    exact Rat.le_trans (rat_add_le_left (basePref sTight) h1) hnext
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j5a.toNat < P.g1 gF := hg1Eq ▸ decide_eq_true_iff.mp hjLtB
    have hjP : j5a.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjBeta : j5a.toNat < betaWs.length := hbetaL.symm ▸ hjP
    have hjLp : j5a.toNat < pb.lpWs.length := hlpL.symm ▸ hjP
    let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
    have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
    have hbjF : f64IsFinite (betaWs[j5a.toNat]'hjBeta) = true := hgb.symm ▸ hBetaFin cF
    have hbjV : f64ValRat (betaWs[j5a.toNat]'hjBeta) = β cF := by rw [hgb]
    have hCj := hC cF
    have hregCNN : 0 ≤ f64ValRat regC :=
      Rat.le_trans (Rat.add_nonneg hregHiNN (rangeSum_nonneg fun c _ _ =>
        (t2_pen_coord_bd T2 hBoxFeas c).2.1)) hregLo
    have hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1) := by
      have h1 := hregUb sTight hTightNB
      have h2 := hPrevSumBd j5a.toNat hjGe hjLe
      have h3 := hExtraUb j5a.toNat (Nat.le_of_lt hjP)
      rw [Rat.add_assoc (basePref sTight + rangeSum (P.g0 gF) j5a.toNat _)] at h1
      have h4 := Rat.le_trans h1 (rat_add_le_add h2 h3)
      have hM1 : T2.M_reg_t2 ≤ T2.M_reg_t2 + 1 := by
        have h := rat_add_le_left T2.M_reg_t2 (by decide : (0 : Rat) ≤ 1); rwa [Rat.add_zero] at h
      have h5 := Rat.le_trans h4 (rat_add_le_right _ hM1)
      have h32 : (T2.M_reg_t2 + 1) + (1 / 2) * (T2.M_reg_t2 + 1) = (3 / 2) * (T2.M_reg_t2 + 1) := by
        have h : (1 : Rat) + 1 / 2 = 3 / 2 := by
          rw [Rat.div_def 3 2, Rat.div_def 1 2, show (3 : Rat) = 2 + 1 from Rat.natCast_add 2 1,
            Rat.add_mul, Rat.mul_inv_cancel 2 (by decide)]
        rw [← h, Rat.add_mul, Rat.one_mul]
      rwa [h32] at h5
    let l1Term := P.lamPos cF * ratPosPart (β cF) + P.lamNeg cF * ratNegPart (β cF)
    let P_reg1 (reg1 : BitVec 64) : Prop :=
      f64IsFinite reg1 = true ∧
      f64ValRat regC + l1Term ≤ f64ValRat reg1 ∧
      f64ValRat reg1 ≤ f64ValRat regC + l1Term +
        20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64
    fsteps_straight
    refine wp_pu_ld_beta j5a hm4 rfl hjBeta ?_; fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
      (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) ⟨hreg1F, hreg1Lo, hreg1Ub⟩ => ?_)
    · clear hJ5 hregSnd0 hregUb0 hregUb hPrevSumBd hExtraUb hTightNB ih5a hl1Inv hl2Inv hregLo
      fsteps_straight
      refine wp_join0_same_eb (0 < β cF → P.lamPos cF = 0)
        (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hgtB => ?_) (fun hgtF => by
          fsteps_straight
          refine hJe1 fun hgt => False.elim ?_
          exact Bool.false_ne_true
            (hgtF.symm.trans ((fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt))))
        fsteps_straight
        refine wp_pu_ld_prob 5 ps.pLamPos hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_pu_ld_lp j5a hm4 rfl hjLp ?_; fsteps_straight
        have hglp := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
        have hlpF : f64IsFinite (pb.lpWs[j5a.toNat]'hjLp) = true := hglp.symm ▸ hCj.1
        have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'hjLp) = P.lamPos cF := hglp.symm ▸ hCj.2.1
        refine wp_jnz_split (fun _ => ?_) (fun hlpGtF => by
          fsteps_straight
          refine hJe1 fun _ => ?_
          by_cases h0 : P.lamPos cF = 0
          · exact h0
          · exfalso
            have hpos : 0 < f64ValRat (pb.lpWs[j5a.toNat]'hjLp) :=
              hlpV.symm ▸ Rat.lt_of_le_of_ne (P.hlamPos cF) (Ne.symm h0)
            exact Bool.false_ne_true (hlpGtF.symm.trans ((fcmpLeaf_gt_zero_iff hlpF).mpr hpos)))
        have hbPos : 0 < β cF := hbjV ▸ (fcmpLeaf_gt_zero_iff hbjF).mp hgtB
        have hbjLe : f64ValRat (betaWs[j5a.toNat]'hjBeta) ≤ T2.R.M_β :=
          hbjV.symm ▸ (rat_abs_le_iff.mp (t2_pen_coord_bd T2 hBoxFeas cF).1).2
        have hL1 := t2_reg_l1_add_step T2 (hlpV.symm ▸ P.hlamPos cF) (hlpV.symm ▸ (T2.R.hlam cF).1)
          (hbjV.symm ▸ Rat.le_of_lt hbPos) hbjLe hregCNN hregCMax
        fsteps_straight
        refine wp_pu_ld_prob 5 ps.pLamPos hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_pu_ld_lp j5a hm4 rfl hjLp ?_; fsteps_straight
        refine head_wp_call (vs := (pb.lpWs[j5a.toNat]'hjLp, betaWs[j5a.toNat]'hjBeta, ())) rfl
          (hMulHi (pb.lpWs[j5a.toNat]'hjLp, betaWs[j5a.toNat]'hjBeta, ()) m3 _ X
            ⟨hlpF, hbjF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
        obtain ⟨hsum950, hAdd⟩ := hL1.2 prod hpGe hpLe
        dsimp only; fsteps_straight
        refine head_wp_call (vs := (regC, prod, ())) rfl
          (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950, fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
        obtain ⟨hLo1, hUb1⟩ := hAdd reg1 hr1Ge hr1Le
        have hl1Eq : l1Term = f64ValRat (pb.lpWs[j5a.toNat]'hjLp) *
            f64ValRat (betaWs[j5a.toNat]'hjBeta) := by
          dsimp only [l1Term]; rw [hlpV, hbjV]; unfold ratPosPart ratNegPart
          rw [ite_eq_left (Rat.le_of_lt hbPos), ite_eq_right (Rat.not_le.mpr hbPos),
            Rat.mul_zero, Rat.add_zero]
        dsimp only; fsteps_straight
        exact hJr1 (reg1, ()) ⟨hr1F, hl1Eq ▸ hLo1, hl1Eq ▸ hUb1⟩
      · dsimp only [Blocks.get] at *
        exact pu_grp_l1_neg_t2_comp_wp T2 hAddHi hMulHi hVal0 hBoxFeas hm4 hjP hbjF hbjV
          hregF hregCNN hregCMax hLp0 fun reg1 hP => hJr1 (reg1, ()) hP
    dsimp only [Blocks.get] at *
    have hreg1NN : 0 ≤ f64ValRat reg1 := by
      have hl1NN : 0 ≤ l1Term := by
        dsimp only [l1Term]
        have hp0 : 0 ≤ ratPosPart (β cF) := by
          unfold ratPosPart; by_cases h : 0 ≤ β cF
          · rw [ite_eq_left h]; exact h
          · rw [ite_eq_right h]; exact Rat.le_refl
        have hn0 : 0 ≤ ratNegPart (β cF) := by
          unfold ratNegPart; by_cases h : β cF ≤ 0
          · rw [ite_eq_left h]
            have hs := rat_add_le_right (-β cF) h; rwa [Rat.add_neg_cancel, Rat.zero_add] at hs
          · rw [ite_eq_right h]; exact Rat.le_refl
        exact Rat.add_nonneg (Rat.mul_nonneg (P.hlamPos cF) hp0)
          (Rat.mul_nonneg (P.hlamNeg cF) hn0)
      exact Rat.le_trans (Rat.add_nonneg hregCNN hl1NN) hreg1Lo
    have hreg1Max : f64ValRat reg1 ≤ 2 * (T2.M_reg_t2 + 1) :=
      t2_reg1_max_step hMreg0 T2.R.hMρ
        (Rat.mul_nonneg (rat_div_nonneg (P.hrho cF) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (β cF)))
        rfl (rangeSum_step hjGe hjP (fun c => P.penCoord c (β c)))
        (hPrevSumBd (j5a.toNat + 1) (Nat.le_succ_of_le hjGe) hjLt)
        (hregUb sTight hTightNB) (hExtraUb (j5a.toNat + 1) hjP) hreg1Ub
    exact pu_grp_ridge_acc_t2_comp_wp (gF := gF) T2 hAddHi hMulHi hVal0
      hBoxFeas hm4 hjGe hjP hbjF hbjV hgwF hreg1F hl1F hl2F hreg1NN hreg1Max hl1Inv hl2Inv
      fun reg2 l1' l2sq' hreg2F hl1F' hl2F' hreg2Lo hreg2Ub hl1Inv' hl2Inv' => by
        have hj1 : (j5a + 1#64).toNat = j5a.toNat + 1 := bv64_add1_max hjP hpM
        have hstep := rangeSum_step hjGe hjP (fun c => P.penCoord c (β c))
        have hcast : ((j5a.toNat + 1 : Nat) : Rat) = (j5a.toNat : Rat) + 1 := Rat.natCast_add _ _
        have hpenEq : P.penCoord cF (β cF) = l1Term + (P.rho cF / 2) * ratSq (β cF) := rfl
        refine ih5a (j5a + 1#64, reg2, l1', l2sq', ())
          (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1 ▸ hjLt, hreg2F, hl1F', hl2F', ?_, ?_,
            hj1.symm ▸ hl1Inv', hj1.symm ▸ hl2Inv'⟩
        · rw [hj1, hstep, hpenEq, ← Rat.add_assoc, ← Rat.add_assoc]
          exact Rat.le_trans (rat_add_le_right _ (Rat.le_trans (rat_add_le_right _ hregLo) hreg1Lo))
            hreg2Lo
        · intro s' hs'; rw [hj1, hstep, hpenEq, hcast, Rat.add_mul, Rat.one_mul]
          have h := hregUb s' hs'
          have h1 := Rat.le_trans hreg2Ub (rat_add_le_right _ (rat_add_le_right _
            (rat_add_le_right _ (Rat.le_trans hreg1Ub (rat_add_le_right _ (rat_add_le_right _
              (rat_add_le_right _ h)))))))
          have h48 : (20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64) +
              (28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64) = Ecoord := by
            dsimp only [Ecoord]
            have h2028 : (20 : Rat) + 28 = 48 := (Rat.natCast_add 20 28).symm
            have h1220 : (12 : Rat) + 20 = 32 := (Rat.natCast_add 12 20).symm
            rw [Rat.add_assoc (20 * u64 * (T2.M_reg_t2 + 1)),
              Rat.add_comm (12 * (T2.R.M_ρ + 1) * eta64),
              Rat.add_assoc (28 * u64 * (T2.M_reg_t2 + 1)),
              ← Rat.add_assoc (20 * u64 * (T2.M_reg_t2 + 1)),
              ← Rat.add_mul (20 * u64) (28 * u64), ← Rat.add_mul 20 28 u64, h2028,
              ← Rat.add_mul (20 * (T2.R.M_ρ + 1)) (12 * (T2.R.M_ρ + 1)),
              ← Rat.add_mul 20 12 (T2.R.M_ρ + 1), Rat.add_comm (20 : Rat) 12, h1220]
          let S0 := basePref s'
          let R0 := rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c))
          let JC := (j5a.toNat : Rat) * Ecoord
          let GB := (g.toNat : Rat) * Eblk
          let A1 := 20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64
          let A2 := 28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64
          let rhoT := (P.rho cF / 2) * ratSq (β cF)
          have hre : ((((S0 + R0 + JC + GB) + l1Term + 20 * u64 * (T2.M_reg_t2 + 1)) +
              12 * (T2.R.M_ρ + 1) * eta64) + rhoT + 28 * u64 * (T2.M_reg_t2 + 1)) +
              20 * (T2.R.M_ρ + 1) * eta64 =
              S0 + (R0 + (l1Term + rhoT)) + (JC + (A1 + A2)) + GB := by
            dsimp only [A1, A2]
            rw [Rat.add_assoc (S0 + R0 + JC + GB + l1Term),
              Rat.add_assoc (((S0 + R0 + JC + GB + l1Term) + _) + rhoT)]
            -- fold into `(S0 + R0 + JC + GB + l1Term) + A1 + rhoT + A2`
            rw [Rat.add_assoc (S0 + R0 + JC + GB + l1Term) A1 rhoT, Rat.add_comm A1 rhoT,
              ← Rat.add_assoc (S0 + R0 + JC + GB + l1Term) rhoT A1,
              Rat.add_assoc (S0 + R0 + JC + GB) l1Term rhoT,
              Rat.add_assoc (S0 + R0 + JC + GB + (l1Term + rhoT)) A1 A2,
              Rat.add_assoc (S0 + R0 + JC) GB (l1Term + rhoT), Rat.add_comm GB (l1Term + rhoT),
              ← Rat.add_assoc (S0 + R0 + JC) (l1Term + rhoT) GB,
              Rat.add_assoc (S0 + R0) JC (l1Term + rhoT), Rat.add_comm JC (l1Term + rhoT),
              ← Rat.add_assoc (S0 + R0) (l1Term + rhoT) JC,
              Rat.add_assoc S0 R0 (l1Term + rhoT),
              Rat.add_assoc (S0 + (R0 + (l1Term + rhoT)) + JC) GB (A1 + A2),
              Rat.add_comm GB (A1 + A2),
              ← Rat.add_assoc (S0 + (R0 + (l1Term + rhoT)) + JC) (A1 + A2) GB,
              Rat.add_assoc (S0 + (R0 + (l1Term + rhoT))) JC (A1 + A2)]
          rw [hre, h48] at h1
          exact h1
  · have hjEq : j5a.toNat = P.g1 gF :=
      Nat.le_antisymm hjLe (Nat.not_lt.mp (hg1Eq ▸ decide_eq_false_iff_not.mp hjGeB))
    rw [hjEq] at hregLo hregUb hl1Inv hl2Inv
    have hregCNN : 0 ≤ f64ValRat regC :=
      Rat.le_trans (Rat.add_nonneg hregHiNN (rangeSum_nonneg fun c _ _ =>
        (t2_pen_coord_bd T2 hBoxFeas c).2.1)) hregLo
    have hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1) := by
      have h1 := hregUb sTight hTightNB
      have h2 := hPrevSumBd (P.g1 gF) (Nat.le_of_lt hg01) (Nat.le_refl _)
      have h3 := hExtraUb (P.g1 gF) hg1p
      rw [Rat.add_assoc (basePref sTight + rangeSum (P.g0 gF) (P.g1 gF) _)] at h1
      have h4 := Rat.le_trans h1 (rat_add_le_add h2 h3)
      have hM1 : T2.M_reg_t2 ≤ T2.M_reg_t2 + 1 := by
        have h := rat_add_le_left T2.M_reg_t2 (by decide : (0 : Rat) ≤ 1); rwa [Rat.add_zero] at h
      have h5 := Rat.le_trans h4 (rat_add_le_right _ hM1)
      have h32 : (T2.M_reg_t2 + 1) + (1 / 2) * (T2.M_reg_t2 + 1) = (3 / 2) * (T2.M_reg_t2 + 1) := by
        have h : (1 : Rat) + 1 / 2 = 3 / 2 := by
          rw [Rat.div_def 3 2, Rat.div_def 1 2, show (3 : Rat) = 2 + 1 from Rat.natCast_add 2 1,
            Rat.add_mul, Rat.mul_inv_cancel 2 (by decide)]
        rw [← h, Rat.add_mul, Rat.one_mul]
      rwa [h32] at h5
    exact pu_grp_exit_t2_comp_wp T2 hAddHi hMulHi hSqrtHi hBoxFeas hgLt hkdDec hgwF hgwV
      hregF hl1F hl2F hregCNN hregCMax hregLo hregUb hl1Inv hl2Inv hregSnd0 hJ5

private theorem pu_reg_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hr2F : f64IsFinite r2_hi = true)
    (hr2Lo : normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq T2.boxReg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (T2.boxReg.M_r + 1) * eta64)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      f64IsFinite pHi = true →
      (∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi ∧
        ∀ s' : Fin P.effNg → Rat,
          P.NormBounds β s' → f64ValRat pHi ≤ P.unifiedObj β s' + T2.E_primal_t2) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  unfold puRegSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgL, _, _, _, hGpos,
    _⟩
  have hPngPos : 0 < P.ng := T2.hngPos
  have hngNe0 : ps.nGroups ≠ 0#64 := fun h =>
    Nat.ne_of_gt hPngPos (hPng.symm.trans (by rw [h]; rfl))
  have hngBeqF : (ps.nGroups == 0#64) = false := beq_false_of_ne hngNe0
  have hEffEq : P.effNg = P.ng := by
    unfold UnifiedProb.effNg
    rw [ite_eq_right (by rw [beq_iff_eq]; exact Nat.ne_of_gt hPngPos)]
  have hResBd : normSq (P.res β) ≤ T2.boxReg.M_fit := by
    have hres : ∀ i : Fin P.n, (P.res β i).abs ≤ T2.boxReg.M_r := fun i => by
      have h1 := rat_abs_add_le (P.y i) (-(finSum fun j : Fin P.p => P.X i j * β j))
      rw [rat_abs_neg, show P.y i + -(finSum fun j : Fin P.p => P.X i j * β j) = P.res β i by
        unfold UnifiedProb.res UnifiedProb.matVec vecSub; rw [Rat.sub_eq_add_neg]] at h1
      have h2 : (finSum fun j : Fin P.p =>
          P.X i j * β j).abs ≤ (P.p : Rat) * T2.R.M_X * T2.R.M_β := by
        have ha := finSum_abs_le_l1 (fun j : Fin P.p => P.X i j * β j); unfold l1Norm at ha
        have hb : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤
            finSum (fun _ : Fin P.p => T2.R.M_X * T2.R.M_β) :=
          finSum_le fun j => by
            rw [rat_abs_mul]
            exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j)
              (t2_pen_coord_bd T2 hBoxFeas j).1
        rw [finSum_const, ← Rat.mul_assoc] at hb
        exact Rat.le_trans ha hb
      exact Rat.le_trans h1 (rat_add_le_add (T2.R.hy i) h2)
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn T2.boxReg.M_r_nonneg]; exact hres i)
  have hFitPre := primalComp_fit_final T2.boxReg (normSq_nonneg _) hResBd hr2Lo hr2Ub
  have ⟨hgpL, hgkL, hgwL⟩ := hgL hPngPos
  let Ecoord := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
  let Eblk :=
    128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
  fsteps_straight
  refine head_wp_call (vs := (0x3FE0000000000000#64, r2_hi, ())) rfl
    (hMulHi (0x3FE0000000000000#64, r2_hi, ()) m3 _ X ⟨f64IsFinite_half, hr2F,
      by rw [f64ValRat_half]; exact hFitPre.1, fun fit_hi hfitF hfitGe hfitLe => ?_⟩)
  rw [f64ValRat_half] at hfitGe hfitLe
  obtain ⟨hFitLo, hFitUb⟩ := hFitPre.2 fit_hi hfitGe hfitLe
  dsimp only; fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => by
      fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_f hngBeqF ?_; fsteps_straight
      refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_; fsteps_straight
      exact hJng (ps.nGroups, ()) (hEffEq.symm ▸ hPng))
    (fun _ (ng, ()) hngEq => ?_)
  dsimp only [Blocks.get] at hngEq ⊢
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, i64])
    (fun (_, reg_hi, g, ()) =>
      g.toNat ≤ P.effNg ∧ f64IsFinite reg_hi = true ∧
      (∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi) ∧
      (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat reg_hi ≤
          finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
          ((if hlt : g.toNat < P.effNg then P.g0 ⟨g.toNat, hlt⟩ else P.p) : Rat) * Ecoord +
          (g.toNat : Rat) * Eblk))
    (fun (_, _, g, ()) => P.effNg - g.toNat)
    (fun J5 hJ5 => by
      fsteps_straight
      have h0 : finSum (fun _ : Fin P.effNg => (0 : Rat)) = 0 := by
        rw [finSum_const, Rat.mul_zero]
      have hEffPos : 0 < P.effNg := hEffEq ▸ hPngPos
      have hg00 : P.g0 ⟨0, hEffPos⟩ = 0 := P.hgPtr0
      refine hJ5 (j3, 0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero,
        ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩, fun s' _ => ?_⟩
      · change finSum (fun k : Fin P.effNg =>
          if k.val < 0 then P.blockPen k β 0 else 0) ≤ f64ValRat 0#64
        simp only [Nat.not_lt_zero, ↓reduceIte, h0, f64ValRat_zero]; exact Rat.le_refl
      · change f64ValRat 0#64 ≤ finSum (fun k : Fin P.effNg =>
          if k.val < 0 then P.blockPen k β (s' k) else 0) +
          ((if hlt : 0 < P.effNg then P.g0 ⟨0, hlt⟩ else P.p) : Rat) * Ecoord +
          ((0 : Nat) : Rat) * Eblk
        simp only [Nat.not_lt_zero, ↓reduceIte, h0, hEffPos, ↓reduceDIte, hg00, f64ValRat_zero,
          show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
        exact Rat.le_refl)
    (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
  rcases hinv5 with ⟨hgLe, hregF, hregSnd, hregUb⟩
  fsteps_straight
  refine wp_jnz_split (fun hgLtB => ?_) (fun hgGeB => ?_)
  · have hgLt : g.toNat < P.effNg := hngEq ▸ decide_eq_true_iff.mp hgLtB
    let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
    have hgLtNg : g.toNat < P.ng := hEffEq ▸ hgLt
    have hEffM : P.effNg ≤ bwenMaxDim := hEffEq ▸ Nat.le_trans P.hng P.hp.2
    have hgp0 : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtNg
    have hgp1 : g.toNat + 1 < pb.gPtrWs.length := hgpL.symm ▸ Nat.succ_lt_succ hgLtNg
    have hgkI : g.toNat < pb.gKindWs.length := hgkL.symm ▸ hgLtNg
    have hgwI : g.toNat < pb.gWws.length := hgwL.symm ▸ hgLtNg
    have hg1Nat : (g + 1#64).toNat = g.toNat + 1 := bv64_add1_max hgLt hEffM
    fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
      (fun Jg0 hJg0 => by
        fsteps_straight
        refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_f hngBeqF ?_; fsteps_straight
        refine wp_pu_ld_prob 10 ps.pGroupPtr hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_pu_ld_gPtr g hm4 hngNe0 rfl hgp0 ?_; fsteps_straight
        refine hJg0 _ ?_
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgp0 rfl]
        exact (hGpos hPngPos).1 gF.castSucc)
      (fun _ (g0, ()) hg0Eq => ?_)
    dsimp only [Blocks.get] at hg0Eq ⊢
    fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
      (fun Jg1 hJg1 => by
        fsteps_straight
        refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_f hngBeqF ?_; fsteps_straight
        refine wp_pu_ld_prob 10 ps.pGroupPtr hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_pu_ld_gPtr (g + 1#64) hm4 hngNe0 rfl (hg1Nat.symm ▸ hgp1) ?_; fsteps_straight
        refine hJg1 _ ?_
        rw [setWidth64_toNat_32,
          getElem_eq_getD pb.gPtrWs 0#32 (i := (g + 1#64).toNat) (j := g.toNat + 1)
            (hg1Nat.symm ▸ hgp1) hg1Nat]
        exact (hGpos hPngPos).1 gF.succ)
      (fun _ (g1, ()) hg1Eq => ?_)
    dsimp only [Blocks.get] at hg1Eq ⊢
    fsteps_straight
    refine wp_join_same_eb (ts := [i32]) (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
      (fun Jkd hJkd => by
        fsteps_straight
        refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_f hngBeqF ?_; fsteps_straight
        refine wp_pu_ld_prob 11 ps.pGroupKind hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_pu_ld_gKind g hm4 hngNe0 rfl hgkI ?_; fsteps_straight
        refine hJkd _ ?_
        rw [getElem_eq_getD pb.gKindWs 0#32 hgkI rfl]
        exact ((hGpos hPngPos).2 gF).1)
      (fun _ (kd, ()) hkdDec => ?_)
    dsimp only [Blocks.get] at hkdDec ⊢
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs =>
        f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
      (fun Jgw hJgw => by
        fsteps_straight
        refine wp_pu_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_f hngBeqF ?_; fsteps_straight
        refine wp_pu_ld_prob 12 ps.pGroupW hm4 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_pu_ld_gW g hm4 hngNe0 rfl hgwI ?_; fsteps_straight
        refine hJgw _ ?_
        rw [getElem_eq_getD pb.gWws 0#64 hgwI rfl]
        exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩)
      (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
    dsimp only [Blocks.get] at hgwF hgwV ⊢
    have hregUb' : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat reg_hi ≤ finSum (fun k : Fin P.effNg =>
          if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
          (P.g0 gF : Rat) * Ecoord + (g.toNat : Rat) * Eblk := fun s' hs' => by
      have h := hregUb s' hs'; simp only [hgLt, ↓reduceDIte] at h; exact h
    exact pu_grp_inner_t2_comp_wp T2 hAddHi hMulHi hSqrtHi hVal0 hbetaL hBetaFin hBoxFeas hm4
      hgLt hg0Eq hg1Eq hkdDec hgwF hgwV hregF hregSnd hregUb' fun j5' regAfter hAF hSnd' hUb' => by
        refine ih5 (j5', regAfter, g + 1#64, ())
          (by dsimp only; rw [hg1Nat]; exact nat_sub_succ_lt hgLt)
          ⟨hg1Nat ▸ hgLt, hAF, hg1Nat.symm ▸ hSnd', ?_⟩
        intro s' hs'; rw [hg1Nat]
        have h := hUb' s' hs'
        by_cases hnext : g.toNat + 1 < P.effNg
        · have hnext' : g.toNat + 1 < if (P.ng == 0) = true then 1 else P.ng := hnext
          simp only [hnext', ↓reduceDIte]
          have hcont : P.g1 gF = P.g0 ⟨g.toNat + 1, hnext⟩ := rfl
          rw [← hcont]; exact h
        · have hnext' : ¬g.toNat + 1 < if (P.ng == 0) = true then 1 else P.ng := hnext
          simp only [hnext', ↓reduceDIte]
          have hlast : g.toNat + 1 = P.effNg := Nat.le_antisymm hgLt (Nat.not_lt.mp hnext)
          have hgp : P.g1 gF = P.p := by
            unfold UnifiedProb.g1
            have heq : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by simp [gF, hlast])
            rw [heq]; exact P.hgPtrLast
          rw [← hgp]; exact h
  · have hgEq : g.toNat = P.effNg :=
      Nat.le_antisymm hgLe (Nat.not_lt.mp (hngEq ▸ decide_eq_false_iff_not.mp hgGeB))
    have hRegSndFull : ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
        finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) ≤ f64ValRat reg_hi := by
      obtain ⟨sβ, hsβ, hsum⟩ := hregSnd
      rw [hgEq] at hsβ hsum
      have hc : finSum (fun k : Fin P.effNg =>
          if k.val < P.effNg then P.blockPen k β (sβ k) else 0) =
          finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
        finSum_congr fun k => by simp [k.isLt]
      exact ⟨sβ, fun k => hsβ k k.isLt, hc ▸ hsum⟩
    have hRegUbFull : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat reg_hi ≤ finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) +
          (P.p : Rat) * Ecoord + (P.effNg : Rat) * Eblk := fun s' hs' => by
      have h := hregUb s' hs'
      rw [hgEq] at h; simp only [Nat.lt_irrefl, ↓reduceDIte] at h
      have hc : finSum (fun k : Fin P.effNg =>
          if k.val < P.effNg then P.blockPen k β (s' k) else 0) =
          finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) :=
        finSum_congr fun k => by simp [k.isLt]
      rwa [hc] at h
    have hFin := t2_final_P_hi_step T2 hBoxFeas hFitLo hFitUb hRegSndFull hRegUbFull
    fsteps_straight
    refine head_wp_call (vs := (fit_hi, reg_hi, ())) rfl
      (hAddHi (fit_hi, reg_hi, ()) m3 _ X ⟨hfitF, hregF, hFin.1, fun pHi hpF hpGe hpLe => ?_⟩)
    have hRes := hFin.2 pHi hpGe hpLe
    dsimp only; fsteps_straight
    fguard => _ hFinF
    · fsteps_straight
      refine wp_pu_st_out_phi hm4 rfl fun m' hm' => ?_
      fsteps_straight
      exact hRetTrue rWs3 aWs3 pHi m' hrL3 haL3 hm' hpF hRes
    · exact False.elim (not_iv_is_finite_false hpF hFinF)

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperT2CompSpec` on Tier-2 finite-box problems
(`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides). -/
public theorem bwen_primal_upper_t2_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec) :
    ∀ xs m Q X, bwenPrimalUpperT2CompSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, betaWs, w2nWs, out0, Rm, hm, hVal, hbetaL, hw2nL, hBetaFin, hBoxFeas, hQ⟩
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hBBoxFeas : T2.toBwen.BoxFeas β :=
    (P.toBwenProblem_boxFeas_iff T2.loVal T2.hiVal T2.hlo T2.hhi T2.hcurv β).mpr hBoxFeas
  exact bwen_primal_upper_comp_wp_cont (Reg :=
    T2.boxReg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
    hm hVal hbetaL hw2nL hBetaFin hBBoxFeas fun j3 r2_hi rWs3 aWs3 outJ mJoin hr3 ha3 hr2F hr2Lo
      hr2Ub hmJ =>
    pu_reg_t2_comp_wp T2 hAddHi hMulHi hSqrtHi hVal hbetaL hr3 ha3 hBetaFin hBoxFeas hr2F
      hr2Lo hr2Ub hmJ fun rWs aWs pHi m' hrL haL hm' hpF hRes => by
        refine hQ (rWs ++ aWs) { outJ with P_hi := pHi } m'
          (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_ hpF hBoxFeas hRes
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        dsimp only [PuMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL]
        exact fperm% hm'

#assert_std3 bwen_primal_upper_t2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperComp
