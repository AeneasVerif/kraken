/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2RescaleCertComp`: Tier-2 Rescale & Certification Completeness

Proves Tier-2 (`∀ j, 0 < P.rho j`) completeness (`<= std3`, zero `maxHeartbeats` overrides) for:
1. `bwen_rescale_kaczmarz_t2_comp_wp` (no-op since `rho[j] > 0` for all `j`),
2. `bwen_rescale_compute_alpha_t2_comp_wp` (returns `1.0` since `rho[j] > 0` and `is_pure = false`),
3. `bwen_rescale_dual_for_beta_t2_comp_wp` (copies `r`, scales by `1.0`, retry 0 succeeds!),
4. `bwen_check_cert_validated_t2_comp_wp` (returns `true`, `certified = 1#64`, `gap_hi ≤ tol`,
   plus full `UnifiedCertWitness`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2RescaleCertComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

public section

private structure BoxP (P : Prop) : Prop where
  unbox : P

private def T2HelperMem (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def T2RescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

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

private theorem effNg_le_max (P : UnifiedProb) : P.effNg ≤ bwenMaxDim := by
  unfold UnifiedProb.effNg
  by_cases h : (P.ng == 0) = true
  · simp only [h, ↓reduceIte]; exact Nat.le_trans P.hp.1 P.hp.2
  · simp only [h]; exact Nat.le_trans P.hng P.hp.2

private theorem valid_ng_zero {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (h0 : ps.nGroups = 0#64) : P.ng = 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  rw [h0] at hPng; exact hPng.symm

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : 0 < P.ng := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  exact Nat.pos_of_ne_zero (hPng ▸ fun h => hne (BitVec.eq_of_toNat_eq h))

private theorem effNg_of_zero {P : UnifiedProb} (h0 : P.ng = 0) : P.effNg = 1 := by
  unfold UnifiedProb.effNg; simp only [h0, beq_self_eq_true, ↓reduceIte]

private theorem effNg_of_pos {P : UnifiedProb} (hp : 0 < P.ng) : P.effNg = P.ng := by
  unfold UnifiedProb.effNg
  have hne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hp)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]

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

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem ldF64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [bv64_addr_idx8 a i]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem ldF64_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

private theorem wp_st_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val f64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem wp_st_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} {v : Arg Val i64} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := i64) v.val (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private theorem wp_t2h_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi)
    (fperm% [T2HelperMem, ProbMem, BwenProbMem, BwenProbStruct.toWords] hm), hk⟩

private theorem wp_t2h_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ps.pRho j)) ▸ loadVal_array64 hj
    (fperm% [T2HelperMem, ProbMem, BwenProbMem, BwenProbStruct.toWords] hm), hk⟩

private theorem t2h_grp_pos {probPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) (hne : ps.nGroups ≠ 0#64) :
    (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      (BwenProbMem probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold T2HelperMem ProbMem at hm; simp only [hne, ↓reduceIte] at hm; exact fperm% hm

private theorem wp_t2h_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (idx : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) (hne : ps.nGroups ≠ 0#64)
    (ha : a.val = ps.pGroupPtr + idx * 4#64) (hi : idx.toNat < pb.gPtrWs.length)
    (hk : wp Γ Q X (k (pb.gPtrWs[idx.toNat]'hi)) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gPtrWs[idx.toNat]'hi, (ha.trans (bv64_addr_idx4 ps.pGroupPtr idx)) ▸
    loadVal_array (t := i32) (by decide) hi (fperm% (t2h_grp_pos hm hne)), hk⟩

private theorem wp_t2h_ld_gKind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) (hne : ps.nGroups ≠ 0#64)
    (ha : a.val = ps.pGroupKind + g * 4#64) (hg : g.toNat < pb.gKindWs.length)
    (hk : wp Γ Q X (k (pb.gKindWs[g.toNat]'hg)) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gKindWs[g.toNat]'hg, (ha.trans (bv64_addr_idx4 ps.pGroupKind g)) ▸
    loadVal_array (t := i32) (by decide) hg (fperm% (t2h_grp_pos hm hne)), hk⟩

private theorem wp_t2h_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) (hne : ps.nGroups ≠ 0#64)
    (ha : a.val = ps.pGroupW + g * 8#64) (hg : g.toNat < pb.gWws.length)
    (hk : wp Γ Q X (k (pb.gWws[g.toNat]'hg)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.gWws[g.toNat]'hg, (ha.trans (bv64_addr_idx8 ps.pGroupW g)) ▸
    loadVal_array64 hg (fperm% (t2h_grp_pos hm hne)), hk⟩

private theorem t2_rescale_view_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenCertOutMem outPtr outL ⋆
        R)) m :=
  fperm% [T2RescaleMem, Shield] hm

private theorem t2_rescale_view_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m :=
  fperm% [T2RescaleMem, Shield] hm

private theorem t2_rescale_of_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m) :
    T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m :=
  fperm% [T2RescaleMem, Shield] hm

private theorem t2_fmul_one_exact {x y : BitVec 64}
    (hxF : f64IsFinite x = true) (hxAbs : (f64ValRat x).abs ≤ pow2Z 950)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d x)) y) :
    f64IsFinite y = true ∧ f64ValRat y = f64ValRat x := by
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow f64IsFinite_one hxF
  have heq : y = f64Mul 0x3FF0000000000000#64 x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
  have h1x : (f64ValRat 0x3FF0000000000000#64 * f64ValRat x).abs ≤ pow2Z 950 := by
    rw [f64ValRat_one, Rat.one_mul]; exact hxAbs
  have hyFin : f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h1x (by decide))
  have h := (fmul_isNearestF64 f64IsFinite_one hxF hyFin).2 x hxF
  rw [f64ValRat_one, Rat.one_mul, Rat.sub_self, show (0 : Rat).abs = 0 by decide,
    rat_abs_le_iff] at h
  refine ⟨heq ▸ hyFin, ?_⟩
  rw [heq]
  have hle : f64ValRat (f64Mul 0x3FF0000000000000#64 x) ≤ f64ValRat x := by
    have h1 := Rat.add_le_add_right (c := f64ValRat x).mpr h.2
    rwa [Rat.sub_add_cancel, Rat.zero_add] at h1
  have hge : f64ValRat x ≤ f64ValRat (f64Mul 0x3FF0000000000000#64 x) := by
    have h1 := Rat.add_le_add_right (c := f64ValRat x).mpr h.1
    rwa [Rat.sub_add_cancel, show (-0 : Rat) + f64ValRat x = f64ValRat x from Rat.zero_add _] at h1
  exact Rat.le_antisymm hle hge

private theorem t2_rho_eq_zero_false {w : BitVec 64} {r : Rat}
    (hwF : f64IsFinite w = true) (hwV : f64ValRat w = r) (hrPos : 0 < r) :
    fcmpLeaf .eq .d w 0#64 = false := by
  by_cases he : fcmpLeaf .eq .d w 0#64 = true
  · exfalso
    have h0 := (fcmpLeaf_eq_zero_iff hwF).mp he
    rw [hwV] at h0; exact Rat.ne_of_gt hrPos h0
  · exact Bool.eq_false_iff.mpr he

/-! ## 1. `bwen_rescale_kaczmarz_t2_comp_wp` (No-Op When `∀ j, 0 < P.rho j`) -/

public theorem bwen_rescale_kaczmarz_t2_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenRescaleKaczmarzT2CompSpec xs m Q X →
      Func.wp Γ bwen_rescale_kaczmarz_project_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, Rm, hm, hVal, hRhoPos, hQ⟩
  unfold Func.wp bwen_rescale_kaczmarz_project_body
  have hQp : BoxP (Q () mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hEffM : P.effNg ≤ bwenMaxDim := effNg_le_max P
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmH : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 Rm mem := hm
  clear hm
  fsteps_straight
  refine wp_t2h_ld_prob 0 ps.n hmH (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
  · fsteps_straight
    refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
    refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
    · fsteps_straight
      exact hJng (1#64, ()) (effNg_of_zero (valid_ng_zero hVal (beq_iff_eq.mp h0B))).symm
    · fsteps_straight
      have hne : ps.nGroups ≠ 0#64 :=
        fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
      refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      exact hJng (ps.nGroups, ()) (hPng.trans (effNg_of_pos (valid_ng_pos hVal hne)).symm)
  dsimp only [Blocks.get] at *; fsteps_straight
  refine wp_loop_inv_same (ts := [.bool, i64])
    (fun (hz, g, ()) => hz = false ∧ g.toNat ≤ P.effNg)
    (fun (_, g, ()) => P.effNg - g.toNat)
    (fun J2 hJ2 => by fsteps_straight; exact hJ2 (false, 0#64, ()) ⟨rfl, Nat.zero_le _⟩)
    (fun J2 (hz, g, ()) ⟨hhz, hgLe⟩ ih2 => ?_)
  subst hhz; fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun _ => ?_)
  · have hgLt : g.toNat < P.effNg := hngEq ▸ decide_eq_true_iff.mp hLtB
    let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
    have hg0E := valid_grp_g0 hVal hgLt
    have hg1E := valid_grp_g1 hVal hgLt
    fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
      (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0 => ?_)
    · fsteps_straight
      refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
      · fsteps_straight; exact hJg0 (0#64, ()) (hg0E.1 (beq_iff_eq.mp h0B))
      · have hne : ps.nGroups ≠ 0#64 :=
          fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
        obtain ⟨hgpL, hgpV⟩ := hg0E.2 hne
        fsteps_straight
        refine wp_t2h_ld_prob 10 ps.pGroupPtr hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_t2h_ld_gPtr g hmH hne rfl hgpL ?_; fsteps_straight
        refine hJg0 _ ?_
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgpL rfl]; exact hgpV
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
      (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1 => ?_)
    · fsteps_straight
      refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
      · fsteps_straight
        refine wp_t2h_ld_prob 1 ps.p hmH rfl (by decide) rfl ?_; fsteps_straight
        exact hJg1 (ps.p, ()) (hg1E.1 (beq_iff_eq.mp h0B))
      · have hne : ps.nGroups ≠ 0#64 :=
          fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
        obtain ⟨hgpL, hgpV⟩ := hg1E.2 hne
        have hg1N : (g + 1#64).toNat = g.toNat + 1 := bv64_add1_max hgLt hEffM
        fsteps_straight
        refine wp_t2h_ld_prob 10 ps.pGroupPtr hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_t2h_ld_gPtr (g + 1#64) hmH hne rfl (hg1N.symm ▸ hgpL) ?_; fsteps_straight
        refine hJg1 _ ?_
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (hg1N.symm ▸ hgpL) hg1N]
        exact hgpV
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [i32]) (fun _ => True)
      (fun Jkd hJkd => ?_) (fun _ (kd, ()) _ => ?_)
    · fsteps_straight
      refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJkd (0#32, ()) trivial)
        (fun hneB => ?_)
      have hne : ps.nGroups ≠ 0#64 :=
        fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
      have ⟨_, _, _, hgkL, _, _, _, _⟩ := valid_grp_lens hVal hgLt hne
      fsteps_straight
      refine wp_t2h_ld_prob 11 ps.pGroupKind hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_t2h_ld_gKind g hmH hne rfl hgkL ?_; fsteps_straight
      exact hJkd _ trivial
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun _ => True)
      (fun Jgw hJgw => ?_) (fun _ (gw, ()) _ => ?_)
    · fsteps_straight
      refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJgw (0#64, ()) trivial)
        (fun hneB => ?_)
      have hne : ps.nGroups ≠ 0#64 :=
        fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
      have ⟨_, _, _, _, hgwL, _, _, _⟩ := valid_grp_lens hVal hgLt hne
      fsteps_straight
      refine wp_t2h_ld_prob 12 ps.pGroupW hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_t2h_ld_gW g hmH hne rfl hgwL ?_; fsteps_straight
      exact hJgw _ trivial
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [.bool]) (fun (hz', ()) => hz' = false)
      (fun Jb hJb => ?_) (fun _ (hz', ()) hhz' => ?_)
    · fsteps_straight
      refine wp_join0_same_eb True (fun J0 hJ0 => ?_) (fun _ _ => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ0 trivial) (fun _ => ?_)
        fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ0 trivial)
          (fun _ => by fsteps_straight; exact hJb (false, ()) rfl)
      · dsimp only [Blocks.get] at *; fsteps_straight
        have hg01 : g0.toNat ≤ g1.toNat := hg0.symm ▸ hg1.symm ▸ Nat.le_of_lt (P.hgPtrMono gF)
        have hg1p : g1.toNat ≤ P.p := hg1.symm ▸ P.g1_le_p gF
        refine wp_loop_inv_same (ts := [.bool, i64])
          (fun (hz3, j, ()) => hz3 = false ∧ j.toNat ≤ g1.toNat)
          (fun (_, j, ()) => g1.toNat - j.toNat)
          (fun J3 hJ3 => by fsteps_straight; exact hJ3 (false, g0, ()) ⟨rfl, hg01⟩)
          (fun J3 (hz3, j, ()) ⟨hhz3, hjLe⟩ ih3 => ?_)
        subst hhz3; fsteps_straight
        refine wp_jnz_split (fun hjLtB => ?_)
          (fun _ => by fsteps_straight; exact hJb (false, ()) rfl)
        have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
        have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
        have hjRho : j.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjp
        let jF : Fin P.p := ⟨j.toNat, hjp⟩
        have hCj := hCoord jF
        have hgrho := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
        have hF := t2_rho_eq_zero_false (hgrho.symm ▸ hCj.2.2.2.2.1)
          (hgrho.symm ▸ hCj.2.2.2.2.2.1) (hRhoPos jF)
        fsteps_straight
        refine wp_join_same_eb (ts := [.bool]) (fun (hz', ()) => hz' = false)
          (fun Jj hJj => ?_) (fun _ (hz', ()) hhz' => ?_)
        · fsteps_straight
          refine wp_t2h_ld_prob 7 ps.pRho hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_t2h_ld_rho j hmH rfl hjRho ?_; fsteps_straight
          refine wp_jnz_f hF ?_; fsteps_straight; exact hJj (false, ()) rfl
        · dsimp only [Blocks.get] at *; subst hhz'; fsteps_straight
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_max hjp hpM
          exact ih3 (false, j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
            ⟨rfl, hj1 ▸ hjLt⟩
    · dsimp only [Blocks.get] at *; subst hhz'; fsteps_straight
      have hg1N : (g + 1#64).toNat = g.toNat + 1 := bv64_add1_max hgLt hEffM
      exact ih2 (false, g + 1#64, ()) (by dsimp only; rw [hg1N]; exact nat_sub_succ_lt hgLt)
        ⟨rfl, hg1N ▸ hgLt⟩
  · fsteps_straight
    refine wp_group_1 fun Jret hJret => ?_; fsteps_straight
    refine wp_jnz_f rfl ?_; fsteps_straight
    exact hQp.unbox

/-! ## 2. `bwen_rescale_compute_alpha_t2_comp_wp` (Returns `1.0` When `∀ j, 0 < P.rho j`) -/

public theorem bwen_rescale_compute_alpha_t2_comp_wp (Γ : Env)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureT2CompSpec) :
    ∀ xs m Q X, bwenRescaleComputeAlphaT2CompSpec xs m Q X →
      Func.wp Γ bwen_rescale_compute_alpha_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, Rm, hm, hVal, hRhoPos, hQ⟩
  unfold Func.wp bwen_rescale_compute_alpha_body
  have hQp : BoxP (Q (0x3FF0000000000000#64, ()) mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hp1 : 0 < P.p := P.hp.1; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hEffM : P.effNg ≤ bwenMaxDim := effNg_le_max P
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmH : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 Rm mem := hm
  clear hm
  fsteps_straight
  refine wp_t2h_ld_prob 0 ps.n hmH (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_t2h_ld_prob 1 ps.p hmH rfl (by decide) rfl ?_; fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
  · fsteps_straight
    refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
    refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
    · fsteps_straight
      exact hJng (1#64, ()) (effNg_of_zero (valid_ng_zero hVal (beq_iff_eq.mp h0B))).symm
    · fsteps_straight
      have hne : ps.nGroups ≠ 0#64 :=
        fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
      refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      exact hJng (ps.nGroups, ()) (hPng.trans (effNg_of_pos (valid_ng_pos hVal hne)).symm)
  dsimp only [Blocks.get] at *; fsteps_straight
  -- Loop 1 (`while (j < p)`): breaks immediately on `j = 0` since `rho[0] > 0`!
  refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
    (fun x => x) (fun (pz, _, ()) mlB => mlB = mem ∧ pz = false)
    (fun x => x) (fun (j9, ()) => P.p - j9.toNat)
    (fun (j9, ()) ml9 => ml9 = mem ∧ j9 = 0#64)
    (fun B9 (pz, j9, ()) mlB ⟨hmlB, hpzF⟩ => ?_)
    (fun B9 L9 (j9, ()) ml9 hB9 _ ⟨hml9, hj9⟩ => ?_)
    (fun _ _ _ hL9 => by fsteps_straight; exact hL9 (0#64, ()) mem ⟨rfl, rfl⟩)
  · rcases hmlB.symm with rfl; rcases hpzF with rfl; fsteps_straight
    -- Loop 2 (`while (g < ng && pure_zero_conj)`): exits immediately!
    refine wp_loop_inv_same (ts := [.bool, i64])
      (fun (pz10, _, ()) => pz10 = false) (fun _ => 0)
      (fun J10 hJ10 => by fsteps_straight; exact hJ10 (false, 0#64, ()) rfl)
      (fun J10 (pz10, g10, ()) hpz10 _ => ?_)
    subst hpz10; fsteps_straight
    refine wp_join0_same_eb True (fun Jex hJex => ?_) (fun _ _ => ?_)
    · fsteps_straight
      refine wp_jnz_split
        (fun _ => by fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight; exact hJex trivial)
        (fun _ => by fsteps_straight; exact hJex trivial)
    · dsimp only [Blocks.get] at *; fsteps_straight
      -- Loop 3 (`g < ng`): `alpha = 1.0` untouched across all groups!
      refine wp_loop_inv_same (ts := [i64, i64, f64])
        (fun (_, g11, alpha, ()) => alpha = 0x3FF0000000000000#64 ∧ g11.toNat ≤ P.effNg)
        (fun (_, g11, _, ()) => P.effNg - g11.toNat)
        (fun J11 hJ11 => by
          fsteps_straight
          exact hJ11 (j9, 0#64, 0x3FF0000000000000#64, ()) ⟨rfl, Nat.zero_le _⟩)
        (fun J11 (j11, g11, alpha, ()) ⟨hα1, hg11Le⟩ ih11 => ?_)
      subst hα1; fsteps_straight
      refine wp_jnz_split (fun hLtB => ?_) (fun _ => ?_)
      · have hgLt : g11.toNat < P.effNg := hngEq ▸ decide_eq_true_iff.mp hLtB
        let gF : Fin P.effNg := ⟨g11.toNat, hgLt⟩
        have hg0E := valid_grp_g0 hVal hgLt
        have hg1E := valid_grp_g1 hVal hgLt
        have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
        have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
        fsteps_straight
        refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
          (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0 => ?_)
        · fsteps_straight
          refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
          · fsteps_straight; exact hJg0 (0#64, ()) (hg0E.1 (beq_iff_eq.mp h0B))
          · have hne : ps.nGroups ≠ 0#64 :=
              fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
            obtain ⟨hgpL, hgpV⟩ := hg0E.2 hne
            fsteps_straight
            refine wp_t2h_ld_prob 10 ps.pGroupPtr hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_t2h_ld_gPtr g11 hmH hne rfl hgpL ?_; fsteps_straight
            refine hJg0 _ ?_
            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgpL rfl]; exact hgpV
        dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
          (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1 => ?_)
        · fsteps_straight
          refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
          · fsteps_straight
            refine wp_t2h_ld_prob 1 ps.p hmH rfl (by decide) rfl ?_; fsteps_straight
            exact hJg1 (ps.p, ()) (hg1E.1 (beq_iff_eq.mp h0B))
          · have hne : ps.nGroups ≠ 0#64 :=
              fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
            obtain ⟨hgpL, hgpV⟩ := hg1E.2 hne
            have hg1N : (g11 + 1#64).toNat = g11.toNat + 1 := bv64_add1_max hgLt hEffM
            fsteps_straight
            refine wp_t2h_ld_prob 10 ps.pGroupPtr hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_t2h_ld_gPtr (g11 + 1#64) hmH hne rfl (hg1N.symm ▸ hgpL) ?_; fsteps_straight
            refine hJg1 _ ?_
            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (hg1N.symm ▸ hgpL) hg1N]
            exact hgpV
        dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [i32]) (fun _ => True)
          (fun Jkd hJkd => ?_) (fun _ (kd, ()) _ => ?_)
        · fsteps_straight
          refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_jnz_split (fun _ => by fsteps_straight; exact hJkd (0#32, ()) trivial)
            (fun hneB => ?_)
          have hne : ps.nGroups ≠ 0#64 :=
            fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
          have ⟨_, _, _, hgkL, _, _, _, _⟩ := valid_grp_lens hVal hgLt hne
          fsteps_straight
          refine wp_t2h_ld_prob 11 ps.pGroupKind hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_t2h_ld_gKind g11 hmH hne rfl hgkL ?_; fsteps_straight
          exact hJkd _ trivial
        dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun _ => True)
          (fun Jgw hJgw => ?_) (fun _ (gw, ()) _ => ?_)
        · fsteps_straight
          refine wp_t2h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_jnz_split (fun _ => by fsteps_straight; exact hJgw (0#64, ()) trivial)
            (fun hneB => ?_)
          have hne : ps.nGroups ≠ 0#64 :=
            fun h => Bool.false_ne_true (hneB.symm.trans (beq_iff_eq.mpr h))
          have ⟨_, _, _, _, hgwL, _, _, _⟩ := valid_grp_lens hVal hgLt hne
          fsteps_straight
          refine wp_t2h_ld_prob 12 ps.pGroupW hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_t2h_ld_gW g11 hmH hne rfl hgwL ?_; fsteps_straight
          exact hJgw _ trivial
        dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [i64, f64])
          (fun xs => xs.2.1 = 0x3FF0000000000000#64) (fun Ja hJa => ?_)
          (fun _ (j11', a', ()) ha' => ?_)
        · fsteps_straight
          refine wp_join0_same_eb True (fun J0 hJ0 => ?_) (fun _ _ => ?_)
          · fsteps_straight
            refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ0 trivial) (fun _ => ?_)
            fsteps_straight
            refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ0 trivial) (fun _ => ?_)
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0x3FF0000000000000#64)
              (fun Js hJs => ?_) (fun _ (a', ()) ha' => by
                dsimp only [Blocks.get] at *; fsteps_straight; exact hJa (j11, a', ()) ha')
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_)
              (fun _ => by fsteps_straight; exact hJs (0x3FF0000000000000#64, ()) rfl)
            fsteps_straight
            refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
              (hPure (probPtr, g0, g1, ()) mem _ X ⟨ps, pb, P, _,
                fperm% [T2HelperMem] hmH,
                hVal, hg0.symm ▸ hg1.symm ▸ hg01, hg1.symm ▸ hg1p, hRhoPos, ?_⟩)
            dsimp only; fsteps_straight
            refine wp_jnz_f rfl ?_; fsteps_straight; exact hJs (0x3FF0000000000000#64, ()) rfl
          · dsimp only [Blocks.get] at *; fsteps_straight
            have hg01' : g0.toNat ≤ g1.toNat := hg0.symm ▸ hg1.symm ▸ Nat.le_of_lt hg01
            have hg1p' : g1.toNat ≤ P.p := hg1.symm ▸ hg1p
            refine wp_while_break_state (brkTs := [i64, f64]) (lpTs := [i64, f64])
              (fun x => x) (fun (_, aB, ()) mlB12 => mlB12 = mem ∧ aB = 0x3FF0000000000000#64)
              (fun x => x) (fun (j12, _, ()) => g1.toNat - j12.toNat)
              (fun (j12, a12, ()) ml12 =>
                ml12 = mem ∧ j12.toNat ≤ g1.toNat ∧ a12 = 0x3FF0000000000000#64)
              (fun _ (jB, aB, ()) _ ⟨hml, ha⟩ => by
                rcases hml.symm with rfl; rcases ha with rfl; fsteps_straight
                exact hJa (jB, 0x3FF0000000000000#64, ()) rfl)
              (fun _ _ (j12, a12, ()) _ hB12 ih12 ⟨hml, hj12Le, ha12⟩ => ?_)
              (fun _ _ _ hL12 => by
                fsteps_straight; exact hL12 (g0, 0x3FF0000000000000#64, ()) mem ⟨rfl, hg01', rfl⟩)
            rcases hml.symm with rfl; rcases ha12 with rfl; fsteps_straight
            refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by
              fsteps_straight; exact hB12 (j12, 0x3FF0000000000000#64, ()) mem ⟨rfl, rfl⟩)
            have hjLt : j12.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
            have hjp : j12.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p'
            have hjRho : j12.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjp
            let jF : Fin P.p := ⟨j12.toNat, hjp⟩
            have hCj := hCoord jF
            have hgrho := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
            have hF := t2_rho_eq_zero_false (hgrho.symm ▸ hCj.2.2.2.2.1)
              (hgrho.symm ▸ hCj.2.2.2.2.2.1) (hRhoPos jF)
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun (a', ()) => a' = 0x3FF0000000000000#64)
              (fun Jj hJj => ?_) (fun _ (a', ()) ha' => ?_)
            · fsteps_straight
              refine wp_t2h_ld_prob 7 ps.pRho hmH rfl (by decide) rfl ?_; fsteps_straight
              refine wp_t2h_ld_rho j12 hmH rfl hjRho ?_; fsteps_straight
              refine wp_jnz_f hF ?_; fsteps_straight
              exact hJj (0x3FF0000000000000#64, ()) rfl
            · dsimp only [Blocks.get] at *; subst ha'; fsteps_straight
              have hj1 : (j12 + 1#64).toNat = j12.toNat + 1 := bv64_add1_max hjp hpM
              exact ih12 (j12 + 1#64, 0x3FF0000000000000#64, ()) mem
                (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
                ⟨rfl, hj1 ▸ hjLt, rfl⟩
        · dsimp only [Blocks.get] at *; subst ha'; fsteps_straight
          have hg1N : (g11 + 1#64).toNat = g11.toNat + 1 := bv64_add1_max hgLt hEffM
          exact ih11 (j11', g11 + 1#64, 0x3FF0000000000000#64, ())
            (by dsimp only; rw [hg1N]; exact nat_sub_succ_lt hgLt)
            ⟨rfl, hg1N ▸ hgLt⟩
      · have h1gt0 : fcmpLeaf .gt .d 0x3FF0000000000000#64 0#64 = true := by decide
        fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun (aRet, ()) => aRet = 0x3FF0000000000000#64)
          (fun Ja hJa => ?_) (fun _ (aRet, ()) haRet => by
            dsimp only [Blocks.get] at *; subst haRet; fsteps_straight; exact hQp.unbox)
        fsteps_straight
        refine wp_jnz_t h1gt0 ?_; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun (a2, ()) => a2 = 0x3FF0000000000000#64)
          (fun J2 hJ2 => by
            fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
            exact hJ2 (0x3FF0000000000000#64, ()) rfl)
          (fun _ (a2, ()) ha2 => by
            dsimp only [Blocks.get] at *; subst ha2; fsteps_straight
            exact hJa (0x3FF0000000000000#64, ()) rfl)
  · subst hml9; subst hj9
    -- Iteration `j = 0`: `rho[0] > 0.0` is TRUE, immediately breaks with `pure_zero_conj = false`!
    let j0 : Fin P.p := ⟨0, hp1⟩
    have hC0 := hCoord j0
    have h0Rho : 0 < pb.rhoWs.length := hrhoL.symm ▸ hp1
    have hgrho := getElem_eq_getD pb.rhoWs 0#64 h0Rho rfl
    have hpos : 0 < f64ValRat (pb.rhoWs[0]'h0Rho) := by
      rw [hgrho, hC0.2.2.2.2.2.1]; exact hRhoPos j0
    have hT : fcmpLeaf .gt .d (pb.rhoWs[0]'h0Rho) 0#64 = true :=
      (fcmpLeaf_gt_zero_iff (hgrho.symm ▸ hC0.2.2.2.2.1)).mpr hpos
    fsteps_straight
    refine wp_jnz_t (decide_eq_true_iff.mpr (hPp.symm ▸ hp1)) ?_; fsteps_straight
    refine wp_t2h_ld_prob 7 ps.pRho hmH rfl (by decide) rfl ?_; fsteps_straight
    refine wp_t2h_ld_rho 0#64 hmH rfl h0Rho ?_; fsteps_straight
    refine wp_jnz_t hT ?_; fsteps_straight
    exact hB9 (false, 0#64, ()) ml9 ⟨rfl, rfl⟩

/-! ## 3. `bwen_rescale_dual_for_beta_t2_comp_wp` (Retry 0 Succeeds with `θ = r`) -/

public theorem bwen_rescale_dual_for_beta_t2_comp_wp (Γ : Env)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerT2CompSpec)
    (hKacz : Γ.Has "bwen_rescale_kaczmarz_project" bwenRescaleKaczmarzT2CompSpec)
    (hAlpha : Γ.Has "bwen_rescale_compute_alpha" bwenRescaleComputeAlphaT2CompSpec) :
    ∀ xs m Q X, bwenRescaleDualForBetaT2CompSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_for_beta_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, betaWs, rWs, thetaWs, out0, Rm, hm, hVal, hbetaNe, hbetaL, hrL, hthetaL,
      hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp, hrBd, hQ⟩
  unfold Func.wp bwen_rescale_dual_for_beta_body
  have hQp : BoxP _ := ⟨hQ⟩; clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hMrH950 : T2.boxReg.M_rHat ≤ pow2Z 950 :=
    Rat.le_trans (t2_pow2_bounds T2).2.1 (pow2Z_le_of_le (by decide))
  have hm0 : T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 Rm
    mem := hm
  obtain ⟨_, hHdr0⟩ := probMem_view_hdr
    (F := array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      BwenCertOutMem outPtr out0 ⋆ Rm)
    (fperm% [T2RescaleMem] hm0)
  clear hm
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hHdr0
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight
  -- Loop 1: copy `r` -> `theta_out`
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ P.n ∧
      ∃ thL, thL.length = P.n ∧
        T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL out0 Rm ml ∧
        ∀ k : Fin P.n, k.val < i.toNat → thL.getD k.val 0#64 = rWs.getD k.val 0#64)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1
      exact ⟨Nat.zero_le _, thetaWs, hthetaL, hm0, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J1 (i, ()) ml hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hiLe, thL, hthL, hmL, hEq1⟩
  have hRT := t2_rescale_view_r_theta hmL
  rw [sep_assoc] at hRT
  clear hm0 hHdr0 hLdN
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : i.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hiLtB
    have hiR : i.toNat < rWs.length := hrL.symm ▸ hiLt
    have hiTh : i.toNat < thL.length := hthL.symm ▸ hiLt
    fsteps_straight
    refine wp_ld (ldF64_mul8 (a := rPtr) (i := i) hiR hRT) ?_; fsteps_straight
    have hgr := getElem_eq_getD rWs 0#64 hiR rfl
    refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp
      (hgr.symm ▸ (hrBd ⟨i.toNat, hiLt⟩).1))) ?_
    fsteps_straight
    refine wp_ld (ldF64_mul8 (a := rPtr) (i := i) hiR hRT) ?_; fsteps_straight
    have hThF := t2_rescale_view_theta hmL
    refine wp_st_f64 thetaOutPtr i.toNat (addr_mul8 thetaOutPtr i i.toNat rfl) hThF hiTh
      fun m' hm' => ?_
    dsimp only [Arg.val] at hm'; fsteps_straight
    have h1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_max hiLt hnM
    refine ih1 (i + 1#64, ()) m' (by dsimp only; rw [h1]; exact nat_sub_succ_lt hiLt)
      ⟨h1 ▸ hiLt, thL.set i.toNat rWs[i.toNat], by rw [List.length_set, hthL],
        t2_rescale_of_theta hm', fun k hk => ?_⟩
    rw [h1] at hk
    by_cases hki : k.val = i.toNat
    · rw [hki, getD_set_self thL i.toNat _ 0#64 hiTh, hgr]
    · rw [GrindCheckers.Common.getD_set_ne thL i.toNat k.val _ 0#64 hki]
      exact hEq1 k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
  · have hiEq : i.toNat = P.n :=
      Nat.le_antisymm hiLe (Nat.not_lt.mp (hPn ▸ decide_eq_false_iff_not.mp hiGeB))
    have hAll1 : ∀ k : Fin P.n, thL.getD k.val 0#64 = rWs.getD k.val 0#64 :=
      fun k => hEq1 k (hiEq.symm ▸ k.isLt)
    clear hRT J1 ih1 hiLe hEq1
    fsteps_straight
    let Rext : Mem 64 → Prop := array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ Rm
    refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
      (hKacz (probPtr, thetaOutPtr, outPtr, ()) ml _ X
        ⟨ps, pb, P, thL, out0, Rext, fperm% [T2RescaleMem, Rext] hmL, hVal, T2.hρPos, ?_⟩)
    dsimp only; fsteps_straight
    refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
      (hAlpha (probPtr, thetaOutPtr, outPtr, ()) ml _ X
        ⟨ps, pb, P, thL, out0, Rext, fperm% [T2RescaleMem, Rext] hmL, hVal, T2.hρPos, ?_⟩)
    dsimp only; fsteps_straight
    -- Loop 2: `theta_out[i] = 1.0 * theta_out[i]`
    refine wp_loop_inv (ts := [i64])
      (fun (i14, ()) ml14 => i14.toNat ≤ P.n ∧
        ∃ th14, th14.length = P.n ∧
          T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs th14 out0 Rm ml14 ∧
          ∀ k : Fin P.n,
            f64IsFinite (th14.getD k.val 0#64) = true ∧
            f64ValRat (th14.getD k.val 0#64) = f64ValRat (rWs.getD k.val 0#64))
      (fun (i14, ()) _ => P.n - i14.toNat)
      (fun J14 hJ14 => by
        fsteps_straight; apply hJ14
        exact ⟨Nat.zero_le _, thL, hthL, hmL, fun k => by rw [hAll1 k]; exact ⟨(hrBd k).1, rfl⟩⟩)
      (fun J14 (i14, ()) ml14 hinv14 ih14 => ?_)
    rcases hinv14 with ⟨hi14Le, th14, hth14, hm14, hPres14⟩
    have hTh14 := t2_rescale_view_theta hm14
    fsteps_straight
    refine wp_jnz_split (fun hi14LtB => ?_) (fun _ => ?_)
    · have hiLt : i14.toNat < P.n := hPn ▸ decide_eq_true_iff.mp hi14LtB
      have hiTh : i14.toNat < th14.length := hth14.symm ▸ hiLt
      fsteps_straight
      refine wp_ld (ldF64_mul8 (a := thetaOutPtr) (i := i14) hiTh hTh14) ?_
      fsteps_straight; rename_i r hRel
      refine wp_st_f64 thetaOutPtr i14.toNat (addr_mul8 thetaOutPtr i14 i14.toNat rfl)
        hTh14 hiTh fun m14' hm14' => ?_
      dsimp only [Arg.val] at hm14'; fsteps_straight
      have h1 : (i14 + 1#64).toNat = i14.toNat + 1 := bv64_add1_max hiLt hnM
      have hgt := getElem_eq_getD th14 0#64 hiTh rfl
      have ⟨hcurF, hcurV⟩ := hPres14 ⟨i14.toNat, hiLt⟩
      have ⟨hyF, hyV⟩ := t2_fmul_one_exact (hgt.symm ▸ hcurF)
        (by rw [hgt, hcurV]; exact Rat.le_trans (hrBd ⟨i14.toNat, hiLt⟩).2.1 hMrH950) hRel
      refine ih14 (i14 + 1#64, ()) m14' (by dsimp only; rw [h1]; exact nat_sub_succ_lt hiLt)
        ⟨h1 ▸ hiLt, th14.set i14.toNat r, by rw [List.length_set, hth14],
          t2_rescale_of_theta hm14', fun k => ?_⟩
      by_cases hki : k.val = i14.toNat
      · rw [hki, GrindCheckers.Common.getD_set_self th14 i14.toNat r 0#64 hiTh, hyV, hgt, hcurV]
        exact ⟨hyF, rfl⟩
      · rw [GrindCheckers.Common.getD_set_ne th14 i14.toNat k.val r 0#64 hki]
        exact hPres14 k
    · clear hTh14 J14 ih14 hi14Le; fsteps_straight
      refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
        (fun x => x) (fun _ _ => False)
        (fun x => x) (fun (_, r15, ()) => 10 - r15.toNat)
        (fun (_, r15, ()) ml15 => r15 = 0#32 ∧ ml15 = ml14)
        (fun _ _ _ hFalse => False.elim hFalse)
        (fun _ _ (i15, r15, ()) ml15 _ _ ⟨hr15, hml15⟩ => ?_)
        (fun _ _ _ hL15 => by fsteps_straight; exact hL15 (i14, 0#32, ()) ml14 ⟨rfl, rfl⟩)
      subst hr15 hml15; fsteps_straight
      refine wp_jnz_t (by decide) ?_; fsteps_straight
      refine head_wp_call (vs := (probPtr, betaPtr, thetaOutPtr, outPtr, ())) rfl
        (hDual (probPtr, betaPtr, thetaOutPtr, outPtr, ()) ml15 _ X
          ⟨ps, pb, P, T2, betaWs, th14, out0, array64 rPtr rWs ⋆ Rm,
            fperm% [T2RescaleMem] hm14, hVal, hbetaNe, hbetaL, hth14, hBetaFin, hBoxFeas, hIdent,
            hβNear, hIdentFp,
            fun i => ⟨(hPres14 i).1,
              by dsimp only; rw [(hPres14 i).2]; exact (hrBd i).2.1,
              by dsimp only; rw [(hPres14 i).2]; exact (hrBd i).2.2⟩,
            fun out' m' _ hm' _ _ _ _ => ?_⟩)
      dsimp only; fsteps_straight
      refine wp_jnz_t rfl ?_; fsteps_straight
      exact hQp.unbox th14 out' m' hth14 (fperm% hm') hPres14

/-! ## 4. `bwen_check_cert_validated_t2_comp_wp` (`certified = 1#64`, `gap_hi ≤ tol`) -/

private theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]; exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · simp only [h]; exact h
  · simp only [h, ↓reduceIte]; exact Rat.le_refl

private theorem rat_min_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b := by
  change 0 ≤ if a ≤ b then a else b
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_right c h1) (rat_add_le_left b h2)

private theorem rat_sub_nonneg {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := rat_add_le_right (-a) h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_mul_div_cancel_left {a b : Rat} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [Rat.div_def, Rat.mul_comm b a⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem rat_div_div_half {ρ x : Rat} : x / (ρ / 2) = (2 / ρ) * x := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.mul_comm x]

private theorem pow2Z_mul_pow2 (k : Nat) (e e' : Int) (he : (k : Int) + e = e') :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z e' := by
  rw [← he, pow2Z_add, pow2Z_nat_eq k]

private theorem rat_half_le_one : (1 / 2 : Rat) ≤ 1 := by
  have h := rat_div_le_div_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (by decide : (0 : Rat) < 2)
  rw [Rat.div_def (2 : Rat) 2, Rat.mul_inv_cancel 2 (by decide)] at h
  exact h

private theorem rat_two_div_four : (2 : Rat) / 4 = 1 / 2 := by
  have h4 : (4 : Rat) = (2 : Rat) * 2 := by
    change ((2 * 2 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
    exact Rat.natCast_mul 2 2
  rw [h4, Rat.div_def, Rat.inv_mul_rev, ← Rat.mul_assoc,
    Rat.mul_inv_cancel 2 (by decide), Rat.one_mul, Rat.div_def, Rat.one_mul]

private theorem rat_add2_eq_pow2 (e e' : Int) (he : (1 : Int) + e = e') :
    pow2Z e + pow2Z e = pow2Z e' := by
  rw [← pow2Z_mul_pow2 1 e e' he]
  have h2 : ((2 ^ 1 : Nat) : Rat) = (1 : Rat) + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem rat_add4_eq_pow2 (e e' : Int) (he : (2 : Int) + e = e') :
    pow2Z e + pow2Z e + pow2Z e + pow2Z e = pow2Z e' := by
  rw [← pow2Z_mul_pow2 2 e e' he]
  have h4 : ((2 ^ 2 : Nat) : Rat) = (1 : Rat) + 1 + 1 + 1 := by
    have h2 : ((2 : Nat) : Rat) = (1 : Rat) + 1 := Rat.natCast_add 1 1
    have h3 : ((3 : Nat) : Rat) = ((2 : Nat) : Rat) + 1 := Rat.natCast_add 2 1
    have h4' : ((4 : Nat) : Rat) = ((3 : Nat) : Rat) + 1 := Rat.natCast_add 3 1
    change ((4 : Nat) : Rat) = _; rw [h4', h3, h2]
  rw [h4, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]

private theorem rat_add3_le_pow2 (e e' : Int) (he : (2 : Int) + e = e') :
    pow2Z e + pow2Z e + pow2Z e ≤ pow2Z e' := by
  have h := rat_add_le_left (pow2Z e + pow2Z e + pow2Z e) (Rat.le_of_lt (pow2Z_pos e))
  rw [Rat.add_zero, rat_add4_eq_pow2 e e' he] at h
  exact h

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca)

private theorem rat_rearr_5 (D Ep X B Ed : Rat) :
    (D + Ep) + (X + B + Ed) = (D + X) + (B + Ep + Ed) := by
  rw [← Rat.add_assoc (D + Ep) (X + B) Ed, ← Rat.add_assoc (D + Ep) X B,
    Rat.add_assoc D Ep X, Rat.add_comm Ep X, ← Rat.add_assoc D X Ep,
    Rat.add_assoc (D + X) Ep B, Rat.add_comm Ep B,
    Rat.add_assoc (D + X) (B + Ep) Ed]

private theorem t2_beta_near {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {sβ : Fin P.effNg → Rat} {tolVal : Rat}
    (hBox : P.BoxFeas β) (hsβ : P.NormBounds β sβ)
    (hTarget : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤
      min ((tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident) :
    normSq (vecSub β T2.βstar) ≤ (2 / T2.R.ρMin) * (P.unifiedObj β sβ -
      P.unifiedObj T2.βstar T2.sStar) ∧
    normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
  have hρMin := T2.R.hρMinPos
  have hρNe : T2.R.ρMin ≠ 0 := Rat.ne_of_gt hρMin
  have hHalfPos : (0 : Rat) < T2.R.ρMin / 2 := rat_div_pos hρMin (by decide)
  have hHalfNe : T2.R.ρMin / 2 ≠ 0 := Rat.ne_of_gt hHalfPos
  have hDist := unifiedObj_strong_convex_dist_sq_rat P hρMin T2.R.hrhoLo hBox hsβ
    T2.hsc.2.1 T2.hsc.2.2.1 T2.hsc.2.2.2.1
  have hDistDiv : normSq (vecSub β T2.βstar) ≤ (2 / T2.R.ρMin) * (P.unifiedObj β sβ -
      P.unifiedObj T2.βstar T2.sStar) := by
    have h1 := rat_div_le_div_of_nonneg_right hDist hHalfPos
    rw [Rat.mul_comm (T2.R.ρMin / 2), Rat.mul_div_cancel hHalfNe,
      rat_div_div_half] at h1
    exact h1
  refine ⟨hDistDiv, ?_⟩
  have hMinR : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident :=
    Rat.le_trans hTarget (rat_min_le_right _ _)
  have h1 := Rat.mul_le_mul_of_nonneg_left hMinR (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin)
  unfold Tier2DualGapRegime.ε_ident at h1
  have h2 : (2 / T2.R.ρMin) * (T2.R.ρMin / 4) = (1 / 2 : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc T2.R.ρMin⁻¹,
      Rat.inv_mul_cancel _ hρNe, Rat.one_mul, ← Rat.div_def]
    exact rat_two_div_four
  rw [← Rat.mul_assoc, h2] at h1
  have hmnNN : 0 ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) :=
    rat_min_nonneg (ratSq_nonneg _) (ratSq_nonneg _)
  have hhalfLe : (1 / 2 : Rat) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
    have h := Rat.mul_le_mul_of_nonneg_right rat_half_le_one hmnNN
    rwa [Rat.one_mul] at h
  exact Rat.le_trans hDistDiv (Rat.le_trans h1 hhalfLe)

private theorem t2_checkCert_gap_math {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {_θ : RVec P.n} {sβ sβ' : Fin P.effNg → Rat}
    {pHi dLo tolVal : Rat}
    (hBox : P.BoxFeas β) (hsβ : P.NormBounds β sβ) (_hsβ' : P.NormBounds β sβ')
    (_hEcertLt : T2.E_cert_t2 < tolVal)
    (hTarget : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤
      min ((tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident)
    (hPhiLo : P.unifiedObj β sβ' ≤ pHi)
    (hPhiUbAll : ∀ s' : Fin P.effNg → Rat,
      P.NormBounds β s' → pHi ≤ P.unifiedObj β s' + T2.E_primal_t2)
    (hWeakD : dLo ≤ P.unifiedObj β sβ')
    (hDloAbs : dLo.abs ≤ pow2Z 800)
    (hDloGap : P.unifiedObj T2.βstar T2.sStar - dLo ≤
      (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) +
      (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_dual_t2) :
    normSq (vecSub β T2.βstar) ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ∧
    (pHi - dLo).abs ≤ pow2Z 950 ∧
    ∀ gapHi : Rat,
      pHi - dLo ≤ gapHi →
      gapHi ≤ pHi - dLo + 4 * u64 * (pHi - dLo).abs + 4 * eta64 →
      0 ≤ gapHi ∧ gapHi ≤ tolVal := by
  have hρMin := T2.R.hρMinPos
  obtain ⟨hDistDiv, hβNear⟩ := t2_beta_near T2 hBox hsβ hTarget
  have hDiffNN : 0 ≤ pHi - dLo := rat_sub_nonneg (Rat.le_trans hWeakD hPhiLo)
  have hPhi900 : pHi ≤ pow2Z 900 := by
    have ⟨hMr221, _, _, _, _, _, _, _, _, _, hMregT2Ge, _, hMreg0, hMreg363, _, _, _, _⟩ :=
      t2_pow2_bounds T2
    have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
    have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
    have hfitUb : normSq (P.res β) ≤ T2.boxReg.M_fit := by
      unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.boxReg.M_r_nonneg]
        have h1 := rat_abs_add_le (P.y i) (-(finSum fun j : Fin P.p => P.X i j * β j))
        rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
        have h2 : (finSum fun j : Fin P.p =>
          P.X i j * β j).abs ≤ (P.p : Rat) * T2.R.M_X * T2.R.M_β := by
          have ha := finSum_abs_le_l1 (fun j : Fin P.p => P.X i j * β j); unfold l1Norm at ha
          have hb : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ finSum (fun _ : Fin P.p =>
            T2.R.M_X * T2.R.M_β) :=
            finSum_le fun j => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j)
                (Tier2PrimalComp.t2_pen_coord_bd T2 hBox j).1
          rw [finSum_const, ← Rat.mul_assoc] at hb
          exact Rat.le_trans ha hb
        exact Rat.le_trans h1 (rat_add_le_add (T2.R.hy i) h2))
    have hMfit470 : T2.boxReg.M_fit ≤ pow2Z 470 := by
      unfold BwenBoxRegime.M_fit
      have h1 := pow2Z_mul_le_z T2.boxReg.M_r_nonneg T2.boxReg.M_r_nonneg hMr221 hMr221
        (by decide : (221 : Int) + 221 ≤ 442)
      have h2 := pow2Z_mul_le_z Rat.natCast_nonneg (ratSq_nonneg _) hn20 h1
        (by decide : (20 : Int) + 442 ≤ 462)
      exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
    let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
    have hTightNB : P.NormBounds β sTight := fun k => by
      refine ⟨rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _, ?_⟩
      have aux : ∀ m, P.g0 k ≤ m → m ≤ P.p →
          rangeSum (P.g0 k) m (fun c => ratSq (β c)) ≤ ratSq (rangeSum (P.g0 k) m (fun c =>
            (β c).abs)) := by
        intro m hm0 hmp; induction m with
        | zero =>
          have h0 : P.g0 k = 0 := Nat.eq_zero_of_le_zero hm0
          rw [h0, rangeSum_empty, rangeSum_empty]; unfold ratSq
          rw [Rat.mul_zero]; exact Rat.le_refl
        | succ m ih =>
          by_cases heq : P.g0 k = m + 1
          · rw [heq, rangeSum_empty, rangeSum_empty]; unfold ratSq; rw [Rat.mul_zero]
            exact Rat.le_refl
          · have hm0' : P.g0 k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm0 heq)
            have hmLt : m < P.p := Nat.lt_of_succ_le hmp
            rw [rangeSum_step hm0' hmLt, rangeSum_step hm0' hmLt]
            have hp := ih hm0' (Nat.le_of_lt hmLt)
            let A := rangeSum (P.g0 k) m (fun c => (β c).abs)
            let B := (β ⟨m, hmLt⟩).abs
            have hnnA : 0 ≤ A := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
            have hcross : 0 ≤ A * B := Rat.mul_nonneg hnnA (rat_abs_nonneg _)
            have hexp : ratSq (A + B) = ratSq A + (A * B + A * B) + ratSq B := by
              unfold ratSq
              rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm B A,
                Rat.add_assoc (A * A), ← Rat.add_assoc (A * B) (A * B), ← Rat.add_assoc]
            rw [hexp, rat_abs_sq]
            have hmid : ratSq A ≤ ratSq A + (A * B + A * B) := by
              have h := rat_add_le_left (ratSq A) (Rat.add_nonneg hcross hcross)
              rwa [Rat.add_zero] at h
            exact rat_add_le_right _ (Rat.le_trans hp hmid)
      exact aux (P.g1 k) (Nat.le_of_lt (P.hgPtrMono k)) (P.g1_le_p k)
    have hObjTight : P.unifiedObj β sTight ≤ T2.boxReg.M_fit + T2.M_reg_t2 := by
      have hreg := Tier2PrimalComp.t2_prefix_blockPen_le_M_reg T2 hBox P.effNg
      dsimp only at hreg
      have heq : finSum (fun k : Fin P.effNg =>
        if k.val < P.effNg then P.blockPen k β (sTight k) else 0) =
          finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) := finSum_congr fun k =>
            by simp [k.isLt]
      have hreg2 : finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) ≤ T2.M_reg_t2 := by
        rw [← heq]; exact hreg.2
      have hfitHalf : (1 / 2) * normSq (P.res β) ≤ T2.boxReg.M_fit := by
        have h := Rat.mul_le_mul_of_nonneg_right rat_half_le_one (normSq_nonneg (P.res β))
        rw [Rat.one_mul] at h
        exact Rat.le_trans h hfitUb
      exact rat_add_le_add hfitHalf hreg2
    have hEp475 : T2.E_primal_t2 ≤ pow2Z 475 := by
      unfold Tier2DualGapRegime.E_primal_t2 BwenBoxRegime.E_primal_hi
      have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
      have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
      have hnpNN : (0 : Rat) ≤ (P.n : Rat) * (P.p : Rat) := Rat.mul_nonneg hnNN hpNN
      have hp1NN : (0 : Rat) ≤ (P.p : Rat) + 1 := Rat.add_nonneg hpNN (by decide)
      have hnp : (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 42 := by
        have hm := pow2Z_mul_le_z hnNN hpNN hn20 hp20 (by decide : (20 : Int) + 20 ≤ 40)
        have h1 : (P.n : Rat) ≤ pow2Z 40 := Rat.le_trans hn20 (pow2Z_le_of_le (by decide))
        have h2 : (P.p : Rat) ≤ pow2Z 40 := Rat.le_trans hp20 (pow2Z_le_of_le (by decide))
        have h3 : (1 : Rat) ≤ pow2Z 40 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
        have hsum := rat_add_le_add (rat_add_le_add (rat_add_le_add hm h1) h2) h3
        rwa [rat_add4_eq_pow2 40 42 (by decide)] at hsum
      have hp121 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
        have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
        have hsum := rat_add_le_add hp20 h1
        rwa [rat_add2_eq_pow2 20 21 (by decide)] at hsum
      have h512u : 512 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 ≤ 1 := by
        have h1 : (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 42 := by
          have hle : (P.n : Rat) + (P.p : Rat) + 1 ≤
              (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 := by
            have := rat_add_le_right (P.n : Rat) hnpNN
            rw [Rat.zero_add] at this
            exact rat_add_le_right 1 (rat_add_le_right (P.p : Rat) this)
          exact Rat.le_trans hle hnp
        have h512 : 512 * ((P.n : Rat) + (P.p : Rat) + 1) ≤ pow2Z 51 := by
          have hm := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 512)
          rw [show (512 : Rat) * pow2Z 42 = ((2 ^ 9 : Nat) : Rat) * pow2Z 42 from rfl,
            pow2Z_mul_pow2 9 42 51 (by decide)] at hm
          exact hm
        have hnn : (0 : Rat) ≤ 512 * ((P.n : Rat) + (P.p : Rat) + 1) :=
          Rat.mul_nonneg (by decide) (Rat.add_nonneg (Rat.add_nonneg hnNN hpNN) (by decide))
        have hm := pow2Z_mul_le_z hnn (Rat.le_of_lt u64_pos) h512 u64_le_pow2Z_z
          (by decide : (51 : Int) + (-53) ≤ 0)
        rwa [pow2Z_zero] at hm
      have h256u : 256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 ≤ 1 := by
        have hsq := pow2Z_mul_le_z hp1NN hp1NN hp121 hp121 (by decide : (21 : Int) + 21 ≤ 42)
        have h256 : 256 * (((P.p : Rat) + 1) * ((P.p : Rat) + 1)) ≤ pow2Z 50 := by
          have hm := Rat.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Rat) ≤ 256)
          rw [show (256 : Rat) * pow2Z 42 = ((2 ^ 8 : Nat) : Rat) * pow2Z 42 from rfl,
            pow2Z_mul_pow2 8 42 50 (by decide)] at hm
          exact hm
        have hnn : (0 : Rat) ≤ 256 * (((P.p : Rat) + 1) * ((P.p : Rat) + 1)) :=
          Rat.mul_nonneg (by decide) (Rat.mul_nonneg hp1NN hp1NN)
        have hm := pow2Z_mul_le_z hnn (Rat.le_of_lt u64_pos) h256 u64_le_pow2Z_z
          (by decide : (50 : Int) + (-53) ≤ 0)
        rw [pow2Z_zero, ← Rat.mul_assoc 256] at hm; exact hm
      have hMreg1 : T2.boxReg.M_reg ≤ T2.M_reg_t2 := by
        unfold Tier2DualGapRegime.M_reg_t2
        have h1 := rat_add_le_left T2.boxReg.M_reg hMregT2Ge
        rwa [Rat.add_zero] at h1
      have ht1 : 512 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * (T2.boxReg.M_fit + T2.boxReg.M_reg) ≤
          T2.boxReg.M_fit + T2.boxReg.M_reg := by
        have h := Rat.mul_le_mul_of_nonneg_right h512u
          (Rat.add_nonneg T2.boxReg.M_fit_nonneg T2.boxReg.M_reg_nonneg)
        rwa [Rat.one_mul] at h
      have ht3 : 256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) ≤
          T2.M_reg_t2 + 1 := by
        have h := Rat.mul_le_mul_of_nonneg_right h256u
          (Rat.add_nonneg hMreg0 (by decide : (0 : Rat) ≤ 1))
        rwa [Rat.one_mul] at h
      have ht2 : 512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) +
        1) * (T2.boxReg.M_r + T2.R.M_ρ + 1) * eta64 ≤ pow2Z 470 := by
        have hR : T2.boxReg.M_r + T2.R.M_ρ + 1 ≤ pow2Z 223 := by
          have h1 : T2.R.M_ρ ≤ pow2Z 221 :=
            Rat.le_trans T2.R.hNoOverflow.2.2.2.2.1 (pow2Z_le_of_le (by decide))
          have h2 : (1 : Rat) ≤ pow2Z 221 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
          have hsum := rat_add_le_add (rat_add_le_add hMr221 h1) h2
          exact Rat.le_trans hsum (rat_add3_le_pow2 221 223 (by decide))
        have h512 : 512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) ≤
            pow2Z 51 := by
          have hm := Rat.mul_le_mul_of_nonneg_left hnp (by decide : (0 : Rat) ≤ 512)
          rw [show (512 : Rat) * pow2Z 42 = ((2 ^ 9 : Nat) : Rat) * pow2Z 42 from rfl,
            pow2Z_mul_pow2 9 42 51 (by decide)] at hm
          exact hm
        have hnn1 : (0 : Rat) ≤ 512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) :=
          Rat.mul_nonneg (by decide)
            (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg hnpNN hnNN) hpNN) (by decide))
        have hnn2 : (0 : Rat) ≤ T2.boxReg.M_r + T2.R.M_ρ + 1 :=
          Rat.add_nonneg (Rat.add_nonneg T2.boxReg.M_r_nonneg T2.R.hMρ) (by decide)
        have hm1 := pow2Z_mul_le_z hnn1 hnn2 h512 hR (by decide : (51 : Int) + 223 ≤ 274)
        exact pow2Z_mul_le_z (Rat.mul_nonneg hnn1 hnn2) (Rat.le_of_lt eta64_pos)
          hm1 eta64_le_pow2Z_z (by decide : (274 : Int) + (-1075) ≤ 470)
      have ht4 : 256 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 ≤ pow2Z 470 := by
        have hW : T2.R.M_w + T2.R.M_β + 1 ≤ pow2Z 102 := by
          have h1 : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
          have hsum := rat_add_le_add (rat_add_le_add T2.R.hNoOverflow.2.2.2.2.2.1
            T2.R.hNoOverflow.2.2.1) h1
          exact Rat.le_trans hsum (rat_add3_le_pow2 100 102 (by decide))
        have h256 : 256 * ((P.p : Rat) + 1) ≤ pow2Z 29 := by
          have hm := Rat.mul_le_mul_of_nonneg_left hp121 (by decide : (0 : Rat) ≤ 256)
          rw [show (256 : Rat) * pow2Z 21 = ((2 ^ 8 : Nat) : Rat) * pow2Z 21 from rfl,
            pow2Z_mul_pow2 8 21 29 (by decide)] at hm
          exact hm
        have hnn1 : (0 : Rat) ≤ 256 * ((P.p : Rat) + 1) := Rat.mul_nonneg (by decide) hp1NN
        have hnn2 : (0 : Rat) ≤ T2.R.M_w + T2.R.M_β + 1 :=
          Rat.add_nonneg (Rat.add_nonneg T2.R.hMw T2.R.hMβ) (by decide)
        have hm1 := pow2Z_mul_le_z hnn1 hnn2 h256 hW (by decide : (29 : Int) + 102 ≤ 131)
        exact pow2Z_mul_le_z (Rat.mul_nonneg hnn1 hnn2) (Rat.le_of_lt eta64_pos)
          hm1 eta64_le_pow2Z_z (by decide : (131 : Int) + (-1075) ≤ 470)
      have hMreg470 : T2.M_reg_t2 ≤ pow2Z 470 := Rat.le_trans hMreg363 (pow2Z_le_of_le (by decide))
      have h1_470 : (1 : Rat) ≤ pow2Z 470 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
      have ht1' : 512 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 *
          (T2.boxReg.M_fit + T2.boxReg.M_reg) ≤ pow2Z 470 + pow2Z 470 :=
        Rat.le_trans ht1 (rat_add_le_add hMfit470 (Rat.le_trans hMreg1 hMreg470))
      have ht3' : 256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) ≤
          pow2Z 470 + pow2Z 470 :=
        Rat.le_trans ht3 (rat_add_le_add hMreg470 h1_470)
      have hρEq : T2.boxReg.M_ρ = T2.R.M_ρ := rfl
      rw [hρEq]
      have hsum := rat_add_le_add (rat_add_le_add (rat_add_le_add ht1' ht2) ht3') ht4
      have h6le32 : (pow2Z 470 + pow2Z 470) + pow2Z 470 + (pow2Z 470 + pow2Z 470) + pow2Z 470 ≤
          pow2Z 475 := by
        have h2a := rat_add2_eq_pow2 470 471 (by decide)
        rw [h2a]
        have h1 : pow2Z 471 + pow2Z 470 ≤ pow2Z 471 + pow2Z 471 :=
          rat_add_le_left _ (pow2Z_le_of_le (by decide))
        have h2 : pow2Z 471 + pow2Z 470 + pow2Z 471 + pow2Z 470 ≤
            pow2Z 471 + pow2Z 471 + pow2Z 471 + pow2Z 471 :=
          rat_add_le_add (rat_add_le_right _ h1) (pow2Z_le_of_le (by decide))
        rw [rat_add4_eq_pow2 471 473 (by decide)] at h2
        exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
      exact Rat.le_trans hsum h6le32
    have hPhiTight := hPhiUbAll sTight hTightNB
    have hMfit475 : T2.boxReg.M_fit ≤ pow2Z 475 :=
      Rat.le_trans hMfit470 (pow2Z_le_of_le (by decide))
    have hMreg475 : T2.M_reg_t2 ≤ pow2Z 475 := Rat.le_trans hMreg363 (pow2Z_le_of_le (by decide))
    have hsum := Rat.le_trans hPhiTight
      (rat_add_le_add (Rat.le_trans hObjTight (rat_add_le_add hMfit475 hMreg475)) hEp475)
    exact Rat.le_trans (Rat.le_trans hsum (rat_add3_le_pow2 475 477 (by decide)))
      (pow2Z_le_of_le (by decide))
  have hPhiUb : pHi ≤ P.unifiedObj β sβ + T2.E_primal_t2 := hPhiUbAll sβ hsβ
  have hSub950 : (pHi - dLo).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hDiffNN]
    have hnegDlo : -dLo ≤ pow2Z 800 := by
      have h1 := (rat_abs_le_iff.mp hDloAbs).1
      have h2 := rat_add_le_right (pow2Z 800) (rat_add_le_left (-dLo) h1)
      rw [Rat.add_comm (-dLo) (-pow2Z 800), Rat.add_assoc, Rat.add_comm (-dLo) (pow2Z 800),
        ← Rat.add_assoc (-pow2Z 800), Rat.neg_add_cancel, Rat.zero_add,
        Rat.add_comm (-dLo) dLo, Rat.add_neg_cancel, Rat.zero_add] at h2
      exact h2
    have h800 : -dLo ≤ pow2Z 900 := Rat.le_trans hnegDlo (pow2Z_le_of_le (by decide))
    have hsum : pHi - dLo ≤ pow2Z 900 + pow2Z 900 := by
      rw [Rat.sub_eq_add_neg]; exact rat_add_le_add hPhi900 h800
    rw [rat_add2_eq_pow2 900 901 (by decide)] at hsum
    exact Rat.le_trans hsum (pow2Z_le_of_le (by decide))
  refine ⟨hβNear, hSub950, fun gapHi hgapGe hgapLe => ?_⟩
  have hCblkNN : 0 ≤ T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
    (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
    have hδPos := T2.hsc.1
    have h1 : 0 ≤ T2.C_blk_dual := by
      unfold Tier2DualGapRegime.C_blk_dual
      have ha := rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw)
        (by decide : (0 : Rat) < 2)
      have hb := rat_div_nonneg T2.R.hMw hδPos
      have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
      have hc := rat_div_nonneg (Rat.add_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
          (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a := P.p)))
          (ratSq_nonneg T2.R.M_w))
        (rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 256)
          (ratSq_nonneg T2.R.M_w)) hδ2)) hρMin
      exact Rat.add_nonneg (Rat.add_nonneg ha hb) hc
    have h2 : 0 ≤ T2.C_coord_global := by
      unfold Tier2DualGapRegime.C_coord_global
      exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := P.n)))
        (ratSq_nonneg T2.R.M_X))
        (Rat.add_nonneg (by decide)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
            (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg T2.R.M_X)))) hρMin
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
      (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg T2.R.M_X)
    exact Rat.add_nonneg (Rat.add_nonneg h1 (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h2)) h3
  have hCdualPos : 0 < T2.C_dual_t2 := by
    unfold Tier2DualGapRegime.C_dual_t2
    have hnn := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin) hCblkNN
    have h1 := rat_add_le_left (1 : Rat) hnn
    rw [Rat.add_zero] at h1
    exact rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) h1
  have hMinL : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤
      (tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2) :=
    Rat.le_trans hTarget (rat_min_le_left _ _)
  have hSubLe : pHi - dLo ≤ T2.C_dual_t2 * (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) +
      ((1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_primal_t2 +
        T2.E_dual_t2) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hDistDiv hCblkNN
    rw [← Rat.mul_assoc] at hm
    have hDloGap' : P.unifiedObj T2.βstar T2.sStar - dLo ≤
        (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * (2 / T2.R.ρMin) *
          (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) +
        (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_dual_t2 :=
      Rat.le_trans hDloGap (rat_add_le_right _ (rat_add_le_right _ hm))
    have hPhiSplit : pHi - P.unifiedObj T2.βstar T2.sStar ≤
        (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) + T2.E_primal_t2 := by
      have h1 := rat_add_le_right (-P.unifiedObj T2.βstar T2.sStar) hPhiUb
      rw [Rat.add_comm (P.unifiedObj β sβ) T2.E_primal_t2, Rat.add_assoc,
        Rat.add_comm T2.E_primal_t2, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h1
      exact h1
    have hSum := rat_add_le_add hPhiSplit hDloGap'
    have hLhs : (pHi - P.unifiedObj T2.βstar T2.sStar) + (P.unifiedObj T2.βstar T2.sStar - dLo) =
        pHi - dLo := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc pHi,
        ← Rat.add_assoc (-P.unifiedObj T2.βstar T2.sStar), Rat.neg_add_cancel, Rat.zero_add,
        ← Rat.sub_eq_add_neg]
    rw [hLhs] at hSum
    let D := P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar
    let A := T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X
    let B := (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2
    have hRhs : (D + T2.E_primal_t2) + (A * (2 / T2.R.ρMin) * D + B + T2.E_dual_t2) =
        T2.C_dual_t2 * D + (B + T2.E_primal_t2 + T2.E_dual_t2) := by
      unfold Tier2DualGapRegime.C_dual_t2
      rw [Rat.add_mul 1, Rat.one_mul, Rat.mul_comm (2 / T2.R.ρMin) A]
      exact rat_rearr_5 D T2.E_primal_t2 (A * (2 / T2.R.ρMin) * D) B T2.E_dual_t2
    change pHi - dLo ≤ (D + T2.E_primal_t2) + (A * (2 / T2.R.ρMin) * D + B + T2.E_dual_t2) at hSum
    rwa [hRhs] at hSum
  rw [rat_abs_of_nn hDiffNN] at hgapLe
  have h1uPos : 0 < 1 + 4 * u64 := by
    have h := rat_add_le_left (1 : Rat)
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
    rw [Rat.add_zero] at h
    exact rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) h
  have h1u : 0 < (1 + 4 * u64) * T2.C_dual_t2 := rat_mul_pos h1uPos hCdualPos
  have hMulSub := Rat.mul_le_mul_of_nonneg_left hSubLe (Rat.le_of_lt h1uPos)
  have hMulTar := Rat.mul_le_mul_of_nonneg_left hMinL (Rat.le_of_lt h1u)
  rw [rat_mul_div_cancel_left (Rat.ne_of_gt h1u)] at hMulTar
  have hgap1 : gapHi ≤ (1 + 4 * u64) * (pHi - dLo) + 4 * eta64 := by
    have hrew : pHi - dLo + 4 * u64 * (pHi - dLo) + 4 * eta64 =
        (1 + 4 * u64) * (pHi - dLo) + 4 * eta64 := by
      rw [Rat.add_mul, Rat.one_mul]
    rwa [hrew] at hgapLe
  have hgap2 := Rat.le_trans hgap1 (rat_add_le_right (4 * eta64) hMulSub)
  rw [Rat.mul_add, ← Rat.mul_assoc] at hgap2
  have hgap3 := Rat.le_trans hgap2
    (rat_add_le_right (4 * eta64) (rat_add_le_right _ hMulTar))
  have hEcert : (tolVal - T2.E_cert_t2) +
      (1 + 4 * u64) * ((1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 +
        T2.E_primal_t2 + T2.E_dual_t2) + 4 * eta64 = tolVal := by
    unfold Tier2DualGapRegime.E_cert_t2
    rw [Rat.add_assoc, Rat.sub_add_cancel]
  rw [hEcert] at hgap3
  exact ⟨Rat.le_trans hDiffNN hgapGe, hgap3⟩

/-- **Tier-2 Completeness for `bwen_check_cert_validated` (`<= std3`, zero `maxHeartbeats`):**
Guarantees `return true`, `out'.certified = 1#64`, `out'.errCode = 0#64`, and full
`UnifiedCertWitness`! -/
public theorem bwen_check_cert_validated_t2_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperT2CompSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerT2CompSpec) :
    ∀ xs m Q X, bwenCheckCertValidatedT2CompSpec xs m Q X →
      Func.wp Γ bwen_check_cert_validated_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, sβ, betaWs, thetaWs, w2nWs, out0, Rm, hm, hVal, hbNe, htNe, hwNe,
      hbetaL, hthetaL, hw2nL, htolF, htolNN, hBetaFin, hBox, hsβ, hIdent, hIdentFp,
      hEcertLt, hTarget, hThetaBd, hQ⟩
  unfold Func.wp bwen_check_cert_validated_body
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP _ := ⟨hQ⟩; clear hQ
  have hmOut0 : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆ Rm)) mem :=
    fperm% [BwenCertOutMem, BwenCertOutStruct.toWords] hm
  clear hm
  have htolGe0 : fcmpLeaf .ge .d tol 0#64 = true := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
  fsteps_straight
  refine wp_st_f64 outPtr 0 (BitVec.add_zero outPtr).symm hmOut0
    (by dsimp only [List.length]; decide) fun m1 hm1 => ?_
  dsimp only [List.set, Arg.val] at hm1; fsteps_straight
  refine wp_st_f64 outPtr 1 rfl hm1 (by dsimp only [List.length]; decide) fun m2 hm2 => ?_
  dsimp only [List.set, Arg.val] at hm2; fsteps_straight
  refine wp_st_f64 outPtr 2 rfl hm2 (by dsimp only [List.length]; decide) fun m3 hm3 => ?_
  dsimp only [List.set, Arg.val] at hm3; fsteps_straight
  refine wp_st_f64 outPtr 3 rfl hm3 (by dsimp only [List.length]; decide) fun m4 hm4 => ?_
  dsimp only [List.set, Arg.val] at hm4; fsteps_straight
  refine wp_st_i64 outPtr 6 rfl hm4 (by dsimp only [List.length]; decide) fun m5 hm5 => ?_
  dsimp only [List.set, Arg.val] at hm5; fsteps_straight
  refine wp_st_i64 outPtr 8 rfl hm5 (by dsimp only [List.length]; decide) fun m6 hm6 => ?_
  dsimp only [List.set, Arg.val] at hm6; fsteps_straight
  fguard => _ htolNF
  rotate_left 1; · exact False.elim (not_iv_is_finite_false htolF htolNF)
  fguard => _ htolLt
  rotate_left 1; · rw [htolGe0] at htolLt; cases htolLt
  fguard; fguard; fguard; fsteps_straight
  let outInit : BwenCertOutStruct :=
    ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
      0#64, out0.screenedCount, bwenErrOk⟩
  refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
    (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) m6 _ X
      ⟨ps, pb, P, T2, betaWs, w2nWs, outInit, array64 thetaPtr thetaWs ⋆ Rm,
        fperm% [BwenCertOutMem, BwenCertOutStruct.toWords, outInit, ivNInfBits, ivPInfBits,
          bwenErrOk] hm6,
        hVal, hbetaL, hw2nL, hBetaFin, hBox,
        fun w2nWs1 out1 m1' hw2n1 hm1' hPhiF hBoxU ⟨sβ', hsβ', hPhiLo, hPhiUbAll⟩ => ?_⟩)
  dsimp only; fsteps_straight
  refine wp_jnz_t rfl ?_; fsteps_straight
  have hβNear := (t2_beta_near T2 hBox hsβ hTarget).2
  refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, outPtr, ())) rfl
    (hDual (probPtr, betaPtr, thetaPtr, outPtr, ()) m1' _ X
      ⟨ps, pb, P, T2, betaWs, thetaWs, out1, array64 work2nPtr w2nWs1 ⋆ Rm,
        fperm% hm1', hVal, hbNe, hbetaL, hthetaL, hBetaFin, hBox,
        hIdent, hβNear, hIdentFp, hThetaBd,
        fun out2 m2' hp2 hm2' hDloF hDloAbs ⟨C, hDloC, hCb⟩ hDloGap => ?_⟩)
  have hmOut2 : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi, out2.tmp_lo,
      out2.tmp_hi, out2.certified, out2.screenedCount, out2.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs1 ⋆ Rm)) m2' :=
    fperm% [BwenCertOutMem, BwenCertOutStruct.toWords] hm2'
  have hWeakD : f64ValRat out2.D_lo ≤ P.unifiedObj β sβ' :=
    Rat.le_trans hDloC (P.weak_duality hBox hsβ' hCb)
  have hMath := t2_checkCert_gap_math T2 (_θ := θ) hBox hsβ hsβ' hEcertLt hTarget
    (hp2 ▸ hPhiLo) (fun s' hs' => hp2 ▸ hPhiUbAll s' hs') hWeakD hDloAbs hDloGap
  clear hm2' hm1' hm6 hm5 hm4 hm3 hm2 hm1 hmOut0
  dsimp only; fsteps_straight
  refine wp_jnz_t rfl ?_; fsteps_straight
  refine wp_ld (ldF64_idx (i := 1) (by dsimp only [List.length]; decide) hmOut2) ?_; fsteps_straight
  refine wp_ld (show loadVal m2' f64 outPtr = some out2.D_lo from by
    simpa [BitVec.add_zero] using
      ldF64_idx (i := 0) (by dsimp only [List.length]; decide) hmOut2) ?_; fsteps_straight
  refine head_wp_call (vs := (out2.P_hi, out2.D_lo, ())) rfl
    (hSubHi (out2.P_hi, out2.D_lo, ()) m2' _ X
      ⟨hp2 ▸ hPhiF, hDloF, hMath.2.1, fun gapHi hgapF hgapGe hgapLe => ?_⟩)
  obtain ⟨hgapNN, hgapLeTol⟩ := hMath.2.2 (f64ValRat gapHi) hgapGe hgapLe
  have hgapGe0 : fcmpLeaf .ge .d gapHi 0#64 = true := (fcmpLeaf_ge_zero_iff hgapF).mpr hgapNN
  have hgapLeT : fcmpLeaf .le .d gapHi tol = true := (fcmpLeaf_eq_rat_le hgapF htolF).mpr hgapLeTol
  dsimp only
  fguard => _ hgapNF
  rotate_left 1; · exact False.elim (not_iv_is_finite_false hgapF hgapNF)
  fguard => _ hgapLt
  rotate_left 1; · rw [hgapGe0] at hgapLt; cases hgapLt
  fsteps_straight
  refine wp_st_f64 outPtr 2 rfl hmOut2 (by dsimp only [List.length]; decide) fun m3' hm3' => ?_
  dsimp only [List.set, Arg.val] at hm3'; fsteps_straight
  refine head_wp_call (vs := (0x4000000000000000#64, gapHi, ())) rfl
    (hMulHi (0x4000000000000000#64, gapHi, ()) m3' _ X fun twoGap _ => ?_)
  dsimp only; fsteps_straight
  refine head_wp_call (vs := (twoGap, ())) rfl
    (hSqrtHi (twoGap, ()) m3' _ X fun radHi _ => ?_)
  dsimp only; fsteps_straight
  refine wp_st_f64 outPtr 3 rfl hm3' (by dsimp only [List.length]; decide) fun m4' hm4' => ?_
  dsimp only [List.set, Arg.val] at hm4'; fsteps_straight
  refine wp_jnz_t hgapLeT ?_; fsteps_straight
  refine wp_st_i64 outPtr 6 rfl hm4' (by dsimp only [List.length]; decide) fun m5' hm5' => ?_
  dsimp only [List.set, Arg.val] at hm5'; fsteps_straight
  refine wp_st_i64 outPtr 8 rfl hm5' (by dsimp only [List.length]; decide) fun m6' hm6' => ?_
  dsimp only [List.set, Arg.val] at hm6'; fsteps_straight
  exact hQp.unbox w2nWs1
    ⟨out2.D_lo, out2.P_hi, gapHi, radHi, out2.tmp_lo, out2.tmp_hi,
      1#64, out2.screenedCount, bwenErrOk⟩
    m6' hw2n1
    (fperm% [BwenCertOutMem, BwenCertOutStruct.toWords, bwenErrOk] hm6')
    rfl rfl
    ⟨hbetaL, htolF, htolNN, hDloF, hp2 ▸ hPhiF, hgapF, hgapNN,
      hgapLeTol, hgapGe, hBetaFin, sβ', θ, C,
      hBoxU, hsβ', hp2 ▸ hPhiLo, hDloC, hCb⟩

#assert_std3 bwen_rescale_kaczmarz_t2_comp_wp
#assert_std3 bwen_rescale_compute_alpha_t2_comp_wp
#assert_std3 bwen_rescale_dual_for_beta_t2_comp_wp
#assert_std3 bwen_check_cert_validated_t2_comp_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2RescaleCertComp
