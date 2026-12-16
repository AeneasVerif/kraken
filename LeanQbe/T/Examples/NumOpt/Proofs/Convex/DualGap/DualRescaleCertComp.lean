/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ValidateProb
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpper
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHi
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.DualLower
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.SglBisectAlpha
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.RescaleDual
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CertScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CheckCert
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.ParseAndEntry
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.DualRescaleCertComp`: Rescale & Cert Completeness + Checker `SegCert`s

Verifies Tier-1 (`P.ng = 0`) finite-box completeness for:
1. `bwen_rescale_kaczmarz_comp_wp` (`has_zero_lam_unb` stays `false`, Kaczmarz loop dead).
2. `bwen_rescale_compute_alpha_comp_wp` (`pure_zero_conj` becomes `false`, returns `1.0`).
3. `bwen_rescale_dual_for_beta_comp_wp` (copies `r`, scales by `1.0`, first retry succeeds!).
4. `bwen_check_cert_validated_comp_wp` (calls `bwen_primal_upper` + `bwen_dual_lower` +
   `f64_sub_hi` completeness, closes `gap_hi ≤ tol` via `DualGapTermination`, returns `true`!).
5. Packages `dualGapCheckerCoreCert` (8 fns) and `dualGapCheckerEntryCert` (13 fns) via
   `impl_of_specOr`, reusing all existing soundness proofs verbatim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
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
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Helpers & Shared Heap Views -/

private structure BoxP (P : Prop) : Prop where
  unbox : P

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem bv64_add1_max {j : BitVec 64} {n : Nat} (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) :
    (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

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

private theorem decodeLoBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases hn : (w == 0xFFF0000000000000#64) <;>
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at h <;> cases h

private theorem decodeHiBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : (w == 0x7FF0000000000000#64) <;>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h <;> cases h

private def HelperMem (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def RescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private theorem wp_h_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi)
    (fperm% [HelperMem, ProbMem, BwenProbMem, BwenProbStruct.toWords] hm), hk⟩

private theorem wp_h_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ps.pRho j)) ▸ loadVal_array64 hj
    (fperm% [HelperMem, ProbMem, BwenProbMem, BwenProbStruct.toWords] hm), hk⟩

private theorem wp_h_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ps.pLo j)) ▸ loadVal_array64 hj
    (fperm% [HelperMem, ProbMem, BwenProbMem, BwenProbStruct.toWords] hm), hk⟩

private theorem wp_h_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaOutPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ps.pHi j)) ▸ loadVal_array64 hj
    (fperm% [HelperMem, ProbMem, BwenProbMem, BwenProbStruct.toWords] hm), hk⟩

private theorem rescale_view_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m :=
  fperm% [RescaleMem, Shield] hm

private theorem rescale_view_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m :=
  fperm% [RescaleMem, Shield] hm

private theorem rescale_of_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m) :
    RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m :=
  fperm% [RescaleMem, Shield] hm

private theorem u64_le_pow2Z_z : u64 ≤ pow2Z (-53) := Rat.le_refl

private theorem eta64_le_pow2Z_z : eta64 ≤ pow2Z (-1075) := Rat.le_refl

private theorem rat_abs_of_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left h]

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_right c h1) (rat_add_le_left b h2)

private theorem rat_sub_nonneg {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := rat_add_le_right (-a) h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_neg_le_of_le {a b : Rat} (h : -b ≤ a) : -a ≤ b := by
  have h1 := rat_add_le_right b (rat_add_le_left (-a) h)
  rw [Rat.add_comm (-a) (-b), Rat.add_assoc, Rat.add_comm (-a) b, ← Rat.add_assoc (-b),
    Rat.neg_add_cancel, Rat.zero_add, Rat.add_comm (-a) a, Rat.add_neg_cancel, Rat.zero_add] at h1
  exact h1

private theorem rat_half_le_one : (1 / 2 : Rat) ≤ 1 := by
  have h := rat_div_le_div_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (by decide : (0 : Rat) < 2)
  rw [Rat.div_def (2 : Rat) 2, Rat.mul_inv_cancel 2 (by decide)] at h
  exact h

private theorem pow2Z_mul_pow2 (k : Nat) (e e' : Int) (he : (k : Int) + e = e') :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z e' := by
  rw [← he, pow2Z_add, pow2Z_ofNat_eq k]

private theorem pow2Z_sum2 (e e' : Int) (he : (1 : Int) + e = e') :
    pow2Z e + pow2Z e = pow2Z e' := by
  rw [← pow2Z_mul_pow2 1 e e' he]
  have h2 : ((2 ^ 1 : Nat) : Rat) = (1 : Rat) + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem pow2Z_sum4 (e e' : Int) (he : (2 : Int) + e = e') :
    pow2Z e + pow2Z e + pow2Z e + pow2Z e = pow2Z e' := by
  rw [← pow2Z_mul_pow2 2 e e' he]
  have h4 : ((2 ^ 2 : Nat) : Rat) = (1 : Rat) + 1 + 1 + 1 := by
    have h2 : ((2 : Nat) : Rat) = (1 : Rat) + 1 := Rat.natCast_add 1 1
    have h3 : ((3 : Nat) : Rat) = ((2 : Nat) : Rat) + 1 := Rat.natCast_add 2 1
    have h4' : ((4 : Nat) : Rat) = ((3 : Nat) : Rat) + 1 := Rat.natCast_add 3 1
    change ((4 : Nat) : Rat) = _; rw [h4', h3, h2]
  rw [h4, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]

private theorem pow2Z_sum3_le (e e' : Int) (he : (2 : Int) + e = e') :
    pow2Z e + pow2Z e + pow2Z e ≤ pow2Z e' := by
  have h := rat_add_le_left (pow2Z e + pow2Z e + pow2Z e) (Rat.le_of_lt (pow2Z_pos e))
  rw [Rat.add_zero, pow2Z_sum4 e e' he] at h; exact h

private theorem pow2Z_add_le2 {a b : Rat} {e1 e2 e e' : Int}
    (ha : a ≤ pow2Z e1) (hb : b ≤ pow2Z e2) (h1 : e1 ≤ e) (h2 : e2 ≤ e) (he : (1 : Int) + e = e') :
    a + b ≤ pow2Z e' := by
  have h := rat_add_le_add (Rat.le_trans ha (pow2Z_le_of_le h1))
    (Rat.le_trans hb (pow2Z_le_of_le h2))
  rwa [pow2Z_sum2 e e' he] at h

private theorem pow2Z_add_le3 {a b c : Rat} {e1 e2 e3 e e' : Int}
    (ha : a ≤ pow2Z e1) (hb : b ≤ pow2Z e2) (hc : c ≤ pow2Z e3)
    (h1 : e1 ≤ e) (h2 : e2 ≤ e) (h3 : e3 ≤ e) (he : (2 : Int) + e = e') :
    a + b + c ≤ pow2Z e' :=
  Rat.le_trans (rat_add_le_add (rat_add_le_add (Rat.le_trans ha (pow2Z_le_of_le h1))
    (Rat.le_trans hb (pow2Z_le_of_le h2))) (Rat.le_trans hc (pow2Z_le_of_le h3)))
    (pow2Z_sum3_le e e' he)

private theorem pow2Z_add_le4 {a b c d : Rat} {e1 e2 e3 e4 e e' : Int}
    (ha : a ≤ pow2Z e1) (hb : b ≤ pow2Z e2) (hc : c ≤ pow2Z e3) (hd : d ≤ pow2Z e4)
    (h1 : e1 ≤ e) (h2 : e2 ≤ e) (h3 : e3 ≤ e) (h4 : e4 ≤ e) (he : (2 : Int) + e = e') :
    a + b + c + d ≤ pow2Z e' := by
  have h := rat_add_le_add (rat_add_le_add (rat_add_le_add (Rat.le_trans ha (pow2Z_le_of_le h1))
    (Rat.le_trans hb (pow2Z_le_of_le h2))) (Rat.le_trans hc (pow2Z_le_of_le h3)))
    (Rat.le_trans hd (pow2Z_le_of_le h4))
  rwa [pow2Z_sum4 e e' he] at h

private theorem pow2Z_mul_le' {a b : Rat} {e1 e2 e3 : Int}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ pow2Z e1) (hb : b ≤ pow2Z e2) (he : e1 + e2 ≤ e3) :
    a * b ≤ pow2Z e3 := by
  have h := rat_mul_le_mul ha0 hb0 ha hb
  rw [← pow2Z_add] at h
  exact Rat.le_trans h (pow2Z_le_of_le he)

private theorem fmul_one_exact {x y : BitVec 64}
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
    have h1 := rat_add_le_right (f64ValRat x) h.2
    rwa [Rat.sub_add_cancel, Rat.zero_add] at h1
  have hge : f64ValRat x ≤ f64ValRat (f64Mul 0x3FF0000000000000#64 x) := by
    have h1 := rat_add_le_right (f64ValRat x) h.1
    rwa [Rat.sub_add_cancel, show (-0 : Rat) + f64ValRat x = f64ValRat x from Rat.zero_add _] at h1
  exact Rat.le_antisymm hle hge

private theorem regime_M_r_le_421' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 421 := by
  have hp20 : (p : Rat) ≤ pow2Z 20 := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hXB := pow2Z_mul_le' R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
    (by decide : (200 : Int) + 200 ≤ 400)
  have hpXB := pow2Z_mul_le' (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
    (by decide : (20 : Int) + 400 ≤ 420)
  rw [← Rat.mul_assoc] at hpXB
  exact pow2Z_add_le2 R.hNoOverflow.2.1 hpXB (by decide) (by decide)
    (by decide : (1 : Int) + 420 = 421)

private theorem regime_M_rHat_le_422' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_rHat ≤ pow2Z 422 := by
  have hp20 : (p : Rat) ≤ pow2Z 20 := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hMr421 := regime_M_r_le_421' R
  have hpu : 12 * (p : Rat) * u64 ≤ 1 / 2 := by
    have h12 : 12 * (p : Rat) ≤ pow2Z 24 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 12)
      have h2 := Rat.mul_le_mul_of_nonneg_right (by decide : (12 : Rat) ≤ ((2 ^ 4 : Nat) : Rat))
        (Rat.le_of_lt (pow2Z_pos 20))
      rw [pow2Z_mul_pow2 4 20 24 (by decide)] at h2
      exact Rat.le_trans h1 h2
    have h2 := pow2Z_mul_le' (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p)))
      (Rat.le_of_lt u64_pos) h12 u64_le_pow2Z_z (by decide : (24 : Int) + (-53) ≤ -1)
    rwa [pow2Z_neg_one] at h2
  have hm1 : 12 * (p : Rat) * u64 * R.M_r ≤ pow2Z 420 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hpu R.M_r_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_left hMr421
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
    rw [← pow2Z_neg_one] at h1 h2
    rw [← pow2Z_add] at h2
    exact Rat.le_trans h1 (Rat.le_trans h2 (pow2Z_le_of_le (by decide : (-1 : Int) + 421 ≤ 420)))
  have hpe : 6 * (p : Rat) * eta64 ≤ pow2Z 420 := by
    have h6 : 6 * (p : Rat) ≤ pow2Z 23 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 6)
      have h2 := Rat.mul_le_mul_of_nonneg_right (by decide : (6 : Rat) ≤ ((2 ^ 3 : Nat) : Rat))
        (Rat.le_of_lt (pow2Z_pos 20))
      rw [pow2Z_mul_pow2 3 20 23 (by decide)] at h2
      exact Rat.le_trans h1 h2
    exact pow2Z_mul_le' (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p)))
      (Rat.le_of_lt eta64_pos) h6 eta64_le_pow2Z_z (by decide : (23 : Int) + (-1075) ≤ 420)
  have hδ : R.δ_rMax ≤ pow2Z 421 :=
    pow2Z_add_le2 hm1 hpe (by decide) (by decide) (by decide : (1 : Int) + 420 = 421)
  exact pow2Z_add_le2 hMr421 hδ (by decide) (by decide) (by decide : (1 : Int) + 421 = 422)

private theorem box_abs_le_M_beta {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {c : Fin p} {z : Rat} (hz : B.lo c ≤ z ∧ z ≤ B.hi c) : z.abs ≤ R.M_β := by
  have ⟨hlB, hhB⟩ := R.hbox c
  rw [rat_abs_le_iff] at hlB hhB ⊢
  exact ⟨Rat.le_trans hlB.1 hz.1, Rat.le_trans hz.2 hhB.2⟩

private theorem regime_res_abs_le' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (i : Fin n) : (B.res β i).abs ≤ R.M_r := by
  unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
  have h1 := rat_abs_add_le (B.y i) (-(finSum fun j : Fin p => B.X i j * β j))
  rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
  have h2 : (finSum fun j : Fin p => B.X i j * β j).abs ≤ (p : Rat) * R.M_X * R.M_β := by
    have ha := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j); unfold l1Norm at ha
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ finSum (fun _ : Fin p =>
      R.M_X * R.M_β) :=
      finSum_le fun j => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (box_abs_le_M_beta R (hBox j))
    rw [finSum_const, ← Rat.mul_assoc] at hb
    exact Rat.le_trans ha hb
  exact Rat.le_trans h1 (rat_add_le_add (R.hy i) h2)

private theorem regime_theta_abs_le_M_rHat {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {θ : RVec n} (hBox : B.BoxFeas β)
    (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0) (i : Fin n) :
    (θ i).abs ≤ R.M_rHat := by
  have h1 := regime_res_abs_le' R hBox i
  have h2 := hθ i
  have htri := rat_abs_add_le (θ i - B.res β i) (B.res β i)
  rw [Rat.sub_add_cancel] at htri
  have hδLe : R.δ_r0 ≤ R.δ_rMax := by
    unfold BwenBoxRegime.δ_r0 BwenBoxRegime.δ_rMax
    have hp := Rat.natCast_nonneg (a := p)
    have ht1 : 2 * (p : Rat) * u64 * R.M_r ≤ 12 * (p : Rat) * u64 * R.M_r := by
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 12) hp
      exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt u64_pos))
        R.M_r_nonneg
    have ht2 : 2 * (p : Rat) * eta64 ≤ 6 * (p : Rat) * eta64 :=
      Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 6) hp) (Rat.le_of_lt eta64_pos)
    exact rat_add_le_add ht1 ht2
  exact Rat.le_trans htri (by rw [Rat.add_comm]; exact rat_add_le_add h1 (Rat.le_trans h2 hδLe))

private theorem ratPosPart_bounds {x M : Rat} (hM : 0 ≤ M) (hx : x.abs ≤ M) :
    0 ≤ ratPosPart x ∧ ratPosPart x ≤ M := by
  unfold ratPosPart; rw [rat_abs_le_iff] at hx
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]; exact ⟨h, hx.2⟩
  · rw [ite_eq_right h]; exact ⟨Rat.le_refl, hM⟩

private theorem ratNegPart_bounds {x M : Rat} (hM : 0 ≤ M) (hx : x.abs ≤ M) :
    0 ≤ ratNegPart x ∧ ratNegPart x ≤ M := by
  unfold ratNegPart; rw [rat_abs_le_iff] at hx
  by_cases h : x ≤ 0
  · rw [ite_eq_left h]
    have h0 : 0 ≤ -x := by have hs := rat_sub_nonneg h; rwa [Rat.sub_eq_add_neg, Rat.zero_add] at hs
    exact ⟨h0, rat_neg_le_of_le hx.1⟩
  · rw [ite_eq_right h]; exact ⟨Rat.le_refl, hM⟩

private theorem penCoord_le_M_reg_term {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (c : Fin p) {z : Rat} (hz : z.abs ≤ R.M_β) :
    B.penCoord c z ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β := by
  have hp0 := ratPosPart_bounds R.hMβ hz
  have hn0 := ratNegPart_bounds R.hMβ hz
  have hlpB := rat_mul_le_mul (R.hlamNN c).1 hp0.1 (R.hlam c).1 hp0.2
  have hlnB := rat_mul_le_mul (R.hlamNN c).2 hn0.1 (R.hlam c).2 hn0.2
  have hl1 : B.lamPos c * ratPosPart z + B.lamNeg c * ratNegPart z ≤ R.M_lam * R.M_β := by
    unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
    by_cases h0 : 0 ≤ z
    · by_cases h0' : z ≤ 0
      · have hz0 : z = 0 := Rat.le_antisymm h0' h0
        rw [hz0]; simp only [Rat.le_refl, ↓reduceIte, show -(0 : Rat) = 0 from rfl,
          Rat.mul_zero, Rat.add_zero]
        exact Rat.mul_nonneg R.hMlam R.hMβ
      · simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.add_zero] at hlpB ⊢; exact hlpB
    · have h0' : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h0)
      simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.zero_add] at hlnB ⊢; exact hlnB
  have hz2 : ratSq z ≤ ratSq R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.hMβ]; exact hz)
  have hrB := rat_mul_le_mul (B.hrho c) (ratSq_nonneg z) (R.hrhoHi c) hz2
  have hrHalf : (B.rho c / 2) * ratSq z ≤ R.M_ρ * ratSq R.M_β := by
    have h1 : (B.rho c / 2) * ratSq z = (1 / 2 : Rat) * (B.rho c * ratSq z) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (B.rho c), Rat.mul_assoc]
    rw [h1]
    have h2 := Rat.mul_le_mul_of_nonneg_right rat_half_le_one
      (Rat.mul_nonneg (B.hrho c) (ratSq_nonneg z))
    rw [Rat.one_mul] at h2
    exact Rat.le_trans h2 hrB
  exact rat_add_le_add hl1 hrHalf

private theorem checkCert_sub_950 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {θ : RVec n} {pHi dLo : Rat}
    (hBox : B.BoxFeas β) (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0)
    (hpLo : B.obj β ≤ pHi) (hpHi : pHi ≤ B.obj β + R.E_primal_hi)
    (hdLo : B.dualObj θ - R.E_dual_lo ≤ dLo) (hdHi : dLo ≤ B.dualObj θ) :
    (pHi - dLo).abs ≤ pow2Z 950 := by
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hn20 : (n : Rat) ≤ pow2Z 20 := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hp20 : (p : Rat) ≤ pow2Z 20 := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hMrH422 := regime_M_rHat_le_422' R
  have hMr421 := regime_M_r_le_421' R
  have hMfit862 : R.M_fit ≤ pow2Z 862 := by
    have hm1 := pow2Z_mul_le' R.M_r_nonneg R.M_r_nonneg hMr421 hMr421
      (by decide : (421 : Int) + 421 ≤ 842)
    exact pow2Z_mul_le' hnNN (ratSq_nonneg R.M_r) hn20 hm1 (by decide : (20 : Int) + 842 ≤ 862)
  have hB2 : ratSq R.M_β ≤ pow2Z 400 :=
    pow2Z_mul_le' R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
      (by decide : (200 : Int) + 200 ≤ 400)
  have hRhoB2 : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 :=
    pow2Z_mul_le' R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
      (by decide : (200 : Int) + 400 ≤ 600)
  have hMreg622 : R.M_reg ≤ pow2Z 622 := by
    have h1 := pow2Z_mul_le' R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1
      (by decide : (200 : Int) + 200 ≤ 400)
    have hs := pow2Z_add_le2 h1 hRhoB2 (by decide) (by decide) (by decide : (1 : Int) + 600 = 601)
    exact pow2Z_mul_le' hpNN
      (Rat.add_nonneg (Rat.mul_nonneg R.hMlam R.hMβ) (Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)))
      hp20 hs (by decide : (20 : Int) + 601 ≤ 622)
  have hMdfit866 : R.M_dfit ≤ pow2Z 866 := by
    have h1 := pow2Z_mul_le' R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMrH422
      (by decide : (200 : Int) + 422 ≤ 622)
    have h2 := pow2Z_mul_le' R.M_rHat_nonneg R.M_rHat_nonneg hMrH422 hMrH422
      (by decide : (422 : Int) + 422 ≤ 844)
    have hs := pow2Z_add_le2 h1 h2 (by decide) (by decide) (by decide : (1 : Int) + 844 = 845)
    exact pow2Z_mul_le' hnNN
      (Rat.add_nonneg (Rat.mul_nonneg R.hMy R.M_rHat_nonneg) (ratSq_nonneg R.M_rHat))
      hn20 hs (by decide : (20 : Int) + 845 ≤ 866)
  have hMdv642 : R.M_dual_v ≤ pow2Z 642 := by
    have h1 := pow2Z_mul_le' hnNN R.hMX hn20 R.hNoOverflow.1 (by decide : (20 : Int) + 200 ≤ 220)
    exact pow2Z_mul_le' (Rat.mul_nonneg hnNN R.hMX) R.M_rHat_nonneg h1 hMrH422
      (by decide : (220 : Int) + 422 ≤ 642)
  have hConjTerm844 : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ pow2Z 844 := by
    have h1 := pow2Z_add_le2 hMdv642 R.hNoOverflow.2.2.2.1 (by decide) (by decide)
      (by decide : (1 : Int) + 642 = 643)
    have h2 := pow2Z_mul_le' R.hMβ (Rat.add_nonneg R.M_dual_v_nonneg R.hMlam)
      R.hNoOverflow.2.2.1 h1 (by decide : (200 : Int) + 643 ≤ 843)
    exact pow2Z_add_le2 h2 hRhoB2 (by decide) (by decide) (by decide : (1 : Int) + 843 = 844)
  have hMconj868 : R.M_conj ≤ pow2Z 868 :=
    pow2Z_mul_le' hpNN
      (Rat.add_nonneg (Rat.mul_nonneg R.hMβ (Rat.add_nonneg R.M_dual_v_nonneg R.hMlam))
        (Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)))
      hp20 hConjTerm844 (by decide : (20 : Int) + 844 ≤ 868)
  have hWeak := B.bwen_weak_duality hBox θ
  have hDiffNN : 0 ≤ pHi - dLo := rat_sub_nonneg (Rat.le_trans hdHi (Rat.le_trans hWeak hpLo))
  rw [rat_abs_of_nn hDiffNN]
  have hObjUb : B.obj β ≤ R.M_fit + R.M_reg := by
    have h1 : normSq (B.res β) ≤ R.M_fit := by
      unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn R.M_r_nonneg]; exact regime_res_abs_le' R hBox i)
    have h2 : finSum (fun c : Fin p => B.penCoord c (β c)) ≤ R.M_reg := by
      unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := p)]
      exact finSum_le fun c => penCoord_le_M_reg_term R c (box_abs_le_M_beta R (hBox c))
    have h1' : (1 / 2) * normSq (B.res β) ≤ R.M_fit := by
      have h := Rat.mul_le_mul_of_nonneg_right rat_half_le_one (normSq_nonneg (B.res β))
      rw [Rat.one_mul] at h; exact Rat.le_trans h h1
    exact rat_add_le_add h1' h2
  have hθBd := fun i => regime_theta_abs_le_M_rHat R hBox hθ i
  have hDualAbs : (B.dualObj θ).abs ≤ R.M_dfit + R.M_conj := by
    have hDot : (dot B.y θ).abs ≤ (n : Rat) * R.M_y * R.M_rHat := by
      unfold dot; have ha := finSum_abs_le_l1 (fun i : Fin n => B.y i * θ i); unfold l1Norm at ha
      have hb : finSum (fun i : Fin n => (B.y i * θ i).abs) ≤ finSum (fun _ : Fin n =>
        R.M_y * R.M_rHat) :=
        finSum_le fun i => by
          rw [rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθBd i)
      rw [finSum_const, ← Rat.mul_assoc] at hb; exact Rat.le_trans ha hb
    have hNorm : normSq θ ≤ (n : Rat) * ratSq R.M_rHat := by
      unfold normSq; rw [← finSum_const (n := n)]
      exact finSum_le fun i =>
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.M_rHat_nonneg]; exact hθBd i)
    have hConj : (finSum (fun c : Fin p => B.conjCoord c (B.xtVec θ c))).abs ≤ R.M_conj := by
      have ha := finSum_abs_le_l1 (fun c : Fin p => B.conjCoord c (B.xtVec θ c))
      unfold l1Norm at ha
      have hb : finSum (fun c : Fin p => (B.conjCoord c (B.xtVec θ c)).abs) ≤
          finSum (fun _ : Fin p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
        refine finSum_le fun c => ?_
        obtain ⟨z, hzBox, hzEq⟩ := B.conjCoord_attained c (B.xtVec θ c)
        have hzAbs := box_abs_le_M_beta R hzBox
        have hvAbs : (B.xtVec θ c).abs ≤ R.M_dual_v := by
          unfold BwenProblem.xtVec BwenProblem.col dot BwenBoxRegime.M_dual_v
          have h1 := finSum_abs_le_l1 (fun i : Fin n => B.X i c * θ i); unfold l1Norm at h1
          have h2 : finSum (fun i : Fin n => (B.X i c * θ i).abs) ≤
              finSum (fun _ : Fin n => R.M_X * R.M_rHat) :=
            finSum_le fun i => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i c) (hθBd i)
          rw [finSum_const, ← Rat.mul_assoc] at h2; exact Rat.le_trans h1 h2
        have hvz : (B.xtVec θ c * z).abs ≤ R.M_β * R.M_dual_v := by
          rw [rat_abs_mul, Rat.mul_comm R.M_β]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hvAbs hzAbs
        have hpenNN : 0 ≤ B.penCoord c z :=
          Rat.add_nonneg (Rat.add_nonneg
            (Rat.mul_nonneg (R.hlamNN c).1 (ratPosPart_bounds R.hMβ hzAbs).1)
            (Rat.mul_nonneg (R.hlamNN c).2 (ratNegPart_bounds R.hMβ hzAbs).1))
            (Rat.mul_nonneg (rat_div_nonneg (B.hrho c) (by decide : (0 : Rat) < 2))
              (ratSq_nonneg z))
        have hpenUb := penCoord_le_M_reg_term R c hzAbs
        have htri := rat_abs_add_le (B.xtVec θ c * z) (-B.penCoord c z)
        rw [rat_abs_neg, ← Rat.sub_eq_add_neg, rat_abs_of_nn hpenNN] at htri
        rw [hzEq]
        have hsum := Rat.le_trans htri (rat_add_le_add hvz hpenUb)
        rwa [← Rat.add_assoc, Rat.mul_comm R.M_lam R.M_β, ← Rat.mul_add] at hsum
      rw [finSum_const] at hb; exact Rat.le_trans ha hb
    have hnsNN := normSq_nonneg θ
    have hhalfN : (1 / 2) * normSq θ ≤ (n : Rat) * ratSq R.M_rHat := by
      have h := Rat.mul_le_mul_of_nonneg_right rat_half_le_one hnsNN
      rw [Rat.one_mul] at h; exact Rat.le_trans h hNorm
    have hHalfNN : 0 ≤ (1 / 2) * normSq θ :=
      Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) hnsNN
    have hdfitEq : (n : Rat) * R.M_y * R.M_rHat + (n : Rat) * ratSq R.M_rHat = R.M_dfit := by
      unfold BwenBoxRegime.M_dfit; rw [Rat.mul_add, ← Rat.mul_assoc]
    unfold BwenProblem.dualObj
    have h1 := rat_abs_add_le (dot B.y θ - (1 / 2) * normSq θ)
      (-(finSum fun c : Fin p => B.conjCoord c (B.xtVec θ c)))
    rw [← Rat.sub_eq_add_neg, rat_abs_neg] at h1
    have h2 := rat_abs_add_le (dot B.y θ) (-((1 / 2) * normSq θ))
    rw [← Rat.sub_eq_add_neg, rat_abs_neg, rat_abs_of_nn hHalfNN] at h2
    have h3 := Rat.le_trans h2 (rat_add_le_add hDot hhalfN)
    rw [hdfitEq] at h3
    exact Rat.le_trans h1 (rat_add_le_add h3 hConj)
  have h1le20 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  have hEp864 : R.E_primal_hi ≤ pow2Z 864 := by
    have hnp : (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 ≤ pow2Z 42 := by
      have hm := pow2Z_mul_le' hnNN hpNN hn20 hp20 (by decide : (20 : Int) + 20 ≤ 40)
      exact pow2Z_add_le4 hm hn20 hp20 h1le20 (by decide) (by decide) (by decide) (by decide)
        (by decide : (2 : Int) + 40 = 42)
    have h512u1 : 512 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
      have hnp1 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 42 :=
        Rat.le_trans (pow2Z_add_le3 hn20 hp20 h1le20 (by decide) (by decide) (by decide)
          (by decide : (2 : Int) + 20 = 22)) (pow2Z_le_of_le (by decide))
      have h512 : 512 * ((n : Rat) + (p : Rat) + 1) ≤ pow2Z 51 := by
        have hm := Rat.mul_le_mul_of_nonneg_left hnp1 (by decide : (0 : Rat) ≤ 512)
        rwa [show (512 : Rat) * pow2Z 42 = ((2 ^ 9 : Nat) : Rat) * pow2Z 42 from rfl,
          pow2Z_mul_pow2 9 42 51 (by decide)] at hm
      have hm := pow2Z_mul_le'
        (Rat.mul_nonneg (by decide) (Rat.add_nonneg (Rat.add_nonneg hnNN hpNN) (by decide)))
        (Rat.le_of_lt u64_pos) h512 u64_le_pow2Z_z (by decide : (51 : Int) + (-53) ≤ 0)
      rwa [pow2Z_zero] at hm
    have hT1 : 512 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) ≤
        R.M_fit + R.M_reg := by
      have h := Rat.mul_le_mul_of_nonneg_right h512u1 (Rat.add_nonneg R.M_fit_nonneg R.M_reg_nonneg)
      rwa [Rat.one_mul] at h
    have hT2 : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) *
        eta64 ≤ pow2Z 862 := by
      have hR : R.M_r + R.M_ρ + 1 ≤ pow2Z 423 :=
        pow2Z_add_le3 hMr421 R.hNoOverflow.2.2.2.2.1 h1le20 (by decide) (by decide) (by decide)
          (by decide : (2 : Int) + 421 = 423)
      have h512 : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) ≤ pow2Z 51 := by
        have hm := Rat.mul_le_mul_of_nonneg_left hnp (by decide : (0 : Rat) ≤ 512)
        rwa [show (512 : Rat) * pow2Z 42 = ((2 ^ 9 : Nat) : Rat) * pow2Z 42 from rfl,
          pow2Z_mul_pow2 9 42 51 (by decide)] at hm
      have hnn1 : 0 ≤ 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) :=
        Rat.mul_nonneg (by decide)
          (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hnNN hpNN) hnNN) hpNN)
            (by decide))
      have hnn2 : 0 ≤ R.M_r + R.M_ρ + 1 :=
        Rat.add_nonneg (Rat.add_nonneg R.M_r_nonneg R.hMρ) (by decide)
      have hm1 := pow2Z_mul_le' hnn1 hnn2 h512 hR (by decide : (51 : Int) + 423 ≤ 474)
      exact pow2Z_mul_le' (Rat.mul_nonneg hnn1 hnn2) (Rat.le_of_lt eta64_pos) hm1 eta64_le_pow2Z_z
        (by decide : (474 : Int) + (-1075) ≤ 862)
    have hT1' : 512 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) ≤ pow2Z 863 :=
      Rat.le_trans hT1 (pow2Z_add_le2 hMfit862 hMreg622 (by decide) (by decide)
        (by decide : (1 : Int) + 862 = 863))
    exact pow2Z_add_le2 hT1' hT2 (by decide) (by decide) (by decide : (1 : Int) + 863 = 864)
  have hEd872 : R.E_dual_lo ≤ pow2Z 872 := by
    have h128nu : 128 * ((n : Rat) + 1) * u64 ≤ 1 := by
      have h1 := pow2Z_add_le2 hn20 h1le20 (by decide) (by decide) (by decide : (1 : Int) + 20 = 21)
      have h128 : 128 * ((n : Rat) + 1) ≤ pow2Z 28 := by
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 128)
        rwa [show (128 : Rat) * pow2Z 21 = ((2 ^ 7 : Nat) : Rat) * pow2Z 21 from rfl,
          pow2Z_mul_pow2 7 21 28 (by decide)] at hm
      have hm := pow2Z_mul_le' (Rat.mul_nonneg (by decide) (Rat.add_nonneg hnNN (by decide)))
        (Rat.le_of_lt u64_pos) h128 u64_le_pow2Z_z (by decide : (28 : Int) + (-53) ≤ 0)
      rwa [pow2Z_zero] at hm
    have h64pu : 64 * ((p : Rat) + 1) * u64 ≤ 1 := by
      have h1 := pow2Z_add_le2 hp20 h1le20 (by decide) (by decide) (by decide : (1 : Int) + 20 = 21)
      have h64 : 64 * ((p : Rat) + 1) ≤ pow2Z 27 := by
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 64)
        rwa [show (64 : Rat) * pow2Z 21 = ((2 ^ 6 : Nat) : Rat) * pow2Z 21 from rfl,
          pow2Z_mul_pow2 6 21 27 (by decide)] at hm
      have hm := pow2Z_mul_le' (Rat.mul_nonneg (by decide) (Rat.add_nonneg hpNN (by decide)))
        (Rat.le_of_lt u64_pos) h64 u64_le_pow2Z_z (by decide : (27 : Int) + (-53) ≤ 0)
      rwa [pow2Z_zero] at hm
    have hT1 : 128 * ((n : Rat) + 1) * u64 * R.M_dfit ≤ pow2Z 866 := by
      have h := Rat.mul_le_mul_of_nonneg_right h128nu R.M_dfit_nonneg
      rw [Rat.one_mul] at h; exact Rat.le_trans h hMdfit866
    have hT3 : 64 * ((p : Rat) + 1) * u64 * R.M_conj ≤ pow2Z 868 := by
      have h := Rat.mul_le_mul_of_nonneg_right h64pu R.M_conj_nonneg
      rw [Rat.one_mul] at h; exact Rat.le_trans h hMconj868
    have hT2 : 2 * (p : Rat) * R.δ_conj ≤ pow2Z 868 := by
      have hnnU : (n : Rat) * (n : Rat) * u64 ≤ 1 := by
        have hm := pow2Z_mul_le' hnNN hnNN hn20 hn20 (by decide : (20 : Int) + 20 ≤ 40)
        have hm2 := pow2Z_mul_le' (Rat.mul_nonneg hnNN hnNN) (Rat.le_of_lt u64_pos) hm
          u64_le_pow2Z_z (by decide : (40 : Int) + (-53) ≤ 0)
        rwa [pow2Z_zero] at hm2
      have hδdv630 : R.δ_dual_v ≤ pow2Z 630 := by
        have hXM := pow2Z_mul_le' R.hMX R.M_rHat_nonneg R.hNoOverflow.1 hMrH422
          (by decide : (200 : Int) + 422 ≤ 622)
        have hSum : (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤ pow2Z 622 :=
          pow2Z_mul_le' (Rat.add_nonneg (Rat.add_nonneg R.hMX R.M_rHat_nonneg) (by decide))
            (Rat.le_of_lt (pow2Z_pos (-537)))
            (pow2Z_add_le3 R.hNoOverflow.1 hMrH422 h1le20 (by decide) (by decide) (by decide)
              (by decide : (2 : Int) + 422 = 424))
            Rat.le_refl (by decide : (424 : Int) + (-537) ≤ 622)
        have hA : (n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat) ≤ pow2Z 622 := by
          have h := Rat.mul_le_mul_of_nonneg_right hnnU (Rat.mul_nonneg R.hMX R.M_rHat_nonneg)
          rw [Rat.one_mul] at h; exact Rat.le_trans h hXM
        have hB : (n : Rat) * (n : Rat) * u64 * ((R.M_X + R.M_rHat + 1) * pow2Z (-537)) ≤
            pow2Z 622 := by
          have h := Rat.mul_le_mul_of_nonneg_right hnnU
            (Rat.mul_nonneg
              (Rat.add_nonneg (Rat.add_nonneg R.hMX R.M_rHat_nonneg) (by decide : (0 : Rat) ≤ 1))
              (Rat.le_of_lt (pow2Z_pos (-537))))
          rw [Rat.one_mul] at h; exact Rat.le_trans h hSum
        have hC : (n : Rat) * eta64 ≤ pow2Z 622 :=
          pow2Z_mul_le' hnNN (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z_z
            (by decide : (20 : Int) + (-1075) ≤ 622)
        have hA' : 64 * ((n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat)) ≤ pow2Z 628 := by
          have h := Rat.mul_le_mul_of_nonneg_left hA (by decide : (0 : Rat) ≤ 64)
          rwa [show (64 : Rat) * pow2Z 622 = ((2 ^ 6 : Nat) : Rat) * pow2Z 622 from rfl,
            pow2Z_mul_pow2 6 622 628 (by decide)] at h
        have hB' : 128 * ((n : Rat) * (n : Rat) * u64 * ((R.M_X + R.M_rHat + 1) * pow2Z (-537))) ≤
            pow2Z 629 := by
          have h := Rat.mul_le_mul_of_nonneg_left hB (by decide : (0 : Rat) ≤ 128)
          rwa [show (128 : Rat) * pow2Z 622 = ((2 ^ 7 : Nat) : Rat) * pow2Z 622 from rfl,
            pow2Z_mul_pow2 7 622 629 (by decide)] at h
        have hC' : 64 * ((n : Rat) * eta64) ≤ pow2Z 628 := by
          have h := Rat.mul_le_mul_of_nonneg_left hC (by decide : (0 : Rat) ≤ 64)
          rwa [show (64 : Rat) * pow2Z 622 = ((2 ^ 6 : Nat) : Rat) * pow2Z 622 from rfl,
            pow2Z_mul_pow2 6 622 628 (by decide)] at h
        unfold BwenBoxRegime.δ_dual_v
        have heq1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
            64 * ((n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat)) := by
          simp only [Rat.mul_assoc]
        have heq2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
            128 * ((n : Rat) * (n : Rat) * u64 * ((R.M_X + R.M_rHat + 1) * pow2Z (-537))) := by
          simp only [Rat.mul_assoc]
        have heq3 : 64 * (n : Rat) * eta64 = 64 * ((n : Rat) * eta64) := Rat.mul_assoc _ _ _
        rw [heq1, heq2, heq3]
        have hAC : 64 * ((n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat)) +
            128 * ((n : Rat) * (n : Rat) * u64 * ((R.M_X + R.M_rHat + 1) * pow2Z (-537))) +
            64 * ((n : Rat) * eta64) =
            (64 * ((n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat)) + 64 * ((n : Rat) * eta64)) +
            128 * ((n : Rat) * (n : Rat) * u64 * ((R.M_X + R.M_rHat + 1) * pow2Z (-537))) := by
          rw [Rat.add_assoc, Rat.add_comm (128 * _), ← Rat.add_assoc]
        rw [hAC]
        exact pow2Z_add_le2 (pow2Z_add_le2 hA' hC' (by decide) (by decide)
          (by decide : (1 : Int) + 628 = 629)) hB' (by decide) (by decide)
          (by decide : (1 : Int) + 629 = 630)
      have hδc840 : R.δ_conj ≤ pow2Z 840 := by
        have h1 : 4 * R.M_β * R.δ_dual_v ≤ pow2Z 832 := by
          have hm := pow2Z_mul_le' R.hMβ R.δ_dual_v_nonneg R.hNoOverflow.2.2.1 hδdv630
            (by decide : (200 : Int) + 630 ≤ 830)
          have h := Rat.mul_le_mul_of_nonneg_left hm (by decide : (0 : Rat) ≤ 4)
          rw [show (4 : Rat) * pow2Z 830 = ((2 ^ 2 : Nat) : Rat) * pow2Z 830 from rfl,
            pow2Z_mul_pow2 2 830 832 (by decide), ← Rat.mul_assoc] at h
          exact h
        have h2 : 128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) ≤
            pow2Z 832 := by
          have h128u : 128 * u64 ≤ pow2Z (-46) := by
            have hm := Rat.mul_le_mul_of_nonneg_left u64_le_pow2Z_z (by decide : (0 : Rat) ≤ 128)
            rwa [show (128 : Rat) * pow2Z (-53) = ((2 ^ 7 : Nat) : Rat) * pow2Z (-53) from rfl,
              pow2Z_mul_pow2 7 (-53) (-46) (by decide)] at hm
          exact pow2Z_mul_le' (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
            (Rat.add_nonneg (Rat.mul_nonneg R.hMβ (Rat.add_nonneg R.M_dual_v_nonneg R.hMlam))
              (Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)))
            h128u hConjTerm844 (by decide : (-46 : Int) + 844 ≤ 832)
        have h3 : 128 * (R.M_β + R.M_ρ + 1) * eta64 ≤ pow2Z 832 := by
          have hR := pow2Z_add_le3 R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.2.2.1 h1le20
            (by decide) (by decide) (by decide) (by decide : (2 : Int) + 200 = 202)
          have h128 : 128 * (R.M_β + R.M_ρ + 1) ≤ pow2Z 209 := by
            have hm := Rat.mul_le_mul_of_nonneg_left hR (by decide : (0 : Rat) ≤ 128)
            rwa [show (128 : Rat) * pow2Z 202 = ((2 ^ 7 : Nat) : Rat) * pow2Z 202 from rfl,
              pow2Z_mul_pow2 7 202 209 (by decide)] at hm
          exact pow2Z_mul_le' (Rat.mul_nonneg (by decide)
            (Rat.add_nonneg (Rat.add_nonneg R.hMβ R.hMρ) (by decide)))
            (Rat.le_of_lt eta64_pos) h128 eta64_le_pow2Z_z (by decide : (209 : Int) + (-1075) ≤ 832)
        have h4 : 128 * pow2Z (-870) ≤ pow2Z 832 := by
          rw [show (128 : Rat) * pow2Z (-870) = ((2 ^ 7 : Nat) : Rat) * pow2Z (-870) from rfl,
            pow2Z_mul_pow2 7 (-870) (-863) (by decide)]
          exact pow2Z_le_of_le (by decide)
        unfold BwenBoxRegime.δ_conj
        exact Rat.le_trans
          (pow2Z_add_le4 h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)
            (by decide : (2 : Int) + 832 = 834))
          (pow2Z_le_of_le (by decide))
      have hm := pow2Z_mul_le' hpNN R.δ_conj_nonneg hp20 hδc840 (by decide : (20 : Int) + 840 ≤ 860)
      have h2 := Rat.mul_le_mul_of_nonneg_left hm (by decide : (0 : Rat) ≤ 2)
      rw [show (2 : Rat) * pow2Z 860 = ((2 ^ 1 : Nat) : Rat) * pow2Z 860 from rfl,
        pow2Z_mul_pow2 1 860 861 (by decide), ← Rat.mul_assoc] at h2
      exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
    have hT4 : 128 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z 868 := by
      have h1 := pow2Z_add_le3 hn20 hp20 h1le20 (by decide) (by decide) (by decide)
        (by decide : (2 : Int) + 20 = 22)
      have h128 : 128 * ((n : Rat) + (p : Rat) + 1) ≤ pow2Z 29 := by
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 128)
        rwa [show (128 : Rat) * pow2Z 22 = ((2 ^ 7 : Nat) : Rat) * pow2Z 22 from rfl,
          pow2Z_mul_pow2 7 22 29 (by decide)] at hm
      exact pow2Z_mul_le' (Rat.mul_nonneg (by decide) (Rat.add_nonneg (Rat.add_nonneg hnNN hpNN)
        (by decide))) (Rat.le_of_lt eta64_pos) h128 eta64_le_pow2Z_z
        (by decide : (29 : Int) + (-1075) ≤ 868)
    unfold BwenBoxRegime.E_dual_lo
    exact Rat.le_trans
      (pow2Z_add_le4 hT1 hT2 hT3 hT4 (by decide) (by decide) (by decide) (by decide)
        (by decide : (2 : Int) + 868 = 870))
      (pow2Z_le_of_le (by decide))
  have hpHi874 : pHi ≤ pow2Z 874 :=
    Rat.le_trans hpHi (Rat.le_trans (rat_add_le_right R.E_primal_hi hObjUb)
      (pow2Z_add_le3 hMfit862 hMreg622 hEp864 (by decide) (by decide) (by decide)
        (by decide : (2 : Int) + 872 = 874)))
  have hnegDlo874 : -dLo ≤ pow2Z 874 := by
    have hnegDual : -B.dualObj θ ≤ R.M_dfit + R.M_conj :=
      rat_neg_le_of_le (rat_abs_le_iff.mp hDualAbs).1
    have hdLoNeg : -dLo ≤ -B.dualObj θ + R.E_dual_lo := by
      have hle : -(-B.dualObj θ + R.E_dual_lo) ≤ dLo := by
        rw [Rat.neg_add, Rat.neg_neg, ← Rat.sub_eq_add_neg]; exact hdLo
      exact rat_neg_le_of_le hle
    exact Rat.le_trans hdLoNeg (Rat.le_trans (rat_add_le_right R.E_dual_lo hnegDual)
      (pow2Z_add_le3 hMdfit866 hMconj868 hEd872 (by decide) (by decide) (by decide)
        (by decide : (2 : Int) + 872 = 874)))
  rw [Rat.sub_eq_add_neg]
  exact Rat.le_trans (pow2Z_add_le2 hpHi874 hnegDlo874 (by decide) (by decide)
    (by decide : (1 : Int) + 874 = 875)) (pow2Z_le_of_le (by decide))

/-! ## 2. `bwen_rescale_kaczmarz_comp_wp` (No-Op on Finite Box) -/

public theorem bwen_rescale_kaczmarz_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenRescaleKaczmarzCompSpec xs m Q X →
      Func.wp Γ bwen_rescale_kaczmarz_project_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thetaWs, out0, Rm, hm, hVal, hNg0, _hthetaL, hQ⟩
  unfold Func.wp bwen_rescale_kaczmarz_project_body
  have hQp : BoxP (Q () mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hng0B : (ps.nGroups == 0#64) = true := beq_iff_eq.mpr hPng0
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmH : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 Rm mem := hm
  clear hm
  fsteps_straight
  refine wp_h_ld_prob 0 ps.n hmH (BitVec.add_zero probPtr).symm (by decide) rfl ?_; fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 1#64)
    (fun Jng hJng => by
      fsteps_straight
      refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJng (1#64, ()) rfl)
    (fun _ (ng, ()) hngEq => ?_)
  dsimp only [Blocks.get] at *; subst hngEq; fsteps_straight
  refine wp_loop_inv_same (ts := [.bool, i64])
    (fun (hz, g, ()) => hz = false ∧ (g = 0#64 ∨ g = 1#64))
    (fun (_, g, ()) => 1 - g.toNat)
    (fun J2 hJ2 => by fsteps_straight; exact hJ2 (false, 0#64, ()) ⟨rfl, Or.inl rfl⟩)
    (fun J2 (hz, g, ()) ⟨hhz, hg01⟩ ih2 => ?_)
  subst hhz
  rcases hg01 with rfl | rfl
  · fsteps_straight
    refine wp_jnz_t (by decide) ?_; fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
      (fun Jg0 hJg0 => by
        fsteps_straight
        refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJg0 (0#64, ()) rfl)
      (fun _ (g0, ()) hg0 => ?_)
    dsimp only [Blocks.get] at *; subst hg0; fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
      (fun Jg1 hJg1 => by
        fsteps_straight
        refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_t hng0B ?_; fsteps_straight
        refine wp_h_ld_prob 1 ps.p hmH rfl (by decide) rfl ?_; fsteps_straight
        exact hJg1 (ps.p, ()) hPp)
      (fun _ (g1, ()) hg1 => ?_)
    dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
      (fun Jkd hJkd => by
        fsteps_straight
        refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJkd (0#32, ()) rfl)
      (fun _ (kd, ()) hkd => ?_)
    dsimp only [Blocks.get] at *; subst hkd; fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
      (fun Jgw hJgw => by
        fsteps_straight
        refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJgw (0#64, ()) rfl)
      (fun _ (gw, ()) hgw => ?_)
    dsimp only [Blocks.get] at *; subst hgw; fsteps_straight
    refine wp_join_same_eb (ts := [.bool]) (fun (hz', ()) => hz' = false)
      (fun Jb hJb => ?_) (fun _ (hz', ()) hhz' => ?_)
    · fsteps_straight
      refine wp_join0_same_eb True
        (fun J0 hJ0 => by
          fsteps_straight; refine wp_jnz_t (by decide) ?_; fsteps_straight; exact hJ0 trivial)
        (fun _ _ => ?_)
      dsimp only [Blocks.get] at *; fsteps_straight
      refine wp_loop_inv_same (ts := [.bool, i64])
        (fun (hz3, j, ()) => hz3 = false ∧ j.toNat ≤ P.p)
        (fun (_, j, ()) => P.p - j.toNat)
        (fun J3 hJ3 => by fsteps_straight; exact hJ3 (false, 0#64, ()) ⟨rfl, Nat.zero_le _⟩)
        (fun J3 (hz3, j, ()) ⟨hhz3, hjLe⟩ ih3 => ?_)
      subst hhz3; fsteps_straight
      refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by fsteps_straight; exact hJb (false, ()) rfl)
      have hjLt : j.toNat < P.p := hg1 ▸ decide_eq_true_iff.mp hjLtB
      have hjRho : j.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjLt
      have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
      have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
      let jF : Fin P.p := ⟨j.toNat, hjLt⟩
      have hloDec := (hCoord jF).2.2.2.2.2.2.1; rw [hlo jF] at hloDec
      have hhiDec := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
      have hloF := (decodeLoBound_some_fin hloDec).1
      have hhiF := (decodeHiBound_some_fin hhiDec).1
      have hloGe := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hhiGe := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      fsteps_straight
      refine wp_join_same_eb (ts := [.bool]) (fun (hz', ()) => hz' = false)
        (fun Jj hJj => ?_) (fun _ (hz', ()) hhz' => ?_)
      · fsteps_straight
        refine wp_h_ld_prob 7 ps.pRho hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_h_ld_rho j hmH rfl hjRho ?_; fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJj (false, ()) rfl)
        fsteps_straight
        refine wp_join_same_eb (ts := [.bool]) (fun (hz', ()) => hz' = false)
          (fun Ju hJu => ?_)
          (fun _ (hz', ()) hhz' => by
            dsimp only [Blocks.get] at *; subst hhz'; fsteps_straight; exact hJj (false, ()) rfl)
        fsteps_straight
        refine wp_join0_same_eb True (fun Jrhs hJrhs => ?_) (fun _ _ => ?_)
        · fsteps_straight
          refine wp_h_ld_prob 9 ps.pHi hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_h_ld_hi j hmH rfl hjHi ?_; fsteps_straight
          refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp (hhiGe.symm ▸ hhiF))) ?_
          fsteps_straight; exact hJrhs trivial
        · dsimp only [Blocks.get] at *; fsteps_straight
          refine wp_h_ld_prob 8 ps.pLo hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_h_ld_lo j hmH rfl hjLo ?_; fsteps_straight
          refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp (hloGe.symm ▸ hloF))) ?_
          fsteps_straight; exact hJu (false, ()) rfl
      · dsimp only [Blocks.get] at *; subst hhz'; fsteps_straight
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_max hjLt hpM
        exact ih3 (false, j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨rfl, hj1 ▸ hjLt⟩
    · dsimp only [Blocks.get] at *; subst hhz'; fsteps_straight
      exact ih2 (false, 1#64, ()) (by decide) ⟨rfl, Or.inr rfl⟩
  · fsteps_straight
    refine wp_jnz_f (by decide) ?_; fsteps_straight
    refine wp_group_1 fun Jret hJret => ?_; fsteps_straight
    refine wp_jnz_f rfl ?_; fsteps_straight
    exact hQp.unbox

/-! ## 3. `bwen_rescale_compute_alpha_comp_wp` (Returns `1.0` Read-Only on Finite Box) -/

public theorem bwen_rescale_compute_alpha_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenRescaleComputeAlphaCompSpec xs m Q X →
      Func.wp Γ bwen_rescale_compute_alpha_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thetaWs, out0, Rm, hm, hVal, hNg0, _hthetaL, hNonZero, hQ⟩
  unfold Func.wp bwen_rescale_compute_alpha_body
  have hQp : BoxP (Q (0x3FF0000000000000#64, ()) mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hng0B : (ps.nGroups == 0#64) = true := beq_iff_eq.mpr hPng0
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmH : HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs out0 Rm mem := hm
  clear hm
  fsteps_straight
  refine wp_h_ld_prob 0 ps.n hmH (BitVec.add_zero probPtr).symm (by decide) rfl ?_; fsteps_straight
  refine wp_h_ld_prob 1 ps.p hmH rfl (by decide) rfl ?_; fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 1#64)
    (fun Jng hJng => by
      fsteps_straight
      refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJng (1#64, ()) rfl)
    (fun _ (ng, ()) hngEq => ?_)
  dsimp only [Blocks.get] at *; subst hngEq; fsteps_straight
  -- Loop 1 (`while (j < p)`): breaks with `pure_zero_conj = false`!
  refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
    (fun x => x) (fun (pz, _, ()) mlB => mlB = mem ∧ pz = false)
    (fun x => x) (fun (j9, ()) => P.p - j9.toNat)
    (fun (j9, ()) ml9 => ml9 = mem ∧ j9.toNat ≤ P.p ∧
      ∀ k : Fin P.p, k.val < j9.toNat → P.rho k = 0 ∧ loVal k = 0 ∧ hiVal k = 0)
    (fun B9 (pz, j9, ()) mlB ⟨hmlB, hpzF⟩ => ?_)
    (fun B9 L9 (j9, ()) ml9 hB9 ih9 ⟨hml9, hj9Le, hAllZ⟩ => ?_)
    (fun _ _ _ hL9 => by
      fsteps_straight
      exact hL9 (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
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
      -- Loop 3 (`g = 0`, `ng = 1`): finite box => `alpha = 1.0` untouched!
      refine wp_loop_inv_same (ts := [i64, i64, f64])
        (fun (_, g11, alpha, ()) =>
          alpha = 0x3FF0000000000000#64 ∧ (g11 = 0#64 ∨ g11 = 1#64))
        (fun (_, g11, _, ()) => 1 - g11.toNat)
        (fun J11 hJ11 => by
          fsteps_straight
          exact hJ11 (j9, 0#64, 0x3FF0000000000000#64, ()) ⟨rfl, Or.inl rfl⟩)
        (fun J11 (j11, g11, alpha, ()) ⟨hα1, hg11⟩ ih11 => ?_)
      subst hα1
      rcases hg11 with rfl | rfl
      · fsteps_straight
        refine wp_jnz_t (by decide) ?_; fsteps_straight
        refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
          (fun Jg0 hJg0 => by
            fsteps_straight
            refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJg0 (0#64, ()) rfl)
          (fun _ (g0, ()) hg0 => ?_)
        dsimp only [Blocks.get] at *; subst hg0; fsteps_straight
        refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
          (fun Jg1 hJg1 => by
            fsteps_straight
            refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_jnz_t hng0B ?_; fsteps_straight
            refine wp_h_ld_prob 1 ps.p hmH rfl (by decide) rfl ?_; fsteps_straight
            exact hJg1 (ps.p, ()) hPp)
          (fun _ (g1, ()) hg1 => ?_)
        dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
          (fun Jkd hJkd => by
            fsteps_straight
            refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJkd (0#32, ()) rfl)
          (fun _ (kd, ()) hkd => ?_)
        dsimp only [Blocks.get] at *; subst hkd; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
          (fun Jgw hJgw => by
            fsteps_straight
            refine wp_h_ld_prob 2 ps.nGroups hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_jnz_t hng0B ?_; fsteps_straight; exact hJgw (0#64, ()) rfl)
          (fun _ (gw, ()) hgw => ?_)
        dsimp only [Blocks.get] at *; subst hgw; fsteps_straight
        refine wp_join_same_eb (ts := [i64, f64])
          (fun xs => xs.2.1 = 0x3FF0000000000000#64) (fun Ja hJa => ?_)
          (fun _ (j11', a', ()) ha' => ?_)
        · fsteps_straight
          refine wp_join0_same_eb True
            (fun J0 hJ0 => by
              fsteps_straight; refine wp_jnz_t (by decide) ?_; fsteps_straight; exact hJ0 trivial)
            (fun _ _ => ?_)
          dsimp only [Blocks.get] at *; fsteps_straight
          refine wp_while_break_state (brkTs := [i64, f64]) (lpTs := [i64, f64])
            (fun x => x) (fun (_, aB, ()) mlB12 => mlB12 = mem ∧ aB = 0x3FF0000000000000#64)
            (fun x => x) (fun (j12, _, ()) => P.p - j12.toNat)
            (fun (j12, a12, ()) ml12 =>
              ml12 = mem ∧ j12.toNat ≤ P.p ∧ a12 = 0x3FF0000000000000#64)
            (fun _ (jB, aB, ()) _ ⟨hml, ha⟩ => by
              rcases hml.symm with rfl; rcases ha with rfl; fsteps_straight
              exact hJa (jB, 0x3FF0000000000000#64, ()) rfl)
            (fun _ _ (j12, a12, ()) _ hB12 ih12 ⟨hml, hj12Le, ha12⟩ => ?_)
            (fun _ _ _ hL12 => by
              fsteps_straight
              exact hL12 (0#64, 0x3FF0000000000000#64, ()) mem ⟨rfl, Nat.zero_le _, rfl⟩)
          rcases hml.symm with rfl; rcases ha12 with rfl; fsteps_straight
          refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by
            fsteps_straight; exact hB12 (j12, 0x3FF0000000000000#64, ()) mem ⟨rfl, rfl⟩)
          have hjLt : j12.toNat < P.p := hg1 ▸ decide_eq_true_iff.mp hjLtB
          have hjRho : j12.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjLt
          have hjLo : j12.toNat < pb.loWs.length := hloL.symm ▸ hjLt
          have hjHi : j12.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
          let jF : Fin P.p := ⟨j12.toNat, hjLt⟩
          have hloDec := (hCoord jF).2.2.2.2.2.2.1; rw [hlo jF] at hloDec
          have hhiDec := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
          have hloF := (decodeLoBound_some_fin hloDec).1
          have hhiF := (decodeHiBound_some_fin hhiDec).1
          have hloGe := getElem_eq_getD pb.loWs 0#64 hjLo rfl
          have hhiGe := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
          fsteps_straight
          refine wp_join_same_eb (ts := [f64]) (fun (a', ()) => a' = 0x3FF0000000000000#64)
            (fun Jj hJj => ?_) (fun _ (a', ()) ha' => ?_)
          · fsteps_straight
            refine wp_h_ld_prob 7 ps.pRho hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_h_ld_rho j12 hmH rfl hjRho ?_; fsteps_straight
            refine wp_jnz_split (fun _ => ?_)
              (fun _ => by fsteps_straight; exact hJj (0x3FF0000000000000#64, ()) rfl)
            fsteps_straight
            refine wp_join0_same_eb False (fun _ _ => ?_) (fun _ hF => False.elim hF)
            fsteps_straight
            refine wp_h_ld_prob 9 ps.pHi hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_h_ld_hi j12 hmH rfl hjHi ?_; fsteps_straight
            refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp (hhiGe.symm ▸ hhiF))) ?_
            fsteps_straight
            refine wp_h_ld_prob 8 ps.pLo hmH rfl (by decide) rfl ?_; fsteps_straight
            refine wp_h_ld_lo j12 hmH rfl hjLo ?_; fsteps_straight
            refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp (hloGe.symm ▸ hloF))) ?_
            fsteps_straight
            exact hJj (0x3FF0000000000000#64, ()) rfl
          · dsimp only [Blocks.get] at *; subst ha'; fsteps_straight
            have hj1 : (j12 + 1#64).toNat = j12.toNat + 1 := bv64_add1_max hjLt hpM
            exact ih12 (j12 + 1#64, 0x3FF0000000000000#64, ()) mem
              (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
              ⟨rfl, hj1 ▸ hjLt, rfl⟩
        · dsimp only [Blocks.get] at *; subst ha'; fsteps_straight
          exact ih11 (j11', 1#64, 0x3FF0000000000000#64, ()) (by dsimp only; decide)
            ⟨rfl, Or.inr rfl⟩
      · have h1gt0 : fcmpLeaf .gt .d 0x3FF0000000000000#64 0#64 = true := by decide
        fsteps_straight
        refine wp_jnz_f (by decide) ?_; fsteps_straight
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
  · subst hml9; fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j9.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
      have hjRho : j9.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjLt
      have hjLo : j9.toNat < pb.loWs.length := hloL.symm ▸ hjLt
      have hjHi : j9.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
      let jF : Fin P.p := ⟨j9.toNat, hjLt⟩
      have hCj := hCoord jF
      have hgrho := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
      have hglo := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hghi := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      have hloDec := hCj.2.2.2.2.2.2.1; rw [hlo jF] at hloDec
      have hhiDec := hCj.2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
      obtain ⟨hloF, hloV⟩ := decodeLoBound_some_fin hloDec
      obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_fin hhiDec
      fsteps_straight
      refine wp_h_ld_prob 7 ps.pRho hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_h_ld_rho j9 hmH rfl hjRho ?_; fsteps_straight
      refine wp_jnz_split
        (fun _ => by fsteps_straight; exact hB9 (false, j9, ()) ml9 ⟨rfl, rfl⟩)
        (fun hrhoF => ?_)
      have hrho0 : P.rho jF = 0 := by
        by_cases h0 : P.rho jF = 0
        · exact h0
        · exfalso
          have hpos : 0 < f64ValRat (pb.rhoWs[j9.toNat]'hjRho) := by
            rw [hgrho, hCj.2.2.2.2.2.1]
            exact Rat.lt_of_le_of_ne (P.hrho jF) (Ne.symm h0)
          have h1 := (fcmpLeaf_gt_zero_iff (hgrho.symm ▸ hCj.2.2.2.2.1)).mpr hpos
          exact Bool.false_ne_true (hrhoF.symm.trans h1)
      fsteps_straight
      refine wp_h_ld_prob 8 ps.pLo hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_h_ld_lo j9 hmH rfl hjLo ?_; fsteps_straight
      refine wp_jnz_split
        (fun _ => by fsteps_straight; exact hB9 (false, j9, ()) ml9 ⟨rfl, rfl⟩)
        (fun hloGtF => ?_)
      fsteps_straight
      refine wp_h_ld_prob 9 ps.pHi hmH rfl (by decide) rfl ?_; fsteps_straight
      refine wp_h_ld_hi j9 hmH rfl hjHi ?_; fsteps_straight
      refine wp_jnz_split
        (fun _ => by fsteps_straight; exact hB9 (false, j9, ()) ml9 ⟨rfl, rfl⟩)
        (fun hhiLtF => ?_)
      fsteps_straight
      refine wp_join0_same_eb (0 ≤ f64ValRat (pb.loWs.getD j9.toNat 0#64))
        (fun Jlo hJlo => ?_) (fun _ hloGe0 => ?_)
      · fsteps_straight
        refine wp_h_ld_prob 8 ps.pLo hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_h_ld_lo j9 hmH rfl hjLo ?_; fsteps_straight
        refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp (hglo.symm ▸ hloF))) ?_
        fsteps_straight
        refine wp_h_ld_prob 8 ps.pLo hmH rfl (by decide) rfl ?_; fsteps_straight
        refine wp_h_ld_lo j9 hmH rfl hjLo ?_; fsteps_straight
        refine wp_jnz_split
          (fun _ => by fsteps_straight; exact hB9 (false, j9, ()) ml9 ⟨rfl, rfl⟩)
          (fun hloLtF => ?_)
        fsteps_straight
        refine hJlo ?_
        by_cases hlt : f64ValRat (pb.loWs.getD j9.toNat 0#64) < 0
        · exfalso
          have h1 := (fcmpLeaf_lt_zero_iff (hglo.symm ▸ hloF)).mpr (by rw [hglo]; exact hlt)
          exact Bool.false_ne_true (hloLtF.symm.trans h1)
        · exact Rat.not_lt.mp hlt
      · dsimp only [Blocks.get] at *; fsteps_straight
        refine wp_join0_same_eb (f64ValRat (pb.hiWs.getD j9.toNat 0#64) ≤ 0)
          (fun Jhi hJhi => ?_) (fun _ hhiLe0 => ?_)
        · fsteps_straight
          refine wp_h_ld_prob 9 ps.pHi hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_h_ld_hi j9 hmH rfl hjHi ?_; fsteps_straight
          refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp (hghi.symm ▸ hhiF))) ?_
          fsteps_straight
          refine wp_h_ld_prob 9 ps.pHi hmH rfl (by decide) rfl ?_; fsteps_straight
          refine wp_h_ld_hi j9 hmH rfl hjHi ?_; fsteps_straight
          refine wp_jnz_split
            (fun _ => by fsteps_straight; exact hB9 (false, j9, ()) ml9 ⟨rfl, rfl⟩)
            (fun hhiGtF => ?_)
          fsteps_straight
          refine hJhi ?_
          by_cases hgt : 0 < f64ValRat (pb.hiWs.getD j9.toNat 0#64)
          · exfalso
            have h1 := (fcmpLeaf_gt_zero_iff (hghi.symm ▸ hhiF)).mpr (by rw [hghi]; exact hgt)
            exact Bool.false_ne_true (hhiGtF.symm.trans h1)
          · exact Rat.not_lt.mp hgt
        · fsteps_straight
          have hlo0 : loVal jF = 0 := by
            have hloLe0 : loVal jF ≤ 0 := by
              by_cases hgt : 0 < loVal jF
              · exfalso
                have h1 := (fcmpLeaf_gt_zero_iff (hglo.symm ▸ hloF)).mpr
                  (by rw [hglo, hloV]; exact hgt)
                exact Bool.false_ne_true (hloGtF.symm.trans h1)
              · exact Rat.not_lt.mp hgt
            exact Rat.le_antisymm hloLe0 (hloV ▸ hloGe0)
          have hhi0 : hiVal jF = 0 := by
            have hhiGe0 : 0 ≤ hiVal jF := by
              by_cases hlt : hiVal jF < 0
              · exfalso
                have h1 := (fcmpLeaf_lt_zero_iff (hghi.symm ▸ hhiF)).mpr
                  (by rw [hghi, hhiV]; exact hlt)
                exact Bool.false_ne_true (hhiLtF.symm.trans h1)
              · exact Rat.not_lt.mp hlt
            exact Rat.le_antisymm (hhiV ▸ hhiLe0) hhiGe0
          have hj1 : (j9 + 1#64).toNat = j9.toNat + 1 := bv64_add1_max hjLt hpM
          refine ih9 (j9 + 1#64, ()) ml9 (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
            ⟨rfl, hj1 ▸ hjLt, fun k hk => ?_⟩
          rw [hj1] at hk
          by_cases hkj : k.val = j9.toNat
          · have hke : k = jF := Fin.ext hkj; rw [hke]; exact ⟨hrho0, hlo0, hhi0⟩
          · exact hAllZ k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)
    · exfalso
      have hjEq : j9.toNat = P.p :=
        Nat.le_antisymm hj9Le (Nat.not_lt.mp (hPp ▸ decide_eq_false_iff_not.mp hjGeB))
      rcases hNonZero with ⟨c, hc⟩
      have ⟨h1, h2, h3⟩ := hAllZ c (hjEq.symm ▸ c.isLt)
      rcases hc with h | h | h
      · exact Rat.ne_of_gt h h1
      · exact h h2
      · exact h h3

/-! ## 4. `bwen_rescale_dual_for_beta_comp_wp` (Returns `true` on Retry 0 with `θ = r`) -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem ldF64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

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

public theorem bwen_rescale_dual_for_beta_comp_wp (Γ : Env)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerCompSpec)
    (hKacz : Γ.Has "bwen_rescale_kaczmarz_project" bwenRescaleKaczmarzCompSpec)
    (hAlpha : Γ.Has "bwen_rescale_compute_alpha" bwenRescaleComputeAlphaCompSpec) :
    ∀ xs m Q X, bwenRescaleDualForBetaCompSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_for_beta_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, rWs, thetaWs, out0, Rm,
      hm, hVal, hNg0, hRhoSep, hNonZero, hbetaL, hrL, hthetaL, hrBd, hQ⟩
  unfold Func.wp bwen_rescale_dual_for_beta_body
  have hQp : BoxP (∀ (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      thetaWs'.length = P.n →
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs'.getD i.val 0#64) = true ∧
        f64ValRat (thetaWs'.getD i.val 0#64) = f64ValRat (rWs.getD i.val 0#64)) →
      Q (true, ()) m') := ⟨hQ⟩
  clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hMrH950 : Reg.M_rHat ≤ pow2Z 950 :=
    Rat.le_trans (regime_M_rHat_le_422' Reg) (pow2Z_le_of_le (by decide))
  have hm0 : RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 Rm
    mem := hm
  obtain ⟨_, hHdr0⟩ := probMem_view_hdr
    (F := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm)
    (fperm% [RescaleMem] hm0)
  clear hm
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hHdr0
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight
  -- Loop 1: copy `r` -> `theta_out`
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ P.n ∧
      ∃ thL, thL.length = P.n ∧
        RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL out0 Rm ml ∧
        ∀ k : Fin P.n, k.val < i.toNat → thL.getD k.val 0#64 = rWs.getD k.val 0#64)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1
      exact ⟨Nat.zero_le _, thetaWs, hthetaL, hm0, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J1 (i, ()) ml hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hiLe, thL, hthL, hmL, hEq1⟩
  have hRT := rescale_view_r_theta hmL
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
    fguard => _ hnotFin
    rotate_left 1
    · exact False.elim (not_iv_is_finite_false (hgr.symm ▸ (hrBd ⟨i.toNat, hiLt⟩).1) hnotFin)
    fsteps_straight
    refine wp_ld (ldF64_mul8 (a := rPtr) (i := i) hiR hRT) ?_; fsteps_straight
    have hThF := rescale_view_theta hmL
    refine wp_st_f64 thetaOutPtr i.toNat (addr_mul8 thetaOutPtr i i.toNat rfl) hThF hiTh
      fun m' hm' => ?_
    dsimp only [Arg.val] at hm'; fsteps_straight
    have h1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_max hiLt hnM
    refine ih1 (i + 1#64, ()) m' (by dsimp only; rw [h1]; exact nat_sub_succ_lt hiLt)
      ⟨h1 ▸ hiLt, thL.set i.toNat rWs[i.toNat], by rw [List.length_set, hthL],
        rescale_of_theta hm', fun k hk => ?_⟩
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
    let Rext : Mem 64 → Prop :=
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 rPtr rWs ⋆ Rm
    refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
      (hKacz (probPtr, thetaOutPtr, outPtr, ()) ml _ X
        ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thL, out0, Rext,
          fperm% [RescaleMem, Rext] hmL, hVal, hNg0, hthL, ?_⟩)
    dsimp only; fsteps_straight
    refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
      (hAlpha (probPtr, thetaOutPtr, outPtr, ()) ml _ X
        ⟨ps, pb, P, loVal, hiVal, hlo, hhi, thL, out0, Rext,
          fperm% [RescaleMem, Rext] hmL, hVal, hNg0, hthL, hNonZero, ?_⟩)
    dsimp only; fsteps_straight
    -- Loop 2: scale `theta_out[i] = 1.0 * theta_out[i]`
    refine wp_loop_inv (ts := [i64])
      (fun (i14, ()) ml14 => i14.toNat ≤ P.n ∧
        ∃ th14, th14.length = P.n ∧
          RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs th14 out0 Rm ml14 ∧
          ∀ k : Fin P.n,
            f64IsFinite (th14.getD k.val 0#64) = true ∧
            f64ValRat (th14.getD k.val 0#64) = f64ValRat (rWs.getD k.val 0#64))
      (fun (i14, ()) _ => P.n - i14.toNat)
      (fun J14 hJ14 => by
        fsteps_straight; apply hJ14
        exact ⟨Nat.zero_le _, thL, hthL, hmL, fun k => by rw [hAll1 k]; exact ⟨(hrBd k).1, rfl⟩⟩)
      (fun J14 (i14, ()) ml14 hinv14 ih14 => ?_)
    rcases hinv14 with ⟨hi14Le, th14, hth14, hm14, hPres14⟩
    have hTh14 := rescale_view_theta hm14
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
      have ⟨hyF, hyV⟩ := fmul_one_exact (hgt.symm ▸ hcurF)
        (by rw [hgt, hcurV]; exact Rat.le_trans (hrBd ⟨i14.toNat, hiLt⟩).2 hMrH950) hRel
      refine ih14 (i14 + 1#64, ()) m14' (by dsimp only; rw [h1]; exact nat_sub_succ_lt hiLt)
        ⟨h1 ▸ hiLt, th14.set i14.toNat r, by rw [List.length_set, hth14],
          rescale_of_theta hm14', fun k => ?_⟩
      by_cases hki : k.val = i14.toNat
      · rw [hki, GrindCheckers.Common.getD_set_self th14 i14.toNat r 0#64 hiTh, hyV, hgt, hcurV]
        exact ⟨hyF, rfl⟩
      · rw [GrindCheckers.Common.getD_set_ne th14 i14.toNat k.val r 0#64 hki]
        exact hPres14 k
    · -- Retry loop (`retry = 0u`): first `bwen_dual_lower` call returns `true` unconditionally!
      clear hTh14 J14 ih14 hi14Le
      fsteps_straight
      refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
        (fun x => x) (fun _ _ => False)
        (fun x => x) (fun (_, r15, ()) => 10 - r15.toNat)
        (fun (_, r15, ()) ml15 => r15 = 0#32 ∧ ml15 = ml14)
        (fun _ _ _ hFalse => False.elim hFalse)
        (fun _ _ (i15, r15, ()) ml15 _ _ ⟨hr15, hml15⟩ => ?_)
        (fun _ _ _ hL => by fsteps_straight; apply hL; exact ⟨rfl, rfl⟩)
      subst hr15 hml15
      fsteps_straight; fguard; fsteps_straight
      refine head_wp_call (vs := (probPtr, betaPtr, thetaOutPtr, outPtr, ())) rfl
        (hDual (probPtr, betaPtr, thetaOutPtr, outPtr, ()) ml15 _ X
          ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, th14, out0,
            array64 rPtr rWs ⋆ Rm, fperm% [RescaleMem] hm14,
            hVal, hNg0, hRhoSep, hbetaL, hth14,
            fun i => ⟨(hPres14 i).1, by rw [(hPres14 i).2]; exact (hrBd i).2⟩,
            fun out' m' _ _ _ _ _ hm' _ _ _ _ => ?_⟩)
      dsimp only; fguard; fsteps_straight
      exact hQp.unbox th14 out' m' hth14 (fperm% hm') hPres14

/-! ## 5. `bwen_check_cert_validated_comp_wp` (Guaranteed `return true`, `certified = 1`) -/

public theorem bwen_check_cert_validated_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperCompSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerCompSpec) :
    ∀ xs m Q X, bwenCheckCertValidatedCompSpec xs m Q X →
      Func.wp Γ bwen_check_cert_validated_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, βstar, betaWs, thetaWs, w2nWs, out0, Rm,
      hm, hVal, hNg0, hRhoSep, hbNe, htNe, hwNe, htolF, htolNN,
      hbetaL, hthetaL, hw2nL, hBetaFin, hThetaFin, hBox, hStar, hMin, hResErr, hTarget, hQ⟩
  unfold Func.wp bwen_check_cert_validated_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP (∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
      out'.certified = 1#64 → out'.errCode = bwenErrOk →
      (f64IsFinite out'.rad_hi = true →
        0 ≤ f64ValRat out'.rad_hi ∧
        2 * f64ValRat out'.gap_hi ≤ ratSq (f64ValRat out'.rad_hi)) →
      (∃ C : Fin P.effNg → Rat,
        f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
        ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
      UnifiedCertWitness P betaWs tol out'.D_lo out'.P_hi out'.gap_hi →
      Q (true, ()) m') := ⟨hQ⟩
  clear hQ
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
      ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, w2nWs, outInit,
        array64 thetaPtr thetaWs ⋆ Rm,
        fperm% [BwenCertOutMem, BwenCertOutStruct.toWords, outInit, ivNInfBits,
          ivPInfBits, bwenErrOk] hm6,
        hVal, hNg0, hbetaL, hw2nL, hBetaFin, hBox,
        fun w2nWs1 out1 m1' hw2n1 hm1' hPhiF hBoxU hsβEx hPhiLo hPhiUb => ?_⟩)
  dsimp only; fguard; fsteps_straight
  have hmDual : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out1 ⋆
      (array64 work2nPtr w2nWs1 ⋆ Rm)) m1' := by
    simp only [hbNe, ↓reduceIte]; exact fperm% hm1'
  refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, outPtr, ())) rfl
    (hDual (probPtr, betaPtr, thetaPtr, outPtr, ()) m1' _ X
      ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, thetaWs, out1,
        array64 work2nPtr w2nWs1 ⋆ Rm, hmDual, hVal, hNg0, hRhoSep,
        fun _ => hbetaL, hthetaL,
        fun i => ⟨hThetaFin i, regime_theta_abs_le_M_rHat Reg hBox hResErr i⟩,
        fun out2 m2' hp2 hg2 hr2 hc2 hs2 hm2' hDloF hCex hDloLo hDloHi => ?_⟩)
  simp only [hbNe, ↓reduceIte] at hm2'
  have hmOut2 : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi, out2.tmp_lo,
      out2.tmp_hi, out2.certified, out2.screenedCount, out2.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs1 ⋆ Rm)) m2' :=
    fperm% [BwenCertOutMem, BwenCertOutStruct.toWords] hm2'
  have hSub950 := checkCert_sub_950 Reg hBox hResErr (hp2 ▸ hPhiLo) (hp2 ▸ hPhiUb) hDloLo hDloHi
  clear hm2' hm1' hm6 hm5 hm4 hm3 hm2 hm1 hmOut0
  dsimp only; fguard; fsteps_straight
  refine wp_ld (ldF64_idx (i := 1) (by dsimp only [List.length]; decide) hmOut2) ?_; fsteps_straight
  refine wp_ld (show loadVal m2' f64 outPtr = some out2.D_lo from by
    simpa [BitVec.add_zero] using
      ldF64_idx (i := 0) (by dsimp only [List.length]; decide) hmOut2) ?_; fsteps_straight
  refine head_wp_call (vs := (out2.P_hi, out2.D_lo, ())) rfl
    (hSubHi (out2.P_hi, out2.D_lo, ()) m2' _ X
      ⟨hp2 ▸ hPhiF, hDloF, hSub950, fun gapHi hgapF hgapGe hgapLe => ?_⟩)
  have ⟨hgapNN, hgapLeTol⟩ : 0 ≤ f64ValRat gapHi ∧ f64ValRat gapHi ≤ f64ValRat tol := by
    rcases hTarget with ⟨hρPos, hPrim⟩ | ⟨hTolBase, hPrim⟩
    · exact Reg.dual_gap_cert_of_primal_err_rho hρPos hStar hMin hBox hPrim hResErr
        (hp2 ▸ hPhiLo) (hp2 ▸ hPhiUb) hDloHi hDloLo hgapGe hgapLe
    · exact Reg.dual_gap_cert_of_primal_err_box hTolBase hStar hMin hBox hPrim hResErr
        (hp2 ▸ hPhiLo) (hp2 ▸ hPhiUb) hDloHi hDloLo hgapGe hgapLe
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
    (hMulHi (0x4000000000000000#64, gapHi, ()) m3' _ X fun twoGap htwoGap => ?_)
  dsimp only; fsteps_straight
  refine head_wp_call (vs := (twoGap, ())) rfl
    (hSqrtHi (twoGap, ()) m3' _ X fun radHi hradHi => ?_)
  dsimp only; fsteps_straight
  refine wp_st_f64 outPtr 3 rfl hm3' (by dsimp only [List.length]; decide) fun m4' hm4' => ?_
  dsimp only [List.set, Arg.val] at hm4'
  fguard => _ hgapGt
  rotate_left 1; · rw [hgapLeT] at hgapGt; cases hgapGt
  fsteps_straight
  refine wp_st_i64 outPtr 6 rfl hm4' (by dsimp only [List.length]; decide) fun m5' hm5' => ?_
  dsimp only [List.set, Arg.val] at hm5'; fsteps_straight
  refine wp_st_i64 outPtr 8 rfl hm5' (by dsimp only [List.length]; decide) fun m6' hm6' => ?_
  dsimp only [List.set, Arg.val] at hm6'; fsteps_straight
  have hRad : f64IsFinite radHi = true →
      0 ≤ f64ValRat radHi ∧ 2 * f64ValRat gapHi ≤ ratSq (f64ValRat radHi) := by
    intro hradF
    obtain ⟨htgF, _, hradNN, hsqLe⟩ := hradHi hradF
    obtain ⟨_, _, hmulLe⟩ := htwoGap htgF
    rw [f64ValRat_two] at hmulLe
    exact ⟨hradNN, Rat.le_trans hmulLe hsqLe⟩
  rcases hsβEx with ⟨sβ, hNorm, hUniObj⟩
  rcases hCex with ⟨C, hDloC, hCb⟩
  refine hQp.unbox w2nWs1
    ⟨out2.D_lo, out2.P_hi, gapHi, radHi, out2.tmp_lo, out2.tmp_hi,
      1#64, out2.screenedCount, bwenErrOk⟩
    m6' hw2n1
    (fperm% [BwenCertOutMem, BwenCertOutStruct.toWords, bwenErrOk] hm6')
    rfl rfl hRad ⟨C, hDloC, hCb⟩
    ⟨hbetaL, htolF, htolNN, hDloF, hp2 ▸ hPhiF, hgapF, hgapNN, hgapLeTol, hgapGe, hBetaFin,
      sβ, θ, C, hBoxU, hNorm, hp2 ▸ hUniObj, hDloC, hCb⟩

/-! ## 6. Combined Checker Segment Certificates (`dualGapCheckerCoreCert`,
  `dualGapCheckerEntryCert`) -/

public theorem dualGapCheckerCoreCert :
    SegCert dualGapIv64Specs checkerCoreFns dualGapCheckerCoreSpecs := by
  intro Γ hIv hSat
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in dualGapIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiSpec f64AddHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoSpec f64SubLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubHiC : "f64_sub_hi",
    (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr f64MulLoSpec f64MulLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiSpec f64MulHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivLoC : "f64_div_lo",
    (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivHiC : "f64_div_hi",
    (specOr f64DivHiSpec f64DivHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr f64SqrtHiSpec f64SqrtHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hNormC : "iv_norm2_sq_f64", (specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec)
    from hIv in dualGapIv64Specs
  has_spec hDotNormC : "iv_dot_and_norm_f64",
    (specOr ivDotAndNormF64Spec ivDotAndNormF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hEncPairC : "iv_norm_enclose_pair",
    (specOr ivNormEnclosePairSpec ivNormEnclosePairCompSpec)
    from hIv in dualGapIv64Specs
  has_spec hHalfC : "bwen_half_conj_hi", (specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec)
    from hSat in dualGapCheckerCoreSpecs
  has_spec hCoordC : "bwen_coord_conj_hi_p", (specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec)
    from hSat in dualGapCheckerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hSat in dualGapCheckerCoreSpecs
  has_spec hGrpConjC : "bwen_group_conj_hi", (specOr bwenGroupConjHiSpec bwenGroupConjHiCompSpec)
    from hSat in dualGapCheckerCoreSpecs
  have hAddHi := has_of_specOr_left hAddHiC; have hAddHiComp := has_of_specOr_right hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC; have hSubLoComp := has_of_specOr_right hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left hMulLoC; have hMulLoComp := has_of_specOr_right hMulLoC
  have hMulHi := has_of_specOr_left hMulHiC; have hMulHiComp := has_of_specOr_right hMulHiC
  have hDivLo := has_of_specOr_left hDivLoC
  have hDivHi := has_of_specOr_left hDivHiC; have hDivHiComp := has_of_specOr_right hDivHiC
  have hSqrtHi := has_of_specOr_left hSqrtHiC; have hSqrtHiComp := has_of_specOr_right hSqrtHiC
  have hDot := has_of_specOr_left hDotC; have hDotComp := has_of_specOr_right hDotC
  have hNorm := has_of_specOr_left hNormC; have hNormComp := has_of_specOr_right hNormC
  have hDotNorm := has_of_specOr_left hDotNormC; have hDotNormComp := has_of_specOr_right hDotNormC
  have hEncPair := has_of_specOr_left hEncPairC; have hEncPairComp := has_of_specOr_right hEncPairC
  have hHalf := has_of_specOr_left hHalfC; have hHalfComp := has_of_specOr_right hHalfC
  have hCoord := has_of_specOr_left hCoordC; have hCoordComp := has_of_specOr_right hCoordC
  have hGrpConj := has_of_specOr_left hGrpConjC; have hGrpConjComp := has_of_specOr_right hGrpConjC
  exact ⟨SpecEntry.Impl.of (bwen_prob_bytes_size_wp Γ),
    SpecEntry.Impl.of (bwen_validate_prob_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr (bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi)
      (bwen_half_conj_hi_comp_wp Γ hSubHiComp hMulLoComp hMulHiComp hDivHiComp)),
    SpecEntry.Impl.of (impl_of_specOr (bwen_coord_conj_hi_p_wp Γ hSubHi hHalf)
      (bwen_coord_conj_hi_p_comp_wp Γ hSubHiComp hHalfComp)),
    SpecEntry.Impl.of (bwen_group_is_pure_wp Γ),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_primal_upper_wp Γ hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm)
      (bwen_primal_upper_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp
        hSqrtHiComp hDotNormComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_group_conj_hi_wp Γ hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hSqrtHi
        hDot hDotNorm hEncPair hCoord hPure)
      (bwen_group_conj_hi_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hDivHiComp
        hDotComp hDotNorm hEncPairComp hCoordComp)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_dual_lower_wp Γ hAddHi hSubLo hMulHi hSqrtHi hDot hNorm hGrpConj)
      (bwen_dual_lower_comp_wp Γ hAddHiComp hSubLoComp hMulHiComp hSqrtHiComp
        hDotComp hNormComp hGrpConjComp)),
    trivial⟩

public theorem dualGapCheckerEntryCert :
    SegCert (dualGapIv64Specs ++ dualGapCheckerCoreSpecs) checkerEntryFns
      dualGapCheckerEntrySpecs := by
  intro Γ hDeps hSat
  have hIv := hDeps.left; have hCore := hDeps.right
  has_spec hDn : "f64_next_dn", f64NextDnSpec from hIv in dualGapIv64Specs
  has_spec hAddLoC : "f64_add_lo",
    (specOr f64AddLoSpec f64AddLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hAddHiC : "f64_add_hi",
    (specOr f64AddHiSpec f64AddHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubLoC : "f64_sub_lo",
    (specOr f64SubLoSpec f64SubLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSubHiC : "f64_sub_hi",
    (specOr f64SubHiSpec f64SubHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulLoC : "f64_mul_lo",
    (specOr f64MulLoSpec f64MulLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hMulHiC : "f64_mul_hi",
    (specOr f64MulHiSpec f64MulHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDivLoC : "f64_div_lo",
    (specOr f64DivLoSpec f64DivLoCompSpec) from hIv in dualGapIv64Specs
  has_spec hSqrtHiC : "f64_sqrt_hi",
    (specOr f64SqrtHiSpec f64SqrtHiCompSpec) from hIv in dualGapIv64Specs
  has_spec hDotC : "iv_dot_f64", (specOr ivDotF64Spec ivDotF64CompSpec) from hIv in dualGapIv64Specs
  has_spec hSz : "bwen_prob_bytes_size", bwenProbBytesSizeSpec from hCore in dualGapCheckerCoreSpecs
  has_spec hValidate : "bwen_validate_prob",
    bwenValidateProbSpec from hCore in dualGapCheckerCoreSpecs
  has_spec hPure : "bwen_group_is_pure", bwenGroupIsPureSpec from hCore in dualGapCheckerCoreSpecs
  has_spec hPrimalC : "bwen_primal_upper", (specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec)
    from hCore in dualGapCheckerCoreSpecs
  has_spec hDualC : "bwen_dual_lower", (specOr bwenDualLowerSpec bwenDualLowerCompSpec)
    from hCore in dualGapCheckerCoreSpecs
  has_spec hSglTerm : "bwen_sgl_term_sq", bwenSglTermSqSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hBisect : "bwen_sgl_bisect_alpha",
    bwenSglBisectAlphaSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hKaczC : "bwen_rescale_kaczmarz_project",
    (specOr bwenRescaleKaczmarzProjectSpec bwenRescaleKaczmarzCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hAlphaC : "bwen_rescale_compute_alpha",
    (specOr bwenRescaleComputeAlphaSpec bwenRescaleComputeAlphaCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hRescaleC : "bwen_rescale_dual_for_beta",
    (specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hCheckValC : "bwen_check_cert_validated",
    (specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedCompSpec)
    from hSat in dualGapCheckerEntrySpecs
  has_spec hCheckCert : "bwen_check_cert", bwenCheckCertSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hParse : "bwen_parse_prob_bytes",
    bwenParseProbBytesSpec from hSat in dualGapCheckerEntrySpecs
  has_spec hFinalize : "bwen_finalize_gap",
    bwenFinalizeGapSpec from hSat in dualGapCheckerEntrySpecs
  have hAddLo := has_of_specOr_left hAddLoC
  have hAddHi := has_of_specOr_left hAddHiC
  have hSubLo := has_of_specOr_left hSubLoC
  have hSubHi := has_of_specOr_left hSubHiC; have hSubHiComp := has_of_specOr_right hSubHiC
  have hMulLo := has_of_specOr_left hMulLoC
  have hMulHi := has_of_specOr_left hMulHiC
  have hDivLo := has_of_specOr_left hDivLoC
  have hSqrtHi := has_of_specOr_left hSqrtHiC
  have hDot := has_of_specOr_left hDotC
  have hPrimal := has_of_specOr_left hPrimalC; have hPrimalComp := has_of_specOr_right hPrimalC
  have hDual := has_of_specOr_left hDualC; have hDualComp := has_of_specOr_right hDualC
  have hKacz := has_of_specOr_left hKaczC; have hKaczComp := has_of_specOr_right hKaczC
  have hAlpha := has_of_specOr_left hAlphaC; have hAlphaComp := has_of_specOr_right hAlphaC
  have hRescale := has_of_specOr_left hRescaleC
  have hCheckVal := has_of_specOr_left hCheckValC
  exact ⟨SpecEntry.Impl.of (bwen_sgl_term_sq_wp Γ hSubHi hMulLo hMulHi),
    SpecEntry.Impl.of (bwen_sgl_bisect_alpha_wp Γ hDn hAddHi hSubHi hMulHi
      hDivLo hSqrtHi hDot hSglTerm),
    SpecEntry.Impl.of (impl_of_specOr (bwen_rescale_kaczmarz_project_wp Γ hDot)
      (bwen_rescale_kaczmarz_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_rescale_compute_alpha_wp Γ hDn hDivLo hDot hPure hBisect)
      (bwen_rescale_compute_alpha_comp_wp Γ)),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_rescale_dual_for_beta_wp Γ hSubLo hMulHi hDual hKacz hAlpha)
      (bwen_rescale_dual_for_beta_comp_wp Γ hDualComp hKaczComp hAlphaComp)),
    SpecEntry.Impl.of (bwen_rescale_dual_wp Γ hRescale),
    SpecEntry.Impl.of (impl_of_specOr
      (bwen_check_cert_validated_wp Γ hSubHi hMulHi hSqrtHi hPrimal hDual)
      (bwen_check_cert_validated_comp_wp Γ hSubHiComp hMulHi hSqrtHi hPrimalComp hDualComp)),
    SpecEntry.Impl.of (bwen_check_cert_wp Γ hValidate hCheckVal),
    SpecEntry.Impl.of (bwen_cert_screen_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
      hSqrtHi hDot hPure),
    SpecEntry.Impl.of (bwen_parse_prob_bytes_wp Γ hSz),
    SpecEntry.Impl.of (bwen_check_work_bytes_wp Γ),
    SpecEntry.Impl.of (bwen_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
    SpecEntry.Impl.of
      (bwen_check_bytes_wp Γ hValidate hPrimal hRescale hCheckCert hParse hFinalize),
    trivial⟩

#assert_std3 bwen_rescale_kaczmarz_comp_wp
#assert_std3 bwen_rescale_compute_alpha_comp_wp
#assert_std3 bwen_rescale_dual_for_beta_comp_wp
#assert_std3 bwen_check_cert_validated_comp_wp
#assert_std3 dualGapCheckerCoreCert
#assert_std3 dualGapCheckerEntryCert

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualRescaleCertComp
