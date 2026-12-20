/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.GapSafeScreen
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.CertScreen`: Verified Gap-Safe Screening (`bwen_cert_screen_wp`)

Proves `bwen_cert_screen_wp` against `bwenCertScreenSpec` (`<= std3`, zero `sorry`/`admit`/`axiom`):
1. Preserves `out'.{D_lo, P_hi, gap_hi, rad_hi, certified, errCode} = out0.*` and writes
   `out'.screenedCount = cnt` across all paths (including the early-exit path and all three
   block kinds `BWEN`, `GROUP_SGL`, `ELITIST`).
2. Proves full **Tier-1 Gap-Safe screening soundness** (`ScreenFlagsSound`): whenever all blocks
   have `gKind = .bwen ∨ gWeight = 0`, bounds are finite, `βstar` is a global minimizer of
   `B := P.toBwenProblem ...`, `‖B.res βstar - θ‖₂² ≤ rad_hi²`, and `col_norm_hi[j] ≥ ‖X_j‖₂`,
   every coordinate screened to `ZERO` / `LO` / `HI` satisfies `βstar j = 0` / `B.lo j` / `B.hi j`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Zero-Bloat Arithmetic, Separation, & Direct WP Micro-Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx1 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (1 * j.toNat) := by
  rw [Nat.one_mul, BitVec.ofNat_toNat]; rfl

private theorem bv64_add1_lt_dim {j : BitVec 64} {p : Nat}
    (hj : j.toNat < p) (hp : p ≤ bwenMaxDim) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide))

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem col_fit_le {j n p len : Nat} (hlen : len = n * p) (hj : j < p) :
    j * n + n ≤ len := by
  have h1 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p n] at h1
  exact hlen.symm ▸ h1

private theorem col_addr_eq' {pX j nBV : BitVec 64} {n p : Nat}
    (hPn : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) (hj : j.toNat < p) :
    pX + j * nBV * 8#64 = pX + BitVec.ofNat 64 (8 * (j.toNat * n)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjM : j.toNat ≤ bwenMaxDim := Nat.le_trans (Nat.le_of_lt hj) hpM
  have hjn : j.toNat * n ≤ 1048576 * 1048576 := Nat.mul_le_mul hjM hnM
  have hjnLt : j.toNat * n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
  have h8jn : j.toNat * n * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjn) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjnLt, Nat.mod_eq_of_lt h8jn,
    Nat.mul_comm 8 (j.toNat * n), Nat.mod_eq_of_lt h8jn]

private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hc => Rat.not_lt.mpr (Rat.le_trans h2 hc) h1

private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hc => Rat.not_lt.mpr (Rat.le_trans hc h1) h2

private theorem r_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := (Rat.add_le_add_right (c := b)).mpr ha
  rw [Rat.zero_add] at h
  exact Rat.le_trans hb h

private theorem f64IsFinite_of_expMask_bne {w : BitVec 64}
    (h : ((w &&& 0x7FF0000000000000#64) != 0x7FF0000000000000#64) = true) :
    f64IsFinite w = true :=
  (f64IsFinite_iff_expMask w).mpr (bne_iff_ne.mp h)

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_iv_max_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val f64} {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    {h1 h2 h3 h4 h5}
    (hk : ∀ (J : Cont [f64]) (v : Val f64), wp Γ Q X (k (J, ()) (v, ())) m) :
    wp Γ Q X (.group (sig := [[f64]]) (fun Js => .cons (k Js) .nil) fun Js =>
      .let_ ⟨.bitcast f64 i64 h1, (a, ())⟩ fun p0 =>
      .let_ ⟨.and i64, (.var p0.1, .imm 0x7FFFFFFFFFFFFFFF, ())⟩ fun p1 =>
      .let_ ⟨.cmp .ugt i64 .bool h2, (.var p1.1, .imm 0x7FF0000000000000, ())⟩ fun p2 =>
      .jnz (.var p2.1)
        (.let_ ⟨.bitcast i64 f64 h3, (.imm 0x7FF8000000000000, ())⟩ fun pn =>
          .jump Js.1 (.var pn.1, ()))
        (.let_ ⟨.bitcast f64 i64 h1, (b, ())⟩ fun q0 =>
         .let_ ⟨.and i64, (.var q0.1, .imm 0x7FFFFFFFFFFFFFFF, ())⟩ fun q1 =>
         .let_ ⟨.cmp .ugt i64 .bool h4, (.var q1.1, .imm 0x7FF0000000000000, ())⟩ fun q2 =>
         .jnz (.var q2.1)
           (.let_ ⟨.bitcast i64 f64 h3, (.imm 0x7FF8000000000000, ())⟩ fun pn =>
             .jump Js.1 (.var pn.1, ()))
           (.group (sig := [[f64]]) (fun _ => .cons (fun p => .jump Js.1 (.var p.1, ())) .nil)
             fun J2 =>
             .let_ ⟨.fcmp .gt f64 .bool h5, (a, b, ())⟩ fun cg =>
             .jnz (.var cg.1) (.jump J2.1 (a, ())) (.jump J2.1 (b, ()))))) m := by
  refine wp_join_same_uncond (ts := [f64]) (fun J ⟨v, ⟨⟩⟩ => hk J v) (fun J hJ => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ _) (fun _ => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ _) (fun _ => ?_)
  fsteps_straight
  refine wp_join_same_uncond (ts := [f64]) (fun _ _ => by fsteps_straight; exact hJ _)
    (fun J2 hJ2 => by
      fsteps_straight
      exact wp_jnz_split (fun _ => by fsteps_straight; exact hJ2 _)
        (fun _ => by fsteps_straight; exact hJ2 _))

/-! ## 1. Pure Bound-Decoding & `ScreenFlagCertRel` Helpers -/

/-- Per-coordinate `ScreenFlagCert` property at a single coordinate `j` and code `c`. -/
@[expose] public def ScreenFlagCertAt (P : UnifiedProb) (θ : RVec P.n) (rad : Rat)
    (c : BitVec 8) (j : Fin P.p) : Prop :=
  (c = 1#8 → (P.lo j = some 0 ∧ P.hi j = some 0) ∨
    (loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
      0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
      tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧ cn * rad ≤ delta ∧
      vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
      (vhi < P.lamPos j ∨ ∃ h, P.hi j = some h ∧ h ≤ 0) ∧
      (-P.lamNeg j < vlo ∨ ∃ l, P.lo j = some l ∧ 0 ≤ l))) ∧
  (c = 2#8 → ∃ lj : Rat, P.lo j = some lj ∧ (P.hi j = some lj ∨
    ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
      0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
      tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧ cn * rad ≤ delta ∧
      vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
      vhi < (if 0 ≤ lj then P.lamPos j else -P.lamNeg j) + P.rho j * lj)) ∧
  (c = 3#8 → ∃ hj : Rat, P.hi j = some hj ∧ (P.lo j = some hj ∨
    ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
      0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
      tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧ cn * rad ≤ delta ∧
      vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
      (if hj ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * hj < vlo))

/-- Relational screening certificate: every coordinate either kept its initial flag or acquired a
verified `ScreenFlagCertAt` certificate (valid for arbitrary `Option Rat` boxes). -/
@[expose] public def ScreenFlagCertRel (P : UnifiedProb) (θ : RVec P.n) (rad : Rat)
    (scrBs0 scrBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin P.p, scrBs.getD j.val 0#8 = scrBs0.getD j.val 0#8 ∨
    ScreenFlagCertAt P θ rad (scrBs.getD j.val 0#8) j

/-- Upgraded `bwen_cert_screen` contract delivering `ScreenFlagCert` under arbitrary `Option Rat`
box bounds and `ColNormHiOk`. -/
@[expose] public def bwenCertScreenFlagCertSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs colNormWs : List (BitVec 64)) (scrBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ thetaWs.length = P.n ∧ colNormWs.length = P.p ∧ scrBs.length = P.p ∧
      ∀ (cnt : BitVec 64) (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct) (m' : Mem 64),
        scrBs'.length = P.p → out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi →
        out'.gap_hi = out0.gap_hi → out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
        out'.errCode = out0.errCode → out'.screenedCount = cnt →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
          array (t := i8) screenPtr scrBs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        ((∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) →
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) →
          f64IsFinite out0.rad_hi = true → 0 ≤ f64ValRat out0.rad_hi →
          (∀ j : Fin P.p, f64IsFinite (colNormWs.getD j.val 0#64) = true →
            0 ≤ f64ValRat (colNormWs.getD j.val 0#64) ∧
            finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤
              ratSq (f64ValRat (colNormWs.getD j.val 0#64))) →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          ScreenFlagCert P θ (f64ValRat out0.rad_hi) scrBs →
          ScreenFlagCert P θ (f64ValRat out0.rad_hi) scrBs') → Q (cnt, ()) m'

private theorem decodeLoBound_eq_some_of_fin {w : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound w = some lo) (hf : f64IsFinite w = true) : lo = some (f64ValRat w) := by
  unfold decodeLoBound at h; simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact h.symm

private theorem decodeHiBound_eq_some_of_fin {w : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound w = some hi) (hf : f64IsFinite w = true) : hi = some (f64ValRat w) := by
  unfold decodeHiBound at h; simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact h.symm

private theorem decodeLoBound_cases {w : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound w = some lo) :
    (f64IsFinite w = true ∧ lo = some (f64ValRat w)) ∨ (w = ivNInfBits ∧ lo = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hni : (w == 0xFFF0000000000000#64) = true
    · simp only [hni, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp hni, h.symm⟩
    · simp only [Bool.eq_false_iff.mpr hni, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeHiBound_cases {w : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound w = some hi) :
    (f64IsFinite w = true ∧ hi = some (f64ValRat w)) ∨ (w = ivPInfBits ∧ hi = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpi : (w == 0x7FF0000000000000#64) = true
    · simp only [hpi, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp hpi, h.symm⟩
    · simp only [Bool.eq_false_iff.mpr hpi, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem f64IsFinite_pinf_false : f64IsFinite 0x7FF0000000000000#64 = false := by decide
private theorem f64IsFinite_ninf_false : f64IsFinite 0xFFF0000000000000#64 = false := by decide

private theorem fcmpLeaf_eq_ninf_left_false {hj : BitVec 64} (hhF : f64IsFinite hj = true) :
    fcmpLeaf .eq .d ivNInfBits hj = false := by
  have hu : (unpackFloat .d hj).isFinite = true := (f64IsFinite_iff_isFinite hj).symm.trans hhF
  unfold fcmpLeaf
  have hni : unpackFloat .d ivNInfBits = .infinity .negative := rfl
  rw [hni]
  cases h : unpackFloat .d hj with
  | notANumber | infinity _ => rw [h] at hu; cases hu
  | zero _ | finite _ _ _ _ => rfl

private theorem decodeLoHi_eq_of_fcmp_eq {lj hj : BitVec 64} {lo hi : Option Rat}
    (hlo : decodeLoBound lj = some lo) (hhi : decodeHiBound hj = some hi)
    (heq : fcmpLeaf .eq .d lj hj = true) :
    f64IsFinite lj = true ∧ f64IsFinite hj = true ∧
    lo = some (f64ValRat lj) ∧ hi = some (f64ValRat lj) := by
  rcases decodeLoBound_cases hlo with ⟨hlF, rfl⟩ | ⟨rfl, rfl⟩
  · rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hlF, hhF, rfl, congrArg some ((fcmpLeaf_eq_rat_eq hlF hhF).mp heq).symm⟩
    · exfalso; have hinf := (fcmpLeaf_eq_pinf_iff lj).mp heq
      rw [hinf, f64IsFinite_pinf_false] at hlF; cases hlF
  · rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; rw [fcmpLeaf_eq_ninf_left_false hhF] at heq; cases heq
    · exfalso
      exact Bool.false_ne_true
        ((show fcmpLeaf .eq .d ivNInfBits ivPInfBits = false by decide).symm.trans heq)

private theorem loSat_zero_of_le_zero {lj : BitVec 64} {lo : Option Rat}
    (hlo : decodeLoBound lj = some lo) (hle : fcmpLeaf .le .d lj 0#64 = true) : loSat lo 0 := by
  rcases decodeLoBound_cases hlo with ⟨hlF, rfl⟩ | ⟨_, rfl⟩
  · exact (fcmpLeaf_le_zero_iff hlF).mp hle
  · trivial

private theorem hiSat_zero_of_ge_zero {hj : BitVec 64} {hi : Option Rat}
    (hhi : decodeHiBound hj = some hi) (hge : fcmpLeaf .le .d 0#64 hj = true) : hiSat hi 0 := by
  rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨_, rfl⟩
  · have hle := (fcmpLeaf_eq_rat_le f64IsFinite_zero hhF).mp hge; rwa [f64ValRat_zero] at hle
  · trivial

private theorem lo_ge_zero_of_fcmp_ge {lj : BitVec 64} {lo : Option Rat}
    (hlo : decodeLoBound lj = some lo) (hge : fcmpLeaf .ge .d lj 0#64 = true) :
    ∃ l : Rat, lo = some l ∧ 0 ≤ l := by
  rcases decodeLoBound_cases hlo with ⟨hlF, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨f64ValRat lj, rfl, (fcmpLeaf_ge_zero_iff hlF).mp hge⟩
  · exfalso
    exact Bool.false_ne_true
      ((show fcmpLeaf .ge .d ivNInfBits 0#64 = false by decide).symm.trans hge)

private theorem hi_le_zero_of_fcmp_le {hj : BitVec 64} {hi : Option Rat}
    (hhi : decodeHiBound hj = some hi) (hle : fcmpLeaf .le .d hj 0#64 = true) :
    ∃ h : Rat, hi = some h ∧ h ≤ 0 := by
  rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨f64ValRat hj, rfl, (fcmpLeaf_le_zero_iff hhF).mp hle⟩
  · exfalso
    exact Bool.false_ne_true
      ((show fcmpLeaf .le .d ivPInfBits 0#64 = false by decide).symm.trans hle)

private theorem not_tier1_of_non_bwen {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hkd : (P.ng = 0 → kd = 0#32) ∧ (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
    (hgw : f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
    (hkdNe : kd ≠ 0#32) (hgwNe : fcmpLeaf .eq .d gw 0#64 = false) :
    ¬(∀ g' : Fin P.effNg, P.gKind g' = .bwen ∨ P.gWeight g' = 0) := by
  intro hbwen
  have hPpos : P.ng > 0 := by
    by_cases h0 : P.ng = 0
    · exact absurd (hkd.1 h0) hkdNe
    · exact Nat.pos_of_ne_zero h0
  have hdec := hkd.2 hPpos
  have hkdNat : kd.toNat ≠ 0 := fun h => hkdNe (BitVec.eq_of_toNat_eq h)
  rcases hbwen gF with hk | hw
  · rw [hk] at hdec; unfold decodeBlockKind at hdec
    match h : kd.toNat with
    | 0 => exact hkdNat h
    | 1 | 2 | _ + 3 => rw [h] at hdec; cases hdec
  · have heq := (fcmpLeaf_eq_zero_iff hgw.1).mpr (hgw.2.trans hw); rw [heq] at hgwNe; cases hgwNe

/-! ## 2. Spatial Invariants, `ScreenFlat`, `O(1)` Load/Store, & Call Wrappers -/

private abbrev ScreenMem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (colNormPtr : BitVec 64)
    (colNormWs : List (BitVec 64)) (screenPtr : BitVec 64) (scrBs : List (BitVec 8))
    (outPtr : BitVec 64) (out : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
    array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out ⋆ R

private def ScreenFlat (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (colNormPtr : BitVec 64)
    (colNormWs : List (BitVec 64)) (screenPtr : BitVec 64) (scrBs : List (BitVec 8))
    (outPtr : BitVec 64) (out : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi,
    out.tmp_lo, out.tmp_hi, out.certified, out.screenedCount, out.errCode] ⋆
  array (t := i8) screenPtr scrBs ⋆
  array64 colNormPtr colNormWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 thetaPtr thetaWs ⋆ R)

private theorem sep_screenFlat_eq {P0 X Y LP LN RH LO HI G TH CN SC O R : Mem 64 → Prop} :
    ((P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ TH ⋆ CN ⋆ SC ⋆ O ⋆ R) =
      (P0 ⋆ O ⋆ SC ⋆ CN ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G ⋆ (X ⋆ Y ⋆ TH ⋆ R)) := by
  let XY := X ⋆ Y
  let L6 := LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G
  have h1 : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) = (P0 ⋆ XY ⋆ L6) := by
    simp only [XY, L6, sep_assoc]
  have h2 : (P0 ⋆ O ⋆ SC ⋆ CN ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) = (P0 ⋆ O ⋆ SC ⋆ CN ⋆ L6) := by
    simp only [L6, sep_assoc]
  rw [h1, h2]
  rw [sep_assoc P0 XY L6, sep_comm XY L6, ← sep_assoc P0 L6 XY,
    sep_assoc (P0 ⋆ L6) XY TH, sep_assoc (P0 ⋆ L6) (XY ⋆ TH) CN, sep_comm (XY ⋆ TH) CN,
    ← sep_assoc (P0 ⋆ L6) CN (XY ⋆ TH),
    sep_assoc (P0 ⋆ L6 ⋆ CN) (XY ⋆ TH) SC, sep_comm (XY ⋆ TH) SC,
    ← sep_assoc (P0 ⋆ L6 ⋆ CN) SC (XY ⋆ TH),
    sep_assoc (P0 ⋆ L6 ⋆ CN ⋆ SC) (XY ⋆ TH) O, sep_comm (XY ⋆ TH) O,
    ← sep_assoc (P0 ⋆ L6 ⋆ CN ⋆ SC) O (XY ⋆ TH),
    sep_assoc (P0 ⋆ L6 ⋆ CN ⋆ SC ⋆ O) (XY ⋆ TH) R]
  have hTail : ((XY ⋆ TH) ⋆ R) = (X ⋆ Y ⋆ TH ⋆ R) := by simp only [XY, sep_assoc]
  rw [hTail]
  apply congrArg (· ⋆ (X ⋆ Y ⋆ TH ⋆ R))
  rw [sep_assoc P0 L6 CN, sep_comm L6 CN, ← sep_assoc P0 CN L6,
    sep_assoc (P0 ⋆ CN) L6 SC, sep_comm L6 SC, ← sep_assoc (P0 ⋆ CN) SC L6,
    sep_assoc (P0 ⋆ CN ⋆ SC) L6 O, sep_comm L6 O, ← sep_assoc (P0 ⋆ CN ⋆ SC) O L6]
  apply congrArg (· ⋆ L6)
  rw [sep_assoc P0 CN SC, sep_comm CN SC,
    sep_assoc P0 (SC ⋆ CN) O, sep_comm (SC ⋆ CN) O, ← sep_assoc P0 O (SC ⋆ CN),
    ← sep_assoc (P0 ⋆ O) SC CN]

private theorem screenFlat_eq_mem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (colNormPtr : BitVec 64)
    (colNormWs : List (BitVec 64)) (screenPtr : BitVec 64) (scrBs : List (BitVec 8))
    (outPtr : BitVec 64) (out : BwenCertOutStruct) (R : Mem 64 → Prop) :
    ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R =
    ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R :=
  by
  unfold ScreenMem ScreenFlat ProbMem BwenProbMem BwenProbStruct.toWords
    BwenCertOutMem BwenCertOutStruct.toWords
  exact sep_screenFlat_eq

private theorem sep_pull_l1 {A B T : Mem 64 → Prop} : (A ⋆ B ⋆ T) = (B ⋆ (A ⋆ T)) := by
  rw [sep_comm A B, sep_assoc]

private theorem sep_pull_l2 {A B C T : Mem 64 → Prop} : (A ⋆ B ⋆ C ⋆ T) = (B ⋆ (A ⋆ C ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) T]

private theorem sep_pull_l3 {A B C D T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ T) = (B ⋆ (A ⋆ C ⋆ D ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D, sep_assoc B (A ⋆ C ⋆ D) T]

private theorem sep_pull_l4 {A B C D E T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ T) = (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D, sep_assoc B (A ⋆ C ⋆ D) E,
    sep_assoc B (A ⋆ C ⋆ D ⋆ E) T]

private theorem sep_pull_l5 {A B C1 C2 C3 C4 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ T) = (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ T)) := by
  rw [sep_comm A B, sep_assoc B A C1, sep_assoc B (A ⋆ C1) C2, sep_assoc B (A ⋆ C1 ⋆ C2) C3,
    sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3) C4, sep_assoc B (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4) T]

private theorem sep_pull_l6 {A B C1 C2 C3 C4 C5 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ T) = (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5) = (A ⋆ B ⋆ S) := by simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5) = (A ⋆ S) := by simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem sep_pull_l7 {A B C1 C2 C3 C4 C5 C6 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6) = (A ⋆ B ⋆ S) := by simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6) = (A ⋆ S) := by simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem sep_pull_l8 {A B C1 C2 C3 C4 C5 C6 C7 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7) = (A ⋆ B ⋆ S) := by simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7) = (A ⋆ S) := by simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem sep_pull_l9 {A B C1 C2 C3 C4 C5 C6 C7 C8 T : Mem 64 → Prop} :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ T) =
      (B ⋆ (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8 ⋆ T)) := by
  let S := C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8
  have h1 : (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8) = (A ⋆ B ⋆ S) := by
    simp only [S, sep_assoc]
  have h2 : (A ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7 ⋆ C8) = (A ⋆ S) := by simp only [S, sep_assoc]
  rw [h1, h2, sep_comm A B, sep_assoc B A S, sep_assoc B (A ⋆ S) T]

private theorem wp_sf_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo,
      ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold ScreenFlat at hm; simp only [sep_assoc] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) hm, hk⟩

private theorem wp_sf_ld_prob0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = probPtr) (hk : wp Γ Q X (k ps.n) m) : wp Γ Q X (.load i64 a k) m :=
  wp_sf_ld_prob 0 ps.n hm (by rw [ha]; simp) (by decide) rfl hk

private theorem wp_sf_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : ([out.D_lo, out.P_hi, out.gap_hi, out.rad_hi, out.tmp_lo, out.tmp_hi,
      out.certified, out.screenedCount, out.errCode] :
        List (BitVec 64))[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) (sep_pull_l9 ▸ hm), hk⟩

private theorem wp_sf_st_out_cnt {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = outPtr + 56#64)
    (hk : ∀ m', ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs
      outPtr { out with screenedCount := v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold ScreenFlat at hm
  have hs := store_array64 (i := 7) v.val (list_lt 9 rfl (by decide)) (sep_pull_l9 ▸ hm)
  exact ⟨ha ▸ hs.1, hk _ (by unfold ScreenFlat; exact sep_pull_l9.symm ▸ (ha ▸ hs.2))⟩

private theorem wp_sf_ld_scr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = screenPtr + j) (hj : j.toNat < scrBs.length)
    (hk : wp Γ Q X (k (scrBs[j.toNat]'hj)) m) : wp Γ Q X (.load i8 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨scrBs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx1 screenPtr j)) ▸
      loadVal_array (t := i8) (by decide) hj (sep_pull_l8 ▸ hm), hk⟩

private theorem wp_sf_st_scr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = screenPtr + j) (hj : j.toNat < scrBs.length)
    (hk : ∀ m', ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr
      (scrBs.set j.toNat v.val) outPtr out R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  unfold ScreenFlat at hm
  have haddr := ha.trans (bv64_addr_idx1 screenPtr j)
  have hs := store_array (t := i8) v.val (by decide) hj (sep_pull_l8 ▸ hm)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold ScreenFlat; exact sep_pull_l8.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_sf_ld_cn {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = colNormPtr + j * 8#64) (hj : j.toNat < colNormWs.length)
    (hk : wp Γ Q X (k (colNormWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨colNormWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 colNormPtr j)) ▸ loadVal_array64 hj (sep_pull_l7 ▸ hm), hk⟩

private theorem wp_sf_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamPos j)) ▸ loadVal_array64 hj (sep_pull_l6 ▸ hm), hk⟩

private theorem wp_sf_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamNeg j)) ▸ loadVal_array64 hj (sep_pull_l5 ▸ hm), hk⟩

private theorem wp_sf_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pRho j)) ▸ loadVal_array64 hj (sep_pull_l4 ▸ hm), hk⟩

private theorem wp_sf_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLo j)) ▸ loadVal_array64 hj (sep_pull_l3 ▸ hm), hk⟩

private theorem wp_sf_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  exact ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pHi j)) ▸ loadVal_array64 hj (sep_pull_l2 ▸ hm), hk⟩

private theorem wp_sf_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (idx : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hne : ps.nGroups ≠ 0#64)
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pGroupPtr + idx * 4#64) (hi : idx.toNat < pb.gPtrWs.length)
    (hk : wp Γ Q X (k (pb.gPtrWs[idx.toNat]'hi)) m) : wp Γ Q X (.load i32 a k) m := by
  unfold ScreenFlat at hm
  have h1 := sep_pull_l1 ▸ hm
  simp only [hne, ↓reduceIte, sep_assoc] at h1
  exact ⟨pb.gPtrWs[idx.toNat]'hi,
    (ha.trans (bv64_addr_idx4 ps.pGroupPtr idx)) ▸ loadVal_array (t := i32) (by decide) hi h1, hk⟩

private theorem wp_sf_ld_gKind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hne : ps.nGroups ≠ 0#64)
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pGroupKind + g * 4#64) (hg : g.toNat < pb.gKindWs.length)
    (hk : wp Γ Q X (k (pb.gKindWs[g.toNat]'hg)) m) : wp Γ Q X (.load i32 a k) m := by
  unfold ScreenFlat at hm
  have h1 := sep_pull_l1 ▸ hm
  simp only [hne, ↓reduceIte] at h1
  rw [sep_comm (array (t := i32) ps.pGroupPtr _), sep_assoc, sep_assoc] at h1
  exact ⟨pb.gKindWs[g.toNat]'hg,
    (ha.trans (bv64_addr_idx4 ps.pGroupKind g)) ▸ loadVal_array (t := i32) (by decide) hg h1, hk⟩

private theorem wp_sf_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs colNormWs : List (BitVec 64)}
    {scrBs : List (BitVec 8)} {out : BwenCertOutStruct} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hne : ps.nGroups ≠ 0#64)
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr
      out R m)
    (ha : a.val = ps.pGroupW + g * 8#64) (hg : g.toNat < pb.gWws.length)
    (hk : wp Γ Q X (k (pb.gWws[g.toNat]'hg)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold ScreenFlat at hm
  have h1 := sep_pull_l1 ▸ hm
  simp only [hne, ↓reduceIte] at h1
  rw [sep_comm (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs)
    (array64 ps.pGroupW pb.gWws), sep_assoc] at h1
  exact ⟨pb.gWws[g.toNat]'hg,
    (ha.trans (bv64_addr_idx8 ps.pGroupW g)) ▸ loadVal_array64 hg h1, hk⟩

private def OutPreserved (out0 out : BwenCertOutStruct) : Prop :=
  out.D_lo = out0.D_lo ∧ out.P_hi = out0.P_hi ∧ out.gap_hi = out0.gap_hi ∧
  out.rad_hi = out0.rad_hi ∧ out.certified = out0.certified ∧ out.errCode = out0.errCode

private def ScreenCertCtx (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) : Prop :=
  (∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) ∧
  (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
  f64IsFinite radHi = true ∧ 0 ≤ f64ValRat radHi ∧
  (∀ j : Fin P.p, f64IsFinite (colNormWs.getD j.val 0#64) = true →
    0 ≤ f64ValRat (colNormWs.getD j.val 0#64) ∧
    finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq (f64ValRat (colNormWs.getD j.val 0#64)))

private def ScreenInv (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs0 scrBs : List (BitVec 8)) : Prop :=
  scrBs.length = P.p ∧ (ScreenCertCtx P thetaWs colNormWs radHi →
    ScreenFlagCertRel P (fun i => f64ValRat (thetaWs.getD i.val 0#64))
      (f64ValRat radHi) scrBs0 scrBs)

private def ScreenState (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64)) (screenPtr : BitVec 64)
    (scrBs0 : List (BitVec 8)) (outPtr : BitVec 64) (out0 : BwenCertOutStruct)
    (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (scrBs : List (BitVec 8)) (out : BwenCertOutStruct),
    ScreenInv P thetaWs colNormWs out0.rad_hi scrBs0 scrBs ∧ OutPreserved out0 out ∧
    ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R ml

private def MemSafeState (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64)) (screenPtr outPtr : BitVec 64)
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (scrBs : List (BitVec 8)) (out : BwenCertOutStruct),
    scrBs.length = P.p ∧ OutPreserved out0 out ∧
    ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R ml

private theorem screenInv_refl (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs : List (BitVec 8)) (hL : scrBs.length = P.p) :
    ScreenInv P thetaWs colNormWs radHi scrBs scrBs := ⟨hL, fun _ _ => Or.inl rfl⟩

private theorem screenInv_set {P : UnifiedProb} {thetaWs colNormWs : List (BitVec 64)}
    {radHi : BitVec 64} {scrBs0 scrBs : List (BitVec 8)}
    (hInv : ScreenInv P thetaWs colNormWs radHi scrBs0 scrBs) (j : Fin P.p) (code : BitVec 8)
    (hcode : ScreenCertCtx P thetaWs colNormWs radHi →
      ScreenFlagCertAt P (fun i => f64ValRat (thetaWs.getD i.val 0#64)) (f64ValRat radHi) code j) :
    ScreenInv P thetaWs colNormWs radHi scrBs0 (scrBs.set j.val code) := by
  refine ⟨by rw [List.length_set]; exact hInv.1, fun hctx k => ?_⟩
  by_cases hkj : k.val = j.val
  · have hkeq : k = j := Fin.ext hkj; subst hkeq
    rw [getD_set_self scrBs k.val code 0#8 (by rw [hInv.1]; exact k.isLt)]
    exact Or.inr (hcode hctx)
  · rw [getD_set_ne scrBs j.val k.val code 0#8 hkj]; exact hInv.2 hctx k

private theorem screenState_of_memSafe_not_tier1 {probPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs0 : List (BitVec 8)}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {ml : Mem 64}
    (hNot : ¬(∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0))
    (hms : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml) :
    ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml := by
  obtain ⟨scrBs, out, hL, hOut, hm⟩ := hms
  exact ⟨scrBs, out, ⟨hL, fun hctx => absurd hctx.1 hNot⟩, hOut, hm⟩

private theorem memSafeState_of_screenState {probPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs0 : List (BitVec 8)}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {ml : Mem 64}
    (hs : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml) :
    MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml := by
  obtain ⟨scrBs, out, hInv, hOut, hm⟩ := hs
  exact ⟨scrBs, out, hInv.1, hOut, hm⟩

private theorem bwenCertOutMem_tmp_split (outPtr : BitVec 64) (out : BwenCertOutStruct) :
    BwenCertOutMem outPtr out =
      (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  have h1 := array64_split_at outPtr
    [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi, out.tmp_lo, out.tmp_hi,
     out.certified, out.screenedCount, out.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [out.tmp_lo, out.tmp_hi, out.certified, out.screenedCount, out.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [out.tmp_lo, out.tmp_hi, out.certified, out.screenedCount, out.errCode]) = _
  rw [h2]
  change (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
    (array64 (outPtr + 32#64) [out.tmp_lo, out.tmp_hi] ⋆
     array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [out.tmp_lo, out.tmp_hi] =
      (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair, ← sep_assoc, sep_comm (array64 outPtr _) (cell64 _ out.tmp_lo ⋆ _), sep_assoc]

private theorem probMem_has_col {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedProb ps pb P) (j : BitVec 64) (hj : j.toNat < P.p)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn := hVal.1; have hxL := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit := col_fit_le hxL hj
  rw [col_addr_eq' hPn P.hn.2 P.hp.2 hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit,
    sep_comm (BwenProbMem probPtr ps)] at hm
  simp only [sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem sep_screen_split_tmp {PM TH CN SC C1 C2 OR R : Mem 64 → Prop} :
    (PM ⋆ TH ⋆ CN ⋆ SC ⋆ (C1 ⋆ C2 ⋆ OR) ⋆ R) =
      (C1 ⋆ C2 ⋆ (PM ⋆ TH ⋆ CN ⋆ SC ⋆ OR ⋆ R)) := by
  let Q := PM ⋆ TH ⋆ CN ⋆ SC
  change (Q ⋆ (C1 ⋆ C2 ⋆ OR) ⋆ R) = (C1 ⋆ C2 ⋆ (Q ⋆ OR ⋆ R))
  rw [← sep_assoc Q (C1 ⋆ C2) OR, sep_comm Q (C1 ⋆ C2), sep_assoc (C1 ⋆ C2) Q OR,
    sep_assoc (C1 ⋆ C2) (Q ⋆ OR) R]

private theorem wp_call_iv_dot_col {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs : List (BitVec 8)}
    {outPtr : BitVec 64} {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {j : BitVec 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {K : Tup Val [.bool] → Expr Val Cont rs}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n) (hj : j.toNat < P.p)
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m)
    (hvs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hcont : ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
      ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs outPtr { out with tmp_lo := lo', tmp_hi := hi' } R m' →
      (ok = true →
        f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64ValRat lo' ≤ P.xtVec θ ⟨j.toNat, hj⟩ ∧ P.xtVec θ ⟨j.toNat, hj⟩ ≤ f64ValRat hi') →
      wp Γ Q X (K (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args K) m := by
  have hmM : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m := (screenFlat_eq_mem ..).symm ▸ hm
  let colWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
  let Rrest : Mem 64 → Prop :=
    ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
      array (t := i8) screenPtr scrBs ⋆
      (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
       array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R
  have hmSplit : (cell64 (outPtr + 32#64) out.tmp_lo ⋆
      cell64 (outPtr + 40#64) out.tmp_hi ⋆ Rrest) m := by
    unfold ScreenMem at hmM; rw [bwenCertOutMem_tmp_split] at hmM
    exact sep_screen_split_tmp ▸ hmM
  have hPn := hVal.1; have hxL := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit := col_fit_le hxL hj
  have hdropGe : P.n ≤ pb.xWs.length - j.toNat * P.n := Nat.le_sub_of_add_le' hfit
  have hcolLen : colWs.length = ps.n.toNat := by
    dsimp only [colWs]; rw [List.length_take, List.length_drop, Nat.min_eq_left hdropGe, hPn]
  refine head_wp_call hvs
    (hDot _ m _ X ⟨colWs, thetaWs, out.tmp_lo, out.tmp_hi, Rrest, hmSplit, ?_,
      hcolLen, hthetaL.trans hPn.symm, hPn ▸ Nat.lt_of_le_of_lt P.hn.2 (by decide),
      fun ok lo' hi' m' hm' hok => ?_⟩)
  · intro mR hmR
    dsimp only [Rrest] at hmR
    have hP : (ProbMem probPtr ps pb ⋆
        (array64 thetaPtr thetaWs ⋆
          (array64 colNormPtr colNormWs ⋆
            (array (t := i8) screenPtr scrBs ⋆
              (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
                (array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode] ⋆
                 R)))))) mR := by
      simp only [sep_assoc] at hmR; exact hmR
    exact ⟨probMem_has_col hVal j hj hP, ⟨_, sep_pull_l4 ▸ hmR⟩⟩
  · have hmBackM : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs outPtr { out with tmp_lo := lo', tmp_hi := hi' } R m' := by
      unfold ScreenMem; rw [bwenCertOutMem_tmp_split]
      exact sep_screen_split_tmp.symm ▸ hm'
    refine hcont ok lo' hi' m' ((screenFlat_eq_mem ..) ▸ hmBackM) fun hokT => ?_
    obtain ⟨hloF, hhiF, _, hloLe, hhiGe⟩ := hok hokT
    refine ⟨hloF, hhiF, ?_⟩
    have hdotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (colWs.getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
        P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ := by
      have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold UnifiedProb.xtVec UnifiedProb.col dot
      have hfin : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat),
          (∀ (k : Nat) (hk1 : k < m1) (hk2 : k < m2), f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩) →
          finSum f1 = finSum f2 := by
        intro m1 m2 heq; subst heq; intro f1 f2 hf
        exact finSum_congr fun k => hf k.val k.isLt k.isLt
      refine hfin ps.n.toNat P.n hPn _ _ fun k hk1 hk2 => ?_
      have hget : colWs.getD k 0#64 = pb.xWs.getD (j.toNat * P.n + k) 0#64 := by
        dsimp only [colWs]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk2, ↓reduceIte,
          List.getElem?_drop]
      dsimp only
      rw [hget, (hX ⟨k, hk2⟩ ⟨j.toNat, hj⟩).2]
    rw [hdotEq] at hloLe hhiGe
    exact ⟨hloLe, hhiGe⟩

private theorem wp_call_group_is_pure {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs : List (BitVec 8)}
    {outPtr : BitVec 64} {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {g0 g1 : BitVec 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {K : Tup Val [.bool] → Expr Val Cont rs}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hm : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m)
    (hvs : vals args = (probPtr, g0, g1, ()))
    (hcont : ∀ ok : Bool, wp Γ Q X (K (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args K) m := by
  have hmM : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m := (screenFlat_eq_mem ..).symm ▸ hm
  refine head_wp_call hvs (hPure _ m _ X ⟨ps, pb, P, _,
    by unfold ScreenMem at hmM; simp only [sep_assoc] at hmM; exact hmM,
    hVal, hg01, hg1p, fun ok _ => hcont ok⟩)

/-! ## 3. Opaque-`k` Structural Slices (`c0_subexpr_slice!`) -/

private c0_subexpr_slice! screenOuterSlice from bwen_cert_screen_body at []
  cut [kDisp at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
    to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
    to_group, entry]]

private c0_subexpr_slice! dispatchSlice from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry]
  cut [kBwen at [body 0],
       kSgl at [entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
       kEl at [entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
         to_group, entry, to_jnz, jnzT]]

private c0_subexpr_slice! bwenBranchSlice from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, body 0]
  cut [kR3 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzF, to_group, entry,
         to_call "iv_dot_f64", callSkip, to_jnz, jnzT,
         to_call "f64_add_hi", callSkip, to_group, entry,
         to_jnz, jnzT, to_jnz, jnzT, to_group, body 0],
       kR12 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzF, to_group, entry,
         to_call "iv_dot_f64", callSkip, to_jnz, jnzT,
         to_call "f64_add_hi", callSkip, to_group, entry,
         to_jnz, jnzT, to_jnz, jnzT, to_group, entry]]

private c0_subexpr_slice! bwenBranchRule3Sub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, body 0,
   to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry,
   to_call "iv_dot_f64", callSkip, to_jnz, jnzT,
   to_call "f64_add_hi", callSkip, to_group, entry,
   to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]
  cut []

private c0_subexpr_slice! bwenBranchRules12Sub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, body 0,
   to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry,
   to_call "iv_dot_f64", callSkip, to_jnz, jnzT,
   to_call "f64_add_hi", callSkip, to_group, entry,
   to_jnz, jnzT, to_jnz, jnzT, to_group, entry]
  cut []

private c0_subexpr_slice! groupSglBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
  cut []

private c0_subexpr_slice! elitistBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT]
  cut []

/-! ## 4. Branch 3 (`ELITIST`): Memory-Safety & Termination (`elitist_branch_wp`) -/

private theorem elitist_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J : Cont []} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml)
    (hJ : ∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R m' → J () m') :
    wp Γ Q X
      (elitistBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 (J, ())) ml := by
  dsimp only [elitistBranchSub]
  have hpM := P.hp.2
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine wp_join_group
    (fun (_ : Tup Val [f64]) m1 => MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr
      colNormWs screenPtr outPtr out0 R m1)
    (fun _ ⟨mg, ⟨⟩⟩ m1 hSt1 => ?_) (fun Jo hJo => ?_)
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (j, ()) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr outPtr out0 R m2)
      (fun (j, ()) => g1.toNat - j.toNat)
      (fun Jb hJb => by fsteps_straight; exact hJb _ m1 ⟨Nat.le_refl _, hg01, hSt1⟩)
      (fun Jb (j, ()) m2 ⟨hj0, hj1, hSt2⟩ ihb => ?_)
    obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by
      fsteps_straight; exact hJ m2 ⟨scr2, out2, hscrL2, hOut2, hm2⟩)
    have hjLtG : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
    have hjLt : j.toNat < P.p := Nat.lt_of_lt_of_le hjLtG hg1p
    have hj1' := bv64_add1_lt_dim hjLt hpM
    fsteps_straight
    refine wp_join0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R)
      (fun _ m3 hSt3 => by
        fsteps_straight
        exact ihb (j + 1#64, ()) m3 (by dsimp only; rw [hj1']; exact nat_sub_succ_lt hjLtG)
          ⟨by rw [hj1']; exact Nat.le_trans hj0 (Nat.le_succ _), by rw [hj1']; exact hjLtG, hSt3⟩)
      (fun Jn hJn => ?_)
    have hKeep2 : Jn () m2 := hJn m2 ⟨scr2, out2, hscrL2, hOut2, hm2⟩
    fsteps_straight
    refine wp_sf_ld_scr j hm2 rfl (hscrL2.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
    fsteps_straight
    refine wp_sf_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_sf_ld_lo j hm2 rfl (hloL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
    fsteps_straight
    refine wp_sf_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_sf_ld_hi j hm2 rfl (hhiL.symm ▸ hjLt) ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
    fsteps_straight
    refine wp_join0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R)
      (fun _ m3 hSt3 => by fsteps_straight; exact hJn m3 hSt3) (fun Jd hJd => ?_)
    fsteps_straight
    refine wp_sf_ld_prob 3 ps.pX hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl fun ok lo' hi' m3 hm3 _ => ?_
    let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
    have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m3 := ⟨scr2, out3, hscrL2, hOut2, hm3⟩
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJd m3 hSt3)
    fsteps_straight
    refine wp_sf_ld_cn j hm3 rfl (hcnL.symm ▸ hjLt) ?_
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ X fun delta _ => ?_)
    fsteps_straight
    refine wp_sf_ld_out_f64 4 out3.tmp_lo hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ X fun vlo _ => ?_)
    fsteps_straight
    refine wp_sf_ld_out_f64 5 out3.tmp_hi hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ X fun vhi _ => ?_)
    fsteps_straight
    refine wp_join0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R)
      (fun _ m4 hSt4 => by fsteps_straight; exact hJd m4 hSt4) (fun Jf hJf => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJf m3 hSt3)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJf m3 hSt3)
    fsteps_straight
    refine wp_sf_ld_prob 5 ps.pLamPos hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_sf_ld_lp j hm3 rfl (hlpL.symm ▸ hjLt) ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ X fun ubP _ => ?_)
    fsteps_straight
    refine wp_sf_ld_prob 6 ps.pLamNeg hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_sf_ld_ln j hm3 rfl (hlnL.symm ▸ hjLt) ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ X fun ubN _ => ?_)
    fsteps_straight
    refine wp_join0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R)
      (fun _ m4 hSt4 => by fsteps_straight; exact hJf m4 hSt4) (fun Js hJs => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
    fsteps_straight
    refine wp_sf_st_scr j hm3 rfl (hscrL2.symm ▸ hjLt) fun m4 hm4 => ?_
    fsteps_straight
    exact hJs m4 ⟨scr2.set j.toNat 1#8, out3, by rw [List.length_set]; exact hscrL2, hOut2, hm4⟩
  · obtain ⟨scr0, outS, hscrL0, hOutS, hm0⟩ := hSt
    fsteps_straight
    refine wp_call_group_is_pure hPure hVal hg01 hg1p hm0 rfl fun okP => ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by
      fsteps_straight; exact hJo (0#64, ()) ml ⟨scr0, outS, hscrL0, hOutS, hm0⟩)
    fsteps_straight
    refine wp_loop_inv_mu (ts := [f64, i64])
      (fun (_mg, k, ()) m2 => g0.toNat ≤ k.toNat ∧ k.toNat ≤ g1.toNat ∧
        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr outPtr out0 R m2)
      (fun (_, k, ()) => g1.toNat - k.toNat)
      (fun Ja hJa => by
        fsteps_straight
        exact hJa (0#64, g0, ()) ml ⟨Nat.le_refl _, hg01, scr0, outS, hscrL0, hOutS, hm0⟩)
      (fun Ja (mgCur, k, ()) m2 ⟨hk0, hk1, hSt2⟩ iha => ?_)
    obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
    fsteps_straight
    refine wp_jnz_split (fun hkLtB => ?_) (fun _ => by
      fsteps_straight; exact hJo (mgCur, ()) m2 ⟨scr2, out2, hscrL2, hOut2, hm2⟩)
    have hkLtG : k.toNat < g1.toNat := decide_eq_true_iff.mp hkLtB
    have hkLt : k.toNat < P.p := Nat.lt_of_lt_of_le hkLtG hg1p
    have hk1' := bv64_add1_lt_dim hkLt hpM
    fsteps_straight
    refine wp_join_group
      (fun (_ : Tup Val [f64]) m3 => MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr
        colNormWs screenPtr outPtr out0 R m3)
      (fun _ ⟨mg', ⟨⟩⟩ m3 hSt3 => by
        fsteps_straight
        exact iha (mg', k + 1#64, ()) m3 (by dsimp only; rw [hk1']; exact nat_sub_succ_lt hkLtG)
          ⟨by rw [hk1']; exact Nat.le_trans hk0 (Nat.le_succ _), by rw [hk1']; exact hkLtG, hSt3⟩)
      (fun Jk hJk => ?_)
    fsteps_straight
    refine wp_sf_ld_prob 3 ps.pX hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_call_iv_dot_col hDot hVal hthetaL hkLt hm2 rfl fun ok lo' hi' m3 hm3 _ => ?_
    let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
    have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m3 := ⟨scr2, out3, hscrL2, hOut2, hm3⟩
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJk (mgCur, ()) m3 hSt3)
    fsteps_straight
    refine wp_sf_ld_cn k hm3 rfl (hcnL.symm ▸ hkLt) ?_
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ X fun delta _ => ?_)
    fsteps_straight
    refine wp_sf_ld_out_f64 4 out3.tmp_lo hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ X fun vlo _ => ?_)
    fsteps_straight
    refine wp_sf_ld_out_f64 5 out3.tmp_hi hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ X fun vhi _ => ?_)
    fsteps_straight
    refine wp_join_group
      (fun (_ : Tup Val [f64]) m4 => MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr
        colNormWs screenPtr outPtr out0 R m4)
      (fun _ ⟨mg', ⟨⟩⟩ m4 hSt4 => by fsteps_straight; exact hJk (mg', ()) m4 hSt4)
      (fun Jf hJf => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJf (mgCur, ()) m3 hSt3)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJf (mgCur, ()) m3 hSt3)
    fsteps_straight
    refine wp_sf_ld_prob 5 ps.pLamPos hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_sf_ld_lp k hm3 rfl (hlpL.symm ▸ hkLt) ?_
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ X fun lbP _ => ?_)
    fsteps_straight
    refine wp_sf_ld_prob 6 ps.pLamNeg hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_sf_ld_ln k hm3 rfl (hlnL.symm ▸ hkLt) ?_
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ X fun lbN _ => ?_)
    fsteps_straight
    refine wp_iv_max_any fun _ _ => ?_
    fsteps_straight
    refine wp_iv_max_any fun _ _ => ?_
    fsteps_straight
    refine wp_join_same_uncond (ts := [f64])
      (fun _ ⟨v, ⟨⟩⟩ => by fsteps_straight; exact hJf (v, ()) m3 hSt3)
      (fun Jm hJm => by
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJm _)
        fsteps_straight
        exact wp_jnz_split (fun _ => by fsteps_straight; exact hJm _)
          (fun _ => by fsteps_straight; exact hJm _))

/-! ## 5. Branch 2 (`GROUP_SGL`): Memory-Safety & Termination (`group_sgl_branch_wp`) -/

private theorem group_sgl_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J : Cont []} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml)
    (hJ : ∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R m' → J () m') :
    wp Γ Q X
      (groupSglBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 gw (J, ())) ml := by
  dsimp only [groupSglBranchSub]
  have hpM := P.hp.2
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine wp_loop_inv_mu (ts := [.bool, f64, i64])
    (fun (_az, _gsq, j, ()) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m2)
    (fun (_, _, j, ()) => g1.toNat - j.toNat)
    (fun J2a hJ2a => by
      fsteps_straight; exact hJ2a (true, 0#64, g0, ()) ml ⟨Nat.le_refl _, hg01, hSt⟩)
    (fun J2a (az, gsq, j, ()) m2 ⟨hj0, hj1, hSt2⟩ ih2a => ?_)
  obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
  · have hjLtG : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
    have hjLt : j.toNat < P.p := Nat.lt_of_lt_of_le hjLtG hg1p
    have hj1' := bv64_add1_lt_dim hjLt hpM
    fsteps_straight
    refine wp_join_same_uncond (ts := [.bool]) (fun _ ⟨az1, ⟨⟩⟩ => ?_) (fun Ja hJa => ?_)
    · fsteps_straight
      refine wp_sf_ld_scr j hm2 rfl (hscrL2.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_join_group
        (fun (_ : Tup Val [.bool, f64]) m3 => MemSafeState probPtr ps pb P thetaPtr thetaWs
          colNormPtr colNormWs screenPtr outPtr out0 R m3)
        (fun _ ⟨az', gsq', ⟨⟩⟩ m3 hSt3 => by
          fsteps_straight
          exact ih2a (az', gsq', j + 1#64, ()) m3
            (by dsimp only; rw [hj1']; exact nat_sub_succ_lt hjLtG)
            ⟨by rw [hj1']; exact Nat.le_trans hj0 (Nat.le_succ _), by rw [hj1']; exact hjLtG, hSt3⟩)
        (fun Jb hJb => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight
        refine wp_join_group
          (fun (_ : Tup Val [.bool, f64]) m3 => MemSafeState probPtr ps pb P thetaPtr thetaWs
            colNormPtr colNormWs screenPtr outPtr out0 R m3)
          (fun _ ⟨az', gsq', ⟨⟩⟩ m3 hSt3 => by fsteps_straight; exact hJb (az', gsq', ()) m3 hSt3)
          (fun Jd hJd => ?_)
        fsteps_straight
        refine wp_sf_ld_prob 3 ps.pX hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl fun ok lo' hi' m3 hm3 _ => ?_
        let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
        have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr outPtr out0 R m3 := ⟨scr2, out3, hscrL2, hOut2, hm3⟩
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by
          fsteps_straight; exact hJd (false, gsq, ()) m3 hSt3)
        fsteps_straight
        refine wp_sf_ld_cn j hm3 rfl (hcnL.symm ▸ hjLt) ?_
        fsteps_straight
        refine head_wp_call rfl (hMulHi _ _ _ X fun delta _ => ?_)
        fsteps_straight
        refine wp_sf_ld_out_f64 4 out3.tmp_lo hm3 rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_call rfl (hSubLo _ _ _ X fun vlo _ => ?_)
        fsteps_straight
        refine wp_sf_ld_out_f64 5 out3.tmp_hi hm3 rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_call rfl (hAddHi _ _ _ X fun vhi _ => ?_)
        fsteps_straight
        refine wp_sf_ld_prob 5 ps.pLamPos hm3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_sf_ld_lp j hm3 rfl (hlpL.symm ▸ hjLt) ?_
        fsteps_straight
        refine wp_sf_ld_prob 6 ps.pLamNeg hm3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_sf_ld_ln j hm3 rfl (hlnL.symm ▸ hjLt) ?_
        fsteps_straight
        refine wp_join_group
          (fun (_ : Tup Val [.bool, f64]) m4 => MemSafeState probPtr ps pb P thetaPtr thetaWs
            colNormPtr colNormWs screenPtr outPtr out0 R m4)
          (fun _ ⟨az', gsq', ⟨⟩⟩ m4 hSt4 => by fsteps_straight; exact hJd (az', gsq', ()) m4 hSt4)
          (fun Jf hJf => ?_)
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by
          fsteps_straight; exact hJf (false, gsq, ()) m3 hSt3)
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by
          fsteps_straight; exact hJf (false, gsq, ()) m3 hSt3)
        fsteps_straight
        refine wp_join0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr outPtr out0 R)
          (fun _ m4 hSt4 => by
            fsteps_straight
            refine head_wp_call rfl (hSubHi _ _ _ X fun sp _ => ?_)
            fsteps_straight
            refine head_wp_call rfl (hSubHi _ _ _ X fun sn _ => ?_)
            fsteps_straight
            refine wp_iv_max_any fun _ _ => ?_
            fsteps_straight
            refine wp_iv_max_any fun _ _ => ?_
            fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ X fun s2 _ => ?_)
            fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ X fun gsq' _ => ?_)
            fsteps_straight
            exact hJf (az1, gsq', ()) m4 hSt4)
          (fun Js hJs => ?_)
        fsteps_straight
        refine wp_sf_ld_prob 8 ps.pLo hm3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_sf_ld_lo j hm3 rfl (hloL.symm ▸ hjLt) ?_
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
        fsteps_straight
        refine wp_sf_ld_prob 9 ps.pHi hm3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_sf_ld_hi j hm3 rfl (hhiL.symm ▸ hjLt) ?_
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJs m3 hSt3)
        fsteps_straight
        refine wp_sf_st_scr j hm3 rfl (hscrL2.symm ▸ hjLt) fun m4 hm4 => ?_
        fsteps_straight
        exact hJs m4 ⟨scr2.set j.toNat 1#8, out3, by rw [List.length_set]; exact hscrL2, hOut2, hm4⟩
      · fsteps_straight
        refine wp_join_same_uncond (ts := [.bool])
          (fun _ ⟨az', ⟨⟩⟩ => by
            fsteps_straight; exact hJb (az', gsq, ()) m2 ⟨scr2, out2, hscrL2, hOut2, hm2⟩)
          (fun Je hJe => by
            fsteps_straight
            exact wp_jnz_split (fun _ => by fsteps_straight; exact hJe _)
              (fun _ => by fsteps_straight; exact hJe _))
    · fsteps_straight
      refine wp_sf_ld_prob 7 ps.pRho hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sf_ld_rho j hm2 rfl (hrhoL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJa (false, ())) (fun _ => ?_)
      fsteps_straight
      refine wp_sf_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sf_ld_lo j hm2 rfl (hloL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJa (false, ())) (fun _ => ?_)
      fsteps_straight
      refine wp_sf_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sf_ld_hi j hm2 rfl (hhiL.symm ▸ hjLt) ?_
      fsteps_straight
      exact wp_jnz_split (fun _ => by fsteps_straight; exact hJa (false, ()))
        (fun _ => by fsteps_straight; exact hJa (az, ()))
  · fsteps_straight
    refine wp_join_group
      (fun (_ : Tup Val [i64]) m3 => MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr
        colNormWs screenPtr outPtr out0 R m3)
      (fun _ _ m3 hSt3 => by fsteps_straight; exact hJ m3 hSt3) (fun Je hJe => ?_)
    have hKeep2 : Je (j, ()) m2 := hJe (j, ()) m2 ⟨scr2, out2, hscrL2, hOut2, hm2⟩
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
    fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ X fun sq _ => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hKeep2)
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (j2, ()) m3 => g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr outPtr out0 R m3)
      (fun (j2, ()) => g1.toNat - j2.toNat)
      (fun J2b hJ2b => by
        fsteps_straight
        exact hJ2b (g0, ()) m2 ⟨Nat.le_refl _, hg01, scr2, out2, hscrL2, hOut2, hm2⟩)
      (fun J2b (j2, ()) m3 ⟨hj20, hj21, hSt3⟩ ih2b => ?_)
    obtain ⟨scr3, out3, hscrL3, hOut3, hm3⟩ := hSt3
    fsteps_straight
    refine wp_jnz_split (fun hj2LtB => ?_) (fun _ => by
      fsteps_straight; exact hJe (j2, ()) m3 ⟨scr3, out3, hscrL3, hOut3, hm3⟩)
    have hj2LtG : j2.toNat < g1.toNat := decide_eq_true_iff.mp hj2LtB
    have hj2Lt : j2.toNat < P.p := Nat.lt_of_lt_of_le hj2LtG hg1p
    have hj21' := bv64_add1_lt_dim hj2Lt hpM
    fsteps_straight
    refine wp_join0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R)
      (fun _ m4 hSt4 => by
        fsteps_straight
        exact ih2b (j2 + 1#64, ()) m4 (by dsimp only; rw [hj21']; exact nat_sub_succ_lt hj2LtG)
          ⟨by rw [hj21']; exact Nat.le_trans hj20 (Nat.le_succ _),
            by rw [hj21']; exact hj2LtG, hSt4⟩)
      (fun Jn hJn => ?_)
    fsteps_straight
    refine wp_sf_ld_scr j2 hm3 rfl (hscrL3.symm ▸ hj2Lt) ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by
      fsteps_straight; exact hJn m3 ⟨scr3, out3, hscrL3, hOut3, hm3⟩)
    fsteps_straight
    refine wp_sf_st_scr j2 hm3 rfl (hscrL3.symm ▸ hj2Lt) fun m4 hm4 => ?_
    fsteps_straight
    exact hJn m4 ⟨scr3.set j2.toNat 1#8, out3, by rw [List.length_set]; exact hscrL3, hOut3, hm4⟩

/-! ## 6. Branch 1 (`BWEN` / `gw = 0`): Tier-1 Gap-Safe Soundness (`bwen_branch_wp`) -/

private theorem bwen_branch_rule3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr j hj lp ln rho vlo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hVal : ValidatedProb ps pb P) (hjLt : j.toNat < P.p)
    (hhj : hj = pb.hiWs.getD j.toNat 0#64) (hlp : lp = pb.lpWs.getD j.toNat 0#64)
    (hln : ln = pb.lnWs.getD j.toNat 0#64) (hrho : rho = pb.rhoWs.getD j.toNat 0#64)
    (hvloF : f64IsFinite vlo = true)
    (hBracket : ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
      ∃ tmpLo tmpHi cn delta vhi' : Rat,
        0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
        tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
        cn * f64ValRat out0.rad_hi ≤ delta ∧
        f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi')
    (hSt4 : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m4)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X (bwenBranchRule3Sub screenPtr j hj vlo lp ln rho (J, ())) m4 := by
  dsimp only [bwenBranchRule3Sub]
  subst hhj hlp hln hrho
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  obtain ⟨scr4, out4, hInv4, hOut4, hm4⟩ := hSt4
  have hscrL4 : scr4.length = P.p := hInv4.1
  have hSt4' : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m4 := ⟨scr4, out4, hInv4, hOut4, hm4⟩
  refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    (fun _ m5 hSt5 => by fsteps_straight; exact hJ m5 hSt5) (fun Jr hJr => ?_)
  fsteps_straight
  refine wp_sf_ld_scr j hm4 rfl (hscrL4.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJr m4 hSt4')
  fsteps_straight
  refine wp_jnz_split (fun hhjFin => ?_) (fun _ => by fsteps_straight; exact hJr m4 hSt4')
  dsimp only [Arg.val] at hhjFin
  have hhjF := f64IsFinite_of_expMask_bne hhjFin
  fsteps_straight
  refine wp_join_same (ts := [f64]) (fun (bh, ()) =>
      f64IsFinite bh = true ∧
      f64ValRat bh =
        if f64ValRat (pb.hiWs.getD j.toNat 0#64) ≤ 0 then -P.lamNeg jF else P.lamPos jF)
    (fun _ ⟨bh, ⟨⟩⟩ ⟨_, hbh⟩ => ?_) (fun Jb hJb => ?_)
  · fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ X fun rhHi hrhHi => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ X fun thrHi hthrHi => ?_)
    fsteps_straight
    refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R)
      (fun _ m5 hSt5 => by fsteps_straight; exact hJr m5 hSt5) (fun Jt hJt => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hthrFin => ?_) (fun _ => by fsteps_straight; exact hJt m4 hSt4')
    fsteps_straight
    refine wp_jnz_split (fun hgtB => ?_) (fun _ => by fsteps_straight; exact hJt m4 hSt4')
    dsimp only [Arg.val] at hthrFin hgtB
    have hthrF := f64IsFinite_of_expMask_bne hthrFin
    obtain ⟨_, hrhF, haddGe⟩ := hthrHi hthrF
    obtain ⟨_, _, hmulGe⟩ := hrhHi hrhF
    dsimp only [Arg.val] at haddGe hmulGe
    have hgtV : f64ValRat thrHi < f64ValRat vlo := (fcmpLeaf_eq_rat_gt hvloF hthrF).mp hgtB
    fsteps_straight
    refine wp_sf_st_scr j hm4 rfl (hscrL4.symm ▸ hjLt) fun m5 hm5 => ?_
    fsteps_straight
    refine hJt m5 ⟨scr4.set j.toNat 3#8, out4, ?_, hOut4, hm5⟩
    refine screenInv_set hInv4 jF 3#8 fun hctx => ?_
    have hhiEq := decodeHiBound_eq_some_of_fin hCj.2.2.2.2.2.2.2 hhjF
    obtain ⟨tmpLo, tmpHi, cn, delta, vhi', hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh⟩ := hBracket hctx
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨f64ValRat (pb.hiWs.getD j.toNat 0#64), hhiEq, Or.inr
      ⟨tmpLo, tmpHi, cn, delta, f64ValRat vlo, vhi', hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh, ?_⟩⟩
    rw [← hbh, ← hCj.2.2.2.2.2.1]
    exact r_le_lt (Rat.le_trans ((Rat.add_le_add_left (c := f64ValRat bh)).mpr hmulGe) haddGe) hgtV
  · fsteps_straight
    refine wp_jnz_split (fun hleB => ?_) (fun hnlB => ?_)
    · dsimp only [Arg.val] at hleB
      change fcmpLeaf .le .d (pb.hiWs.getD j.toNat 0#64) 0#64 = true at hleB
      have hle : f64ValRat (pb.hiWs.getD j.toNat 0#64) ≤ 0 := (fcmpLeaf_le_zero_iff hhjF).mp hleB
      fsteps_straight
      refine hJb _ ?_
      dsimp only; rw [f64IsFinite_fneg, f64ValRat_neg, hCj.2.2.2.1]
      exact ⟨hCj.2.2.1, by simp only [hle, ↓reduceIte]⟩
    · dsimp only [Arg.val] at hnlB
      change fcmpLeaf .le .d (pb.hiWs.getD j.toNat 0#64) 0#64 = false at hnlB
      have hnot : ¬(f64ValRat (pb.hiWs.getD j.toNat 0#64) ≤ 0) := fun h =>
        Bool.noConfusion (((fcmpLeaf_le_zero_iff hhjF).mpr h).symm.trans hnlB)
      fsteps_straight
      refine hJb _ ?_
      dsimp only; rw [hCj.2.1]; exact ⟨hCj.1, by simp only [hnot, ↓reduceIte]⟩

private theorem bwen_branch_rules12_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr j lj hj lp ln rho vlo vhi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {m3 : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hVal : ValidatedProb ps pb P) (hjLt : j.toNat < P.p)
    (hlj : lj = pb.loWs.getD j.toNat 0#64) (hhj : hj = pb.hiWs.getD j.toNat 0#64)
    (hlp : lp = pb.lpWs.getD j.toNat 0#64) (hln : ln = pb.lnWs.getD j.toNat 0#64)
    (hrho : rho = pb.rhoWs.getD j.toNat 0#64)
    (hvloF : f64IsFinite vlo = true) (hvhiF : f64IsFinite vhi = true)
    (hBracket : ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
      ∃ tmpLo tmpHi cn delta : Rat,
        0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
        tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
        cn * f64ValRat out0.rad_hi ≤ delta ∧
        f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ f64ValRat vhi)
    (hSt3 : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m3)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X (bwenBranchRules12Sub screenPtr j lj hj vlo vhi lp ln rho (J, ())) m3 := by
  dsimp only [bwenBranchRules12Sub]
  subst hlj hhj hlp hln hrho
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    (fun _ m4 hSt4 => ?_) (fun Jr2 hJr2 => ?_)
  · obtain ⟨scr4, out4, hInv4, hOut4, hm4⟩ := hSt4
    have hscrL4 : scr4.length = P.p := hInv4.1
    have hSt4' : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m4 := ⟨scr4, out4, hInv4, hOut4, hm4⟩
    fsteps_straight
    refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R)
      (fun _ m5 hSt5 => by fsteps_straight; exact hJ m5 hSt5) (fun Jt hJt => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hljFin => ?_) (fun _ => by fsteps_straight; exact hJt m4 hSt4')
    dsimp only [Arg.val] at hljFin
    have hljF := f64IsFinite_of_expMask_bne hljFin
    fsteps_straight
    refine wp_join_same (ts := [f64]) (fun (bl, ()) =>
        f64IsFinite bl = true ∧
        f64ValRat bl =
          if 0 ≤ f64ValRat (pb.loWs.getD j.toNat 0#64) then P.lamPos jF else -P.lamNeg jF)
      (fun _ ⟨bl, ⟨⟩⟩ ⟨_, hbl⟩ => ?_) (fun Jb hJb => ?_)
    · fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ X fun rlLo hrlLo => ?_)
      fsteps_straight
      refine head_wp_call rfl (hAddLo _ _ _ X fun thrLo hthrLo => ?_)
      fsteps_straight
      refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr scrBs0 outPtr out0 R)
        (fun _ m5 hSt5 => by fsteps_straight; exact hJt m5 hSt5) (fun Jc hJc => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hthrFin => ?_) (fun _ => by fsteps_straight; exact hJc m4 hSt4')
      fsteps_straight
      refine wp_jnz_split (fun hltB => ?_) (fun _ => by fsteps_straight; exact hJc m4 hSt4')
      dsimp only [Arg.val] at hthrFin hltB
      have hthrF := f64IsFinite_of_expMask_bne hthrFin
      obtain ⟨_, hrlF, haddLe⟩ := hthrLo hthrF
      obtain ⟨_, _, hmulLe⟩ := hrlLo hrlF
      dsimp only [Arg.val] at haddLe hmulLe
      have hltV : f64ValRat vhi < f64ValRat thrLo := (fcmpLeaf_eq_rat_lt hvhiF hthrF).mp hltB
      fsteps_straight
      refine wp_sf_st_scr j hm4 rfl (hscrL4.symm ▸ hjLt) fun m5 hm5 => ?_
      fsteps_straight
      refine hJc m5 ⟨scr4.set j.toNat 2#8, out4, ?_, hOut4, hm5⟩
      refine screenInv_set hInv4 jF 2#8 fun hctx => ?_
      have hloEq := decodeLoBound_eq_some_of_fin hCj.2.2.2.2.2.2.1 hljF
      obtain ⟨tmpLo, tmpHi, cn, delta, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh⟩ := hBracket hctx
      refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
      refine ⟨f64ValRat (pb.loWs.getD j.toNat 0#64), hloEq, Or.inr
        ⟨tmpLo, tmpHi, cn, delta, f64ValRat vlo, f64ValRat vhi, hcn0, hcnSq,
          hdl, hdh, hdel, hvl, hvh, ?_⟩⟩
      rw [← hbl, ← hCj.2.2.2.2.2.1]
      exact r_lt_le hltV
        (Rat.le_trans haddLe ((Rat.add_le_add_left (c := f64ValRat bl)).mpr hmulLe))
    · fsteps_straight
      refine wp_jnz_split (fun hgeB => ?_) (fun hngB => ?_)
      · dsimp only [Arg.val] at hgeB
        change fcmpLeaf .ge .d (pb.loWs.getD j.toNat 0#64) 0#64 = true at hgeB
        have hge : 0 ≤ f64ValRat (pb.loWs.getD j.toNat 0#64) := (fcmpLeaf_ge_zero_iff hljF).mp hgeB
        fsteps_straight
        refine hJb _ ?_
        dsimp only; rw [hCj.2.1]; exact ⟨hCj.1, by simp only [hge, ↓reduceIte]⟩
      · dsimp only [Arg.val] at hngB
        change fcmpLeaf .ge .d (pb.loWs.getD j.toNat 0#64) 0#64 = false at hngB
        have hnot : ¬(0 ≤ f64ValRat (pb.loWs.getD j.toNat 0#64)) := fun h =>
          Bool.noConfusion (((fcmpLeaf_ge_zero_iff hljF).mpr h).symm.trans hngB)
        fsteps_straight
        refine hJb _ ?_
        dsimp only; rw [f64IsFinite_fneg, f64ValRat_neg, hCj.2.2.2.1]
        exact ⟨hCj.2.2.1, by simp only [hnot, ↓reduceIte]⟩
  · obtain ⟨scr2, out3, hInv2, hOut3, hm3⟩ := hSt3
    have hscrL2 : scr2.length = P.p := hInv2.1
    have hSt3' : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m3 := ⟨scr2, out3, hInv2, hOut3, hm3⟩
    fsteps_straight
    refine wp_jnz_split (fun hljLe0 => ?_) (fun _ => by fsteps_straight; exact hJr2 m3 hSt3')
    fsteps_straight
    refine wp_jnz_split (fun hhjGe0 => ?_) (fun _ => by fsteps_straight; exact hJr2 m3 hSt3')
    dsimp only [Arg.val] at hljLe0 hhjGe0
    change fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64) 0#64 = true at hljLe0
    change fcmpLeaf .le .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true at hhjGe0
    fsteps_straight
    refine wp_join0_same (f64ValRat vhi < P.lamPos jF ∨ ∃ h : Rat, P.hi jF = some h ∧ h ≤ 0)
      (fun _ hCond1 => ?_) (fun Jc1 hJc1 => ?_)
    · fsteps_straight
      refine wp_join0_same (-P.lamNeg jF < f64ValRat vlo ∨ ∃ l : Rat, P.lo jF = some l ∧ 0 ≤ l)
        (fun _ hCond2 => ?_) (fun Jc2 hJc2 => ?_)
      · fsteps_straight
        refine wp_sf_st_scr j hm3 rfl (hscrL2.symm ▸ hjLt) fun m4 hm4 => ?_
        fsteps_straight
        refine hJ m4 ⟨scr2.set j.toNat 1#8, out3, ?_, hOut3, hm4⟩
        refine screenInv_set hInv2 jF 1#8 fun hctx => ?_
        have hlo0 := loSat_zero_of_le_zero hCj.2.2.2.2.2.2.1 hljLe0
        have hhi0 := hiSat_zero_of_ge_zero hCj.2.2.2.2.2.2.2 hhjGe0
        obtain ⟨tmpLo, tmpHi, cn, delta, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh⟩ := hBracket hctx
        exact ⟨fun _ => Or.inr ⟨hlo0, hhi0, tmpLo, tmpHi, cn, delta,
            f64ValRat vlo, f64ValRat vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh, hCond1, hCond2⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · fsteps_straight
        refine wp_jnz_split (fun hgt => ?_) (fun _ => ?_)
        · dsimp only [Arg.val] at hgt; fsteps_straight
          refine hJc2 (Or.inl ?_)
          have hnf : f64IsFinite (pb.lnWs.getD j.toNat 0#64 ^^^ 0x8000000000000000#64) = true := by
            rw [f64IsFinite_fneg]; exact hCj.2.2.1
          have hgt' := (fcmpLeaf_eq_rat_gt hvloF hnf).mp hgt
          rwa [f64ValRat_neg, hCj.2.2.2.1] at hgt'
        · fsteps_straight
          refine wp_jnz_split (fun hge => ?_) (fun _ => by fsteps_straight; exact hJr2 m3 hSt3')
          dsimp only [Arg.val] at hge
          change fcmpLeaf .ge .d (pb.loWs.getD j.toNat 0#64) 0#64 = true at hge
          fsteps_straight
          exact hJc2 (Or.inr (lo_ge_zero_of_fcmp_ge hCj.2.2.2.2.2.2.1 hge))
    · fsteps_straight
      refine wp_jnz_split (fun hlt => ?_) (fun _ => ?_)
      · dsimp only [Arg.val] at hlt; fsteps_straight
        refine hJc1 (Or.inl ?_)
        have hlt' := (fcmpLeaf_eq_rat_lt hvhiF (b := pb.lpWs.getD j.toNat 0#64) hCj.1).mp hlt
        rwa [hCj.2.1] at hlt'
      · fsteps_straight
        refine wp_jnz_split (fun hle => ?_) (fun _ => by fsteps_straight; exact hJr2 m3 hSt3')
        dsimp only [Arg.val] at hle
        change fcmpLeaf .le .d (pb.hiWs.getD j.toNat 0#64) 0#64 = true at hle
        fsteps_straight
        exact hJc1 (Or.inr (hi_le_zero_of_fcmp_le hCj.2.2.2.2.2.2.2 hle))

private theorem bwen_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {ml : Mem 64}
    {kR3 : Val i64 → Val f64 → Val f64 → Val f64 → Val f64 → Val f64 → Tup Cont [[]] →
      Expr Val Cont [i64]}
    {kR12 : Val i64 → Val f64 → Val f64 → Val f64 → Val f64 → Val f64 → Val f64 → Val f64 →
      Tup Cont [[]] → Expr Val Cont [i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m')
    (hkR3 : ∀ (j hj vlo lp ln rho : BitVec 64) (J4 : Cont []) (m4 : Mem 64)
      (hjLt : j.toNat < P.p), hj = pb.hiWs.getD j.toNat 0#64 → lp = pb.lpWs.getD j.toNat 0#64 →
      ln = pb.lnWs.getD j.toNat 0#64 → rho = pb.rhoWs.getD j.toNat 0#64 →
      f64IsFinite vlo = true →
      (ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
        ∃ tmpLo tmpHi cn delta vhi' : Rat,
          0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
          tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
          cn * f64ValRat out0.rad_hi ≤ delta ∧
          f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi') →
      ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m4 →
      (∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m' → J4 () m') →
      wp Γ Q X (kR3 j hj vlo lp ln rho (J4, ())) m4)
    (hkR12 : ∀ (j lj hj vlo vhi lp ln rho : BitVec 64) (J4 : Cont []) (m3 : Mem 64)
      (hjLt : j.toNat < P.p), lj = pb.loWs.getD j.toNat 0#64 → hj = pb.hiWs.getD j.toNat 0#64 →
      lp = pb.lpWs.getD j.toNat 0#64 → ln = pb.lnWs.getD j.toNat 0#64 →
      rho = pb.rhoWs.getD j.toNat 0#64 → f64IsFinite vlo = true → f64IsFinite vhi = true →
      (ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
        ∃ tmpLo tmpHi cn delta : Rat,
          0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
          tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
          cn * f64ValRat out0.rad_hi ≤ delta ∧
          f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ f64ValRat vhi) →
      ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m3 →
      (∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m' → J4 () m') →
      wp Γ Q X (kR12 j lj hj vlo vhi lp ln rho (J4, ())) m3) :
    wp Γ Q X
      (bwenBranchSlice probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 (J, ()) kR3 kR12) ml := by
  dsimp only [bwenBranchSlice]
  have hpM := P.hp.2
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine wp_loop_inv_mu (ts := [i64])
    (fun (j, ()) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m2)
    (fun (j, ()) => g1.toNat - j.toNat)
    (fun J1 hJ1 => by fsteps_straight; exact hJ1 (g0, ()) ml ⟨Nat.le_refl _, hg01, hSt⟩)
    (fun J1 (j, ()) m2 ⟨hj0, hj1, hSt2⟩ ih1 => ?_)
  obtain ⟨scr2, out2, hInv2, hOut2, hm2⟩ := hSt2
  have hscrL2 : scr2.length = P.p := hInv2.1
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun _ => by
    fsteps_straight; exact hJ m2 ⟨scr2, out2, hInv2, hOut2, hm2⟩)
  have hjLtG : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
  have hjLt : j.toNat < P.p := Nat.lt_of_lt_of_le hjLtG hg1p
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hj1' := bv64_add1_lt_dim hjLt hpM
  have hCj := hCoord jF
  let lj := pb.loWs.getD j.toNat 0#64
  let hj := pb.hiWs.getD j.toNat 0#64
  have hloElem : pb.loWs[j.toNat]'(hloL.symm ▸ hjLt) = lj :=
    getElem_eq_getD pb.loWs 0#64 (hloL.symm ▸ hjLt) rfl
  have hhiElem : pb.hiWs[j.toNat]'(hhiL.symm ▸ hjLt) = hj :=
    getElem_eq_getD pb.hiWs 0#64 (hhiL.symm ▸ hjLt) rfl
  fsteps_straight
  refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    (fun _ m3 hSt3 => by
      fsteps_straight
      exact ih1 (j + 1#64, ()) m3 (by dsimp only; rw [hj1']; exact nat_sub_succ_lt hjLtG)
        ⟨by rw [hj1']; exact Nat.le_trans hj0 (Nat.le_succ _), by rw [hj1']; exact hjLtG, hSt3⟩)
    (fun Ja hJa => ?_)
  fsteps_straight
  refine wp_sf_ld_scr j hm2 rfl (hscrL2.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by
    fsteps_straight; exact hJa m2 ⟨scr2, out2, hInv2, hOut2, hm2⟩)
  fsteps_straight
  refine wp_sf_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_sf_ld_lo j hm2 rfl (hloL.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_sf_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_sf_ld_hi j hm2 rfl (hhiL.symm ▸ hjLt) ?_
  fsteps_straight
  refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    (fun _ m3 hSt3 => by fsteps_straight; exact hJa m3 hSt3) (fun Jb hJb => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hEqLH => ?_) (fun _ => ?_)
  · dsimp only [Arg.val] at hEqLH
    rw [hloElem, hhiElem] at hEqLH
    fsteps_straight
    refine wp_join_same (ts := [i32]) (fun (code, ()) =>
        (code = 1#32 ∧ fcmpLeaf .eq .d lj 0#64 = true) ∨
        (code = 2#32 ∧ fcmpLeaf .eq .d lj 0#64 = false))
      (fun _ ⟨code, ⟨⟩⟩ hcode => ?_) (fun Jc hJc => ?_)
    · fsteps_straight
      refine wp_sf_st_scr j hm2 rfl (hscrL2.symm ▸ hjLt) fun m3 hm3 => ?_
      fsteps_straight
      refine hJb m3 ⟨scr2.set j.toNat (BitVec.truncate 8 code), out2, ?_, hOut2, hm3⟩
      refine screenInv_set hInv2 jF _ fun _ => ?_
      obtain ⟨hljF, _, hloEq, hhiEq⟩ := decodeLoHi_eq_of_fcmp_eq hCj.2.2.2.2.2.2.1
        hCj.2.2.2.2.2.2.2 hEqLH
      rcases hcode with ⟨rfl, hlj0⟩ | ⟨rfl, _⟩
      · have h0 : f64ValRat lj = 0 := (fcmpLeaf_eq_zero_iff hljF).mp hlj0
        rw [h0] at hloEq hhiEq
        exact ⟨fun _ => Or.inl ⟨hloEq, hhiEq⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => ⟨f64ValRat lj, hloEq, Or.inl hhiEq⟩,
          fun h => absurd h (by decide)⟩
    · fsteps_straight
      refine wp_jnz_split (fun h0 => ?_) (fun hn0 => ?_)
      · dsimp only [Arg.val] at h0; rw [hloElem] at h0
        change fcmpLeaf .eq .d lj 0#64 = true at h0
        fsteps_straight; exact hJc (1#32, ()) (Or.inl ⟨rfl, h0⟩)
      · dsimp only [Arg.val] at hn0; rw [hloElem] at hn0
        change fcmpLeaf .eq .d lj 0#64 = false at hn0
        fsteps_straight; exact hJc (2#32, ()) (Or.inr ⟨rfl, hn0⟩)
  · fsteps_straight
    refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R)
      (fun _ m3 hSt3 => by fsteps_straight; exact hJb m3 hSt3) (fun Jd hJd => ?_)
    fsteps_straight
    refine wp_sf_ld_prob 3 ps.pX hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl fun ok lo' hi' m3 hm3 hdotOk => ?_
    let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
    have hSt3 : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m3 := ⟨scr2, out3, hInv2, hOut2, hm3⟩
    have hcnElem : colNormWs[j.toNat]'(hcnL.symm ▸ hjLt) = colNormWs.getD j.toNat 0#64 :=
      getElem_eq_getD colNormWs 0#64 (hcnL.symm ▸ hjLt) rfl
    have hlpElem : pb.lpWs[j.toNat]'(hlpL.symm ▸ hjLt) = pb.lpWs.getD j.toNat 0#64 :=
      getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hjLt) rfl
    have hlnElem : pb.lnWs[j.toNat]'(hlnL.symm ▸ hjLt) = pb.lnWs.getD j.toNat 0#64 :=
      getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hjLt) rfl
    have hrhElem : pb.rhoWs[j.toNat]'(hrhoL.symm ▸ hjLt) = pb.rhoWs.getD j.toNat 0#64 :=
      getElem_eq_getD pb.rhoWs 0#64 (hrhoL.symm ▸ hjLt) rfl
    fsteps_straight
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJd m3 hSt3
    · refine wp_jnz_t rfl ?_
      obtain ⟨_, _, hdotLo, hdotHi⟩ := hdotOk rfl
      fsteps_straight
      refine wp_sf_ld_cn j hm3 rfl (hcnL.symm ▸ hjLt) ?_
      fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun delta hdel => ?_)
      fsteps_straight
      refine wp_sf_ld_out_f64 4 out3.tmp_lo hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call rfl (hSubLo _ _ _ X fun vlo hvlo => ?_)
      fsteps_straight
      refine wp_sf_ld_out_f64 5 out3.tmp_hi hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ X fun vhi hvhi => ?_)
      fsteps_straight
      refine wp_sf_ld_prob 5 ps.pLamPos hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sf_ld_lp j hm3 rfl (hlpL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_sf_ld_prob 6 ps.pLamNeg hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sf_ld_ln j hm3 rfl (hlnL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_sf_ld_prob 7 ps.pRho hm3 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sf_ld_rho j hm3 rfl (hrhoL.symm ▸ hjLt) ?_
      fsteps_straight
      refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr scrBs0 outPtr out0 R)
        (fun _ m4 hSt4 => by fsteps_straight; exact hJd m4 hSt4) (fun Jf hJf => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hvloFin => ?_) (fun _ => by fsteps_straight; exact hJf m3 hSt3)
      fsteps_straight
      refine wp_jnz_split (fun hvhiFin => ?_) (fun _ => by fsteps_straight; exact hJf m3 hSt3)
      dsimp only [Arg.val] at hvloFin hvhiFin
      have hvloF := f64IsFinite_of_expMask_bne hvloFin
      have hvhiF := f64IsFinite_of_expMask_bne hvhiFin
      obtain ⟨_, hdelF, hvloLe⟩ := hvlo hvloF
      obtain ⟨_, _, hvhiGe⟩ := hvhi hvhiF
      obtain ⟨hcnF, _, hdelGe⟩ := hdel hdelF
      dsimp only [Arg.val] at hvloLe hvhiGe hcnF hdelGe
      rw [hcnElem] at hcnF hdelGe
      have hBracket : ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
          ∃ tmpLo tmpHi cn delta : Rat,
            0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i jF)) ≤ ratSq cn ∧
            tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) jF ∧
            P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) jF ≤ tmpHi ∧
            cn * f64ValRat out0.rad_hi ≤ delta ∧
            f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ f64ValRat vhi := fun hctx => by
        obtain ⟨hcn0, hcnSq⟩ := hctx.2.2.2.2 jF hcnF
        exact ⟨f64ValRat lo', f64ValRat hi', f64ValRat (colNormWs.getD j.toNat 0#64),
          f64ValRat delta, hcn0, hcnSq, hdotLo, hdotHi, hdelGe, hvloLe, hvhiGe⟩
      have hBracket3 : ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
          ∃ tmpLo tmpHi cn delta vhi' : Rat,
            0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
            tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
            P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
            cn * f64ValRat out0.rad_hi ≤ delta ∧
            f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi' := fun hctx => by
        obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ := hBracket hctx
        exact ⟨a, b, c, d, f64ValRat vhi, h1, h2, h3, h4, h5, h6, h7⟩
      fsteps_straight
      refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr scrBs0 outPtr out0 R)
        (fun _ m4 hSt4 =>
          hkR3 j _ vlo _ _ _ Jf m4 hjLt hhiElem hlpElem hlnElem hrhElem hvloF hBracket3 hSt4 hJf)
        (fun J4 hJ4 =>
          hkR12 j _ _ vlo vhi _ _ _ J4 m3 hjLt hloElem hhiElem hlpElem hlnElem hrhElem hvloF
            hvhiF hBracket hSt3 hJ4)

/-! ## 7. Block Dispatcher (`dispatch_wp`) & Main WP Theorem (`bwen_cert_screen_wp`) -/

private theorem dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {ml : Mem 64}
    {kBwen : Expr Val Cont [i64]}
    {kSgl : Tup Cont [[]] → Expr Val Cont [i64]}
    {kEl : Tup Cont [[]] → Expr Val Cont [i64]}
    (gF : Fin P.effNg)
    (hkd : (P.ng = 0 → kd = 0#32) ∧ (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
    (hgw : f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
    (hSt : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m')
    (hkBwen : wp Γ Q X kBwen ml)
    (hkSgl : ∀ (Je : Cont []),
      (∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m' → Je () m') →
      wp Γ Q X (kSgl (Je, ())) ml)
    (hkEl : ∀ (Je : Cont []),
      (∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m' → Je () m') →
      wp Γ Q X (kEl (Je, ())) ml) :
    wp Γ Q X (dispatchSlice kd gw (J, ()) kBwen kSgl kEl) ml := by
  dsimp only [dispatchSlice]
  refine wp_join0_same_unit (fun _ => hkBwen) (fun Jb hJb => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJb) (fun hkdNeB => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJb) (fun hgwNeB => ?_)
  dsimp only [Arg.val] at hkdNeB hgwNeB
  change fcmpLeaf .eq .d gw 0#64 = false at hgwNeB
  have hkdNe : kd ≠ 0#32 := beq_eq_false_iff_ne.mp hkdNeB
  have hNotTier1 := not_tier1_of_non_bwen gF hkd hgw hkdNe hgwNeB
  fsteps_straight
  refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    (fun _ ml1 hSt1 => by fsteps_straight; exact hJ ml1 hSt1) (fun Jelse hJelse => ?_)
  fsteps_straight
  refine wp_jnz_split
    (fun _ => hkSgl Jelse fun m' hm' => hJelse m' (screenState_of_memSafe_not_tier1 hNotTier1 hm'))
    (fun _ => ?_)
  fsteps_straight
  refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    (fun _ ml1 hSt1 => by fsteps_straight; exact hJelse ml1 hSt1) (fun Jel hJel => ?_)
  fsteps_straight
  refine wp_jnz_split
    (fun _ => hkEl Jel fun m' hm' => hJel m' (screenState_of_memSafe_not_tier1 hNotTier1 hm'))
    (fun _ => by fsteps_straight; exact hJel ml hSt)

private theorem screen_decomp (probPtr thetaPtr colNormPtr screenPtr outPtr : Val i64) :
    bwen_cert_screen_body Val Cont (probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ()) =
      screenOuterSlice probPtr screenPtr outPtr
        (fun nBV radHi g0 g1 kd gw J5 =>
          dispatchSlice kd gw J5
            (bwenBranchSlice probPtr thetaPtr colNormPtr screenPtr outPtr nBV radHi g0 g1 J5
              (fun j hj vlo lp ln rho J4 => bwenBranchRule3Sub screenPtr j hj vlo lp ln rho J4)
              (fun j lj hj vlo vhi lp ln rho J4 =>
                bwenBranchRules12Sub screenPtr j lj hj vlo vhi lp ln rho J4))
            (fun Je => groupSglBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
              nBV radHi g0 g1 gw Je)
            (fun Je => elitistBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
              nBV radHi g0 g1 Je)) := rfl

private theorem bwen_cert_screen_core_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out0
      R mem)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p) (hscrL : scrBs.length = P.p)
    (hQ : ∀ (cnt : BitVec 64) (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct) (m' : Mem 64),
      scrBs'.length = P.p →
      out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
      out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
      out'.errCode = out0.errCode → out'.screenedCount = cnt →
      ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs' outPtr out'
        R m' →
      (ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
        ScreenFlagCertRel P (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          (f64ValRat out0.rad_hi) scrBs scrBs') →
      Q (cnt, ()) m') :
    Func.wp Γ bwen_cert_screen_body
      (probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ()) mem Q X := by
  unfold Func.wp
  rw [screen_decomp]
  dsimp only [screenOuterSlice]
  have hPp := hVal.2.1; have hPng := hVal.2.2.1
  have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGzero := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hGrpLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpM := P.hp.2
  have hmF : ScreenFlat probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs
      outPtr out0 R mem := (screenFlat_eq_mem ..) ▸ hm
  clear hm
  fsteps_straight
  refine wp_sf_ld_prob0 hmF rfl ?_
  fsteps_straight
  refine wp_sf_ld_prob 1 ps.p hmF rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_sf_ld_out_f64 3 out0.rad_hi hmF rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_join0_same_unit (fun _ => ?_) (fun Je hJe => ?_)
  · fsteps_straight
    refine wp_loop_inv_same (ts := [i64, i64])
      (fun (_, j, ()) => j.toNat ≤ P.p) (fun (_, j, ()) => P.p - j.toNat)
      (fun Jc hJc => by fsteps_straight; exact hJc (0#64, 0#64, ()) (Nat.zero_le _))
      (fun Jc (cnt, j, ()) hjLe ihc => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
    · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
      have hj1 := bv64_add1_lt_dim hjLt hpM
      fsteps_straight
      refine wp_join_same_uncond (ts := [i64])
        (fun _ ⟨c', ⟨⟩⟩ => by
          fsteps_straight
          exact ihc (c', j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
            (by dsimp only; rw [hj1]; exact hjLt))
        (fun Jk hJk => by
          fsteps_straight
          refine wp_sf_ld_scr j hmF rfl (hscrL.symm ▸ hjLt) ?_
          fsteps_straight
          exact wp_jnz_split (fun _ => by fsteps_straight; exact hJk _)
            (fun _ => by fsteps_straight; exact hJk _))
    · fsteps_straight
      refine wp_sf_st_out_cnt hmF rfl fun m' hm' => ?_
      fsteps_straight
      exact hQ cnt scrBs { out0 with screenedCount := cnt } m' hscrL
        rfl rfl rfl rfl rfl rfl rfl ((screenFlat_eq_mem ..).symm ▸ hm') (fun _ _ => Or.inl rfl)
  · fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe)
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe)
    fsteps_straight
    refine wp_join_same (ts := [i64]) (fun (ng, ()) => ng.toNat = P.effNg)
      (fun _ ⟨ng, ⟨⟩⟩ hngEq => ?_) (fun Jng hJng => ?_)
    · fsteps_straight
      refine wp_loop_inv_mu (ts := [i64])
        (fun (g, ()) ml => g.toNat ≤ P.effNg ∧
          ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr scrBs outPtr out0 R ml)
        (fun (g, ()) => P.effNg - g.toNat)
        (fun Jg hJg => by
          fsteps_straight
          exact hJg (0#64, ()) mem ⟨Nat.zero_le _, scrBs, out0,
            screenInv_refl P thetaWs colNormWs out0.rad_hi scrBs hscrL,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hmF⟩)
        (fun Jg (g, ()) ml ⟨hgLe, hSt⟩ ihg => ?_)
      obtain ⟨scrL, outL, hInvL, hOutL, hmL⟩ := hSt
      fsteps_straight
      refine wp_jnz_split (fun hgLtB => ?_) (fun _ => ?_)
      · have hgLt : g.toNat < P.effNg := hngEq ▸ decide_eq_true_iff.mp hgLtB
        let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
        have hEffLe : P.effNg ≤ bwenMaxDim := by
          unfold UnifiedProb.effNg
          by_cases h0 : P.ng == 0
          · simp only [h0, ↓reduceIte]; exact Nat.le_trans P.hp.1 hpM
          · simp only [h0]; exact Nat.le_trans P.hng hpM
        have hg1 := bv64_add1_lt_dim hgLt hEffLe
        have hGrpArrs : ps.nGroups ≠ 0#64 →
            P.ng > 0 ∧ P.effNg = P.ng ∧ pb.gPtrWs.length = P.ng + 1 ∧
            pb.gKindWs.length = P.ng ∧ pb.gWws.length = P.ng := fun hne => by
          have hpos : P.ng > 0 :=
            Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (hPng.trans h0))
          have hne0 : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
          obtain ⟨h1, h2, h3⟩ := hGrpLens hpos
          exact ⟨hpos,
            by unfold UnifiedProb.effNg; simp only [hne0, Bool.false_eq_true, ↓reduceIte],
            h1, h2, h3⟩
        fsteps_straight
        refine wp_join_same (ts := [i64]) (fun (g0, ()) => g0.toNat = P.g0 gF)
          (fun _ ⟨g0, ⟨⟩⟩ hg0Eq => ?_) (fun Jg0 hJg0 => ?_)
        · fsteps_straight
          refine wp_join_same (ts := [i64]) (fun (g1, ()) => g1.toNat = P.g1 gF)
            (fun _ ⟨g1, ⟨⟩⟩ hg1Eq => ?_) (fun Jg1 hJg1 => ?_)
          · have hg01 : g0.toNat ≤ g1.toNat :=
              Nat.le_of_lt (by rw [hg0Eq, hg1Eq]; exact P.hgPtrMono gF)
            have hg1p : g1.toNat ≤ P.p := by rw [hg1Eq]; exact P.g1_le_p gF
            fsteps_straight
            refine wp_join_same (ts := [i32]) (fun (kd, ()) =>
                (P.ng = 0 → kd = 0#32) ∧
                (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
              (fun _ ⟨kd, ⟨⟩⟩ ⟨hkd0, hkdPos⟩ => ?_) (fun Jkd hJkd => ?_)
            · fsteps_straight
              refine wp_join_same (ts := [f64]) (fun (gw, ()) =>
                  f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
                (fun _ ⟨gw, ⟨⟩⟩ ⟨hgwFin, hgwVal⟩ => ?_) (fun Jgw hJgw => ?_)
              · fsteps_straight
                refine wp_join0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr scrBs outPtr out0 R)
                  (fun _ ml1 hSt1 => by
                    fsteps_straight
                    exact ihg (g + 1#64, ()) ml1
                      (by dsimp only; rw [hg1]; exact nat_sub_succ_lt hgLt)
                      ⟨by rw [hg1]; exact hgLt, hSt1⟩)
                  (fun J5 hJ5 => ?_)
                refine dispatch_wp gF ⟨hkd0, hkdPos⟩ ⟨hgwFin, hgwVal⟩
                  ⟨scrL, outL, hInvL, hOutL, hmL⟩ hJ5 ?_ ?_ ?_
                · refine bwen_branch_wp hAddHi hSubLo hMulHi hDot hVal hthetaL hcnL hg01 hg1p
                    ⟨scrL, outL, hInvL, hOutL, hmL⟩ hJ5 ?_ ?_
                  · intro j hj vlo lp ln rho J4 m4 hjLt hhj hlp hln hrho hvloF hB hS4 hJ4
                    exact bwen_branch_rule3_wp hAddHi hMulHi hVal hjLt hhj hlp hln hrho hvloF
                      hB hS4 hJ4
                  · intro j lj hj vlo vhi lp ln rho J4 m3 hjLt hlj hhj hlp hln hrho hvloF hvhiF
                      hB hS3 hJ4
                    exact bwen_branch_rules12_wp hAddLo hMulLo hVal hjLt hlj hhj hlp hln hrho
                      hvloF hvhiF hB hS3 hJ4
                · intro Je hJe
                  exact group_sgl_branch_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDot hVal
                    hthetaL hcnL hg01 hg1p ⟨scrL, outL, hInvL.1, hOutL, hmL⟩ hJe
                · intro Je hJe
                  exact elitist_branch_wp hAddHi hSubLo hSubHi hMulHi hDot hPure hVal
                    hthetaL hcnL hg01 hg1p ⟨scrL, outL, hInvL.1, hOutL, hmL⟩ hJe
              · by_cases hng0 : ps.nGroups = 0#64
                · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                  have hgw0 := ((hGzero hP0).2.2 gF).2
                  fsteps_straight
                  refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
                  fsteps_straight
                  refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
                  fsteps_straight
                  exact hJgw (0#64, ()) ⟨f64IsFinite_zero, by rw [f64ValRat_zero, hgw0]⟩
                · obtain ⟨hpos, heff, _, _, hgwL⟩ := hGrpArrs hng0
                  have hgWlt : g.toNat < pb.gWws.length := hgwL.symm ▸ heff ▸ hgLt
                  fsteps_straight
                  refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
                  fsteps_straight
                  refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
                  fsteps_straight
                  refine wp_sf_ld_prob 12 ps.pGroupW hmL rfl (by decide) rfl ?_
                  fsteps_straight
                  refine wp_sf_ld_gW g hng0 hmL rfl hgWlt ?_
                  fsteps_straight
                  refine hJgw _ ?_
                  have hG := (hGpos hpos).2 gF
                  rw [getElem_eq_getD pb.gWws 0#64 hgWlt rfl]; exact hG.2
            · by_cases hng0 : ps.nGroups = 0#64
              · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                fsteps_straight
                refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
                fsteps_straight
                exact hJkd (0#32, ())
                  ⟨fun _ => rfl, fun h => absurd h (by rw [hP0]; exact Nat.lt_irrefl 0)⟩
              · obtain ⟨hpos, heff, _, hgkL, _⟩ := hGrpArrs hng0
                have hgKlt : g.toNat < pb.gKindWs.length := hgkL.symm ▸ heff ▸ hgLt
                fsteps_straight
                refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
                fsteps_straight
                refine wp_sf_ld_prob 11 ps.pGroupKind hmL rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_sf_ld_gKind g hng0 hmL rfl hgKlt ?_
                fsteps_straight
                refine hJkd _ ?_
                have hG := (hGpos hpos).2 gF
                rw [getElem_eq_getD pb.gKindWs 0#32 hgKlt rfl]
                exact ⟨fun h => absurd (h ▸ hpos) (Nat.lt_irrefl 0), fun _ => hG.1⟩
          · by_cases hng0 : ps.nGroups = 0#64
            · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
              have hlast := (hGzero hP0).2.1
              have hg0z : g.toNat = 0 := by
                have h1 : P.effNg = 1 := by
                  unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]
                exact Nat.lt_one_iff.mp (h1 ▸ hgLt)
              have hEqF : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                apply Fin.ext; simp [gF, hg0z, UnifiedProb.effNg, hP0]
              fsteps_straight
              refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
              fsteps_straight
              refine wp_sf_ld_prob 1 ps.p hmL rfl (by decide) rfl ?_
              fsteps_straight
              exact hJg1 (ps.p, ()) (by dsimp only; unfold UnifiedProb.g1; rw [hEqF, hlast, hPp])
            · obtain ⟨hpos, heff, hgpL, _, _⟩ := hGrpArrs hng0
              have hgPlt : (g + 1#64).toNat < pb.gPtrWs.length :=
                hg1 ▸ hgpL.symm ▸ Nat.add_lt_add_right (heff ▸ hgLt) 1
              fsteps_straight
              refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
              fsteps_straight
              refine wp_sf_ld_prob 10 ps.pGroupPtr hmL rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_sf_ld_gPtr (g + 1#64) hng0 hmL rfl hgPlt ?_
              fsteps_straight
              refine hJg1 _ ?_
              have hGp := (hGpos hpos).1 gF.succ
              dsimp only
              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgPlt hg1]
              exact hGp
        · by_cases hng0 : ps.nGroups = 0#64
          · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
            have h0 := (hGzero hP0).1
            have hg0z : g.toNat = 0 := by
              have h1 : P.effNg = 1 := by
                unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]
              exact Nat.lt_one_iff.mp (h1 ▸ hgLt)
            have hEqF : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [gF, hg0z])
            fsteps_straight
            refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
            fsteps_straight
            exact hJg0 (0#64, ()) (by unfold UnifiedProb.g0; rw [hEqF, h0]; rfl)
          · obtain ⟨hpos, heff, hgpL, _, _⟩ := hGrpArrs hng0
            have hgPlt : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt (heff ▸ hgLt)
            fsteps_straight
            refine wp_sf_ld_prob 2 ps.nGroups hmL rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
            fsteps_straight
            refine wp_sf_ld_prob 10 ps.pGroupPtr hmL rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sf_ld_gPtr g hng0 hmL rfl hgPlt ?_
            fsteps_straight
            refine hJg0 _ ?_
            have hGp := (hGpos hpos).1 gF.castSucc
            dsimp only
            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgPlt rfl]
            exact hGp
      · fsteps_straight
        refine wp_loop_inv_same (ts := [i64, i64])
          (fun (_, j, ()) => j.toNat ≤ P.p) (fun (_, j, ()) => P.p - j.toNat)
          (fun Jf hJf => by fsteps_straight; exact hJf (0#64, 0#64, ()) (Nat.zero_le _))
          (fun Jf (cnt, j, ()) hjLe ihf => ?_)
        fsteps_straight
        refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
        · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hjLtB
          have hj1 := bv64_add1_lt_dim hjLt hpM
          fsteps_straight
          refine wp_join_same_uncond (ts := [i64])
            (fun _ ⟨c', ⟨⟩⟩ => by
              fsteps_straight
              exact ihf (c', j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
                (by dsimp only; rw [hj1]; exact hjLt))
            (fun Jk hJk => by
              fsteps_straight
              refine wp_sf_ld_scr j hmL rfl (hInvL.1.symm ▸ hjLt) ?_
              fsteps_straight
              exact wp_jnz_split (fun _ => by fsteps_straight; exact hJk _)
                (fun _ => by fsteps_straight; exact hJk _))
        · fsteps_straight
          refine wp_sf_st_out_cnt hmL rfl fun m' hm' => ?_
          fsteps_straight
          exact hQ cnt scrL { outL with screenedCount := cnt } m' hInvL.1
            hOutL.1 hOutL.2.1 hOutL.2.2.1 hOutL.2.2.2.1 hOutL.2.2.2.2.1 hOutL.2.2.2.2.2 rfl
            ((screenFlat_eq_mem ..).symm ▸ hm') hInvL.2
    · fsteps_straight
      refine wp_sf_ld_prob 2 ps.nGroups hmF rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun hZ => ?_) (fun hNz => ?_)
      · fsteps_straight
        refine hJng (1#64, ()) ?_
        have h0 : P.ng = 0 := by rw [← hPng, beq_iff_eq.mp hZ]; rfl
        unfold UnifiedProb.effNg; simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
      · fsteps_straight
        refine wp_sf_ld_prob 2 ps.nGroups hmF rfl (by decide) rfl ?_
        fsteps_straight
        refine hJng (ps.nGroups, ()) ?_
        have hne : (P.ng == 0) = false := beq_false_of_ne fun h =>
          beq_eq_false_iff_ne.mp hNz (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl))
        unfold UnifiedProb.effNg; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hPng

/-- `bwen_cert_screen` satisfies `bwenCertScreenFlagCertSpec`: delivers universe-0
`ScreenFlagCert` under arbitrary `Option Rat` box bounds and `ColNormHiOk`. -/
public theorem bwen_cert_screen_flag_cert_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenCertScreenFlagCertSpec xs m Q X → Func.wp Γ bwen_cert_screen_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, colNormWs, scrBs, out0, R, hm, hVal, hthetaL, hcnL, hscrL, hQ⟩
  refine bwen_cert_screen_core_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi hDot hPure
    hm hVal hthetaL hcnL hscrL fun cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm' hRel =>
    hQ cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm'
      fun hbwen hThF hRadF hRadNN hCN hCert0 j =>
        (hRel ⟨hbwen, hThF, hRadF, hRadNN, hCN⟩ j).elim (fun hEq => hEq ▸ hCert0 j) id

/-- `bwen_cert_screen` satisfies `bwenCertScreenSpec` (backward-compatible Tier-1
`ScreenFlagsSound` corollary via `UnifiedProb.screenFlagCert_rat`). -/
public theorem bwen_cert_screen_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenCertScreenSpec xs m Q X → Func.wp Γ bwen_cert_screen_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, colNormWs, scrBs, out0, R, hm, hVal, hthetaL, hcnL, hscrL, hQ⟩
  refine bwen_cert_screen_core_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi hDot hPure
    hm hVal hthetaL hcnL hscrL fun cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm' hRel =>
    hQ cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm'
      fun loVal hiVal hlo hhi hcurv hbwen βstar hBox hMin hThF hRadF hRadNN hSph hCN hScr0 j => by
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        rcases hRel ⟨hbwen, hThF, hRadF, hRadNN, fun k _ => (hCN k).2⟩ j with hEq | hAt
        · rw [hEq]; exact hScr0 j
        · let scr1 : List (BitVec 8) := (List.replicate P.p 0#8).set j.val (scrBs'.getD j.val 0#8)
          have hCert1 : ScreenFlagCert P θ (f64ValRat out0.rad_hi) scr1 := fun k => by
            by_cases hkj : k.val = j.val
            · have hkeq : k = j := Fin.ext hkj; subst hkeq
              rw [getD_set_self _ k.val _ 0#8 (by simp [k.isLt])]; exact hAt
            · rw [getD_set_ne _ j.val k.val _ 0#8 hkj]
              exact P.screenFlagCert_replicate_zero θ (f64ValRat out0.rad_hi) k
          let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
          have hBoxU : P.BoxFeas βstar := fun k => by
            have ⟨a, b⟩ := hBox k; rw [hlo k, hhi k]; exact ⟨a, b⟩
          obtain ⟨sStar, hsStar⟩ : ∃ sStar : Fin P.effNg → Rat, P.NormBounds βstar sStar := by
            let M := 1 + finSum (fun k : Fin P.p => (βstar k).abs)
            refine ⟨fun _ => M, fun g => ⟨?_, ?_⟩⟩
            · exact r_add_nonneg (by decide)
                (finSum_nonneg (n := P.p) (f := fun k => (βstar k).abs) (fun k => rat_abs_nonneg _))
            · have h1 : rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k)) ≤ normSq βstar := by
                unfold rangeSum normSq; refine finSum_le fun k => ?_
                split
                · exact Rat.le_refl
                · exact ratSq_nonneg _
              have hl1nn : 0 ≤ l1Norm βstar := finSum_nonneg fun k => rat_abs_nonneg _
              have hleM : l1Norm βstar ≤ M := by
                dsimp only [M, l1Norm]
                have h := (Rat.add_le_add_right (c := finSum (fun k => (βstar k).abs))).mpr
                  (by decide : (0 : Rat) ≤ 1)
                rwa [Rat.zero_add] at h
              exact Rat.le_trans h1 (Rat.le_trans (normSq_le_l1Norm_sq βstar)
                (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hleM hl1nn)
                  (Rat.mul_le_mul_of_nonneg_right hleM (Rat.le_trans hl1nn hleM))))
          have hObjEq : ∀ (z : RVec P.p) (sz : Fin P.effNg → Rat), P.unifiedObj z sz = B.obj z :=
            fun z sz => by
              dsimp only [B]
              unfold UnifiedProb.unifiedObj BwenProblem.obj UnifiedProb.toBwenProblem
              have hcongr : finSum (fun g : Fin P.effNg => P.blockPen g z (sz g)) =
                  finSum (fun g : Fin P.effNg =>
                    rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ)
                      (fun j => P.penCoord j (z j))) := by
                refine finSum_congr fun g => ?_
                unfold UnifiedProb.blockPen UnifiedProb.g0 UnifiedProb.g1
                rcases hbwen g with hk | hw
                · simp only [hk]
                · cases P.gKind g with
                  | bwen => rfl
                  | elitist =>
                    dsimp only; rw [hw, Rat.div_def, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
                  | groupSgl => dsimp only; rw [hw, Rat.zero_mul, Rat.add_zero]
              rw [hcongr, finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono]; rfl
          have hMinU : ∀ (z : RVec P.p) (sz : Fin P.effNg → Rat),
              P.BoxFeas z → P.NormBounds z sz → P.unifiedObj βstar sStar ≤ P.unifiedObj z sz :=
            fun z sz hz _ => by
              rw [hObjEq βstar sStar, hObjEq z sz]
              exact hMin z fun k => by
                have ⟨a, b⟩ := hz k; rw [hlo k] at a; rw [hhi k] at b; exact ⟨a, b⟩
          have hSound := P.screenFlagCert_rat hbwen hRadNN hCert1 hBoxU hsStar hMinU hSph j
          rw [getD_set_self _ j.val _ 0#8 (by simp [j.isLt])] at hSound
          exact ⟨hSound.1, fun hl => by
              obtain ⟨l, hloEq, hEq⟩ := hSound.2.1 hl
              rw [hlo j, Option.some.injEq] at hloEq; exact hEq.trans hloEq.symm,
            fun hh => by
              obtain ⟨h', hhiEq, hEq⟩ := hSound.2.2 hh
              rw [hhi j, Option.some.injEq] at hhiEq; exact hEq.trans hhiEq.symm⟩

#assert_std3 bwen_cert_screen_flag_cert_wp
#assert_std3 bwen_cert_screen_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
