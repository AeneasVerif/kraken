/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ObbtDualRadius`: Verified Root Dual-Sphere OBBT Prep (`<= std3`)

FrameCalc V2 WP proofs for:
1. `l0c1_obbt_dual_radius`: root dual-sphere prep (stashes `dot_lo[j]` in `tile_cl_g[p + j]`,
   evaluates `l0c1_eval_cj_top`, computes fail-closed dual-sphere radius `r_hi` in `cert.tmp_hi`).
2. `l0c1_step_obbt`: strict-root nonnegative `u = X_j` OBBT (`tag 15`, `mode ∈ {0, 1}`),
   tightening `eff_hi = st->tmp_beta + p = prob->hi` via `nonneg_sphere_witness_bound`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Nat Micro-Kit, Arithmetic, Ro-Slicing, Root Decoding, & OBBT Soundness -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem n_mul8_lt64 {x : Nat} (h : x < 2 ^ 58) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl)
private theorem n_add_lt_16mul {j p : Nat} (hj : j < p) : p + j < 16 * p :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj p)
    (Nat.two_mul p ▸ Nat.mul_le_mul_right p (d_true rfl))
private theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : p + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := by
    rw [Nat.div_add_mod]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))) p
  rw [Nat.mul_comm] at h1; exact Nat.le_of_add_le_add_right h1

public theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun hab => h (by rw [hab])

public theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32))] at h1; exact h1

public theorem obbt_ptr_eq {base offBV : BitVec 64} {off : Nat}
    (hoff : offBV.toNat = off) (h58 : off < 2 ^ 58) :
    base + offBV * 8#64 = base + BitVec.ofNat 64 (8 * off) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hoff]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (n_mul8_lt64 h58),
    Nat.mod_eq_of_lt (Nat.mul_comm _ 8 ▸ n_mul8_lt64 h58), Nat.mul_comm]

public theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = _; rw [sep_emp]

public theorem sep_swap_left (P Q R : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

public theorem lift_ro_from_R {P R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) :
    ∃ Rx, (Q ⋆ Rx) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨Rx, hRx⟩ := hro m2 h2
  refine ⟨P ⋆ Rx, ?_⟩
  have h12 : (P ⋆ (Q ⋆ Rx)) (m1.union m2) := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩
  rwa [sep_swap_left] at h12

public theorem array64_det {a : BitVec 64} : ∀ {ws : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 a ws m1 → array64 a ws m2 → m1 = m2
  | [], _, _, h1, h2 => by
      rw [array64] at h1 h2; rw [emp_iff] at h1 h2; exact h1.trans h2.symm
  | _ :: _, _, _, h1, h2 => by
      rw [array64] at h1 h2
      rcases sep_iff.mp h1 with ⟨c1, r1, rfl, _, hc1, hr1⟩
      rcases sep_iff.mp h2 with ⟨c2, r2, rfl, _, hc2, hr2⟩
      unfold cell64 at hc1 hc2; rw [← hc1, ← hc2, array64_det hr1 hr2]

public theorem norm_ro_split {A R : Mem 64 → Prop} {ptr : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (hm : (A ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (array64 ptr ws ⋆ Rx) mR) :
    ∃ (P : Mem 64 → Prop),
      (A ⋆ (array64 ptr ws ⋆ P)) m ∧
      ∀ (B : Mem 64 → Prop) (m' : Mem 64), (B ⋆ (array64 ptr ws ⋆ P)) m' → (B ⋆ R) m' := by
  rcases sep_iff.mp hm with ⟨mA, mR, rfl, hdisj, hA, hR⟩
  obtain ⟨Rx, hRx⟩ := hro mR hR
  rcases sep_iff.mp hRx with ⟨mW, mX, hmReq, hdisjW, hW, _⟩
  refine ⟨fun m0 => m0 = mX, ?_, ?_⟩
  · have hWX : (array64 ptr ws ⋆ fun m0 => m0 = mX) mR :=
      sep_iff.mpr ⟨mW, mX, hmReq, hdisjW, hW, rfl⟩
    exact sep_iff.mpr ⟨mA, mR, rfl, hdisj, hA, hWX⟩
  · intro B m' hm'
    rcases sep_iff.mp hm' with ⟨mB, m2, rfl, hdisj2, hB, h2⟩
    rcases sep_iff.mp h2 with ⟨mW', mX', rfl, _, hW', rfl⟩
    rw [array64_det hW' hW, hmReq] at hdisj2 ⊢
    exact sep_iff.mpr ⟨mB, mR, rfl, hdisj2, hB, hR⟩

public theorem array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right _ _) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (List.length_drop ▸ Nat.le_sub_of_add_le' hfit)] at hm
  exact ⟨array64 base (ws.take off) ⋆
    array64 (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len))
      ((ws.drop off).drop len) ⋆ Rw, fperm% hm⟩

public theorem f64Ge_zero_of_cmp {x : BitVec 64} (hF : f64IsFinite x = true)
    (hge : fcmpLeaf .ge .d x 0#64 = true) : 0 ≤ f64ValRat x := by
  have hz : f64IsFinite 0#64 = true := by decide
  have h := (fcmpLeaf_eq_rat_ge hF hz).mp hge
  rwa [f64ValRat_zero] at h

public theorem f64ValRat_two : f64ValRat 0x4000000000000000#64 = 2 := by
  have hS : f64Sign 0x4000000000000000#64 = false := by decide
  have hE : f64Exp 0x4000000000000000#64 = 1024 := by decide
  have hM : f64Mant 0x4000000000000000#64 = 0 := by decide
  unfold f64ValRat f64MagRat; rw [hS, hE, hM]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.succ_ne_zero, Nat.add_zero]
  rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52, ← pow2Z_add]
  change pow2Z (1 : Nat) = 2
  rw [pow2Z_ofNat 1, pow2Nat_eq_natCast 1]; decide

public theorem f64ValRat_half : f64ValRat 0x3FE0000000000000#64 = 1 / 2 := by
  have hS : f64Sign 0x3FE0000000000000#64 = false := by decide
  have hE : f64Exp 0x3FE0000000000000#64 = 1022 := by decide
  have hM : f64Mant 0x3FE0000000000000#64 = 0 := by decide
  unfold f64ValRat f64MagRat; rw [hS, hE, hM]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.succ_ne_zero, Nat.add_zero]
  rw [← pow2Nat_eq_natCast 52, ← pow2Z_ofNat 52, ← pow2Z_add]
  change pow2Z (-1) = 1 / 2
  have h1 : pow2Z (-1) * pow2Z (1 : Nat) = 1 := by
    rw [← pow2Z_add]; change pow2Z (0 : Nat) = 1
    rw [pow2Z_ofNat 0, pow2Nat_eq_natCast 0]; decide
  rw [pow2Z_ofNat 1, pow2Nat_eq_natCast 1] at h1
  have h2 : ((2 ^ 1 : Nat) : Rat) = 2 := by decide
  rw [h2] at h1; grind

public theorem f64IsFinite_1e18 : f64IsFinite 0x3C32725DD1D243AC#64 = true := by decide
public theorem f64ValRat_1e18_pos : 0 < f64ValRat 0x3C32725DD1D243AC#64 := by
  have hS : f64Sign 0x3C32725DD1D243AC#64 = false := by decide
  have hE : f64Exp 0x3C32725DD1D243AC#64 = 963 := by decide
  unfold f64ValRat f64MagRat; rw [hS, hE]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.succ_ne_zero]
  have hm : (0 : Rat) < ((2 ^ 52 + f64Mant 0x3C32725DD1D243AC#64 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 52) (Nat.le_add_right _ _))
  exact Rat.mul_pos hm (pow2Z_pos _)

public theorem f64Pos_of_gt_1e18 {x : BitVec 64} (hF : f64IsFinite x = true)
    (hgt : fcmpLeaf .gt .d x 0x3C32725DD1D243AC#64 = true) : 0 < f64ValRat x := by
  have h1 := f64ValRat_1e18_pos
  have h2 := (fcmpLeaf_eq_rat_gt hF f64IsFinite_1e18).mp hgt
  grind

public theorem obbt_cs_err_hi_bound {nCoeffHi etaN cnJ tauHi ctHi prod errHi : BitVec 64}
    (hcn0 : 0 ≤ f64ValRat cnJ)
    (hctLe : f64ValRat nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hprodLe : f64ValRat cnJ * f64ValRat ctHi ≤ f64ValRat prod)
    (herrLe : f64ValRat prod + f64ValRat etaN ≤ f64ValRat errHi) :
    f64ValRat nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat etaN ≤ f64ValRat errHi := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hctLe hcn0
  grind

public theorem obbt_dot_norm_enc {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {thWs : List (BitVec 64)}
    {jF : Fin P.p} {cnJ tauHi errHi dLo dHi : BitVec 64}
    (hVal : ValidatedL0C1Prob ps pb P) (hPn : ps.n.toNat = P.n)
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n + i.val) 0#64) = true)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (herrFPos : 0 < ps.n.toNat → f64IsFinite errHi = true)
    (hposD : 0 < ps.n.toNat →
      ∀ ca cb nuHi denLo coeffHi etaN,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (ps.n.toNat : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((ps.n.toNat : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        f64ValRat dLo ≤ dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) ≤ f64ValRat dHi) :
    f64ValRat dLo ≤ P.xtVec (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) jF ≤ f64ValRat dHi := by
  have hn1 := hVal.hn1
  have hpsPos : 0 < ps.n.toNat := hPn.symm ▸ hn1
  have herrF : f64IsFinite errHi = true := herrFPos hpsPos
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
      let aV : RVec n' := fun i =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)
      let bV : RVec n' := fun i => f64ValRat (thWs.getD i.val 0#64)
      normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
      dot aV bV = P.xtVec θ jF := by
    intro n' hnE; subst hnE
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) = P.col jF :=
      funext fun i => by rw [col_take_getD i.isLt, hVal.hxVal i jF (hxJFin i)]; rfl
    dsimp only; rw [hxE]; exact ⟨hcnJNorm, htauNorm, rfl⟩
  obtain ⟨hcaN', hcbN', hdotE⟩ := hfn ps.n.toNat hPn
  have hres := hposD hpsPos cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
    hcnJNN htau0 hcaN' hcbN' (by rw [hPn]; exact hnu) hden hdenP hcoeff
    (by rw [hPn]; exact heta) (herrBd herrF)
  rwa [hdotE] at hres

public theorem decode_root_node_eq {p stride : Nat} {sa : List (BitVec 8)} {sm : List (BitVec 64)}
    (hsa : ∀ j : Fin p, sa.getD j.val 0#8 = 0#8) (hsm : sm.getD 0 0#64 = 0#64) :
    decodeL0C1Node p stride sa sm 0 = l0c1RootNode p := by
  unfold decodeL0C1Node l0c1RootNode
  have h1 : (fun j : Fin p => sa.getD (0 * stride + j.val) 0#8) = fun _ => 0#8 :=
    funext fun j => by simpa using hsa j
  rw [h1, hsm]

public theorem l0c1RootNode_wf {p : Nat} (flags : BitVec 64) (compId : Fin p → Nat) :
    L0C1NodeWf flags compId (l0c1RootNode p) :=
  ⟨fun _ => Or.inl rfl, fun _ g _ _ h _ => by
    have h2 := congrArg BitVec.toNat h
    simp only [l0c1RootNode, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left g.isLt 3) (d_true rfl))] at h2
    exact absurd h2 (Nat.ne_of_lt (Nat.add_pos_left (d_true rfl) g.val))⟩

public theorem obbt_primal_sphere_rhi {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    {pCut mul2 rHi : BitVec 64}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hrF : f64IsFinite rHi = true)
    (hSqrt : f64IsFinite rHi = true →
      f64IsFinite mul2 = true ∧ 0 ≤ f64ValRat mul2 ∧ 0 ≤ f64ValRat rHi ∧
      f64ValRat mul2 ≤ ratSq (f64ValRat rHi))
    (hMul : f64IsFinite mul2 = true →
      f64IsFinite 0x4000000000000000#64 = true ∧ f64IsFinite pCut = true ∧
      f64ValRat 0x4000000000000000#64 * f64ValRat pCut ≤ f64ValRat mul2) :
    0 ≤ f64ValRat rHi ∧
    ∀ β : RVec P.p, unifiedL0Obj P lam0 β ≤ f64ValRat pCut →
      normSq (vecSub (P.matVec β) P.y) ≤ ratSq (f64ValRat rHi) := by
  obtain ⟨hmulF, _, hrNN, hmulSq⟩ := hSqrt hrF
  obtain ⟨_, _, h2le⟩ := hMul hmulF
  rw [f64ValRat_two] at h2le
  refine ⟨hrNN, fun β hobj => ?_⟩
  have hs := unified_l0_primal_sphere P lam0 (fun j => (hval.2.2.2.1 j).2.2) β
  have hobjEq : unifiedL0ObjSpec P lam0 β = unifiedL0Obj P lam0 β := by
    unfold unifiedL0ObjSpec unifiedL0Obj
    apply congrArg (fun x => (1 / 2 : Rat) * normSq (P.res β) + x)
    refine finSum_congr fun j => ?_
    by_cases h0 : β j = 0
    · simp only [h0, ↓reduceIte]; exact Rat.add_comm _ _
    · simp only [h0, ↓reduceIte]; exact Rat.add_comm _ _
  rw [hobjEq] at hs
  have h1 : 2 * unifiedL0Obj P lam0 β ≤ 2 * f64ValRat pCut :=
    Rat.mul_le_mul_of_nonneg_left hobj (by decide)
  exact Rat.le_trans hs (Rat.le_trans h1 (Rat.le_trans h2le hmulSq))

public theorem obbt_coord_bound_of_ops {P : UnifiedProb} {θ yHat : RVec P.n} {β : RVec P.p}
    {useDual : Bool} {jF : Fin P.p}
    {rHi cnHi cn2Lo xyHi dotLo base prod num hiN : BitVec 64}
    (hXnn : ∀ i k, 0 ≤ P.X i k) (hβnn : ∀ k, 0 ≤ β k)
    (hyHat : yHat = if useDual then vecSub P.y θ else P.y)
    (hrNN : 0 ≤ f64ValRat rHi) (hcnNN : 0 ≤ f64ValRat cnHi) (hdPos : 0 < f64ValRat cn2Lo)
    (hsph : normSq (vecSub (P.matVec β) yHat) ≤ ratSq (f64ValRat rHi))
    (hcnSq : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi))
    (hdLo : f64ValRat cn2Lo ≤ normSq (P.col jF))
    (hxyHi : dot (P.col jF) P.y ≤ f64ValRat xyHi)
    (hdotLo : useDual = true → f64ValRat dotLo ≤ dot (P.col jF) θ)
    (hBase : f64IsFinite base = true →
      if useDual = true then f64ValRat xyHi - f64ValRat dotLo ≤ f64ValRat base
      else base = xyHi)
    (hMul : f64IsFinite prod = true → f64ValRat cnHi * f64ValRat rHi ≤ f64ValRat prod)
    (hAdd : f64IsFinite num = true →
      f64IsFinite base = true ∧ f64IsFinite prod = true ∧
      f64ValRat base + f64ValRat prod ≤ f64ValRat num)
    (hDiv : f64IsFinite hiN = true →
      f64IsFinite num = true ∧ f64ValRat num / f64ValRat cn2Lo ≤ f64ValRat hiN)
    (hhiF : f64IsFinite hiN = true) :
    β jF ≤ f64ValRat hiN := by
  obtain ⟨hnumF, hdivLe⟩ := hDiv hhiF
  obtain ⟨hbaseF, hprodF, haddLe⟩ := hAdd hnumF
  have hmulLe := hMul hprodF
  have hbHi : dot (P.col jF) yHat ≤ f64ValRat base := by
    have hb := hBase hbaseF
    cases useDual
    · simp only [Bool.false_eq_true, ↓reduceIte] at hyHat hb; rw [hyHat, hb]; exact hxyHi
    · simp only [↓reduceIte] at hyHat hb
      have hdl := hdotLo rfl
      have hlin : dot (P.col jF) (vecSub P.y θ) = dot (P.col jF) P.y - dot (P.col jF) θ := by
        unfold dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
      rw [hyHat, hlin]; grind
  have hdotCol : dot (P.col jF) (fun i => P.X i jF) = normSq (P.col jF) := by
    unfold dot normSq UnifiedProb.col ratSq; rfl
  have hbound := nonneg_sphere_witness_bound P.X β (P.col jF) yHat jF hXnn hβnn
    (fun i => hXnn i jF) hrNN hcnNN hdPos hsph hcnSq (by rw [hdotCol]; exact hdLo) hbHi
  have hnumLe : f64ValRat base + f64ValRat cnHi * f64ValRat rHi ≤ f64ValRat num := by grind
  have hdivMono : (f64ValRat base + f64ValRat cnHi * f64ValRat rHi) / f64ValRat cn2Lo ≤
      f64ValRat num / f64ValRat cn2Lo := by
    have hinv : 0 < (f64ValRat cn2Lo)⁻¹ := by
      have hne : f64ValRat cn2Lo ≠ 0 := by grind
      by_cases hle : (f64ValRat cn2Lo)⁻¹ ≤ 0
      · have h1 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hdPos)
        rw [Rat.mul_inv_cancel _ hne, Rat.mul_zero] at h1; grind
      · grind
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right hnumLe (Rat.le_of_lt hinv)
  exact Rat.le_trans hbound (Rat.le_trans hdivMono hdivLe)

public theorem obbt_hiOptLe_of_lt {oldHi hiN : BitVec 64} {oldOpt : Option Rat}
    (hdec : decodeHiBound oldHi = some oldOpt)
    (hhiF : f64IsFinite hiN = true) (hlt : fcmpLeaf .lt .d hiN oldHi = true) :
    hiOptLe (some (f64ValRat hiN)) oldOpt := by
  unfold decodeHiBound at hdec
  by_cases holdF : f64IsFinite oldHi = true
  · simp only [holdF, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold hiOptLe
    exact Rat.le_of_lt ((fcmpLeaf_eq_rat_lt hhiF holdF).mp hlt)
  · simp only [holdF, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hinf : (oldHi == 0x7FF0000000000000#64) = true
    · simp only [hinf, ↓reduceIte, Option.some.injEq] at hdec; subst hdec; trivial
    · simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec

/-! ## 2. Memory Framing & Split WP for `l0c1_obbt_dual_radius` -/

private def obbtDualShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 96#64) [st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta] ⋆
    cell64 (stPtr + 136#64) st.pTileU64 ⋆
    array64 (stPtr + 152#64) [st.pTileMpMax, st.pTileMpCnt] ⋆
    array64 (stPtr + 176#64) [st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps,
      st.nEvents, st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked,
      st.deltaMin] ⋆
    cell64 (stPtr + 304#64) st.minDLo)

private abbrev obbtDualCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆ obbtDualShield stPtr st

private def obbtDualNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆ obbtDualShield stPtr st

fc_unfold obbtDualCells

private theorem obbtDualCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    obbtDualCells stPtr st errC tlo thi =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ obbtDualNoTmp stPtr st errC) := by
  unfold obbtDualCells obbtDualNoTmp; sep_perm!

private theorem l0c1StMem_split_obbtDual (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      obbtDualCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi := by
  unfold BwenL0C1StateMem obbtDualCells obbtDualShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n]
  let a3 := [st.pColNormHi, st.pColNormOk]
  let a4 := [st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta]
  let a5 := [st.pTileF64]
  let a6 := [st.pTileU64]
  let a7 := [st.pTileClG]
  let a8 := [st.pTileMpMax, st.pTileMpCnt]
  let a9 := [st.pCjBuf]
  let a10 := [st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
    st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin]
  let a11 := [st.nCoeffHi, st.etaN]
  let a12 := [st.minDLo]
  let pL := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9
  let pR := a10 ++ a11 ++ a12
  have hpL : pL.length = 22 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have hLeft : array64 stPtr pL =
      (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
        cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        array64 (stPtr + 56#64) a2 ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
        cell64 (stPtr + 88#64) st.pColNormOk ⋆ array64 (stPtr + 96#64) a4 ⋆
        cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 136#64) st.pTileU64 ⋆
        cell64 (stPtr + 144#64) st.pTileClG ⋆ array64 (stPtr + 152#64) a8 ⋆
        cell64 (stPtr + 168#64) st.pCjBuf) := by
    dsimp only [pL]; repeat rw [array64_append]
    have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 3 ∧ a3.length = 2 ∧ a4.length = 4 ∧
        a5.length = 1 ∧ a6.length = 1 ∧ a7.length = 1 ∧ a8.length = 2 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hl]
    have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 =
        (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
          cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
      change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
        (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
          (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
      rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl, sep_assoc]
    have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3))) a3 =
        (cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk) := by
      change (cell64 (stPtr + 80#64) st.pColNormHi ⋆
        (cell64 (stPtr + 80#64 + 8#64) st.pColNormOk ⋆ emp)) = _
      rw [sep_emp, show stPtr + 80#64 + 8#64 = stPtr + 88#64 by rw [BitVec.add_assoc]; rfl]
    rw [hc1, hc3, array64_one, array64_one, array64_one, array64_one]
    change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 56#64) a2 ⋆ _ ⋆
      array64 (stPtr + 96#64) a4 ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
      cell64 (stPtr + 136#64) st.pTileU64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
      array64 (stPtr + 152#64) a8 ⋆ cell64 (stPtr + 168#64) st.pCjBuf) = _
    sep_perm!
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 22)) pR =
      (array64 (stPtr + 176#64) a10 ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
        cell64 (stPtr + 296#64) st.etaN ⋆ cell64 (stPtr + 304#64) st.minDLo) := by
    dsimp only [pR]; repeat rw [array64_append]
    have hl : a10.length = 14 ∧ a11.length = 2 := ⟨rfl, rfl⟩
    simp only [List.length_append, hl]
    rw [show stPtr + BitVec.ofNat 64 (8 * 22) = stPtr + 176#64 from rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * 14) = stPtr + 288#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (14 + 2)) = stPtr + 304#64 by
        rw [BitVec.add_assoc]; rfl]
    have hc11 : array64 (stPtr + 288#64) a11 =
        (cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN) := by
      change (cell64 (stPtr + 288#64) st.nCoeffHi ⋆
        (cell64 (stPtr + 288#64 + 8#64) st.etaN ⋆ emp)) = _
      rw [sep_emp, show stPtr + 288#64 + 8#64 = stPtr + 296#64 by rw [BitVec.add_assoc]; rfl]
    rw [hc11, array64_one]; sep_perm!
  rw [hLeft, hRight]; sep_perm!

private theorem l0c1StMem_join_obbtDual (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    obbtDualCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_obbtDual stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

private abbrev obbtDualMem (probPtr stPtr errC tlo thi : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (st0 : BwenL0C1StateStruct)
    (cnHi tf clg cj : List (BitVec 64)) (cnOk : List (BitVec 8))
    (RprobRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest ⋆
  obbtDualCells stPtr st0 errC tlo thi ⋆
  array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
  array64 st0.pTileF64 tf ⋆ array64 st0.pTileClG clg ⋆ array64 st0.pCjBuf cj ⋆ RsbSh ⋆ R

fc_unfold obbtDualMem

private theorem obbtDual_pack_all {probPtr stPtr errC tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct}
    {sb0 : L0C1Bufs} {cnHi tf clg cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : obbtDualMem probPtr stPtr errC tlo thi ps pb st0 cnHi tf clg cj cnOk
      (Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs))
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pTmpBeta sb0.tmpBetaWs))
      R m) :
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with
        colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
        tileClGWs := clg, cjWs := cj } ⋆ R) m := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
  rw [← l0c1StMem_join_obbtDual stPtr st0 errC tlo thi]
  unfold obbtDualMem Shield at hm; fperm hm

private theorem obbtDual_mk_wf {n p M md : Nat} {sb0 : L0C1Bufs}
    {cnHi tf clg cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    (hsb : L0C1BufsWf n p M md sb0)
    (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p)
    (h3 : tf.length = 128) (h4 : clg.length = 16 * p) (h5 : cj.length = p) :
    L0C1BufsWf n p M md
      { sb0 with
        colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
        tileClGWs := clg, cjWs := cj } :=
  ⟨hsb.1, hsb.2.1, hsb.2.2.1, h1, h2, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.1, h3, hsb.2.2.2.2.2.2.2.2.2.2.1, h4,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h5,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private def ObbtDualScanInv (P : UnifiedProb) (θ : RVec P.n) (jLim : Nat)
    (clgWs cjWs : List (BitVec 64)) : Prop :=
  (∀ k : Fin P.p, k.val < jLim →
    f64IsFinite (clgWs.getD (P.p + k.val) 0#64) = true ∧
    f64ValRat (clgWs.getD (P.p + k.val) 0#64) ≤ dot (P.col k) θ) ∧
  (∀ k : Fin P.p, k.val < jLim →
    f64IsFinite (cjWs.getD k.val 0#64) = true ∧
    ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
      P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjWs.getD k.val 0#64))

private theorem obbtDualScanInv_step {P : UnifiedProb} {θ : RVec P.n} {j : Nat}
    {clgWs cjWs : List (BitVec 64)} {dLo cj : BitVec 64}
    (hj : j < P.p) (hclgL : clgWs.length = 16 * P.p) (hcjL : cjWs.length = P.p)
    (hInv : ObbtDualScanInv P θ j clgWs cjWs)
    (hdLoF : f64IsFinite dLo = true) (hdLoLe : f64ValRat dLo ≤ dot (P.col ⟨j, hj⟩) θ)
    (hcjF : f64IsFinite cj = true)
    (hcjBd : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      P.xtVec θ ⟨j, hj⟩ * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj) :
    ObbtDualScanInv P θ (j + 1) (clgWs.set (P.p + j) dLo) (cjWs.set j cj) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [list_set_getD_eq _ _ _ _ _ (hclgL ▸ n_add_lt_16mul hj)]
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
      simp only [↓reduceIte]; exact ⟨hdLoF, hdLoLe⟩
    · have hne : P.p + k.val ≠ P.p + j := fun h => hkj (Nat.add_left_cancel h)
      simp only [hne, ↓reduceIte]; exact hInv.1 k (n_lt_succ_ne hk hkj)
  · rw [list_set_getD_eq _ _ _ _ _ (hcjL ▸ hj)]
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
      simp only [↓reduceIte]; exact ⟨hcjF, hcjBd⟩
    · simp only [hkj, ↓reduceIte]; exact hInv.2 k (n_lt_succ_ne hk hkj)

private theorem obbtDual_to_conj {P1 P2 Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ Q) m) (himp : ∀ m', P1 m' → P2 m') : (P2 ⋆ Q) m := by
  obtain ⟨m1, m2, rfl, hsp, hm1, hm2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, rfl, hsp, himp m1 hm1, hm2⟩

private c0_subexpr! obbtDualLoopSub from l0c1_obbt_dual_radius_body at [to_loop 1]

private c0_subexpr! obbtDualPostLoopSub from obbtDualLoopSub at [body 0, to_jnz 1, jnzF]

private theorem obbt_dual_post_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hEval : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    {probPtr lam0Ptr compPtr thPtr muB stPtr dualFit tloJ thiJ : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs thWs cnHiJ clgJ cjJ : List (BitVec 64)} {cnOkJ : List (BitVec 8)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr thPtr lam0Ws compWs thWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlamL : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplM : st0.poolLen = st0.poolM) (hsp1 : st0.sp = 1#64)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htc0 : st0.tileCnt = 0#64) (hmuF : f64IsFinite muB = true) (hmu0 : 0 ≤ f64ValRat muB)
    (hpCutF : f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true)
    (hsa0 : ∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8)
    (hsm0 : sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hVP : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlamFin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hthFin : ∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true)
    (hdfF : f64IsFinite dualFit = true)
    (hfitBd : f64ValRat dualFit ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)))
    (hcnHiJL : cnHiJ.length = P.p) (hcnOkJL : cnOkJ.length = bwenAlign8 P.p)
    (hclgJL : clgJ.length = 16 * P.p) (hcjJL : cjJ.length = P.p)
    (hCnJ : ColNormCacheOk P pb cnHiJ cnOkJ)
    (hScanJ : ObbtDualScanInv P (fun i => f64ValRat (thWs.getD i.val 0#64)) P.p clgJ cjJ)
    (hmJ : obbtDualMem probPtr stPtr st0.cert.err_code tloJ thiJ ps pb st0
      cnHiJ sb0.tileF64Ws clgJ cjJ cnOkJ
      (Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs))
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pTmpBeta sb0.tmpBetaWs))
      R mJ)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        f64IsFinite st'.cert.tmp_hi = true ∧ 0 ≤ f64ValRat st'.cert.tmp_hi ∧
        (∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        (∀ j : Fin P.p,
          f64IsFinite (sb'.tileClGWs.getD (P.p + j.val) 0#64) = true ∧
          f64ValRat (sb'.tileClGWs.getD (P.p + j.val) 0#64) ≤ dot (P.col j) θ) ∧
        (∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
          normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq (f64ValRat st'.cert.tmp_hi))) →
      Q (ok, ()) m') :
    wp Γ Q X (obbtDualPostLoopSub probPtr lam0Ptr compPtr muB stPtr dualFit) mJ := by
  unfold obbtDualPostLoopSub
  have hPtSelf := l0c1PtEq_refl st0
  have htfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pkTf hpkTf _ hm1
      let c1 := { st0.cert with tmp_lo := tloJ, tmp_hi := thiJ }
      let st1 := { st0 with cert := c1 }
      let tf1 := sb0.tileF64Ws.set 0 dualFit
      let sb1 :=
        { sb0 with
          colNormHiWs := cnHiJ, colNormOkBs := cnOkJ,
          tileF64Ws := tf1, tileClGWs := clgJ, cjWs := cjJ }
      have htf1L : tf1.length = 128 := by simp [tf1, htfL]
      have hpkEq : pkTf = tf1 := by rw [hpkTf]
      rw [hpkEq] at hm1
      have hndEq : decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
          (st0.sp.toNat - 1) = l0c1RootNode P.p := by
        have h0 : st0.sp.toNat - 1 = 0 := by rw [hsp1]; rfl
        rw [h0]; exact decode_root_node_eq hsa0 hsm0
      refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, muB, stPtr, ())) rfl
        (hEval (probPtr, lam0Ptr, compPtr, muB, stPtr, ()) _ _ X
          ⟨ps, pb, P, lam0Ws, compWs, st1, sb1, R,
            obbtDual_pack_all (sb0 := sb0) (by dsimp only [obbtDualMem]; fperm hm1),
            fun mR hmR => ⟨(hRo mR hmR).1, (hRo mR hmR).2.1⟩, hVal, hlamL, hcompL,
            obbtDual_mk_wf hsbWf hcnHiJL hcnOkJL htf1L hclgJL hcjJL,
            hStrEq, hKLe, hM1, hMM, hplM, by rw [hsp1]; decide,
            by rw [hsp1]; exact hmd1, hmdLe, hmuF, hmu0,
            by dsimp only [sb1, tf1]; rw [list_set_getD_eq _ _ _ _ _ (htfL ▸ d_true rfl)]; simpa,
            hpCutF, ⟨hVP, hlamFin, by rw [hndEq]; exact l0c1RootNode_wf _ _⟩,
            fun okE stE sbE mE hPtE hplE hspE htcE hcpE hlcE hmdE
              hphE hpbE hcnhE hcnoE hsaE hsmE hcjE hwfE hmE hokE => ?_⟩)
      cases okE
      · sym => fsteps; tactic =>
          exact hQ false stE sbE mE (l0c1PtEq_trans hPtE hPtSelf) hplE hspE
            (htcE.trans htc0) hcpE hlcE hmdE hphE hpbE hsaE hsmE hwfE hmE (fun h => nomatch h)
      obtain ⟨hClgPres, hEvalPost⟩ := hokE rfl
      have htf1Get0 : tf1.getD 0 0#64 = dualFit := by
        dsimp only [tf1]; rw [list_set_getD_eq _ _ _ _ _ (htfL ▸ d_true rfl)]; simp
      rw [hndEq, htf1Get0] at hEvalPost
      let Rpost : Mem 64 → Prop :=
        Shield (L0C1ProbMem probPtr ps pb ⋆
          array64 stE.pPoolPHi sbE.poolPHiWs ⋆ array64 stE.pPoolBeta sbE.poolBetaWs ⋆
          array64 stE.pWork2n sbE.w2nWs ⋆ array64 stE.pColNormHi sbE.colNormHiWs ⋆
          array (t := i8) stE.pColNormOk sbE.colNormOkBs ⋆
          array (t := i8) stE.pStackAssign sbE.stackAssignBs ⋆
          array64 stE.pStackMm sbE.stackMmWs ⋆ array (t := i8) stE.pTileAssign sbE.tileAssignBs ⋆
          array64 stE.pTileTheta sbE.tileThetaWs ⋆ array64 stE.pTileU64 sbE.tileU64Ws ⋆
          array64 stE.pTileClG sbE.tileClGWs ⋆ array64 stE.pTileMpMax sbE.tileMpMaxWs ⋆
          array64 stE.pTileMpCnt sbE.tileMpCntWs ⋆ array64 stE.pCjBuf sbE.cjWs ⋆
          array64 stE.pTmpBeta sbE.tmpBetaWs ⋆ R)
      have hmEUnp : (obbtDualCells stPtr stE stE.cert.err_code stE.cert.tmp_lo stE.cert.tmp_hi ⋆
          array64 stE.pTileF64 sbE.tileF64Ws ⋆ Rpost) mE := by
        unfold L0C1StateMem at hmE; rw [l0c1StMem_split_obbtDual] at hmE
        dsimp only [Rpost]; unfold Shield; fperm hmE
      have hPackE : ∀ (errC thi : BitVec 64) (m' : Mem 64),
          (obbtDualCells stPtr stE errC stE.cert.tmp_lo thi ⋆
            array64 stE.pTileF64 sbE.tileF64Ws ⋆ Rpost) m' →
          (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
            { stE with cert := { stE.cert with err_code := errC, tmp_hi := thi } }
            sbE ⋆ R) m' := by
        intro errC thi m' hm'
        unfold L0C1StateMem
        rw [← l0c1StMem_join_obbtDual stPtr stE errC stE.cert.tmp_lo thi]
        dsimp only [Rpost] at hm'; unfold Shield at hm'; fperm hm'
      have htfEL : sbE.tileF64Ws.length = 128 := hwfE.2.2.2.2.2.2.2.2.2.1
      clear hmE hm1 hmJ
      sym =>
        fsteps_nogrp
        fcall hMulHi; rename_i mul2Gap hMul2Gap
        fsteps_nogrp
        fcall hSqrtHi; rename_i rHi hRHi
        fsteps_nogrp
        · tactic =>
            have hrF : f64IsFinite rHi = true :=
              (f64IsFinite_iff_expMask rHi).mpr (by assumption)
            obtain ⟨hmulF, _, hrNN, hmulSq⟩ := hRHi hrF
            obtain ⟨_, _, h2gLe⟩ := hMul2Gap hmulF
            change f64ValRat 0x4000000000000000#64 *
              f64ValRat (sbE.tileF64Ws[1]'(htfEL ▸ d_true rfl)) ≤ f64ValRat mul2Gap at h2gLe
            rw [f64ValRat_two,
              getElem_eq_getD sbE.tileF64Ws 0#64 (i := 1) (htfEL ▸ d_true rfl) rfl] at h2gLe
            let cOk := { stE.cert with tmp_hi := rHi }
            let stOk := { stE with cert := cOk }
            have hPtOk : L0C1PtEq stOk st0 :=
              l0c1PtEq_trans (l0c1PtEq_refl stE) (l0c1PtEq_trans hPtE hPtSelf)
            refine hQ true stOk sbE _ hPtOk hplE hspE (htcE.trans htc0)
              hcpE hlcE hmdE hphE hpbE hsaE hsmE hwfE
              (hPackE stE.cert.err_code rHi _ (by fperm)) ?_
            intro _
            refine ⟨by rw [hcnhE, hcnoE]; exact hCnJ, hrF, hrNN, hthFin, ?_, ?_⟩
            · intro j; rw [hClgPres (P.p + j.val) (Nat.le_add_right P.p j.val)]
              exact hScanJ.1 j j.isLt
            · intro β hfeas hObjLe
              have hsph := obbt_root_eval_dual_sphere hVP hfeas hmu0 hfitBd
                (fun j => by rw [hcjE]; exact (hScanJ.2 j j.isLt).2) hEvalPost
              have hgapLe := hEvalPost.2.2.2.1
              let lam0V : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
              have h1 : 2 * (unifiedL0Obj P lam0V β - f64ValRat stE.cert.D_lo) ≤
                  2 * f64ValRat (sbE.tileF64Ws.getD 1 0#64) := by grind
              exact Rat.le_trans hsph (Rat.le_trans h1 (Rat.le_trans h2gLe hmulSq))
        · tactic =>
            let cE := { stE.cert with err_code := 5#64 }
            let stEr := { stE with cert := cE }
            have hPtEr : L0C1PtEq stEr st0 :=
              l0c1PtEq_trans (l0c1PtEq_refl stE) (l0c1PtEq_trans hPtE hPtSelf)
            exact hQ false stEr sbE _ hPtEr hplE hspE (htcE.trans htc0)
              hcpE hlcE hmdE hphE hpbE hsaE hsmE hwfE
              (hPackE 5#64 stE.cert.tmp_hi _ (by fperm)) (fun h => nomatch h)

private theorem obbt_dual_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    (hEval : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    {probPtr lam0Ptr compPtr thPtr muB stPtr dualFit ctHi tauHi ttLo ttHi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs thWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr thPtr lam0Ws compWs thWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlamL : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hthL : thWs.length = P.n)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplM : st0.poolLen = st0.poolM) (hsp1 : st0.sp = 1#64)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htc0 : st0.tileCnt = 0#64) (hmuF : f64IsFinite muB = true) (hmu0 : 0 ≤ f64ValRat muB)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hpCutF : f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true)
    (hsa0 : ∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8)
    (hsm0 : sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hVP : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlamFin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hthFin : ∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true)
    (hdfF : f64IsFinite dualFit = true)
    (hfitBd : f64ValRat dualFit ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)))
    (hctLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hm2 : obbtDualMem probPtr stPtr st0.cert.err_code ttLo ttHi ps pb st0
      sb0.colNormHiWs sb0.tileF64Ws sb0.tileClGWs sb0.cjWs sb0.colNormOkBs
      (Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs))
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pTmpBeta sb0.tmpBetaWs))
      R m2)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        f64IsFinite st'.cert.tmp_hi = true ∧ 0 ≤ f64ValRat st'.cert.tmp_hi ∧
        (∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        (∀ j : Fin P.p,
          f64IsFinite (sb'.tileClGWs.getD (P.p + j.val) 0#64) = true ∧
          f64ValRat (sb'.tileClGWs.getD (P.p + j.val) 0#64) ≤ dot (P.col j) θ) ∧
        (∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
          normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq (f64ValRat st'.cert.tmp_hi))) →
      Q (ok, ()) m') :
    wp Γ Q X (obbtDualLoopSub probPtr lam0Ptr compPtr thPtr muB stPtr ps.n ps.p dualFit ctHi)
      m2 := by
  unfold obbtDualLoopSub
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hnLt58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl)
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hPtSelf := l0c1PtEq_refl st0
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  let RprobRest : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR := fun mR hmR => (hRo mR hmR).2.2
  have hPackProb : ∀ m',
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest) m' ↔
      L0C1ProbMem probPtr ps pb m' := by
    intro m'; unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords
    dsimp only [RprobRest]; unfold Shield; sep_perm!
  have hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf clg cj : List (BitVec 64))
      (cnOk : List (BitVec 8)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 →
      clg.length = 16 * P.p → cj.length = P.p →
      obbtDualMem probPtr stPtr errC tlo thi ps pb st0 cnHi tf clg cj cnOk RprobRest RsbSh R m' →
      Q (false, ()) m' := by
    intro errC tlo thi cnHi tf clg cj cnOk m' h1 h2 h3 h4 h5 hm'
    let cE := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }
    let sbE :=
      { sb0 with
        colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
        tileClGWs := clg, cjWs := cj }
    exact hQ false { st0 with cert := cE } sbE m' hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl rfl rfl
      (obbtDual_mk_wf hsbWf h1 h2 h3 h4 h5) (obbtDual_pack_all hm') (fun h => nomatch h)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mJ =>
      ∃ (tloJ thiJ : BitVec 64) (cnHiJ clgJ cjJ : List (BitVec 64)) (cnOkJ : List (BitVec 8)),
        obbtDualMem probPtr stPtr st0.cert.err_code tloJ thiJ ps pb st0
          cnHiJ sb0.tileF64Ws clgJ cjJ cnOkJ RprobRest RsbSh R mJ ∧
        cnHiJ.length = P.p ∧ cnOkJ.length = bwenAlign8 P.p ∧
        clgJ.length = 16 * P.p ∧ cjJ.length = P.p ∧ jBV.toNat ≤ P.p ∧
        ColNormCacheOk P pb cnHiJ cnOkJ ∧ ObbtDualScanInv P θ jBV.toNat clgJ cjJ)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by sym => fsteps; tactic =>
      exact ⟨ttLo, ttHi, sb0.colNormHiWs, sb0.tileClGWs, sb0.cjWs, sb0.colNormOkBs,
        hm2, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
        hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.zero_le _, hCn0,
        ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    (fun J1 (jBV, ()) mJ ⟨tloJ, thiJ, cnHiJ, clgJ, cjJ, cnOkJ, hmJ,
      hcnHiJL, hcnOkJL, hclgJL, hcjJL, hjLe, hCnJ, hScanJ⟩ ih => ?_)
  by_cases hjDone : P.p ≤ jBV.toNat
  · have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
    rw [hjEq] at hScanJ
    sym =>
      fstep; fstep; fstep
      ftactic =>
        fsplit_wp (obbt_dual_post_loop_wp hMulHi hSqrtHi hEval hRo hVal hlamL hcompL hsbWf hStrEq
          hKLe hM1 hMM hplM hsp1 hmd1 hmdLe htc0 hmuF hmu0 hpCutF hsa0 hsm0 hVP hlamFin hthFin
          hdfF hfitBd hcnHiJL hcnOkJL hclgJL hcjJL hCnJ hScanJ hmJ hQ)
  · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
    have hjLtM : jBV.toNat < l0c1MaxP := Nat.lt_of_lt_of_le hjLt hpM
    have hj1 := bv64_add1_toNat jBV (Nat.lt_trans (Nat.succ_lt_succ hjLtM) (d_true rfl))
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
    let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
    have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
    have hPAddJ : (ps.p + jBV).toNat = P.p + jBV.toNat := by
      rw [BitVec.toNat_add, hPp,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hpM (Nat.le_of_lt hjLtM))
          (d_true rfl))]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group
          (fun () m1 =>
            ∃ (tlo1 thi1 : BitVec 64) (cnHi1 : List (BitVec 64)) (cnOk1 : List (BitVec 8)),
              obbtDualMem probPtr stPtr st0.cert.err_code tlo1 thi1 ps pb st0
                cnHi1 sb0.tileF64Ws clgJ cjJ cnOk1 RprobRest RsbSh R m1 ∧
              cnHi1.length = P.p ∧ cnOk1.length = bwenAlign8 P.p ∧
              ColNormCacheOk P pb cnHi1 cnOk1 ∧ cnOk1.getD jBV.toNat 0#8 ≠ 0#8)
          (fun _ () m1 ⟨tlo1, thi1, cnHi1, cnOk1, hm1, hcnHiL, hcnOkL, hCn1, hOkJ⟩ => ?_)
          (fun Jc hJc => ?_)
        · obtain ⟨_, hcnJNN, hxJFin, hcnJNorm⟩ := hCn1 jF hOkJ
          let cnJ := cnHi1.getD jBV.toNat 0#64
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i prodErr hProdErr
            fsteps_nogrp
            fcall hAddHi; rename_i errHi hErrHi
            fsteps_nogrp
            ftactic =>
              have hcnEq : cnHi1[jBV.toNat]'(hcnHiL ▸ hjLt) = cnJ :=
                getElem_eq_getD cnHi1 0#64 (hcnHiL ▸ hjLt) rfl
              have herrBd : f64IsFinite errHi = true →
                  f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) +
                    f64ValRat st0.etaN ≤ f64ValRat errHi := by
                intro herrF
                obtain ⟨hprodF, _, haddLe⟩ := hErrHi herrF
                obtain ⟨_, _, hmulLe⟩ := hProdErr hprodF
                rw [hcnEq] at hmulLe; exact obbt_cs_err_hi_bound hcnJNN hctLe hmulLe haddLe
              let RdotN : Mem 64 → Prop :=
                array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                RprobRest ⋆ obbtDualNoTmp stPtr st0 st0.cert.err_code ⋆
                array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG clgJ ⋆
                array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
              refine head_wp_call
                (vs := (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi,
                  stPtr + 40#64, stPtr + 48#64, ())) rfl
                (hDotNorm (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi,
                  stPtr + 40#64, stPtr + 48#64, ()) m1 _ X
                  ⟨xCol, thWs, tlo1, thi1, RdotN,
                    by dsimp only [RdotN, obbtDualNoTmp]; fperm hm1,
                    fun mR hmR => ⟨by
                      dsimp only [RdotN] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                      exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                        ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                        (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                         array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                           (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ array64 ps.pY pb.yWs ⋆
                        RprobRest ⋆ obbtDualNoTmp stPtr st0 st0.cert.err_code ⋆
                        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG clgJ ⋆
                        array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R, fperm% hmR⟩,
                      lift_ro_from_R (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
                        array64 ps.pY pb.yWs ⋆ RprobRest ⋆
                        obbtDualNoTmp stPtr st0 st0.cert.err_code ⋆
                        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG clgJ ⋆
                        array64 st0.pCjBuf cjJ ⋆ RsbSh)
                        (by dsimp only [RdotN] at hmR; fperm hmR) hThRo⟩,
                    hxColL.trans hPn.symm, hthL.trans hPn.symm, hnLt58,
                    fun okD dLo dHi mD hmD hokD => ?_⟩)
              have hmD' : obbtDualMem probPtr stPtr st0.cert.err_code dLo dHi ps pb st0
                  cnHi1 sb0.tileF64Ws clgJ cjJ cnOk1 RprobRest RsbSh R mD := by
                dsimp only [obbtDualMem, RdotN] at hmD ⊢
                rw [obbtDualCells_split_tmp]; fperm hmD
              clear hmD
              cases okD
              · sym => fsteps; tactic =>
                  exact hErrRet 5#64 dLo dHi cnHi1 sb0.tileF64Ws clgJ cjJ cnOk1 _
                    hcnHiL hcnOkL hsbWf.2.2.2.2.2.2.2.2.2.1 hclgJL hcjJL (by fperm)
              obtain ⟨hdLoF, _, _, _, hposD, herrFPos⟩ := hokD rfl
              have hEnc := obbt_dot_norm_enc hVal hPn hxJFin hCs hcnJNN hcnJNorm
                htau0 htauNorm herrBd herrFPos hposD
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pkClg hpkClg _ hmClg
                  let clg1 := clgJ.set (P.p + jBV.toNat) dLo
                  have hpkClgEq : pkClg = clg1 := by rw [hpkClg, hPp, Nat.add_comm]
                  rw [hpkClgEq] at hmClg
                  let Rconj : Mem 64 → Prop :=
                    Shield (obbtDualCells stPtr st0 st0.cert.err_code dLo dHi) ⋆
                    array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG clg1 ⋆
                    array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
                  refine head_wp_call (vs := (probPtr, jBV, dLo, dHi, ())) rfl
                    (hConj (probPtr, jBV, dLo, dHi, ()) _ _ X
                      ⟨ps, pb, P, Rconj, hjLt,
                        obbtDual_to_conj (P1 := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX,
                            ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest)
                          (by dsimp only [Rconj]; unfold Shield; fperm hmClg)
                          (fun m1' h => (hPackProb m1').mp h),
                        hVal, fun cj hCjPost => ?_⟩)
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
                    · tactic =>
                        have hcjF : f64IsFinite cj = true :=
                          (f64IsFinite_iff_expMask cj).mpr (by assumption)
                        obtain ⟨_, _, hCjBd⟩ := hCjPost hcjF
                        refine ⟨dLo, dHi, cnHi1, clg1, cjJ.set jBV.toNat cj, cnOk1,
                          by fperm!, hcnHiL, hcnOkL, by simp [clg1, hclgJL],
                          by simp [hcjJL], hj1 ▸ hjLt, hCn1, ?_⟩
                        rw [hj1]
                        exact obbtDualScanInv_step hjLt hclgJL hcjJL hScanJ hdLoF hEnc.1 hcjF
                          (fun z hlo hhi => hCjBd _ z hEnc.1 hEnc.2 hlo hhi)
                    · tactic =>
                        exact hErrRet 4#64 dLo dHi cnHi1 sb0.tileF64Ws clg1 cjJ cnOk1 _
                          hcnHiL hcnOkL hsbWf.2.2.2.2.2.2.2.2.2.1
                          (by simp [clg1, hclgJL]) hcjJL (by fperm)
        · sym =>
            fsteps_nogrp
            · ftactic =>
                let RnormJ : Mem 64 → Prop :=
                  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆
                  (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                   array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                     (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆
                  array64 ps.pY pb.yWs ⋆ RprobRest ⋆ obbtDualNoTmp stPtr st0 st0.cert.err_code ⋆
                  array64 st0.pColNormHi cnHiJ ⋆ array (t := i8) st0.pColNormOk cnOkJ ⋆
                  array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG clgJ ⋆
                  array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
                have hmNormPre : (cell64 (stPtr + 40#64) tloJ ⋆ cell64 (stPtr + 48#64) thiJ ⋆
                    array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ RnormJ) mJ := by
                  rw [hXColSplit] at hmJ
                  dsimp only [xCol, RnormJ, obbtDualNoTmp]; fperm hmJ
                refine head_wp_call
                  (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
                  (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mJ _ X
                    ⟨xCol, tloJ, thiJ, RnormJ, hmNormPre, hxColL.trans hPn.symm, hnLt58,
                      fun okN nLo nHi mN hmN hokN => ?_⟩)
                have hmN' : obbtDualMem probPtr stPtr st0.cert.err_code nLo nHi ps pb st0
                    cnHiJ sb0.tileF64Ws clgJ cjJ cnOkJ RprobRest RsbSh R mN := by
                  dsimp only [obbtDualMem, RnormJ, xCol] at hmN ⊢
                  rw [hXColSplit, obbtDualCells_split_tmp]; fperm hmN
                clear hmN hmNormPre
                cases okN
                · sym => fsteps; tactic =>
                    exact hErrRet 1#64 nLo nHi cnHiJ sb0.tileF64Ws clgJ cjJ cnOkJ _
                      hcnHiJL hcnOkJL hsbWf.2.2.2.2.2.2.2.2.2.1 hclgJL hcjJL (by fperm)
                obtain ⟨_, _, _, hxColFin, _, hNormGe⟩ := hokN rfl
                sym =>
                  fsteps_nogrp
                  fcall hSqrtHi; rename_i cnHi hCnHi
                  fsteps_nogrp
                  · tactic =>
                      have hcnF : f64IsFinite cnHi = true :=
                        (f64IsFinite_iff_expMask cnHi).mpr (by assumption)
                      obtain ⟨_, _, hcnNN, hcnSq⟩ := hCnHi hcnF
                      have hxAllFin : ∀ i : Fin P.n,
                          f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true := by
                        intro i; have h := hxColFin ⟨i.val, hPn.symm ▸ i.isLt⟩
                        dsimp only [xCol] at h; rw [col_take_getD i.isLt] at h; exact h
                      have hColNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi) := by
                        have hEq : normSq (fun i : Fin ps.n.toNat =>
                            f64ValRat (xCol.getD i.val 0#64)) = normSq (P.col jF) := by
                          unfold normSq UnifiedProb.col
                          have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                              finSum (fun i : Fin n' => ratSq (f64ValRat (xCol.getD i.val 0#64))) =
                              finSum (fun i : Fin P.n => ratSq (P.X i jF)) := by
                            intro n' hnE; subst hnE; refine finSum_congr fun i => ?_
                            dsimp only [xCol]
                            rw [col_take_getD i.isLt, hVal.hxVal i jF (hxAllFin i)]
                          exact hfn ps.n.toNat hPn
                        rw [hEq] at hNormGe; exact Rat.le_trans hNormGe hcnSq
                      have hjOk : jBV.toNat < cnOkJ.length :=
                        hcnOkJL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP
                      refine ⟨nLo, nHi, cnHiJ.set jBV.toNat cnHi, cnOkJ.set jBV.toNat 1#8,
                        by subst_vars; fperm!, by simp [hcnHiJL], by simp [hcnOkJL], ?_, ?_⟩
                      · intro k hok
                        rw [list_set_getD_eq _ _ _ _ _ hjOk] at hok
                        rw [list_set_getD_eq _ _ _ _ _ (hcnHiJL ▸ hjLt)]
                        by_cases hkj : k.val = jBV.toNat
                        · have hkf : k = jF := Fin.ext hkj; subst hkf
                          simp only [jF, ↓reduceIte]; exact ⟨hcnF, hcnNN, hxAllFin, hColNorm⟩
                        · simp only [hkj, ↓reduceIte] at hok ⊢; exact hCnJ k hok
                      · rw [list_set_getD_eq _ _ _ _ _ hjOk]; simp only [↓reduceIte]; decide
                  · tactic =>
                      exact hErrRet 1#64 nLo nHi cnHiJ sb0.tileF64Ws clgJ cjJ cnOkJ _
                        hcnHiJL hcnOkJL hsbWf.2.2.2.2.2.2.2.2.2.1 hclgJL hcjJL (by fperm)
            · tactic =>
                have hne : cnOkJ.getD jBV.toNat 0#8 ≠ 0#8 := by
                  rw [← getElem_eq_getD cnOkJ 0#8 (hcnOkJL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP) rfl]
                  exact bv8_ne_of_setWidth32_ne (by assumption)
                exact ⟨tloJ, thiJ, cnHiJ, cnOkJ, hmJ, hcnHiJL, hcnOkJL, hCnJ, hne⟩

public theorem l0c1_obbt_dual_radius_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    (hEval : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec) :
    ∀ xs m Q X, l0c1ObbtDualRadiusSpec xs m Q X →
      Func.wp Γ l0c1_obbt_dual_radius_body xs m Q X := by
  intro ⟨probPtr, lam0Ptr, compPtr, thPtr, muB, stPtr, ⟨⟩⟩ m Q X
    ⟨ps, pb, P, lam0Ws, compWs, thWs, st0, sb0, R, hm, hRo, hVal, hlamL, hcompL, hthL,
      hsbWf, hStrEq, hKLe, hM1, hMM, hplM, hsp1, hmd1, hmdLe, htc0, hmuF, hmu0, hCs, hCn0,
      hpCutF, hsa0, hsm0, ⟨hVP, hlamFin⟩, hQ⟩
  unfold Func.wp l0c1_obbt_dual_radius_body
  have hPn := hVal.hn; have hnM := hVal.hnM
  have hnLt58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl)
  have hPtSelf := l0c1PtEq_refl st0
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  let RprobRest : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR := fun mR hmR => (hRo mR hmR).2.2
  have hErrRet : ∀ (errC tlo thi : BitVec 64) (m' : Mem 64),
      obbtDualMem probPtr stPtr errC tlo thi ps pb st0
        sb0.colNormHiWs sb0.tileF64Ws sb0.tileClGWs sb0.cjWs sb0.colNormOkBs
        RprobRest RsbSh R m' → Q (false, ()) m' := by
    intro errC tlo thi m' hm'
    let cE := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }
    exact hQ false { st0 with cert := cE } sb0 m' hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl rfl rfl
      hsbWf (obbtDual_pack_all hm') (fun h => nomatch h)
  have hmU : obbtDualMem probPtr stPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
      ps pb st0 sb0.colNormHiWs sb0.tileF64Ws sb0.tileClGWs sb0.cjWs sb0.colNormOkBs
      RprobRest RsbSh R m := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_obbtDual] at hm
    dsimp only [obbtDualMem, RprobRest, RsbSh]; unfold Shield; fperm hm
  clear hm
  let Rmid : Mem 64 → Prop :=
    Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      obbtDualNoTmp stPtr st0 st0.cert.err_code ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh)
  let Rdot : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ Rmid ⋆ R
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (ps.pY, thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
        (hDot (ps.pY, thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m _ X
          ⟨pb.yWs, thWs, st0.cert.tmp_lo, st0.cert.tmp_hi, Rdot,
            by dsimp only [Rdot, Rmid, obbtDualNoTmp]; unfold Shield; fperm hmU,
            fun mR hmR => ⟨⟨Rmid ⋆ R, by dsimp only [Rdot] at hmR; fperm hmR⟩,
              lift_ro_from_R (P := array64 ps.pY pb.yWs ⋆ Rmid)
                (by dsimp only [Rdot] at hmR; fperm hmR) hThRo⟩,
            by rw [hVal.hyL, hPn], hthL.trans hPn.symm, hnLt58,
            fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
      cases ok1
      · have hm1' : obbtDualMem probPtr stPtr st0.cert.err_code ytLo ytHi ps pb st0
            sb0.colNormHiWs sb0.tileF64Ws sb0.tileClGWs sb0.cjWs sb0.colNormOkBs
            RprobRest RsbSh R m1 := by
          dsimp only [obbtDualMem, Rdot, Rmid] at hm1 ⊢; unfold Shield at hm1
          rw [obbtDualCells_split_tmp]; fperm hm1
        clear hm1; sym => fsteps; tactic => exact hErrRet 5#64 ytLo ytHi _ (by fperm)
      obtain ⟨_, _, _, hytLe, _⟩ := hok1 rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          obtain ⟨Pth, hm1Norm, hRejTh⟩ := norm_ro_split
            (A := cell64 (stPtr + 40#64) ytLo ⋆ cell64 (stPtr + 48#64) ytHi ⋆
              array64 ps.pY pb.yWs ⋆ Rmid)
            (R := R) (ptr := thPtr) (ws := thWs) (m := m1)
            (by dsimp only [Rdot] at hm1; fperm hm1) hThRo
          let Rnorm : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ Rmid ⋆ Pth
          refine head_wp_call (vs := (thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
            (hNorm (thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m1 _ X
              ⟨thWs, ytLo, ytHi, Rnorm, by dsimp only [Rnorm]; fperm hm1Norm,
                hthL.trans hPn.symm, hnLt58,
                fun ok2 ttLo ttHi m2 hm2Raw hok2 => ?_⟩)
          have hm2' : obbtDualMem probPtr stPtr st0.cert.err_code ttLo ttHi ps pb st0
              sb0.colNormHiWs sb0.tileF64Ws sb0.tileClGWs sb0.cjWs sb0.colNormOkBs
              RprobRest RsbSh R m2 := by
            have h2 := hRejTh (cell64 (stPtr + 40#64) ttLo ⋆ cell64 (stPtr + 48#64) ttHi ⋆
                array64 ps.pY pb.yWs ⋆ Rmid) m2
              (by dsimp only [Rnorm] at hm2Raw; fperm hm2Raw)
            dsimp only [obbtDualMem, Rmid] at h2 ⊢; unfold Shield at h2
            rw [obbtDualCells_split_tmp]; fperm h2
          clear hm2Raw hm1 hm1Norm hRejTh
          cases ok2
          · sym => fsteps; tactic => exact hErrRet 5#64 ttLo ttHi _ (by fperm)
          obtain ⟨_, _, _, hthAllFin, _, httGe⟩ := hok2 rfl
          have hthFin : ∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true :=
            fun i => hthAllFin ⟨i.val, hPn.symm ▸ i.isLt⟩
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i halfTt hHalfTt
            fsteps_nogrp
            fcall hSubLo; rename_i dualFit hDualFit
            fsteps_nogrp
            fcall hSqrtHi; rename_i tauHi hTauHi
            fsteps_nogrp
            fcall hMulHi; rename_i ctHi hCtHi
            fsteps_nogrp
            fstep
            ftactic =>
              have hErrJoin : J () m2 := by
                apply hJ () m2
                sym => fsteps; tactic => exact hErrRet 5#64 ttLo ttHi _ (by fperm)
              clear hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hdfF : f64IsFinite dualFit = true :=
                    (f64IsFinite_iff_expMask dualFit).mpr (by assumption)
                  have hctF : f64IsFinite ctHi = true :=
                    (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
                  obtain ⟨_, hhalfF, hdfLe⟩ := hDualFit hdfF
                  obtain ⟨_, _, hhalfLe⟩ := hHalfTt hhalfF
                  obtain ⟨_, htauF, hctLe⟩ := hCtHi hctF
                  obtain ⟨_, _, htau0, htauSq⟩ := hTauHi htauF
                  have hytDotEq : dot (fun i : Fin ps.n.toNat =>
                        f64ValRat (pb.yWs.getD i.val 0#64))
                      (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) = dot P.y θ := by
                    have hf : ∀ (n' : Nat) (hE : n' = P.n),
                        dot (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64))
                          (fun i : Fin n' => f64ValRat (thWs.getD i.val 0#64)) = dot P.y θ := by
                      intro n' hE; subst hE; unfold dot
                      refine finSum_congr fun i => by dsimp only; rw [(hVal.hyFin i).2]
                    exact hf ps.n.toNat hPn
                  have httNormEq : normSq (fun i : Fin ps.n.toNat =>
                      f64ValRat (thWs.getD i.val 0#64)) = normSq θ := by
                    have hf : ∀ (n' : Nat) (hE : n' = P.n),
                        normSq (fun i : Fin n' => f64ValRat (thWs.getD i.val 0#64)) = normSq θ := by
                      intro n' hE; subst hE; rfl
                    exact hf ps.n.toNat hPn
                  rw [hytDotEq] at hytLe; rw [httNormEq] at httGe
                  have hfitBd : f64ValRat dualFit ≤ dot P.y θ - (1 / 2) * normSq θ := by
                    change f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi ≤
                      f64ValRat halfTt at hhalfLe
                    rw [f64ValRat_half] at hhalfLe; grind
                  have htauNorm : normSq θ ≤ ratSq (f64ValRat tauHi) := Rat.le_trans httGe htauSq
                  fsplit_wp (obbt_dual_loop_wp hAddHi hMulHi hSqrtHi hNorm hDotNorm hConj hEval
                    hRo hVal hlamL hcompL hthL hsbWf hStrEq hKLe hM1 hMM hplM hsp1 hmd1 hmdLe
                    htc0 hmuF hmu0 hCs hCn0 hpCutF hsa0 hsm0 hVP hlamFin hthFin hdfF hfitBd
                    hctLe htau0 htauNorm hm2' hQ)

#assert_std3 l0c1_obbt_dual_radius_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
