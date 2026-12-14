/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.McFillCj`: WP Proof for `l0c1_mc_fill_cj` (`<= std3`)

Verifies `l0c1_mc_fill_cj` (`bwen_l0_card_checker.h:1066-1115`):
1. Lazy `col_norm_ok[j]` cache population (`iv_norm2_sq_f64` + `f64_sqrt_hi` → `ColNormCacheOk`).
2. Batched 4-cut AVX2 `v4f64` FMA dot loop (`l0c1_dot4_tile`) + scalar tail (`iv_dot_norm_f64`)
   with unified Cauchy-Schwarz enclosure `v_lo ≤ (X^T θ_t)_j ≤ v_hi`.
3. Per-cut `l0c1_coord_conj_hi` accumulation weighted by exact `2^48` dyadic simplex weights
   `tile_f64[64 + t]`, establishing `CachedDualBound` via `cachedDualBound_of_kelley_multicut`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.McFillCj

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: BitVec, `i8` Row Slicing, CS Enclosure, & Kelley Sum Invariants -/

private theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

private theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h1; omega

private theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun hab => h (by rw [hab])

private theorem rat_abs_sub_le {a b e : Rat} (h : Rat.abs (a - b) ≤ e) :
    a - e ≤ b ∧ b ≤ a + e := by
  unfold Rat.abs at h; split at h <;> grind

private theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : r * stride + stride = (r + 1) * stride := (Nat.succ_mul r stride).symm
  have h2 : (r + 1) * stride ≤ rows * stride := Nat.mul_le_mul_right stride hr
  omega

private theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem mc_dot_norm_enc {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {jF : Fin P.p} {tN : Nat} {cnJ tauHi errHi dLo dHi : BitVec 64}
    (hVal : ValidatedL0C1Prob ps pb P) (hPn : ps.n.toNat = P.n)
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n + i.val) 0#64) = true)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) ≤ ratSq (f64ValRat tauHi))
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
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (ps.n.toNat : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((ps.n.toNat : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        f64ValRat dLo ≤ dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat =>
            f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat =>
            f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ≤
          f64ValRat dHi) :
    f64ValRat dLo ≤ P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ≤ f64ValRat dHi := by
  have hn1 := hVal.hn1
  have herrF : f64IsFinite errHi = true := herrFPos (by omega)
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  let θt : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)
  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
      let aV : RVec n' := fun i =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)
      let bV : RVec n' := fun i =>
        f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)
      normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
      dot aV bV = P.xtVec θt jF := by
    intro n' hnE; subst hnE
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) = P.col jF :=
      funext fun i => by rw [col_take_getD i.isLt, hVal.hxVal i jF (hxJFin i)]; rfl
    have hbE : (fun i : Fin P.n =>
        f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) = θt :=
      funext fun i => by rw [col_take_getD i.isLt]
    dsimp only; rw [hxE, hbE]; exact ⟨hcnJNorm, htauNorm, rfl⟩
  obtain ⟨hcaN', hcbN', hdotE⟩ := hfn ps.n.toNat hPn
  have hres := hposD (by omega) cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
    hcnJNN htau0 hcaN' hcbN' (by rw [hPn]; exact hnu) hden hdenP hcoeff
    (by rw [hPn]; exact heta) (herrBd herrF)
  rwa [hdotE] at hres

private theorem mc_dot4_batch_slot_ok {P : UnifiedProb} {pb : L0C1ProbBufs} {sb0 : L0C1Bufs}
    {n' t0 t : Nat} {jF : Fin P.p} {out' : List (BitVec 64)}
    (hPn : n' = P.n) (htLo : t0 ≤ t) (htHi : t < t0 + 4)
    (hDot4Post : ∀ k : Fin 4, f64IsFinite (out'.getD k.val 0#64) = true →
      (∀ i : Fin n',
        f64IsFinite (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite ((match k.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64) = true) ∧
      ∀ ca cb nuHi denLo coeffHi etaN errHi : BitVec 64,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin n' =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin n' => f64ValRat ((match k.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (n' : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((n' : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        Rat.abs (f64ValRat (out'.getD k.val 0#64) -
          dot (fun i : Fin n' =>
              f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
            (fun i : Fin n' => f64ValRat ((match k.val with
              | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
              | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
              | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
              | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64))) ≤
          f64ValRat errHi) :
    Dot4SlotOk P pb sb0 jF t (out'.getD (t - t0) 0#64) := by
  let k4 : Fin 4 := ⟨t - t0, by omega⟩
  dsimp only [Dot4SlotOk]
  intro hsF ca cb nuHi denLo coeffHi etaN errHi hca0 hcb0 hcaN hcbN hnu hden hdenP hco heta herr
  have hpost := (hDot4Post k4 hsF).2 ca cb nuHi denLo coeffHi etaN errHi hca0 hcb0
  have hfn : ∀ (m : Nat) (hm : m = P.n),
      (normSq (fun i : Fin m =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
        ratSq (f64ValRat ca) →
       normSq (fun i : Fin m => f64ValRat ((match k4.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) ≤
        ratSq (f64ValRat cb) →
       Rat.abs (f64ValRat (out'.getD k4.val 0#64) -
         dot (fun i : Fin m =>
             f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
           (fun i : Fin m => f64ValRat ((match k4.val with
             | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
             | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
             | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
             | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64))) ≤
         f64ValRat errHi) →
      Rat.abs (f64ValRat (out'.getD k4.val 0#64) -
        dot (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64))
          (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64))) ≤
        f64ValRat errHi := by
    intro m hm; subst hm; intro hUse
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) =
        (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) :=
      funext fun i => by rw [col_take_getD i.isLt]
    have hk4Eq : k4.val = t - t0 := rfl
    have hbE : (fun i : Fin P.n => f64ValRat ((match k4.val with
        | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
        | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
        | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
        | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) =
        (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)) := by
      funext i
      have hd : k4.val = 0 ∨ k4.val = 1 ∨ k4.val = 2 ∨ k4.val = 3 := by omega
      rcases hd with h | h | h | h
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 by omega]
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 + 1 by omega]
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 + 2 by omega]
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 + 3 by omega]
    rw [hxE, hbE] at hUse; exact hUse hcaN hcbN
  exact hfn n' hPn fun h1 h2 =>
    hpost h1 h2 (by rw [hPn]; exact hnu) hden hdenP hco (by rw [hPn]; exact heta) herr

private theorem mc_dot4_v_enc {P : UnifiedProb} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {jF : Fin P.p} {tN : Nat}
    {cnJ tauHi errHi sBit vLo vHi : BitVec 64}
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) = P.col jF)
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) ≤ ratSq (f64ValRat tauHi))
    (hSlot : Dot4SlotOk P pb sb0 jF tN sBit)
    (hsF : f64IsFinite sBit = true) (herrF : f64IsFinite errHi = true)
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (hVLo : f64IsFinite vLo = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat vLo ≤ f64ValRat sBit - f64ValRat errHi)
    (hVHi : f64IsFinite vHi = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat sBit + f64ValRat errHi ≤ f64ValRat vHi)
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true) :
    f64ValRat vLo ≤ P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ≤ f64ValRat vHi := by
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  have habs := hSlot hsF cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN errHi
    hcnJNN htau0 (by rw [hxVecEq]; exact hcnJNorm) htauNorm
    hnu hden hdenP hcoeff heta (herrBd herrF)
  rw [hxVecEq] at habs
  obtain ⟨_, _, hloLe⟩ := hVLo hvLoF
  obtain ⟨_, _, hhiGe⟩ := hVHi hvHiF
  have habs2 := rat_abs_sub_le habs
  exact ⟨Rat.le_trans hloLe habs2.1, Rat.le_trans habs2.2 hhiGe⟩

/-- Per-cut accumulation invariant inside the `while (t < T)` loop for coordinate `jF`. -/
private def McCutSumInv (P : UnifiedProb) (T : Nat) (w : Fin T → Rat) (θ : Fin T → RVec P.n)
    (jF : Fin P.p) (tLim : Nat) (barC : BitVec 64) : Prop :=
  f64IsFinite barC = true ∧
  ∃ cT : Fin T → Rat,
    (∀ s : Fin T, s.val < tLim → ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z →
      P.xtVec (θ s) jF * z ≤ P.penCoord jF z + cT s) ∧
    rangeSum 0 tLim (fun s : Fin T => w s * cT s) ≤ f64ValRat barC

private theorem mcCutSumInv_init (P : UnifiedProb) (T : Nat) (w : Fin T → Rat)
    (θ : Fin T → RVec P.n) (jF : Fin P.p) :
    McCutSumInv P T w θ jF 0 0#64 := by
  refine ⟨by decide, fun _ => 0, fun _ h => by omega, ?_⟩
  unfold rangeSum
  have hz : (fun s : Fin T => if (0 ≤ s.val ∧ s.val < 0) then w s * 0 else 0) = fun _ => 0 :=
    funext fun _ => by simp
  rw [hz, finSum_zero, f64ValRat_zero]; exact Rat.le_refl

private theorem mcCutSumInv_step {P : UnifiedProb} {T t : Nat} {w : Fin T → Rat}
    {θ : Fin T → RVec P.n} {jF : Fin P.p} {barC prodT barCN cjT : BitVec 64}
    (ht : t < T) (hprev : McCutSumInv P T w θ jF t barC)
    (hCjBd : ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z →
      P.xtVec (θ ⟨t, ht⟩) jF * z ≤ P.penCoord jF z + f64ValRat cjT)
    (hbarNF : f64IsFinite barCN = true)
    (hAdd : f64IsFinite barCN = true → f64IsFinite barC = true ∧ f64IsFinite prodT = true ∧
      f64ValRat barC + f64ValRat prodT ≤ f64ValRat barCN)
    (hMul : f64IsFinite prodT = true → w ⟨t, ht⟩ * f64ValRat cjT ≤ f64ValRat prodT) :
    McCutSumInv P T w θ jF (t + 1) barCN := by
  rcases hprev with ⟨_, cT, hcT, hsum⟩
  obtain ⟨_, hprodF, haddLe⟩ := hAdd hbarNF
  have hmulLe := hMul hprodF
  let cT' : Fin T → Rat := fun s => if s.val = t then f64ValRat cjT else cT s
  refine ⟨hbarNF, cT', fun s hs => ?_, ?_⟩
  · by_cases hst : s.val = t
    · have hsf : s = ⟨t, ht⟩ := Fin.ext hst; subst hsf
      dsimp only [cT']; simp only [↓reduceIte]; exact hCjBd
    · dsimp only [cT']; simp only [hst, ↓reduceIte]; exact hcT s (by omega)
  · rw [rangeSum_step (Nat.zero_le t) ht]
    rw [rangeSum_congr_lt (g := fun s : Fin T => w s * cT s) (fun s hs => by
      dsimp only [cT']; simp [show s.val ≠ t by omega])]
    dsimp only [cT']; simp only [↓reduceIte]; grind

private theorem mcCutSumInv_done {P : UnifiedProb} {T : Nat} {w : Fin T → Rat}
    {θ : Fin T → RVec P.n} {jF : Fin P.p} {barC : BitVec 64}
    (h : McCutSumInv P T w θ jF T barC) :
    f64IsFinite barC = true ∧
    ∃ cT : Fin T → Rat,
      (∀ t : Fin T, ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z →
        P.xtVec (θ t) jF * z ≤ P.penCoord jF z + cT t) ∧
      finSum (fun t : Fin T => w t * cT t) ≤ f64ValRat barC := by
  rcases h with ⟨hF, cT, hcT, hsum⟩
  refine ⟨hF, cT, fun t => hcT t t.isLt, ?_⟩
  have heq : rangeSum 0 T (fun t : Fin T => w t * cT t) = finSum (fun t : Fin T => w t * cT t) :=
    finSum_congr fun t => by simp [t.isLt]
  rwa [heq] at hsum

/-- Outer `j < P.p` scan invariant tracking completed `cj_buf[0..jLim)` entries. -/
private def McCjScanInv (P : UnifiedProb) (nd : L0C1Node P.p) (T : Nat)
    (w : Fin T → Rat) (θ : Fin T → RVec P.n) (jLim : Nat) (cjWs : List (BitVec 64)) : Prop :=
  ∀ k : Fin P.p, k.val < jLim → nd.raw k ≠ 1#8 →
    f64IsFinite (cjWs.getD k.val 0#64) = true ∧
    ∃ cT : Fin T → Rat,
      (∀ t : Fin T, ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
        P.xtVec (θ t) k * z ≤ P.penCoord k z + cT t) ∧
      finSum (fun t : Fin T => w t * cT t) ≤ f64ValRat (cjWs.getD k.val 0#64)

private theorem mcCjScanInv_init (P : UnifiedProb) (nd : L0C1Node P.p) (T : Nat)
    (w : Fin T → Rat) (θ : Fin T → RVec P.n) (cjWs : List (BitVec 64)) :
    McCjScanInv P nd T w θ 0 cjWs :=
  fun _ hk => by omega

private theorem mcCjScanInv_skip_fixed0 {P : UnifiedProb} {nd : L0C1Node P.p} {T j : Nat}
    {w : Fin T → Rat} {θ : Fin T → RVec P.n} {cjWs : List (BitVec 64)}
    (hj : j < P.p) (hcjL : cjWs.length = P.p) (hf0 : nd.raw ⟨j, hj⟩ = 1#8)
    (hprev : McCjScanInv P nd T w θ j cjWs) :
    McCjScanInv P nd T w θ (j + 1) (cjWs.set j 0#64) := by
  intro k hk hne
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hf0 hne
  · rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp only [hkj, ↓reduceIte]
    exact hprev k (by omega) hne

private theorem mcCjScanInv_step_active {P : UnifiedProb} {nd : L0C1Node P.p} {T j : Nat}
    {w : Fin T → Rat} {θ : Fin T → RVec P.n} {cjWs : List (BitVec 64)} {barC : BitVec 64}
    (hj : j < P.p) (hcjL : cjWs.length = P.p)
    (hprev : McCjScanInv P nd T w θ j cjWs)
    (hDone : McCutSumInv P T w θ ⟨j, hj⟩ T barC) :
    McCjScanInv P nd T w θ (j + 1) (cjWs.set j barC) := by
  intro k hk hne
  rw [list_set_getD_eq _ _ _ _ _ (by omega)]
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
    simp only [↓reduceIte]; exact mcCutSumInv_done hDone
  · simp only [hkj, ↓reduceIte]; exact hprev k (by omega) hne

/-! ## 2. Compact 12-Cell State Split & Packing -/

private def mcStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 104#64) [st.pStackMm, st.pTileAssign] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt] ⋆
    array64 (stPtr + 176#64) [st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth,
      st.nComps, st.nEvents] ⋆
    array64 (stPtr + 240#64) [st.poolLen] ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
      st.nCoeffHi] ⋆
    array64 (stPtr + 304#64) [st.minDLo])

private abbrev mcStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆
  cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆
  mcStShield stPtr st

private def mcStNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆
  cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆
  mcStShield stPtr st

fc_unfold mcStCells

private theorem mcStCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    mcStCells stPtr st errC tlo thi =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ mcStNoTmp stPtr st errC) := by
  funext m; unfold mcStCells mcStNoTmp
  exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem l0c1StMem_split_mc (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      mcStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi := by
  unfold BwenL0C1StateMem mcStCells mcStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n]
  let a3 := [st.pColNormHi, st.pColNormOk, st.pStackAssign]
  let a4 := [st.pStackMm, st.pTileAssign]
  let a5 := [st.pTileTheta, st.pTileF64]
  let a6 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt]
  let a7 := [st.pCjBuf]
  let a8 := [st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a9 := [st.stride]
  let a10 := [st.poolLen]
  let a11 := [st.sp]
  let a12 := [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin, st.nCoeffHi]
  let a13 := [st.etaN]
  let a14 := [st.minDLo]
  let pL := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7
  let pR := a8 ++ a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14
  have hpL : pL.length = 22 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have hLeft : array64 stPtr pL =
      (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
        cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        array64 (stPtr + 56#64) a2 ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
        cell64 (stPtr + 88#64) st.pColNormOk ⋆ cell64 (stPtr + 96#64) st.pStackAssign ⋆
        array64 (stPtr + 104#64) a4 ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
        cell64 (stPtr + 128#64) st.pTileF64 ⋆ array64 (stPtr + 136#64) a6 ⋆
        cell64 (stPtr + 168#64) st.pCjBuf) := by
    dsimp only [pL]; repeat rw [array64_append]
    have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 3 ∧ a3.length = 3 ∧ a4.length = 2 ∧
        a5.length = 2 ∧ a6.length = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
        (cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
          cell64 (stPtr + 96#64) st.pStackAssign) := by
      change (cell64 (stPtr + 80#64) st.pColNormHi ⋆
        (cell64 (stPtr + 80#64 + 8#64) st.pColNormOk ⋆
          (cell64 (stPtr + 80#64 + 8#64 + 8#64) st.pStackAssign ⋆ emp))) = _
      rw [sep_emp, show stPtr + 80#64 + 8#64 = stPtr + 88#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 88#64 + 8#64 = stPtr + 96#64 by rw [BitVec.add_assoc]; rfl, sep_assoc]
    have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3 + 3 + 2))) a5 =
        (cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64) := by
      change (cell64 (stPtr + 120#64) st.pTileTheta ⋆
        (cell64 (stPtr + 120#64 + 8#64) st.pTileF64 ⋆ emp)) = _
      rw [sep_emp, show stPtr + 120#64 + 8#64 = stPtr + 128#64 by rw [BitVec.add_assoc]; rfl]
    have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3 + 3 + 2 + 2 + 4))) a7 =
        cell64 (stPtr + 168#64) st.pCjBuf := by
      change (cell64 (stPtr + 168#64) st.pCjBuf ⋆ emp) = _; rw [sep_emp]
    rw [hc1, hc3, hc5, hc7]
    change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 56#64) a2 ⋆ _ ⋆ array64 (stPtr + 104#64) a4 ⋆
      _ ⋆ array64 (stPtr + 136#64) a6 ⋆ _) = _
    funext m; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 22)) pR =
      (array64 (stPtr + 176#64) a8 ⋆ cell64 (stPtr + 232#64) st.stride ⋆
        array64 (stPtr + 240#64) a10 ⋆ cell64 (stPtr + 248#64) st.sp ⋆
        array64 (stPtr + 256#64) a12 ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
        array64 (stPtr + 304#64) a14) := by
    dsimp only [pR]; repeat rw [array64_append]
    have hr : a8.length = 7 ∧ a9.length = 1 ∧ a10.length = 1 ∧ a11.length = 1 ∧
        a12.length = 5 ∧ a13.length = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hr]
    have hbase : stPtr + BitVec.ofNat 64 (8 * 22) = stPtr + 176#64 := rfl
    rw [hbase]
    have hc9 : array64 (stPtr + 176#64 + BitVec.ofNat 64 (8 * 7)) a9 =
        cell64 (stPtr + 232#64) st.stride := by
      rw [show stPtr + 176#64 + BitVec.ofNat 64 (8 * 7) = stPtr + 232#64 by
        rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 232#64) st.stride ⋆ emp) = _; rw [sep_emp]
    have hc11 : array64 (stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1))) a11 =
        cell64 (stPtr + 248#64) st.sp := by
      rw [show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1)) = stPtr + 248#64 by
        rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 248#64) st.sp ⋆ emp) = _; rw [sep_emp]
    have hc13 : array64 (stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1 + 5))) a13 =
        cell64 (stPtr + 296#64) st.etaN := by
      rw [show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1 + 5)) = stPtr + 296#64 by
        rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 296#64) st.etaN ⋆ emp) = _; rw [sep_emp]
    rw [hc9, hc11, hc13,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1)) = stPtr + 240#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1)) = stPtr + 256#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1 + 5 + 1)) = stPtr + 304#64 by
        rw [BitVec.add_assoc]; rfl]
  rw [hLeft, hRight]
  funext m; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem l0c1StMem_join_mc (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    mcStCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_mc stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

private theorem mc_pack_prob {probPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {m0 : Mem 64} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
      Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)) m0 ↔
    L0C1ProbMem probPtr ps pb m0 := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords Shield
  exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private abbrev mcMem (probPtr stPtr topPtr errC tlo thi : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHi tf cj : List (BitVec 64)) (cnOk topRow : List (BitVec 8))
    (RprobRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
    mcStCells stPtr st0 errC tlo thi ⋆
    array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
    array (t := i8) topPtr topRow ⋆
    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
    array64 st0.pCjBuf cj ⋆ RsbSh ⋆ R

private theorem mc_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {cnHi tf cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p)
    (h3 : tf.length = 128) (h4 : cj.length = p) :
    L0C1BufsWf n p M maxD
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, h3, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h4, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem mc_pack_all {probPtr stPtr errC tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi tf cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hSaSplit : array (t := i8) st0.pStackAssign sb0.stackAssignBs =
      (array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
        ((sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)) ⋆
        (array (t := i8) st0.pStackAssign
          (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
         array (t := i8) (st0.pStackAssign +
            BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
          (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)))))
    (hm' : mcMem probPtr stPtr (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) errC tlo thi
      ps pb st0 sb0 cnHi tf cj cnOk
      ((sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p))
      (Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs))
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        (array (t := i8) st0.pStackAssign
          (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
         array (t := i8) (st0.pStackAssign +
            BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
          (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))) ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pTmpBeta sb0.tmpBetaWs))
      R m') :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj } ⋆
      R) m' := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
  rw [← l0c1StMem_join_mc stPtr st0 errC tlo thi, hSaSplit]
  dsimp only [mcMem] at hm'; unfold Shield at hm'
  framecalc using hm'

/-! ## 3. Sub-Expressions & Inner `while (t < T)` Cut-Accumulation Loop WP -/

c0_subexpr! mcFillJLoopSub from l0c1_mc_fill_cj_body at [to_loop 1]

c0_subexpr! mcFillActiveSub from mcFillJLoopSub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_group 1]

c0_subexpr! mcFillTLoopSub from mcFillActiveSub at [to_loop 2]

private theorem mc_fill_cj_tloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr tBV stPtr topPtr jBV tlo1 thi1 tailStart : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf2 cjJ : List (BitVec 64)} {cnOk1 topRow : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {m2 : Mem 64} {Jnext : Cont []}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hPrep : McPrepCutsPost P tBV.toNat st0.nCoeffHi sb0.tileThetaWs sb0.tileF64Ws)
    (hjLt : jBV.toNat < P.p) (hPn : ps.n.toNat = P.n) (hnM : P.n ≤ bwenMaxDim)
    (hXColSplit : array64 ps.pX pb.xWs =
      (array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆
        (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
         array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
           (pb.xWs.drop (jBV.toNat * P.n + P.n)))))
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (htf2L : tf2.length = 128) (hcjL : cjJ.length = P.p)
    (hcnJNN : 0 ≤ f64ValRat (cnHi1.getD jBV.toNat 0#64))
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true)
    (hcnJNorm : normSq (P.col ⟨jBV.toNat, hjLt⟩) ≤ ratSq (f64ValRat (cnHi1.getD jBV.toNat 0#64)))
    (hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64)) =
      P.col ⟨jBV.toNat, hjLt⟩)
    (hKeep112 : ∀ k < 112, tf2.getD k 0#64 = sb0.tileF64Ws.getD k 0#64)
    (hDotsOk : ∀ t < tailStart.toNat, Dot4SlotOk P pb sb0 ⟨jBV.toNat, hjLt⟩ t
      (tf2.getD (112 + t) 0#64))
    (hm2 : mcMem probPtr stPtr topPtr st0.cert.err_code tlo1 thi1 ps pb st0 sb0
      cnHi1 tf2 cjJ cnOk1 topRow RprobRest RsbSh R m2)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf cj : List (BitVec 64)) (cnOk : List (BitVec 8))
      (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 → cj.length = P.p →
      (∀ k < 112, tf.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) →
      mcMem probPtr stPtr topPtr errC tlo thi ps pb st0 sb0 cnHi tf cj cnOk topRow
        RprobRest RsbSh R m' →
      Q (false, ()) m')
    (hDone : ∀ (tlo' thi' barC : BitVec 64) (m' : Mem 64),
      mcMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0 sb0
        cnHi1 tf2 (cjJ.set jBV.toNat barC) cnOk1 topRow RprobRest RsbSh R m' →
      McCutSumInv P tBV.toNat
        (fun s : Fin tBV.toNat => f64ValRat (sb0.tileF64Ws.getD (64 + s.val) 0#64))
        (fun s i => f64ValRat (sb0.tileThetaWs.getD (s.val * P.n + i.val) 0#64))
        ⟨jBV.toNat, hjLt⟩ tBV.toNat barC →
      Jnext () m') :
    wp Γ Q X (mcFillTLoopSub probPtr tBV stPtr ps.n st0.pTileF64 jBV (Jnext, ())
      (ps.pX + jBV * ps.n * 8#64) (cnHi1.getD jBV.toNat 0#64) tailStart) m2 := by
  unfold mcFillTLoopSub
  rcases hPrep with ⟨hT1, hTLe, hCuts, _, _, _⟩
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let w : Fin tBV.toNat → Rat := fun s => f64ValRat (sb0.tileF64Ws.getD (64 + s.val) 0#64)
  let θ : Fin tBV.toNat → RVec P.n := fun s i =>
    f64ValRat (sb0.tileThetaWs.getD (s.val * P.n + i.val) 0#64)
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  let cnJ := cnHi1.getD jBV.toNat 0#64
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
  have hT16 : tBV.toNat ≤ 16 := by unfold l0c1TileB at hTLe; exact hTLe
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  refine wp_loop_inv (ts := [f64, i64])
    (fun (barC, kBV, ()) m3 =>
      ∃ tlo3 thi3 : BitVec 64,
        mcMem probPtr stPtr topPtr st0.cert.err_code tlo3 thi3 ps pb st0 sb0
          cnHi1 tf2 cjJ cnOk1 topRow RprobRest RsbSh R m3 ∧
        kBV.toNat ≤ tBV.toNat ∧
        McCutSumInv P tBV.toNat w θ jF kBV.toNat barC)
    (fun (_, kBV, ()) _ => tBV.toNat - kBV.toNat)
    (fun Jt hJt => by
      sym => fsteps; tactic =>
        exact ⟨tlo1, thi1, hm2, by omega, mcCutSumInv_init P tBV.toNat w θ jF⟩)
    (fun Jt (barC, kBV, ()) m3 ⟨tlo3, thi3, hm3, hkLe, hSum⟩ ihT => ?_)
  by_cases hkDone : tBV.toNat ≤ kBV.toNat
  · -- Exit `while (t < T)` (`t == T`): store `st->cj_buf[j] = bar_c` and jump to `Jnext`!
    have hkEq : kBV.toNat = tBV.toNat := by omega
    sym => fsteps; tactic =>
      exact hDone tlo3 thi3 barC _ (by framecalc) (by rw [hkEq] at hSum; exact hSum)
  · -- Body of `while (t < T)` (`kBV.toNat < tBV.toNat`)
    have hkLt : kBV.toNat < tBV.toNat := by omega
    have hk16 : kBV.toNat < l0c1TileB := by unfold l0c1TileB; omega
    have hk16' : kBV.toNat < 16 := by omega
    have hk1 := bv64_add1_toNat kBV (by omega)
    let kF : Fin tBV.toNat := ⟨kBV.toNat, hkLt⟩
    obtain ⟨_, _, _, _, _, tauHi, htauF, htau0, htauNorm, htauCt⟩ := hCuts kF
    sym =>
      fsteps_nogrp
      fcall hMulHi; rename_i prodErr hProdErr
      fsteps_nogrp
      fcall hAddHi; rename_i errHi hErrHi
      fsteps_nogrp
      ftactic =>
        have hctEq : tf2[kBV.toNat + 48]'(by omega) = sb0.tileF64Ws.getD (48 + kBV.toNat) 0#64 := by
          rw [getElem_eq_getD tf2 0#64 (j := 48 + kBV.toNat) (by omega) (by omega),
            hKeep112 _ (by omega)]
        have herrBd : f64IsFinite errHi = true →
            f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
              f64ValRat errHi := by
          intro herrF
          obtain ⟨hprodF, _, haddLe⟩ := hErrHi herrF
          obtain ⟨_, _, hmulLe⟩ := hProdErr hprodF
          rw [hctEq] at hmulLe
          exact cs_err_hi_bound hcnJNN htauCt hmulLe haddLe
        refine wp_join_group_eb (ts := [f64, f64])
          (fun (vLo, vHi, ()) mV =>
            ∃ tloV thiV : BitVec 64,
              mcMem probPtr stPtr topPtr st0.cert.err_code tloV thiV ps pb st0 sb0
                cnHi1 tf2 cjJ cnOk1 topRow RprobRest RsbSh R mV ∧
              (f64IsFinite vLo = true → f64IsFinite vHi = true →
                f64ValRat vLo ≤ P.xtVec (θ kF) jF ∧ P.xtVec (θ kF) jF ≤ f64ValRat vHi))
          (fun Jv hJv => ?_)
          (fun _ (vLo, vHi, ()) mV ⟨tloV, thiV, hmV, hVEnc⟩ => ?_)
        · -- Branches of `t < tail_start` vs `t >= tail_start`
          sym =>
            fsteps_nogrp
            · -- `t < tail_start`: use cached `s = tf2[112 + t]` from `l0c1_dot4_tile`
              fstep; ftactic =>
                have hJe : J () m3 := by
                  apply hJ () m3; sym => fsteps_nogrp; tactic =>
                    exact hErrRet 5#64 tlo3 thi3 cnHi1 tf2 cjJ cnOk1 _ hcnHiL hcnOkL htf2L hcjL
                      hKeep112 (by framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp
                  fcall hSubLo; rename_i vLo hVLo
                  fcall hAddHi; rename_i vHi hVHi
                  fsteps
                  tactic =>
                    refine ⟨tlo3, thi3, hm3, fun hvLoF hvHiF => ?_⟩
                    have hsEq : tf2[kBV.toNat + 112]'(by omega) =
                        tf2.getD (112 + kBV.toNat) 0#64 :=
                      getElem_eq_getD tf2 0#64 (by omega) (by omega)
                    have hsF : f64IsFinite (tf2.getD (112 + kBV.toNat) 0#64) = true := by
                      rw [← hsEq]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have herrF : f64IsFinite errHi = true :=
                      (f64IsFinite_iff_expMask errHi).mpr (by assumption)
                    have hSlot := hDotsOk kBV.toNat (by assumption)
                    rw [hsEq] at hVLo hVHi
                    exact mc_dot4_v_enc hCs hcnJNN hcnJNorm hxVecEq htau0 htauNorm
                      hSlot hsF herrF herrBd hVLo hVHi hvLoF hvHiF
            · -- `t >= tail_start`: call `iv_dot_norm_f64`
              ftactic =>
                have hthRowSplit := array64_row_split_16 (base := st0.pTileTheta)
                  hsbWf.2.2.2.2.2.2.2.2.1 hk16 hPn hnM
                let thRow := (sb0.tileThetaWs.drop (kBV.toNat * P.n)).take P.n
                have hthRowL : thRow.length = P.n := by
                  simp only [thRow, List.length_take, List.length_drop,
                    hsbWf.2.2.2.2.2.2.2.2.1]
                  have h1 : kBV.toNat * P.n + P.n = (kBV.toNat + 1) * P.n :=
                    (Nat.succ_mul _ _).symm
                  have h2 : (kBV.toNat + 1) * P.n ≤ l0c1TileB * P.n :=
                    Nat.mul_le_mul_right P.n hk16
                  omega
                let RdotN : Mem 64 → Prop :=
                  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                  mcStNoTmp stPtr st0 st0.cert.err_code ⋆
                  array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                  array (t := i8) topPtr topRow ⋆
                  array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf2 ⋆
                  array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
                refine head_wp_call
                  (vs := (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + kBV * ps.n * 8#64,
                    ps.n, errHi, stPtr + 40#64, stPtr + 48#64, ())) rfl
                  (hDotNorm (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + kBV * ps.n * 8#64,
                    ps.n, errHi, stPtr + 40#64, stPtr + 48#64, ()) m3 _ X
                    ⟨xCol, thRow, tlo3, thi3, RdotN,
                      by
                        dsimp only [RdotN, mcStNoTmp]; framecalc using hm3,
                      fun mR hmR => ⟨by
                        dsimp only [RdotN] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                        exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                          (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                           array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                             (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ RprobRest ⋆
                          mcStNoTmp stPtr st0 st0.cert.err_code ⋆
                          array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                          array (t := i8) topPtr topRow ⋆
                          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf2 ⋆
                          array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R, by framecalc using hmR⟩,
                        by
                        dsimp only [RdotN] at hmR; rw [hthRowSplit] at hmR; dsimp only [thRow]
                        exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                          mcStNoTmp stPtr st0 st0.cert.err_code ⋆
                          array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                          array (t := i8) topPtr topRow ⋆
                          (array64 st0.pTileTheta (sb0.tileThetaWs.take (kBV.toNat * P.n)) ⋆
                           array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (kBV.toNat * P.n + P.n)))
                             (sb0.tileThetaWs.drop (kBV.toNat * P.n + P.n))) ⋆
                          array64 st0.pTileF64 tf2 ⋆ array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R,
                          by framecalc using hmR⟩⟩,
                      by omega, by omega, by unfold bwenMaxDim at hnM; omega,
                      fun okD dLo dHi mD hmD hokD => ?_⟩)
                have hmD' : mcMem probPtr stPtr topPtr st0.cert.err_code dLo dHi ps pb st0 sb0
                    cnHi1 tf2 cjJ cnOk1 topRow RprobRest RsbSh R mD := by
                  dsimp only [mcMem, RdotN] at hmD ⊢; rw [mcStCells_split_tmp]
                  framecalc using hmD
                clear hmD
                cases okD
                · sym => fsteps; tactic =>
                    exact hErrRet 5#64 dLo dHi cnHi1 tf2 cjJ cnOk1 _ hcnHiL hcnOkL htf2L hcjL
                      hKeep112 (by framecalc)
                obtain ⟨_, _, _, _, hposD, herrFPos⟩ := hokD rfl
                sym =>
                  fsteps
                  tactic =>
                    exact ⟨dLo, dHi, hmD', fun _ _ =>
                      mc_dot_norm_enc hVal hPn hxJFin hCs hcnJNN hcnJNorm htau0 htauNorm
                        herrBd herrFPos hposD⟩
        · -- Join after `(vLo, vHi)`: call `l0c1_coord_conj_hi`, accumulate weighted `bar_c`!
          let Rconj : Mem 64 → Prop :=
            Shield (mcStCells stPtr st0 st0.cert.err_code tloV thiV) ⋆
            array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
            array (t := i8) topPtr topRow ⋆
            array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf2 ⋆
            array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
          refine head_wp_call (vs := (probPtr, jBV, vLo, vHi, ())) rfl
            (hConj (probPtr, jBV, vLo, vHi, ()) mV _ X
              ⟨ps, pb, P, Rconj, hjLt,
                by
                  have h1 : ((array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                      array64 ps.pX pb.xWs ⋆ RprobRest) ⋆ Rconj) mV := by
                    dsimp only [Rconj, mcMem] at hmV ⊢; unfold Shield; framecalc using hmV
                  obtain ⟨m1, m2', rfl, hsp, hm1', hm2'⟩ := sep_iff.mp h1
                  exact sep_iff.mpr ⟨m1, m2', rfl, hsp, (hPackProb m1).mp hm1', hm2'⟩,
                hVal, fun cjT hCjPost => ?_⟩)
          sym =>
            fsteps_nogrp
            · -- `iv_is_finite(cj_t)`: multiply by `tf[64 + t]`, add to `bar_c`, check finite!
              fcall hMulHi; rename_i prodT hProdT
              fcall hAddHi; rename_i barCN hBarCN
              fsteps_nogrp
              · tactic => rw [hk1]; omega
              · tactic =>
                  have hcjF : f64IsFinite cjT = true :=
                    (f64IsFinite_iff_expMask cjT).mpr (by assumption)
                  have hbarNF : f64IsFinite barCN = true :=
                    (f64IsFinite_iff_expMask barCN).mpr (by assumption)
                  obtain ⟨hvLoF, hvHiF, hCjBdRaw⟩ := hCjPost hcjF
                  obtain ⟨hLoLe, hHiGe⟩ := hVEnc hvLoF hvHiF
                  have hCjBd : ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                      P.xtVec (θ kF) jF * z ≤ P.penCoord jF z + f64ValRat cjT :=
                    fun z hlo hhi => hCjBdRaw (P.xtVec (θ kF) jF) z hLoLe hHiGe hlo hhi
                  have hwEq : tf2[kBV.toNat + 64]'(by omega) =
                      sb0.tileF64Ws.getD (64 + kBV.toNat) 0#64 := by
                    rw [getElem_eq_getD tf2 0#64 (j := 64 + kBV.toNat) (by omega) (by omega),
                      hKeep112 _ (by omega)]
                  refine ⟨tloV, thiV, hmV, by rw [hk1]; omega, ?_⟩
                  rw [hk1]
                  exact mcCutSumInv_step hkLt hSum hCjBd hbarNF hBarCN
                    (fun hpf => by have hm := (hProdT hpf).2.2; rwa [hwEq] at hm)
              · -- `!iv_is_finite(bar_c)`: `err_code = 5`, return false
                tactic =>
                  exact hErrRet 5#64 tloV thiV cnHi1 tf2 cjJ cnOk1 _ hcnHiL hcnOkL htf2L hcjL
                    hKeep112 (by framecalc)
            · -- `!iv_is_finite(cj_t)`: `err_code = 4`, return false
              tactic =>
                exact hErrRet 4#64 tloV thiV cnHi1 tf2 cjJ cnOk1 _ hcnHiL hcnOkL htf2L hcjL
                  hKeep112 (by framecalc)

/-! ## 4. Active-Coordinate Body (`col_norm_ok` Cache + `l0c1_dot4_tile` Loop + `t`-Loop) -/

private theorem mc_fill_cj_active_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hDot4 : Γ.Has "l0c1_dot4_tile" l0c1Dot4TileSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr tBV stPtr topPtr jBV tloJ thiJ : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHiJ tfJ cjJ : List (BitVec 64)} {cnOkJ topRow : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {mJ : Mem 64} {Jnext : Cont []}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hPrep : McPrepCutsPost P tBV.toNat st0.nCoeffHi sb0.tileThetaWs sb0.tileF64Ws)
    (hCnJ : ColNormCacheOk P pb cnHiJ cnOkJ)
    (hjLt : jBV.toNat < P.p) (hPn : ps.n.toNat = P.n)
    (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hcnHiJL : cnHiJ.length = P.p) (hcnOkJL : cnOkJ.length = bwenAlign8 P.p)
    (htfJL : tfJ.length = 128) (hcjJL : cjJ.length = P.p)
    (hKeep112J : ∀ k < 112, tfJ.getD k 0#64 = sb0.tileF64Ws.getD k 0#64)
    (hmJ : mcMem probPtr stPtr topPtr st0.cert.err_code tloJ thiJ ps pb st0 sb0
      cnHiJ tfJ cjJ cnOkJ topRow RprobRest RsbSh R mJ)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf cj : List (BitVec 64)) (cnOk : List (BitVec 8))
      (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 → cj.length = P.p →
      (∀ k < 112, tf.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) →
      mcMem probPtr stPtr topPtr errC tlo thi ps pb st0 sb0 cnHi tf cj cnOk topRow
        RprobRest RsbSh R m' →
      Q (false, ()) m')
    (hAfter : ∀ (tlo' thi' barC : BitVec 64) (cnHi' tf' : List (BitVec 64))
      (cnOk' : List (BitVec 8)) (m' : Mem 64),
      mcMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0 sb0
        cnHi' tf' (cjJ.set jBV.toNat barC) cnOk' topRow RprobRest RsbSh R m' →
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p → tf'.length = 128 →
      (∀ k < 112, tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) →
      ColNormCacheOk P pb cnHi' cnOk' →
      McCutSumInv P tBV.toNat
        (fun s : Fin tBV.toNat => f64ValRat (sb0.tileF64Ws.getD (64 + s.val) 0#64))
        (fun s i => f64ValRat (sb0.tileThetaWs.getD (s.val * P.n + i.val) 0#64))
        ⟨jBV.toNat, hjLt⟩ tBV.toNat barC →
      Jnext () m') :
    wp Γ Q X (mcFillActiveSub probPtr tBV stPtr ps.n st0.pTileF64 jBV (Jnext, ())
      (ps.pX + jBV * ps.n * 8#64)) mJ := by
  unfold mcFillActiveSub
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hn1 := hVal.hn1
  have hTLe : tBV.toNat ≤ l0c1TileB := hPrep.2.1
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
  -- Phase 1: lazy `col_norm_ok[j]` check & join!
  refine wp_join_group_eb (ts := [])
    (fun () m1 =>
      ∃ (tlo1 thi1 : BitVec 64) (cnHi1 : List (BitVec 64)) (cnOk1 : List (BitVec 8)),
        mcMem probPtr stPtr topPtr st0.cert.err_code tlo1 thi1 ps pb st0 sb0
          cnHi1 tfJ cjJ cnOk1 topRow RprobRest RsbSh R m1 ∧
        cnHi1.length = P.p ∧ cnOk1.length = bwenAlign8 P.p ∧
        ColNormCacheOk P pb cnHi1 cnOk1 ∧ cnOk1.getD jBV.toNat 0#8 ≠ 0#8)
    (fun Jcn hJcn => ?_)
    (fun _ () m1 ⟨tlo1, thi1, cnHi1, cnOk1, hm1, hcnHiL, hcnOkL, hCn1, hOkJ⟩ => ?_)
  · -- Phase 1 branches: `col_norm_ok[j] == 0` vs `!= 0`
    sym =>
      fsteps_nogrp
      · -- `col_norm_ok[j] == 0`: call `iv_norm2_sq_f64` + `f64_sqrt_hi`
        ftactic =>
          let Rnorm : Mem 64 → Prop :=
            array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆
            (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
             array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
               (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ RprobRest ⋆
            mcStNoTmp stPtr st0 st0.cert.err_code ⋆
            array64 st0.pColNormHi cnHiJ ⋆ array (t := i8) st0.pColNormOk cnOkJ ⋆
            array (t := i8) topPtr topRow ⋆
            array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tfJ ⋆
            array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
          have hmNormPre : (cell64 (stPtr + 40#64) tloJ ⋆ cell64 (stPtr + 48#64) thiJ ⋆
              array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ Rnorm) mJ := by
            rw [hXColSplit] at hmJ
            dsimp only [xCol, Rnorm, mcStNoTmp]; framecalc using hmJ
          refine head_wp_call
            (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
            (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mJ _ X
              ⟨xCol, tloJ, thiJ, Rnorm, hmNormPre,
                by omega, by unfold bwenMaxDim at hnM; omega,
                fun okN nLo nHi mN hmN hokN => ?_⟩)
          have hmN' : mcMem probPtr stPtr topPtr st0.cert.err_code nLo nHi ps pb st0 sb0
              cnHiJ tfJ cjJ cnOkJ topRow RprobRest RsbSh R mN := by
            dsimp only [mcMem, Rnorm, xCol] at hmN ⊢
            rw [hXColSplit, mcStCells_split_tmp]; framecalc using hmN
          clear hmN hmNormPre
          cases okN
          · sym => fsteps; tactic =>
              exact hErrRet 1#64 nLo nHi cnHiJ tfJ cjJ cnOkJ _ hcnHiJL hcnOkJL htfJL hcjJL
                hKeep112J (by framecalc)
          obtain ⟨_, hnHiF, _, hxColFin, _, hNormGe⟩ := hokN rfl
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
                  intro i; have h := hxColFin ⟨i.val, by omega⟩
                  dsimp only [xCol] at h; rw [col_take_getD i.isLt] at h; exact h
                have hColNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi) := by
                  have hEq : normSq (fun i : Fin ps.n.toNat =>
                      f64ValRat (xCol.getD i.val 0#64)) = normSq (P.col jF) := by
                    unfold normSq UnifiedProb.col
                    have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                        finSum (fun i : Fin n' => ratSq (f64ValRat (xCol.getD i.val 0#64))) =
                        finSum (fun i : Fin P.n => ratSq (P.X i jF)) := by
                      intro n' hnE; subst hnE
                      refine finSum_congr fun i => ?_
                      dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF (hxAllFin i)]
                    exact hfn ps.n.toNat hPn
                  rw [hEq] at hNormGe; exact Rat.le_trans hNormGe hcnSq
                refine ⟨nLo, nHi, cnHiJ.set jBV.toNat cnHi, cnOkJ.set jBV.toNat 1#8,
                  by framecalc, by simp [hcnHiJL], by simp [hcnOkJL], ?_, ?_⟩
                · intro k hok
                  rw [list_set_getD_eq _ _ _ _ _ (by omega)] at hok
                  rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                  by_cases hkj : k.val = jBV.toNat
                  · have hkf : k = jF := Fin.ext hkj; subst hkf
                    simp only [jF, ↓reduceIte]; exact ⟨hcnF, hcnNN, hxAllFin, hColNorm⟩
                  · simp only [hkj, ↓reduceIte] at hok ⊢; exact hCnJ k hok
                · rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                  simp only [↓reduceIte]; decide
            · tactic =>
                exact hErrRet 1#64 nLo nHi cnHiJ tfJ cjJ cnOkJ _ hcnHiJL hcnOkJL htfJL hcjJL
                  hKeep112J (by framecalc)
      · -- `col_norm_ok[j] != 0`: already cached!
        tactic =>
          have hne : cnOkJ.getD jBV.toNat 0#8 ≠ 0#8 := by
            rw [← getElem_eq_getD cnOkJ 0#8 (by omega) rfl]
            exact bv8_ne_of_setWidth32_ne (by assumption)
          exact ⟨tloJ, thiJ, cnHiJ, cnOkJ, hmJ, hcnHiJL, hcnOkJL, hCnJ, hne⟩
  -- Join after Phase 1: `cn_j` cached and valid!
  obtain ⟨_, hcnJNN, hxJFin, hcnJNorm⟩ := hCn1 jF hOkJ
  have hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) =
      P.col jF :=
    funext fun i => hVal.hxVal i jF (hxJFin i)
  -- Phase 2: 4-cut AVX2 `l0c1_dot4_tile` loop (`while (t0 + 4 <= T)`)!
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (t0BV, ()) m2 =>
          ∃ tf2 : List (BitVec 64),
            mcMem probPtr stPtr topPtr st0.cert.err_code tlo1 thi1 ps pb st0 sb0
              cnHi1 tf2 cjJ cnOk1 topRow RprobRest RsbSh R m2 ∧
            tf2.length = 128 ∧ t0BV.toNat ≤ tBV.toNat ∧
            (∀ k < 112, tf2.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) ∧
            (∀ t < t0BV.toNat, Dot4SlotOk P pb sb0 jF t (tf2.getD (112 + t) 0#64)))
        (fun (t0BV, ()) _ => tBV.toNat - t0BV.toNat)
        (fun J2 hJ2 => by
          sym => fsteps; tactic =>
            exact ⟨tfJ, hm1, htfJL, by omega, hKeep112J, fun _ ht => by omega⟩)
        (fun J2 (t0BV, ()) m2 ⟨tf2, hm2, htf2L, ht0Le, hKeep112, hDotsOk⟩ ih2 => ?_)
      have ht0Add4 : (t0BV + 4#64).toNat = t0BV.toNat + 4 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; unfold l0c1TileB at *; omega
      by_cases ht0Done : tBV.toNat < t0BV.toNat + 4
      · -- Exit Phase 2 (`t0 + 4 > T`): delegate to `mc_fill_cj_tloop_wp`!
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [getElem_eq_getD cnHi1 0#64 (by omega) rfl]
            fsplit_wp (mc_fill_cj_tloop_wp hAddHi hSubLo hMulHi hDotNorm hConj
              hVal hsbWf hCs hPrep hjLt hPn hnM hXColSplit hcnHiL hcnOkL htf2L hcjJL
              hcnJNN hxJFin hcnJNorm hxVecEq hKeep112 hDotsOk hm2 hPackProb hErrRet
              (fun tlo' thi' barC m' hm' hSum =>
                hAfter tlo' thi' barC cnHi1 tf2 cnOk1 m' hm' hcnHiL hcnOkL htf2L hKeep112
                  hCn1 hSum))
      · -- Body of Phase 2 (`t0 + 4 <= T`): call `l0c1_dot4_tile`!
        have ht04 : t0BV.toNat + 4 ≤ tBV.toNat := by omega
        have ht04_16 : t0BV.toNat + 4 ≤ l0c1TileB := by omega
        have ht0Add : (t0BV + 4).toNat = t0BV.toNat + 4 := by
          have h4BV : ((4 : BitVec 64)).toNat = 4 := rfl
          rw [BitVec.toNat_add, h4BV]
          exact Nat.mod_eq_of_lt (by unfold l0c1TileB at *; omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            have hTh4 := array64_tile4_split (base := st0.pTileTheta)
              hsbWf.2.2.2.2.2.2.2.2.1 ht04_16 hPn hnM
            have hTf4 := array64_slice4_split (base := st0.pTileF64) htf2L
              (by unfold l0c1TileB at *; omega)
            let th0 := (sb0.tileThetaWs.drop (t0BV.toNat * P.n)).take P.n
            let th1 := (sb0.tileThetaWs.drop ((t0BV.toNat + 1) * P.n)).take P.n
            let th2 := (sb0.tileThetaWs.drop ((t0BV.toNat + 2) * P.n)).take P.n
            let th3 := (sb0.tileThetaWs.drop ((t0BV.toNat + 3) * P.n)).take P.n
            let out0 := (tf2.drop (112 + t0BV.toNat)).take 4
            let Rdot4 : Mem 64 → Prop :=
              array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
              mcStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
              array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
              array (t := i8) topPtr topRow ⋆
              array64 st0.pTileTheta sb0.tileThetaWs ⋆
              (array64 st0.pTileF64 (tf2.take (112 + t0BV.toNat)) ⋆
               array64 (st0.pTileF64 + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
                 (tf2.drop (112 + t0BV.toNat + 4))) ⋆
              array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
            refine head_wp_call
              (vs := (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + t0BV * ps.n * 8#64,
                ps.n, ps.n, st0.pTileF64 + (112#64 + t0BV) * 8#64, ()))
              (by
                simp only [vals, Arg.val, Prod.mk.injEq, and_true]
                have h1 : (112#64 : BitVec 64) * 8#64 + t0BV * 8#64 = (112#64 + t0BV) *
                  8#64 := (@BitVec.add_mul 64 112#64 t0BV 8#64).symm
                exact ⟨trivial, rfl, trivial, trivial,
                  by rw [BitVec.add_assoc]; exact congrArg (st0.pTileF64 + ·) h1⟩)
              (hDot4 (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + t0BV * ps.n * 8#64,
                ps.n, ps.n, st0.pTileF64 + (112#64 + t0BV) * 8#64, ()) m2 _ X
                ⟨xCol, th0, th1, th2, th3, out0, Rdot4,
                  by rw [hTf4] at hm2; dsimp only [out0, Rdot4]; framecalc using hm2,
                  fun mR hmR => ⟨by
                    dsimp only [Rdot4] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                    exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                      ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                      (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                       array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                         (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ RprobRest ⋆
                      mcStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                      array (t := i8) topPtr topRow ⋆
                      array64 st0.pTileTheta sb0.tileThetaWs ⋆
                      (array64 st0.pTileF64 (tf2.take (112 + t0BV.toNat)) ⋆
                       array64 (st0.pTileF64 + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
                         (tf2.drop (112 + t0BV.toNat + 4))) ⋆
                      array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R, by framecalc using hmR⟩,
                    by
                    dsimp only [Rdot4] at hmR; rw [hTh4.2.2.2.2] at hmR
                    dsimp only [th0, th1, th2, th3]
                    exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                      ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                      mcStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                      array (t := i8) topPtr topRow ⋆
                      (array64 st0.pTileTheta (sb0.tileThetaWs.take (t0BV.toNat * P.n)) ⋆
                       array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * ((t0BV.toNat + 4) * P.n)))
                         (sb0.tileThetaWs.drop ((t0BV.toNat + 4) * P.n))) ⋆
                      (array64 st0.pTileF64 (tf2.take (112 + t0BV.toNat)) ⋆
                       array64 (st0.pTileF64 + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
                         (tf2.drop (112 + t0BV.toNat + 4))) ⋆
                      array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R, by framecalc using hmR⟩⟩,
                  rfl, by omega, by rw [hTh4.1, hPn], by rw [hTh4.2.1, hPn],
                  by rw [hTh4.2.2.1, hPn], by rw [hTh4.2.2.2.1, hPn],
                  by simp [out0, htf2L]; unfold l0c1TileB at *; omega,
                  by omega, by unfold bwenMaxDim at hnM; omega,
                  fun out' mD4 houtL hmD4 hDot4Post => ?_⟩)
            have hRej := array64_slice4_rejoin (base := st0.pTileF64) htf2L houtL
              (by unfold l0c1TileB at *; omega)
            let tf2' := tf2.take (112 + t0BV.toNat) ++ out' ++ tf2.drop (112 + t0BV.toNat + 4)
            have hm2' : mcMem probPtr stPtr topPtr st0.cert.err_code tlo1 thi1 ps pb st0 sb0
                cnHi1 tf2' cjJ cnOk1 topRow RprobRest RsbSh R mD4 := by
              dsimp only [mcMem, Rdot4, tf2'] at hmD4 ⊢
              rw [← hRej.2.2]; framecalc using hmD4
            sym =>
              fsteps
              · tactic => rw [ht0Add]; omega
              · tactic =>
                  refine ⟨tf2', hm2', hRej.1, by rw [ht0Add]; omega, fun k hk => ?_,
                    fun t ht => ?_⟩
                  · rw [hRej.2.1 k (by omega)]
                    simp [show ¬(112 + t0BV.toNat ≤ k ∧ k < 112 + t0BV.toNat + 4) by omega]
                    exact hKeep112 k hk
                  · rw [ht0Add] at ht
                    rw [hRej.2.1 (112 + t) (by unfold l0c1TileB at *; omega)]
                    by_cases hlt : t < t0BV.toNat
                    · rw [ite_eq_right (by omega)]; exact hDotsOk t hlt
                    · have hin : 112 + t0BV.toNat ≤ 112 + t ∧
                          112 + t < 112 + t0BV.toNat + 4 := by omega
                      rw [ite_eq_left hin,
                        show 112 + t - (112 + t0BV.toNat) = t - t0BV.toNat by omega]
                      exact mc_dot4_batch_slot_ok hPn (by omega) (by omega) hDot4Post

/-! ## 5. Main Theorem: `l0c1_mc_fill_cj_wp` -/

public section

theorem l0c1_mc_fill_cj_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hDot4 : Γ.Has "l0c1_dot4_tile" l0c1Dot4TileSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec) :
    ∀ xs m Q X, l0c1McFillCjSpec xs m Q X →
      Func.wp Γ l0c1_mc_fill_cj_body xs m Q X := by
  rintro ⟨probPtr, tBV, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, st0, sb0, R, hm, hVal, hsbWf, hStrEq, hsp1, hspLe, hmdLe, hCs, hCn0,
      hPrep, hQ⟩
  unfold Func.wp l0c1_mc_fill_cj_body
  have hPn := hVal.hn; have hPp := hVal.hp
  have hnM := hVal.hnM; have hpM := hVal.hpM
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    unfold bwenAlign8 l0c1MaxP at *
    have h1 : st0.maxDepth.toNat ≤ 16386 := by omega
    have h2 : (P.p + 7) / 8 * 8 ≤ 16392 := by omega
    have := Nat.mul_le_mul h1 h2; omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  have hSaSplit := array_i8_row_split (base := st0.pStackAssign) (bs := sb0.stackAssignBs)
    (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hsbWf.2.2.2.2.2.1 (by omega) hStrEq hProdStack
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topRow := (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take
    (bwenAlign8 P.p)
  have htopL : topRow.length = bwenAlign8 P.p :=
    i8_row_take_len hsbWf.2.2.2.2.2.1 (by omega)
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have hTopGetD : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k := by
    intro k; dsimp only [topRow, ndTop, decodeL0C1Node]
    rw [i8_row_take_getD (by omega), hspm1, hStrEq]
  let w : Fin tBV.toNat → Rat := fun s => f64ValRat (sb0.tileF64Ws.getD (64 + s.val) 0#64)
  let θ : Fin tBV.toNat → RVec P.n := fun s i =>
    f64ValRat (sb0.tileThetaWs.getD (s.val * P.n + i.val) 0#64)
  let RprobRest : Mem 64 → Prop :=
    Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆
      (array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
       array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))) ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0 := fun _ => mc_pack_prob
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf cj : List (BitVec 64))
      (cnOk : List (BitVec 8)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 → cj.length = P.p →
      (∀ k < 112, tf.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) →
      mcMem probPtr stPtr topPtr errC tlo thi ps pb st0 sb0 cnHi tf cj cnOk topRow
        RprobRest RsbSh R m' →
      Q (false, ()) m' := by
    intro errC tlo thi cnHi tf cj cnOk m' h1 h2 h3 h4 hK112 hm'
    exact hQ false
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj }
      m' hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hK112 0 (by omega))
      (mc_mk_wf hsbWf h1 h2 h3 h4) (mc_pack_all (P := P) hSaSplit hm') (fun h => nomatch h)
  have hmU : mcMem probPtr stPtr topPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
      ps pb st0 sb0 sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs topRow
      RprobRest RsbSh R mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_mc, hSaSplit] at hm
    dsimp only [mcMem, topPtr, topRow, RprobRest, RsbSh]; unfold Shield
    framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) mJ =>
          ∃ (tloJ thiJ : BitVec 64) (cnHiJ tfJ cjJ : List (BitVec 64)) (cnOkJ : List (BitVec 8)),
            mcMem probPtr stPtr topPtr st0.cert.err_code tloJ thiJ ps pb st0 sb0
              cnHiJ tfJ cjJ cnOkJ topRow RprobRest RsbSh R mJ ∧
            cnHiJ.length = P.p ∧ cnOkJ.length = bwenAlign8 P.p ∧
            tfJ.length = 128 ∧ cjJ.length = P.p ∧
            jBV.toNat ≤ P.p ∧
            (∀ k < 112, tfJ.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) ∧
            ColNormCacheOk P pb cnHiJ cnOkJ ∧
            McCjScanInv P ndTop tBV.toNat w θ jBV.toNat cjJ)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun J0 hJ0 => by
          sym => fsteps; tactic =>
            exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, sb0.colNormHiWs, sb0.tileF64Ws, sb0.cjWs,
              sb0.colNormOkBs, hmU, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
              hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              by omega, fun _ _ => rfl, hCn0, mcCjScanInv_init P ndTop tBV.toNat w θ sb0.cjWs⟩)
        (fun J0 (jBV, ()) mJ ⟨tloJ, thiJ, cnHiJ, tfJ, cjJ, cnOkJ, hmJ, hcnHiJL, hcnOkJL,
          htfJL, hcjJL, hjLe, hKeep112J, hCnJ, hScanJ⟩ ihJ => ?_)
      by_cases hjDone : P.p ≤ jBV.toNat
      · -- Exit outer `while (j < p)` (`j == p`): construct `CachedDualBound` & return `true`!
        have hjEq : jBV.toNat = P.p := by omega
        sym => fsteps; tactic =>
          refine hQ true
            { st0 with cert := { st0.cert with tmp_lo := tloJ, tmp_hi := thiJ } }
            { sb0 with colNormHiWs := cnHiJ, colNormOkBs := cnOkJ, tileF64Ws := tfJ, cjWs := cjJ }
            mJ hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hKeep112J 0 (by omega))
            (mc_mk_wf hsbWf hcnHiJL hcnOkJL htfJL hcjJL)
            (mc_pack_all (P := P) hSaSplit hmJ) fun _ => ⟨hCnJ, ?_⟩
          rcases hPrep with ⟨_, _, hCuts, hw1, hfitF, hfitLe⟩
          dsimp only; rw [hKeep112J 0 (by omega)]
          exact cachedDualBound_of_kelley_multicut (fun t => (hCuts t).2.1) hw1 hfitF hfitLe
            (fun k hne => hScanJ k (by rw [hjEq]; exact k.isLt) hne)
      · -- Body of outer `while (j < p)` (`j < p`)
        have hjLt : jBV.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJnext : ∀ (tlo' thi' : BitVec 64) (cnHi' tf' cj' : List (BitVec 64))
                (cnOk' : List (BitVec 8)) (m' : Mem 64),
                mcMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0 sb0
                  cnHi' tf' cj' cnOk' topRow RprobRest RsbSh R m' →
                cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
                tf'.length = 128 → cj'.length = P.p →
                (∀ k < 112, tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) →
                ColNormCacheOk P pb cnHi' cnOk' →
                McCjScanInv P ndTop tBV.toNat w θ (jBV.toNat + 1) cj' →
                J () m' := by
              intro tlo' thi' cnHi' tf' cj' cnOk' m' hm' h1 h2 h3 h4 hK hCn hSc
              apply hJ () m'
              sym =>
                fsteps_nogrp
                · tactic => rw [hj1]; omega
                · tactic =>
                    exact ⟨tlo', thi', cnHi', tf', cj', cnOk', hm', h1, h2, h3, h4,
                      by rw [hj1]; omega, hK, hCn, by rw [hj1]; exact hSc⟩
            clear hJ
            sym =>
              fsteps_nogrp
              · -- `top[j] == L0C1_FIXED0`: store `cj_buf[j] = 0.0` and skip!
                tactic =>
                  have hf0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 1#8 := by
                    rw [← hTopGetD ⟨jBV.toNat, hjLt⟩,
                      ← getElem_eq_getD topRow 0#8 (by omega) rfl]
                    exact bv8_eq_of_setWidth32_eq (b := 1#8) (by assumption)
                  exact hJnext tloJ thiJ cnHiJ tfJ (cjJ.set jBV.toNat 0#64) cnOkJ _
                    (by framecalc) hcnHiJL hcnOkJL htfJL (by simp [hcjJL]) hKeep112J hCnJ
                    (mcCjScanInv_skip_fixed0 hjLt hcjJL hf0 hScanJ)
              · -- `top[j] != L0C1_FIXED0`: delegate to `mc_fill_cj_active_wp`!
                ftactic =>
                  fsplit_wp (mc_fill_cj_active_wp hAddHi hSubLo hMulHi hSqrtHi hNorm hDotNorm
                    hDot4 hConj hVal hsbWf hCs hPrep hCnJ hjLt hPn hnM hpM hStrGeP
                    hcnHiJL hcnOkJL htfJL hcjJL hKeep112J hmJ hPackProb hErrRet
                    (fun tlo' thi' barC cnHi' tf' cnOk' m' hm' h1 h2 h3 hK hCn hSum =>
                      hJnext tlo' thi' cnHi' tf' (cjJ.set jBV.toNat barC) cnOk' m' hm'
                        h1 h2 h3 (List.length_set.trans hcjJL) hK hCn
                        (mcCjScanInv_step_active hjLt hcjJL hScanJ hSum)))

end

#assert_std3 l0c1_mc_fill_cj_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.McFillCj
