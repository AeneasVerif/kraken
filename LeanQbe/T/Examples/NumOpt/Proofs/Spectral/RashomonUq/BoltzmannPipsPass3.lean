/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass4
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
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
# `NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass3`: Pass 3 (Compound PIPs) WP Proofs

Verifies Pass 3 (`bpPass3ZeroSub`, `bpPass3AccSub`, `bpPass3ClampSub`) of
`ruq_check_boltzmann_pips` (`<= std3`, `0` sorry, `0` maxHeartbeats):
- Zeroes `pip_lo[0..n_comps-1]`, `pip_hi[0..n_comps-1]`.
- Accumulates exact marginal PIP intervals across all deduplicated models using `StrictlySorted`
  distinctness (zero `1e-16` drop asymmetry).
- Clamps `[pip_lo[c], pip_hi[c]] ⊆ [0, 1]` and dispatches into `bp_pass4_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass3

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass4
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Shared Pure Partial-Sum, `StrictlySorted`, & Prefix Helpers -/

@[expose] public def partSumQ (f : Nat → Rat) (k : Nat) : Rat :=
  (List.range k).foldl (fun acc j => acc + f j) 0

public theorem partSumQ_zero (f : Nat → Rat) : partSumQ f 0 = 0 := rfl

public theorem partSumQ_succ (f : Nat → Rat) (k : Nat) :
    partSumQ f (k + 1) = partSumQ f k + f k := by
  unfold partSumQ; rw [List.range_succ, List.foldl_append]; rfl

public theorem partSumQ_nonneg {f : Nat → Rat} (hf : ∀ j, 0 ≤ f j) :
    ∀ k : Nat, 0 ≤ partSumQ f k
  | 0 => Rat.le_refl
  | k + 1 => by
      rw [partSumQ_succ]; have ih := partSumQ_nonneg hf k; have := hf k; grind

public theorem partSumQ_congr {f g : Nat → Rat} : ∀ k : Nat,
    (∀ j < k, f j = g j) → partSumQ f k = partSumQ g k
  | 0, _ => rfl
  | k + 1, h => by
      rw [partSumQ_succ, partSumQ_succ, partSumQ_congr k (fun j hj => h j (by omega)),
        h k (by omega)]

public theorem partSumQ_eq_finSum {n : Nat} (f : Fin n → Rat) :
    partSumQ (fun j => if h : j < n then f ⟨j, h⟩ else 0) n = finSum f := by
  have aux : ∀ k (_hk : k ≤ n),
      partSumQ (fun j => if h : j < n then f ⟨j, h⟩ else 0) k =
        ((List.finRange n).take k).foldl (fun acc i => acc + f i) 0 := by
    intro k hk
    induction k with
    | zero => simp [partSumQ_zero]
    | succ k ih =>
      rw [partSumQ_succ, ih (by omega)]
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; omega)]
        simp [List.getElem_finRange]
      rw [htake, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, show k < n by omega, ↓reduceDIte]
  rw [aux n (Nat.le_refl _),
    List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl _)]
  rfl

public theorem fcmpLeaf_gt_false_le {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hle : f64ValRat a ≤ f64ValRat b
  · exact hle
  · exfalso
    have hgt := (fcmpLeaf_eq_rat_gt ha hb).mpr (by grind)
    rw [h] at hgt; cases hgt

public theorem ebicValid_of_prefix_eq {pws cws w1 w2 : List (BitVec 64)}
    (hEb : EbicValid pws cws w1)
    (h4 : w2.getD 4 0#64 = w1.getD 4 0#64)
    (hElo : ∀ m < (cws.getD 2 0#64).toNat,
      w2.getD (ruqOutHdrWords + m) 0#64 = w1.getD (ruqOutHdrWords + m) 0#64)
    (hEhi : ∀ m < (cws.getD 2 0#64).toNat,
      w2.getD (ruqOutHdrWords + (cws.getD 2 0#64).toNat + m) 0#64 =
        w1.getD (ruqOutHdrWords + (cws.getD 2 0#64).toNat + m) 0#64)
    (hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat) :
    EbicValid pws cws w2 := by
  unfold EbicValid at hEb ⊢
  refine ⟨by rw [h4]; exact hEb.1, fun m hm => ?_⟩
  have h := hEb.2 m hm
  rw [h4, hElo m hm, hEhi m hm, hEhi _ hbestLt]; exact h

private theorem strictlySorted_ne_of_lt {l : List Nat} (hs : StrictlySorted l)
    {u t : Nat} (hu : u < t) (ht : t < l.length) : l[u]'(by omega) ≠ l[t]'ht := by
  have hlt : l[u]'(by omega) < l[t]'ht := List.pairwise_iff_getElem.mp hs u t (by omega) ht hu
  omega

private theorem mk_bpPre4Inv {pws cws wM wC : List (BitVec 64)} {wLen : Nat}
    {eRef zLo zHi : BitVec 64} (ctx : BpCtx pws cws wLen)
    (hwCL : wC.length = ctx.scrOff.toNat)
    (hPreEq : ∀ idx < ctx.ploOff.toNat, wC.getD idx 0#64 = wM.getD idx 0#64)
    (hHdr : wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
      f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
      0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM)
    (hW : ∀ m < ctx.mBV.toNat,
      let wl := wM.getD (ctx.wloOff.toNat + m) 0#64
      let wh := wM.getD (ctx.whiOff.toNat + m) 0#64
      f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
      f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1)
    (hU : ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
      (∀ m : Fin ctx.mBV.toNat,
        ExpNegBracket
          ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) - f64ValRat eRef))
          ((1 / 2) * (f64ValRat (wM.getD (ctx.ehiOff.toNat + m.val) 0#64) - f64ValRat eRef))
          (uLo m) (uHi m)) ∧
      f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
      (∀ m : Fin ctx.mBV.toNat,
        f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) ≤ uLo m / f64ValRat zHi ∧
        (f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) = 1 ∨
          uHi m / f64ValRat zLo ≤ f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64))))
    (hClamped : ∀ j : Fin ctx.ncBV.toNat,
      let pl := wC.getD (ctx.ploOff.toNat + j.val) 0#64
      let ph := wC.getD (ctx.phiOff.toNat + j.val) 0#64
      let dcs (m : Fin ctx.mBV.toNat) : List Nat :=
        (List.range (cws.getD (ctx.dkOff.toNat + m.val) 0#64).toNat).map fun t =>
          (cws.getD (ctx.dcsetOff.toNat + m.val * ctx.kcBV.toNat + t) 0#64).toNat
      f64IsFinite pl = true ∧ 0 ≤ f64ValRat pl ∧ f64ValRat pl ≤ 1 ∧
      f64IsFinite ph = true ∧ 0 ≤ f64ValRat ph ∧ f64ValRat ph ≤ 1 ∧
      f64ValRat pl ≤ finSum (fun m : Fin ctx.mBV.toNat =>
        if j.val ∈ dcs m then f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) else 0) ∧
      (f64ValRat ph = 1 ∨
        finSum (fun m : Fin ctx.mBV.toNat =>
          if j.val ∈ dcs m then f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) else 0) ≤
          f64ValRat ph)) :
    BpPre4Inv pws cws wC eRef zLo zHi := by
  have hCert := ctx.hCertHdr
  have hplo := ctx.hplo; have hphi := ctx.hphi; have hscr := ctx.hscr
  have hehi := ctx.hehi; have hwlo := ctx.hwlo; have hwhi := ctx.hwhi
  have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat := hCert.2.2.2.2.2.1
  have hmEq' : ctx.mBV.toNat = (cws.getD 2 0#64).toNat := by rw [ctx.hmEq]
  have hEbC : EbicValid pws cws wC := ebicValid_of_prefix_eq hHdr.2.2.2.2.2.2.2.2
    (hPreEq 4 (by rw [hplo]; unfold ruqOutHdrWords; omega))
    (fun m hm => hPreEq _ (by rw [hplo]; unfold ruqOutHdrWords; omega))
    (fun m hm => hPreEq _ (by rw [hplo]; unfold ruqOutHdrWords; omega))
    hbestLt
  unfold BpPre4Inv
  refine ⟨by rw [hwCL, hscr, ctx.hmEq, ctx.hncEq],
    by rw [hPreEq 4 (by rw [hplo]; unfold ruqOutHdrWords; omega)]; exact hHdr.1,
    by rw [hPreEq 5 (by rw [hplo]; unfold ruqOutHdrWords; omega)]; exact hHdr.2.1,
    by rw [hPreEq 6 (by rw [hplo]; unfold ruqOutHdrWords; omega)]; exact hHdr.2.2.1,
    hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.1,
    hHdr.2.2.2.2.2.2.2.1, hEbC, fun m hm => ?_, ?_, fun j => ?_⟩
  · have hw := hW m (by omega)
    have hidx1 : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat + m =
        ctx.wloOff.toNat + m := by rw [hwlo]; omega
    have hidx2 : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
        (cws.getD 2 0#64).toNat + m = ctx.whiOff.toNat + m := by rw [hwhi]; omega
    rw [hidx1, hidx2, hPreEq _ (by rw [hwlo, hplo]; omega), hPreEq _ (by rw [hwhi, hplo]; omega)]
    exact hw
  · obtain ⟨uLo, uHi, huBr, hzL, hzH, hWR⟩ := hU
    have hCast : ∀ {n1 n2 : Nat} (hn : n1 = n2) (f : Fin n1 → Rat),
        finSum (fun i : Fin n2 => f ⟨i.val, hn ▸ i.isLt⟩) = finSum f := by
      intro n1 n2 hn f; subst hn; rfl
    refine ⟨fun m => uLo ⟨m.val, by omega⟩, fun m => uHi ⟨m.val, by omega⟩,
      fun m => ?_, by rw [hCast hmEq' uLo]; exact hzL, by rw [hCast hmEq' uHi]; exact hzH,
      fun m => ?_⟩
    · have hb := huBr ⟨m.val, by omega⟩
      have hehiE : ruqOutHdrWords + (cws.getD 2 0#64).toNat + m.val = ctx.ehiOff.toNat + m.val := by
        rw [hehi]; omega
      rw [hehiE, hPreEq _ (by rw [hplo]; omega), hPreEq _ (by rw [hehi, hplo]; omega)]
      exact hb
    · have hr := hWR ⟨m.val, by omega⟩
      have hidx1 : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat + m.val =
          ctx.wloOff.toNat + m.val := by rw [hwlo]; omega
      have hidx2 : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
          (cws.getD 2 0#64).toNat + m.val = ctx.whiOff.toNat + m.val := by rw [hwhi]; omega
      rw [hidx1, hidx2, hPreEq _ (by rw [hwlo, hplo]; omega), hPreEq _ (by rw [hwhi, hplo]; omega)]
      exact hr
  · have hj := hClamped ⟨j.val, by rw [ctx.hncEq]; exact j.isLt⟩
    have hidx1 : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
        (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat + j.val = ctx.ploOff.toNat + j.val := by
      rw [hplo]; omega
    have hidx2 : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
        (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat + (pws.getD 4 0#64).toNat + j.val =
        ctx.phiOff.toNat + j.val := by rw [hphi, ctx.hncEq]; omega
    rw [hidx1, hidx2]
    have hSumLo :
        finSum (fun m : Fin (cws.getD 2 0#64).toNat =>
          if j.val ∈ (List.range (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat +
            2 * (cws.getD 2 0#64).toNat + m.val) 0#64).toNat).map (fun t =>
              (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * (cws.getD 2 0#64).toNat +
                (cws.getD 2 0#64).toNat + m.val * (pws.getD 6 0#64).toNat + t) 0#64).toNat) then
            f64ValRat (wC.getD (ruqOutHdrWords + (cws.getD 2 0#64).toNat +
              (cws.getD 2 0#64).toNat + m.val) 0#64) else 0) =
        finSum (fun m : Fin ctx.mBV.toNat =>
          if j.val ∈ (List.range (cws.getD (ctx.dkOff.toNat + m.val) 0#64).toNat).map (fun t =>
              (cws.getD (ctx.dcsetOff.toNat + m.val * ctx.kcBV.toNat + t) 0#64).toNat) then
            f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) else 0) := by
      rw [← partSumQ_eq_finSum, ← partSumQ_eq_finSum, ← hmEq']
      refine partSumQ_congr ctx.mBV.toNat fun m hm => ?_
      have h1 : ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * ctx.mBV.toNat + m =
          ctx.dkOff.toNat + m := by rw [hdk, ctx.hnpEq]
      have h2 : ∀ t, ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * ctx.mBV.toNat +
          ctx.mBV.toNat + m * (pws.getD 6 0#64).toNat + t =
          ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t := fun t => by
        rw [hdcset, ctx.hnpEq, ctx.hkcEq]; omega
      have h3 : ruqOutHdrWords + ctx.mBV.toNat + ctx.mBV.toNat + m =
          ctx.wloOff.toNat + m := by rw [hwlo]; omega
      simp only [hm, ↓reduceDIte, h1, h2, h3,
        hPreEq (ctx.wloOff.toNat + m) (by rw [hwlo, hplo]; omega)]
    have hSumHi :
        finSum (fun m : Fin (cws.getD 2 0#64).toNat =>
          if j.val ∈ (List.range (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat +
            2 * (cws.getD 2 0#64).toNat + m.val) 0#64).toNat).map (fun t =>
              (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * (cws.getD 2 0#64).toNat +
                (cws.getD 2 0#64).toNat + m.val * (pws.getD 6 0#64).toNat + t) 0#64).toNat) then
            f64ValRat (wC.getD (ruqOutHdrWords + (cws.getD 2 0#64).toNat +
              (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat + m.val) 0#64) else 0) =
        finSum (fun m : Fin ctx.mBV.toNat =>
          if j.val ∈ (List.range (cws.getD (ctx.dkOff.toNat + m.val) 0#64).toNat).map (fun t =>
              (cws.getD (ctx.dcsetOff.toNat + m.val * ctx.kcBV.toNat + t) 0#64).toNat) then
            f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) else 0) := by
      rw [← partSumQ_eq_finSum, ← partSumQ_eq_finSum, ← hmEq']
      refine partSumQ_congr ctx.mBV.toNat fun m hm => ?_
      have h1 : ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * ctx.mBV.toNat + m =
          ctx.dkOff.toNat + m := by rw [hdk, ctx.hnpEq]
      have h2 : ∀ t, ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * ctx.mBV.toNat +
          ctx.mBV.toNat + m * (pws.getD 6 0#64).toNat + t =
          ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t := fun t => by
        rw [hdcset, ctx.hnpEq, ctx.hkcEq]; omega
      have h3 : ruqOutHdrWords + ctx.mBV.toNat + ctx.mBV.toNat +
          ctx.mBV.toNat + m = ctx.whiOff.toNat + m := by rw [hwhi]; omega
      simp only [hm, ↓reduceDIte, h1, h2, h3,
        hPreEq (ctx.whiOff.toNat + m) (by rw [hwhi, hplo]; omega)]
    dsimp only; rw [hSumLo, hSumHi]; exact hj

/-! ## 2. Pass 3c: Clamp `pip_lo[c], pip_hi[c]` into `[0, 1]` (`bpPass3ClampSub`) -/

private c0_subexpr! bpPass3ClampStoreSub from bpPass3ClampSub at
  [to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private theorem bp_pass3_clamp_store_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr workPtr c pl2 ph2 s0 s1 s2 s3 : BitVec 64}
    {pws cws wC wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mc : Mem 64}
    {J : Cont [i64]}
    (ctx : BpCtx pws cws wLen) (hwCL : wC.length = ctx.scrOff.toNat)
    (hcLt : c.toNat < ctx.ncBV.toNat)
    (hmc : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wC ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mc)
    (hNext : ∀ (w2 : List (BitVec 64)) (m2 : Mem 64),
      w2 = (wC.set (ctx.ploOff.toNat + c.toNat) pl2).set (ctx.phiOff.toNat + c.toNat) ph2 →
      w2.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2 →
      J (c + (1 : BitVec 64), ()) m2) :
    wp Γ Q X (bpPass3ClampStoreSub workPtr ctx.ploOff ctx.phiOff (J, ()) c pl2 ph2) mc := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hplo := ctx.hplo; have hphi := ctx.hphi; have hscr := ctx.hscr
  unfold ruqOutHdrWords at hplo hphi hscr
  have hPloAdd : (ctx.ploOff + c).toNat = ctx.ploOff.toNat + c.toNat :=
    bp_bv_add_toNat_small (by omega)
  have hPhiAdd : (ctx.phiOff + c).toNat = ctx.phiOff.toNat + c.toNat :=
    bp_bv_add_toNat_small (by omega)
  unfold bpPass3ClampStoreSub
  refine wp_join_let _ _ (fun (_ : Tup Val []) m1 =>
    ∃ w1 : List (BitVec 64), w1 = wC.set (ctx.ploOff.toNat + c.toNat) pl2 ∧
    w1.length = ctx.scrOff.toNat ∧
    (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w1 ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1) ?_ ?_
  · intro JsW1 hJsW1
    have hLt1 : (ctx.ploOff + c).toNat < wC.length := by rw [hPloAdd, hwCL]; omega
    sym =>
      fsteps
      ftactic =>
        have hAddr :
            workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
              (Ty.bits 64) (Arg.var ctx.ploOff).val (Arg.var c).val * 8 =
            workPtr + (ctx.ploOff + c) * 8#64 := rfl
        rw [hAddr]
        sym =>
          fsteps
          tactic =>
            refine hJsW1 () _ ⟨_, rfl, by rw [List.length_set, hwCL], ?_⟩
            rw [show ctx.ploOff.toNat + c.toNat = (ctx.ploOff + c).toNat from hPloAdd.symm]
            framecalc
  rintro ⟨⟩ m1 ⟨w1, hw1Eq, hw1L, hm1⟩
  clear hmc
  refine wp_join_let _ _ (fun (_ : Tup Val []) m2 =>
    ∃ w2 : List (BitVec 64), w2 = w1.set (ctx.phiOff.toNat + c.toNat) ph2 ∧
    w2.length = ctx.scrOff.toNat ∧
    (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2) ?_ ?_
  · intro JsW2 hJsW2
    have hLt2 : (ctx.phiOff + c).toNat < w1.length := by rw [hPhiAdd, hw1L]; omega
    sym =>
      fsteps
      ftactic =>
        have hAddr :
            workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
              (Ty.bits 64) (Arg.var ctx.phiOff).val (Arg.var c).val * 8 =
            workPtr + (ctx.phiOff + c) * 8#64 := rfl
        rw [hAddr]
        sym =>
          fsteps
          tactic =>
            refine hJsW2 () _ ⟨_, rfl, by rw [List.length_set, hw1L], ?_⟩
            rw [show ctx.phiOff.toNat + c.toNat = (ctx.phiOff + c).toNat from hPhiAdd.symm]
            framecalc
  rintro ⟨⟩ m2 ⟨w2, hw2Eq, hw2L, hm2⟩
  sym => fsteps; tactic => exact hNext w2 m2 (by rw [hw2Eq, hw1Eq]) hw2L hm2

private theorem bp_pass3_clamp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi s0 s1 s2 s3 : BitVec 64}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwML : wM.length = ctx.scrOff.toNat) (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (hHdr : wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
      f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
      0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM)
    (hW : ∀ m < ctx.mBV.toNat,
      let wl := wM.getD (ctx.wloOff.toNat + m) 0#64
      let wh := wM.getD (ctx.whiOff.toNat + m) 0#64
      f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
      f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1)
    (hU : ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
      (∀ m : Fin ctx.mBV.toNat,
        ExpNegBracket
          ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) - f64ValRat eRef))
          ((1 / 2) * (f64ValRat (wM.getD (ctx.ehiOff.toNat + m.val) 0#64) - f64ValRat eRef))
          (uLo m) (uHi m)) ∧
      f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
      (∀ m : Fin ctx.mBV.toNat,
        f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) ≤ uLo m / f64ValRat zHi ∧
        (f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) = 1 ∨
          uHi m / f64ValRat zLo ≤ f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64))))
    (hPipRaw : ∀ c : Fin ctx.ncBV.toNat,
      let pl := wM.getD (ctx.ploOff.toNat + c.val) 0#64
      let ph := wM.getD (ctx.phiOff.toNat + c.val) 0#64
      let dcs (m : Fin ctx.mBV.toNat) : List Nat :=
        (List.range (cws.getD (ctx.dkOff.toNat + m.val) 0#64).toNat).map fun t =>
          (cws.getD (ctx.dcsetOff.toNat + m.val * ctx.kcBV.toNat + t) 0#64).toNat
      f64IsFinite pl = true ∧ f64IsFinite ph = true ∧
      f64ValRat pl ≤ finSum (fun m : Fin ctx.mBV.toNat =>
        if c.val ∈ dcs m then f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) else 0) ∧
      finSum (fun m : Fin ctx.mBV.toNat =>
        if c.val ∈ dcs m then f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) else 0) ≤
        f64ValRat ph)
    (hPost : ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
      wws'.length = wLen →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (ok = true →
        ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
          decodeRuqPoolWords pws = some P ∧ decodeRuqCertWords P cws = some C ∧
          let hdrOut : List (BitVec 64) :=
            [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
              (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
          decodeRuqOutWords P C hdrOut = some O ∧ RuqRatCert P C O) →
      Q (ok, ()) m') :
    wp Γ Q X (bpPass3ClampSub workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo) mem := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hplo := ctx.hplo; have hphi := ctx.hphi; have hscr := ctx.hscr
  unfold ruqOutHdrWords at hplo hphi hscr
  let dcs (m : Fin ctx.mBV.toNat) : List Nat :=
    (List.range (cws.getD (ctx.dkOff.toNat + m.val) 0#64).toNat).map fun t =>
      (cws.getD (ctx.dcsetOff.toNat + m.val * ctx.kcBV.toNat + t) 0#64).toNat
  unfold bpPass3ClampSub
  refine wp_loop_inv (ts := [i64])
    (fun (c, ()) mc =>
      ∃ wC : List (BitVec 64),
        wC.length = ctx.scrOff.toNat ∧
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wC ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mc ∧
        c.toNat ≤ ctx.ncBV.toNat ∧
        (∀ idx < ctx.ploOff.toNat, wC.getD idx 0#64 = wM.getD idx 0#64) ∧
        (∀ j : Fin ctx.ncBV.toNat, c.toNat ≤ j.val →
          wC.getD (ctx.ploOff.toNat + j.val) 0#64 = wM.getD (ctx.ploOff.toNat + j.val) 0#64 ∧
          wC.getD (ctx.phiOff.toNat + j.val) 0#64 = wM.getD (ctx.phiOff.toNat + j.val) 0#64) ∧
        (∀ j : Fin ctx.ncBV.toNat, j.val < c.toNat →
          let pl := wC.getD (ctx.ploOff.toNat + j.val) 0#64
          let ph := wC.getD (ctx.phiOff.toNat + j.val) 0#64
          f64IsFinite pl = true ∧ 0 ≤ f64ValRat pl ∧ f64ValRat pl ≤ 1 ∧
          f64IsFinite ph = true ∧ 0 ≤ f64ValRat ph ∧ f64ValRat ph ≤ 1 ∧
          f64ValRat pl ≤ finSum (fun m : Fin ctx.mBV.toNat =>
            if j.val ∈ dcs m then f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) else 0) ∧
          (f64ValRat ph = 1 ∨
            finSum (fun m : Fin ctx.mBV.toNat =>
              if j.val ∈ dcs m then f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) else 0) ≤
              f64ValRat ph)))
    (fun (c, ()) _ => ctx.ncBV.toNat - c.toNat)
    (fun J hJ => ?_)
    (fun J (c, ()) mc ⟨wC, hwCL, hmc, hcLe, hPreEq, hUnclamped, hClamped⟩ ih => ?_)
  · sym => fsteps; tactic =>
      exact ⟨wM, hwML, hm, Nat.zero_le _, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
        fun _ h => by simp at h⟩
  · by_cases hcDone : ctx.ncBV.toNat ≤ c.toNat
    · have hcEq : c.toNat = ctx.ncBV.toNat := by omega
      sym =>
        fstep
        fstep
        ftactic =>
          exact bp_pass4_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx hwCL hwTL
            hmc (mk_bpPre4Inv ctx hwCL hPreEq hHdr hW hU (fun j => hClamped j (by omega))) hPost
    · have hcLt : c.toNat < ctx.ncBV.toNat := by omega
      have hploLt : c.toNat + ctx.ploOff.toNat < wC.length := by rw [hwCL]; omega
      have hphiLt : c.toNat + ctx.phiOff.toNat < wC.length := by rw [hwCL]; omega
      have hcRaw := hPipRaw ⟨c.toNat, hcLt⟩
      have hcUn := hUnclamped ⟨c.toNat, hcLt⟩ (Nat.le_refl _)
      have hplEq : wC[c.toNat + ctx.ploOff.toNat]'hploLt =
          wM.getD (ctx.ploOff.toNat + c.toNat) 0#64 := by
        rw [bp_getElem_eq_getD_eq wC hploLt (j := ctx.ploOff.toNat + c.toNat) (by omega), hcUn.1]
      have hphEq : wC[c.toNat + ctx.phiOff.toNat]'hphiLt =
          wM.getD (ctx.phiOff.toNat + c.toNat) 0#64 := by
        rw [bp_getElem_eq_getD_eq wC hphiLt (j := ctx.phiOff.toNat + c.toNat) (by omega), hcUn.2]
      have hplF : f64IsFinite (wC[c.toNat + ctx.ploOff.toNat]'hploLt) = true := by
        rw [hplEq]; exact hcRaw.1
      have hphF : f64IsFinite (wC[c.toNat + ctx.phiOff.toNat]'hphiLt) = true := by
        rw [hphEq]; exact hcRaw.2.1
      have hSumLoNN : 0 ≤ finSum (fun m : Fin ctx.mBV.toNat =>
          if c.toNat ∈ dcs m then f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) else 0) := by
        rw [← partSumQ_eq_finSum]
        refine partSumQ_nonneg (fun j => ?_) _
        by_cases hj : j < ctx.mBV.toNat
        · simp only [hj, ↓reduceDIte]
          by_cases hmem : c.toNat ∈ dcs ⟨j, hj⟩
          · simp only [hmem, ↓reduceIte]; exact (hW j hj).2.1
          · simp only [hmem, ↓reduceIte]; exact Rat.le_refl
        · simp only [hj, ↓reduceDIte]; exact Rat.le_refl
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_let _ _ (fun (pl1, ()) m' =>
            m' = mc ∧ f64IsFinite pl1 = true ∧ 0 ≤ f64ValRat pl1 ∧
            f64ValRat pl1 ≤ finSum (fun m : Fin ctx.mBV.toNat =>
              if c.toNat ∈ dcs m then f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) else 0))
            ?_ ?_
          · intro Js1 hJs1
            sym =>
              fsteps_nogrp
              · tactic => exact hJs1 _ mc ⟨rfl, f64IsFinite_zero_c,
                  by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                  by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; exact hSumLoNN⟩
              · tactic =>
                  have hge := fcmpLeaf_lt_false_ge hplF f64IsFinite_zero_c (by assumption)
                  rw [f64ValRat_zero] at hge
                  exact hJs1 _ mc ⟨rfl, hplF, hge, by rw [hplEq]; exact hcRaw.2.2.1⟩
          rintro ⟨pl1, ⟨⟩⟩ m' ⟨hm', hpl1F, hpl10, hpl1Le⟩; subst m'
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_let _ _ (fun (pl2, ()) m' =>
                m' = mc ∧ f64IsFinite pl2 = true ∧ 0 ≤ f64ValRat pl2 ∧ f64ValRat pl2 ≤ 1 ∧
                f64ValRat pl2 ≤ finSum (fun m : Fin ctx.mBV.toNat =>
                  if c.toNat ∈ dcs m then f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64)
                  else 0)) ?_ ?_
              · intro Js2 hJs2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgt1 : 1 < f64ValRat pl1 := by
                        have h := (fcmpLeaf_eq_rat_gt hpl1F f64IsFinite_one_c).mp (by assumption)
                        rwa [f64ValRat_one] at h
                      exact hJs2 _ mc ⟨rfl, f64IsFinite_one_c,
                        by change 0 ≤ f64ValRat 0x3FF0000000000000#64; rw [f64ValRat_one]; grind,
                        by change f64ValRat 0x3FF0000000000000#64 ≤ 1; rw [f64ValRat_one]
                           exact Rat.le_refl,
                        by change f64ValRat 0x3FF0000000000000#64 ≤ _; rw [f64ValRat_one]; grind⟩
                  · tactic =>
                      have hle1 : f64ValRat pl1 ≤ 1 := by
                        have h := fcmpLeaf_gt_false_le hpl1F f64IsFinite_one_c (by assumption)
                        rwa [f64ValRat_one] at h
                      exact hJs2 _ mc ⟨rfl, hpl1F, hpl10, hle1, hpl1Le⟩
              rintro ⟨pl2, ⟨⟩⟩ m' ⟨hm', hpl2F, hpl20, hpl21, hpl2Le⟩; subst m'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_let _ _ (fun (ph1, ()) m' =>
                    m' = mc ∧ f64IsFinite ph1 = true ∧ 0 ≤ f64ValRat ph1 ∧
                    finSum (fun m : Fin ctx.mBV.toNat =>
                      if c.toNat ∈ dcs m then f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64)
                      else 0) ≤ f64ValRat ph1) ?_ ?_
                  · intro Js3 hJs3
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hphLt0 :
                              f64ValRat (wM.getD (ctx.phiOff.toNat + c.toNat) 0#64) < 0 := by
                            have h :=
                              (fcmpLeaf_eq_rat_lt hphF f64IsFinite_zero_c).mp (by assumption)
                            rw [f64ValRat_zero, hphEq] at h; exact h
                          exact hJs3 _ mc ⟨rfl, f64IsFinite_zero_c,
                            by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                            by change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero]
                               have := hcRaw.2.2.2; grind⟩
                      · tactic =>
                          have hge := fcmpLeaf_lt_false_ge hphF f64IsFinite_zero_c (by assumption)
                          rw [f64ValRat_zero] at hge
                          exact hJs3 _ mc ⟨rfl, hphF, hge, by rw [hphEq]; exact hcRaw.2.2.2⟩
                  rintro ⟨ph1, ⟨⟩⟩ m' ⟨hm', hph1F, hph10, hph1Ge⟩; subst m'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_let _ _ (fun (ph2, ()) m' =>
                        m' = mc ∧ f64IsFinite ph2 = true ∧ 0 ≤ f64ValRat ph2 ∧ f64ValRat ph2 ≤ 1 ∧
                        (f64ValRat ph2 = 1 ∨
                          finSum (fun m : Fin ctx.mBV.toNat =>
                            if c.toNat ∈ dcs m then
                              f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) else 0) ≤
                            f64ValRat ph2)) ?_ ?_
                      · intro Js4 hJs4
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hJs4 _ mc ⟨rfl, f64IsFinite_one_c,
                              by
                                change 0 ≤ f64ValRat 0x3FF0000000000000#64
                                rw [f64ValRat_one]; grind,
                              by change f64ValRat 0x3FF0000000000000#64 ≤ 1; rw [f64ValRat_one]
                                 exact Rat.le_refl, Or.inl f64ValRat_one⟩
                          · tactic =>
                              have hle1 : f64ValRat ph1 ≤ 1 := by
                                have h := fcmpLeaf_gt_false_le hph1F f64IsFinite_one_c
                                  (by assumption)
                                rwa [f64ValRat_one] at h
                              exact hJs4 _ mc ⟨rfl, hph1F, hph10, hle1, Or.inr hph1Ge⟩
                      rintro ⟨ph2, ⟨⟩⟩ m' ⟨hm', hph2F, hph20, hph21, hph2Ge⟩; subst m'
                      refine bp_pass3_clamp_store_wp ctx hwCL hcLt hmc
                        fun w2 m2 hw2Eq hw2L hm2 => ?_
                      dsimp only at hw2Eq
                      have hc1N := bp_bv_add1_toNat (a := c) (by omega)
                      refine ih (c + (1 : BitVec 64), ()) m2 (by dsimp only; rw [hc1N]; omega) ?_
                      dsimp only
                      refine ⟨w2, hw2L, hm2, by rw [hc1N]; omega, fun idx hidx => ?_,
                        fun j hj => ?_, fun j hj => ?_⟩
                      · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                        exact hPreEq idx hidx
                      · rw [hc1N] at hj; have := j.isLt
                        rw [hw2Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega),
                          bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                        exact hUnclamped j (by omega)
                      · rw [hc1N] at hj; have := j.isLt
                        by_cases hjc : j.val = c.toNat
                        · rw [hjc, hw2Eq, bp_getD_set_ne _ _ (by omega),
                            bp_getD_set_eq _ _ (by rw [hwCL]; omega),
                            bp_getD_set_eq _ _ (by rw [List.length_set, hwCL]; omega)]
                          exact ⟨hpl2F, hpl20, hpl21, hph2F, hph20, hph21, hpl2Le, hph2Ge⟩
                        · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega),
                            bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                          exact hClamped j (by omega)

/-! ## 3. Pass 3b: Accumulate `pip_lo[cid], pip_hi[cid]` (`bpPass3AccSub`) -/

private theorem bp_pass3_acc_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi s0 s1 s2 s3 : BitVec 64}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwML : wM.length = ctx.scrOff.toNat) (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (hHdr : wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
      f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
      0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM)
    (hW : ∀ m < ctx.mBV.toNat,
      let wl := wM.getD (ctx.wloOff.toNat + m) 0#64
      let wh := wM.getD (ctx.whiOff.toNat + m) 0#64
      f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
      f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1)
    (hU : ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
      (∀ m : Fin ctx.mBV.toNat,
        ExpNegBracket
          ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) - f64ValRat eRef))
          ((1 / 2) * (f64ValRat (wM.getD (ctx.ehiOff.toNat + m.val) 0#64) - f64ValRat eRef))
          (uLo m) (uHi m)) ∧
      f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
      (∀ m : Fin ctx.mBV.toNat,
        f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) ≤ uLo m / f64ValRat zHi ∧
        (f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) = 1 ∨
          uHi m / f64ValRat zLo ≤ f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64))))
    (hZero : ∀ c < ctx.ncBV.toNat,
      wM.getD (ctx.ploOff.toNat + c) 0#64 = 0#64 ∧ wM.getD (ctx.phiOff.toNat + c) 0#64 = 0#64)
    (hPost : ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
      wws'.length = wLen →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (ok = true →
        ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
          decodeRuqPoolWords pws = some P ∧ decodeRuqCertWords P cws = some C ∧
          let hdrOut : List (BitVec 64) :=
            [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
              (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
          decodeRuqOutWords P C hdrOut = some O ∧ RuqRatCert P C O) →
      Q (ok, ()) m') :
    wp Γ Q X (bpPass3AccSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo) mem := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr; have hDed := ctx.hDedup
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hnpM : ctx.npBV.toNat ≤ 4096 := by rw [ctx.hnpEq]; exact hPool.2.2.2.2.2.2.2.2.2.2.1
  have hkcM : ctx.kcBV.toNat ≤ 63 := by rw [ctx.hkcEq]; exact hPool.2.2.2.2.2.2.2.2.2.2.2.1
  have hmNP : ctx.mBV.toNat ≤ ctx.npBV.toNat := by rw [ctx.hmEq, ctx.hnpEq]; exact hCert.2.2.2.2.1
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hplo := ctx.hplo
  have hphi := ctx.hphi; have hscr := ctx.hscr; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hcLen : cws.length =
      ruqCertHdrWords + ctx.npBV.toNat + ctx.mBV.toNat * (3 + ctx.kcBV.toNat) := by
    have h := hCert.2.2.2.2.2.2.2.2.2.2.2
    unfold ruqCertBytesSize at h; rw [← ctx.hnpEq, ← ctx.hmEq, ← ctx.hkcEq] at h; omega
  have hScrBig : ctx.scrOff.toNat + 4 < 2 ^ 60 := by unfold ruqOutHdrWords at hscr; omega
  have hwFit := ctx.hwFit
  have hFail : ∀ (wC : List (BitVec 64)) (m' : Mem 64), wC.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wC ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m' :=
    fun wC m' hwl hm' => by
      have hj := bp_array64_join_scr4 workPtr ctx.scrOff wC wTail s0 s1 s2 s3 hwl hScrBig
      exact hPost false (wC ++ [s0, s1, s2, s3] ++ wTail) m'
        (by simp only [List.length_append, List.length_cons, List.length_nil, hwl, hwTL]; omega)
        (by rw [← hj]; exact sep_cast hm' (by fperm)) (fun h => Bool.noConfusion h)
  let dcs (m : Nat) : List Nat :=
    (List.range (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat).map fun t =>
      (cws.getD (ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t) 0#64).toNat
  let sumLo (c m : Nat) : Rat :=
    partSumQ (fun j => if c ∈ dcs j then f64ValRat (wM.getD (ctx.wloOff.toNat + j) 0#64) else 0) m
  let sumHi (c m : Nat) : Rat :=
    partSumQ (fun j => if c ∈ dcs j then f64ValRat (wM.getD (ctx.whiOff.toNat + j) 0#64) else 0) m
  unfold ruqOutHdrWords at hwlo hwhi hplo hphi hscr
  unfold ruqCertHdrWords at hdk hdcset hcLen
  unfold bpPass3AccSub
  refine wp_loop_inv (ts := [i64])
    (fun (m, ()) mm =>
      ∃ wA : List (BitVec 64),
        wA.length = ctx.scrOff.toNat ∧
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wA ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm ∧
        m.toNat ≤ ctx.mBV.toNat ∧
        (∀ idx < ctx.ploOff.toNat, wA.getD idx 0#64 = wM.getD idx 0#64) ∧
        (∀ c < ctx.ncBV.toNat,
          let pl := wA.getD (ctx.ploOff.toNat + c) 0#64
          let ph := wA.getD (ctx.phiOff.toNat + c) 0#64
          f64IsFinite pl = true ∧ f64IsFinite ph = true ∧
          f64ValRat pl ≤ sumLo c m.toNat ∧ sumHi c m.toNat ≤ f64ValRat ph))
    (fun (m, ()) _ => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_)
    (fun J (m, ()) mm ⟨wA, hwAL, hmm, hmLe, hPreA, hAccA⟩ ih => ?_)
  · sym => fsteps; tactic =>
      refine ⟨wM, hwML, hm, Nat.zero_le _, fun _ _ => rfl, fun c hc => ?_⟩
      obtain ⟨h0l, h0h⟩ := hZero c hc
      rw [h0l, h0h]; dsimp only [sumLo, sumHi]
      rw [show (0 : BitVec 64).toNat = 0 from rfl, partSumQ_zero, partSumQ_zero, f64ValRat_zero]
      exact ⟨f64IsFinite_zero_c, f64IsFinite_zero_c, Rat.le_refl, Rat.le_refl⟩
  · by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEq : m.toNat = ctx.mBV.toNat := by omega
      sym =>
        fsteps_nogrp
        ftactic =>
          have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat := hCert.2.2.2.2.2.1
          have hHdrA : wA.getD 4 0#64 = eRef ∧ wA.getD 5 0#64 = zLo ∧ wA.getD 6 0#64 = zHi ∧
              f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
              0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wA :=
            ⟨by rw [hPreA 4 (by omega)]; exact hHdr.1,
             by rw [hPreA 5 (by omega)]; exact hHdr.2.1,
             by rw [hPreA 6 (by omega)]; exact hHdr.2.2.1,
             hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.1,
             hHdr.2.2.2.2.2.2.2.1,
             ebicValid_of_prefix_eq hHdr.2.2.2.2.2.2.2.2 (hPreA 4 (by omega))
               (fun k hk => hPreA _ (by
                 have := congrArg BitVec.toNat ctx.hmEq; unfold ruqOutHdrWords; omega))
               (fun k hk => hPreA _ (by
                 have := congrArg BitVec.toNat ctx.hmEq; unfold ruqOutHdrWords; omega))
               hbestLt⟩
          have hWA : ∀ k < ctx.mBV.toNat,
              let wl := wA.getD (ctx.wloOff.toNat + k) 0#64
              let wh := wA.getD (ctx.whiOff.toNat + k) 0#64
              f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
              f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1 := fun k hk => by
            rw [hPreA _ (by omega), hPreA _ (by omega)]; exact hW k hk
          have hUA : ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
              (∀ k : Fin ctx.mBV.toNat,
                ExpNegBracket
                  ((1 / 2) * (f64ValRat (wA.getD (ruqOutHdrWords + k.val) 0#64) - f64ValRat eRef))
                  ((1 / 2) * (f64ValRat (wA.getD (ctx.ehiOff.toNat + k.val) 0#64) - f64ValRat eRef))
                  (uLo k) (uHi k)) ∧
              f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
              (∀ k : Fin ctx.mBV.toNat,
                f64ValRat (wA.getD (ctx.wloOff.toNat + k.val) 0#64) ≤ uLo k / f64ValRat zHi ∧
                (f64ValRat (wA.getD (ctx.whiOff.toNat + k.val) 0#64) = 1 ∨
                  uHi k / f64ValRat zLo ≤
                    f64ValRat (wA.getD (ctx.whiOff.toNat + k.val) 0#64))) := by
            obtain ⟨uLo, uHi, h1, h2, h3, h4⟩ := hU
            refine ⟨uLo, uHi, fun k => ?_, h2, h3, fun k => ?_⟩
            · rw [hPreA _ (by unfold ruqOutHdrWords; omega),
                hPreA _ (by have := ctx.hehi; unfold ruqOutHdrWords at this; omega)]
              exact h1 k
            · rw [hPreA _ (by omega), hPreA _ (by omega)]; exact h4 k
          refine bp_pass3_clamp_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx
            hwAL hwTL hmm hHdrA hWA hUA (fun c => ?_) hPost
          have ha := hAccA c.val c.isLt
          rw [hmEq] at ha
          have hEqLo : sumLo c.val ctx.mBV.toNat =
              finSum (fun k : Fin ctx.mBV.toNat =>
                if c.val ∈ dcs k.val then f64ValRat (wA.getD (ctx.wloOff.toNat + k.val) 0#64)
                else 0) := by
            rw [← partSumQ_eq_finSum]
            refine partSumQ_congr ctx.mBV.toNat fun j hj => ?_
            simp only [hj, ↓reduceDIte, hPreA (ctx.wloOff.toNat + j) (by omega)]
          have hEqHi : sumHi c.val ctx.mBV.toNat =
              finSum (fun k : Fin ctx.mBV.toNat =>
                if c.val ∈ dcs k.val then f64ValRat (wA.getD (ctx.whiOff.toNat + k.val) 0#64)
                else 0) := by
            rw [← partSumQ_eq_finSum]
            refine partSumQ_congr ctx.mBV.toNat fun j hj => ?_
            simp only [hj, ↓reduceDIte, hPreA (ctx.whiOff.toNat + j) (by omega)]
          rw [hEqLo, hEqHi] at ha
          exact ha
    · have hmLt : m.toNat < ctx.mBV.toNat := by omega
      have hwloLt : m.toNat + ctx.wloOff.toNat < wA.length := by rw [hwAL]; omega
      have hwhiLt : m.toNat + ctx.whiOff.toNat < wA.length := by rw [hwAL]; omega
      have hdkLt : m.toNat + ctx.dkOff.toNat < cws.length := by
        have := Nat.mul_le_mul_left ctx.mBV.toNat (show 3 ≤ 3 + ctx.kcBV.toNat by omega); omega
      have hdedM := hDed.2.1 m.toNat (by rw [← ctx.hmEq]; exact hmLt)
      let wl := wA[m.toNat + ctx.wloOff.toNat]'hwloLt
      let wh := wA[m.toNat + ctx.whiOff.toNat]'hwhiLt
      let km := cws[m.toNat + ctx.dkOff.toNat]'hdkLt
      have hwlD : wl = wM.getD (ctx.wloOff.toNat + m.toNat) 0#64 := by
        dsimp only [wl]
        rw [bp_getElem_eq_getD_eq wA hwloLt (j := ctx.wloOff.toNat + m.toNat) (by omega),
          hPreA _ (by omega)]
      have hwhD : wh = wM.getD (ctx.whiOff.toNat + m.toNat) 0#64 := by
        dsimp only [wh]
        rw [bp_getElem_eq_getD_eq wA hwhiLt (j := ctx.whiOff.toNat + m.toNat) (by omega),
          hPreA _ (by omega)]
      have hkmD : km = cws.getD (ctx.dkOff.toNat + m.toNat) 0#64 :=
        bp_getElem_eq_getD_eq cws hdkLt (j := ctx.dkOff.toNat + m.toNat) (by omega)
      have hkmLe : km.toNat ≤ ctx.kcBV.toNat := by
        rw [hkmD, ctx.hkcEq]
        have h := hdedM.2.2.1
        simpa only [show ctx.dkOff.toNat + m.toNat =
          ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
            (cws.getD 2 0#64).toNat + m.toNat by
          rw [hdk, ctx.hnpEq, ctx.hmEq]; unfold ruqCertHdrWords; omega] using h
      have hsortM : StrictlySorted (dcs m.toNat) := by
        have h := hdedM.2.2.2.1
        have hdkE : ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
            (cws.getD 2 0#64).toNat + m.toNat = ctx.dkOff.toNat + m.toNat := by
          rw [hdk, ctx.hnpEq, ctx.hmEq]; unfold ruqCertHdrWords; omega
        have hdcE : ∀ t, ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
            (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
            m.toNat * (pws.getD 6 0#64).toNat + t =
            ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t := fun t => by
          rw [hdcset, ctx.hnpEq, ctx.hmEq, ctx.hkcEq]; unfold ruqCertHdrWords; omega
        simpa only [dcs, hdkE, hdcE] using h
      have hbndM : ∀ c ∈ dcs m.toNat, c < ctx.ncBV.toNat := by
        have h := hdedM.2.2.2.2
        have hdkE : ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
            (cws.getD 2 0#64).toNat + m.toNat = ctx.dkOff.toNat + m.toNat := by
          rw [hdk, ctx.hnpEq, ctx.hmEq]; unfold ruqCertHdrWords; omega
        have hdcE : ∀ t, ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
            (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
            m.toNat * (pws.getD 6 0#64).toNat + t =
            ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t := fun t => by
          rw [hdcset, ctx.hnpEq, ctx.hmEq, ctx.hkcEq]; unfold ruqCertHdrWords; omega
        rw [ctx.hncEq]; simpa only [dcs, hdkE, hdcE] using h
      have hMulMBd : m.toNat * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hmLt)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (t, ()) mt =>
              ∃ wT : List (BitVec 64),
                wT.length = ctx.scrOff.toNat ∧
                (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wT ⋆
                  cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
                  cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
                  cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
                  cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
                  array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mt ∧
                t.toNat ≤ km.toNat ∧
                (∀ idx < ctx.ploOff.toNat, wT.getD idx 0#64 = wM.getD idx 0#64) ∧
                (∀ c < ctx.ncBV.toNat,
                  let pl := wT.getD (ctx.ploOff.toNat + c) 0#64
                  let ph := wT.getD (ctx.phiOff.toNat + c) 0#64
                  let hit := ∃ u < t.toNat,
                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat = c
                  f64IsFinite pl = true ∧ f64IsFinite ph = true ∧
                  f64ValRat pl ≤ sumLo c m.toNat + (if hit then f64ValRat wl else 0) ∧
                  sumHi c m.toNat + (if hit then f64ValRat wh else 0) ≤ f64ValRat ph))
            (fun (t, ()) _ => km.toNat - t.toNat)
            (fun Jt hJt => ?_)
            (fun Jt (t, ()) mt ⟨wT, hwTL', hmt, htLe, hPreT, hAccT⟩ ihT => ?_)
          · sym => fsteps; tactic =>
              refine ⟨wA, hwAL, hmm, Nat.zero_le _, hPreA, fun c hc => ?_⟩
              have ha := hAccA c hc
              have hno : ¬∃ u < (0 : BitVec 64).toNat,
                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat =
                    c := by
                rintro ⟨u, hu, _⟩; simp at hu
              simp only [hno, ↓reduceIte, Rat.add_zero]; exact ha
          · by_cases htDone : km.toNat ≤ t.toNat
            · have htEq : t.toNat = km.toNat := by omega
              sym =>
                fsteps
                · tactic => rw [bp_bv_add1_toNat (by omega)]; omega
                · tactic =>
                    have hm1N := bp_bv_add1_toNat (a := m) (by omega)
                    refine ⟨wT, hwTL', hmt, by rw [hm1N]; omega, hPreT, fun c hc => ?_⟩
                    have ha := hAccT c hc
                    have hhitIff :
                        (∃ u < t.toNat, (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                          u) 0#64).toNat = c) ↔ c ∈ dcs m.toNat := by
                      dsimp only [dcs]; rw [← hkmD, htEq]
                      simp only [List.mem_map, List.mem_range]
                    rw [hm1N]; dsimp only [sumLo, sumHi]
                    rw [partSumQ_succ, partSumQ_succ, ← hwlD, ← hwhD]
                    by_cases hmem : c ∈ dcs m.toNat
                    · have hh := hhitIff.mpr hmem
                      simp only [hh, hmem, ↓reduceIte] at ha ⊢; exact ha
                    · have hh : ¬∃ u < t.toNat, (cws.getD (ctx.dcsetOff.toNat +
                          m.toNat * ctx.kcBV.toNat + u) 0#64).toNat = c := fun h =>
                        hmem (hhitIff.mp h)
                      simp only [hh, hmem, ↓reduceIte, Rat.add_zero] at ha ⊢; exact ha
            · have htLt : t.toNat < km.toNat := by omega
              have hdcLt : t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat <
                  cws.length := by
                have h1 : m.toNat * ctx.kcBV.toNat + t.toNat < ctx.mBV.toNat * ctx.kcBV.toNat := by
                  have hmul : (m.toNat + 1) * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                rw [Nat.mul_add] at hcLen; omega
              let cid := cws[t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat]'hdcLt
              have hcidD : cid = cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                  t.toNat) 0#64 :=
                bp_getElem_eq_getD_eq cws hdcLt
                  (j := ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t.toNat) (by omega)
              have hcidMem : cid.toNat ∈ dcs m.toNat := by
                dsimp only [dcs]; rw [← hkmD, List.mem_map]
                exact ⟨t.toNat, List.mem_range.mpr htLt, by rw [← hcidD]⟩
              have hcidLt : cid.toNat < ctx.ncBV.toNat := hbndM cid.toNat hcidMem
              have hcidFresh : ¬∃ u < t.toNat,
                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat =
                    cid.toNat := by
                rintro ⟨u, hu, heq⟩
                have hdLen : (dcs m.toNat).length = km.toNat := by
                  dsimp only [dcs]; rw [List.length_map, List.length_range, ← hkmD]
                have hne := strictlySorted_ne_of_lt hsortM hu (by rw [hdLen]; exact htLt)
                dsimp only [dcs] at hne
                simp only [List.getElem_map, List.getElem_range] at hne
                have hne2 :
                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat ≠
                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                      t.toNat) 0#64).toNat :=
                  hne
                rw [← hcidD] at hne2; exact hne2 heq
              have hploCidLt : ctx.ploOff.toNat + cid.toNat < wT.length := by rw [hwTL']; omega
              have hphiCidLt : ctx.phiOff.toNat + cid.toNat < wT.length := by rw [hwTL']; omega
              sym =>
                fsteps_nogrp
                fcall hAddLo; rename_i plNew hplNew; fsteps_nogrp
                fcall hAddHi; rename_i phNew hphNew; fsteps_nogrp
                · ftactic =>
                    have hplF : f64IsFinite plNew = true :=
                      (f64IsFinite_iff_expMask plNew).mpr (by assumption)
                    have hphF : f64IsFinite phNew = true :=
                      (f64IsFinite_iff_expMask phNew).mpr (by assumption)
                    obtain ⟨_, _, haddL⟩ := hplNew hplF
                    obtain ⟨_, _, haddH⟩ := hphNew hphF
                    rw [bp_getElem_eq_getD_eq wT _ (j := ctx.ploOff.toNat + cid.toNat)
                      (by dsimp only [cid])] at haddL
                    rw [bp_getElem_eq_getD_eq wT _ (j := ctx.phiOff.toNat + cid.toNat)
                      (by dsimp only [cid])] at haddH
                    have hPloAdd : (ctx.ploOff + cid).toNat = ctx.ploOff.toNat + cid.toNat :=
                      bp_bv_add_toNat_small (by omega)
                    have hPhiAdd : (ctx.phiOff + cid).toNat = ctx.phiOff.toNat + cid.toNat :=
                      bp_bv_add_toNat_small (by omega)
                    refine wp_join_let _ _ (fun (_ : Tup Val []) m1 =>
                      ∃ w1 : List (BitVec 64), w1 = wT.set (ctx.ploOff.toNat + cid.toNat) plNew ∧
                      w1.length = ctx.scrOff.toNat ∧
                      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w1 ⋆
                        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
                        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
                        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
                        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
                        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1) ?_ ?_
                    · intro JsW1 hJsW1
                      have hLt1 : (ctx.ploOff + cid).toNat < wT.length := by
                        rw [hPloAdd, hwTL']; omega
                      sym =>
                        fsteps
                        tactic =>
                          refine hJsW1 () _ ⟨_, rfl, by rw [List.length_set, hwTL'], ?_⟩
                          rw [show ctx.ploOff.toNat + cid.toNat = cid.toNat + ctx.ploOff.toNat
                            by omega]
                          framecalc
                    rintro ⟨⟩ m1 ⟨w1, hw1Eq, hw1L, hm1⟩
                    clear hmt
                    refine wp_join_let _ _ (fun (_ : Tup Val []) m2 =>
                      ∃ w2 : List (BitVec 64), w2 = w1.set (ctx.phiOff.toNat + cid.toNat) phNew ∧
                      w2.length = ctx.scrOff.toNat ∧
                      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
                        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
                        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
                        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
                        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
                        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2) ?_ ?_
                    · intro JsW2 hJsW2
                      have hLt2 : (ctx.phiOff + cid).toNat < w1.length := by
                        rw [hPhiAdd, hw1L]; omega
                      sym =>
                        fsteps
                        ftactic =>
                          have hAddr :
                              workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
                                (Ty.bits 64) (Arg.var ctx.phiOff).val (Arg.var cid).val * 8 =
                              workPtr + (ctx.phiOff + cid) * 8#64 := rfl
                          rw [hAddr]
                          sym =>
                            fsteps
                            tactic =>
                              refine hJsW2 () _ ⟨_, rfl, by rw [List.length_set, hw1L], ?_⟩
                              rw [show ctx.phiOff.toNat + cid.toNat = (ctx.phiOff + cid).toNat
                                from hPhiAdd.symm]
                              framecalc
                    rintro ⟨⟩ m2 ⟨w2, hw2Eq, hw2L, hm2⟩
                    sym =>
                      fsteps
                      · tactic => rw [bp_bv_add1_toNat (by omega)]; omega
                      · tactic =>
                          have ht1N := bp_bv_add1_toNat (a := t) (by omega)
                          refine ⟨w2, hw2L, hm2, by rw [ht1N]; omega, fun idx hidx => ?_,
                            fun c hc => ?_⟩
                          · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq,
                              bp_getD_set_ne _ _ (by omega)]
                            exact hPreT idx hidx
                          · rw [ht1N]
                            by_cases hcc : c = cid.toNat
                            · subst hcc
                              rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq,
                                bp_getD_set_eq _ _ hploCidLt,
                                bp_getD_set_eq _ _ (by rw [List.length_set]; exact hphiCidLt)]
                              have hhitNew : ∃ u < t.toNat + 1,
                                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                                    0#64).toNat = cid.toNat :=
                                ⟨t.toNat, by omega, by rw [← hcidD]⟩
                              have hprev := hAccT cid.toNat hcidLt
                              simp only [hcidFresh, ↓reduceIte, Rat.add_zero] at hprev
                              simp only [hhitNew, ↓reduceIte]
                              exact ⟨hplF, hphF, by grind, by grind⟩
                            · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq,
                                bp_getD_set_ne _ _ (by omega),
                                bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                              have hhitSame :
                                  (∃ u < t.toNat + 1,
                                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                                      0#64).toNat = c) ↔
                                  (∃ u < t.toNat,
                                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                                      0#64).toNat = c) := by
                                constructor
                                · rintro ⟨u, hu, heq⟩
                                  by_cases hut : u = t.toNat
                                  · subst hut; rw [← hcidD] at heq; exact absurd heq.symm hcc
                                  · exact ⟨u, by omega, heq⟩
                                · rintro ⟨u, hu, heq⟩; exact ⟨u, by omega, heq⟩
                              have hprev := hAccT c hc
                              by_cases hh : ∃ u < t.toNat,
                                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                                    0#64).toNat = c
                              · have hh' := hhitSame.mpr hh
                                simp only [hh, hh', ↓reduceIte] at hprev ⊢; exact hprev
                              · have hh' : ¬∃ u < t.toNat + 1,
                                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                                      0#64).toNat = c := fun h => hh (hhitSame.mp h)
                                simp only [hh, hh', ↓reduceIte] at hprev ⊢; exact hprev
                · tactic => exact hFail wT mt hwTL' hmt
                · tactic => exact hFail wT mt hwTL' hmt

/-! ## 4. Pass 3a: Zero `pip_lo[c], pip_hi[c]` (`bpPass3ZeroSub`, `<= std3`) -/

/-- Full Pass-3 WP proof (`bpPass3ZeroSub` → `bpPass3AccSub` → `bpPass3ClampSub` → `bp_pass4_wp`,
`<= std3`, `0` sorry). -/
public theorem bp_pass3_zero_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi s0 s1 s2 s3 : BitVec 64}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwML : wM.length = ctx.scrOff.toNat) (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (hHdr : wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
      f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
      0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM)
    (hW : ∀ m < ctx.mBV.toNat,
      let wl := wM.getD (ctx.wloOff.toNat + m) 0#64
      let wh := wM.getD (ctx.whiOff.toNat + m) 0#64
      f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
      f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1)
    (hU : ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
      (∀ m : Fin ctx.mBV.toNat,
        ExpNegBracket
          ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) - f64ValRat eRef))
          ((1 / 2) * (f64ValRat (wM.getD (ctx.ehiOff.toNat + m.val) 0#64) - f64ValRat eRef))
          (uLo m) (uHi m)) ∧
      f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
      (∀ m : Fin ctx.mBV.toNat,
        f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) ≤ uLo m / f64ValRat zHi ∧
        (f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) = 1 ∨
          uHi m / f64ValRat zLo ≤ f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64))))
    (hPost : ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
      wws'.length = wLen →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (ok = true →
        ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
          decodeRuqPoolWords pws = some P ∧ decodeRuqCertWords P cws = some C ∧
          let hdrOut : List (BitVec 64) :=
            [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
              (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
          decodeRuqOutWords P C hdrOut = some O ∧ RuqRatCert P C O) →
      Q (ok, ()) m') :
    wp Γ Q X (bpPass3ZeroSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo) mem := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hplo := ctx.hplo; have hphi := ctx.hphi; have hscr := ctx.hscr
  unfold ruqOutHdrWords at hplo hphi hscr
  unfold bpPass3ZeroSub
  refine wp_loop_inv (ts := [i64])
    (fun (c, ()) mc =>
      ∃ wZ : List (BitVec 64),
        wZ.length = ctx.scrOff.toNat ∧
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wZ ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mc ∧
        c.toNat ≤ ctx.ncBV.toNat ∧
        (∀ idx < ctx.ploOff.toNat, wZ.getD idx 0#64 = wM.getD idx 0#64) ∧
        (∀ j < c.toNat, wZ.getD (ctx.ploOff.toNat + j) 0#64 = 0#64 ∧
          wZ.getD (ctx.phiOff.toNat + j) 0#64 = 0#64))
    (fun (c, ()) _ => ctx.ncBV.toNat - c.toNat)
    (fun J hJ => ?_)
    (fun J (c, ()) mc ⟨wZ, hwZL, hmc, hcLe, hPreZ, hZSoFar⟩ ih => ?_)
  · sym => fsteps; tactic =>
      exact ⟨wM, hwML, hm, Nat.zero_le _, fun _ _ => rfl, fun _ h => by simp at h⟩
  · by_cases hcDone : ctx.ncBV.toNat ≤ c.toNat
    · have hcEq : c.toNat = ctx.ncBV.toNat := by omega
      sym =>
        fsteps_nogrp
        ftactic =>
          have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat := hCert.2.2.2.2.2.1
          have hHdrZ : wZ.getD 4 0#64 = eRef ∧ wZ.getD 5 0#64 = zLo ∧ wZ.getD 6 0#64 = zHi ∧
              f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
              0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wZ :=
            ⟨by rw [hPreZ 4 (by omega)]; exact hHdr.1,
             by rw [hPreZ 5 (by omega)]; exact hHdr.2.1,
             by rw [hPreZ 6 (by omega)]; exact hHdr.2.2.1,
             hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.1,
             hHdr.2.2.2.2.2.2.2.1,
             ebicValid_of_prefix_eq hHdr.2.2.2.2.2.2.2.2 (hPreZ 4 (by omega))
               (fun k hk => hPreZ _ (by
                 have := congrArg BitVec.toNat ctx.hmEq; unfold ruqOutHdrWords; omega))
               (fun k hk => hPreZ _ (by
                 have := congrArg BitVec.toNat ctx.hmEq; unfold ruqOutHdrWords; omega))
               hbestLt⟩
          have hWZ : ∀ k < ctx.mBV.toNat,
              let wl := wZ.getD (ctx.wloOff.toNat + k) 0#64
              let wh := wZ.getD (ctx.whiOff.toNat + k) 0#64
              f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
              f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1 := fun k hk => by
            rw [hPreZ _ (by have := ctx.hwlo; unfold ruqOutHdrWords at this; omega),
              hPreZ _ (by have := ctx.hwhi; unfold ruqOutHdrWords at this; omega)]
            exact hW k hk
          have hUZ : ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
              (∀ k : Fin ctx.mBV.toNat,
                ExpNegBracket
                  ((1 / 2) * (f64ValRat (wZ.getD (ruqOutHdrWords + k.val) 0#64) - f64ValRat eRef))
                  ((1 / 2) * (f64ValRat (wZ.getD (ctx.ehiOff.toNat + k.val) 0#64) - f64ValRat eRef))
                  (uLo k) (uHi k)) ∧
              f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
              (∀ k : Fin ctx.mBV.toNat,
                f64ValRat (wZ.getD (ctx.wloOff.toNat + k.val) 0#64) ≤ uLo k / f64ValRat zHi ∧
                (f64ValRat (wZ.getD (ctx.whiOff.toNat + k.val) 0#64) = 1 ∨
                  uHi k / f64ValRat zLo ≤
                    f64ValRat (wZ.getD (ctx.whiOff.toNat + k.val) 0#64))) := by
            obtain ⟨uLo, uHi, h1, h2, h3, h4⟩ := hU
            refine ⟨uLo, uHi, fun k => ?_, h2, h3, fun k => ?_⟩
            · rw [hPreZ _ (by unfold ruqOutHdrWords; omega),
                hPreZ _ (by have := ctx.hehi; unfold ruqOutHdrWords at this; omega)]
              exact h1 k
            · rw [hPreZ _ (by have := ctx.hwlo; unfold ruqOutHdrWords at this; omega),
                hPreZ _ (by have := ctx.hwhi; unfold ruqOutHdrWords at this; omega)]
              exact h4 k
          exact bp_pass3_acc_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx
            hwZL hwTL hmc hHdrZ hWZ hUZ (fun j hj => hZSoFar j (by omega)) hPost
    · have hcLt : c.toNat < ctx.ncBV.toNat := by omega
      have hPloAdd : (ctx.ploOff + c).toNat = ctx.ploOff.toNat + c.toNat :=
        bp_bv_add_toNat_small (by omega)
      have hPhiAdd : (ctx.phiOff + c).toNat = ctx.phiOff.toNat + c.toNat :=
        bp_bv_add_toNat_small (by omega)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_let _ _ (fun (_ : Tup Val []) m1 =>
            ∃ w1 : List (BitVec 64), w1 = wZ.set (ctx.ploOff.toNat + c.toNat) 0#64 ∧
            w1.length = ctx.scrOff.toNat ∧
            (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w1 ⋆
              cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
              cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
              cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
              cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
              array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1) ?_ ?_
          · intro JsW1 hJsW1
            have hLt1 : (ctx.ploOff + c).toNat < wZ.length := by rw [hPloAdd, hwZL]; omega
            sym =>
              fsteps
              tactic =>
                refine hJsW1 () _ ⟨_, rfl, by rw [List.length_set, hwZL], ?_⟩
                rw [show ctx.ploOff.toNat + c.toNat = c.toNat + ctx.ploOff.toNat by omega]
                framecalc
          rintro ⟨⟩ m1 ⟨w1, hw1Eq, hw1L, hm1⟩
          clear hmc
          refine wp_join_let _ _ (fun (_ : Tup Val []) m2 =>
            ∃ w2 : List (BitVec 64), w2 = w1.set (ctx.phiOff.toNat + c.toNat) 0#64 ∧
            w2.length = ctx.scrOff.toNat ∧
            (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
              cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
              cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
              cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
              cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
              array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2) ?_ ?_
          · intro JsW2 hJsW2
            have hLt2 : (ctx.phiOff + c).toNat < w1.length := by rw [hPhiAdd, hw1L]; omega
            sym =>
              fsteps
              ftactic =>
                have hAddr :
                    workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
                      (Ty.bits 64) (Arg.var ctx.phiOff).val (Arg.var (c, (() : Unit)).fst).val * 8 =
                    workPtr + (ctx.phiOff + c) * 8#64 := rfl
                rw [hAddr]
                sym =>
                  fsteps
                  tactic =>
                    refine hJsW2 () _ ⟨_, rfl, by rw [List.length_set, hw1L], ?_⟩
                    rw [show ctx.phiOff.toNat + c.toNat = (ctx.phiOff + c).toNat from hPhiAdd.symm]
                    framecalc
          rintro ⟨⟩ m2 ⟨w2, hw2Eq, hw2L, hm2⟩
          sym =>
            fsteps
            · tactic => rw [bp_bv_add1_toNat (by omega)]; omega
            · tactic =>
                have hc1N := bp_bv_add1_toNat (a := c) (by omega)
                refine ⟨w2, hw2L, hm2, by rw [hc1N]; omega, fun idx hidx => ?_, fun j hj => ?_⟩
                · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq, bp_getD_set_ne _ _ (by omega)]
                  exact hPreZ idx hidx
                · rw [hc1N] at hj
                  by_cases hjc : j = c.toNat
                  · subst hjc
                    rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq,
                      bp_getD_set_eq _ _ (by rw [hwZL]; omega),
                      bp_getD_set_eq _ _ (by rw [List.length_set, hwZL]; omega)]
                    exact ⟨rfl, rfl⟩
                  · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq,
                      bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega),
                      bp_getD_set_ne _ _ (by omega)]
                    exact hZSoFar j (by omega)

#assert_std3 bp_pass3_zero_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass3
