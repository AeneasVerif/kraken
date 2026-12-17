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
      rw [partSumQ_succ, partSumQ_succ,
        partSumQ_congr k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

public theorem partSumQ_eq_finSum {n : Nat} (f : Fin n → Rat) :
    partSumQ (fun j => if h : j < n then f ⟨j, h⟩ else 0) n = finSum f := by
  have aux : ∀ k (_hk : k ≤ n),
      partSumQ (fun j => if h : j < n then f ⟨j, h⟩ else 0) k =
        ((List.finRange n).take k).foldl (fun acc i => acc + f i) 0 := by
    intro k hk
    induction k with
    | zero => simp [partSumQ_zero]
    | succ k ih =>
      rw [partSumQ_succ, ih (Nat.le_of_succ_le hk)]
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (List.length_finRange ▸ hk)]
        simp [List.getElem_finRange]
      rw [htake, List.foldl_append]
      have hlt : k < n := hk
      simp only [List.foldl_cons, List.foldl_nil, hlt, ↓reduceDIte]
  rw [aux n (Nat.le_refl _),
    List.take_of_length_le (List.length_finRange ▸ Nat.le_refl _)]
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
    {u t : Nat} (hu : u < t) (ht : t < l.length) : l[u]'(Nat.lt_trans hu ht) ≠ l[t]'ht :=
  Nat.ne_of_lt (List.pairwise_iff_getElem.mp hs u t (Nat.lt_trans hu ht) ht hu)

private theorem add_mul2 (a n : Nat) : a + 2 * n = a + n + n := by
  rw [Nat.two_mul, ← Nat.add_assoc]

private theorem add_mul3 (a n : Nat) : a + 3 * n = a + n + n + n := by
  rw [Nat.succ_mul, ← Nat.add_assoc, add_mul2]

private theorem add_mul4 (a n : Nat) : a + 4 * n = a + n + n + n + n := by
  rw [Nat.succ_mul, ← Nat.add_assoc, add_mul3]

private theorem f64ValRat_one_nonneg : (0 : Rat) ≤ f64ValRat 0x3FF0000000000000#64 :=
  f64ValRat_one ▸ by decide

private theorem f64ValRat_one_le_one : f64ValRat 0x3FF0000000000000#64 ≤ 1 :=
  f64ValRat_one ▸ Rat.le_refl

private theorem f64ValRat_zero_nonneg : (0 : Rat) ≤ f64ValRat 0#64 :=
  f64ValRat_zero ▸ Rat.le_refl

private theorem ctx_nc_le {pws cws : List (BitVec 64)} {wLen : Nat} (ctx : BpCtx pws cws wLen) :
    ctx.ncBV.toNat ≤ 65536 := ctx.hncEq ▸ ctx.hPoolHdr.2.2.2.2.2.2.2.2.1

private theorem ctx_nc_pos {pws cws : List (BitVec 64)} {wLen : Nat} (ctx : BpCtx pws cws wLen) :
    1 ≤ ctx.ncBV.toNat := ctx.hncEq ▸ ctx.hPoolHdr.2.2.2.2.2.2.2.1

private theorem ctx_m_le {pws cws : List (BitVec 64)} {wLen : Nat} (ctx : BpCtx pws cws wLen) :
    ctx.mBV.toNat ≤ 4096 :=
  Nat.le_trans (by rw [ctx.hmEq, ctx.hnpEq]; exact ctx.hCertHdr.2.2.2.2.1)
    (ctx.hnpEq ▸ ctx.hPoolHdr.2.2.2.2.2.2.2.2.2.2.1)

private theorem ctx_scr_lt_pow60 {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.scrOff.toNat + 4 < 2 ^ 60 := by
  rw [ctx.hscr]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (ctx_m_le ctx)) _)
      (Nat.mul_le_mul_left 2 (ctx_nc_le ctx))) 4) (by decide)

private theorem ctx_lt_plo_of_lt8 {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < 8) : k < ctx.ploOff.toNat :=
  ctx.hplo ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)

private theorem ctx_elo_lt_plo {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.mBV.toNat) :
    ruqOutHdrWords + k < ctx.ploOff.toNat := by
  rw [ctx.hplo, add_mul4]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem ctx_ehi_lt_plo {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.mBV.toNat) :
    ctx.ehiOff.toNat + k < ctx.ploOff.toNat := by
  rw [ctx.hehi, ctx.hplo, add_mul4]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem ctx_wlo_lt_plo {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.mBV.toNat) :
    ctx.wloOff.toNat + k < ctx.ploOff.toNat := by
  rw [ctx.hwlo, ctx.hplo, add_mul2, add_mul4]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_add_right _ _)

private theorem ctx_whi_lt_plo {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.mBV.toNat) :
    ctx.whiOff.toNat + k < ctx.ploOff.toNat := by
  rw [ctx.hwhi, ctx.hplo, add_mul3, add_mul4]; exact Nat.add_lt_add_left hk _

private theorem ctx_plo_phi_eq {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.ploOff.toNat + ctx.ncBV.toNat = ctx.phiOff.toNat := by
  rw [ctx.hplo, ctx.hphi]

private theorem ctx_phi_scr_eq {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.phiOff.toNat + ctx.ncBV.toNat = ctx.scrOff.toNat := by
  rw [ctx.hphi, ctx.hscr, add_mul2]

private theorem ctx_plo_lt_phi {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.ploOff.toNat < ctx.phiOff.toNat :=
  ctx_plo_phi_eq ctx ▸ Nat.lt_add_of_pos_right (ctx_nc_pos ctx)

private theorem ctx_plo_add_lt_scr {pws cws : List (BitVec 64)} {wLen c : Nat}
    (ctx : BpCtx pws cws wLen) (hc : c < ctx.ncBV.toNat) :
    ctx.ploOff.toNat + c < ctx.scrOff.toNat :=
  Nat.lt_of_lt_of_le (ctx_plo_phi_eq ctx ▸ Nat.add_lt_add_left hc _)
    (ctx_phi_scr_eq ctx ▸ Nat.le_add_right _ _)

private theorem ctx_phi_add_lt_scr {pws cws : List (BitVec 64)} {wLen c : Nat}
    (ctx : BpCtx pws cws wLen) (hc : c < ctx.ncBV.toNat) :
    ctx.phiOff.toNat + c < ctx.scrOff.toNat := ctx_phi_scr_eq ctx ▸ Nat.add_lt_add_left hc _

private theorem ctx_lt64_of_lt_scr {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.scrOff.toNat) : k < 2 ^ 64 :=
  Nat.lt_trans hk (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
    (Nat.le_of_lt (ctx_scr_lt_pow60 ctx))) (by decide))

private theorem add1_lt64_of_le {x b : Nat} (hx : x < b) (hb : b ≤ 65536) : x + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans hx hb) (by decide)

private theorem getD_set2_lt {w : List (BitVec 64)} {off1 off2 c idx : Nat}
    {v1 v2 : BitVec 64} (h12 : off1 ≤ off2) (hidx : idx < off1) :
    ((w.set (off1 + c) v1).set (off2 + c) v2).getD idx 0#64 = w.getD idx 0#64 := by
  rw [bp_getD_set_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hidx h12)
      (Nat.le_add_right _ _))),
    bp_getD_set_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)))]

private theorem getD_set2_self1 {w : List (BitVec 64)} {off1 off2 c : Nat}
    {v1 v2 : BitVec 64} (h12 : off1 < off2) (h1 : off1 + c < w.length) :
    ((w.set (off1 + c) v1).set (off2 + c) v2).getD (off1 + c) 0#64 = v1 := by
  rw [bp_getD_set_ne _ _ (Nat.ne_of_gt (Nat.add_lt_add_right h12 c)), bp_getD_set_eq _ _ h1]

private theorem getD_set2_self2 {w : List (BitVec 64)} {off1 off2 c : Nat}
    {v1 v2 : BitVec 64} (h2 : off2 + c < w.length) :
    ((w.set (off1 + c) v1).set (off2 + c) v2).getD (off2 + c) 0#64 = v2 :=
  bp_getD_set_eq (w.set (off1 + c) v1) v2 (by rw [List.length_set]; exact h2)

private theorem getD_set2_ne1 {w : List (BitVec 64)} {off1 off2 n c j : Nat}
    {v1 v2 : BitVec 64} (hsep : off1 + n ≤ off2) (hj : j < n) (hne : j ≠ c) :
    ((w.set (off1 + c) v1).set (off2 + c) v2).getD (off1 + j) 0#64 = w.getD (off1 + j) 0#64 := by
  rw [bp_getD_set_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off1) hsep) (Nat.le_add_right _ _))),
    bp_getD_set_ne _ _ (fun h => hne (Nat.add_left_cancel h).symm)]

private theorem getD_set2_ne2 {w : List (BitVec 64)} {off1 off2 n c j : Nat}
    {v1 v2 : BitVec 64} (hsep : off1 + n ≤ off2) (hc : c < n) (hne : j ≠ c) :
    ((w.set (off1 + c) v1).set (off2 + c) v2).getD (off2 + j) 0#64 = w.getD (off2 + j) 0#64 := by
  rw [bp_getD_set_ne _ _ (fun h => hne (Nat.add_left_cancel h).symm),
    bp_getD_set_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc off1) hsep) (Nat.le_add_right _ _)))]

private theorem scr4_len_eq {a b n : Nat} (h1 : a + 4 ≤ n) (h2 : b = n - (a + 4)) :
    a + 4 + b = n := h2 ▸ Nat.add_sub_of_le h1

private def BpHdrInv (pws cws wM : List (BitVec 64)) (eRef zLo zHi : BitVec 64) : Prop :=
  wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
  f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
  0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM

private def BpWInv {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) (wM : List (BitVec 64)) : Prop :=
  ∀ m < ctx.mBV.toNat,
    let wl := wM.getD (ctx.wloOff.toNat + m) 0#64
    let wh := wM.getD (ctx.whiOff.toNat + m) 0#64
    f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
    f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1

private def BpUInv {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) (wM : List (BitVec 64)) (eRef zLo zHi : BitVec 64) : Prop :=
  ∃ uLo uHi : Fin ctx.mBV.toNat → Rat,
    (∀ m : Fin ctx.mBV.toNat,
      ExpNegBracket
        ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) - f64ValRat eRef))
        ((1 / 2) * (f64ValRat (wM.getD (ctx.ehiOff.toNat + m.val) 0#64) - f64ValRat eRef))
        (uLo m) (uHi m)) ∧
    f64ValRat zLo ≤ finSum uLo ∧ finSum uHi ≤ f64ValRat zHi ∧
    (∀ m : Fin ctx.mBV.toNat,
      f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64) ≤ uLo m / f64ValRat zHi ∧
      (f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64) = 1 ∨
        uHi m / f64ValRat zLo ≤ f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64)))

private def BpPost (Q : Post [.bool]) (poolPtr certPtr workPtr : BitVec 64)
    (pws cws : List (BitVec 64)) (wLen : Nat) (R : Mem 64 → Prop) : Prop :=
  ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
    wws'.length = wLen →
    (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
    (ok = true →
      ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
        decodeRuqPoolWords pws = some P ∧ decodeRuqCertWords P cws = some C ∧
        let hdrOut : List (BitVec 64) :=
          [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
            (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
        decodeRuqOutWords P C hdrOut = some O ∧ RuqRatCert P C O) →
    Q (ok, ()) m'

private theorem transfer_pre_plo {pws cws wM w' : List (BitVec 64)} {wLen : Nat}
    {eRef zLo zHi : BitVec 64} (ctx : BpCtx pws cws wLen)
    (hPre : ∀ idx < ctx.ploOff.toNat, w'.getD idx 0#64 = wM.getD idx 0#64)
    (hHdr : BpHdrInv pws cws wM eRef zLo zHi) (hW : BpWInv ctx wM)
    (hU : BpUInv ctx wM eRef zLo zHi) :
    BpHdrInv pws cws w' eRef zLo zHi ∧ BpWInv ctx w' ∧ BpUInv ctx w' eRef zLo zHi := by
  have hmEq : ctx.mBV.toNat = (cws.getD 2 0#64).toNat := congrArg BitVec.toNat ctx.hmEq
  have hEb' : EbicValid pws cws w' := ebicValid_of_prefix_eq hHdr.2.2.2.2.2.2.2.2
    (hPre 4 (ctx_lt_plo_of_lt8 ctx (by decide)))
    (fun k hk => hPre _ (ctx_elo_lt_plo ctx (hmEq.symm ▸ hk)))
    (fun k hk => hPre _ (by
      rw [← hmEq, ← ctx.hehi]; exact ctx_ehi_lt_plo ctx (hmEq.symm ▸ hk)))
    ctx.hCertHdr.2.2.2.2.2.1
  refine ⟨⟨(hPre 4 (ctx_lt_plo_of_lt8 ctx (by decide))).trans hHdr.1,
    (hPre 5 (ctx_lt_plo_of_lt8 ctx (by decide))).trans hHdr.2.1,
    (hPre 6 (ctx_lt_plo_of_lt8 ctx (by decide))).trans hHdr.2.2.1,
    hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.1,
    hHdr.2.2.2.2.2.2.2.1, hEb'⟩,
    fun k hk => by
      rw [hPre _ (ctx_wlo_lt_plo ctx hk), hPre _ (ctx_whi_lt_plo ctx hk)]; exact hW k hk, ?_⟩
  obtain ⟨uLo, uHi, h1, h2, h3, h4⟩ := hU
  refine ⟨uLo, uHi, fun k => ?_, h2, h3, fun k => ?_⟩
  · rw [hPre _ (ctx_elo_lt_plo ctx k.isLt), hPre _ (ctx_ehi_lt_plo ctx k.isLt)]; exact h1 k
  · rw [hPre _ (ctx_wlo_lt_plo ctx k.isLt), hPre _ (ctx_whi_lt_plo ctx k.isLt)]; exact h4 k

private theorem finSum_cast {n1 n2 : Nat} (hn : n1 = n2) (f : Fin n1 → Rat) :
    finSum (fun i : Fin n2 => f ⟨i.val, hn ▸ i.isLt⟩) = finSum f := by
  subst hn; rfl

private theorem mk_bpPre4Inv {pws cws wM wC : List (BitVec 64)} {wLen : Nat}
    {eRef zLo zHi : BitVec 64} (ctx : BpCtx pws cws wLen)
    (hwCL : wC.length = ctx.scrOff.toNat)
    (hPreEq : ∀ idx < ctx.ploOff.toNat, wC.getD idx 0#64 = wM.getD idx 0#64)
    (hHdr : BpHdrInv pws cws wM eRef zLo zHi) (hW : BpWInv ctx wM)
    (hU : BpUInv ctx wM eRef zLo zHi)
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
  obtain ⟨hHdrC, hWC, hUC⟩ := transfer_pre_plo ctx hPreEq hHdr hW hU
  have hmEq' : ctx.mBV.toNat = (cws.getD 2 0#64).toNat := congrArg BitVec.toNat ctx.hmEq
  have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hehi := ctx.hehi; have hwlo := ctx.hwlo; have hwhi := ctx.hwhi
  have hplo := ctx.hplo; have hphi := ctx.hphi; have hscr := ctx.hscr
  unfold BpPre4Inv
  refine ⟨by rw [hwCL, hscr, ctx.hmEq, ctx.hncEq], hHdrC.1, hHdrC.2.1, hHdrC.2.2.1,
    hHdrC.2.2.2.1, hHdrC.2.2.2.2.1, hHdrC.2.2.2.2.2.1, hHdrC.2.2.2.2.2.2.1,
    hHdrC.2.2.2.2.2.2.2.1, hHdrC.2.2.2.2.2.2.2.2, fun m hm => ?_, ?_, fun j => ?_⟩
  · have hw := hWC m (hmEq'.symm ▸ hm)
    rw [← hmEq', ← add_mul3, ← hwhi, ← add_mul2, ← hwlo]; exact hw
  · obtain ⟨uLo, uHi, huBr, hzL, hzH, hWR⟩ := hUC
    refine ⟨fun m => uLo ⟨m.val, hmEq'.symm ▸ m.isLt⟩, fun m => uHi ⟨m.val, hmEq'.symm ▸ m.isLt⟩,
      fun m => ?_, by rw [finSum_cast hmEq' uLo]; exact hzL,
      by rw [finSum_cast hmEq' uHi]; exact hzH, fun m => ?_⟩
    · have hb := huBr ⟨m.val, hmEq'.symm ▸ m.isLt⟩
      simp only [← hmEq', ← hehi]; exact hb
    · have hr := hWR ⟨m.val, hmEq'.symm ▸ m.isLt⟩
      simp only [← hmEq']; rw [← add_mul3, ← hwhi, ← add_mul2, ← hwlo]; exact hr
  · have hj := hClamped ⟨j.val, by rw [ctx.hncEq]; exact j.isLt⟩
    have hSumEq : ∀ (off1 off2 : Nat), (∀ m < ctx.mBV.toNat, off1 + m = off2 + m) →
        (∀ m < ctx.mBV.toNat, off2 + m < ctx.ploOff.toNat) →
        finSum (fun m : Fin (cws.getD 2 0#64).toNat =>
          if j.val ∈ (List.range (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat +
            2 * (cws.getD 2 0#64).toNat + m.val) 0#64).toNat).map (fun t =>
              (cws.getD (ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * (cws.getD 2 0#64).toNat +
                (cws.getD 2 0#64).toNat + m.val * (pws.getD 6 0#64).toNat + t) 0#64).toNat) then
            f64ValRat (wC.getD (off1 + m.val) 0#64) else 0) =
        finSum (fun m : Fin ctx.mBV.toNat =>
          if j.val ∈ (List.range (cws.getD (ctx.dkOff.toNat + m.val) 0#64).toNat).map (fun t =>
              (cws.getD (ctx.dcsetOff.toNat + m.val * ctx.kcBV.toNat + t) 0#64).toNat) then
            f64ValRat (wM.getD (off2 + m.val) 0#64) else 0) := fun off1 off2 hoff hlt => by
      rw [← partSumQ_eq_finSum, ← partSumQ_eq_finSum, ← hmEq']
      refine partSumQ_congr ctx.mBV.toNat fun m hm => ?_
      have h1 : ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * ctx.mBV.toNat + m =
          ctx.dkOff.toNat + m := by rw [hdk, ctx.hnpEq]
      have h2 : ∀ t, ruqCertHdrWords + (pws.getD 5 0#64).toNat + 2 * ctx.mBV.toNat +
          ctx.mBV.toNat + m * (pws.getD 6 0#64).toNat + t =
          ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t := fun t => by
        rw [hdcset, ctx.hnpEq, ctx.hkcEq, add_mul2, add_mul3]
      simp only [hm, ↓reduceDIte, h1, h2, hoff m hm, hPreEq _ (hlt m hm)]
    have hSumLo := hSumEq
      (ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat) ctx.wloOff.toNat
      (fun m _ => by rw [hwlo, hmEq', add_mul2]) (fun m hm => ctx_wlo_lt_plo ctx hm)
    have hSumHi := hSumEq
      (ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
        (cws.getD 2 0#64).toNat) ctx.whiOff.toNat
      (fun m _ => by rw [hwhi, hmEq', add_mul3]) (fun m hm => ctx_whi_lt_plo ctx hm)
    dsimp only at hj ⊢
    rw [hSumLo, hSumHi]
    have hplo' : ruqOutHdrWords + (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
        (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat = ctx.ploOff.toNat := by
      rw [hplo, hmEq', add_mul4]
    have hphi' : ctx.ploOff.toNat + (pws.getD 4 0#64).toNat = ctx.phiOff.toNat := by
      rw [← ctx.hncEq, ctx_plo_phi_eq]
    rw [hplo', hphi']; exact hj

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
  have hPloAdd : (ctx.ploOff + c).toNat = ctx.ploOff.toNat + c.toNat :=
    bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_plo_add_lt_scr ctx hcLt))
  have hPhiAdd : (ctx.phiOff + c).toNat = ctx.phiOff.toNat + c.toNat :=
    bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_phi_add_lt_scr ctx hcLt))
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
    have hLt1 : (ctx.ploOff + c).toNat < wC.length :=
      hPloAdd.symm ▸ hwCL ▸ ctx_plo_add_lt_scr ctx hcLt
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
    have hLt2 : (ctx.phiOff + c).toNat < w1.length :=
      hPhiAdd.symm ▸ hw1L ▸ ctx_phi_add_lt_scr ctx hcLt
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
    (hHdr : BpHdrInv pws cws wM eRef zLo zHi) (hW : BpWInv ctx wM)
    (hU : BpUInv ctx wM eRef zLo zHi)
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
    (hPost : BpPost Q poolPtr certPtr workPtr pws cws wLen R) :
    wp Γ Q X (bpPass3ClampSub workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo) mem := by
  have hncM : ctx.ncBV.toNat ≤ 65536 := ctx_nc_le ctx
  have hmM : ctx.mBV.toNat ≤ 4096 := ctx_m_le ctx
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
    · have hcEq : c.toNat = ctx.ncBV.toNat := Nat.le_antisymm hcLe hcDone
      sym =>
        fstep
        fstep
        ftactic =>
          exact bp_pass4_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx hwCL hwTL
            hmc (mk_bpPre4Inv ctx hwCL hPreEq hHdr hW hU
              (fun j => hClamped j (by rw [hcEq]; exact j.isLt))) hPost
    · have hcLt : c.toNat < ctx.ncBV.toNat := Nat.lt_of_not_le hcDone
      have hploLt : c.toNat + ctx.ploOff.toNat < wC.length :=
        Nat.add_comm _ _ ▸ hwCL ▸ ctx_plo_add_lt_scr ctx hcLt
      have hphiLt : c.toNat + ctx.phiOff.toNat < wC.length :=
        Nat.add_comm _ _ ▸ hwCL ▸ ctx_phi_add_lt_scr ctx hcLt
      have hcRaw := hPipRaw ⟨c.toNat, hcLt⟩
      have hcUn := hUnclamped ⟨c.toNat, hcLt⟩ (Nat.le_refl _)
      have hplEq : wC[c.toNat + ctx.ploOff.toNat]'hploLt =
          wM.getD (ctx.ploOff.toNat + c.toNat) 0#64 :=
        (bp_getElem_eq_getD_eq wC hploLt (Nat.add_comm _ _)).trans hcUn.1
      have hphEq : wC[c.toNat + ctx.phiOff.toNat]'hphiLt =
          wM.getD (ctx.phiOff.toNat + c.toNat) 0#64 :=
        (bp_getElem_eq_getD_eq wC hphiLt (Nat.add_comm _ _)).trans hcUn.2
      have hplF : f64IsFinite (wC[c.toNat + ctx.ploOff.toNat]'hploLt) = true := hplEq ▸ hcRaw.1
      have hphF : f64IsFinite (wC[c.toNat + ctx.phiOff.toNat]'hphiLt) = true := hphEq ▸ hcRaw.2.1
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
              · tactic => exact hJs1 _ mc ⟨rfl, f64IsFinite_zero_c, f64ValRat_zero_nonneg,
                  by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; exact hSumLoNN⟩
              · tactic =>
                  have hge := fcmpLeaf_lt_false_ge hplF f64IsFinite_zero_c (by assumption)
                  rw [f64ValRat_zero] at hge
                  exact hJs1 _ mc ⟨rfl, hplF, hge, hplEq ▸ hcRaw.2.2.1⟩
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
                      exact hJs2 _ mc ⟨rfl, f64IsFinite_one_c, f64ValRat_one_nonneg,
                        f64ValRat_one_le_one,
                        f64ValRat_one.symm ▸ Rat.le_trans (Rat.le_of_lt hgt1) hpl1Le⟩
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
                          exact hJs3 _ mc ⟨rfl, f64IsFinite_zero_c, f64ValRat_zero_nonneg,
                            f64ValRat_zero.symm ▸ Rat.le_trans hcRaw.2.2.2 (Rat.le_of_lt hphLt0)⟩
                      · tactic =>
                          have hge := fcmpLeaf_lt_false_ge hphF f64IsFinite_zero_c (by assumption)
                          rw [f64ValRat_zero] at hge
                          exact hJs3 _ mc ⟨rfl, hphF, hge, hphEq ▸ hcRaw.2.2.2⟩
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
                              f64ValRat_one_nonneg, f64ValRat_one_le_one, Or.inl f64ValRat_one⟩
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
                      have hc1N := bp_bv_add1_toNat (a := c) (add1_lt64_of_le hcLt hncM)
                      have hsep := Nat.le_of_eq (ctx_plo_phi_eq ctx)
                      refine ih (c + (1 : BitVec 64), ()) m2
                        (by dsimp only; rw [hc1N]
                            exact Nat.sub_lt_sub_left hcLt (Nat.lt_succ_self _)) ?_
                      dsimp only
                      refine ⟨w2, hw2L, hm2, hc1N ▸ hcLt, fun idx hidx => ?_,
                        fun j hj => ?_, fun j hj => ?_⟩
                      · rw [hw2Eq, getD_set2_lt (Nat.le_of_lt (ctx_plo_lt_phi ctx)) hidx]
                        exact hPreEq idx hidx
                      · rw [hc1N] at hj
                        have hne : j.val ≠ c.toNat := Nat.ne_of_gt hj
                        rw [hw2Eq, getD_set2_ne1 hsep j.isLt hne, getD_set2_ne2 hsep hcLt hne]
                        exact hUnclamped j (Nat.le_of_succ_le hj)
                      · rw [hc1N] at hj
                        by_cases hjc : j.val = c.toNat
                        · rw [hjc, hw2Eq,
                            getD_set2_self1 (ctx_plo_lt_phi ctx)
                              (hwCL ▸ ctx_plo_add_lt_scr ctx hcLt),
                            getD_set2_self2 (hwCL ▸ ctx_phi_add_lt_scr ctx hcLt)]
                          exact ⟨hpl2F, hpl20, hpl21, hph2F, hph20, hph21, hpl2Le, hph2Ge⟩
                        · rw [hw2Eq, getD_set2_ne1 hsep j.isLt hjc, getD_set2_ne2 hsep hcLt hjc]
                          exact hClamped j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjc)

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
    (hHdr : BpHdrInv pws cws wM eRef zLo zHi) (hW : BpWInv ctx wM)
    (hU : BpUInv ctx wM eRef zLo zHi)
    (hZero : ∀ c < ctx.ncBV.toNat,
      wM.getD (ctx.ploOff.toNat + c) 0#64 = 0#64 ∧ wM.getD (ctx.phiOff.toNat + c) 0#64 = 0#64)
    (hPost : BpPost Q poolPtr certPtr workPtr pws cws wLen R) :
    wp Γ Q X (bpPass3AccSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo) mem := by
  have hncM : ctx.ncBV.toNat ≤ 65536 := ctx_nc_le ctx
  have hnpM : ctx.npBV.toNat ≤ 4096 := ctx.hnpEq ▸ ctx.hPoolHdr.2.2.2.2.2.2.2.2.2.2.1
  have hkcM : ctx.kcBV.toNat ≤ 63 := ctx.hkcEq ▸ ctx.hPoolHdr.2.2.2.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := ctx_m_le ctx
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hplo := ctx.hplo
  have hphi := ctx.hphi; have hscr := ctx.hscr; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hcLen : cws.length =
      ruqCertHdrWords + ctx.npBV.toNat + ctx.mBV.toNat * (3 + ctx.kcBV.toNat) := by
    have h := ctx.hCertHdr.2.2.2.2.2.2.2.2.2.2.2
    unfold ruqCertBytesSize at h; rw [← ctx.hnpEq, ← ctx.hmEq, ← ctx.hkcEq] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) h
  have hScrBig : ctx.scrOff.toNat + 4 < 2 ^ 60 := ctx_scr_lt_pow60 ctx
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
        (by simp only [List.length_append, List.length_cons, List.length_nil, hwl]
            exact scr4_len_eq hwFit hwTL)
        (by rw [← hj]; exact fperm% hm') (fun h => Bool.noConfusion h)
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
    · have hmEq : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
      sym =>
        fsteps_nogrp
        ftactic =>
          obtain ⟨hHdrA, hWA, hUA⟩ := transfer_pre_plo ctx hPreA hHdr hW hU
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
            simp only [hj, ↓reduceDIte, hPreA _ (ctx_wlo_lt_plo ctx hj)]
          have hEqHi : sumHi c.val ctx.mBV.toNat =
              finSum (fun k : Fin ctx.mBV.toNat =>
                if c.val ∈ dcs k.val then f64ValRat (wA.getD (ctx.whiOff.toNat + k.val) 0#64)
                else 0) := by
            rw [← partSumQ_eq_finSum]
            refine partSumQ_congr ctx.mBV.toNat fun j hj => ?_
            simp only [hj, ↓reduceDIte, hPreA _ (ctx_whi_lt_plo ctx hj)]
          rw [hEqLo, hEqHi] at ha
          exact ha
    · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_le hmDone
      have hPloLtScr : ctx.ploOff.toNat < ctx.scrOff.toNat :=
        Nat.lt_trans (ctx_plo_lt_phi ctx)
          (ctx_phi_scr_eq ctx ▸ Nat.lt_add_of_pos_right (ctx_nc_pos ctx))
      have hwloLt : m.toNat + ctx.wloOff.toNat < wA.length := by
        rw [Nat.add_comm, hwAL]; exact Nat.lt_trans (ctx_wlo_lt_plo ctx hmLt) hPloLtScr
      have hwhiLt : m.toNat + ctx.whiOff.toNat < wA.length := by
        rw [Nat.add_comm, hwAL]; exact Nat.lt_trans (ctx_whi_lt_plo ctx hmLt) hPloLtScr
      have hdkLt : m.toNat + ctx.dkOff.toNat < cws.length := by
        rw [Nat.add_comm, hdk, hcLen, Nat.add_assoc]
        refine Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (Nat.le_add_right 3 _))) _
        rw [Nat.mul_comm ctx.mBV.toNat 3, Nat.succ_mul 2]
        exact Nat.add_lt_add_left hmLt _
      have hdedM := ctx.hDedup.2.1 m.toNat (ctx.hmEq ▸ hmLt)
      let wl := wA[m.toNat + ctx.wloOff.toNat]'hwloLt
      let wh := wA[m.toNat + ctx.whiOff.toNat]'hwhiLt
      let km := cws[m.toNat + ctx.dkOff.toNat]'hdkLt
      have hwlD : wl = wM.getD (ctx.wloOff.toNat + m.toNat) 0#64 :=
        (bp_getElem_eq_getD_eq wA hwloLt (Nat.add_comm _ _)).trans
          (hPreA _ (ctx_wlo_lt_plo ctx hmLt))
      have hwhD : wh = wM.getD (ctx.whiOff.toNat + m.toNat) 0#64 :=
        (bp_getElem_eq_getD_eq wA hwhiLt (Nat.add_comm _ _)).trans
          (hPreA _ (ctx_whi_lt_plo ctx hmLt))
      have hkmD : km = cws.getD (ctx.dkOff.toNat + m.toNat) 0#64 :=
        bp_getElem_eq_getD_eq cws hdkLt (Nat.add_comm _ _)
      have hdkE : ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
          (cws.getD 2 0#64).toNat + m.toNat = ctx.dkOff.toNat + m.toNat := by
        rw [ctx.hdk, ctx.hnpEq, ctx.hmEq, add_mul2]
      have hdcE : ∀ t, ruqCertHdrWords + (pws.getD 5 0#64).toNat + (cws.getD 2 0#64).toNat +
          (cws.getD 2 0#64).toNat + (cws.getD 2 0#64).toNat +
          m.toNat * (pws.getD 6 0#64).toNat + t =
          ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t := fun t => by
        rw [ctx.hdcset, ctx.hnpEq, ctx.hmEq, ctx.hkcEq, add_mul3]
      have hkmLe : km.toNat ≤ ctx.kcBV.toNat := by
        rw [hkmD, ctx.hkcEq, ← hdkE]; exact hdedM.2.2.1
      have hsortM : StrictlySorted (dcs m.toNat) := by
        simpa only [dcs, hdkE, hdcE] using hdedM.2.2.2.1
      have hbndM : ∀ c ∈ dcs m.toNat, c < ctx.ncBV.toNat := by
        rw [ctx.hncEq]; simpa only [dcs, hdkE, hdcE] using hdedM.2.2.2.2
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
            · have htEq : t.toNat = km.toNat := Nat.le_antisymm htLe htDone
              have hm1N := bp_bv_add1_toNat (a := m)
                (add1_lt64_of_le hmLt (Nat.le_trans hmM (by decide)))
              sym =>
                fsteps
                · tactic => rw [hm1N]; exact Nat.sub_lt_sub_left hmLt (Nat.lt_succ_self _)
                · tactic =>
                    refine ⟨wT, hwTL', hmt, hm1N ▸ hmLt, hPreT, fun c hc => ?_⟩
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
            · have htLt : t.toNat < km.toNat := Nat.lt_of_not_le htDone
              have hdcOrd : t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat =
                  ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t.toNat := by
                rw [Nat.add_comm t.toNat, Nat.add_right_comm]
              have hdcLt : t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat <
                  cws.length := by
                have h1 : m.toNat * ctx.kcBV.toNat + t.toNat < ctx.mBV.toNat * ctx.kcBV.toNat := by
                  have hmul : (m.toNat + 1) * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
                    Nat.mul_le_mul_right _ hmLt
                  rw [Nat.add_mul, Nat.one_mul] at hmul
                  exact Nat.lt_of_lt_of_le
                    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le htLt hkmLe) _) hmul
                rw [hdcOrd, hdcset, hcLen, Nat.mul_add, Nat.mul_comm ctx.mBV.toNat 3,
                  Nat.add_assoc (8 + ctx.npBV.toNat + 3 * ctx.mBV.toNat),
                  Nat.add_assoc (8 + ctx.npBV.toNat)]
                exact Nat.add_lt_add_left (Nat.add_lt_add_left h1 _) _
              let cid := cws[t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat]'hdcLt
              have hcidD : cid = cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                  t.toNat) 0#64 := bp_getElem_eq_getD_eq cws hdcLt hdcOrd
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
                have hne := strictlySorted_ne_of_lt hsortM hu (hdLen.symm ▸ htLt)
                dsimp only [dcs] at hne
                simp only [List.getElem_map, List.getElem_range] at hne
                have hne2 :
                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat ≠
                    (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                      t.toNat) 0#64).toNat := hne
                rw [← hcidD] at hne2; exact hne2 heq
              have hploCidLt : ctx.ploOff.toNat + cid.toNat < wT.length :=
                hwTL' ▸ ctx_plo_add_lt_scr ctx hcidLt
              have hphiCidLt : ctx.phiOff.toNat + cid.toNat < wT.length :=
                hwTL' ▸ ctx_phi_add_lt_scr ctx hcidLt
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
                      bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_plo_add_lt_scr ctx hcidLt))
                    have hPhiAdd : (ctx.phiOff + cid).toNat = ctx.phiOff.toNat + cid.toNat :=
                      bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_phi_add_lt_scr ctx hcidLt))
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
                      have hLt1 : (ctx.ploOff + cid).toNat < wT.length := hPloAdd.symm ▸ hploCidLt
                      sym =>
                        fsteps
                        tactic =>
                          refine hJsW1 () _ ⟨_, rfl, by rw [List.length_set, hwTL'], ?_⟩
                          rw [Nat.add_comm ctx.ploOff.toNat cid.toNat]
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
                      have hLt2 : (ctx.phiOff + cid).toNat < w1.length :=
                        hPhiAdd.symm ▸ hw1L ▸ ctx_phi_add_lt_scr ctx hcidLt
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
                    have ht1N := bp_bv_add1_toNat (a := t)
                      (add1_lt64_of_le (Nat.lt_of_lt_of_le htLt hkmLe)
                        (Nat.le_trans hkcM (by decide)))
                    have hsep := Nat.le_of_eq (ctx_plo_phi_eq ctx)
                    sym =>
                      fsteps
                      · tactic => rw [ht1N]; exact Nat.sub_lt_sub_left htLt (Nat.lt_succ_self _)
                      · tactic =>
                          refine ⟨w2, hw2L, hm2, ht1N ▸ htLt, fun idx hidx => ?_, fun c hc => ?_⟩
                          · rw [hw2Eq, hw1Eq, getD_set2_lt (Nat.le_of_lt (ctx_plo_lt_phi ctx)) hidx]
                            exact hPreT idx hidx
                          · rw [ht1N]
                            by_cases hcc : c = cid.toNat
                            · subst hcc
                              rw [hw2Eq, hw1Eq,
                                getD_set2_self1 (ctx_plo_lt_phi ctx) hploCidLt,
                                getD_set2_self2 hphiCidLt]
                              have hhitNew : ∃ u < t.toNat + 1,
                                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                                    0#64).toNat = cid.toNat :=
                                ⟨t.toNat, Nat.lt_succ_self _, by rw [← hcidD]⟩
                              have hprev := hAccT cid.toNat hcidLt
                              simp only [hcidFresh, ↓reduceIte, Rat.add_zero] at hprev
                              simp only [hhitNew, ↓reduceIte]
                              exact ⟨hplF, hphF, by grind, by grind⟩
                            · rw [hw2Eq, hw1Eq, getD_set2_ne1 hsep hc hcc,
                                getD_set2_ne2 hsep hcidLt hcc]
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
                                  · exact ⟨u, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) hut, heq⟩
                                · rintro ⟨u, hu, heq⟩; exact ⟨u, Nat.lt_succ_of_lt hu, heq⟩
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
  have hncM : ctx.ncBV.toNat ≤ 65536 := ctx_nc_le ctx
  have hmM : ctx.mBV.toNat ≤ 4096 := ctx_m_le ctx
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
    · have hcEq : c.toNat = ctx.ncBV.toNat := Nat.le_antisymm hcLe hcDone
      sym =>
        fsteps_nogrp
        ftactic =>
          obtain ⟨hHdrZ, hWZ, hUZ⟩ := transfer_pre_plo ctx hPreZ hHdr hW hU
          exact bp_pass3_acc_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx
            hwZL hwTL hmc hHdrZ hWZ hUZ (fun j hj => hZSoFar j (hcEq.symm ▸ hj)) hPost
    · have hcLt : c.toNat < ctx.ncBV.toNat := Nat.lt_of_not_le hcDone
      have hPloAdd : (ctx.ploOff + c).toNat = ctx.ploOff.toNat + c.toNat :=
        bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_plo_add_lt_scr ctx hcLt))
      have hPhiAdd : (ctx.phiOff + c).toNat = ctx.phiOff.toNat + c.toNat :=
        bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_phi_add_lt_scr ctx hcLt))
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
            have hLt1 : (ctx.ploOff + c).toNat < wZ.length :=
              hPloAdd.symm ▸ hwZL ▸ ctx_plo_add_lt_scr ctx hcLt
            sym =>
              fsteps
              tactic =>
                refine hJsW1 () _ ⟨_, rfl, by rw [List.length_set, hwZL], ?_⟩
                rw [Nat.add_comm ctx.ploOff.toNat c.toNat]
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
            have hLt2 : (ctx.phiOff + c).toNat < w1.length :=
              hPhiAdd.symm ▸ hw1L ▸ ctx_phi_add_lt_scr ctx hcLt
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
          have hc1N := bp_bv_add1_toNat (a := c) (add1_lt64_of_le hcLt hncM)
          have hsep := Nat.le_of_eq (ctx_plo_phi_eq ctx)
          sym =>
            fsteps
            · tactic => rw [hc1N]; exact Nat.sub_lt_sub_left hcLt (Nat.lt_succ_self _)
            · tactic =>
                refine ⟨w2, hw2L, hm2, hc1N ▸ hcLt, fun idx hidx => ?_, fun j hj => ?_⟩
                · rw [hw2Eq, hw1Eq, getD_set2_lt (Nat.le_of_lt (ctx_plo_lt_phi ctx)) hidx]
                  exact hPreZ idx hidx
                · rw [hc1N] at hj
                  by_cases hjc : j = c.toNat
                  · subst hjc
                    rw [hw2Eq, hw1Eq,
                      getD_set2_self1 (ctx_plo_lt_phi ctx) (hwZL ▸ ctx_plo_add_lt_scr ctx hcLt),
                      getD_set2_self2 (hwZL ▸ ctx_phi_add_lt_scr ctx hcLt)]
                    exact ⟨rfl, rfl⟩
                  · have hjLt : j < c.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjc
                    rw [hw2Eq, hw1Eq,
                      getD_set2_ne1 hsep (Nat.lt_trans hjLt hcLt) hjc,
                      getD_set2_ne2 hsep hcLt hjc]
                    exact hZSoFar j hjLt

#assert_std3 bp_pass3_zero_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass3
