/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass4
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass3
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
# `NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPips`: FrameCalc V2 WP for `ruq_check_boltzmann_pips`

Verifies `ruq_check_boltzmann_pips(pool_buf, cert_buf, work)` against `ruqCheckBoltzmannPipsSpec`
(`<= std3`, `0` sorry, `0` maxHeartbeats) by chaining:
- Pass 1 (in this file): unnormalized Boltzmann intervals `[u_lo[m], u_hi[m]]` via `iv_exp_neg_f64`
  and partition sum `[z_lo, z_hi]`, plus Pass-1 exit (`bpPass1ExitSub`).
- Pass 2 (`bpPass2Sub` + `bpPass2StoreSub`): normalized weights `[w_lo[m], w_hi[m]] ⊆ [0, 1]`.
- Pass 3 (`BoltzmannPipsPass3.bp_pass3_zero_wp`): marginal Compound PIPs.
- Pass 4 (`BoltzmannPipsPass4.bp_pass4_wp`): optional global Rashomon tail bound + `RuqRatCert`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPips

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
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPipsPass3
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure `ExpNegBracket` Weakening & 2-Cell Array Split Helpers -/

private theorem expNegBracket_weaken {hLo hHi xLo xHi lo hi : Rat}
    (hxLo0 : 0 ≤ xLo) (hxLe : xLo ≤ xHi) (h1 : hLo ≤ xLo) (h2 : xHi ≤ hHi)
    (hbr : ExpNegBracket hLo hHi lo hi) :
    ExpNegBracket xLo xHi lo hi := by
  rcases hbr with ⟨_, _, hlo0, hhi1, hHiB, hLoB⟩
  refine ⟨hxLo0, hxLe, hlo0, hhi1, ?_, ?_⟩
  · rcases hHiB with ⟨h709, hmn⟩ | ⟨k1, rLo, hr0, hr7, hrLe, hpoly⟩
    · exact Or.inl ⟨by grind, hmn⟩
    · exact Or.inr ⟨k1, rLo, hr0, hr7, by grind, hpoly⟩
  · rcases hLoB with h0 | ⟨k2, rHi, hr0, hr7, hrGe, hpoly⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k2, rHi, hr0, hr7, by grind, hpoly⟩

private theorem bv_addr_mul8 (x : BitVec 64) : BitVec.ofNat 64 (8 * x.toNat) = x * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.mul_comm]; rfl

private theorem bv_addr_step (p a : BitVec 64) : p + a * 8#64 + 8 = p + (a + 1#64) * 8#64 := by
  rw [BitVec.add_assoc, BitVec.add_mul, BitVec.one_mul]; rfl

private theorem array64_join2_cells (p i1 i2 : BitVec 64)
    (wPre wMid wPost : List (BitVec 64)) (v1 v2 : BitVec 64)
    (hpre : wPre.length = i1.toNat) (hmid : wMid.length = i2.toNat - i1.toNat - 1)
    (h12 : i1.toNat < i2.toNat) :
    (cell64 (p + i1 * 8#64) v1 ⋆ cell64 (p + i2 * 8#64) v2 ⋆
     array64 p wPre ⋆ array64 (p + (i1 + 1#64) * 8#64) wMid ⋆
     array64 (p + (i2 + 1#64) * 8#64) wPost) =
    array64 p (wPre ++ [v1] ++ wMid ++ [v2] ++ wPost) := by
  have hmidOff : p + (i1 + 1#64) * 8#64 + BitVec.ofNat 64 (8 * wMid.length) = p + i2 * 8#64 := by
    rw [BitVec.add_assoc, hmid, BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 8),
      show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.add_mul]
    congr 2
    conv => lhs; arg 1; arg 1; rw [← GrindCheckers.Common.bv64_ofNat_toNat i1]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.sub_add_eq,
      Nat.add_sub_of_le h12, GrindCheckers.Common.bv64_ofNat_toNat]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, array64_append, hpre, bv_addr_mul8]
  simp only [List.cons_append, List.nil_append, array64_cons]
  rw [bv_addr_step, array64_append, hmidOff]
  simp only [array64_cons]
  rw [bv_addr_step]; fperm

private theorem list_set_eq_take_drop {α : Type} (l : List α) {i : Nat} (v : α)
    (h : i < l.length) : l.set i v = l.take i ++ [v] ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih (Nat.lt_of_succ_lt_succ h))

private theorem list_split2_set (wM : List (BitVec 64)) {i1 i2 : Nat}
    (v1 v2 : BitVec 64) (h12 : i1 < i2) (h2 : i2 < wM.length) :
    wM.take i1 ++ [v1] ++ ((wM.drop (i1 + 1)).take (i2 - i1 - 1)) ++ [v2] ++ wM.drop (i2 + 1) =
      (wM.set i1 v1).set i2 v2 := by
  have h1 : i1 < wM.length := Nat.lt_trans h12 h2
  have hL1 : (wM.take i1 ++ [v1]).length = i1 + 1 := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt h1)]; rfl
  conv => rhs
          rw [list_set_eq_take_drop (wM.set i1 v1) v2 (by rw [List.length_set]; exact h2),
            list_set_eq_take_drop wM v1 h1, List.take_append,
            List.take_of_length_le (hL1.symm ▸ h12), hL1, Nat.sub_add_eq, List.drop_append,
            List.drop_eq_nil_of_le (as := wM.take i1 ++ [v1]) (hL1.symm ▸ Nat.le_succ_of_le h12),
            List.nil_append, List.drop_drop, hL1, Nat.add_sub_of_le (Nat.le_succ_of_le h12)]

private theorem array64_split2_cells (p i1 i2 : BitVec 64) (wM : List (BitVec 64))
    (h12 : i1.toNat < i2.toNat) (h2 : i2.toNat < wM.length) :
    array64 p wM =
      (cell64 (p + i1 * 8#64) (wM.getD i1.toNat 0#64) ⋆
       cell64 (p + i2 * 8#64) (wM.getD i2.toNat 0#64) ⋆
       array64 p (wM.take i1.toNat) ⋆
       array64 (p + (i1 + 1#64) * 8#64) ((wM.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)) ⋆
       array64 (p + (i2 + 1#64) * 8#64) (wM.drop (i2.toNat + 1))) := by
  have h1 : i1.toNat < wM.length := Nat.lt_trans h12 h2
  have hpre : (wM.take i1.toNat).length = i1.toNat :=
    List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt h1))
  have hmid : ((wM.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)).length =
      i2.toNat - i1.toNat - 1 := by
    rw [List.length_take, List.length_drop, ← Nat.sub_add_eq]
    exact Nat.min_eq_left (Nat.sub_le_sub_right (Nat.le_of_lt h2) _)
  rw [array64_join2_cells p i1 i2 _ _ _ _ _ hpre hmid h12, list_split2_set wM _ _ h12 h2,
    ← bp_getElem_eq_getD_eq wM h1 rfl, List.set_getElem_self,
    ← bp_getElem_eq_getD_eq wM h2 rfl, List.set_getElem_self]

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
private theorem ctx_wlo_whi_eq {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.wloOff.toNat + ctx.mBV.toNat = ctx.whiOff.toNat := by
  rw [ctx.hwlo, ctx.hwhi, add_mul2, add_mul3]
private theorem ctx_whi_plo_eq {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.whiOff.toNat + ctx.mBV.toNat = ctx.ploOff.toNat := by
  rw [ctx.hwhi, ctx.hplo, add_mul3, add_mul4]
private theorem ctx_plo_le_scr {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.ploOff.toNat ≤ ctx.scrOff.toNat := by
  rw [ctx.hplo, ctx.hscr]; exact Nat.le_add_right _ _
private theorem ctx_wlo_lt_whi {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : BpCtx pws cws wLen) : ctx.wloOff.toNat < ctx.whiOff.toNat :=
  ctx_wlo_whi_eq ctx ▸ Nat.lt_add_of_pos_right (ctx.hmEq ▸ ctx.hCertHdr.2.2.2.1)
private theorem ctx_lt_wlo_of_lt8 {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < 8) : k < ctx.wloOff.toNat :=
  ctx.hwlo ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
private theorem ctx_elo_lt_wlo {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.mBV.toNat) :
    ruqOutHdrWords + k < ctx.wloOff.toNat := by
  rw [ctx.hwlo, add_mul2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_add_right _ _)
private theorem ctx_ehi_lt_wlo {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.mBV.toNat) :
    ctx.ehiOff.toNat + k < ctx.wloOff.toNat := by
  rw [ctx.hehi, ctx.hwlo, add_mul2]; exact Nat.add_lt_add_left hk _
private theorem ctx_wlo_add_lt_scr {pws cws : List (BitVec 64)} {wLen m : Nat}
    (ctx : BpCtx pws cws wLen) (hm : m < ctx.mBV.toNat) :
    ctx.wloOff.toNat + m < ctx.scrOff.toNat :=
  Nat.lt_of_lt_of_le (ctx_wlo_whi_eq ctx ▸ Nat.add_lt_add_left hm _)
    (Nat.le_trans (ctx_whi_plo_eq ctx ▸ Nat.le_add_right _ _) (ctx_plo_le_scr ctx))
private theorem ctx_whi_add_lt_scr {pws cws : List (BitVec 64)} {wLen m : Nat}
    (ctx : BpCtx pws cws wLen) (hm : m < ctx.mBV.toNat) :
    ctx.whiOff.toNat + m < ctx.scrOff.toNat :=
  Nat.lt_of_lt_of_le (ctx_whi_plo_eq ctx ▸ Nat.add_lt_add_left hm _) (ctx_plo_le_scr ctx)
private theorem ctx_lt64_of_lt_scr {pws cws : List (BitVec 64)} {wLen k : Nat}
    (ctx : BpCtx pws cws wLen) (hk : k < ctx.scrOff.toNat) : k < 2 ^ 64 :=
  Nat.lt_trans hk (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
    (Nat.le_of_lt (ctx_scr_lt_pow60 ctx))) (by decide))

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

private def BpExpInv (wM wP : List (BitVec 64)) (ehiOff wloOff whiOff : Nat)
    (eRef : BitVec 64) (k : Nat) : Prop :=
  let ul := wP.getD (wloOff + k) 0#64
  let uh := wP.getD (whiOff + k) 0#64
  f64IsFinite ul = true ∧ f64IsFinite uh = true ∧
  ExpNegBracket
    ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + k) 0#64) - f64ValRat eRef))
    ((1 / 2) * (f64ValRat (wM.getD (ehiOff + k) 0#64) - f64ValRat eRef))
    (f64ValRat ul) (f64ValRat uh)

private def BpHdrInv (pws cws wM : List (BitVec 64)) (eRef zLo zHi : BitVec 64) : Prop :=
  wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
  f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
  0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM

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

/-! ## 2. Sub-ASTs & Pass-2 Store Slice (`bpPass2StoreSub`) -/

private c0_subexpr! bpPass1LoopSub from ruq_check_boltzmann_pips_body at
  [to_loop 1]

private c0_subexpr! bpPass1ExitSub from bpPass1LoopSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! bpPass1ExpSub from bpPass1LoopSub at
  [to_group 1, body 0, to_jnz 1, jnzT,
   to_call "f64_sub_lo", callSkip 1, to_group 1, body 0,
   to_call "f64_mul_lo", callSkip 1, to_group 1, body 0,
   to_call "f64_mul_hi", callSkip 1]

private c0_subexpr! bpPass2StoreSub from bpPass2Sub at
  [to_group 1, body 0, to_jnz 1, jnzT,
   to_call "f64_div_hi", callSkip 1, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private theorem bp_pass2_store_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr workPtr m wl2 wh2 s0 s1 s2 s3 : BitVec 64}
    {pws cws wN wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mm : Mem 64}
    {J : Cont [i64]}
    (ctx : BpCtx pws cws wLen) (hwNL : wN.length = ctx.scrOff.toNat)
    (hmLt : m.toNat < ctx.mBV.toNat)
    (hmm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wN ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm)
    (hNext : ∀ (w2 : List (BitVec 64)) (m2 : Mem 64),
      w2 = (wN.set (ctx.wloOff.toNat + m.toNat) wl2).set (ctx.whiOff.toNat + m.toNat) wh2 →
      w2.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2 →
      J (m + (1 : BitVec 64), ()) m2) :
    wp Γ Q X (bpPass2StoreSub workPtr ctx.wloOff ctx.whiOff (J, ()) m wl2 wh2) mm := by
  have hWloAdd : (ctx.wloOff + m).toNat = ctx.wloOff.toNat + m.toNat :=
    bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_wlo_add_lt_scr ctx hmLt))
  have hWhiAdd : (ctx.whiOff + m).toNat = ctx.whiOff.toNat + m.toNat :=
    bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_whi_add_lt_scr ctx hmLt))
  unfold bpPass2StoreSub
  refine wp_join_let _ _ (fun (_ : Tup Val []) m1 =>
    ∃ w1 : List (BitVec 64), w1 = wN.set (ctx.wloOff.toNat + m.toNat) wl2 ∧
    w1.length = ctx.scrOff.toNat ∧
    (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w1 ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1) ?_ ?_
  · intro JsW1 hJsW1
    have hLt1 : (ctx.wloOff + m).toNat < wN.length :=
      hWloAdd.symm ▸ hwNL ▸ ctx_wlo_add_lt_scr ctx hmLt
    sym =>
      fsteps
      ftactic =>
        have hAddr :
            workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
              (Ty.bits 64) (Arg.var ctx.wloOff).val (Arg.var m).val * 8 =
            workPtr + (ctx.wloOff + m) * 8#64 := rfl
        rw [hAddr]
        sym =>
          fsteps
          tactic =>
            refine hJsW1 () _ ⟨_, rfl, by rw [List.length_set, hwNL], ?_⟩
            rw [show ctx.wloOff.toNat + m.toNat = (ctx.wloOff + m).toNat from hWloAdd.symm]
            framecalc
  rintro ⟨⟩ m1 ⟨w1, hw1Eq, hw1L, hm1⟩
  clear hmm
  refine wp_join_let _ _ (fun (_ : Tup Val []) m2 =>
    ∃ w2 : List (BitVec 64), w2 = w1.set (ctx.whiOff.toNat + m.toNat) wh2 ∧
    w2.length = ctx.scrOff.toNat ∧
    (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2) ?_ ?_
  · intro JsW2 hJsW2
    have hLt2 : (ctx.whiOff + m).toNat < w1.length :=
      hWhiAdd.symm ▸ hw1L ▸ ctx_whi_add_lt_scr ctx hmLt
    sym =>
      fsteps
      ftactic =>
        have hAddr :
            workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
              (Ty.bits 64) (Arg.var ctx.whiOff).val (Arg.var m).val * 8 =
            workPtr + (ctx.whiOff + m) * 8#64 := rfl
        rw [hAddr]
        sym =>
          fsteps
          tactic =>
            refine hJsW2 () _ ⟨_, rfl, by rw [List.length_set, hw1L], ?_⟩
            rw [show ctx.whiOff.toNat + m.toNat = (ctx.whiOff + m).toNat from hWhiAdd.symm]
            framecalc
  rintro ⟨⟩ m2 ⟨w2, hw2Eq, hw2L, hm2⟩
  sym => fsteps; tactic => exact hNext w2 m2 (by rw [hw2Eq, hw1Eq]) hw2L hm2

/-! ## 3. Pass 2: Normalize Simplex Weights `[w_lo[m], w_hi[m]] ⊆ [0, 1]` (`bpPass2Sub`) -/

private theorem bp_pass2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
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
    (hHdr : BpHdrInv pws cws wM eRef zLo zHi)
    (hU : ∀ m : Fin ctx.mBV.toNat,
      BpExpInv wM wM ctx.ehiOff.toNat ctx.wloOff.toNat ctx.whiOff.toNat eRef m.val)
    (hZLoLe : f64ValRat zLo ≤ finSum (fun m : Fin ctx.mBV.toNat =>
      f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64)))
    (hZHiGe : finSum (fun m : Fin ctx.mBV.toNat =>
      f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64)) ≤ f64ValRat zHi)
    (hPost : BpPost Q poolPtr certPtr workPtr pws cws wLen R) :
    wp Γ Q X (bpPass2Sub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo zHi) mem := by
  have hncM : ctx.ncBV.toNat ≤ 65536 := ctx_nc_le ctx
  have hmM : ctx.mBV.toNat ≤ 4096 := ctx_m_le ctx
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hehi := ctx.hehi; have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hscr := ctx.hscr
  have hScrBig : ctx.scrOff.toNat + 4 < 2 ^ 60 := ctx_scr_lt_pow60 ctx
  have hwFit := ctx.hwFit
  have hFail : ∀ (wN : List (BitVec 64)) (m' : Mem 64), wN.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wN ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m' :=
    fun wN m' hwl hm' => by
      have hj := bp_array64_join_scr4 workPtr ctx.scrOff wN wTail s0 s1 s2 s3 hwl hScrBig
      exact hPost false (wN ++ [s0, s1, s2, s3] ++ wTail) m'
        (by simp only [List.length_append, List.length_cons, List.length_nil, hwl]
            exact scr4_len_eq hwFit hwTL)
        (by rw [← hj]; exact fperm% hm') (fun h => Bool.noConfusion h)
  let uLo : Fin ctx.mBV.toNat → Rat := fun m => f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64)
  let uHi : Fin ctx.mBV.toNat → Rat := fun m => f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64)
  unfold ruqOutHdrWords at hehi hwlo hwhi hscr
  unfold bpPass2Sub
  refine wp_loop_inv (ts := [i64])
    (fun (m, ()) mm =>
      ∃ wN : List (BitVec 64),
        wN.length = ctx.scrOff.toNat ∧
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wN ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm ∧
        m.toNat ≤ ctx.mBV.toNat ∧
        (∀ idx < ctx.wloOff.toNat, wN.getD idx 0#64 = wM.getD idx 0#64) ∧
        (∀ k : Fin ctx.mBV.toNat, m.toNat ≤ k.val →
          wN.getD (ctx.wloOff.toNat + k.val) 0#64 = wM.getD (ctx.wloOff.toNat + k.val) 0#64 ∧
          wN.getD (ctx.whiOff.toNat + k.val) 0#64 = wM.getD (ctx.whiOff.toNat + k.val) 0#64) ∧
        (∀ k : Fin ctx.mBV.toNat, k.val < m.toNat →
          let wl := wN.getD (ctx.wloOff.toNat + k.val) 0#64
          let wh := wN.getD (ctx.whiOff.toNat + k.val) 0#64
          f64IsFinite wl = true ∧ 0 ≤ f64ValRat wl ∧ f64ValRat wl ≤ 1 ∧
          f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧ f64ValRat wh ≤ 1 ∧
          f64ValRat wl ≤ uLo k / f64ValRat zHi ∧
          (f64ValRat wh = 1 ∨ uHi k / f64ValRat zLo ≤ f64ValRat wh)))
    (fun (m, ()) _ => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_)
    (fun J (m, ()) mm ⟨wN, hwNL, hmm, hmLe, hPreN, hUnnorm, hNorm⟩ ih => ?_)
  · sym => fsteps; tactic =>
      exact ⟨wM, hwML, hm, Nat.zero_le _, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
        fun _ h => by simp at h⟩
  · by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEq : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
      sym =>
        fsteps_nogrp
        ftactic =>
          have hmC : ctx.mBV.toNat = (cws.getD 2 0#64).toNat := congrArg BitVec.toNat ctx.hmEq
          have hHdrN : BpHdrInv pws cws wN eRef zLo zHi :=
            ⟨(hPreN 4 (ctx_lt_wlo_of_lt8 ctx (by decide))).trans hHdr.1,
             (hPreN 5 (ctx_lt_wlo_of_lt8 ctx (by decide))).trans hHdr.2.1,
             (hPreN 6 (ctx_lt_wlo_of_lt8 ctx (by decide))).trans hHdr.2.2.1,
             hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.1,
             hHdr.2.2.2.2.2.2.2.1,
             ebicValid_of_prefix_eq hHdr.2.2.2.2.2.2.2.2
               (hPreN 4 (ctx_lt_wlo_of_lt8 ctx (by decide)))
               (fun k hk => hPreN _ (ctx_elo_lt_wlo ctx (hmC.symm ▸ hk)))
               (fun k hk => hPreN _ (by
                 rw [← hmC, ← ctx.hehi]; exact ctx_ehi_lt_wlo ctx (hmC.symm ▸ hk)))
               ctx.hCertHdr.2.2.2.2.2.1⟩
          exact bp_pass3_zero_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx
            hwNL hwTL hmm hHdrN
            (fun k hk => by
              have h := hNorm ⟨k, hk⟩ (hmEq.symm ▸ hk)
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
            ⟨uLo, uHi, fun k => by
              rw [hPreN _ (ctx_elo_lt_wlo ctx k.isLt), hPreN _ (ctx_ehi_lt_wlo ctx k.isLt)]
              exact (hU k).2.2, hZLoLe, hZHiGe,
              fun k => (hNorm k (by rw [hmEq]; exact k.isLt)).2.2.2.2.2.2⟩
            hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_le hmDone
      have hwloLt : m.toNat + ctx.wloOff.toNat < wN.length :=
        Nat.add_comm _ _ ▸ hwNL ▸ ctx_wlo_add_lt_scr ctx hmLt
      have hwhiLt : m.toNat + ctx.whiOff.toNat < wN.length :=
        Nat.add_comm _ _ ▸ hwNL ▸ ctx_whi_add_lt_scr ctx hmLt
      have hUnM := hUnnorm ⟨m.toNat, hmLt⟩ (Nat.le_refl _)
      have huM := hU ⟨m.toNat, hmLt⟩
      have huLoNN : 0 ≤ uLo ⟨m.toNat, hmLt⟩ := huM.2.2.2.2.1
      have hzHiPos : 0 < f64ValRat zHi := by
        have := hHdr.2.2.2.2.2.2.1; have := hHdr.2.2.2.2.2.2.2.1; grind
      sym =>
        fsteps_nogrp
        fcall hDivLo; rename_i wl0 hwl0; fsteps_nogrp
        fcall hDivHi; rename_i wh0 hwh0; fsteps_nogrp
        · ftactic =>
            have hwl0F : f64IsFinite wl0 = true := (f64IsFinite_iff_expMask wl0).mpr (by assumption)
            have hwh0F : f64IsFinite wh0 = true := (f64IsFinite_iff_expMask wh0).mpr (by assumption)
            obtain ⟨_, _, _, hdivL⟩ := hwl0 hwl0F
            obtain ⟨_, _, _, hdivH⟩ := hwh0 hwh0F
            rw [bp_getElem_eq_getD_eq wN hwloLt (Nat.add_comm _ _), hUnM.1] at hdivL
            rw [bp_getElem_eq_getD_eq wN hwhiLt (Nat.add_comm _ _), hUnM.2] at hdivH
            refine wp_join_let _ _ (fun (wl1, ()) m' =>
              m' = mm ∧ f64IsFinite wl1 = true ∧ 0 ≤ f64ValRat wl1 ∧
              f64ValRat wl1 ≤ uLo ⟨m.toNat, hmLt⟩ / f64ValRat zHi) ?_ ?_
            · intro Js1 hJs1
              sym =>
                fsteps_nogrp
                · tactic => exact hJs1 _ mm ⟨rfl, f64IsFinite_zero_c, f64ValRat_zero_nonneg,
                    by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]
                       exact rat_div_nonneg huLoNN hzHiPos⟩
                · tactic =>
                    have hge := fcmpLeaf_lt_false_ge hwl0F f64IsFinite_zero_c (by assumption)
                    rw [f64ValRat_zero] at hge; exact hJs1 _ mm ⟨rfl, hwl0F, hge, hdivL⟩
            rintro ⟨wl1, ⟨⟩⟩ m' ⟨hm', hwl1F, hwl10, hwl1Le⟩; subst m'
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_let _ _ (fun (wl2, ()) m' =>
                  m' = mm ∧ f64IsFinite wl2 = true ∧ 0 ≤ f64ValRat wl2 ∧ f64ValRat wl2 ≤ 1 ∧
                  f64ValRat wl2 ≤ uLo ⟨m.toNat, hmLt⟩ / f64ValRat zHi) ?_ ?_
                · intro Js2 hJs2
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hgt1 : 1 < f64ValRat wl1 := by
                          have h := (fcmpLeaf_eq_rat_gt hwl1F f64IsFinite_one_c).mp (by assumption)
                          rwa [f64ValRat_one] at h
                        exact hJs2 _ mm ⟨rfl, f64IsFinite_one_c, f64ValRat_one_nonneg,
                          f64ValRat_one_le_one,
                          f64ValRat_one.symm ▸ Rat.le_trans (Rat.le_of_lt hgt1) hwl1Le⟩
                    · tactic =>
                        have hle1 : f64ValRat wl1 ≤ 1 := by
                          have h := fcmpLeaf_gt_false_le hwl1F f64IsFinite_one_c (by assumption)
                          rwa [f64ValRat_one] at h
                        exact hJs2 _ mm ⟨rfl, hwl1F, hwl10, hle1, hwl1Le⟩
                rintro ⟨wl2, ⟨⟩⟩ m' ⟨hm', hwl2F, hwl20, hwl21, hwl2Le⟩; subst m'
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_let _ _ (fun (wh1, ()) m' =>
                      m' = mm ∧ f64IsFinite wh1 = true ∧ 0 ≤ f64ValRat wh1 ∧
                      uHi ⟨m.toNat, hmLt⟩ / f64ValRat zLo ≤ f64ValRat wh1) ?_ ?_
                    · intro Js3 hJs3
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hlt0 : f64ValRat wh0 < 0 := by
                              have h := (fcmpLeaf_eq_rat_lt hwh0F f64IsFinite_zero_c).mp
                                (by assumption)
                              rwa [f64ValRat_zero] at h
                            exact hJs3 _ mm ⟨rfl, f64IsFinite_zero_c, f64ValRat_zero_nonneg,
                              f64ValRat_zero.symm ▸ Rat.le_trans hdivH (Rat.le_of_lt hlt0)⟩
                        · tactic =>
                            have hge :=
                              fcmpLeaf_lt_false_ge hwh0F f64IsFinite_zero_c (by assumption)
                            rw [f64ValRat_zero] at hge; exact hJs3 _ mm ⟨rfl, hwh0F, hge, hdivH⟩
                    rintro ⟨wh1, ⟨⟩⟩ m' ⟨hm', hwh1F, hwh10, hwh1Ge⟩; subst m'
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_let _ _ (fun (wh2, ()) m' =>
                          m' = mm ∧ f64IsFinite wh2 = true ∧ 0 ≤ f64ValRat wh2 ∧ f64ValRat wh2 ≤ 1 ∧
                          (f64ValRat wh2 = 1 ∨
                            uHi ⟨m.toNat, hmLt⟩ / f64ValRat zLo ≤ f64ValRat wh2)) ?_ ?_
                        · intro Js4 hJs4
                          sym =>
                            fsteps_nogrp
                            · tactic => exact hJs4 _ mm ⟨rfl, f64IsFinite_one_c,
                                f64ValRat_one_nonneg, f64ValRat_one_le_one, Or.inl f64ValRat_one⟩
                            · tactic =>
                                have hle1 : f64ValRat wh1 ≤ 1 := by
                                  have h := fcmpLeaf_gt_false_le hwh1F f64IsFinite_one_c
                                    (by assumption)
                                  rwa [f64ValRat_one] at h
                                exact hJs4 _ mm ⟨rfl, hwh1F, hwh10, hle1, Or.inr hwh1Ge⟩
                        rintro ⟨wh2, ⟨⟩⟩ m' ⟨hm', hwh2F, hwh20, hwh21, hwh2Ge⟩; subst m'
                        refine bp_pass2_store_wp ctx hwNL hmLt hmm fun w2 m2 hw2Eq hw2L hm2 => ?_
                        dsimp only at hw2Eq
                        have hm1N := bp_bv_add1_toNat (a := m)
                          (Nat.lt_of_le_of_lt (Nat.le_trans hmLt hmM) (by decide))
                        have hsep := Nat.le_of_eq (ctx_wlo_whi_eq ctx)
                        refine ih (m + (1 : BitVec 64), ()) m2
                          (by dsimp only; rw [hm1N]
                              exact Nat.sub_lt_sub_left hmLt (Nat.lt_succ_self _)) ?_
                        dsimp only
                        refine ⟨w2, hw2L, hm2, hm1N ▸ hmLt, fun idx hidx => ?_,
                          fun k hk => ?_, fun k hk => ?_⟩
                        · rw [hw2Eq, getD_set2_lt (Nat.le_of_lt (ctx_wlo_lt_whi ctx)) hidx]
                          exact hPreN idx hidx
                        · rw [hm1N] at hk
                          have hne : k.val ≠ m.toNat := Nat.ne_of_gt hk
                          rw [hw2Eq, getD_set2_ne1 hsep k.isLt hne, getD_set2_ne2 hsep hmLt hne]
                          exact hUnnorm k (Nat.le_of_succ_le hk)
                        · rw [hm1N] at hk
                          by_cases hkm : k.val = m.toNat
                          · have hkEq : k = ⟨m.toNat, hmLt⟩ := Fin.ext hkm
                            rw [hkEq, hw2Eq,
                              getD_set2_self1 (ctx_wlo_lt_whi ctx)
                                (hwNL ▸ ctx_wlo_add_lt_scr ctx hmLt),
                              getD_set2_self2 (hwNL ▸ ctx_whi_add_lt_scr ctx hmLt)]
                            exact ⟨hwl2F, hwl20, hwl21, hwh2F, hwh20, hwh21, hwl2Le, hwh2Ge⟩
                          · rw [hw2Eq, getD_set2_ne1 hsep k.isLt hkm, getD_set2_ne2 hsep hmLt hkm]
                            exact hNorm k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm)
        · tactic => exact hFail wN mm hwNL hmm
        · tactic => exact hFail wN mm hwNL hmm

/-! ## 4. Pass 1 Exit (`bpPass1ExitSub`) & Top-Level WP (`ruq_check_boltzmann_pips_wp`) -/

private theorem bp_pass1_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi s0 s1 s2 s3 : BitVec 64}
    {pws cws wM0 wP wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mm : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwPL : wP.length = ctx.scrOff.toNat) (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hmm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wP ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm)
    (heRefEq : eRef = wM0.getD 4 0#64) (heRefF : f64IsFinite eRef = true)
    (hEb0 : EbicValid pws cws wM0)
    (hPreP : ∀ idx < ctx.wloOff.toNat, wP.getD idx 0#64 = wM0.getD idx 0#64)
    (hUP : ∀ k < ctx.mBV.toNat,
      BpExpInv wM0 wP ctx.ehiOff.toNat ctx.wloOff.toNat ctx.whiOff.toNat eRef k)
    (hzLoI : f64IsFinite zLo = true → f64ValRat zLo ≤
      partSumQ (fun k => f64ValRat (wP.getD (ctx.wloOff.toNat + k) 0#64)) ctx.mBV.toNat)
    (hzHiI : f64IsFinite zHi = true →
      partSumQ (fun k => f64ValRat (wP.getD (ctx.whiOff.toNat + k) 0#64)) ctx.mBV.toNat ≤
        f64ValRat zHi)
    (hFail : Q (false, ()) mm)
    (hPost : BpPost Q poolPtr certPtr workPtr pws cws wLen R) :
    wp Γ Q X (bpPass1ExitSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo zHi) mm := by
  have hscr := ctx.hscr
  have hltScr8 : ∀ k < 8, k < ctx.scrOff.toNat := fun k hk =>
    hscr ▸ Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hw5 : 5 < wP.length := hwPL ▸ hltScr8 5 (by decide)
  unfold bpPass1ExitSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hzLoF : f64IsFinite zLo = true := (f64IsFinite_iff_expMask zLo).mpr (by assumption)
        have hzLoPos : 0 < f64ValRat zLo := (fcmpLeaf_gt_zero_iff hzLoF).mp (by assumption)
        have hzHiF : f64IsFinite zHi = true := (f64IsFinite_iff_expMask zHi).mpr (by assumption)
        have hzLe : f64ValRat zLo ≤ f64ValRat zHi :=
          (fcmpLeaf_eq_rat_le hzLoF hzHiF).mp (by assumption)
        refine wp_join_let _ _ (fun (_ : Tup Val []) m1 =>
          ∃ w1 : List (BitVec 64), w1 = wP.set 5 zLo ∧ w1.length = ctx.scrOff.toNat ∧
          (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w1 ⋆
            cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
            cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
            cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
            cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
            array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1) ?_ ?_
        · intro JsW5 hJsW5
          sym => fsteps; tactic =>
            refine hJsW5 () _ ⟨_, rfl, by rw [List.length_set, hwPL], ?_⟩; framecalc
        rintro ⟨⟩ m1 ⟨w1, hw1Eq, hw1L, hm1⟩
        clear hmm
        have hw6 : 6 < w1.length := hw1L ▸ hltScr8 6 (by decide)
        refine wp_join_let _ _ (fun (_ : Tup Val []) m2 =>
          ∃ w2 : List (BitVec 64), w2 = w1.set 6 zHi ∧ w2.length = ctx.scrOff.toNat ∧
          (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w2 ⋆
            cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
            cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
            cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
            cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
            array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m2) ?_ ?_
        · intro JsW6 hJsW6
          sym => fsteps; tactic =>
            refine hJsW6 () _ ⟨_, rfl, by rw [List.length_set, hw1L], ?_⟩; framecalc
        rintro ⟨⟩ m2 ⟨w2, hw2Eq, hw2L, hm2⟩
        have hw2Ne56 : ∀ idx, idx ≠ 5 → idx ≠ 6 → w2.getD idx 0#64 = wP.getD idx 0#64 :=
          fun idx h5 h6 => by
            rw [hw2Eq, bp_getD_set_ne _ _ h6.symm, hw1Eq, bp_getD_set_ne _ _ h5.symm]
        have hw2Ge8 : ∀ idx, 8 ≤ idx → w2.getD idx 0#64 = wP.getD idx 0#64 := fun idx h8 =>
          hw2Ne56 idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h8))
            (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h8))
        have hGe8Add : ∀ {a b : Nat}, 8 ≤ a → 8 ≤ a + b :=
          fun h => Nat.le_trans h (Nat.le_add_right _ _)
        have hGe8Off : ∀ (o k : Nat), 8 ≤ o → w2.getD (o + k) 0#64 = wP.getD (o + k) 0#64 :=
          fun _ _ h => hw2Ge8 _ (hGe8Add h)
        have hge8_ehi : 8 ≤ ctx.ehiOff.toNat := ctx.hehi ▸ Nat.le_add_right 8 _
        have hge8_wlo : 8 ≤ ctx.wloOff.toNat := ctx.hwlo ▸ Nat.le_add_right 8 _
        have hge8_whi : 8 ≤ ctx.whiOff.toNat := ctx.hwhi ▸ Nat.le_add_right 8 _
        have hmC : ctx.mBV.toNat = (cws.getD 2 0#64).toNat := congrArg BitVec.toNat ctx.hmEq
        have h4Eq : w2.getD 4 0#64 = wM0.getD 4 0#64 :=
          (hw2Ne56 4 (by decide) (by decide)).trans (hPreP 4 (ctx_lt_wlo_of_lt8 ctx (by decide)))
        have hHdr2 : BpHdrInv pws cws w2 eRef zLo zHi :=
          ⟨h4Eq.trans heRefEq.symm,
           by rw [hw2Eq, bp_getD_set_ne _ _ (by decide), hw1Eq, bp_getD_set_eq _ _ hw5],
           by rw [hw2Eq, bp_getD_set_eq _ _ hw6],
           heRefF, hzLoF, hzHiF, hzLoPos, hzLe,
           ebicValid_of_prefix_eq hEb0 h4Eq
             (fun k hk => (hw2Ge8 _ (Nat.le_add_right 8 _)).trans
               (hPreP _ (ctx_elo_lt_wlo ctx (hmC.symm ▸ hk))))
             (fun k hk => (hw2Ge8 _ (hGe8Add (Nat.le_add_right 8 _))).trans
               (hPreP _ (by
                 change ruqOutHdrWords + (cws.getD 2 0#64).toNat + k < ctx.wloOff.toNat
                 rw [← hmC, ← ctx.hehi]; exact ctx_ehi_lt_wlo ctx (hmC.symm ▸ hk))))
             ctx.hCertHdr.2.2.2.2.2.1⟩
        have hU2 : ∀ k : Fin ctx.mBV.toNat,
            BpExpInv w2 w2 ctx.ehiOff.toNat ctx.wloOff.toNat ctx.whiOff.toNat eRef k.val :=
          fun k => by
            dsimp only [BpExpInv]
            rw [hGe8Off _ _ hge8_wlo, hGe8Off _ _ hge8_whi,
              hGe8Off ruqOutHdrWords k.val (Nat.le_refl 8), hGe8Off _ _ hge8_ehi,
              hPreP _ (ctx_elo_lt_wlo ctx k.isLt), hPreP _ (ctx_ehi_lt_wlo ctx k.isLt)]
            exact hUP k.val k.isLt
        have hSumEq : ∀ (o : Nat), 8 ≤ o →
            finSum (fun k : Fin ctx.mBV.toNat => f64ValRat (w2.getD (o + k.val) 0#64)) =
            partSumQ (fun k => f64ValRat (wP.getD (o + k) 0#64)) ctx.mBV.toNat := fun o ho => by
          rw [← partSumQ_eq_finSum]
          exact partSumQ_congr ctx.mBV.toNat fun j hj => by
            simp only [hj, ↓reduceDIte, hGe8Off _ _ ho]
        exact bp_pass2_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivLo hDivHi
          ctx hw2L hwTL hm2 hHdr2 hU2 (hSumEq _ hge8_wlo ▸ hzLoI hzLoF)
          (hSumEq _ hge8_whi ▸ hzHiI hzHiF) hPost
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail

private theorem bp_pass1_exp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    {poolPtr certPtr workPtr eRef zLo zHi m hLo hHi s0 s1 s2 s3 : BitVec 64}
    {pws cws wM0 wP wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mm : Mem 64}
    {J : Cont [f64, f64, i64]}
    (ctx : BpCtx pws cws wLen) (hwPL : wP.length = ctx.scrOff.toNat)
    (hmLt : m.toNat < ctx.mBV.toNat)
    (hmm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wP ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm)
    (hElGeRef : f64ValRat eRef ≤ f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64))
    (hElLeEh : f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) ≤
      f64ValRat (wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64))
    (hhLoBd : f64IsFinite hLo = true → 0 ≤ f64ValRat hLo ∧
      f64ValRat hLo ≤ (1 / 2) *
        (f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) - f64ValRat eRef))
    (hhHiBd : f64IsFinite hHi = true →
      (1 / 2) * (f64ValRat (wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64) - f64ValRat eRef) ≤
        f64ValRat hHi)
    (hFail : ∀ (wN : List (BitVec 64)) (m' : Mem 64), wN.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wN ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m')
    (hNext : ∀ (zLo' zHi' uLoM uHiM : BitVec 64) (wP' : List (BitVec 64)) (me : Mem 64),
      wP' = (wP.set (ctx.wloOff.toNat + m.toNat) uLoM).set (ctx.whiOff.toNat + m.toNat) uHiM →
      wP'.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wP' ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) me →
      f64IsFinite uLoM = true → f64IsFinite uHiM = true →
      ExpNegBracket
        ((1 / 2) * (f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) - f64ValRat eRef))
        ((1 / 2) * (f64ValRat (wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64) - f64ValRat eRef))
        (f64ValRat uLoM) (f64ValRat uHiM) →
      (f64IsFinite zLo' = true → f64IsFinite zLo = true ∧
        f64ValRat zLo' ≤ f64ValRat zLo + f64ValRat uLoM) →
      (f64IsFinite zHi' = true → f64IsFinite zHi = true ∧
        f64ValRat zHi + f64ValRat uHiM ≤ f64ValRat zHi') →
      J (zLo', zHi', m + (1 : BitVec 64), ()) me) :
    wp Γ Q X (bpPass1ExpSub workPtr ctx.wloOff ctx.whiOff (J, ()) zLo zHi m hLo hHi) mm := by
  let i1 : BitVec 64 := ctx.wloOff + m
  let i2 : BitVec 64 := ctx.whiOff + m
  have hi1N : i1.toNat = ctx.wloOff.toNat + m.toNat :=
    bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_wlo_add_lt_scr ctx hmLt))
  have hi2N : i2.toNat = ctx.whiOff.toNat + m.toNat :=
    bp_bv_add_toNat_small (ctx_lt64_of_lt_scr ctx (ctx_whi_add_lt_scr ctx hmLt))
  have hi12 : i1.toNat < i2.toNat :=
    hi1N.symm ▸ hi2N.symm ▸ Nat.add_lt_add_right (ctx_wlo_lt_whi ctx) m.toNat
  have hi2Lt : i2.toNat < wP.length := hi2N.symm ▸ hwPL ▸ ctx_whi_add_lt_scr ctx hmLt
  have hpreL : (wP.take i1.toNat).length = i1.toNat :=
    List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt (Nat.lt_trans hi12 hi2Lt)))
  have hmidL : ((wP.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)).length =
      i2.toNat - i1.toNat - 1 := by
    rw [List.length_take, List.length_drop, ← Nat.sub_add_eq]
    exact Nat.min_eq_left (Nat.sub_le_sub_right (Nat.le_of_lt hi2Lt) _)
  have hRejFn : ∀ u1 u2 : BitVec 64,
      (cell64 (workPtr + i1 * 8#64) u1 ⋆ cell64 (workPtr + i2 * 8#64) u2 ⋆
       array64 workPtr (wP.take i1.toNat) ⋆
       array64 (workPtr + (i1 + 1#64) * 8#64)
         ((wP.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)) ⋆
       array64 (workPtr + (i2 + 1#64) * 8#64) (wP.drop (i2.toNat + 1))) =
      array64 workPtr ((wP.set i1.toNat u1).set i2.toNat u2) := fun u1 u2 => by
    rw [array64_join2_cells workPtr i1 i2 _ _ _ u1 u2 hpreL hmidL hi12,
      list_split2_set wP u1 u2 hi12 hi2Lt]
  have hmmSp : (cell64 (workPtr + i1 * 8#64) (wP.getD i1.toNat 0#64) ⋆
      cell64 (workPtr + i2 * 8#64) (wP.getD i2.toNat 0#64) ⋆
      array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr (wP.take i1.toNat) ⋆
      array64 (workPtr + (i1 + 1#64) * 8#64)
        ((wP.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)) ⋆
      array64 (workPtr + (i2 + 1#64) * 8#64) (wP.drop (i2.toNat + 1)) ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm := by
    rw [array64_split2_cells workPtr i1 i2 wP hi12 hi2Lt] at hmm; exact fperm% hmm
  clear hmm
  unfold bpPass1ExpSub
  sym =>
    fsteps_nogrp
    fcall hIvExp; rename_i okE uLoM uHiM me hExpSpec; fsteps_nogrp
    · fcall hAddLo; rename_i zLo' hzLo'; fsteps_nogrp
      fcall hAddHi; rename_i zHi' hzHi'; fsteps_nogrp
      tactic =>
        have hokE : okE = true := by assumption
        obtain ⟨hhLoF, hhHiF, huLoF, huHiF, hExpBr⟩ := hExpSpec hokE
        have hExpWeak := expNegBracket_weaken
          (by grind : 0 ≤ (1 / 2) * (f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) -
            f64ValRat eRef))
          (by grind) (hhLoBd hhLoF).2 (hhHiBd hhHiF) hExpBr
        let wP' := (wP.set i1.toNat uLoM).set i2.toNat uHiM
        have hmeRej : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wP' ⋆
            cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
            cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
            cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
            cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
            array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) me := by
          dsimp only [wP']; rw [← hRejFn uLoM uHiM]; fperm
        exact hNext zLo' zHi' uLoM uHiM wP' me (by dsimp only [wP']; rw [hi1N, hi2N])
          (by simp [wP', hwPL]) hmeRej huLoF huHiF hExpWeak
          (fun hf => by obtain ⟨h1, _, h3⟩ := hzLo' hf; exact ⟨h1, h3⟩)
          (fun hf => by obtain ⟨h1, _, h3⟩ := hzHi' hf; exact ⟨h1, h3⟩)
    · tactic =>
        exact hFail ((wP.set i1.toNat uLoM).set i2.toNat uHiM) me (by simp [hwPL])
          (by rw [← hRejFn uLoM uHiM]; fperm)

private theorem bp_pass1_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {poolPtr certPtr workPtr eRef s0 s1 s2 s3 : BitVec 64}
    {pws cws wM0 wTail : List (BitVec 64)} {wLen : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : BpCtx pws cws wLen)
    (hwML0 : wM0.length = ctx.scrOff.toNat) (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hMemSplit : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM0 ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (heRefEq : eRef = wM0.getD 4 0#64) (heRefF : f64IsFinite eRef = true)
    (hEb0 : EbicValid pws cws wM0)
    (hFail : ∀ (wN : List (BitVec 64)) (m' : Mem 64), wN.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wN ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m')
    (hPost : BpPost Q poolPtr certPtr workPtr pws cws wLen R) :
    wp Γ Q X (bpPass1LoopSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.ehiOff ctx.wloOff
      ctx.whiOff ctx.ploOff ctx.phiOff ctx.scrOff eRef) mem := by
  have hncM : ctx.ncBV.toNat ≤ 65536 := ctx_nc_le ctx
  have hmM : ctx.mBV.toNat ≤ 4096 := ctx_m_le ctx
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hehi := ctx.hehi; have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hscr := ctx.hscr
  unfold bpPass1LoopSub
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (zLo, zHi, m, ()) mm =>
      ∃ wP : List (BitVec 64),
        wP.length = ctx.scrOff.toNat ∧
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wP ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mm ∧
        m.toNat ≤ ctx.mBV.toNat ∧
        (∀ idx < ctx.wloOff.toNat, wP.getD idx 0#64 = wM0.getD idx 0#64) ∧
        (∀ k < m.toNat,
          BpExpInv wM0 wP ctx.ehiOff.toNat ctx.wloOff.toNat ctx.whiOff.toNat eRef k) ∧
        (f64IsFinite zLo = true → f64ValRat zLo ≤
          partSumQ (fun k => f64ValRat (wP.getD (ctx.wloOff.toNat + k) 0#64)) m.toNat) ∧
        (f64IsFinite zHi = true →
          partSumQ (fun k => f64ValRat (wP.getD (ctx.whiOff.toNat + k) 0#64)) m.toNat ≤
            f64ValRat zHi))
    (fun (_, _, m, ()) _ => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_)
    (fun J (zLo, zHi, m, ()) mm ⟨wP, hwPL, hmm, hmLe, hPreP, hUP, hzLoI, hzHiI⟩ ih => ?_)
  · sym => fsteps; tactic =>
      exact ⟨wM0, hwML0, hMemSplit, Nat.zero_le _, fun _ _ => rfl, fun _ h => by simp at h,
        fun _ => by change f64ValRat 0#64 ≤ partSumQ _ 0; rw [partSumQ_zero, f64ValRat_zero]
                    exact Rat.le_refl,
        fun _ => by change partSumQ _ 0 ≤ f64ValRat 0#64; rw [partSumQ_zero, f64ValRat_zero]
                    exact Rat.le_refl⟩
  · by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEqN : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
      sym =>
        fstep
        fstep
        ftactic =>
          rw [hmEqN] at hUP hzLoI hzHiI
          exact bp_pass1_exit_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivLo hDivHi
            ctx hwPL hwTL hmm heRefEq heRefF hEb0 hPreP hUP hzLoI hzHiI
            (hFail wP mm hwPL hmm) hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_le hmDone
      have hWloLeScr : ctx.wloOff.toNat ≤ ctx.scrOff.toNat :=
        Nat.le_trans (Nat.le_of_lt (ctx_wlo_lt_whi ctx))
          (Nat.le_trans (ctx_whi_plo_eq ctx ▸ Nat.le_add_right _ _) (ctx_plo_le_scr ctx))
      have heloLt : m.toNat + 8 < wP.length :=
        Nat.add_comm _ _ ▸ hwPL ▸ Nat.lt_of_lt_of_le (ctx_elo_lt_wlo ctx hmLt) hWloLeScr
      have hehiLt : m.toNat + ctx.ehiOff.toNat < wP.length :=
        Nat.add_comm _ _ ▸ hwPL ▸ Nat.lt_of_lt_of_le (ctx_ehi_lt_wlo ctx hmLt) hWloLeScr
      have hEbM := hEb0.2 m.toNat (ctx.hmEq ▸ hmLt)
      have hElEq : wP[m.toNat + 8]'heloLt = wM0.getD (ruqOutHdrWords + m.toNat) 0#64 :=
        (bp_getElem_eq_getD_eq wP heloLt (Nat.add_comm _ _)).trans
          (hPreP _ (ctx_elo_lt_wlo ctx hmLt))
      have hEhEq : wP[m.toNat + ctx.ehiOff.toNat]'hehiLt =
          wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64 :=
        (bp_getElem_eq_getD_eq wP hehiLt (Nat.add_comm _ _)).trans
          (hPreP _ (ctx_ehi_lt_wlo ctx hmLt))
      have hElGeRef : f64ValRat eRef ≤ f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) :=
        heRefEq.symm ▸ hEbM.2.2.1
      have hElLeEh : f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) ≤
          f64ValRat (wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64) := by
        simpa only [show ctx.ehiOff.toNat + m.toNat =
          ruqOutHdrWords + (cws.getD 2 0#64).toNat + m.toNat by rw [hehi, ctx.hmEq]]
          using hEbM.2.2.2.1
      sym =>
        fsteps_nogrp
        fcall hSubLo; rename_i dLo0 hdLo0; fsteps_nogrp
        ftactic =>
          refine wp_join_let _ _ (fun (dLo, ()) m' =>
            m' = mm ∧ (f64IsFinite dLo = true →
              0 ≤ f64ValRat dLo ∧
              f64ValRat dLo ≤ f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) -
                f64ValRat eRef)) ?_ ?_
          · intro JsD hJsD
            sym =>
              fsteps_nogrp
              · tactic => exact hJsD _ mm ⟨rfl, fun _ =>
                  ⟨f64ValRat_zero_nonneg,
                   by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; grind⟩⟩
              · tactic => exact hJsD _ mm ⟨rfl, fun hf => by
                  have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                  rw [f64ValRat_zero] at hge
                  obtain ⟨_, _, hsub⟩ := hdLo0 hf; rw [hElEq] at hsub
                  exact ⟨hge, hsub⟩⟩
          rintro ⟨dLo, ⟨⟩⟩ m' ⟨hm', hdLoBd⟩; subst m'
          sym =>
            fsteps_nogrp
            fcall hSubHi; rename_i dHi hdHi; fsteps_nogrp
            fcall hMulLo; rename_i hLo0 hhLo0; fsteps_nogrp
            ftactic =>
              refine wp_join_let _ _ (fun (hLo, ()) m' =>
                m' = mm ∧ (f64IsFinite hLo = true →
                  0 ≤ f64ValRat hLo ∧
                  f64ValRat hLo ≤ (1 / 2) *
                    (f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) - f64ValRat eRef)))
                ?_ ?_
              · intro JsH hJsH
                sym =>
                  fsteps_nogrp
                  · tactic => exact hJsH _ mm ⟨rfl, fun _ =>
                      ⟨f64ValRat_zero_nonneg,
                       by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; grind⟩⟩
                  · tactic => exact hJsH _ mm ⟨rfl, fun hf => by
                      have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                      rw [f64ValRat_zero] at hge
                      obtain ⟨_, hdF, hmul⟩ := hhLo0 hf
                      have hhalfR : f64ValRat (0x3FE0000000000000 : BitVec 64) = 1 / 2 :=
                        f64ValRat_half
                      rw [hhalfR] at hmul
                      have hdLe := (hdLoBd hdF).2
                      exact ⟨hge, by grind⟩⟩
              rintro ⟨hLo, ⟨⟩⟩ m' ⟨hm', hhLoBd⟩; subst m'
              sym =>
                fsteps_nogrp
                fcall hMulHi; rename_i hHi hhHi; fsteps_nogrp
                ftactic =>
                  have hhHiBd : f64IsFinite hHi = true →
                      (1 / 2) * (f64ValRat (wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64) -
                        f64ValRat eRef) ≤ f64ValRat hHi := fun hf => by
                    obtain ⟨_, hdHiF, hhHiMul⟩ := hhHi hf
                    have hhalfR : f64ValRat (0x3FE0000000000000 : BitVec 64) = 1 / 2 :=
                      f64ValRat_half
                    rw [hhalfR] at hhHiMul
                    obtain ⟨_, _, hdHiSub⟩ := hdHi hdHiF
                    rw [hEhEq] at hdHiSub; grind
                  refine bp_pass1_exp_wp hIvExp hAddLo hAddHi ctx hwPL hmLt hmm
                    hElGeRef hElLeEh hhLoBd hhHiBd hFail
                    (fun zLo' zHi' uLoM uHiM wP' me hwP'Eq hwP'L hmeRej huLoF huHiF hExpWeak
                      hzLo' hzHi' => ?_)
                  dsimp only at hwP'Eq hzLo' hzHi'
                  have hm1N := bp_bv_add1_toNat (a := m)
                    (Nat.lt_of_le_of_lt (Nat.le_trans hmLt hmM) (by decide))
                  have hsep := Nat.le_of_eq (ctx_wlo_whi_eq ctx)
                  have hwloLt' : ctx.wloOff.toNat + m.toNat < wP.length :=
                    hwPL ▸ ctx_wlo_add_lt_scr ctx hmLt
                  have hwhiLt' : ctx.whiOff.toNat + m.toNat < wP.length :=
                    hwPL ▸ ctx_whi_add_lt_scr ctx hmLt
                  refine ih (zLo', zHi', m + (1 : BitVec 64), ()) me
                    (by dsimp only; rw [hm1N]
                        exact Nat.sub_lt_sub_left hmLt (Nat.lt_succ_self _)) ?_
                  dsimp only
                  refine ⟨wP', hwP'L, hmeRej, hm1N ▸ hmLt, fun idx hidx => ?_,
                    fun k hk => ?_, fun hf => ?_, fun hf => ?_⟩
                  · rw [hwP'Eq, getD_set2_lt (Nat.le_of_lt (ctx_wlo_lt_whi ctx)) hidx]
                    exact hPreP idx hidx
                  · rw [hm1N] at hk; dsimp only [BpExpInv]
                    by_cases hkm : k = m.toNat
                    · subst hkm
                      rw [hwP'Eq, getD_set2_self1 (ctx_wlo_lt_whi ctx) hwloLt',
                        getD_set2_self2 hwhiLt']
                      exact ⟨huLoF, huHiF, hExpWeak⟩
                    · have hkLt : k < m.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
                      rw [hwP'Eq, getD_set2_ne1 hsep (Nat.lt_trans hkLt hmLt) hkm,
                        getD_set2_ne2 hsep hmLt hkm]
                      exact hUP k hkLt
                  · obtain ⟨hzF0, hadd⟩ := hzLo' hf; have hprev := hzLoI hzF0
                    have hcur : wP'.getD (ctx.wloOff.toNat + m.toNat) 0#64 = uLoM := by
                      rw [hwP'Eq]; exact getD_set2_self1 (ctx_wlo_lt_whi ctx) hwloLt'
                    rw [hm1N, partSumQ_succ, hcur,
                      partSumQ_congr m.toNat
                        (g := fun k => f64ValRat (wP.getD (ctx.wloOff.toNat + k) 0#64))
                        (fun k hk => by
                          rw [hwP'Eq, getD_set2_ne1 hsep (Nat.lt_trans hk hmLt) (Nat.ne_of_lt hk)])]
                    grind
                  · obtain ⟨hzF0, hadd⟩ := hzHi' hf; have hprev := hzHiI hzF0
                    have hcur : wP'.getD (ctx.whiOff.toNat + m.toNat) 0#64 = uHiM := by
                      rw [hwP'Eq]; exact getD_set2_self2 hwhiLt'
                    rw [hm1N, partSumQ_succ, hcur,
                      partSumQ_congr m.toNat
                        (g := fun k => f64ValRat (wP.getD (ctx.whiOff.toNat + k) 0#64))
                        (fun k hk => by rw [hwP'Eq, getD_set2_ne2 hsep hmLt (Nat.ne_of_lt hk)])]
                    grind

/-- `ruq_check_boltzmann_pips` satisfies `ruqCheckBoltzmannPipsSpec`
(`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem ruq_check_boltzmann_pips_wp (Γ : Env)
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec) (hIvExp : Γ.Has "iv_exp_neg_f64" ivExpNegF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, ruqCheckBoltzmannPipsSpec xs m Q X →
      Func.wp Γ ruq_check_boltzmann_pips_body xs m Q X := by
  rintro ⟨poolPtr, certPtr, workPtr, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hMem, hPoolHdr, hCertHdr, hDedup, hEbic, hwFit0, hPost⟩
  have hp12' : 12 ≤ pws.length := hPoolHdr.1; have hc8' : 8 ≤ cws.length := hCertHdr.1
  have hpLt : ∀ i < 12, i < pws.length := fun _ hi => Nat.lt_of_lt_of_le hi hp12'
  let nRawBV := pws[2]'(hpLt 2 (by decide)); let ncBV := pws[4]'(hpLt 4 (by decide))
  let npBV := pws[5]'(hpLt 5 (by decide)); let kcBV := pws[6]'(hpLt 6 (by decide))
  let flagsBV := pws[7]'(hpLt 7 (by decide)); let nEffBV := pws[8]'(hpLt 8 (by decide))
  let gammaBV := pws[9]'(hpLt 9 (by decide)); let unseenBV := pws[10]'(hpLt 10 (by decide))
  let kMinBV := pws[11]'(hpLt 11 (by decide))
  let mBV := cws[2]'(Nat.lt_of_lt_of_le (by decide) hCertHdr.1)
  have hncEq : ncBV = pws.getD 4 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hnpEq : npBV = pws.getD 5 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hmEq : mBV = cws.getD 2 0#64 := bp_getElem_eq_getD_eq cws _ rfl
  have hncM' : ncBV.toNat ≤ 65536 := hncEq.symm ▸ hPoolHdr.2.2.2.2.2.2.2.2.1
  have hnpM' : npBV.toNat ≤ 4096 := hnpEq.symm ▸ hPoolHdr.2.2.2.2.2.2.2.2.2.2.1
  have hmM' : mBV.toNat ≤ 4096 :=
    hmEq.symm ▸ Nat.le_trans hCertHdr.2.2.2.2.1 hPoolHdr.2.2.2.2.2.2.2.2.2.2.1
  have hAddS : ∀ {a b : BitVec 64} {na : Nat}, a.toNat = na → na ≤ 200000 → b.toNat ≤ 65536 →
      (a + b).toNat = na + b.toNat := fun ha hna hb =>
    ha ▸ bp_bv_add_toNat_small (ha.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add hna hb) (by decide))
  have hm64 : mBV.toNat ≤ 65536 := Nat.le_trans hmM' (by decide)
  have h2m : ((2 : BitVec 64) * mBV).toNat = 2 * mBV.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmM') (by decide))]
  have hdk1 : ((8 : BitVec 64) + npBV).toNat = 8 + npBV.toNat :=
    hAddS (na := 8) rfl (by decide) (Nat.le_trans hnpM' (by decide))
  have hdk : ((8 : BitVec 64) + npBV + (2 : BitVec 64) * mBV).toNat =
      ruqCertHdrWords + npBV.toNat + 2 * mBV.toNat :=
    (hAddS hdk1 (Nat.le_trans (Nat.add_le_add_left hnpM' 8) (by decide))
      (h2m.symm ▸ Nat.le_trans (Nat.mul_le_mul_left 2 hmM') (by decide))).trans (by rw [h2m]; rfl)
  have hdcset : ((8 : BitVec 64) + npBV + (2 : BitVec 64) * mBV + mBV).toNat =
      ruqCertHdrWords + npBV.toNat + 3 * mBV.toNat :=
    (hAddS hdk (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hnpM' 8)
      (Nat.mul_le_mul_left 2 hmM')) (by decide)) hm64).trans
      (by rw [Nat.add_assoc, ← Nat.succ_mul 2])
  have hehi : ((8 : BitVec 64) + mBV).toNat = ruqOutHdrWords + mBV.toNat :=
    hAddS (na := 8) rfl (by decide) hm64
  have hwlo : ((8 : BitVec 64) + mBV + mBV).toNat = ruqOutHdrWords + 2 * mBV.toNat :=
    (hAddS hehi (Nat.le_trans (Nat.add_le_add_left hmM' 8) (by decide)) hm64).trans
      (add_mul2 _ _).symm
  have hwhi : ((8 : BitVec 64) + mBV + mBV + mBV).toNat = ruqOutHdrWords + 3 * mBV.toNat :=
    (hAddS hwlo (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmM') 8) (by decide))
      hm64).trans (by rw [add_mul2, add_mul3])
  have hplo : ((8 : BitVec 64) + mBV + mBV + mBV + mBV).toNat = ruqOutHdrWords + 4 * mBV.toNat :=
    (hAddS hwhi (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hmM') 8) (by decide))
      hm64).trans (by rw [add_mul3, add_mul4])
  have hphi : ((8 : BitVec 64) + mBV + mBV + mBV + mBV + ncBV).toNat =
      ruqOutHdrWords + 4 * mBV.toNat + ncBV.toNat :=
    hAddS hplo (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hmM') 8) (by decide)) hncM'
  have hscr : ((8 : BitVec 64) + mBV + mBV + mBV + mBV + ncBV + ncBV).toNat =
      ruqOutHdrWords + 4 * mBV.toNat + 2 * ncBV.toNat :=
    (hAddS hphi (Nat.le_trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hmM') 8) hncM') (by decide)) hncM').trans
      (add_mul2 _ _).symm
  let scrOffBV : BitVec 64 := 8 + mBV + mBV + mBV + mBV + ncBV + ncBV
  have hscrFit : scrOffBV.toNat + 4 ≤ wws.length := by
    dsimp only [scrOffBV]; rw [hscr, hmEq, hncEq]; exact hwFit0
  have hScrBig : scrOffBV.toNat + 4 < 2 ^ 60 := by
    dsimp only [scrOffBV]; rw [hscr]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hmM') _)
        (Nat.mul_le_mul_left 2 hncM')) 4) (by decide)
  have hSplit := bp_array64_split_scr4 workPtr scrOffBV wws hscrFit hScrBig
  have hMemSplit : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr (wws.take scrOffBV.toNat) ⋆
      cell64 (workPtr + scrOffBV * 8#64) (wws.getD scrOffBV.toNat 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 1#64) * 8#64) (wws.getD (scrOffBV.toNat + 1) 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 2#64) * 8#64) (wws.getD (scrOffBV.toNat + 2) 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 3#64) * 8#64) (wws.getD (scrOffBV.toNat + 3) 0#64) ⋆
      array64 (workPtr + (scrOffBV + 4#64) * 8#64) (wws.drop (scrOffBV.toNat + 4)) ⋆ R) mem := by
    rw [hSplit] at hMem; exact fperm% hMem
  clear hMem
  let wM0 := wws.take scrOffBV.toNat; let wTail := wws.drop (scrOffBV.toNat + 4)
  let s0 := wws.getD scrOffBV.toNat 0#64; let s1 := wws.getD (scrOffBV.toNat + 1) 0#64
  let s2 := wws.getD (scrOffBV.toNat + 2) 0#64; let s3 := wws.getD (scrOffBV.toNat + 3) 0#64
  have hwML0 : wM0.length = scrOffBV.toNat :=
    List.length_take.trans (Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ 4) hscrFit))
  have hwTL : wTail.length = wws.length - (scrOffBV.toNat + 4) := by simp [wTail]
  have hwM0Get : ∀ idx < scrOffBV.toNat, wM0.getD idx 0#64 = wws.getD idx 0#64 := fun idx hidx => by
    dsimp only [wM0]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hidx]
  let ctx : BpCtx pws cws wws.length :=
    ⟨nRawBV, ncBV, npBV, kcBV, flagsBV, nEffBV, gammaBV, unseenBV, kMinBV, mBV,
      8 + npBV + 2 * mBV, 8 + npBV + 2 * mBV + mBV, 8 + mBV, 8 + mBV + mBV,
      8 + mBV + mBV + mBV, 8 + mBV + mBV + mBV + mBV, 8 + mBV + mBV + mBV + mBV + ncBV,
      scrOffBV, bp_getElem_eq_getD_eq pws _ rfl, hncEq, hnpEq,
      bp_getElem_eq_getD_eq pws _ rfl, bp_getElem_eq_getD_eq pws _ rfl,
      bp_getElem_eq_getD_eq pws _ rfl, bp_getElem_eq_getD_eq pws _ rfl,
      bp_getElem_eq_getD_eq pws _ rfl, bp_getElem_eq_getD_eq pws _ rfl, hmEq,
      hdk, hdcset, hehi, hwlo, hwhi, hplo, hphi, hscr, hPoolHdr, hCertHdr, hDedup, hscrFit⟩
  have hWloLeScr : ctx.wloOff.toNat ≤ ctx.scrOff.toNat :=
    Nat.le_trans (Nat.le_of_lt (ctx_wlo_lt_whi ctx))
      (Nat.le_trans (ctx_whi_plo_eq ctx ▸ Nat.le_add_right _ _) (ctx_plo_le_scr ctx))
  have hmC : ctx.mBV.toNat = (cws.getD 2 0#64).toNat := congrArg BitVec.toNat ctx.hmEq
  have hEb0 : EbicValid pws cws wM0 := ebicValid_of_prefix_eq hEbic
    (hwM0Get 4 (Nat.lt_of_lt_of_le (ctx_lt_wlo_of_lt8 ctx (by decide)) hWloLeScr))
    (fun k hk => hwM0Get _ (Nat.lt_of_lt_of_le (ctx_elo_lt_wlo ctx (hmC.symm ▸ hk)) hWloLeScr))
    (fun k hk => hwM0Get _ (Nat.lt_of_lt_of_le
      (by rw [← hmC, ← ctx.hehi]; exact ctx_ehi_lt_wlo ctx (hmC.symm ▸ hk)) hWloLeScr))
    hCertHdr.2.2.2.2.2.1
  have hFail : ∀ (wN : List (BitVec 64)) (m' : Mem 64), wN.length = scrOffBV.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wN ⋆
        cell64 (workPtr + scrOffBV * 8#64) s0 ⋆
        cell64 (workPtr + (scrOffBV + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (scrOffBV + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (scrOffBV + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (scrOffBV + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m' :=
    fun wN m' hwl hm' => by
      have hj := bp_array64_join_scr4 workPtr scrOffBV wN wTail s0 s1 s2 s3 hwl hScrBig
      exact hPost false (wN ++ [s0, s1, s2, s3] ++ wTail) m'
        (by simp only [List.length_append, List.length_cons, List.length_nil, hwl]
            exact scr4_len_eq hscrFit hwTL)
        (by rw [← hj]; exact fperm% hm') (fun h => Bool.noConfusion h)
  have hw4 : 4 < wM0.length :=
    hwML0 ▸ Nat.lt_of_lt_of_le (ctx_lt_wlo_of_lt8 ctx (by decide)) hWloLeScr
  dsimp only [Func.wp, ruq_check_boltzmann_pips_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      have heRefEq : wM0[4]'hw4 = wM0.getD 4 0#64 := bp_getElem_eq_getD_eq wM0 hw4 rfl
      have heRefF : f64IsFinite (wM0[4]'hw4) = true := by rw [heRefEq]; exact hEb0.1
      exact bp_pass1_loop_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi
        ctx hwML0 hwTL hMemSplit heRefEq heRefF hEb0 hFail hPost

#assert_std3 ruq_check_boltzmann_pips_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPips
