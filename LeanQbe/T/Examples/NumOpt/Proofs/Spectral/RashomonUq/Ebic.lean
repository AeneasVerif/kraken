/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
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
# `NumOpt.Proofs.Spectral.RashomonUq.Ebic`: FrameCalc V2 WP Proof for `ruq_check_ebic`

Verifies `ruq_check_ebic(pool_buf, cert_buf, work)` against `ruqCheckEbicSpec` (`<= std3`,
`0` sorry, `0` maxHeartbeats) via `c0_subexpr!`-sliced loops (`ebicLoop1Sub`, `ebicLoop2Sub`)
and a one-shot 4-cell scratch split (`array64_split_scr4` / `array64_join_scr4`):
1. Prologue: `iv_ln_f64((f64)n_raw)`, `iv_ln_f64(n_eff)`, `[g2_lo, g2_hi]` enclosing `2 * gamma`.
2. Loop 1 (`m < m_dedup`): `iv_ln_f64(rm)`, inner `t < km` `LogBinomBracket` loop (zero `lgamma`),
   `EbicBracket` assembly, writes `ebic_lo[m], ebic_hi[m]`, updates running minimum `e_ref`.
3. Loop 2 (`m < m_dedup`): stores `e_ref` at `work[4]` and verifies `best_hi <= ebic_lo[m] + tol`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Ebic

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Scratch-4 Splitting, Offset, & `EbicBracket` Helpers -/

private structure EbicCtx (pws cws : List (BitVec 64)) (wLen : Nat) where
  nRawBV : BitVec 64
  ncBV : BitVec 64
  npBV : BitVec 64
  nEffBV : BitVec 64
  gammaBV : BitVec 64
  mBV : BitVec 64
  bestBV : BitVec 64
  tieTolBV : BitVec 64
  drssOff : BitVec 64
  dkOff : BitVec 64
  ehiOff : BitVec 64
  scrOff : BitVec 64
  hnRawEq : nRawBV = pws.getD 2 0#64
  hncEq : ncBV = pws.getD 4 0#64
  hnpEq : npBV = pws.getD 5 0#64
  hnEffEq : nEffBV = pws.getD 8 0#64
  hgamEq : gammaBV = pws.getD 9 0#64
  hmEq : mBV = cws.getD 2 0#64
  hbestEq : bestBV = cws.getD 3 0#64
  htolEq : tieTolBV = cws.getD 4 0#64
  hdrss : drssOff.toNat = ruqCertHdrWords + npBV.toNat + mBV.toNat
  hdk : dkOff.toNat = ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat
  hehi : ehiOff.toNat = ruqOutHdrWords + mBV.toNat
  hscr : scrOff.toNat = ruqOutHdrWords + 4 * mBV.toNat + 2 * ncBV.toNat
  hcLenLo : ruqCertHdrWords + npBV.toNat + 3 * mBV.toNat ≤ cws.length
  hwFit : scrOff.toNat + 4 ≤ wLen
  hnRaw1 : 1 ≤ nRawBV.toNat
  hnRawM : nRawBV.toNat ≤ ruqMaxNRaw
  hnc1 : 1 ≤ ncBV.toNat
  hncM : ncBV.toNat ≤ ruqMaxComps
  hnp1 : 1 ≤ npBV.toNat
  hnpM : npBV.toNat ≤ ruqMaxPool
  hm1 : 1 ≤ mBV.toNat
  hmNP : mBV.toNat ≤ npBV.toNat
  hbestLt : bestBV.toNat < mBV.toNat
  hnEffF : f64IsFinite nEffBV = true
  hnEff2 : (2 : Rat) ≤ f64ValRat nEffBV
  hgamF : f64IsFinite gammaBV = true
  hgam0 : (0 : Rat) ≤ f64ValRat gammaBV
  htolF : f64IsFinite tieTolBV = true
  htol0 : (0 : Rat) ≤ f64ValRat tieTolBV
  hDedup : ∀ m < mBV.toNat,
    f64IsFinite (cws.getD (drssOff.toNat + m) 0#64) = true ∧
    (0 : Rat) < f64ValRat (cws.getD (drssOff.toNat + m) 0#64) ∧
    (cws.getD (dkOff.toNat + m) 0#64).toNat ≤ ncBV.toNat ∧
    (cws.getD (dkOff.toNat + m) 0#64).toNat ≤ ruqMaxK

private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne

private theorem bv_mul8_ofNat (a : BitVec 64) : BitVec.ofNat 64 (8 * a.toNat) = a * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem bv_addr_step8 (p a : BitVec 64) : p + a * 8#64 + 8 = p + (a + 1#64) * 8#64 := by
  rw [BitVec.add_assoc, BitVec.add_mul, BitVec.one_mul]; rfl

private theorem list_drop_cons_getD {xs : List (BitVec 64)} {k : Nat} (hk : k < xs.length) :
    xs.drop k = xs.getD k 0#64 :: xs.drop (k + 1) := by
  rw [Index64.list_getD_eq_getElem xs 0#64 hk, List.drop_eq_getElem_cons hk]

private theorem array64_join_scr4 (p scrOffBV : BitVec 64)
    (wMain wTail : List (BitVec 64)) (s0 s1 s2 s3 : BitVec 64)
    (hml : wMain.length = scrOffBV.toNat) :
    (array64 p wMain ⋆
     cell64 (p + scrOffBV * 8#64) s0 ⋆
     cell64 (p + (scrOffBV + 1#64) * 8#64) s1 ⋆
     cell64 (p + (scrOffBV + 2#64) * 8#64) s2 ⋆
     cell64 (p + (scrOffBV + 3#64) * 8#64) s3 ⋆
     array64 (p + (scrOffBV + 4#64) * 8#64) wTail) =
    array64 p (wMain ++ [s0, s1, s2, s3] ++ wTail) := by
  rw [List.append_assoc, array64_append, hml, bv_mul8_ofNat]
  simp only [List.cons_append, List.nil_append, array64_cons]
  have h1 := bv_addr_step8 p scrOffBV
  have h2 : p + (scrOffBV + 1#64) * 8#64 + 8 = p + (scrOffBV + 2#64) * 8#64 := by
    rw [bv_addr_step8, BitVec.add_assoc]; rfl
  have h3 : p + (scrOffBV + 2#64) * 8#64 + 8 = p + (scrOffBV + 3#64) * 8#64 := by
    rw [bv_addr_step8, BitVec.add_assoc]; rfl
  have h4 : p + (scrOffBV + 3#64) * 8#64 + 8 = p + (scrOffBV + 4#64) * 8#64 := by
    rw [bv_addr_step8, BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4]; fperm

private theorem array64_split_scr4 (p scrOffBV : BitVec 64) (wws : List (BitVec 64))
    (hscr : scrOffBV.toNat + 4 ≤ wws.length) :
    array64 p wws =
      (array64 p (wws.take scrOffBV.toNat) ⋆
       cell64 (p + scrOffBV * 8#64) (wws.getD scrOffBV.toNat 0#64) ⋆
       cell64 (p + (scrOffBV + 1#64) * 8#64) (wws.getD (scrOffBV.toNat + 1) 0#64) ⋆
       cell64 (p + (scrOffBV + 2#64) * 8#64) (wws.getD (scrOffBV.toNat + 2) 0#64) ⋆
       cell64 (p + (scrOffBV + 3#64) * 8#64) (wws.getD (scrOffBV.toNat + 3) 0#64) ⋆
       array64 (p + (scrOffBV + 4#64) * 8#64) (wws.drop (scrOffBV.toNat + 4))) := by
  have hk0 : scrOffBV.toNat < wws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hscr
  have hk1 : scrOffBV.toNat + 1 < wws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hscr
  have hk2 : scrOffBV.toNat + 2 < wws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hscr
  have hk3 : scrOffBV.toNat + 3 < wws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hscr
  have hml : (wws.take scrOffBV.toNat).length = scrOffBV.toNat :=
    List.length_take_of_le (Nat.le_of_lt hk0)
  rw [array64_join_scr4 p scrOffBV _ _ _ _ _ _ hml]
  congr 1
  rw [List.append_assoc]
  conv => lhs; rw [← List.take_append_drop scrOffBV.toNat wws]
  congr 1
  rw [list_drop_cons_getD hk0, list_drop_cons_getD hk1, list_drop_cons_getD hk2,
    list_drop_cons_getD hk3]
  rfl

private theorem EbicCtx.m_le_pool {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) : ctx.mBV.toNat ≤ ruqMaxPool :=
  Nat.le_trans ctx.hmNP ctx.hnpM

private theorem EbicCtx.four_lt_scr {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) : 4 < ctx.scrOff.toNat := by
  rw [ctx.hscr]
  exact Nat.lt_of_lt_of_le (by decide : 4 < ruqOutHdrWords)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem EbicCtx.elo_lt_scr {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) {k : Nat} (hk : k < ctx.mBV.toNat) :
    ruqOutHdrWords + k < ctx.scrOff.toNat := by
  rw [ctx.hscr]
  have h1 : k < 4 * ctx.mBV.toNat :=
    Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (Nat.le_add_right _ _)

private theorem EbicCtx.ehi_lt_scr {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) {k : Nat} (hk : k < ctx.mBV.toNat) :
    ctx.ehiOff.toNat + k < ctx.scrOff.toNat := by
  rw [ctx.hehi, ctx.hscr, Nat.add_assoc]
  have h1 : ctx.mBV.toNat + k < 4 * ctx.mBV.toNat := by
    have h2 : ctx.mBV.toNat + ctx.mBV.toNat ≤ 4 * ctx.mBV.toNat := by
      rw [← Nat.two_mul]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h2
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (Nat.le_add_right _ _)

private theorem EbicCtx.drss_lt {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) {k : Nat} (hk : k < ctx.mBV.toNat) :
    ctx.drssOff.toNat + k < cws.length := by
  rw [ctx.hdrss, Nat.add_assoc]
  have h1 : ctx.mBV.toNat + k < 3 * ctx.mBV.toNat := by
    have h2 : ctx.mBV.toNat + ctx.mBV.toNat ≤ 3 * ctx.mBV.toNat := by
      rw [← Nat.two_mul]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h2
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) ctx.hcLenLo

private theorem EbicCtx.dk_lt {pws cws : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) {k : Nat} (hk : k < ctx.mBV.toNat) :
    ctx.dkOff.toNat + k < cws.length := by
  rw [ctx.hdk, Nat.add_assoc, Nat.add_assoc]
  have h1 : ctx.mBV.toNat + (ctx.mBV.toNat + k) < 3 * ctx.mBV.toNat := by
    rw [show 3 * ctx.mBV.toNat = ctx.mBV.toNat + (ctx.mBV.toNat + ctx.mBV.toNat) by
      rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc]]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left hk _) _
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) ctx.hcLenLo

private theorem EbicCtx.len_join4 {pws cws wM wTail : List (BitVec 64)} {wLen : Nat}
    (ctx : EbicCtx pws cws wLen) (a0 a1 a2 a3 : BitVec 64)
    (hM : wM.length = ctx.scrOff.toNat) (hT : wTail.length = wLen - (ctx.scrOff.toNat + 4)) :
    (wM ++ [a0, a1, a2, a3] ++ wTail).length = wLen := by
  rw [List.length_append, List.length_append, hM, hT]
  exact Nat.add_sub_of_le ctx.hwFit

private theorem bv_add1_lt_pool {m : BitVec 64} {M : Nat} (hm : m.toNat < M) (hM : M ≤ ruqMaxPool) :
    (m + (1 : BitVec 64)).toNat = m.toNat + 1 :=
  Index64.bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hm hM) (by decide))

private theorem bv_add1_lt_k {t : BitVec 64} {K : Nat} (ht : t.toNat < K) (hK : K ≤ ruqMaxK) :
    (t + (1 : BitVec 64)).toNat = t.toNat + 1 :=
  Index64.bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans ht hK) (by decide))

private theorem logBinom_step_update {nComps t : Nat} {loSeq hiSeq : Nat → Rat}
    {aLo aHi bLo bHi lbLo lbHi subLo subHi lbLo' lbHi' : BitVec 64}
    (htLt : t < nComps)
    (haBr : LnBracket ((nComps - t : Nat) : Rat) (f64ValRat aLo) (f64ValRat aHi))
    (hbBr : LnBracket ((t + 1 : Nat) : Rat) (f64ValRat bLo) (f64ValRat bHi))
    (hlo0 : loSeq 0 = 0) (hhi0 : hiSeq 0 = 0)
    (hprev : ∀ u < t, ∃ (al ah bl bh : Rat),
      LnBracket ((nComps - u : Nat) : Rat) al ah ∧ LnBracket ((u + 1 : Nat) : Rat) bl bh ∧
      0 ≤ loSeq (u + 1) ∧ (loSeq (u + 1) = 0 ∨ loSeq (u + 1) ≤ loSeq u + (al - bh)) ∧
      hiSeq u + (ah - bl) ≤ hiSeq (u + 1))
    (hloI : f64IsFinite lbLo = true → f64ValRat lbLo ≤ loSeq t)
    (hhiI : f64IsFinite lbHi = true → hiSeq t ≤ f64ValRat lbHi)
    (hsubLo : f64IsFinite subLo = true → f64ValRat subLo ≤ f64ValRat aLo - f64ValRat bHi)
    (hsubHi : f64IsFinite subHi = true → f64ValRat aHi - f64ValRat bLo ≤ f64ValRat subHi)
    (haddLo : f64IsFinite lbLo' = true →
      f64IsFinite lbLo = true ∧ f64IsFinite subLo = true ∧
      f64ValRat lbLo' ≤ f64ValRat lbLo + f64ValRat subLo)
    (haddHi : f64IsFinite lbHi' = true →
      f64IsFinite lbHi = true ∧ f64IsFinite subHi = true ∧
      f64ValRat lbHi + f64ValRat subHi ≤ f64ValRat lbHi') :
    ∃ (loSeq' hiSeq' : Nat → Rat),
      loSeq' 0 = 0 ∧ hiSeq' 0 = 0 ∧
      (∀ u < t + 1, ∃ (al ah bl bh : Rat),
        LnBracket ((nComps - u : Nat) : Rat) al ah ∧ LnBracket ((u + 1 : Nat) : Rat) bl bh ∧
        0 ≤ loSeq' (u + 1) ∧ (loSeq' (u + 1) = 0 ∨ loSeq' (u + 1) ≤ loSeq' u + (al - bh)) ∧
        hiSeq' u + (ah - bl) ≤ hiSeq' (u + 1)) ∧
      (f64IsFinite lbLo' = true → f64ValRat lbLo' ≤ loSeq' (t + 1)) ∧
      (f64IsFinite lbHi' = true → hiSeq' (t + 1) ≤ f64ValRat lbHi') := by
  let nextLo : Rat := if 0 ≤ loSeq t + (f64ValRat aLo - f64ValRat bHi) then
    loSeq t + (f64ValRat aLo - f64ValRat bHi) else 0
  let loSeq' : Nat → Rat := fun u => if u = t + 1 then nextLo else loSeq u
  let hiSeq' : Nat → Rat := fun u =>
    if u = t + 1 then hiSeq t + (f64ValRat aHi - f64ValRat bLo) else hiSeq u
  refine ⟨loSeq', hiSeq', ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [loSeq']; simp [hlo0]
  · dsimp only [hiSeq']; simp [hhi0]
  · intro u hu
    by_cases hut : u = t
    · subst hut
      refine ⟨f64ValRat aLo, f64ValRat aHi, f64ValRat bLo, f64ValRat bHi, haBr, hbBr, ?_, ?_, ?_⟩
      · dsimp only [loSeq', nextLo]; simp only [↓reduceIte]
        by_cases hnn : 0 ≤ loSeq u + (f64ValRat aLo - f64ValRat bHi) <;>
          simp only [hnn, ↓reduceIte] <;> grind
      · dsimp only [loSeq', nextLo]; simp only [↓reduceIte, Nat.ne_of_lt (Nat.lt_succ_self u)]
        by_cases hnn : 0 ≤ loSeq u + (f64ValRat aLo - f64ValRat bHi)
        · simp only [hnn, ↓reduceIte]; exact Or.inr Rat.le_refl
        · simp only [hnn, ↓reduceIte]; exact Or.inl trivial
      · dsimp only [hiSeq']; simp only [↓reduceIte, Nat.ne_of_lt (Nat.lt_succ_self u)]
        exact Rat.le_refl
    · have huLt : u < t := lt_of_lt_succ_ne hu hut
      have hu1Ne : u + 1 ≠ t + 1 := fun h => hut (Nat.succ.inj h)
      have huNe : u ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt huLt)
      obtain ⟨al, ah, bl, bh, h1, h2, h3, h4, h5⟩ := hprev u huLt
      refine ⟨al, ah, bl, bh, h1, h2, ?_, ?_, ?_⟩
      · dsimp only [loSeq']; simp only [hu1Ne, ↓reduceIte]; exact h3
      · dsimp only [loSeq']; simp only [hu1Ne, huNe, ↓reduceIte]; exact h4
      · dsimp only [hiSeq']; simp only [hu1Ne, huNe, ↓reduceIte]; exact h5
  · intro hf
    obtain ⟨hlF, hsF, hadd⟩ := haddLo hf
    have h1 := hloI hlF; have h2 := hsubLo hsF
    dsimp only [loSeq', nextLo]; simp only [↓reduceIte]
    by_cases hnn : 0 ≤ loSeq t + (f64ValRat aLo - f64ValRat bHi) <;>
      simp only [hnn, ↓reduceIte] <;> grind
  · intro hf
    obtain ⟨hhF, hsF, hadd⟩ := haddHi hf
    have h1 := hhiI hhF; have h2 := hsubHi hsF
    dsimp only [hiSeq']; simp only [↓reduceIte]; grind

private theorem loSeq_nonneg {nComps : Nat} {loSeq hiSeq : Nat → Rat} :
    ∀ k : Nat, loSeq 0 = 0 →
      (∀ u < k, ∃ (al ah bl bh : Rat),
        LnBracket ((nComps - u : Nat) : Rat) al ah ∧ LnBracket ((u + 1 : Nat) : Rat) bl bh ∧
        0 ≤ loSeq (u + 1) ∧ (loSeq (u + 1) = 0 ∨ loSeq (u + 1) ≤ loSeq u + (al - bh)) ∧
        hiSeq u + (ah - bl) ≤ hiSeq (u + 1)) →
      0 ≤ loSeq k
  | 0, h0, _ => by rw [h0]; exact Rat.le_refl
  | k + 1, _, h => by
      obtain ⟨_, _, _, _, _, _, hnn, _, _⟩ := h k (Nat.lt_succ_self k); exact hnn

private theorem assemble_ebicBracket
    {nRaw nComps km : Nat} {nEff gamma rm lnNrLo lnNrHi lnNeLo lnNeHi lnRLo lnRHi
      g2Lo g2Hi lbLo lbHi fitLo fitHi penLo penHi gtLo gtHi el0 eh0 el eh : BitVec 64}
    {loSeq hiSeq : Nat → Rat}
    (hnRaw1 : 1 ≤ nRaw) (hnEff2 : 2 ≤ f64ValRat nEff) (hgam0 : 0 ≤ f64ValRat gamma)
    (hrmPos : 0 < f64ValRat rm) (hkmLe : km ≤ nComps)
    (hlnNr : LnBracket (nRaw : Rat) (f64ValRat lnNrLo) (f64ValRat lnNrHi))
    (hlnNe : LnBracket (f64ValRat nEff) (f64ValRat lnNeLo) (f64ValRat lnNeHi))
    (hlnR : LnBracket (f64ValRat rm) (f64ValRat lnRLo) (f64ValRat lnRHi))
    (hlo0 : loSeq 0 = 0) (hhi0 : hiSeq 0 = 0)
    (hlbSteps : ∀ u < km, ∃ (al ah bl bh : Rat),
      LnBracket ((nComps - u : Nat) : Rat) al ah ∧ LnBracket ((u + 1 : Nat) : Rat) bl bh ∧
      0 ≤ loSeq (u + 1) ∧ (loSeq (u + 1) = 0 ∨ loSeq (u + 1) ≤ loSeq u + (al - bh)) ∧
      hiSeq u + (ah - bl) ≤ hiSeq (u + 1))
    (hlbLo : f64IsFinite lbLo = true → 0 ≤ f64ValRat lbLo ∧ f64ValRat lbLo ≤ loSeq km)
    (hlbHi : f64IsFinite lbHi = true → hiSeq km ≤ f64ValRat lbHi)
    (hg2Lo : f64IsFinite g2Lo = true → 0 ≤ f64ValRat g2Lo ∧ f64ValRat g2Lo ≤ 2 * f64ValRat gamma)
    (hg2Hi : f64IsFinite g2Hi = true → 2 * f64ValRat gamma ≤ f64ValRat g2Hi)
    (hfitLo : f64IsFinite fitLo = true →
      f64ValRat fitLo ≤ f64ValRat nEff * (f64ValRat lnRLo - f64ValRat lnNrHi))
    (hfitHi : f64IsFinite fitHi = true →
      f64ValRat nEff * (f64ValRat lnRHi - f64ValRat lnNrLo) ≤ f64ValRat fitHi)
    (hpenLo : f64IsFinite penLo = true → f64ValRat penLo ≤ (km : Rat) * f64ValRat lnNeLo)
    (hpenHi : f64IsFinite penHi = true → (km : Rat) * f64ValRat lnNeHi ≤ f64ValRat penHi)
    (hgtLo : f64IsFinite gtLo = true →
      f64IsFinite g2Lo = true ∧ f64IsFinite lbLo = true ∧
      f64ValRat gtLo ≤ f64ValRat g2Lo * f64ValRat lbLo)
    (hgtHi : f64IsFinite gtHi = true →
      f64IsFinite g2Hi = true ∧ f64IsFinite lbHi = true ∧
      f64ValRat g2Hi * f64ValRat lbHi ≤ f64ValRat gtHi)
    (hel0 : f64IsFinite el0 = true →
      f64IsFinite fitLo = true ∧ f64IsFinite penLo = true ∧
      f64ValRat el0 ≤ f64ValRat fitLo + f64ValRat penLo)
    (heh0 : f64IsFinite eh0 = true →
      f64IsFinite fitHi = true ∧ f64IsFinite penHi = true ∧
      f64ValRat fitHi + f64ValRat penHi ≤ f64ValRat eh0)
    (hel : f64IsFinite el = true →
      f64IsFinite el0 = true ∧ f64IsFinite gtLo = true ∧
      f64ValRat el ≤ f64ValRat el0 + f64ValRat gtLo)
    (heh : f64IsFinite eh = true →
      f64IsFinite eh0 = true ∧ f64IsFinite gtHi = true ∧
      f64ValRat eh0 + f64ValRat gtHi ≤ f64ValRat eh)
    (helF : f64IsFinite el = true) (hehF : f64IsFinite eh = true) :
    EbicBracket nRaw (f64ValRat nEff) nComps (f64ValRat gamma) (f64ValRat rm) km
      (f64ValRat el) (f64ValRat eh) := by
  obtain ⟨hel0F, hgtLoF, helAdd⟩ := hel helF
  obtain ⟨heh0F, hgtHiF, hehAdd⟩ := heh hehF
  obtain ⟨hfitLoF, hpenLoF, hel0Add⟩ := hel0 hel0F
  obtain ⟨hfitHiF, hpenHiF, heh0Add⟩ := heh0 heh0F
  obtain ⟨hg2LoF, hlbLoF, hgtLoMul⟩ := hgtLo hgtLoF
  obtain ⟨hg2HiF, hlbHiF, hgtHiMul⟩ := hgtHi hgtHiF
  obtain ⟨hlbLoNN, hlbLoLe⟩ := hlbLo hlbLoF
  have hlbHiGe := hlbHi hlbHiF
  obtain ⟨hg2LoNN, hg2LoLe⟩ := hg2Lo hg2LoF
  have hg2HiGe := hg2Hi hg2HiF
  have hfitLoLe := hfitLo hfitLoF
  have hfitHiGe := hfitHi hfitHiF
  have hpenLoLe := hpenLo hpenLoF
  have hpenHiGe := hpenHi hpenHiF
  have hLB : LogBinomBracket nComps km (f64ValRat lbLo) (f64ValRat lbHi) :=
    ⟨hkmLe, hlbLoNN, loSeq, hiSeq, hlo0, hhi0, hlbSteps, hlbLoLe, hlbHiGe⟩
  refine ⟨hnRaw1, hnEff2, hgam0, hrmPos, hkmLe,
    f64ValRat lnNrLo, f64ValRat lnNrHi, f64ValRat lnNeLo, f64ValRat lnNeHi,
    f64ValRat lnRLo, f64ValRat lnRHi, f64ValRat lbLo, f64ValRat lbHi,
    f64ValRat g2Lo, f64ValRat g2Hi, hlnNr, hlnNe, hlnR, hLB, hg2LoNN, hg2LoLe, hg2HiGe,
    by grind, by grind⟩

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for `ruq_check_ebic` -/

private c0_subexpr! ebicLoop1Sub from ruq_check_ebic_body at [to_loop 1]

private c0_subexpr! ebicLoop1PostSub from ebicLoop1Sub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_call "iv_ln_f64", callSkip 1, to_jnz 1, jnzT,
   to_loop 1, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! ebicLoop2Sub from ebicLoop1Sub at [to_group 1, body 0, to_jnz 1, jnzF]

/-! ## 3. Phase 2: Store `e_ref` & Winner Optimality Verification (`ebicLoop2Sub`) -/

private theorem ebic_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    {poolPtr certPtr workPtr eRef s0 s1 s2 s3 : BitVec 64}
    {pws cws wMain wTail : List (BitVec 64)} {wLen : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : EbicCtx pws cws wLen)
    (hwML : wMain.length = ctx.scrOff.toNat)
    (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr wMain ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (heRefF : f64IsFinite eRef = true)
    (hLoop1 : ∀ m < ctx.mBV.toNat,
      let el := wMain.getD (ruqOutHdrWords + m) 0#64
      let eh := wMain.getD (ctx.ehiOff.toNat + m) 0#64
      f64IsFinite el = true ∧ f64IsFinite eh = true ∧
      f64ValRat eRef ≤ f64ValRat el ∧ f64ValRat el ≤ f64ValRat eh ∧
      EbicBracket ctx.nRawBV.toNat (f64ValRat ctx.nEffBV) ctx.ncBV.toNat (f64ValRat ctx.gammaBV)
        (f64ValRat (cws.getD (ctx.drssOff.toNat + m) 0#64))
        (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat (f64ValRat el) (f64ValRat eh))
    (hPost : ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
      wws'.length = wLen →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (ok = true → EbicValid pws cws wws') → Q (ok, ()) m') :
    wp Γ Q X (ebicLoop2Sub workPtr ctx.mBV ctx.bestBV ctx.tieTolBV ctx.ehiOff eRef) mem := by
  have hscr := ctx.hscr; have hehi := ctx.hehi
  have hbestLt := ctx.hbestLt
  have hw4 : 4 < wMain.length := hwML.symm ▸ ctx.four_lt_scr
  have hRejoin : ∀ (wM : List (BitVec 64)) (a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      wM.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      (wM ++ [a0, a1, a2, a3] ++ wTail).length = wLen ∧
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
        array64 workPtr (wM ++ [a0, a1, a2, a3] ++ wTail) ⋆ R) m' :=
    fun wM a0 a1 a2 a3 m' hwl hm' =>
    ⟨ctx.len_join4 a0 a1 a2 a3 hwl hwTL,
      by rw [← array64_join_scr4 workPtr ctx.scrOff wM wTail a0 a1 a2 a3 hwl]; exact fperm% hm'⟩
  unfold ebicLoop2Sub
  let wM1 := wMain.set 4 eRef
  have hwM1L : wM1.length = ctx.scrOff.toNat := by simp [wM1, hwML]
  have hwM1Get : ∀ i : Nat, i ≠ 4 → wM1.getD i 0#64 = wMain.getD i 0#64 :=
    fun i hne => Index64.list_getD_set_ne wMain eRef 0#64 hne.symm
  have hwM1_4 : wM1.getD 4 0#64 = eRef := Index64.list_getD_set_self wMain 4 eRef 0#64 hw4
  have hbestLt1 : ctx.bestBV.toNat + ctx.ehiOff.toNat < wM1.length := by
    rw [hwM1L, Nat.add_comm]; exact ctx.ehi_lt_scr hbestLt
  let bestHi := wM1[ctx.bestBV.toNat + ctx.ehiOff.toNat]'hbestLt1
  have hbestHiD : bestHi = wM1.getD (ctx.ehiOff.toNat + ctx.bestBV.toNat) 0#64 :=
    Index64.list_getElem_eq_getD wM1 0#64 hbestLt1 (Nat.add_comm _ _)
  have hne4_elo : ∀ k : Nat, ruqOutHdrWords + k ≠ 4 := fun k =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < ruqOutHdrWords) (Nat.le_add_right _ k))
  have hne4_ehi : ∀ k : Nat, ctx.ehiOff.toNat + k ≠ 4 := fun k => by
    rw [hehi, Nat.add_assoc]; exact hne4_elo _
  have hbestHiF : f64IsFinite bestHi = true := by
    rw [hbestHiD, hwM1Get _ (hne4_ehi _)]
    exact (hLoop1 ctx.bestBV.toNat hbestLt).2.1
  have hFail : ∀ m',
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM1 ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      Q (false, ()) m' := fun m' hm' => by
    obtain ⟨hl, hm''⟩ := hRejoin wM1 s0 s1 s2 s3 m' hwM1L hm'
    exact hPost false _ m' hl hm'' (fun h => nomatch h)
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
    (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM1 ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m') ?_ ?_
  · intro JsWr hJsWr
    sym => fsteps; tactic => exact hJsWr () _ (by dsimp only [wM1]; framecalc)
  rintro ⟨⟩ m1 hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (m, ()) => m.toNat ≤ ctx.mBV.toNat ∧
          ∀ k < m.toNat, k ≠ ctx.bestBV.toNat →
            f64ValRat bestHi ≤
              f64ValRat (wM1.getD (ruqOutHdrWords + k) 0#64) + f64ValRat ctx.tieTolBV)
        (fun (m, ()) => ctx.mBV.toNat - m.toNat)
        (fun J hJ => ?_) (fun J (m, ()) hinv ih => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h _ => by simp at h⟩
      · rcases hinv with ⟨hmLe, hWinSoFar⟩
        by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
        · have hmEqN : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
          sym =>
            fsteps
            tactic =>
              obtain ⟨hl, hm''⟩ := hRejoin wM1 s0 s1 s2 s3 m1 hwM1L (fperm% hm1)
              refine hPost true _ _ hl hm'' fun _ => ?_
              unfold EbicValid
              rw [← ctx.hnRawEq, ← ctx.hncEq, ← ctx.hnpEq, ← ctx.hnEffEq, ← ctx.hgamEq,
                ← ctx.hmEq, ← ctx.hbestEq, ← ctx.htolEq]
              dsimp only
              rw [← ctx.hdk, ← ctx.hdrss, ← ctx.hehi]
              have hget : ∀ idx < ctx.scrOff.toNat,
                  (wM1 ++ [s0, s1, s2, s3] ++ wTail).getD idx 0#64 = wM1.getD idx 0#64 :=
                fun idx hidx => by
                  rw [List.append_assoc]
                  exact Index64.list_getD_append_left wM1 _ 0#64 (hwM1L.symm ▸ hidx)
              refine ⟨by rw [hget 4 ctx.four_lt_scr, hwM1_4]; exact heRefF, fun k hk => ?_⟩
              have h1 := hLoop1 k hk
              rw [hget 4 ctx.four_lt_scr, hwM1_4, hget _ (ctx.elo_lt_scr hk),
                hget _ (ctx.ehi_lt_scr hk), hget _ (ctx.ehi_lt_scr hbestLt),
                hwM1Get _ (hne4_elo k), hwM1Get _ (hne4_ehi k)]
              refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, fun hne => ?_⟩
              have hw := hWinSoFar k (hmEqN.symm ▸ hk) hne
              rw [hwM1Get _ (hne4_elo k)] at hw
              rwa [hbestHiD] at hw
        · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_le hmDone
          have helLt : m.toNat + 8 < wM1.length := by
            rw [hwM1L, Nat.add_comm]; exact ctx.elo_lt_scr hmLt
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
                m' = m1 ∧ (m.toNat ≠ ctx.bestBV.toNat →
                  f64ValRat bestHi ≤
                    f64ValRat (wM1.getD (ruqOutHdrWords + m.toNat) 0#64) + f64ValRat ctx.tieTolBV))
                ?_ ?_
              · intro JsW hJsW
                by_cases hEqB : m = ctx.bestBV
                · sym => fsteps; tactic =>
                    exact hJsW () m1 ⟨rfl, fun hne => absurd (congrArg BitVec.toNat hEqB) hne⟩
                · sym =>
                    fsteps_nogrp
                    fcall hAddLo; rename_i rhs hrhs; fsteps_nogrp
                    · tactic =>
                        have hrhsF : f64IsFinite rhs = true :=
                          (f64IsFinite_iff_expMask rhs).mpr (by assumption)
                        have hle : f64ValRat bestHi ≤ f64ValRat rhs :=
                          (fcmpLeaf_eq_rat_le hbestHiF hrhsF).mp (by assumption)
                        obtain ⟨_, _, hadd⟩ := hrhs hrhsF
                        rw [Index64.list_getElem_eq_getD wM1 0#64 helLt (Nat.add_comm _ _)] at hadd
                        exact hJsW () m1 ⟨rfl, fun _ => Rat.le_trans hle hadd⟩
                    · tactic => exact hFail _ (by fperm)
                    · tactic => exact hFail _ (by fperm)
              rintro ⟨⟩ m' ⟨hm', hWinM⟩; subst m'
              have hm1N := bv_add1_lt_pool hmLt ctx.m_le_pool
              sym =>
                fsteps
                · tactic => rw [hm1N]; exact sub_succ_lt hmLt
                · tactic =>
                    refine ⟨hm1N.symm ▸ hmLt, fun k hk hne => ?_⟩
                    rw [hm1N] at hk
                    by_cases hkm : k = m.toNat
                    · subst hkm; exact hWinM hne
                    · exact hWinSoFar k (lt_of_lt_succ_ne hk hkm) hne

/-! ## 4. Phase 1a & 1b: Post-Inner-Loop (`ebicLoop1PostSub`) & Outer Loop (`ebicLoop1Sub`) -/

private theorem ebic_loop1_post_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {poolPtr certPtr workPtr eRef m rm km lnNrLo lnNrHi lnNeLo lnNeHi lnRLo lnRHi
      g2Lo g2Hi fitLo fitHi penLo penHi lbLo lbHi b0 b1 b2 b3 : BitVec 64}
    {pws cws wM wTail : List (BitVec 64)} {wLen : Nat}
    {loSeq hiSeq : Nat → Rat} {R : Mem 64 → Prop} {mt : Mem 64} {J : Cont [f64, i64]}
    (ctx : EbicCtx pws cws wLen)
    (hwML1 : wM.length = ctx.scrOff.toNat)
    (hmLt : m.toNat < ctx.mBV.toNat)
    (hrmD : rm = cws.getD (ctx.drssOff.toNat + m.toNat) 0#64)
    (hkmD : km = cws.getD (ctx.dkOff.toNat + m.toNat) 0#64)
    (hkmLeNc : km.toNat ≤ ctx.ncBV.toNat) (hrmPos : 0 < f64ValRat rm)
    (hlnNr : LnBracket (ctx.nRawBV.toNat : Rat) (f64ValRat lnNrLo) (f64ValRat lnNrHi))
    (hlnNe : LnBracket (f64ValRat ctx.nEffBV) (f64ValRat lnNeLo) (f64ValRat lnNeHi))
    (hlnRBr : LnBracket (f64ValRat rm) (f64ValRat lnRLo) (f64ValRat lnRHi))
    (hlo0 : loSeq 0 = 0) (hhi0 : hiSeq 0 = 0)
    (hSteps : ∀ u < km.toNat, ∃ (al ah bl bh : Rat),
      LnBracket ((ctx.ncBV.toNat - u : Nat) : Rat) al ah ∧ LnBracket ((u + 1 : Nat) : Rat) bl bh ∧
      0 ≤ loSeq (u + 1) ∧ (loSeq (u + 1) = 0 ∨ loSeq (u + 1) ≤ loSeq u + (al - bh)) ∧
      hiSeq u + (ah - bl) ≤ hiSeq (u + 1))
    (hloI : f64IsFinite lbLo = true → f64ValRat lbLo ≤ loSeq km.toNat)
    (hhiI : f64IsFinite lbHi = true → hiSeq km.toNat ≤ f64ValRat lbHi)
    (hg2Lo : f64IsFinite g2Lo = true →
      0 ≤ f64ValRat g2Lo ∧ f64ValRat g2Lo ≤ 2 * f64ValRat ctx.gammaBV)
    (hg2Hi : f64IsFinite g2Hi = true → 2 * f64ValRat ctx.gammaBV ≤ f64ValRat g2Hi)
    (hfitLoBd : f64IsFinite fitLo = true →
      f64ValRat fitLo ≤ f64ValRat ctx.nEffBV * (f64ValRat lnRLo - f64ValRat lnNrHi))
    (hfitHiBd : f64IsFinite fitHi = true →
      f64ValRat ctx.nEffBV * (f64ValRat lnRHi - f64ValRat lnNrLo) ≤ f64ValRat fitHi)
    (hpenLoBd : f64IsFinite penLo = true → f64ValRat penLo ≤ (km.toNat : Rat) * f64ValRat lnNeLo)
    (hpenHiBd : f64IsFinite penHi = true → (km.toNat : Rat) * f64ValRat lnNeHi ≤ f64ValRat penHi)
    (heRefI : 0 < m.toNat → f64IsFinite eRef = true ∧
      ∀ k < m.toNat, f64ValRat eRef ≤ f64ValRat (wM.getD (ruqOutHdrWords + k) 0#64))
    (hSoFar : ∀ k < m.toNat,
      let el := wM.getD (ruqOutHdrWords + k) 0#64
      let eh := wM.getD (ctx.ehiOff.toNat + k) 0#64
      f64IsFinite el = true ∧ f64IsFinite eh = true ∧ f64ValRat el ≤ f64ValRat eh ∧
      EbicBracket ctx.nRawBV.toNat (f64ValRat ctx.nEffBV) ctx.ncBV.toNat
        (f64ValRat ctx.gammaBV) (f64ValRat (cws.getD (ctx.drssOff.toNat + k) 0#64))
        (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat (f64ValRat el) (f64ValRat eh))
    (hmt : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mt)
    (hFailMem : ∀ (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' → Q (false, ()) m')
    (hNext : ∀ (eRef' : BitVec 64) (wM' : List (BitVec 64)) (m' : Mem 64),
      wM'.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM' ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      f64IsFinite eRef' = true →
      (∀ k < m.toNat + 1, f64ValRat eRef' ≤ f64ValRat (wM'.getD (ruqOutHdrWords + k) 0#64)) →
      (∀ k < m.toNat + 1,
        let el := wM'.getD (ruqOutHdrWords + k) 0#64
        let eh := wM'.getD (ctx.ehiOff.toNat + k) 0#64
        f64IsFinite el = true ∧ f64IsFinite eh = true ∧ f64ValRat el ≤ f64ValRat eh ∧
        EbicBracket ctx.nRawBV.toNat (f64ValRat ctx.nEffBV) ctx.ncBV.toNat
          (f64ValRat ctx.gammaBV) (f64ValRat (cws.getD (ctx.drssOff.toNat + k) 0#64))
          (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat (f64ValRat el) (f64ValRat eh)) →
      J (eRef', m + (1 : BitVec 64), ()) m') :
    wp Γ Q X (ebicLoop1PostSub workPtr ctx.ehiOff g2Lo g2Hi (J, ()) eRef m fitLo fitHi penLo
      penHi lbLo lbHi) mt := by
  have hscr := ctx.hscr; have hehi := ctx.hehi
  have hmM' : ctx.mBV.toNat ≤ 4096 := ctx.m_le_pool
  have hncM' : ctx.ncBV.toNat ≤ 65536 := ctx.hncM
  have hloKmNN : 0 ≤ loSeq km.toNat := loSeq_nonneg km.toNat hlo0 hSteps
  unfold ebicLoop1PostSub
  refine wp_join_let _ _ (fun (lbLo1, ()) m' =>
    m' = mt ∧ (f64IsFinite lbLo1 = true →
      0 ≤ f64ValRat lbLo1 ∧ f64ValRat lbLo1 ≤ loSeq km.toNat)) ?_ ?_
  · intro JsCl hJsCl
    sym =>
      fsteps_nogrp
      · tactic => exact hJsCl _ mt ⟨rfl, fun _ =>
          ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
           by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; exact hloKmNN⟩⟩
      · tactic => exact hJsCl _ mt ⟨rfl, fun hf => by
          have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
          rw [f64ValRat_zero] at hge; exact ⟨hge, hloI hf⟩⟩
  rintro ⟨lbLo1, ⟨⟩⟩ m' ⟨hm', hlbLo1Bd⟩; subst m'
  sym =>
    fsteps_nogrp
    fcall hMulLo; rename_i gtLo hgtLo; fsteps_nogrp
    fcall hMulHi; rename_i gtHi hgtHi; fsteps_nogrp
    fcall hAddLo; rename_i el0 hel0; fsteps_nogrp
    fcall hAddLo; rename_i el hel; fsteps_nogrp
    fcall hAddHi; rename_i eh0 heh0; fsteps_nogrp
    fcall hAddHi; rename_i eh heh; fsteps_nogrp
    · ftactic =>
        have helF : f64IsFinite el = true := (f64IsFinite_iff_expMask el).mpr (by assumption)
        have hehF : f64IsFinite eh = true := (f64IsFinite_iff_expMask eh).mpr (by assumption)
        have helLeEh : f64ValRat el ≤ f64ValRat eh :=
          (fcmpLeaf_eq_rat_le helF hehF).mp (by assumption)
        have hBrM : EbicBracket ctx.nRawBV.toNat (f64ValRat ctx.nEffBV) ctx.ncBV.toNat
            (f64ValRat ctx.gammaBV) (f64ValRat rm) km.toNat (f64ValRat el) (f64ValRat eh) :=
          assemble_ebicBracket ctx.hnRaw1 ctx.hnEff2 ctx.hgam0 hrmPos hkmLeNc hlnNr hlnNe hlnRBr
            hlo0 hhi0 hSteps hlbLo1Bd hhiI hg2Lo hg2Hi hfitLoBd hfitHiBd hpenLoBd hpenHiBd hgtLo
            hgtHi hel0 heh0 hel heh helF hehF
        have heloIdxLt : m.toNat + 8 < wM.length := by
          rw [hwML1, Nat.add_comm]; exact ctx.elo_lt_scr hmLt
        let wM0 := wM.set (m.toNat + 8) el
        have hwM0L : wM0.length = ctx.scrOff.toNat := by simp [wM0, hwML1]
        have hehiIdxLt0 : m.toNat + ctx.ehiOff.toNat < wM0.length := by
          rw [hwM0L, Nat.add_comm]; exact ctx.ehi_lt_scr hmLt
        let wM' := wM0.set (m.toNat + ctx.ehiOff.toNat) eh
        have hwM'L : wM'.length = ctx.scrOff.toNat := by simp [wM', hwM0L]
        refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
          ∃ w1 : List (BitVec 64), w1 = wM0 ∧ w1.length = ctx.scrOff.toNat ∧
          (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr w1 ⋆
            cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
            cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
            cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
            cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
            array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m') ?_ ?_
        · intro JsW1 hJsW1
          sym => fsteps; tactic =>
            refine hJsW1 () _ ⟨wM0, rfl, hwM0L, ?_⟩; dsimp only [wM0]; framecalc
        rintro ⟨⟩ mw1 ⟨w1, hw1Eq, hw1L, hmw1⟩
        clear hmt
        refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
          (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM' ⋆
            cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
            cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
            cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
            cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
            array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m') ?_ ?_
        · intro JsW2 hJsW2
          have hEhiAdd : (ctx.ehiOff + m).toNat = ctx.ehiOff.toNat + m.toNat :=
            Index64.bv64_add_toNat (by
              rw [hehi]
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_left hmM' 8)
                (Nat.lt_of_lt_of_le hmLt hmM')) (by decide))
          have hEhiLt1 : (ctx.ehiOff + m).toNat < w1.length := by
            rw [hEhiAdd, hw1L]; exact ctx.ehi_lt_scr hmLt
          sym =>
            fsteps
            ftactic =>
              have hstoreAddr :
                  workPtr + lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 != x2)
                    (Ty.bits 64) (Arg.var ctx.ehiOff).val (Arg.var m).val * 8 =
                  workPtr + (ctx.ehiOff + m) * 8#64 := rfl
              rw [hstoreAddr]
              sym =>
                fsteps
                tactic =>
                  refine hJsW2 () _ ?_
                  dsimp only [wM']; rw [← hw1Eq]
                  have hIdxEq : (ctx.ehiOff + m).toNat = m.toNat + ctx.ehiOff.toNat :=
                    hEhiAdd.trans (Nat.add_comm _ _)
                  rw [← hIdxEq]; framecalc
        rintro ⟨⟩ mw2 hmw2
        clear hmw1
        have hwM'Elo : ∀ k < m.toNat + 1,
            wM'.getD (ruqOutHdrWords + k) 0#64 =
              if k = m.toNat then el else wM.getD (ruqOutHdrWords + k) 0#64 := by
          intro k hk
          dsimp only [wM', wM0]
          have hneEhi : m.toNat + ctx.ehiOff.toNat ≠ ruqOutHdrWords + k :=
            Nat.ne_of_gt (by
              rw [hehi, Nat.add_comm m.toNat, Nat.add_assoc]
              exact Nat.add_lt_add_left
                (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk hmLt) (Nat.le_add_right _ _)) _)
          rw [Index64.list_getD_set_ne _ _ 0#64 hneEhi]
          by_cases hkm : k = m.toNat
          · subst hkm; simp only [↓reduceIte]
            rw [show ruqOutHdrWords + m.toNat = m.toNat + 8 from Nat.add_comm _ _]
            exact Index64.list_getD_set_self wM _ el 0#64 heloIdxLt
          · simp only [hkm, ↓reduceIte]
            exact Index64.list_getD_set_ne wM el 0#64 fun h =>
              hkm (Nat.add_left_cancel (Nat.add_comm m.toNat 8 ▸ h.symm))
        have hwM'Ehi : ∀ k < m.toNat + 1,
            wM'.getD (ctx.ehiOff.toNat + k) 0#64 =
              if k = m.toNat then eh else wM.getD (ctx.ehiOff.toNat + k) 0#64 := by
          intro k hk
          dsimp only [wM', wM0]
          by_cases hkm : k = m.toNat
          · subst hkm; simp only [↓reduceIte]
            rw [Nat.add_comm ctx.ehiOff.toNat m.toNat]
            exact Index64.list_getD_set_self _ _ eh 0#64 hehiIdxLt0
          · simp only [hkm, ↓reduceIte]
            have hne1 : m.toNat + ctx.ehiOff.toNat ≠ ctx.ehiOff.toNat + k := fun h =>
              hkm (Nat.add_left_cancel (Nat.add_comm m.toNat _ ▸ h)).symm
            have hne2 : m.toNat + 8 ≠ ctx.ehiOff.toNat + k :=
              Nat.ne_of_lt (by
                rw [hehi, Nat.add_comm m.toNat 8, Nat.add_assoc]
                exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hmLt (Nat.le_add_right _ k)) _)
            rw [Index64.list_getD_set_ne _ _ 0#64 hne1, Index64.list_getD_set_ne _ _ 0#64 hne2]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_let _ _ (fun (eRef', ()) m' =>
              m' = mw2 ∧ f64IsFinite eRef' = true ∧
              (∀ k < m.toNat + 1,
                f64ValRat eRef' ≤ f64ValRat (wM'.getD (ruqOutHdrWords + k) 0#64))) ?_ ?_
            · intro JsR hJsR
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hm0 : m = (0 : BitVec 64) := by assumption
                    have hm0N : m.toNat = 0 := by rw [hm0]; rfl
                    refine hJsR _ mw2 ⟨rfl, helF, fun k hk => ?_⟩
                    have hk0 : k = m.toNat := by rw [hm0N] at hk ⊢; exact Nat.lt_one_iff.mp hk
                    rw [hwM'Elo k hk]; simp only [hk0, ↓reduceIte]; exact Rat.le_refl
                · tactic =>
                    have hmPos : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 =>
                      (by assumption : m ≠ (0 : BitVec 64)) (BitVec.eq_of_toNat_eq h0)
                    obtain ⟨heF0, heLe0⟩ := heRefI hmPos
                    have hlt : f64ValRat el < f64ValRat eRef :=
                      (fcmpLeaf_eq_rat_lt helF heF0).mp (by assumption)
                    refine hJsR _ mw2 ⟨rfl, helF, fun k hk => ?_⟩
                    rw [hwM'Elo k hk]
                    by_cases hkm : k = m.toNat
                    · simp only [hkm, ↓reduceIte]; exact Rat.le_refl
                    · simp only [hkm, ↓reduceIte]
                      exact Rat.le_trans (Rat.le_of_lt hlt) (heLe0 k (lt_of_lt_succ_ne hk hkm))
                · tactic =>
                    have hmPos : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 =>
                      (by assumption : m ≠ (0 : BitVec 64)) (BitVec.eq_of_toNat_eq h0)
                    obtain ⟨heF0, heLe0⟩ := heRefI hmPos
                    have hge := fcmpLeaf_lt_false_ge helF heF0 (by assumption)
                    refine hJsR _ mw2 ⟨rfl, heF0, fun k hk => ?_⟩
                    rw [hwM'Elo k hk]
                    by_cases hkm : k = m.toNat
                    · simp only [hkm, ↓reduceIte]; exact hge
                    · simp only [hkm, ↓reduceIte]; exact heLe0 k (lt_of_lt_succ_ne hk hkm)
            rintro ⟨eRef', ⟨⟩⟩ m' ⟨hm', heRef'F, heRef'Le⟩; subst m'
            sym =>
              fsteps
              tactic =>
                refine hNext eRef' wM' mw2 hwM'L hmw2 heRef'F heRef'Le fun k hk => ?_
                rw [hwM'Elo k hk, hwM'Ehi k hk]
                by_cases hkm : k = m.toNat
                · subst hkm; simp only [↓reduceIte]; rw [← hrmD, ← hkmD]
                  exact ⟨helF, hehF, helLeEh, hBrM⟩
                · simp only [hkm, ↓reduceIte]; exact hSoFar k (lt_of_lt_succ_ne hk hkm)
    · tactic => exact hmt
    · tactic => exact hmt
    · tactic => exact hmt

private theorem ebic_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {poolPtr certPtr workPtr lnNrLo lnNrHi lnNeLo lnNeHi g2Lo g2Hi s0 s1 s2 s3 : BitVec 64}
    {pws cws wMain wTail : List (BitVec 64)} {wLen : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : EbicCtx pws cws wLen)
    (hwML : wMain.length = ctx.scrOff.toNat)
    (hwTL : wTail.length = wLen - (ctx.scrOff.toNat + 4))
    (hm : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr wMain ⋆
      cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
      cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
      cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
      cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
      array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mem)
    (hlnNr : LnBracket (ctx.nRawBV.toNat : Rat) (f64ValRat lnNrLo) (f64ValRat lnNrHi))
    (hlnNe : LnBracket (f64ValRat ctx.nEffBV) (f64ValRat lnNeLo) (f64ValRat lnNeHi))
    (hg2Lo : f64IsFinite g2Lo = true →
      0 ≤ f64ValRat g2Lo ∧ f64ValRat g2Lo ≤ 2 * f64ValRat ctx.gammaBV)
    (hg2Hi : f64IsFinite g2Hi = true → 2 * f64ValRat ctx.gammaBV ≤ f64ValRat g2Hi)
    (hPost : ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
      wws'.length = wLen →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (ok = true → EbicValid pws cws wws') → Q (ok, ()) m') :
    wp Γ Q X (ebicLoop1Sub certPtr workPtr ctx.ncBV ctx.nEffBV ctx.mBV ctx.bestBV ctx.tieTolBV
      ctx.drssOff ctx.dkOff ctx.ehiOff ctx.scrOff lnNrLo lnNrHi lnNeLo lnNeHi g2Lo g2Hi) mem := by
  have hFailMem : ∀ (wM : List (BitVec 64)) (a0 a1 a2 a3 : BitVec 64) (m' : Mem 64),
      wM.length = ctx.scrOff.toNat →
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
        cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
        cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
        cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
        array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m' →
      Q (false, ()) m' := fun wM a0 a1 a2 a3 m' hwl hm' => by
    have hj := array64_join_scr4 workPtr ctx.scrOff wM wTail a0 a1 a2 a3 hwl
    exact hPost false (wM ++ [a0, a1, a2, a3] ++ wTail) m' (ctx.len_join4 a0 a1 a2 a3 hwl hwTL)
      (by rw [← hj]; exact fperm% hm') (fun h => nomatch h)
  unfold ebicLoop1Sub
  refine wp_loop_inv (ts := [f64, i64])
    (fun (eRef, m, ()) m1 =>
      ∃ (wM : List (BitVec 64)) (a0 a1 a2 a3 : BitVec 64),
        wM.length = ctx.scrOff.toNat ∧
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
          cell64 (workPtr + ctx.scrOff * 8#64) a0 ⋆
          cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) a1 ⋆
          cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) a2 ⋆
          cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) a3 ⋆
          array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) m1 ∧
        m.toNat ≤ ctx.mBV.toNat ∧
        (0 < m.toNat → f64IsFinite eRef = true ∧
          ∀ k < m.toNat, f64ValRat eRef ≤ f64ValRat (wM.getD (ruqOutHdrWords + k) 0#64)) ∧
        (∀ k < m.toNat,
          let el := wM.getD (ruqOutHdrWords + k) 0#64
          let eh := wM.getD (ctx.ehiOff.toNat + k) 0#64
          f64IsFinite el = true ∧ f64IsFinite eh = true ∧ f64ValRat el ≤ f64ValRat eh ∧
          EbicBracket ctx.nRawBV.toNat (f64ValRat ctx.nEffBV) ctx.ncBV.toNat
            (f64ValRat ctx.gammaBV) (f64ValRat (cws.getD (ctx.drssOff.toNat + k) 0#64))
            (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat (f64ValRat el) (f64ValRat eh)))
    (fun (_, m, ()) _ => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_)
    (fun J (eRef, m, ()) m1 ⟨wM, a0, a1, a2, a3, hwML1, hm1Mem, hmLe, heRefI, hSoFar⟩ ih => ?_)
  · sym => fsteps; tactic =>
      exact ⟨wMain, s0, s1, s2, s3, hwML, hm, Nat.zero_le _,
        fun h => by simp at h, fun _ h => by simp at h⟩
  · by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEqN : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
      obtain ⟨heRefF, heRefLe⟩ := heRefI (hmEqN.symm ▸ ctx.hm1)
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ebic_loop2_wp hAddLo ctx hwML1 hwTL (fperm% hm1Mem) heRefF
            (fun k hk => by
              have h1 := hSoFar k (hmEqN.symm ▸ hk)
              exact ⟨h1.1, h1.2.1, heRefLe k (hmEqN.symm ▸ hk), h1.2.2.1, h1.2.2.2⟩) hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_le hmDone
      have hdrLt : m.toNat + ctx.drssOff.toNat < cws.length :=
        Nat.add_comm _ _ ▸ ctx.drss_lt hmLt
      have hdkLt : m.toNat + ctx.dkOff.toNat < cws.length :=
        Nat.add_comm _ _ ▸ ctx.dk_lt hmLt
      have hdedM := ctx.hDedup m.toNat hmLt
      let rm := cws[m.toNat + ctx.drssOff.toNat]'hdrLt
      let km := cws[m.toNat + ctx.dkOff.toNat]'hdkLt
      have hrmD : rm = cws.getD (ctx.drssOff.toNat + m.toNat) 0#64 :=
        Index64.list_getElem_eq_getD cws 0#64 hdrLt (Nat.add_comm _ _)
      have hkmD : km = cws.getD (ctx.dkOff.toNat + m.toNat) 0#64 :=
        Index64.list_getElem_eq_getD cws 0#64 hdkLt (Nat.add_comm _ _)
      have hkmLeNc : km.toNat ≤ ctx.ncBV.toNat := by rw [hkmD]; exact hdedM.2.2.1
      have hkmLeK : km.toNat ≤ ruqMaxK := by rw [hkmD]; exact hdedM.2.2.2
      have hrmPos : 0 < f64ValRat rm := by rw [hrmD]; exact hdedM.2.1
      sym =>
        fsteps_nogrp
        fcall hIvLn; rename_i okR lnRLo lnRHi m2 hlnRSpec
        fsteps_nogrp
        · fcall hSubLo; rename_i dRLo hdRLo; fsteps_nogrp
          fcall hMulLo; rename_i fitLo hfitLo; fsteps_nogrp
          fcall hSubHi; rename_i dRHi hdRHi; fsteps_nogrp
          fcall hMulHi; rename_i fitHi hfitHi; fsteps_nogrp
          fcall hMulLo; rename_i penLo hpenLo; fsteps_nogrp
          fcall hMulHi; rename_i penHi hpenHi; fsteps_nogrp
          ftactic =>
            have ⟨_, _, _, _, hlnRBr⟩ := hlnRSpec (by assumption)
            have hkmEx := uitofp64_exact_lt_2_53 km.toNat
              (Nat.lt_of_le_of_lt hkmLeK (by decide))
            have hkmVal : f64ValRat (packFloat .d
                (Float.Model.UnpackedFloat.ofInt .binary64 (km.toNat : Int))) = (km.toNat : Rat) :=
              hkmEx.2
            have hfitLoBd : f64IsFinite fitLo = true →
                f64ValRat fitLo ≤ f64ValRat ctx.nEffBV * (f64ValRat lnRLo - f64ValRat lnNrHi) := by
              intro hf; obtain ⟨_, hdF, hmul⟩ := hfitLo hf; obtain ⟨_, _, hsub⟩ := hdRLo hdF
              have hneNN : (0 : Rat) ≤ f64ValRat ctx.nEffBV := by have := ctx.hnEff2; grind
              exact Rat.le_trans hmul (Rat.mul_le_mul_of_nonneg_left hsub hneNN)
            have hfitHiBd : f64IsFinite fitHi = true →
                f64ValRat ctx.nEffBV * (f64ValRat lnRHi - f64ValRat lnNrLo) ≤ f64ValRat fitHi := by
              intro hf; obtain ⟨_, hdF, hmul⟩ := hfitHi hf; obtain ⟨_, _, hsub⟩ := hdRHi hdF
              have hneNN : (0 : Rat) ≤ f64ValRat ctx.nEffBV := by have := ctx.hnEff2; grind
              exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsub hneNN) hmul
            have hpenLoBd : f64IsFinite penLo = true →
                f64ValRat penLo ≤ (km.toNat : Rat) * f64ValRat lnNeLo := by
              intro hf; obtain ⟨_, _, hmul⟩ := hpenLo hf; rwa [hkmVal] at hmul
            have hpenHiBd : f64IsFinite penHi = true →
                (km.toNat : Rat) * f64ValRat lnNeHi ≤ f64ValRat penHi := by
              intro hf; obtain ⟨_, _, hmul⟩ := hpenHi hf; rwa [hkmVal] at hmul
            -- Inner `while (t < km)` LogBinom loop
            refine wp_loop_inv (ts := [f64, f64, i64])
              (fun (lbLo, lbHi, t, ()) mt =>
                ∃ (b0 b1 b2 b3 : BitVec 64) (loSeq hiSeq : Nat → Rat),
                  (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wM ⋆
                    cell64 (workPtr + ctx.scrOff * 8#64) b0 ⋆
                    cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) b1 ⋆
                    cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) b2 ⋆
                    cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) b3 ⋆
                    array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) mt ∧
                  t.toNat ≤ km.toNat ∧ loSeq 0 = 0 ∧ hiSeq 0 = 0 ∧
                  (∀ u < t.toNat, ∃ (al ah bl bh : Rat),
                    LnBracket ((ctx.ncBV.toNat - u : Nat) : Rat) al ah ∧
                    LnBracket ((u + 1 : Nat) : Rat) bl bh ∧
                    0 ≤ loSeq (u + 1) ∧
                    (loSeq (u + 1) = 0 ∨ loSeq (u + 1) ≤ loSeq u + (al - bh)) ∧
                    hiSeq u + (ah - bl) ≤ hiSeq (u + 1)) ∧
                  (f64IsFinite lbLo = true → f64ValRat lbLo ≤ loSeq t.toNat) ∧
                  (f64IsFinite lbHi = true → hiSeq t.toNat ≤ f64ValRat lbHi))
              (fun (_, _, t, ()) _ => km.toNat - t.toNat)
              (fun Jt hJt => ?_)
              (fun Jt (lbLo, lbHi, t, ()) mt
                ⟨b0, b1, b2, b3, loSeq, hiSeq, hmt, htLe, hlo0, hhi0, hSteps, hloI, hhiI⟩ ihT => ?_)
            · sym => fsteps; tactic =>
                exact ⟨lnRLo, lnRHi, a2, a3, fun _ => 0, fun _ => 0,
                  by fperm, Nat.zero_le _, rfl, rfl, fun _ h => by simp at h,
                  fun _ => by change f64ValRat 0#64 ≤ 0; rw [f64ValRat_zero]; exact Rat.le_refl,
                  fun _ => by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl⟩
            · by_cases htDone : km.toNat ≤ t.toNat
              · have htEq : t.toNat = km.toNat := Nat.le_antisymm htLe htDone
                rw [htEq] at hSteps hloI hhiI
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ebic_loop1_post_wp hAddLo hAddHi hMulLo hMulHi ctx hwML1 hmLt hrmD hkmD
                      hkmLeNc hrmPos hlnNr hlnNe hlnRBr hlo0 hhi0 hSteps hloI hhiI hg2Lo hg2Hi
                      hfitLoBd hfitHiBd hpenLoBd hpenHiBd heRefI hSoFar hmt
                      (fun m' hm' => hFailMem wM b0 b1 b2 b3 m' hwML1 hm')
                      fun eRef' wM' m' hwM'L hm' heRef'F heRef'Le hSoFar' => ?_
                    have hm1N := bv_add1_lt_pool hmLt ctx.m_le_pool
                    refine ih (eRef', m + (1 : BitVec 64), ()) m'
                      (by dsimp only; rw [hm1N]; exact sub_succ_lt hmLt) ?_
                    dsimp only
                    exact ⟨wM', b0, b1, b2, b3, hwM'L, hm', hm1N.symm ▸ hmLt,
                      fun _ => ⟨heRef'F, fun k hk => heRef'Le k (hm1N ▸ hk)⟩,
                      fun k hk => hSoFar' k (hm1N ▸ hk)⟩
              · have htLt : t.toNat < km.toNat := Nat.lt_of_not_le htDone
                have ht1N := bv_add1_lt_k htLt hkmLeK
                sym =>
                  fsteps_nogrp
                  fcall hIvLn; rename_i okA aLo aHi mt1 haSpec
                  fsteps_nogrp
                  · fcall hIvLn; rename_i okB bLo bHi mt2 hbSpec
                    fsteps_nogrp
                    · fcall hSubLo; rename_i subLo hsubLo; fsteps_nogrp
                      fcall hAddLo; rename_i lbLo' hlbLo'; fsteps_nogrp
                      fcall hSubHi; rename_i subHi hsubHi; fsteps_nogrp
                      fcall hAddHi; rename_i lbHi' hlbHi'; fsteps_nogrp
                      · tactic => rw [ht1N]; exact sub_succ_lt htLt
                      · tactic =>
                          have ⟨_, _, _, _, haBr⟩ := haSpec (by assumption)
                          have ⟨_, _, _, _, hbBr⟩ := hbSpec (by assumption)
                          have htLtNc : t.toNat < ctx.ncBV.toNat := Nat.lt_of_lt_of_le htLt hkmLeNc
                          have hsubNc : (ctx.ncBV - t).toNat = ctx.ncBV.toNat - t.toNat :=
                            Index64.bv64_sub_toNat (Nat.le_of_lt htLtNc)
                          have haEx := uitofp64_exact_lt_2_53 (ctx.ncBV.toNat - t.toNat)
                            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) ctx.hncM)
                              (by decide))
                          have hbEx := uitofp64_exact_lt_2_53 (t.toNat + 1)
                            (Nat.lt_of_le_of_lt (Nat.le_trans htLt hkmLeK) (by decide))
                          have haVal : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
                              .binary64 ((ctx.ncBV.toNat - t.toNat : Nat) : Int))) =
                              ((ctx.ncBV.toNat - t.toNat : Nat) : Rat) := haEx.2
                          have hbVal : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
                              .binary64 ((t.toNat + 1 : Nat) : Int))) =
                              ((t.toNat + 1 : Nat) : Rat) := hbEx.2
                          rw [haVal] at haBr; rw [ht1N, hbVal] at hbBr
                          obtain ⟨loSeq', hiSeq', h1, h2, h3, h4, h5⟩ := logBinom_step_update
                            htLtNc haBr hbBr hlo0 hhi0 hSteps hloI hhiI
                            (fun hf => (hsubLo hf).2.2) (fun hf => (hsubHi hf).2.2) hlbLo' hlbHi'
                          exact ⟨aLo, aHi, bLo, bHi, loSeq', hiSeq', by fperm, ht1N.symm ▸ htLt,
                            h1, h2, by rw [ht1N]; exact h3, by rw [ht1N]; exact h4,
                            by rw [ht1N]; exact h5⟩
                    · tactic => exact hFailMem wM aLo aHi bLo bHi _ hwML1 (by fperm)
                  · tactic => exact hFailMem wM aLo aHi b2 b3 _ hwML1 (by fperm)
        · tactic => exact hFailMem wM lnRLo lnRHi a2 a3 _ hwML1 (by fperm)

/-! ## 5. Top-Level WP Theorem (`ruq_check_ebic_wp`, `<= std3`) -/

/-- `ruq_check_ebic` satisfies `ruqCheckEbicSpec` (`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem ruq_check_ebic_wp (Γ : Env)
    (hIvLn : Γ.Has "iv_ln_f64" ivLnF64Spec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, ruqCheckEbicSpec xs m Q X → Func.wp Γ ruq_check_ebic_body xs m Q X := by
  rintro ⟨poolPtr, certPtr, workPtr, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hMem, hPoolHdr, hCertHdr, hDedup, hwFit0, hPost⟩
  rcases hPoolHdr with ⟨hp12, _, _, hnR1, hnRM, _, _, hnc1, hncM, hnp1, hnpM, hkcM, hkcNC, _, _,
    hnEffF, hnEff2, hgamF, hgam0, _, _, _⟩
  rcases hCertHdr with ⟨hc8, _, _, hm1, hmNP, hbestLt, htolF, htol0, _, _, _, hcsz⟩
  have hcLenLo : ruqCertHdrWords + (pws.getD 5 0#64).toNat + 3 * (cws.getD 2 0#64).toNat ≤
      cws.length := by
    unfold ruqCertBytesSize at hcsz
    have hmul : 3 * (cws.getD 2 0#64).toNat ≤
        (cws.getD 2 0#64).toNat * (3 + (pws.getD 6 0#64).toNat) :=
      Nat.mul_comm 3 _ ▸ Nat.mul_le_mul_left _ (Nat.le_add_right 3 _)
    exact Nat.le_of_mul_le_mul_right
      (hcsz.symm ▸ Nat.mul_le_mul_right 8 (Nat.add_le_add_left hmul _)) (by decide : 0 < 8)
  have hp12' : 12 ≤ pws.length := hp12
  have hc8' : 8 ≤ cws.length := hc8
  have hpLt : ∀ i < 12, i < pws.length := fun _ h => Nat.lt_of_lt_of_le h hp12
  have hcLt : ∀ i < 8, i < cws.length := fun _ h => Nat.lt_of_lt_of_le h hc8
  let nRawBV := pws[2]'(hpLt 2 (by decide))
  let ncBV := pws[4]'(hpLt 4 (by decide))
  let npBV := pws[5]'(hpLt 5 (by decide))
  let nEffBV := pws[8]'(hpLt 8 (by decide))
  let gammaBV := pws[9]'(hpLt 9 (by decide))
  let mBV := cws[2]'(hcLt 2 (by decide))
  let bestBV := cws[3]'(hcLt 3 (by decide))
  let tieTolBV := cws[4]'(hcLt 4 (by decide))
  have hnRawEq : nRawBV = pws.getD 2 0#64 := Index64.list_getElem_eq_getD pws 0#64 _ rfl
  have hncEq : ncBV = pws.getD 4 0#64 := Index64.list_getElem_eq_getD pws 0#64 _ rfl
  have hnpEq : npBV = pws.getD 5 0#64 := Index64.list_getElem_eq_getD pws 0#64 _ rfl
  have hnEffEq : nEffBV = pws.getD 8 0#64 := Index64.list_getElem_eq_getD pws 0#64 _ rfl
  have hgamEq : gammaBV = pws.getD 9 0#64 := Index64.list_getElem_eq_getD pws 0#64 _ rfl
  have hmEq : mBV = cws.getD 2 0#64 := Index64.list_getElem_eq_getD cws 0#64 _ rfl
  have hbestEq : bestBV = cws.getD 3 0#64 := Index64.list_getElem_eq_getD cws 0#64 _ rfl
  have htolEq : tieTolBV = cws.getD 4 0#64 := Index64.list_getElem_eq_getD cws 0#64 _ rfl
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  have hnpM' : npBV.toNat ≤ ruqMaxPool := hnpEq.symm ▸ hnpM
  have hmM : mBV.toNat ≤ ruqMaxPool := Nat.le_trans (hmEq.symm ▸ hnpEq.symm ▸ hmNP) hnpM'
  have hncM' : ncBV.toNat ≤ ruqMaxComps := hncEq.symm ▸ hncM
  have hdrss : ((8 : BitVec 64) + npBV + mBV).toNat = ruqCertHdrWords + npBV.toNat + mBV.toNat := by
    have h1 : ((8 : BitVec 64) + npBV).toNat = 8 + npBV.toNat :=
      Index64.bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hnpM' 8) (by decide))
    rw [Index64.bv64_add_toNat (h1.symm ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left hnpM' 8) hmM) (by decide)), h1]; rfl
  have hdk : ((8 : BitVec 64) + npBV + mBV + mBV).toNat =
      ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat := by
    rw [Index64.bv64_add_toNat (hdrss.symm ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hnpM' _) hmM) hmM) (by decide)), hdrss]
  have hehi : ((8 : BitVec 64) + mBV).toNat = ruqOutHdrWords + mBV.toNat := by
    rw [Index64.bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hmM 8) (by decide)), h8]
    rfl
  have hscr : ((8 : BitVec 64) + (4 : BitVec 64) * mBV + (2 : BitVec 64) * ncBV).toNat =
      ruqOutHdrWords + 4 * mBV.toNat + 2 * ncBV.toNat := by
    have hm4 : ((4 : BitVec 64) * mBV).toNat = 4 * mBV.toNat := by
      rw [BitVec.toNat_mul, h4,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hmM) (by decide))]
    have hn2 : ((2 : BitVec 64) * ncBV).toNat = 2 * ncBV.toNat := by
      rw [BitVec.toNat_mul, h2,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hncM') (by decide))]
    have h1 : ((8 : BitVec 64) + (4 : BitVec 64) * mBV).toNat = 8 + 4 * mBV.toNat := by
      rw [Index64.bv64_add_toNat (hm4.symm ▸ Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hmM) 8) (by decide)), h8, hm4]
    rw [Index64.bv64_add_toNat (h1.symm ▸ hn2.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hmM) 8)
      (Nat.mul_le_mul_left 2 hncM')) (by decide)), h1, hn2]; rfl
  let scrOffBV : BitVec 64 := 8 + 4 * mBV + 2 * ncBV
  have hscrFit : scrOffBV.toNat + 4 ≤ wws.length := by
    dsimp only [scrOffBV]; rw [hscr, hmEq, hncEq]; exact hwFit0
  have hSplit := array64_split_scr4 workPtr scrOffBV wws hscrFit
  have hMemSplit : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr (wws.take scrOffBV.toNat) ⋆
      cell64 (workPtr + scrOffBV * 8#64) (wws.getD scrOffBV.toNat 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 1#64) * 8#64) (wws.getD (scrOffBV.toNat + 1) 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 2#64) * 8#64) (wws.getD (scrOffBV.toNat + 2) 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 3#64) * 8#64) (wws.getD (scrOffBV.toNat + 3) 0#64) ⋆
      array64 (workPtr + (scrOffBV + 4#64) * 8#64) (wws.drop (scrOffBV.toNat + 4)) ⋆ R) mem := by
    rw [hSplit] at hMem; exact fperm% hMem
  clear hMem
  have hwML : (wws.take scrOffBV.toNat).length = scrOffBV.toNat :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ 4) hscrFit)
  have hwTL : (wws.drop (scrOffBV.toNat + 4)).length = wws.length - (scrOffBV.toNat + 4) := by
    rw [List.length_drop]
  have hFailInit : ∀ (a0 a1 : BitVec 64) (m' : Mem 64),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
        array64 workPtr (wws.take scrOffBV.toNat) ⋆
        cell64 (workPtr + scrOffBV * 8#64) a0 ⋆
        cell64 (workPtr + (scrOffBV + 1#64) * 8#64) a1 ⋆
        cell64 (workPtr + (scrOffBV + 2#64) * 8#64) (wws.getD (scrOffBV.toNat + 2) 0#64) ⋆
        cell64 (workPtr + (scrOffBV + 3#64) * 8#64) (wws.getD (scrOffBV.toNat + 3) 0#64) ⋆
        array64 (workPtr + (scrOffBV + 4#64) * 8#64) (wws.drop (scrOffBV.toNat + 4)) ⋆ R) m' →
      Q (false, ()) m' := fun a0 a1 m' hm' => by
    have hj := array64_join_scr4 workPtr scrOffBV (wws.take scrOffBV.toNat)
      (wws.drop (scrOffBV.toNat + 4)) a0 a1 (wws.getD (scrOffBV.toNat + 2) 0#64)
      (wws.getD (scrOffBV.toNat + 3) 0#64) hwML
    have hlenOut : (wws.take scrOffBV.toNat ++
        [a0, a1, wws.getD (scrOffBV.toNat + 2) 0#64, wws.getD (scrOffBV.toNat + 3) 0#64] ++
        wws.drop (scrOffBV.toNat + 4)).length = wws.length := by
      rw [List.length_append, List.length_append, hwML, hwTL]; exact Nat.add_sub_of_le hscrFit
    exact hPost false _ m' hlenOut (by rw [← hj]; exact fperm% hm') (fun h => nomatch h)
  have hDedupCtx : ∀ m < mBV.toNat,
      f64IsFinite (cws.getD ((8 + npBV + mBV).toNat + m) 0#64) = true ∧
      (0 : Rat) < f64ValRat (cws.getD ((8 + npBV + mBV).toNat + m) 0#64) ∧
      (cws.getD ((8 + npBV + mBV + mBV).toNat + m) 0#64).toNat ≤ ncBV.toNat ∧
      (cws.getD ((8 + npBV + mBV + mBV).toNat + m) 0#64).toNat ≤ ruqMaxK := by
    intro m hm
    rcases hDedup with ⟨_, hded, _, _, _⟩
    have h1 := hded m (by rw [← hmEq]; exact hm)
    rw [hdrss, hdk, hmEq, hnpEq, hncEq]
    exact ⟨h1.1, h1.2.1, Nat.le_trans h1.2.2.1 hkcNC, Nat.le_trans h1.2.2.1 hkcM⟩
  let ctx : EbicCtx pws cws wws.length :=
    ⟨nRawBV, ncBV, npBV, nEffBV, gammaBV, mBV, bestBV, tieTolBV,
      8 + npBV + mBV, 8 + npBV + mBV + mBV, 8 + mBV, scrOffBV,
      hnRawEq, hncEq, hnpEq, hnEffEq, hgamEq, hmEq, hbestEq, htolEq,
      hdrss, hdk, hehi, hscr, by rw [hnpEq, hmEq]; exact hcLenLo, hscrFit,
      by rw [hnRawEq]; exact hnR1, by rw [hnRawEq]; exact hnRM,
      by rw [hncEq]; exact hnc1, hncM', by rw [hnpEq]; exact hnp1, hnpM',
      by rw [hmEq]; exact hm1, by rw [hmEq, hnpEq]; exact hmNP,
      by rw [hbestEq, hmEq]; exact hbestLt, by rw [hnEffEq]; exact hnEffF,
      by rw [hnEffEq]; exact hnEff2, by rw [hgamEq]; exact hgamF,
      by rw [hgamEq]; exact hgam0, by rw [htolEq]; exact htolF,
      by rw [htolEq]; exact htol0, hDedupCtx⟩
  dsimp only [Func.wp, ruq_check_ebic_body]
  sym =>
    fsteps_nogrp
    fcall hIvLn; rename_i okNr lnNrLo lnNrHi m1 hlnNrSpec
    fsteps_nogrp
    · fcall hIvLn; rename_i okNe lnNeLo lnNeHi m2 hlnNeSpec
      fsteps_nogrp
      · fcall hMulLo; rename_i g2Lo0 hg2Lo0; fsteps_nogrp
        ftactic =>
          have ⟨_, _, _, _, hlnNrBr⟩ := hlnNrSpec (by assumption)
          have ⟨_, _, _, _, hlnNeBr⟩ := hlnNeSpec (by assumption)
          have hnRawEx := uitofp64_exact_lt_2_53 nRawBV.toNat
            (Nat.lt_of_le_of_lt (hnRawEq.symm ▸ hnRM) (by decide))
          have hnRawVal : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
              .binary64 (nRawBV.toNat : Int))) = (nRawBV.toNat : Rat) := hnRawEx.2
          rw [hnRawVal] at hlnNrBr
          refine wp_join_let _ _ (fun (g2Lo, ()) m' =>
            m' = m2 ∧ (f64IsFinite g2Lo = true →
              0 ≤ f64ValRat g2Lo ∧ f64ValRat g2Lo ≤ 2 * f64ValRat gammaBV)) ?_ ?_
          · intro JsG hJsG
            sym =>
              fsteps_nogrp
              · tactic => exact hJsG _ m2 ⟨rfl, fun _ =>
                  ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                   by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; have := ctx.hgam0; grind⟩⟩
              · tactic => exact hJsG _ m2 ⟨rfl, fun hf => by
                  have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                  rw [f64ValRat_zero] at hge
                  obtain ⟨_, _, hmul⟩ := hg2Lo0 hf
                  have h2r : f64ValRat (0x4000000000000000 : BitVec 64) = 2 := f64ValRat_two
                  rw [h2r] at hmul; exact ⟨hge, hmul⟩⟩
          rintro ⟨g2Lo, ⟨⟩⟩ m' ⟨hm', hg2LoBd⟩; subst m'
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i g2Hi hg2Hi; fsteps_nogrp
            ftactic =>
              have hg2HiBd : f64IsFinite g2Hi = true → 2 * f64ValRat gammaBV ≤ f64ValRat g2Hi := by
                intro hf; obtain ⟨_, _, hmul⟩ := hg2Hi hf
                have h2r : f64ValRat (0x4000000000000000 : BitVec 64) = 2 := f64ValRat_two
                rwa [h2r] at hmul
              exact ebic_loop1_wp hIvLn hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi ctx hwML hwTL
                (by fperm) hlnNrBr hlnNeBr hg2LoBd hg2HiBd hPost
      · tactic => exact hFailInit lnNeLo lnNeHi m2 (by fperm)
    · tactic => exact hFailInit lnNrLo lnNrHi m1 (by fperm)

#assert_std3 ruq_check_ebic_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Ebic
