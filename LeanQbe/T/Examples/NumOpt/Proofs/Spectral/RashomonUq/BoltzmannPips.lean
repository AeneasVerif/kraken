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

private theorem array64_join2_cells (p i1 i2 : BitVec 64)
    (wPre wMid wPost : List (BitVec 64)) (v1 v2 : BitVec 64)
    (hpre : wPre.length = i1.toNat) (hmid : wMid.length = i2.toNat - i1.toNat - 1)
    (h12 : i1.toNat < i2.toNat) (hbig : i2.toNat + 1 < 2 ^ 60) :
    (cell64 (p + i1 * 8#64) v1 ⋆ cell64 (p + i2 * 8#64) v2 ⋆
     array64 p wPre ⋆ array64 (p + (i1 + 1#64) * 8#64) wMid ⋆
     array64 (p + (i2 + 1#64) * 8#64) wPost) =
    array64 p (wPre ++ [v1] ++ wMid ++ [v2] ++ wPost) := by
  have hmul : ∀ a : BitVec 64, a.toNat < 2 ^ 60 →
      BitVec.ofNat 64 (8 * a.toNat) = a * 8#64 := fun a ha => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 8 * a.toNat < 2 ^ 64), Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hadd8 : ∀ a : BitVec 64, a.toNat + 1 < 2 ^ 60 →
      p + a * 8#64 + 8 = p + (a + 1#64) * 8#64 := fun a ha => by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have h8v : (8 : BitVec 64).toNat = 8 := rfl
    have h8m : (8 : Nat) % 2 ^ 64 = 8 := by decide
    have h1m : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8v, h8m, h1m,
      Nat.mod_eq_of_lt (by omega : a.toNat * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat * 8 + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (a.toNat + 1) * 8 < 2 ^ 64)]
    omega
  have hmidOff : p + (i1 + 1#64) * 8#64 + BitVec.ofNat 64 (8 * wMid.length) = p + i2 * 8#64 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have h8m : (8 : Nat) % 2 ^ 64 = 8 := by decide
    have h1m : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8m, h1m, hmid,
      Nat.mod_eq_of_lt (by omega : i1.toNat + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (i1.toNat + 1) * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (i2.toNat - i1.toNat - 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (i1.toNat + 1) * 8 + 8 * (i2.toNat - i1.toNat - 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : i2.toNat * 8 < 2 ^ 64)]
    omega
  rw [List.append_assoc, List.append_assoc, List.append_assoc, array64_append, hpre,
    hmul i1 (by omega)]
  simp only [List.cons_append, List.nil_append, array64_cons]
  rw [hadd8 i1 (by omega), array64_append, hmidOff]
  simp only [array64_cons]
  rw [hadd8 i2 (by omega)]; fperm

private theorem list_split2_set (wM : List (BitVec 64)) {i1 i2 : Nat}
    (v1 v2 : BitVec 64) (h12 : i1 < i2) (h2 : i2 < wM.length) :
    wM.take i1 ++ [v1] ++ ((wM.drop (i1 + 1)).take (i2 - i1 - 1)) ++ [v2] ++ wM.drop (i2 + 1) =
      (wM.set i1 v1).set i2 v2 := by
  have hL : (wM.take i1 ++ [v1] ++ ((wM.drop (i1 + 1)).take (i2 - i1 - 1)) ++ [v2] ++
      wM.drop (i2 + 1)).length = wM.length := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil]; omega
  apply List.ext_getElem
  · simp only [hL, List.length_set]
  · intro idx hA hB
    rw [List.length_set, List.length_set] at hB
    have hT1 : (wM.take i1).length = i1 := by rw [List.length_take]; omega
    have hM1 : ((wM.drop (i1 + 1)).take (i2 - i1 - 1)).length = i2 - i1 - 1 := by
      rw [List.length_take, List.length_drop]; omega
    by_cases h1 : idx < i1
    · rw [List.getElem_append_left (by simp [hT1, hM1]; omega),
        List.getElem_append_left (by simp [hT1, hM1]; omega),
        List.getElem_append_left (by simp [hT1]; omega),
        List.getElem_append_left (by simp [hT1]; omega), List.getElem_take,
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    · by_cases he1 : idx = i1
      · subst he1
        rw [List.getElem_append_left (by simp [hT1, hM1]),
          List.getElem_append_left (by simp [hT1, hM1]),
          List.getElem_append_left (by simp [hT1]),
          List.getElem_append_right (by simp [hT1])]
        simp only [hT1, Nat.sub_self, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      · by_cases h2' : idx < i2
        · rw [List.getElem_append_left (by simp [hT1, hM1]; omega),
            List.getElem_append_left (by simp [hT1, hM1]; omega),
            List.getElem_append_right (by simp [hT1]; omega), List.getElem_take,
            List.getElem_drop, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          congr 1; simp [hT1]; omega
        · by_cases he2 : idx = i2
          · subst he2
            rw [List.getElem_append_left (by simp [hT1, hM1]; omega),
              List.getElem_append_right (by simp [hT1, hM1]; omega)]
            simp only [List.length_append, hT1, List.length_cons, List.length_nil, hM1,
              show idx - (i1 + 1 + (idx - i1 - 1)) = 0 by omega, List.getElem_cons_zero,
              List.getElem_set_self]
          · rw [List.getElem_append_right (by simp [hT1, hM1]; omega), List.getElem_drop,
              List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
            congr 1; simp [hT1, hM1]; omega

private theorem array64_split2_cells (p i1 i2 : BitVec 64) (wM : List (BitVec 64))
    (h12 : i1.toNat < i2.toNat) (h2 : i2.toNat < wM.length) (hbig : i2.toNat + 1 < 2 ^ 60) :
    array64 p wM =
      (cell64 (p + i1 * 8#64) (wM.getD i1.toNat 0#64) ⋆
       cell64 (p + i2 * 8#64) (wM.getD i2.toNat 0#64) ⋆
       array64 p (wM.take i1.toNat) ⋆
       array64 (p + (i1 + 1#64) * 8#64) ((wM.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)) ⋆
       array64 (p + (i2 + 1#64) * 8#64) (wM.drop (i2.toNat + 1))) := by
  have hpre : (wM.take i1.toNat).length = i1.toNat := by rw [List.length_take]; omega
  have hmid : ((wM.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)).length =
      i2.toNat - i1.toNat - 1 := by rw [List.length_take, List.length_drop]; omega
  rw [array64_join2_cells p i1 i2 _ _ _ _ _ hpre hmid h12 hbig, list_split2_set wM _ _ h12 h2]
  congr 1
  apply List.ext_getElem
  · simp
  · intro idx h1 h2'
    by_cases he2 : idx = i2.toNat
    · subst he2; rw [List.getElem_set_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1]; rfl
    · rw [List.getElem_set_ne (by omega)]
      by_cases he1 : idx = i1.toNat
      · subst he1; rw [List.getElem_set_self, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1]; rfl
      · rw [List.getElem_set_ne (by omega)]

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
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hscr := ctx.hscr
  unfold ruqOutHdrWords at hwlo hwhi hscr
  have hWloAdd : (ctx.wloOff + m).toNat = ctx.wloOff.toNat + m.toNat :=
    bp_bv_add_toNat_small (by omega)
  have hWhiAdd : (ctx.whiOff + m).toNat = ctx.whiOff.toNat + m.toNat :=
    bp_bv_add_toNat_small (by omega)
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
    have hLt1 : (ctx.wloOff + m).toNat < wN.length := by rw [hWloAdd, hwNL]; omega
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
    have hLt2 : (ctx.whiOff + m).toNat < w1.length := by rw [hWhiAdd, hw1L]; omega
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
    (hHdr : wM.getD 4 0#64 = eRef ∧ wM.getD 5 0#64 = zLo ∧ wM.getD 6 0#64 = zHi ∧
      f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
      0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wM)
    (hU : ∀ m : Fin ctx.mBV.toNat,
      let ul := wM.getD (ctx.wloOff.toNat + m.val) 0#64
      let uh := wM.getD (ctx.whiOff.toNat + m.val) 0#64
      f64IsFinite ul = true ∧ f64IsFinite uh = true ∧
      ExpNegBracket
        ((1 / 2) * (f64ValRat (wM.getD (ruqOutHdrWords + m.val) 0#64) - f64ValRat eRef))
        ((1 / 2) * (f64ValRat (wM.getD (ctx.ehiOff.toNat + m.val) 0#64) - f64ValRat eRef))
        (f64ValRat ul) (f64ValRat uh))
    (hZLoLe : f64ValRat zLo ≤ finSum (fun m : Fin ctx.mBV.toNat =>
      f64ValRat (wM.getD (ctx.wloOff.toNat + m.val) 0#64)))
    (hZHiGe : finSum (fun m : Fin ctx.mBV.toNat =>
      f64ValRat (wM.getD (ctx.whiOff.toNat + m.val) 0#64)) ≤ f64ValRat zHi)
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
    wp Γ Q X (bpPass2Sub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo zHi) mem := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hehi := ctx.hehi; have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hscr := ctx.hscr
  have hScrBig : ctx.scrOff.toNat + 4 < 2 ^ 60 := by unfold ruqOutHdrWords at hscr; omega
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
        (by simp only [List.length_append, List.length_cons, List.length_nil, hwl, hwTL]; omega)
        (by rw [← hj]; exact sep_cast hm' (by fperm)) (fun h => Bool.noConfusion h)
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
    · have hmEq : m.toNat = ctx.mBV.toNat := by omega
      sym =>
        fsteps_nogrp
        ftactic =>
          have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat := hCert.2.2.2.2.2.1
          have hHdrN : wN.getD 4 0#64 = eRef ∧ wN.getD 5 0#64 = zLo ∧ wN.getD 6 0#64 = zHi ∧
              f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
              0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws wN :=
            ⟨by rw [hPreN 4 (by omega)]; exact hHdr.1,
             by rw [hPreN 5 (by omega)]; exact hHdr.2.1,
             by rw [hPreN 6 (by omega)]; exact hHdr.2.2.1,
             hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.1,
             hHdr.2.2.2.2.2.2.2.1,
             ebicValid_of_prefix_eq hHdr.2.2.2.2.2.2.2.2 (hPreN 4 (by omega))
               (fun k hk => hPreN _ (by
                 have := congrArg BitVec.toNat ctx.hmEq; unfold ruqOutHdrWords; omega))
               (fun k hk => hPreN _ (by
                 have := congrArg BitVec.toNat ctx.hmEq; unfold ruqOutHdrWords; omega))
               hbestLt⟩
          exact bp_pass3_zero_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivHi ctx
            hwNL hwTL hmm hHdrN
            (fun k hk => by
              have h := hNorm ⟨k, hk⟩ (by omega)
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
            ⟨uLo, uHi, fun k => by
              rw [hPreN _ (by unfold ruqOutHdrWords; omega), hPreN _ (by omega)]
              exact (hU k).2.2, hZLoLe, hZHiGe, fun k => (hNorm k (by omega)).2.2.2.2.2.2⟩
            hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := by omega
      have hwloLt : m.toNat + ctx.wloOff.toNat < wN.length := by rw [hwNL]; omega
      have hwhiLt : m.toNat + ctx.whiOff.toNat < wN.length := by rw [hwNL]; omega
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
            rw [bp_getElem_eq_getD_eq wN hwloLt (j := ctx.wloOff.toNat + m.toNat) (by omega),
              hUnM.1] at hdivL
            rw [bp_getElem_eq_getD_eq wN hwhiLt (j := ctx.whiOff.toNat + m.toNat) (by omega),
              hUnM.2] at hdivH
            refine wp_join_let _ _ (fun (wl1, ()) m' =>
              m' = mm ∧ f64IsFinite wl1 = true ∧ 0 ≤ f64ValRat wl1 ∧
              f64ValRat wl1 ≤ uLo ⟨m.toNat, hmLt⟩ / f64ValRat zHi) ?_ ?_
            · intro Js1 hJs1
              sym =>
                fsteps_nogrp
                · tactic => exact hJs1 _ mm ⟨rfl, f64IsFinite_zero_c,
                    by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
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
                        exact hJs2 _ mm ⟨rfl, f64IsFinite_one_c,
                          by change 0 ≤ f64ValRat 0x3FF0000000000000#64; rw [f64ValRat_one]; grind,
                          by change f64ValRat 0x3FF0000000000000#64 ≤ 1; rw [f64ValRat_one]
                             exact Rat.le_refl,
                          by change f64ValRat 0x3FF0000000000000#64 ≤ _; rw [f64ValRat_one]; grind⟩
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
                            exact hJs3 _ mm ⟨rfl, f64IsFinite_zero_c,
                              by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                              by change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero]; grind⟩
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
                                by
                                  change 0 ≤ f64ValRat 0x3FF0000000000000#64
                                  rw [f64ValRat_one]; grind,
                                by change f64ValRat 0x3FF0000000000000#64 ≤ 1; rw [f64ValRat_one]
                                   exact Rat.le_refl, Or.inl f64ValRat_one⟩
                            · tactic =>
                                have hle1 : f64ValRat wh1 ≤ 1 := by
                                  have h := fcmpLeaf_gt_false_le hwh1F f64IsFinite_one_c
                                    (by assumption)
                                  rwa [f64ValRat_one] at h
                                exact hJs4 _ mm ⟨rfl, hwh1F, hwh10, hle1, Or.inr hwh1Ge⟩
                        rintro ⟨wh2, ⟨⟩⟩ m' ⟨hm', hwh2F, hwh20, hwh21, hwh2Ge⟩; subst m'
                        refine bp_pass2_store_wp ctx hwNL hmLt hmm fun w2 m2 hw2Eq hw2L hm2 => ?_
                        dsimp only at hw2Eq
                        have hm1N := bp_bv_add1_toNat (a := m) (by omega)
                        refine ih (m + (1 : BitVec 64), ()) m2 (by dsimp only; rw [hm1N]; omega) ?_
                        dsimp only
                        refine ⟨w2, hw2L, hm2, by rw [hm1N]; omega, fun idx hidx => ?_,
                          fun k hk => ?_, fun k hk => ?_⟩
                        · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                          exact hPreN idx hidx
                        · rw [hm1N] at hk; have := k.isLt
                          rw [hw2Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega),
                            bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                          exact hUnnorm k (by omega)
                        · rw [hm1N] at hk; have := k.isLt
                          by_cases hkm : k.val = m.toNat
                          · have hkEq : k = ⟨m.toNat, hmLt⟩ := Fin.ext hkm
                            rw [hkEq, hw2Eq, bp_getD_set_ne _ _ (by omega),
                              bp_getD_set_eq _ _ (by rw [hwNL]; omega),
                              bp_getD_set_eq _ _ (by rw [List.length_set, hwNL]; omega)]
                            exact ⟨hwl2F, hwl20, hwl21, hwh2F, hwh20, hwh21, hwl2Le, hwh2Ge⟩
                          · rw [hw2Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega),
                              bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                            exact hNorm k (by omega)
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
      let ul := wP.getD (ctx.wloOff.toNat + k) 0#64
      let uh := wP.getD (ctx.whiOff.toNat + k) 0#64
      f64IsFinite ul = true ∧ f64IsFinite uh = true ∧
      ExpNegBracket
        ((1 / 2) * (f64ValRat (wM0.getD (ruqOutHdrWords + k) 0#64) - f64ValRat eRef))
        ((1 / 2) * (f64ValRat (wM0.getD (ctx.ehiOff.toNat + k) 0#64) - f64ValRat eRef))
        (f64ValRat ul) (f64ValRat uh))
    (hzLoI : f64IsFinite zLo = true → f64ValRat zLo ≤
      partSumQ (fun k => f64ValRat (wP.getD (ctx.wloOff.toNat + k) 0#64)) ctx.mBV.toNat)
    (hzHiI : f64IsFinite zHi = true →
      partSumQ (fun k => f64ValRat (wP.getD (ctx.whiOff.toNat + k) 0#64)) ctx.mBV.toNat ≤
        f64ValRat zHi)
    (hFail : Q (false, ()) mm)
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
    wp Γ Q X (bpPass1ExitSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.wloOff ctx.whiOff
      ctx.ploOff ctx.phiOff ctx.scrOff eRef zLo zHi) mm := by
  have hCert := ctx.hCertHdr; have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat :=
    hCert.2.2.2.2.2.1
  have hehi := ctx.hehi; have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hscr := ctx.hscr
  have hw5 : 5 < wP.length := by rw [hwPL, hscr]; unfold ruqOutHdrWords; omega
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
        have hw6 : 6 < w1.length := by rw [hw1L, hscr]; unfold ruqOutHdrWords; omega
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
        have hHdr2 : w2.getD 4 0#64 = eRef ∧ w2.getD 5 0#64 = zLo ∧ w2.getD 6 0#64 = zHi ∧
            f64IsFinite eRef = true ∧ f64IsFinite zLo = true ∧ f64IsFinite zHi = true ∧
            0 < f64ValRat zLo ∧ f64ValRat zLo ≤ f64ValRat zHi ∧ EbicValid pws cws w2 :=
          ⟨by
             rw [hw2Ne56 4 (by omega) (by omega),
               hPreP 4 (by rw [hwlo]; unfold ruqOutHdrWords; omega), heRefEq],
           by rw [hw2Eq, bp_getD_set_ne _ _ (by omega), hw1Eq, bp_getD_set_eq _ _ hw5],
           by rw [hw2Eq, bp_getD_set_eq _ _ hw6],
           heRefF, hzLoF, hzHiF, hzLoPos, hzLe,
           ebicValid_of_prefix_eq hEb0
             (by
               rw [hw2Ne56 4 (by omega) (by omega),
                 hPreP 4 (by rw [hwlo]; unfold ruqOutHdrWords; omega)])
             (fun k hk => by
               rw [hw2Ne56 _ (by unfold ruqOutHdrWords; omega) (by unfold ruqOutHdrWords; omega),
                 hPreP _ (by rw [hwlo, ctx.hmEq]; unfold ruqOutHdrWords; omega)])
             (fun k hk => by
               rw [hw2Ne56 _ (by unfold ruqOutHdrWords; omega) (by unfold ruqOutHdrWords; omega),
                 hPreP _ (by rw [hwlo, ctx.hmEq]; unfold ruqOutHdrWords; omega)])
             hbestLt⟩
        have hU2 : ∀ k : Fin ctx.mBV.toNat,
            let ul := w2.getD (ctx.wloOff.toNat + k.val) 0#64
            let uh := w2.getD (ctx.whiOff.toNat + k.val) 0#64
            f64IsFinite ul = true ∧ f64IsFinite uh = true ∧
            ExpNegBracket
              ((1 / 2) * (f64ValRat (w2.getD (ruqOutHdrWords + k.val) 0#64) - f64ValRat eRef))
              ((1 / 2) * (f64ValRat (w2.getD (ctx.ehiOff.toNat + k.val) 0#64) - f64ValRat eRef))
              (f64ValRat ul) (f64ValRat uh) := fun k => by
          rw [hw2Ne56 _ (by rw [hwlo]; unfold ruqOutHdrWords; omega)
              (by rw [hwlo]; unfold ruqOutHdrWords; omega),
            hw2Ne56 _ (by rw [hwhi]; unfold ruqOutHdrWords; omega)
              (by rw [hwhi]; unfold ruqOutHdrWords; omega),
            hw2Ne56 _ (by unfold ruqOutHdrWords; omega) (by unfold ruqOutHdrWords; omega),
            hw2Ne56 _ (by rw [hehi]; unfold ruqOutHdrWords; omega)
              (by rw [hehi]; unfold ruqOutHdrWords; omega),
            hPreP (ruqOutHdrWords + k.val) (by rw [hwlo]; unfold ruqOutHdrWords; omega),
            hPreP (ctx.ehiOff.toNat + k.val) (by rw [hwlo, hehi]; unfold ruqOutHdrWords; omega)]
          exact hUP k.val k.isLt
        have hZLo2 : f64ValRat zLo ≤ finSum (fun k : Fin ctx.mBV.toNat =>
            f64ValRat (w2.getD (ctx.wloOff.toNat + k.val) 0#64)) := by
          rw [← partSumQ_eq_finSum]
          have hEq : partSumQ (fun j => if h : j < ctx.mBV.toNat then
              f64ValRat (w2.getD (ctx.wloOff.toNat + j) 0#64) else 0) ctx.mBV.toNat =
              partSumQ (fun k => f64ValRat (wP.getD (ctx.wloOff.toNat + k) 0#64)) ctx.mBV.toNat :=
            partSumQ_congr ctx.mBV.toNat fun j hj => by
              simp only [hj, ↓reduceDIte]
              rw [hw2Ne56 _ (by rw [hwlo]; unfold ruqOutHdrWords; omega)
                (by rw [hwlo]; unfold ruqOutHdrWords; omega)]
          rw [hEq]; exact hzLoI hzLoF
        have hZHi2 : finSum (fun k : Fin ctx.mBV.toNat =>
            f64ValRat (w2.getD (ctx.whiOff.toNat + k.val) 0#64)) ≤ f64ValRat zHi := by
          rw [← partSumQ_eq_finSum]
          have hEq : partSumQ (fun j => if h : j < ctx.mBV.toNat then
              f64ValRat (w2.getD (ctx.whiOff.toNat + j) 0#64) else 0) ctx.mBV.toNat =
              partSumQ (fun k => f64ValRat (wP.getD (ctx.whiOff.toNat + k) 0#64)) ctx.mBV.toNat :=
            partSumQ_congr ctx.mBV.toNat fun j hj => by
              simp only [hj, ↓reduceDIte]
              rw [hw2Ne56 _ (by rw [hwhi]; unfold ruqOutHdrWords; omega)
                (by rw [hwhi]; unfold ruqOutHdrWords; omega)]
          rw [hEq]; exact hzHiI hzHiF
        exact bp_pass2_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivLo hDivHi
          ctx hw2L hwTL hm2 hHdr2 hU2 hZLo2 hZHi2 hPost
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
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hwlo := ctx.hwlo; have hwhi := ctx.hwhi; have hscr := ctx.hscr
  unfold ruqOutHdrWords at hwlo hwhi hscr
  let i1 : BitVec 64 := ctx.wloOff + m
  let i2 : BitVec 64 := ctx.whiOff + m
  have hi1N : i1.toNat = ctx.wloOff.toNat + m.toNat := bp_bv_add_toNat_small (by omega)
  have hi2N : i2.toNat = ctx.whiOff.toNat + m.toNat := bp_bv_add_toNat_small (by omega)
  have hi12 : i1.toNat < i2.toNat := by omega
  have hi2Lt : i2.toNat < wP.length := by rw [hwPL]; omega
  have hi2Big : i2.toNat + 1 < 2 ^ 60 := by omega
  have hSp2 := array64_split2_cells workPtr i1 i2 wP hi12 hi2Lt hi2Big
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
    rw [hSp2] at hmm; exact sep_cast hmm (by fperm)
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
        have hwP'L : wP'.length = ctx.scrOff.toNat := by simp [wP', hwPL]
        have hRej := array64_join2_cells workPtr i1 i2 (wP.take i1.toNat)
          ((wP.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1))
          (wP.drop (i2.toNat + 1)) uLoM uHiM
          (by rw [List.length_take]; omega)
          (by rw [List.length_take, List.length_drop]; omega) hi12 hi2Big
        rw [list_split2_set wP uLoM uHiM hi12 hi2Lt] at hRej
        have hmeRej : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wP' ⋆
            cell64 (workPtr + ctx.scrOff * 8#64) s0 ⋆
            cell64 (workPtr + (ctx.scrOff + 1#64) * 8#64) s1 ⋆
            cell64 (workPtr + (ctx.scrOff + 2#64) * 8#64) s2 ⋆
            cell64 (workPtr + (ctx.scrOff + 3#64) * 8#64) s3 ⋆
            array64 (workPtr + (ctx.scrOff + 4#64) * 8#64) wTail ⋆ R) me := by
          dsimp only [wP']; rw [← hRej]; exact sep_cast (by assumption) (by fperm)
        exact hNext zLo' zHi' uLoM uHiM wP' me (by dsimp only [wP']; rw [hi1N, hi2N])
          hwP'L hmeRej huLoF huHiF hExpWeak
          (fun hf => by obtain ⟨h1, _, h3⟩ := hzLo' hf; exact ⟨h1, h3⟩)
          (fun hf => by obtain ⟨h1, _, h3⟩ := hzHi' hf; exact ⟨h1, h3⟩)
    · tactic =>
        let wP' := (wP.set i1.toNat uLoM).set i2.toNat uHiM
        have hRej := array64_join2_cells workPtr i1 i2 (wP.take i1.toNat)
          ((wP.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1))
          (wP.drop (i2.toNat + 1)) uLoM uHiM
          (by rw [List.length_take]; omega)
          (by rw [List.length_take, List.length_drop]; omega) hi12 hi2Big
        rw [list_split2_set wP uLoM uHiM hi12 hi2Lt] at hRej
        exact hFail wP' me (by simp [wP', hwPL])
          (by dsimp only [wP']; rw [← hRej]; exact sep_cast (by assumption) (by fperm))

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
    wp Γ Q X (bpPass1LoopSub certPtr workPtr ctx.nRawBV ctx.ncBV ctx.kcBV ctx.flagsBV ctx.nEffBV
      ctx.gammaBV ctx.unseenBV ctx.kMinBV ctx.mBV ctx.dkOff ctx.dcsetOff ctx.ehiOff ctx.wloOff
      ctx.whiOff ctx.ploOff ctx.phiOff ctx.scrOff eRef) mem := by
  have hPool := ctx.hPoolHdr; have hCert := ctx.hCertHdr
  have hncM : ctx.ncBV.toNat ≤ 65536 := by rw [ctx.hncEq]; exact hPool.2.2.2.2.2.2.2.2.1
  have hmM : ctx.mBV.toNat ≤ 4096 := by
    rw [ctx.hmEq]; have := hCert.2.2.2.2.1; have := hPool.2.2.2.2.2.2.2.2.2.2.1
    unfold ruqMaxPool at this; omega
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
          let ul := wP.getD (ctx.wloOff.toNat + k) 0#64
          let uh := wP.getD (ctx.whiOff.toNat + k) 0#64
          f64IsFinite ul = true ∧ f64IsFinite uh = true ∧
          ExpNegBracket
            ((1 / 2) * (f64ValRat (wM0.getD (ruqOutHdrWords + k) 0#64) - f64ValRat eRef))
            ((1 / 2) * (f64ValRat (wM0.getD (ctx.ehiOff.toNat + k) 0#64) - f64ValRat eRef))
            (f64ValRat ul) (f64ValRat uh)) ∧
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
    · have hmEqN : m.toNat = ctx.mBV.toNat := by omega
      sym =>
        fstep
        fstep
        ftactic =>
          rw [hmEqN] at hUP hzLoI hzHiI
          exact bp_pass1_exit_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hDivLo hDivHi
            ctx hwPL hwTL hmm heRefEq heRefF hEb0 hPreP hUP hzLoI hzHiI
            (hFail wP mm hwPL hmm) hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := by omega
      have heloLt : m.toNat + 8 < wP.length := by rw [hwPL, hscr]; unfold ruqOutHdrWords; omega
      have hehiLt : m.toNat + ctx.ehiOff.toNat < wP.length := by
        rw [hwPL, hscr, hehi]; unfold ruqOutHdrWords; omega
      have hEbM := hEb0.2 m.toNat (by rw [← ctx.hmEq]; exact hmLt)
      have hElEq : wP[m.toNat + 8]'heloLt = wM0.getD (ruqOutHdrWords + m.toNat) 0#64 := by
        rw [bp_getElem_eq_getD_eq wP heloLt (j := ruqOutHdrWords + m.toNat)
          (by unfold ruqOutHdrWords; omega),
          hPreP _ (by rw [hwlo]; unfold ruqOutHdrWords; omega)]
      have hEhEq : wP[m.toNat + ctx.ehiOff.toNat]'hehiLt =
          wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64 := by
        rw [bp_getElem_eq_getD_eq wP hehiLt (j := ctx.ehiOff.toNat + m.toNat) (by omega),
          hPreP _ (by rw [hwlo, hehi]; unfold ruqOutHdrWords; omega)]
      have hElGeRef : f64ValRat eRef ≤ f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) := by
        rw [heRefEq]; exact hEbM.2.2.1
      have hElLeEh : f64ValRat (wM0.getD (ruqOutHdrWords + m.toNat) 0#64) ≤
          f64ValRat (wM0.getD (ctx.ehiOff.toNat + m.toNat) 0#64) := by
        have h := hEbM.2.2.2.1
        simpa only [show ctx.ehiOff.toNat + m.toNat =
          ruqOutHdrWords + (cws.getD 2 0#64).toNat + m.toNat by rw [hehi, ctx.hmEq]] using h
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
                  ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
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
                      ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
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
                  unfold ruqOutHdrWords at hwlo hwhi hscr
                  have hm1N := bp_bv_add1_toNat (a := m) (by omega)
                  refine ih (zLo', zHi', m + (1 : BitVec 64), ()) me
                    (by dsimp only; rw [hm1N]; omega) ?_
                  dsimp only
                  refine ⟨wP', hwP'L, hmeRej, by rw [hm1N]; omega, fun idx hidx => ?_,
                    fun k hk => ?_, fun hf => ?_, fun hf => ?_⟩
                  · rw [hwP'Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                    exact hPreP idx hidx
                  · rw [hm1N] at hk
                    by_cases hkm : k = m.toNat
                    · subst hkm
                      rw [hwP'Eq, bp_getD_set_ne _ _ (by omega),
                        bp_getD_set_eq _ _ (by rw [hwPL]; omega),
                        bp_getD_set_eq _ _ (by rw [List.length_set, hwPL]; omega)]
                      exact ⟨huLoF, huHiF, hExpWeak⟩
                    · rw [hwP'Eq, bp_getD_set_ne _ _ (by omega),
                        bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega),
                        bp_getD_set_ne _ _ (by omega)]
                      exact hUP k (by omega)
                  · obtain ⟨hzF0, hadd⟩ := hzLo' hf
                    have hprev := hzLoI hzF0
                    rw [hm1N, partSumQ_succ]
                    have hcongr := partSumQ_congr m.toNat
                      (f := fun k => f64ValRat (wP'.getD (ctx.wloOff.toNat + k) 0#64))
                      (g := fun k => f64ValRat (wP.getD (ctx.wloOff.toNat + k) 0#64))
                      fun k hk => by
                        rw [hwP'Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                    have hcur : wP'.getD (ctx.wloOff.toNat + m.toNat) 0#64 = uLoM := by
                      rw [hwP'Eq, bp_getD_set_ne _ _ (by omega),
                        bp_getD_set_eq _ _ (by rw [hwPL]; omega)]
                    rw [hcongr, hcur]; grind
                  · obtain ⟨hzF0, hadd⟩ := hzHi' hf
                    have hprev := hzHiI hzF0
                    rw [hm1N, partSumQ_succ]
                    have hcongr := partSumQ_congr m.toNat
                      (f := fun k => f64ValRat (wP'.getD (ctx.whiOff.toNat + k) 0#64))
                      (g := fun k => f64ValRat (wP.getD (ctx.whiOff.toNat + k) 0#64))
                      fun k hk => by
                        rw [hwP'Eq, bp_getD_set_ne _ _ (by omega), bp_getD_set_ne _ _ (by omega)]
                    have hcur : wP'.getD (ctx.whiOff.toNat + m.toNat) 0#64 = uHiM := by
                      rw [hwP'Eq, bp_getD_set_eq _ _ (by rw [List.length_set, hwPL]; omega)]
                    rw [hcongr, hcur]; grind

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
  have hp12' : 12 ≤ pws.length := hPoolHdr.1
  have hc8' : 8 ≤ cws.length := hCertHdr.1
  have hncM : (pws.getD 4 0#64).toNat ≤ 65536 := hPoolHdr.2.2.2.2.2.2.2.2.1
  have hnpM : (pws.getD 5 0#64).toNat ≤ 4096 := hPoolHdr.2.2.2.2.2.2.2.2.2.2.1
  have hm1 : 1 ≤ (cws.getD 2 0#64).toNat := hCertHdr.2.2.2.1
  have hmNP : (cws.getD 2 0#64).toNat ≤ (pws.getD 5 0#64).toNat := hCertHdr.2.2.2.2.1
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  let nRawBV := pws[2]'(by omega); let ncBV := pws[4]'(by omega)
  let npBV := pws[5]'(by omega); let kcBV := pws[6]'(by omega)
  let flagsBV := pws[7]'(by omega); let nEffBV := pws[8]'(by omega)
  let gammaBV := pws[9]'(by omega); let unseenBV := pws[10]'(by omega)
  let kMinBV := pws[11]'(by omega); let mBV := cws[2]'(by omega)
  have hnRawEq : nRawBV = pws.getD 2 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hncEq : ncBV = pws.getD 4 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hnpEq : npBV = pws.getD 5 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hkcEq : kcBV = pws.getD 6 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hflEq : flagsBV = pws.getD 7 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hnEffEq : nEffBV = pws.getD 8 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hgamEq : gammaBV = pws.getD 9 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hunEq : unseenBV = pws.getD 10 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hkMinEq : kMinBV = pws.getD 11 0#64 := bp_getElem_eq_getD_eq pws _ rfl
  have hmEq : mBV = cws.getD 2 0#64 := bp_getElem_eq_getD_eq cws _ rfl
  have hncM' : ncBV.toNat ≤ 65536 := by rw [hncEq]; exact hncM
  have hnpM' : npBV.toNat ≤ 4096 := by rw [hnpEq]; exact hnpM
  have hm1' : 1 ≤ mBV.toNat := by rw [hmEq]; exact hm1
  have hmNP' : mBV.toNat ≤ npBV.toNat := by rw [hmEq, hnpEq]; exact hmNP
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  have h2m : ((2 : BitVec 64) * mBV).toNat = 2 * mBV.toNat := by
    rw [BitVec.toNat_mul, h2, Nat.mod_eq_of_lt (by omega)]
  have hdk : ((8 : BitVec 64) + npBV + (2 : BitVec 64) * mBV).toNat =
      ruqCertHdrWords + npBV.toNat + 2 * mBV.toNat := by
    have h1 : ((8 : BitVec 64) + npBV).toNat = 8 + npBV.toNat := bp_bv_add_toNat_small (by omega)
    rw [bp_bv_add_toNat_small (by rw [h1, h2m]; omega), h1, h2m]; rfl
  have hdcset : ((8 : BitVec 64) + npBV + (2 : BitVec 64) * mBV + mBV).toNat =
      ruqCertHdrWords + npBV.toNat + 3 * mBV.toNat := by
    rw [bp_bv_add_toNat_small (by rw [hdk]; unfold ruqCertHdrWords; omega), hdk]; omega
  have hehi : ((8 : BitVec 64) + mBV).toNat = ruqOutHdrWords + mBV.toNat := by
    rw [bp_bv_add_toNat_small (by omega), h8]; rfl
  have hwlo : ((8 : BitVec 64) + mBV + mBV).toNat = ruqOutHdrWords + 2 * mBV.toNat := by
    rw [bp_bv_add_toNat_small (by rw [hehi]; unfold ruqOutHdrWords; omega), hehi]; omega
  have hwhi : ((8 : BitVec 64) + mBV + mBV + mBV).toNat = ruqOutHdrWords + 3 * mBV.toNat := by
    rw [bp_bv_add_toNat_small (by rw [hwlo]; unfold ruqOutHdrWords; omega), hwlo]; omega
  have hplo : ((8 : BitVec 64) + mBV + mBV + mBV + mBV).toNat = ruqOutHdrWords + 4 * mBV.toNat := by
    rw [bp_bv_add_toNat_small (by rw [hwhi]; unfold ruqOutHdrWords; omega), hwhi]; omega
  have hphi : ((8 : BitVec 64) + mBV + mBV + mBV + mBV + ncBV).toNat =
      ruqOutHdrWords + 4 * mBV.toNat + ncBV.toNat := by
    rw [bp_bv_add_toNat_small (by rw [hplo]; unfold ruqOutHdrWords; omega), hplo]
  have hscr : ((8 : BitVec 64) + mBV + mBV + mBV + mBV + ncBV + ncBV).toNat =
      ruqOutHdrWords + 4 * mBV.toNat + 2 * ncBV.toNat := by
    rw [bp_bv_add_toNat_small (by rw [hphi]; unfold ruqOutHdrWords; omega), hphi]; omega
  let scrOffBV : BitVec 64 := 8 + mBV + mBV + mBV + mBV + ncBV + ncBV
  have hscrFit : scrOffBV.toNat + 4 ≤ wws.length := by
    dsimp only [scrOffBV]; rw [hscr, hmEq, hncEq]; exact hwFit0
  have hScrBig : scrOffBV.toNat + 4 < 2 ^ 60 := by
    dsimp only [scrOffBV]; rw [hscr]; unfold ruqOutHdrWords; omega
  have hSplit := bp_array64_split_scr4 workPtr scrOffBV wws hscrFit hScrBig
  have hMemSplit : (array64 poolPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr (wws.take scrOffBV.toNat) ⋆
      cell64 (workPtr + scrOffBV * 8#64) (wws.getD scrOffBV.toNat 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 1#64) * 8#64) (wws.getD (scrOffBV.toNat + 1) 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 2#64) * 8#64) (wws.getD (scrOffBV.toNat + 2) 0#64) ⋆
      cell64 (workPtr + (scrOffBV + 3#64) * 8#64) (wws.getD (scrOffBV.toNat + 3) 0#64) ⋆
      array64 (workPtr + (scrOffBV + 4#64) * 8#64) (wws.drop (scrOffBV.toNat + 4)) ⋆ R) mem := by
    rw [hSplit] at hMem; exact sep_cast hMem (by fperm)
  clear hMem
  let wM0 := wws.take scrOffBV.toNat; let wTail := wws.drop (scrOffBV.toNat + 4)
  let s0 := wws.getD scrOffBV.toNat 0#64; let s1 := wws.getD (scrOffBV.toNat + 1) 0#64
  let s2 := wws.getD (scrOffBV.toNat + 2) 0#64; let s3 := wws.getD (scrOffBV.toNat + 3) 0#64
  have hwML0 : wM0.length = scrOffBV.toNat := by simp [wM0]; omega
  have hwTL : wTail.length = wws.length - (scrOffBV.toNat + 4) := by simp [wTail]
  have hwM0Get : ∀ idx < scrOffBV.toNat, wM0.getD idx 0#64 = wws.getD idx 0#64 := fun idx hidx => by
    dsimp only [wM0]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hidx]
  have hbestLt : (cws.getD 3 0#64).toNat < (cws.getD 2 0#64).toNat := hCertHdr.2.2.2.2.2.1
  have hEb0 : EbicValid pws cws wM0 := ebicValid_of_prefix_eq hEbic
    (hwM0Get 4 (by dsimp only [scrOffBV]; rw [hscr]; unfold ruqOutHdrWords; omega))
    (fun k hk => hwM0Get _ (by
      dsimp only [scrOffBV]; rw [hscr, hmEq]; unfold ruqOutHdrWords; omega))
    (fun k hk => hwM0Get _ (by
      dsimp only [scrOffBV]; rw [hscr, hmEq]; unfold ruqOutHdrWords; omega))
    hbestLt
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
        (by simp only [List.length_append, List.length_cons, List.length_nil, hwl, hwTL]; omega)
        (by rw [← hj]; exact sep_cast hm' (by fperm)) (fun h => Bool.noConfusion h)
  let ctx : BpCtx pws cws wws.length :=
    ⟨nRawBV, ncBV, npBV, kcBV, flagsBV, nEffBV, gammaBV, unseenBV, kMinBV, mBV,
      8 + npBV + 2 * mBV, 8 + npBV + 2 * mBV + mBV, 8 + mBV, 8 + mBV + mBV,
      8 + mBV + mBV + mBV, 8 + mBV + mBV + mBV + mBV, 8 + mBV + mBV + mBV + mBV + ncBV,
      scrOffBV, hnRawEq, hncEq, hnpEq, hkcEq, hflEq, hnEffEq, hgamEq, hunEq, hkMinEq, hmEq,
      hdk, hdcset, hehi, hwlo, hwhi, hplo, hphi, hscr, hPoolHdr, hCertHdr, hDedup, hscrFit⟩
  have hw4 : 4 < wM0.length := by
    rw [hwML0]; dsimp only [scrOffBV]; rw [hscr]; unfold ruqOutHdrWords; omega
  unfold Func.wp ruq_check_boltzmann_pips_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have heRefEq : wM0[4]'hw4 = wM0.getD 4 0#64 := bp_getElem_eq_getD_eq wM0 hw4 rfl
      have heRefF : f64IsFinite (wM0[4]'hw4) = true := by rw [heRefEq]; exact hEb0.1
      exact bp_pass1_loop_wp hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi
        ctx hwML0 hwTL hMemSplit heRefEq heRefF hEb0 hFail hPost

#assert_std3 ruq_check_boltzmann_pips_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPips
