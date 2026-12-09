/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 0 WP Proofs: `lia_branch_fast` & `lia_unsat_fast` (`GrindCheckers.Cutsat.ProofsFastBranch`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`) branch-and-bound split and refutation/pop rules:
- `lia_branch_fast_wp` (`OP_BRANCH`)
- `lia_unsat_fast_wp` (`OP_UNSAT`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers for Branch Stack & Contradiction Checks -/

private theorem decodeFastFrame_set_other (bs : List (BitVec 64))
    (nVars stride j idx : Nat) (val : BitVec 64) (hstr : stride = nVars + 3)
    (hout : idx < j * (stride + 1) ∨ (j + 1) * (stride + 1) ≤ idx) :
    decodeFastFrame (bs.set idx val) nVars stride j = decodeFastFrame bs nVars stride j := by
  unfold decodeFastFrame
  have hget : ∀ k, k < stride + 1 →
      (bs.set idx val).getD (j * (stride + 1) + k) 0#64 = bs.getD (j * (stride + 1) + k) 0#64 := by
    intro k hk
    apply getD0_set_ne
    rcases hout with h1 | h2
    · omega
    · rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  dsimp only; rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]; congr 2
  apply List.map_congr_left; intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  exact congrArg BitVec.toInt (Nat.add_assoc (j * (stride + 1)) 4 v ▸ hget (4 + v) (by omega))

private theorem bv64_pos_of_ne0 {c : BitVec 64} (hne0 : c ≠ 0#64) : 0 < c.toNat :=
  Nat.pos_of_ne_zero fun h0 => hne0 (BitVec.eq_of_toNat_eq h0)

private theorem bv64_sub1_toNat {x : BitVec 64} (hpos : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hlt := x.isLt; rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = _; omega

private theorem bv64_toInt_pos_of_ne_zero_msb0 (c : BitVec 64)
    (hne0 : c ≠ 0#64) (hmsb : c >>> 63#64 = 0#64) : 0 < c.toInt := by
  have hlt : c.toNat < 2 ^ 63 := by
    have h : (c >>> (63 : Nat)).toNat = 0 := congrArg BitVec.toNat hmsb
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; omega
  rw [bv64_toInt_of_lt_pow63 c hlt]; exact Int.ofNat_lt.mpr (bv64_pos_of_ne0 hne0)

private theorem bv64_toInt_ne_zero_of_ne (c : BitVec 64)
    (hneMin : c ≠ 0x8000000000000000#64) (hne0 : c ≠ 0#64) : c.toInt ≠ 0 := by
  have ⟨h01, _, hint⟩ := bv64_signed_mag c hneMin
  have hpos := bv64_pos_of_ne0 hne0
  rw [hint]
  rcases h01 with h0 | h1
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
    intro h; exact absurd (Int.ofNat.inj h) (Nat.ne_of_gt hpos)
  · have hne1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hlt := c.isLt
    have hsubPos : 0 < (0#64 - c).toNat := by
      rw [BitVec.toNat_sub]; change 0 < (2 ^ 64 - c.toNat + 0) % 2 ^ 64; omega
    simp only [h1, hne1, ne_eq, not_false_eq_true, ↓reduceIte]
    intro h; have h0' : Int.ofNat (0#64 - c).toNat = 0 := by omega
    exact absurd (Int.ofNat.inj h0') (Nat.ne_of_gt hsubPos)

private theorem bv64_not_dvd_of_umod_ne (c d : BitVec 64)
    (hneMin : c ≠ 0x8000000000000000#64) (_hdPos : 0 < d.toNat)
    (hmod : (if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c) % d ≠ 0#64) :
    ¬ (Int.ofNat d.toNat ∣ c.toInt) := by
  have ⟨h01, _, hint⟩ := bv64_signed_mag c hneMin
  let mag := if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c
  have hmodN : mag.toNat % d.toNat ≠ 0 := fun h0 =>
    hmod (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_umod]; exact h0))
  have hnotDvdN : ¬ (d.toNat ∣ mag.toNat) := fun hd => hmodN (Nat.mod_eq_zero_of_dvd hd)
  intro hdvd; rw [hint] at hdvd
  rcases h01 with h0 | h1
  · have hmag : (if (0#64 : BitVec 64) ≠ 0#64 then 0#64 - c else c) = mag := by
      simp only [mag, h0, ne_eq, not_true_eq_false, ↓reduceIte]
    simp only [h0, ↓reduceIte, hmag] at hdvd; exact hnotDvdN (Int.ofNat_dvd.mp hdvd)
  · have hne1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hmag : (if (1#64 : BitVec 64) ≠ 0#64 then 0#64 - c else c) = mag := by
      simp only [mag, h1, ne_eq, hne1, not_false_eq_true, ↓reduceIte]
    simp only [h1, hne1, ↓reduceIte, hmag] at hdvd
    exact hnotDvdN (Int.ofNat_dvd.mp (Int.dvd_neg.mp hdvd))

private theorem decodeFastFact_set_ge_slot (fs : List (BitVec 64))
    (nVars stride nFacts off : Nat) (v : BitVec 64) (hstr : stride = nVars + 3)
    (hge : nFacts * stride ≤ off) :
    ∀ idx, idx < nFacts →
      decodeFastFact (fs.set off v) nVars stride idx = decodeFastFact fs nVars stride idx := by
  intro idx hidx
  have hle : (idx + 1) * stride ≤ nFacts * stride := Nat.mul_le_mul_right stride hidx
  exact decodeFastFact_set_other fs nVars stride idx off v hstr (Or.inr (Nat.le_trans hle hge))

private theorem decodeFastFrame_set_ge_slot (bs : List (BitVec 64))
    (nVars stride sp off : Nat) (v : BitVec 64) (hstr : stride = nVars + 3)
    (hge : sp * (stride + 1) ≤ off) :
    ∀ idx, idx < sp →
      decodeFastFrame (bs.set off v) nVars stride idx = decodeFastFrame bs nVars stride idx := by
  intro idx hidx
  have hle : (idx + 1) * (stride + 1) ≤ sp * (stride + 1) := Nat.mul_le_mul_right _ hidx
  exact decodeFastFrame_set_other bs nVars stride idx off v hstr (Or.inr (Nat.le_trans hle hge))

private theorem bv64_bstack_mul_props (spBv strBv : BitVec 64) (sp maxDepth stride bsLen : Nat)
    (hmdLe : maxDepth ≤ 4096) (hstrLe : stride ≤ 65539) (hspLt : sp < maxDepth)
    (hbsLen : bsLen = maxDepth * (stride + 1)) (hspBv : spBv.toNat = sp)
    (hstrBv : strBv.toNat = stride) :
    (strBv + 1#64).toNat = stride + 1 ∧
    (spBv * (strBv + 1#64)).toNat = sp * (stride + 1) ∧
    sp * (stride + 1) + (stride + 1) ≤ bsLen ∧
    sp * (stride + 1) < 2 ^ 40 := by
  have hbstr : (strBv + 1#64).toNat = stride + 1 := by
    change (strBv + 1).toNat = stride + 1; rw [bv64_add1_toNat _ (by omega), hstrBv]
  have hbd : maxDepth * (stride + 1) < 2 ^ 35 := by
    have := Nat.mul_le_mul hmdLe (show stride + 1 ≤ 65540 by omega); omega
  have hm := mul_step_le (k := stride + 1) hspLt
  have hmul : (spBv * (strBv + 1#64)).toNat = sp * (stride + 1) := by
    rw [bv64_mul_toNat _ _ (by rw [hspBv, hbstr]; omega), hspBv, hbstr]
  exact ⟨hbstr, hmul, by omega, by omega⟩

/-! ## 2. `lia_branch_fast` Loop Helpers & WP Proof -/

private theorem lia_branch_fast_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fs0 fs3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {nVars nFacts stride : Nat} {nVarsBv dstBv cVal : BitVec 64}
    {exitExpr : Expr Val Cont [i64]}
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hdstEq : dstBv.toNat = nFacts * stride) (hdstBnd : nFacts * stride + stride ≤ fs0.length)
    (_hdstLt : nFacts * stride < 2 ^ 58) (hfs3Len : fs3.length = fs0.length)
    (hfs3Pre : ∀ idx, idx < nFacts →
      decodeFastFact fs3 nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hk0 : fs3.getD (nFacts * stride) 0#64 = 0#64)
    (hd0 : fs3.getD (nFacts * stride + 1) 0#64 = 0#64)
    (hc0 : fs3.getD (nFacts * stride + 2) 0#64 = cVal)
    (hm3 : (array64 facts fs3 ⋆ R) m3)
    (hExit : ∀ fsV mV, fsV.length = fs0.length →
      (array64 facts fsV ⋆ R) mV →
      (∀ idx, idx < nFacts →
        decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx) →
      fsV.getD (nFacts * stride) 0#64 = 0#64 →
      fsV.getD (nFacts * stride + 1) 0#64 = 0#64 →
      fsV.getD (nFacts * stride + 2) 0#64 = cVal →
      (∀ u, u < nVars → fsV.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jv => Blocks.cons (fun pv =>
          Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pc =>
          Expr.jnz (.var pc.fst)
            (Expr.let_ (opAdd (.var dstBv) (.imm 3)) fun d1 =>
            Expr.let_ (opAdd (.var d1.fst) (.var pv.fst)) fun d2 =>
            Expr.let_ (opMul (.var d2.fst) (.imm 8)) fun d3 =>
            Expr.let_ (opAdd (.var facts) (.var d3.fst)) fun d4 =>
            Expr.store (t := i64) (.imm 0) (.var d4.fst)
            (Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pvN =>
            Expr.jump Jv.fst (.var pvN.fst, ())))
            exitExpr) Blocks.nil)
        fun Jv => Expr.jump Jv.fst (.imm 0, ())) m3 := by
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    ∃ fsV : List (BitVec 64), fsV.length = fs0.length ∧ (array64 facts fsV ⋆ R) mV ∧
      v.toNat ≤ nVars ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
      fsV.getD (nFacts * stride) 0#64 = 0#64 ∧
      fsV.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
      fsV.getD (nFacts * stride + 2) 0#64 = cVal ∧
      ∀ u, u < v.toNat → fsV.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m3
      ⟨fs3, hfs3Len, hm3, Nat.zero_le _, hfs3Pre, hk0, hd0, hc0,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hfsVLen, hmV, hvLe, hVPre, hVk, hVd, hVc, hVNe⟩ hVRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hvLt0 => ?_) (fun hvGe => ?_)
  · have hvLt : v.toNat < nVars := hnvEq ▸ (by dsimp only at hvLt0; exact hvLt0)
    have hidx : dstBv.toNat + v.toNat + 3 = nFacts * stride + 3 + v.toNat := by wnf_omega
    have hv1 : (v + 1).toNat = v.toNat + 1 := bv64_add1_toNat v (by wnf_omega)
    clear hm3 hfs3Pre hk0 hd0 hc0 hfs3Len
    sym =>
      fsteps
      · tactic => rw [hv1]; wnf_omega
      · tactic =>
          rename_i m' fs' fs'Eq hfs' hm'
          have hfs'Eq : fs' = fsV.set (nFacts * stride + 3 + v.toNat) 0#64 := by rw [fs'Eq, hidx]
          refine ⟨fs', hfs'.trans hfsVLen, by framecalc, hv1 ▸ hvLt, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            rw [hfs'Eq, decodeFastFact_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx]
            exact hVPre idx hidx
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hVk
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hVd
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hVc
          · intro u hu; rw [hv1] at hu; rw [hfs'Eq]
            by_cases heq : u = v.toNat
            · subst heq; rw [getD0_set_self _ _ _ (by wnf_omega)]; decide
            · rw [getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hVNe u (by wnf_omega)
  · have hvEq : v.toNat = nVars :=
      Nat.le_antisymm hvLe (hnvEq ▸ (by dsimp only at hvGe; exact hvGe))
    exact hExit fsV mV hfsVLen hmV hVPre hVk hVd hVc (hvEq ▸ hVNe)

private theorem lia_branch_fast_term_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert facts : BitVec 64} {cs fs0 fsV : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts stride off0 : Nat} {nVarsBv dstBv cVal kVal offInit : BitVec 64}
    {exitExpr : BitVec 64 × BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hcsLt : cs.length < 2 ^ 58) (hnvEq : nVarsBv.toNat = nVars) (_hnvLe : nVars ≤ 65536)
    (hstrEq : stride = nVars + 3) (hdstEq : dstBv.toNat = nFacts * stride)
    (hdstBnd : nFacts * stride + stride ≤ fs0.length) (_hdstLt : nFacts * stride < 2 ^ 58)
    (hoffInit : offInit.toNat = off0 + 2) (_hkLe : kVal.toNat ≤ 0x0fffffff)
    (hoffEnd : off0 + 2 + 2 * kVal.toNat ≤ cs.length) (hfsVLen : fsV.length = fs0.length)
    (hVPre : ∀ idx, idx < nFacts →
      decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hVk : fsV.getD (nFacts * stride) 0#64 = 0#64)
    (hVd : fsV.getD (nFacts * stride + 1) 0#64 = 0#64)
    (hVc : fsV.getD (nFacts * stride + 2) 0#64 = cVal)
    (hVNe : ∀ u, u < nVars → fsV.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64)
    (hmV : (array64 cert cs ⋆ array64 facts fsV ⋆ R) mV)
    (hFail : ∀ fs' m', fs'.length = fs0.length →
      (array64 cert cs ⋆ array64 facts fs' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ (offEnd jEnd : BitVec 64) fsJ mJ,
      offEnd.toNat = off0 + 2 + 2 * kVal.toNat → fsJ.length = fs0.length →
      (array64 cert cs ⋆ array64 facts fsJ ⋆ R) mJ →
      (∀ idx, idx < nFacts →
        decodeFastFact fsJ nVars stride idx = decodeFastFact fs0 nVars stride idx) →
      fsJ.getD (nFacts * stride) 0#64 = 0#64 →
      fsJ.getD (nFacts * stride + 1) 0#64 = 0#64 →
      fsJ.getD (nFacts * stride + 2) 0#64 = cVal →
      (∀ u, u < nVars → fsJ.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64) →
      wp Γ Q X (exitExpr (offEnd, jEnd, ())) mJ) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Jj => Blocks.cons (fun p =>
          Expr.let_ (opCmp .ult (.var p.snd.fst) (.var kVal)) fun pc =>
          Expr.jnz (.var pc.fst)
            (eFastLoadTermStep cert facts dstBv nVarsBv p.fst p.snd.fst Jj.fst)
            (exitExpr p)) Blocks.nil)
        fun Jj => Expr.jump Jj.fst (.var offInit, .imm 0, ())) mV := by
  let I_j : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨offJ, j, ()⟩ mJ =>
    ∃ fsJ : List (BitVec 64), fsJ.length = fs0.length ∧
      (array64 cert cs ⋆ array64 facts fsJ ⋆ R) mJ ∧
      j.toNat ≤ kVal.toNat ∧ offJ.toNat = off0 + 2 + 2 * j.toNat ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fsJ nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
      fsJ.getD (nFacts * stride) 0#64 = 0#64 ∧
      fsJ.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
      fsJ.getD (nFacts * stride + 2) 0#64 = cVal ∧
      ∀ u, u < nVars → fsJ.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64
  refine wp_while_record_mem id (fun p => kVal.toNat - p.2.1.toNat) I_j
    (fun Jj hJj => hJj (offInit, 0#64, ()) mV
      ⟨fsV, hfsVLen, hmV, Nat.zero_le _, hoffInit, hVPre, hVk, hVd, hVc, hVNe⟩) ?_
  rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨fsJ, hfsJLen, hmJ, hjLe, hoffJ, hJPre, hJk, hJd, hJc, hJNe⟩ hJRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hjLt0 => ?_) (fun hjGe0 => ?_)
  · have hjLt : j.toNat < kVal.toNat := by dsimp only at hjLt0; exact hjLt0
    have hjBnd : offJ.toNat + 2 ≤ cs.length := by wnf_omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by wnf_omega)
    have ho2 : (offJ + 2).toNat = offJ.toNat + 2 := bv64_add_k_toNat offJ 2 (by wnf_omega)
    clear hmV hVPre hVk hVd hVc hVNe hfsVLen
    sym =>
      fsteps
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => rw [hj1]; wnf_omega
      · tactic =>
          rename_i hcVr _ _ m' fs' fs'Eq hfs' hm'
          let vr := cs[offJ.toNat]'(by wnf_omega)
          have hvrLt : vr.toNat < nVars := by dsimp only [vr]; wnf_omega
          have hvrBnd : nFacts * stride + 3 + vr.toNat < fsJ.length := by wnf_omega
          have hdv : dstBv.toNat + cs[offJ.toNat].toNat + 3 = nFacts * stride + 3 + vr.toNat := by
            dsimp only [vr]; wnf_omega
          have hget : fsJ[dstBv.toNat + cs[offJ.toNat].toNat + 3]'(by wnf_omega) =
              fsJ[nFacts * stride + 3 + vr.toNat]'hvrBnd := by congr 1
          have hsumNe : fsJ[nFacts * stride + 3 + vr.toNat]'hvrBnd +
              cs[offJ.toNat + 1]'(by wnf_omega) ≠ 0x8000000000000000#64 := by
            rw [← hget]; exact hc
          let sumVal := fsJ[nFacts * stride + 3 + vr.toNat]'hvrBnd +
              cs[offJ.toNat + 1]'(by wnf_omega)
          have hfs'Eq : fs' = fsJ.set (nFacts * stride + 3 + vr.toNat) sumVal := by
            rw [fs'Eq, hget, hdv]
          refine ⟨fs', hfs'.trans hfsJLen, by framecalc, hj1 ▸ hjLt,
            by rw [ho2, hj1, hoffJ]; wnf_omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            rw [hfs'Eq, decodeFastFact_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx]
            exact hJPre idx hidx
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hJk
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hJd
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hJc
          · intro u hu; rw [hfs'Eq]
            by_cases heq : u = vr.toNat
            · subst heq; rw [getD0_set_self _ _ _ hvrBnd]; exact hsumNe
            · rw [getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hJNe u hu
  · have hjEq : j.toNat = kVal.toNat := Nat.le_antisymm hjLe (by dsimp only at hjGe0; exact hjGe0)
    exact hExit offJ j fsJ mJ (hjEq ▸ hoffJ) hfsJLen hmJ hJPre hJk hJd hJc hJNe

private theorem lia_branch_fast_push_bstack {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms fs0 fsJ bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts sp maxDepth stride : Nat}
    {nVarsBv nfBv spBv strBv dstBv cVal offEnd : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hmdLe : maxDepth ≤ 4096) (hstrEq : stride = nVars + 3)
    (hnfLt : nFacts < maxFacts) (hspLt : sp < maxDepth)
    (hnfBv : nfBv = ms.getD 1 0#64) (hspBv : spBv = ms.getD 3 0#64)
    (hstrBv : strBv = ms.getD 5 0#64)
    (_hnfVal : nFacts = (ms.getD 1 0#64).toNat) (hspVal : sp = (ms.getD 3 0#64).toNat)
    (hstrVal : stride = (ms.getD 5 0#64).toNat)
    (hdstEq : dstBv.toNat = nFacts * stride)
    (hfsLen : fsJ.length = fs0.length) (hfs0Len : fs0.length = maxFacts * stride)
    (hbsLen : bs.length = maxDepth * (stride + 1))
    (hmJ : (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs ⋆ R) mJ)
    (hDone : ∀ (ms' bs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → bs'.length = bs.length →
      (array64 mPtr ms' ⋆ array64 facts fsJ ⋆ array64 bstack bs' ⋆ R) m' →
      ms' = ((ms.set 1 (ms.getD 1 0#64 + 1#64)).set 3 (ms.getD 3 0#64 + 1#64)).set 6 offEnd →
      (∀ idx, idx < sp →
        decodeFastFrame bs' nVars stride idx = decodeFastFrame bs nVars stride idx) →
      bs'.getD (sp * (stride + 1)) 0#64 = ms.getD 1 0#64 →
      bs'.getD (sp * (stride + 1) + 1) 0#64 = 0#64 →
      bs'.getD (sp * (stride + 1) + 2) 0#64 = 0#64 →
      bs'.getD (sp * (stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 →
      (∀ u, u < nVars → bs'.getD (sp * (stride + 1) + 4 + u) 0#64 =
        0#64 - fsJ.getD (nFacts * stride + 3 + u) 0#64) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (opAdd (.var strBv) (.imm 1)) fun bstr =>
      Expr.let_ (opMul (.var spBv) (.var bstr.fst)) fun bbase =>
      Expr.let_ (opMul (.var bbase.fst) (.imm 8)) fun b0a =>
      Expr.let_ (opAdd (.var bstack) (.var b0a.fst)) fun b0 =>
      Expr.store (t := i64) (.var nfBv) (.var b0.fst)
      (Expr.let_ (opAdd (.var bbase.fst) (.imm 1)) fun b1a =>
      Expr.let_ (opMul (.var b1a.fst) (.imm 8)) fun b1b =>
      Expr.let_ (opAdd (.var bstack) (.var b1b.fst)) fun b1 =>
      Expr.store (t := i64) (.imm 0) (.var b1.fst)
      (Expr.let_ (opAdd (.var bbase.fst) (.imm 2)) fun b2a =>
      Expr.let_ (opMul (.var b2a.fst) (.imm 8)) fun b2b =>
      Expr.let_ (opAdd (.var bstack) (.var b2b.fst)) fun b2 =>
      Expr.store (t := i64) (.imm 0) (.var b2.fst)
      (Expr.let_ (opAdd (.var bbase.fst) (.imm 3)) fun b3a =>
      Expr.let_ (opMul (.var b3a.fst) (.imm 8)) fun b3b =>
      Expr.let_ (opAdd (.var bstack) (.var b3b.fst)) fun b3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (.imm 0, .var cVal, ()) }
        fun nc =>
      Expr.let_ (opAdd (.var nc.fst) (.imm 1)) fun nc1 =>
      Expr.store (t := i64) (.var nc1.fst) (.var b3.fst)
      (Expr.group (sig := [[i64]])
        (fun J2 => Blocks.cons (fun pv2 =>
          Expr.let_ (opCmp .ult (.var pv2.fst) (.var nVarsBv)) fun pc =>
          Expr.jnz (.var pc.fst)
            (Expr.let_ (opAdd (.var bbase.fst) (.imm 4)) fun bd1 =>
            Expr.let_ (opAdd (.var bd1.fst) (.var pv2.fst)) fun bd2 =>
            Expr.let_ (opMul (.var bd2.fst) (.imm 8)) fun bd3 =>
            Expr.let_ (opAdd (.var bstack) (.var bd3.fst)) fun bd4 =>
            Expr.let_ (opAdd (.var dstBv) (.imm 3)) fun fd1 =>
            Expr.let_ (opAdd (.var fd1.fst) (.var pv2.fst)) fun fd2 =>
            Expr.let_ (opMul (.var fd2.fst) (.imm 8)) fun fd3 =>
            Expr.let_ (opAdd (.var facts) (.var fd3.fst)) fun fd4 =>
            Expr.load i64 (.var fd4.fst) fun ldF =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (.imm 0, .var ldF, ()) }
              fun negF =>
            Expr.store (t := i64) (.var negF.fst) (.var bd4.fst)
            (Expr.let_ (opAdd (.var pv2.fst) (.imm 1)) fun pvN =>
            Expr.jump J2.fst (.var pvN.fst, ())))
            (Expr.let_ (opMul (.imm 1) (.imm 8)) fun m1a =>
            Expr.let_ (opAdd (.var mPtr) (.var m1a.fst)) fun m1 =>
            Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
            Expr.store (t := i64) (.var nf1.fst) (.var m1.fst)
            (Expr.let_ (opMul (.imm 3) (.imm 8)) fun m3a =>
            Expr.let_ (opAdd (.var mPtr) (.var m3a.fst)) fun m3 =>
            Expr.let_ (opAdd (.var spBv) (.imm 1)) fun sp1 =>
            Expr.store (t := i64) (.var sp1.fst) (.var m3.fst)
            (Expr.let_ (opMul (.imm 6) (.imm 8)) fun m6a =>
            Expr.let_ (opAdd (.var mPtr) (.var m6a.fst)) fun m6 =>
            Expr.store (t := i64) (.var offEnd) (.var m6.fst)
            (Expr.ret (.imm (t := i64) 1, ())))))) Blocks.nil)
        fun J2 => Expr.jump J2.fst (.imm 0, ())))))) mJ := by
  have hdstBnd : nFacts * stride + stride ≤ fsJ.length :=
    hfsLen ▸ hfs0Len ▸ mul_step_le (k := stride) hnfLt
  have hdstLt : nFacts * stride < 2 ^ 40 := by
    have := Nat.mul_le_mul (show nFacts ≤ 65536 by wnf_omega) (show stride ≤ 65539 by wnf_omega)
    wnf_omega
  obtain ⟨_hbstrEq, hbbaseEq, _hbbaseBnd, _hbbaseLt⟩ :=
    bv64_bstack_mul_props spBv strBv sp maxDepth stride bs.length hmdLe (by wnf_omega) hspLt hbsLen
      (by rw [hspBv, hspVal]) (by rw [hstrBv, hstrVal])
  have hspStr : spBv.toNat + spBv.toNat * strBv.toNat = sp * (stride + 1) := by
    rw [hspVal, ← hspBv, hstrVal, ← hstrBv, Nat.mul_succ, Nat.add_comm]
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i mb1 bs1 bs1Eq hbs1 hmb1 mb2 bs2 bs2Eq hbs2 hmb2
          mb3 bs3 bs3Eq hbs3 hmb3 mb4 bs4 bs4Eq hbs4 hmb4
        have hbs4Len : bs4.length = bs.length := hbs4.trans (hbs3.trans (hbs2.trans hbs1))
        have hbs4Eq : bs4 = (((bs.set (sp * (stride + 1)) nfBv).set
            (sp * (stride + 1) + 1) 0#64).set (sp * (stride + 1) + 2) 0#64).set
            (sp * (stride + 1) + 3) (0#64 - cVal + 1#64) := by
          rw [bs4Eq, bs3Eq, bs2Eq, bs1Eq, hspStr]
        have hbs4Pre : ∀ idx, idx < sp →
            decodeFastFrame bs4 nVars stride idx = decodeFastFrame bs nVars stride idx := by
          intro idx hidx
          rw [hbs4Eq,
            decodeFastFrame_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx,
            decodeFastFrame_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx,
            decodeFastFrame_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx,
            decodeFastFrame_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx]
        have hbs4Hdr : bs4.getD (sp * (stride + 1)) 0#64 = ms.getD 1 0#64 ∧
            bs4.getD (sp * (stride + 1) + 1) 0#64 = 0#64 ∧
            bs4.getD (sp * (stride + 1) + 2) 0#64 = 0#64 ∧
            bs4.getD (sp * (stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 := by
          rw [hbs4Eq, hnfBv]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [getD0_set_ne _ _ _ _ (by wnf_omega), getD0_set_ne _ _ _ _ (by wnf_omega),
              getD0_set_ne _ _ _ _ (by wnf_omega), getD0_set_self _ _ _ (by wnf_omega)]
          · rw [getD0_set_ne _ _ _ _ (by wnf_omega), getD0_set_ne _ _ _ _ (by wnf_omega),
              getD0_set_self _ _ _ (by simp only [List.length_set]; wnf_omega)]
          · rw [getD0_set_ne _ _ _ _ (by wnf_omega),
              getD0_set_self _ _ _ (by simp only [List.length_set]; wnf_omega)]
          · rw [getD0_set_self _ _ _ (by simp only [List.length_set]; wnf_omega)]
        let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v2, ()⟩ m2 =>
          ∃ bs2 : List (BitVec 64), bs2.length = bs.length ∧
            (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs2 ⋆ R) m2 ∧
            v2.toNat ≤ nVars ∧
            (∀ idx, idx < sp →
              decodeFastFrame bs2 nVars stride idx = decodeFastFrame bs nVars stride idx) ∧
            bs2.getD (sp * (stride + 1)) 0#64 = ms.getD 1 0#64 ∧
            bs2.getD (sp * (stride + 1) + 1) 0#64 = 0#64 ∧
            bs2.getD (sp * (stride + 1) + 2) 0#64 = 0#64 ∧
            bs2.getD (sp * (stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 ∧
            ∀ u, u < v2.toNat → bs2.getD (sp * (stride + 1) + 4 + u) 0#64 =
              0#64 - fsJ.getD (nFacts * stride + 3 + u) 0#64
        have hmb4' : (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs4 ⋆ R) mb4 := by
          framecalc
        clear hmJ hmb1 hmb2 hmb3 hmb4 hbs1 hbs2 hbs3 hbs4 bs1Eq bs2Eq bs3Eq bs4Eq hbs4Eq
        refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2
          (fun J2 hJ2 => hJ2 (0#64, ()) mb4
            ⟨bs4, hbs4Len, hmb4', Nat.zero_le _, hbs4Pre, hbs4Hdr.1, hbs4Hdr.2.1,
              hbs4Hdr.2.2.1, hbs4Hdr.2.2.2, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
        rintro J2 ⟨v2, ⟨⟩⟩ m2
          ⟨bs2, hbs2Len, hm2, hv2Le, hB2Pre, hB2n, hB2k, hB2d, hB2c, hB2neg⟩ h2Rec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hv2Lt0 => ?_) (fun hv2Ge => ?_)
        · have hv2Lt : v2.toNat < nVars := hnvEq ▸ (by dsimp only at hv2Lt0; exact hv2Lt0)
          have hfd2 : dstBv.toNat + v2.toNat + 3 = nFacts * stride + 3 + v2.toNat := by wnf_omega
          have hbd2 : spBv.toNat + v2.toNat + spBv.toNat * strBv.toNat + 4 =
              sp * (stride + 1) + 4 + v2.toNat := by
            rw [Nat.add_right_comm spBv.toNat v2.toNat (spBv.toNat * strBv.toNat), hspStr]
            wnf_omega
          have hv21 : (v2 + 1).toNat = v2.toNat + 1 := bv64_add1_toNat v2 (by wnf_omega)
          clear hmb4' hbs4Pre hbs4Hdr hbs4Len
          sym =>
            fsteps
            · tactic => rw [hv21]; wnf_omega
            · tactic =>
                rename_i m' bs' bs'Eq hbs' hm'
                have hget : fsJ[dstBv.toNat + v2.toNat + 3]'(by wnf_omega) =
                    fsJ[nFacts * stride + 3 + v2.toNat]'(by wnf_omega) := by congr 1
                have hbs'Eq : bs' = bs2.set (sp * (stride + 1) + 4 + v2.toNat)
                    (0#64 - fsJ.getD (nFacts * stride + 3 + v2.toNat) 0#64) := by
                  rw [bs'Eq, hbd2, hget, getD0_eq_getElem fsJ _ (by wnf_omega)]
                refine ⟨bs', hbs'.trans hbs2Len, by framecalc, hv21 ▸ hv2Lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro idx hidx
                  rw [hbs'Eq, decodeFastFrame_set_ge_slot _ _ _ _ _ _ hstrEq
                    (by wnf_omega) idx hidx]
                  exact hB2Pre idx hidx
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hB2n
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hB2k
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hB2d
                · rw [hbs'Eq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hB2c
                · intro u hu; rw [hv21] at hu; rw [hbs'Eq]
                  by_cases heq : u = v2.toNat
                  · subst heq; rw [getD0_set_self _ _ _ (by wnf_omega)]
                  · rw [getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hB2neg u (by wnf_omega)
        · have hv2Eq : v2.toNat = nVars :=
            Nat.le_antisymm hv2Le (hnvEq ▸ (by dsimp only at hv2Ge; exact hv2Ge))
          clear hmb4' hbs4Pre hbs4Hdr hbs4Len
          sym =>
            fsteps
            · tactic =>
                rename_i mm1 mp1 mp1Eq hmp1 hmm1 mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
                have hmp3Eq : mp3 = ((ms.set 1 (ms.getD 1 0#64 + 1#64)).set
                    3 (ms.getD 3 0#64 + 1#64)).set 6 offEnd := by
                  rw [mp3Eq, mp2Eq, mp1Eq, hnfBv, hspBv]
                exact hDone mp3 bs2 mm3 (hmp3.trans (hmp2.trans (hmp1.trans hmsLen))) hbs2Len
                  (by framecalc) hmp3Eq hB2Pre hB2n hB2k hB2d hB2c (hv2Eq ▸ hB2neg)

private theorem lia_branch_fast_post {ms mp3 fs bs fsJ bs2 : List (BitVec 64)}
    {cVal offEnd : BitVec 64} {nVars nFacts maxFacts sp maxDepth stride off0 cs_kVal cs_len : Nat}
    (hmsLen : ms.length = 8) (hmfLe : maxFacts ≤ 65536) (hmdLe : maxDepth ≤ 4096)
    (hnfLt : nFacts < maxFacts) (hspLt : sp < maxDepth)
    (hoffEndEq : offEnd.toNat = off0 + 2 + 2 * cs_kVal)
    (hoffEnd : off0 + 2 + 2 * cs_kVal ≤ cs_len)
    (hcNeMin : cVal ≠ 0x8000000000000000#64) (hcNeMin1 : cVal ≠ 0x8000000000000001#64)
    (hmp3Eq : mp3 = ((ms.set 1 (ms.getD 1 0#64 + 1#64)).set 3 (ms.getD 3 0#64 + 1#64)).set 6 offEnd)
    (hJPre : ∀ idx, idx < nFacts →
      decodeFastFact fsJ nVars stride idx = decodeFastFact fs nVars stride idx)
    (hJk : fsJ.getD (nFacts * stride) 0#64 = 0#64)
    (hJc : fsJ.getD (nFacts * stride + 2) 0#64 = cVal)
    (hJNe : ∀ u, u < nVars → fsJ.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64)
    (hB2Pre : ∀ idx, idx < sp →
      decodeFastFrame bs2 nVars stride idx = decodeFastFrame bs nVars stride idx)
    (hB2n : bs2.getD (sp * (stride + 1)) 0#64 = ms.getD 1 0#64)
    (hB2k : bs2.getD (sp * (stride + 1) + 1) 0#64 = 0#64)
    (hB2c : bs2.getD (sp * (stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64)
    (hB2neg : ∀ u, u < nVars → bs2.getD (sp * (stride + 1) + 4 + u) 0#64 =
      0#64 - fsJ.getD (nFacts * stride + 3 + u) 0#64)
    (hnfVal : nFacts = (ms.getD 1 0#64).toNat) (hspVal : sp = (ms.getD 3 0#64).toNat)
    (hnvVal : nVars = (ms.getD 0 0#64).toNat) (hmfVal : maxFacts = (ms.getD 2 0#64).toNat)
    (hmdVal : maxDepth = (ms.getD 4 0#64).toNat) (hstrVal : stride = (ms.getD 5 0#64).toNat)
    (hoffVal : off0 = (ms.getD 6 0#64).toNat) :
    FastMetaSameCfg ms mp3 ∧
    (mp3.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 ∧
    (ms.getD 1 0#64).toNat + 1 ≤ (ms.getD 2 0#64).toNat ∧
    (mp3.getD 3 0#64).toNat = (ms.getD 3 0#64).toNat + 1 ∧
    (ms.getD 3 0#64).toNat + 1 ≤ (ms.getD 4 0#64).toNat ∧
    (ms.getD 6 0#64).toNat ≤ (mp3.getD 6 0#64).toNat ∧
    (mp3.getD 6 0#64).toNat ≤ cs_len ∧
    ((∀ j, j < (ms.getD 3 0#64).toNat →
        (bs.getD (j * ((ms.getD 5 0#64).toNat + 1)) 0#64).toNat < (ms.getD 2 0#64).toNat) →
      ∀ j, j < (ms.getD 3 0#64).toNat + 1 →
        (bs2.getD (j * ((ms.getD 5 0#64).toNat + 1)) 0#64).toNat < (ms.getD 2 0#64).toNat) ∧
    ∀ ctx, FastSemInv ctx ms fs bs → FastSemInv ctx mp3 fsJ bs2 := by
  have hCfg : FastMetaSameCfg ms mp3 := by
    rw [hmp3Eq]
    refine ⟨by simp only [List.length_set, hmsLen], ?_, ?_, ?_, ?_⟩ <;>
      rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
        getD0_set_ne _ _ _ _ (by decide)]
  have hmp1 : (mp3.getD 1 0#64).toNat = nFacts + 1 := by
    rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
      getD0_set_self _ _ _ (by omega)]
    exact (bv64_add1_toNat (ms.getD 1 0#64) (by omega)).trans (congrArg (· + 1) hnfVal.symm)
  have hmp3s : (mp3.getD 3 0#64).toNat = sp + 1 := by
    rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide),
      getD0_set_self _ _ _ (by simp only [List.length_set, hmsLen]; decide)]
    exact (bv64_add1_toNat (ms.getD 3 0#64) (by omega)).trans (congrArg (· + 1) hspVal.symm)
  have hmp6 : (mp3.getD 6 0#64).toNat = offEnd.toNat := by
    rw [hmp3Eq, getD0_set_self _ _ _ (by simp only [List.length_set, hmsLen]; decide)]
  refine ⟨hCfg, hnfVal ▸ hmp1, by omega, hspVal ▸ hmp3s, by omega, by omega, by omega, ?_, ?_⟩
  · intro hBsPre j hj
    rw [← hspVal] at hBsPre hj
    rw [← hstrVal, ← hmfVal] at hBsPre ⊢
    by_cases hlt : j < sp
    · have hfr := congrArg BranchFrame.savedN (hB2Pre j hlt)
      dsimp only [decodeFastFrame] at hfr; rw [hfr]; exact hBsPre j hlt
    · have heq : j = sp := by omega
      subst heq; rw [hB2n, ← hnfVal]; exact hnfLt
  intro ctx ⟨hwf0, hinv0⟩
  unfold FastSemInv; dsimp only
  rw [← hnvVal, ← hstrVal, ← hmdVal, ← hnfVal, ← hspVal] at hwf0 hinv0
  rw [← hmfVal] at hinv0
  rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s,
    ← hnvVal, ← hmfVal, ← hmdVal, ← hstrVal]
  refine branch_sound ctx
    (decodeFastFacts fs nVars stride maxFacts)
    (decodeFastFacts fsJ nVars stride maxFacts) nFacts
    (decodeFastBStack bs nVars stride maxDepth)
    (decodeFastBStack bs2 nVars stride maxDepth) sp
    (decodeFastFact fsJ nVars stride nFacts)
    (decodeFastFrame bs2 nVars stride sp).rhs
    hwf0 hinv0 (by rw [decodeFastBStack_length]; exact hspLt)
    (by unfold decodeFastFact; dsimp only; rw [hJk]; rfl)
    (by unfold decodeFastFrame; dsimp only; rw [hB2k]; rfl)
    (by unfold decodeFastFrame decodeFastFact; dsimp only; rw [hB2c, hJc]
        exact bv64_neg_add_one_toInt cVal hcNeMin hcNeMin1)
    (by unfold decodeFastFact decodeFastFrame; simp only [List.length_map, List.length_range])
    (fun u hu => by
      have huN : u < nVars := by
        unfold decodeFastFact at hu; simp only [List.length_map, List.length_range] at hu; exact hu
      simp only [decodeFastFrame, decodeFastFact, List.getElem_map, List.getElem_range]
      rw [hB2neg u huN]; exact bv64_neg_toInt _ (hJNe u huN))
    (fun i hi => by
      rw [decodeFastFacts_getD _ _ _ _ i (by omega),
        decodeFastFacts_getD _ _ _ _ i (by omega)]
      exact hJPre i hi)
    (decodeFastFacts_getD _ _ _ _ nFacts hnfLt)
    (fun idx hidx => by
      rw [decodeFastBStack_getD _ _ _ _ idx (by omega),
        decodeFastBStack_getD _ _ _ _ idx (by omega)]
      exact hB2Pre idx hidx)
    (by rw [decodeFastBStack_getD _ _ _ _ sp hspLt]
        cases hfr : decodeFastFrame bs2 nVars stride sp with
        | mk sn rhs =>
          have hsn : sn = nFacts := by
            have h1 := congrArg BranchFrame.savedN hfr
            dsimp only [decodeFastFrame] at h1; rw [hB2n, ← hnfVal] at h1; exact h1.symm
          rw [hsn])

/-- WP soundness of `lia_branch_fast`. -/
public theorem lia_branch_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaBranchFastSpec xs m Q X → Func.wp Γ lia_branch_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  obtain ⟨hms0, _, hms1, hms2, hms3, hms4, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (fs' bs' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → bs'.length = bs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' bs' m' hfl hbl hm' =>
      hQ 0#64 ms fs' bs' m' (Or.inl rfl) hmsLen hfl hbl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_branch_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic => exact hFail0 fs bs m rfl rfl hm
    · tactic =>
        rename_i hcNf hcSp hcOff hcC0 hcC1 hcK
        have hm6Lt : 6 < ms.length := hmsLen ▸ (by decide : 6 < 8)
        have hms6' : ms[6]'hm6Lt = ms.getD 6 0#64 := hms6
        have hnfLt : nFacts < maxFacts := by
          rw [hms1, hms2] at hcNf; dsimp only [nFacts, maxFacts]; wnf_omega
        have hspLt : sp < maxDepth := by
          rw [hms3, hms4] at hcSp; dsimp only [sp, maxDepth]; wnf_omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff2 : off0 + 2 ≤ cs.length := by wnf_omega
        let cVal := cs[off0]'(by omega); let kVal := cs[off0 + 1]'(by omega)
        have hms6Nat : (ms[6]'hm6Lt).toNat = off0 := congrArg BitVec.toNat hms6
        have hcIdx : ∀ h, cs[(ms[6]'hm6Lt).toNat]'h = cVal := fun _ => by congr 1
        have hkIdx : ∀ h, cs[(ms[6]'hm6Lt).toNat + 1]'h = kVal := fun _ => by congr 1; omega
        have hcNeMin : cVal ≠ 0x8000000000000000#64 := by rw [← hcIdx (by omega)]; exact hcC0
        have hcNeMin1 : cVal ≠ 0x8000000000000001#64 := by rw [← hcIdx (by omega)]; exact hcC1
        have hkLe : kVal.toNat ≤ 0x0fffffff := by rw [hkIdx (by omega)] at hcK; wnf_omega
        have hoffEnd : off0 + 2 + 2 * kVal.toNat ≤ cs.length := by
          rw [hkIdx (by omega)] at hc; wnf_omega
        obtain ⟨hdstEq, hdstBnd, _, _, _⟩ := fast_slot_mul_props
          (ms[1]'(by omega)) (ms[5]'(by omega)) nVars nFacts maxFacts stride fs.length
          hnvLe hmfLe hstrEq hnfLt hfsLen (by rw [hms1]) (by rw [hms5])
        have hdstLt : nFacts * stride < 2 ^ 58 := by
          have := Nat.mul_le_mul (show nFacts ≤ 65536 by omega) (show stride ≤ 65539 by omega)
          omega
        simp only [hcIdx, hkIdx]
        clear hcIdx hkIdx hcNf hcSp hcC0 hcC1 hcK hc
        generalize hdstV : ms[1]'(by omega) * ms[5]'(by omega) = dstBv at hdstEq ⊢
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 fs1 fs1Eq hfs1 hm1 m2 fs2 fs2Eq hfs2 hm2 m3 fs3 fs3Eq hfs3 hm3
              have hfs3Len : fs3.length = fs.length := hfs3.trans (hfs2.trans hfs1)
              have hfs3Eq : fs3 = ((fs.set (nFacts * stride) 0#64).set
                  (nFacts * stride + 1) 0#64).set (nFacts * stride + 2) cVal := by
                rw [fs3Eq, fs2Eq, fs1Eq, hdstEq]
              have hfs3Pre : ∀ idx, idx < nFacts →
                  decodeFastFact fs3 nVars stride idx = decodeFastFact fs nVars stride idx := by
                intro idx hidx
                rw [hfs3Eq,
                  decodeFastFact_set_ge_slot _ _ _ nFacts _ _ hstrEq
                    (Nat.le_add_right _ 2) idx hidx,
                  decodeFastFact_set_ge_slot _ _ _ nFacts _ _ hstrEq
                    (Nat.le_add_right _ 1) idx hidx,
                  decodeFastFact_set_ge_slot _ _ _ nFacts _ _ hstrEq (Nat.le_refl _) idx hidx]
              have hfs3Hdr : fs3.getD (nFacts * stride) 0#64 = 0#64 ∧
                  fs3.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
                  fs3.getD (nFacts * stride + 2) 0#64 = cVal := by
                rw [hfs3Eq]
                refine ⟨?_, ?_, ?_⟩
                · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
                    getD0_set_self _ _ _ (by omega)]
                · rw [getD0_set_ne _ _ _ _ (by omega),
                    getD0_set_self _ _ _ (by simp only [List.length_set]; omega)]
                · rw [getD0_set_self _ _ _ (by simp only [List.length_set]; omega)]
              refine lia_branch_fast_zero_loop
                (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 bstack bs ⋆ R)
                (fs0 := fs) (fs3 := fs3) (nVarsBv := ms[0]'(by omega)) (dstBv := dstBv)
                (cVal := cVal) (by rw [hms0]) hnvLe hstrEq hdstEq hdstBnd hdstLt hfs3Len
                hfs3Pre hfs3Hdr.1 hfs3Hdr.2.1 hfs3Hdr.2.2 (by framecalc) ?_
              intro fsV mV hfsVLen hmV hVPre hVk hVd hVc hVNe
              refine lia_branch_fast_term_loop
                (R := array64 mPtr ms ⋆ array64 bstack bs ⋆ R)
                (fs0 := fs) (fsV := fsV) (mV := mV) (nVarsBv := ms[0]'(by omega)) (dstBv := dstBv)
                (cVal := cVal) (kVal := kVal) (offInit := ms[6]'hm6Lt + 2#64)
                hcsLt (by rw [hms0]) hnvLe hstrEq hdstEq hdstBnd hdstLt
                (by rw [hms6']; exact bv64_add_k_toNat _ 2 (by omega))
                hkLe hoffEnd hfsVLen hVPre hVk hVd hVc hVNe
                (by framecalc) (fun fs' m' hfl hm' => hFail0 fs' bs m' hfl rfl (by framecalc)) ?_
              intro offEnd _jEnd fsJ mJ hoffEndEq hfsJLen hmJ hJPre hJk hJd hJc hJNe
              refine lia_branch_fast_push_bstack
                (R := array64 cert cs ⋆ R) (ms := ms) (fs0 := fs) (fsJ := fsJ) (bs := bs)
                (nVarsBv := ms[0]'(by omega)) (nfBv := ms[1]'(by omega))
                (spBv := ms[3]'(by wnf_omega)) (strBv := ms[5]'(by wnf_omega))
                (dstBv := dstBv) (cVal := cVal) (offEnd := offEnd)
                hmsLen (by rw [hms0]) hnvLe hmfLe hmdLe hstrEq hnfLt hspLt
                hms1 hms3 hms5 rfl rfl rfl hdstEq hfsJLen hfsLen hbsLen (by framecalc) ?_
              intro mp3 bs2 mm3 hmp3Len hbs2Len hmm3 hmp3Eq hB2Pre hB2n hB2k _hB2d hB2c hB2neg
              exact hQ 1#64 mp3 fsJ bs2 mm3 (Or.inr rfl) hmp3Len hfsJLen hbs2Len
                (by framecalc) fun _ =>
                lia_branch_fast_post hmsLen hmfLe hmdLe hnfLt hspLt
                  hoffEndEq hoffEnd hcNeMin hcNeMin1 hmp3Eq hJPre hJk hJc hJNe
                  hB2Pre hB2n hB2k hB2c hB2neg rfl rfl rfl rfl rfl rfl rfl

/-! ## 3. `lia_unsat_fast` Pop Helper & WP Proof -/

private theorem lia_unsat_fast_pop_sem {fs fsC bs : List (BitVec 64)}
    {nVars nFacts maxFacts sp maxDepth stride idN : Nat} {savedNBv : BitVec 64}
    (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3) (hspPos : 0 < sp) (hspLe : sp ≤ maxDepth)
    (hidLt : idN < nFacts) (hnfLe : nFacts ≤ maxFacts) (hsnLt : savedNBv.toNat < maxFacts)
    (hbsLen : bs.length = maxDepth * (stride + 1))
    (hContra : ∀ ctx, ¬ (decodeFastFact fs nVars stride idN).holds ctx)
    (hSavedNVal : savedNBv = bs[(sp - 1) * (stride + 1)]'(by
      have := mul_step_le (k := stride + 1) (show sp - 1 < maxDepth by omega); omega))
    (hCPre : ∀ idx, idx < savedNBv.toNat →
      decodeFastFact fsC nVars stride idx = decodeFastFact fs nVars stride idx)
    (hCCopy : ∀ k, k < stride →
      fsC.getD (savedNBv.toNat * stride + k) 0#64 =
        bs.getD ((sp - 1) * (stride + 1) + 1 + k) 0#64) :
    ∀ ctx,
      BStackWf nFacts (decodeFastBStack bs nVars stride maxDepth) sp ∧
      StackInv ctx (decodeFastFacts fs nVars stride maxFacts) nFacts
        (decodeFastBStack bs nVars stride maxDepth) sp →
      BStackWf (savedNBv.toNat + 1) (decodeFastBStack bs nVars stride maxDepth) (sp - 1) ∧
      StackInv ctx (decodeFastFacts fsC nVars stride maxFacts) (savedNBv.toNat + 1)
        (decodeFastBStack bs nVars stride maxDepth) (sp - 1) := by
  intro ctx ⟨hwf0, hinv0⟩
  have hTopEq := decodeFastBStack_getD bs nVars stride maxDepth (sp - 1) (by omega)
  have hSavedN : (decodeFastFrame bs nVars stride (sp - 1)).savedN = savedNBv.toNat := by
    unfold decodeFastFrame; dsimp only
    rw [getD0_eq_getElem bs _ (by
      have := mul_step_le (k := stride + 1) (show sp - 1 < maxDepth by omega); omega), ← hSavedNVal]
  have hPop := unsat_pop_sound ctx
    (decodeFastFacts fs nVars stride maxFacts)
    (decodeFastFacts fsC nVars stride maxFacts) nFacts
    (decodeFastBStack bs nVars stride maxDepth) sp idN
    hspPos hidLt hwf0 hinv0
    (by rw [decodeFastFacts_getD _ _ _ _ idN (by omega)]; exact hContra ctx)
    (fun i hi => by
      rw [hTopEq, hSavedN] at hi
      rw [decodeFastFacts_getD _ _ _ _ i (by omega),
        decodeFastFacts_getD _ _ _ _ i (by omega)]
      exact hCPre i hi)
    (by
      rw [hTopEq, hSavedN, decodeFastFacts_getD _ _ _ _ savedNBv.toNat hsnLt]
      unfold decodeFastFact decodeFastFrame; dsimp only
      have h0 := hCCopy 0 (by omega); simp only [Nat.add_zero] at h0
      rw [h0, hCCopy 1 (by omega), hCCopy 2 (by omega)]; congr 1
      apply List.map_congr_left; intro u hu
      have huN : u < nVars := List.mem_range.mp hu
      exact congrArg BitVec.toInt (by
        rw [show savedNBv.toNat * stride + 3 + u = savedNBv.toNat * stride + (3 + u) by omega,
          show (sp - 1) * (stride + 1) + 4 + u = (sp - 1) * (stride + 1) + 1 + (3 + u) by omega]
        exact hCCopy (3 + u) (by omega)))
  rwa [hTopEq, hSavedN] at hPop

private theorem lia_unsat_fast_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms mp1 fs bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {nVars nFacts maxFacts sp maxDepth stride idN : Nat}
    {spBv strBv : BitVec 64}
    (_hmsLen : ms.length = 8) (hmp1Len : mp1.length = 8)
    (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536) (hmdLe : maxDepth ≤ 4096)
    (hstrEq : stride = nVars + 3) (hspPos : 0 < sp) (hspLe : sp ≤ maxDepth)
    (hidLt : idN < nFacts) (_hnfLe : nFacts ≤ maxFacts)
    (hspBv : spBv = ms.getD 3 0#64) (hspVal : sp = (ms.getD 3 0#64).toNat)
    (hstrBv : strBv = ms.getD 5 0#64) (hstrVal : stride = (ms.getD 5 0#64).toNat)
    (hfsLen : fs.length = maxFacts * stride) (hbsLen : bs.length = maxDepth * (stride + 1))
    (hBsBnd : ∀ j, j < sp → (bs.getD (j * (stride + 1)) 0#64).toNat < maxFacts)
    (hContra : ∀ ctx, ¬ (decodeFastFact fs nVars stride idN).holds ctx)
    (hm1 : (array64 mPtr mp1 ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) m1)
    (hDone : ∀ (savedNBv : BitVec 64) (mp3 fsC : List (BitVec 64)) (m3 : Mem 64),
      savedNBv.toNat < maxFacts → mp3.length = 8 → fsC.length = fs.length →
      (array64 mPtr mp3 ⋆ array64 facts fsC ⋆ array64 bstack bs ⋆ R) m3 →
      mp3 = (mp1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) →
      (∀ ctx, BStackWf nFacts (decodeFastBStack bs nVars stride maxDepth) sp ∧
        StackInv ctx (decodeFastFacts fs nVars stride maxFacts) nFacts
          (decodeFastBStack bs nVars stride maxDepth) sp →
        BStackWf (savedNBv.toNat + 1) (decodeFastBStack bs nVars stride maxDepth) (sp - 1) ∧
        StackInv ctx (decodeFastFacts fsC nVars stride maxFacts) (savedNBv.toNat + 1)
          (decodeFastBStack bs nVars stride maxDepth) (sp - 1)) →
      Q (1#64, ()) m3) :
    wp Γ Q X
      (Expr.load i64 (.var (bstack + (spBv - 1#64) * (strBv + 1#64) * 8#64, ()).fst) fun savedN =>
      Expr.let_ (opMul (.var savedN) (.var strBv)) fun dst =>
      Expr.group (sig := [[i64]])
        (fun Jc => Blocks.cons (fun pj =>
          Expr.let_ (opCmp .ult (.var pj.fst) (.var strBv)) fun pc =>
          Expr.jnz (.var pc.fst)
            (Expr.let_ (opAdd (.var dst.fst) (.var pj.fst)) fun d1 =>
            Expr.let_ (opMul (.var d1.fst) (.imm 8)) fun d2 =>
            Expr.let_ (opAdd (.var facts) (.var d2.fst)) fun d3 =>
            Expr.let_ (opAdd (.var ((spBv - 1#64) * (strBv + 1#64), ()).fst) (.imm 1)) fun s1 =>
            Expr.let_ (opAdd (.var s1.fst) (.var pj.fst)) fun s2 =>
            Expr.let_ (opMul (.var s2.fst) (.imm 8)) fun s3 =>
            Expr.let_ (opAdd (.var bstack) (.var s3.fst)) fun s4 =>
            Expr.load i64 (.var s4.fst) fun ldB =>
            Expr.store (t := i64) (.var ldB) (.var d3.fst)
            (Expr.let_ (opAdd (.var pj.fst) (.imm 1)) fun pjN =>
            Expr.jump Jc.fst (.var pjN.fst, ())))
            (Expr.let_ (opMul (.imm 1) (.imm 8)) fun m1a =>
            Expr.let_ (opAdd (.var mPtr) (.var m1a.fst)) fun m1p =>
            Expr.let_ (opAdd (.var savedN) (.imm 1)) fun sn1 =>
            Expr.store (t := i64) (.var sn1.fst) (.var m1p.fst)
            (Expr.let_ (opMul (.imm 3) (.imm 8)) fun m3a =>
            Expr.let_ (opAdd (.var mPtr) (.var m3a.fst)) fun m3p =>
            Expr.store (t := i64) (.var (spBv - 1#64, ()).fst) (.var m3p.fst)
            (Expr.ret (.imm (t := i64) 1, ()))))) Blocks.nil)
        fun Jc => Expr.jump Jc.fst (.imm 0, ())) m1 := by
  have hnspEq : (spBv - 1#64).toNat = sp - 1 := by
    rw [bv64_sub1_toNat (by rw [hspBv]; wnf_omega), hspBv, ← hspVal]
  obtain ⟨_hbstrEq, _hbbEq, hbbBnd, _hbbLt⟩ :=
    bv64_bstack_mul_props (spBv - 1#64) strBv (sp - 1) maxDepth stride bs.length hmdLe
      (by wnf_omega) (by wnf_omega) hbsLen hnspEq (by rw [hstrBv, hstrVal])
  have hspN : spBv.toNat = sp := by rw [hspBv, ← hspVal]
  have hstrN : strBv.toNat = stride := by rw [hstrBv, ← hstrVal]
  have hbbIdx : spBv.toNat + spBv.toNat * strBv.toNat - (strBv.toNat + 1) =
      (sp - 1) * (stride + 1) := by
    rw [hspN, hstrN]
    cases sp with
    | zero => contradiction
    | succ k => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc]; omega
  sym =>
    fsteps_nogrp
    · tactic =>
        let savedNBv := bs[(sp - 1) * (stride + 1)]'(Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.succ_pos stride)) hbbBnd)
        have hsnLt : savedNBv.toNat < maxFacts := by
          have h := hBsBnd (sp - 1) (by wnf_omega)
          rwa [getD0_eq_getElem bs _ (by wnf_omega)] at h
        obtain ⟨hdstEq, hdstBnd, _, _, _⟩ := fast_slot_mul_props savedNBv strBv nVars
          savedNBv.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq hsnLt hfsLen rfl
          (by rw [hstrBv, hstrVal])
        have hdstLt : savedNBv.toNat * stride < 2 ^ 40 := by
          have := Nat.mul_le_mul (show savedNBv.toNat ≤ 65536 by wnf_omega)
            (show stride ≤ 65539 by wnf_omega); wnf_omega
        have hsnEq : ∀ h, bs[spBv.toNat + spBv.toNat * strBv.toNat - (strBv.toNat + 1)]'h =
            savedNBv := fun _ => by simp only [hbbIdx]; rfl
        simp only [hsnEq]
        clear hsnEq
        generalize hdstV : savedNBv * strBv = dstBv at hdstEq ⊢
        let I_c : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨j, ()⟩ mC =>
          ∃ fsC : List (BitVec 64), fsC.length = fs.length ∧
            (array64 mPtr mp1 ⋆ array64 facts fsC ⋆ array64 bstack bs ⋆ R) mC ∧
            j.toNat ≤ stride ∧
            (∀ idx, idx < savedNBv.toNat →
              decodeFastFact fsC nVars stride idx = decodeFastFact fs nVars stride idx) ∧
            ∀ k, k < j.toNat →
              fsC.getD (savedNBv.toNat * stride + k) 0#64 =
                bs.getD ((sp - 1) * (stride + 1) + 1 + k) 0#64
        refine wp_while_record_mem id (fun p => stride - p.1.toNat) I_c
          (fun Jc hJc => hJc (0#64, ()) m1
            ⟨fs, rfl, hm1, Nat.zero_le _, fun _ _ => rfl,
              fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
          ?_
        rintro Jc ⟨j, ⟨⟩⟩ mC ⟨fsC, hfsCLen, hmC, hjLe, hCPre, hCCopy⟩ hCRec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hjLt0 => ?_) (fun hjGe => ?_)
        · have hjLt : j.toNat < stride := by dsimp only at hjLt0; rwa [hstrBv, ← hstrVal] at hjLt0
          have hbj : spBv.toNat + j.toNat + spBv.toNat * strBv.toNat - strBv.toNat =
              (sp - 1) * (stride + 1) + 1 + j.toNat := by
            rw [hspN, hstrN]
            cases sp with
            | zero => contradiction
            | succ k => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega
          have hdj : dstBv.toNat + j.toNat = savedNBv.toNat * stride + j.toNat := by wnf_omega
          have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by wnf_omega)
          clear hm1
          sym =>
            fsteps
            · tactic => rw [hj1]; wnf_omega
            · tactic =>
                rename_i m' fs' fs'Eq hfs' hm'
                have hbGet : bs[spBv.toNat + j.toNat + spBv.toNat * strBv.toNat - strBv.toNat]'(by
                    rw [hbj]; exact Nat.lt_of_lt_of_le (by wnf_omega) hbbBnd) =
                    bs.getD ((sp - 1) * (stride + 1) + 1 + j.toNat) 0#64 := by
                  rw [getD0_eq_getElem bs _ (Nat.lt_of_lt_of_le (by wnf_omega) hbbBnd)]; congr 1
                have hfs'Eq : fs' = fsC.set (savedNBv.toNat * stride + j.toNat)
                    (bs.getD ((sp - 1) * (stride + 1) + 1 + j.toNat) 0#64) := by
                  rw [fs'Eq, hdj, hbGet]
                refine ⟨fs', hfs'.trans hfsCLen, by framecalc, hj1 ▸ hjLt, ?_, ?_⟩
                · intro idx hidx
                  rw [hfs'Eq, decodeFastFact_set_ge_slot _ _ _ _ _ _ hstrEq (by wnf_omega) idx hidx]
                  exact hCPre idx hidx
                · intro k hk; rw [hj1] at hk; rw [hfs'Eq]
                  by_cases heq : k = j.toNat
                  · subst heq; rw [getD0_set_self _ _ _ (by wnf_omega)]
                  · rw [getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hCCopy k (by wnf_omega)
        · have hjEq : j.toNat = stride :=
            Nat.le_antisymm hjLe (by dsimp only at hjGe; rwa [hstrBv, ← hstrVal] at hjGe)
          clear hm1
          sym =>
            fsteps
            · tactic =>
                rename_i mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
                have hmp3Eq : mp3 = (mp1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) := by
                  rw [mp3Eq, mp2Eq]
                exact hDone savedNBv mp3 fsC mm3 hsnLt (hmp3.trans (hmp2.trans hmp1Len)) hfsCLen
                  (by framecalc) hmp3Eq
                  (lia_unsat_fast_pop_sem hnvLe hstrEq hspPos hspLe hidLt _hnfLe hsnLt
                    hbsLen hContra rfl hCPre (hjEq ▸ hCCopy))

private theorem lia_unsat_fast_pop_post {cs ms mp3 fs fsC bs : List (BitVec 64)}
    {savedNBv : BitVec 64} {nVars nFacts maxFacts sp maxDepth stride off0 : Nat}
    (hmsLen : ms.length = 8) (hspPos : 0 < sp)
    (hsnLt : savedNBv.toNat < maxFacts) (hmfLe : maxFacts ≤ 65536)
    (hcsLt : cs.length < 2 ^ 58) (hoff1 : off0 + 1 ≤ cs.length)
    (hmp3Eq : mp3 = ((ms.set 6 (ms.getD 6 0#64 + 1#64)).set
      1 (savedNBv + 1#64)).set 3 (ms.getD 3 0#64 - 1#64))
    (hPopSem : ∀ ctx,
      BStackWf nFacts (decodeFastBStack bs nVars stride maxDepth) sp ∧
      StackInv ctx (decodeFastFacts fs nVars stride maxFacts) nFacts
        (decodeFastBStack bs nVars stride maxDepth) sp →
      BStackWf (savedNBv.toNat + 1) (decodeFastBStack bs nVars stride maxDepth) (sp - 1) ∧
      StackInv ctx (decodeFastFacts fsC nVars stride maxFacts) (savedNBv.toNat + 1)
        (decodeFastBStack bs nVars stride maxDepth) (sp - 1))
    (hnvVal : nVars = (ms.getD 0 0#64).toNat) (hnfVal : nFacts = (ms.getD 1 0#64).toNat)
    (hmfVal : maxFacts = (ms.getD 2 0#64).toNat) (hmdVal : maxDepth = (ms.getD 4 0#64).toNat)
    (hstrVal : stride = (ms.getD 5 0#64).toNat) (hspVal : sp = (ms.getD 3 0#64).toNat)
    (hoffVal : off0 = (ms.getD 6 0#64).toNat) :
    FastMetaSameCfg ms mp3 ∧
    (mp3.getD 1 0#64).toNat ≤ (ms.getD 2 0#64).toNat ∧
    (mp3.getD 3 0#64).toNat + 1 = (ms.getD 3 0#64).toNat ∧
    (ms.getD 6 0#64).toNat ≤ (mp3.getD 6 0#64).toNat ∧
    (mp3.getD 6 0#64).toNat ≤ cs.length ∧
    ∀ ctx, FastSemInv ctx ms fs bs → FastSemInv ctx mp3 fsC bs := by
  have hCfg : FastMetaSameCfg ms mp3 := by
    rw [hmp3Eq]
    refine ⟨by simp only [List.length_set, hmsLen], ?_, ?_, ?_, ?_⟩ <;>
      rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
        getD0_set_ne _ _ _ _ (by decide)]
  have hmp1 : (mp3.getD 1 0#64).toNat = savedNBv.toNat + 1 := by
    rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide),
      getD0_set_self _ _ _ (by simp only [List.length_set, hmsLen]; decide)]
    exact bv64_add1_toNat savedNBv (by omega)
  have hmp3s : (mp3.getD 3 0#64).toNat = sp - 1 := by
    rw [hmp3Eq, getD0_set_self _ _ _ (by simp only [List.length_set, hmsLen]; decide)]
    exact hspVal ▸ bv64_sub1_toNat (hspVal ▸ hspPos)
  have hmp6 : (mp3.getD 6 0#64).toNat = off0 + 1 := by
    rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide),
      getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (by omega)]
    exact hoffVal ▸ bv64_add1_toNat (ms.getD 6 0#64) (by omega)
  refine ⟨hCfg, by omega, by omega, by omega, by omega, ?_⟩
  intro ctx hInv
  unfold FastSemInv at hInv ⊢; dsimp only at hInv ⊢
  rw [← hnvVal, ← hmfVal, ← hmdVal, ← hstrVal, ← hspVal] at hInv
  rw [← hnfVal] at hInv
  rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s,
    ← hnvVal, ← hmfVal, ← hmdVal, ← hstrVal]
  exact hPopSem ctx hInv

private theorem lia_unsat_fast_check_contra {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mV : Mem 64} {kind div cVal : BitVec 64} {fact : Fact}
    {Jend : Tup Cont [[]]}
    (hcNeMin : cVal ≠ 0x8000000000000000#64)
    (hCoeffsZero : ∀ u (hu : u < fact.coeffs.length), fact.coeffs[u]'hu = 0)
    (hFactKind : fact.kind = kind.toNat) (hFactDiv : fact.div = Int.ofNat div.toNat)
    (hFactConst : fact.const = cVal.toInt)
    (hFail : Q (0#64, ()) mV)
    (hJend : (∀ ctx, ¬ fact.holds ctx) → Jend.fst PUnit.unit mV) :
    wp Γ Q X
      (Expr.let_ (opCmp .eq (.var kind) (.imm 0)) fun p =>
        Expr.jnz (.var p.fst)
          (Expr.let_ (opCmp .eq (.var cVal) (.imm 0)) fun p =>
            Expr.jnz (.var p.fst) eDivRet0
              (Expr.let_ ⟨OpCode.lshr i64, (.var cVal, .imm 63, ())⟩ fun p =>
                Expr.let_ (opCmp .ne (.var p.fst) (.imm 0)) fun p =>
                  Expr.jnz (.var p.fst) eDivRet0 (Expr.jump Jend.fst PUnit.unit)))
          (Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.jump Jend.fst PUnit.unit) Blocks.nil) fun Js =>
            Expr.let_ (opCmp .eq (.var kind) (.imm 1)) fun p =>
              Expr.jnz (.var p.fst)
                (Expr.let_ (opCmp .eq (.var cVal) (.imm 0)) fun p =>
                  Expr.jnz (.var p.fst) eDivRet0 (Expr.jump Js.fst PUnit.unit))
                (Expr.let_ (opCmp .eq (.var kind) (.imm 2)) fun p =>
                  Expr.jnz (.var p.fst)
                    (Expr.let_ (opCmp .eq (.var div) (.imm 0)) fun p =>
                      Expr.jnz (.var p.fst) eDivRet0
                        (Expr.let_ ⟨OpCode.lshr i64, (.var cVal, .imm 63, ())⟩ fun p =>
                          Expr.group (sig := [[i64]])
                            (fun _ => Blocks.cons (fun p =>
                              Expr.let_ ⟨OpCode.urem 64, (.var p.fst, .var div, ())⟩ fun p =>
                                Expr.let_ (opCmp .eq (.var p.fst) (.imm 0)) fun p =>
                                  Expr.jnz (.var p.fst) eDivRet0
                                    (Expr.jump Js.fst PUnit.unit)) Blocks.nil)
                            fun Js =>
                              Expr.let_ (opCmp .ne (.var p.fst) (.imm 0)) fun p =>
                                Expr.jnz (.var p.fst)
                                  (Expr.let_ ⟨OpCode.sub i64, (.imm 0, .var cVal, ())⟩ fun p =>
                                    Expr.jump Js.fst (.var p.fst, ()))
                                  (Expr.jump Js.fst (.var cVal, ()))))
                    eDivRet0))) mV := by
  sym =>
    fsteps_nogrp
    · tactic =>
        have hk0 : kind = 0#64 := by assumption
        have hcNe0 : cVal ≠ 0#64 := by assumption
        have hmsb0 : cVal >>> 63#64 = 0#64 := by assumption
        refine hJend fun ctx => unsat_fact_false ctx _ hCoeffsZero ?_
        left; refine ⟨by rw [hFactKind, hk0]; rfl, ?_⟩
        rw [hFactConst]; exact bv64_toInt_pos_of_ne_zero_msb0 cVal hcNe0 hmsb0
    · tactic =>
        refine wp_join_tup _ _ (fun _ mJ => mJ = mV ∧ ∀ ctx, ¬ fact.holds ctx)
          (fun _ mJ ⟨hmJ, hContra⟩ => hmJ ▸ hJend hContra) ?_
        intro Jend1 hJend1
        sym =>
          fsteps_nogrp
          · tactic =>
              have hk1 : kind = 1#64 := by assumption
              have hcNe0 : cVal ≠ 0#64 := by assumption
              refine hJend1 () mV ⟨rfl, fun ctx => unsat_fact_false ctx _ hCoeffsZero ?_⟩
              right; left; refine ⟨by rw [hFactKind, hk1]; rfl, ?_⟩
              rw [hFactConst]; exact bv64_toInt_ne_zero_of_ne cVal hcNeMin hcNe0
          · tactic =>
              have hk2 : kind = 2#64 := by assumption
              have hdNe0 : div ≠ 0#64 := by assumption
              have hdPos : 0 < div.toNat := bv64_pos_of_ne0 hdNe0
              refine wp_join_tup _ _ (fun ⟨cm, ()⟩ m1 => m1 = mV ∧
                cm = if (cVal >>> 63#64) ≠ 0#64 then 0#64 - cVal else cVal) ?_ ?_
              · rintro ⟨cm, ⟨⟩⟩ m1 ⟨hm1', hcm⟩
                subst hm1'
                sym =>
                  fsteps
                  · tactic =>
                      have hremNe : cm % div ≠ 0#64 := by assumption
                      refine hJend1 () m1 ⟨rfl, fun ctx => unsat_fact_false ctx _ hCoeffsZero ?_⟩
                      right; right
                      refine ⟨by rw [hFactKind, hk2]; rfl,
                        by rw [hFactDiv]; exact Int.ofNat_lt.mpr hdPos, ?_⟩
                      rw [hFactDiv, hFactConst]; rw [hcm] at hremNe
                      exact bv64_not_dvd_of_umod_ne cVal div hcNeMin hdPos hremNe
              · intro Jcm hJcm
                sym =>
                  fsteps
                  · tactic =>
                      have hne : cVal >>> 63#64 ≠ 0#64 := by assumption
                      exact hJcm (0#64 - cVal, ()) mV
                        ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
                  · tactic =>
                      have heq : cVal >>> 63#64 = 0#64 := by assumption
                      exact hJcm (cVal, ()) mV ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

/-- WP soundness of `lia_unsat_fast`. -/
public theorem lia_unsat_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaUnsatFastSpec xs m Q X → Func.wp Γ lia_unsat_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hBsBnd, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  obtain ⟨hms0, _, hms1, _, hms3, _, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun ms' fs' m' hml hfl hm' =>
      hQ 0#64 ms' fs' m' (Or.inl rfl) hml hfl hm'
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  unfold Func.wp lia_unsat_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 ms fs m hmsLen rfl hm
    · tactic => exact hFail0 ms fs m hmsLen rfl hm
    · tactic =>
        rename_i hcOff
        have hm6Lt : 6 < ms.length := hmsLen ▸ (by decide : 6 < 8)
        have hms6' : ms[6]'hm6Lt = ms.getD 6 0#64 := hms6
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff1 : off0 + 1 ≤ cs.length := by wnf_omega
        let idBv := cs[off0]'(by omega)
        have hms6Nat : (ms[6]'hm6Lt).toNat = off0 := congrArg BitVec.toNat hms6
        have hcsId : ∀ h, cs[(ms[6]'hm6Lt).toNat]'h = idBv := fun _ => by congr 1
        have hidLt : idBv.toNat < nFacts := by
          have hms1' : ms[1]'(by omega) = ms.getD 1 0#64 := hms1
          rw [hcsId (by omega), hms1'] at hc; wnf_omega
        obtain ⟨hbaseEq, hbaseBnd, _, _, _⟩ := fast_slot_mul_props idBv
          (ms[5]'(by omega)) nVars idBv.toNat maxFacts stride fs.length
          hnvLe hmfLe hstrEq (Nat.lt_of_lt_of_le hidLt hnfLe) hfsLen rfl (by rw [hms5])
        have hbaseLt : idBv.toNat * stride < 2 ^ 40 := by
          have := Nat.mul_le_mul (show idBv.toNat ≤ 65536 by omega)
            (show stride ≤ 65539 by omega)
          omega
        simp only [hcsId]
        clear hc hcsId
        generalize hbaseV : idBv * ms[5]'(by omega) = baseBv at hbaseEq ⊢
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 ms fs m hmsLen rfl hm
          · tactic =>
              let kind := fs[idBv.toNat * stride]'(by omega)
              let div := fs[idBv.toNat * stride + 1]'(by omega)
              let cVal := fs[idBv.toNat * stride + 2]'(by omega)
              have hcNeMin : cVal ≠ 0x8000000000000000#64 := by
                dsimp only [cVal]; simp only [hbaseEq] at hc; exact hc
              have hkMatch : ∀ h, fs[baseBv.toNat]'h = kind := fun _ => by simp only [hbaseEq]; rfl
              have hdMatch : ∀ h, fs[baseBv.toNat + 1]'h = div :=
                fun _ => by simp only [hbaseEq]; rfl
              have hcMatch : ∀ h, fs[baseBv.toNat + 2]'h = cVal :=
                fun _ => by simp only [hbaseEq]; rfl
              simp only [hkMatch, hdMatch, hcMatch]
              clear hkMatch hdMatch hcMatch hc
              let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
                mV = m ∧ v.toNat ≤ nVars ∧
                ∀ u, u < v.toNat → fs.getD (idBv.toNat * stride + 3 + u) 0#64 = 0#64
              refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
                (fun Jv hJv => hJv (0#64, ()) m
                  ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
              rintro Jv ⟨v, ⟨⟩⟩ mV ⟨hmV, hvLe, hVZero⟩ hVRec
              subst hmV
              dsimp only [Blocks.get, id_eq]
              refine wp_ult_jnz (fun hvLt0 => ?_) (fun hvGe => ?_)
              · have hvLt : v.toNat < nVars := by dsimp only at hvLt0; rwa [hms0] at hvLt0
                have hbv : baseBv.toNat + v.toNat + 3 = idBv.toNat * stride + 3 + v.toNat := by
                  wnf_omega
                have hv1 : (v + 1).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
                sym =>
                  fsteps
                  · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                  · tactic => rw [hv1]; omega
                  · tactic =>
                      have hget : fs[baseBv.toNat + v.toNat + 3]'(by rw [hbv]; omega) =
                          fs[idBv.toNat * stride + 3 + v.toNat]'(by omega) := by congr 1
                      have h0 : fs[idBv.toNat * stride + 3 + v.toNat]'(by omega) = 0#64 := by
                        rw [← hget]; exact hc
                      refine ⟨rfl, hv1 ▸ hvLt, ?_⟩
                      intro u hu; rw [hv1] at hu
                      by_cases heq : u = v.toNat
                      · subst heq; rw [getD0_eq_getElem fs _ (by omega)]; exact h0
                      · exact hVZero u (by omega)
              · have hvEq : v.toNat = nVars :=
                  Nat.le_antisymm hvLe (by dsimp only at hvGe; rwa [hms0] at hvGe)
                have hCoeffsZero : ∀ u (hu : u < (decodeFastFact fs nVars stride
                    idBv.toNat).coeffs.length),
                    (decodeFastFact fs nVars stride idBv.toNat).coeffs[u]'hu = 0 := by
                  intro u hu
                  have huN : u < nVars := by
                    unfold decodeFastFact at hu
                    simp only [List.length_map, List.length_range] at hu
                    exact hu
                  simp only [decodeFastFact, List.getElem_map, List.getElem_range]
                  rw [hVZero u (hvEq ▸ huN)]; rfl
                have hFactKind : (decodeFastFact fs nVars stride idBv.toNat).kind = kind.toNat := by
                  unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem fs _ (by omega)]
                have hFactDiv : (decodeFastFact fs nVars stride idBv.toNat).div =
                    Int.ofNat div.toNat := by
                  unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem fs _ (by omega)]
                have hFactConst :
                    (decodeFastFact fs nVars stride idBv.toNat).const = cVal.toInt := by
                  unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem fs _ (by omega)]
                refine wp_join_tup _ _ (fun _ mJ => mJ = mV ∧
                  ∀ ctx, ¬ (decodeFastFact fs nVars stride idBv.toNat).holds ctx) ?_ ?_
                · rintro ⟨⟩ mJ ⟨hmJ, hContra⟩
                  subst hmJ
                  clear hVZero hvLe hvGe hvEq hCoeffsZero hFactKind hFactDiv hFactConst hVRec Jv v
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i m1 mp1 mp1Eq hmp1 hm1
                        have hsp0 : sp = 0 := by
                          have h : ms[3]'(by omega) = 0#64 := by assumption
                          rw [hms3] at h; dsimp only [sp]; rw [h]; rfl
                        refine hQ 2#64 mp1 fs m1 (Or.inr (Or.inr rfl)) (hmp1.trans hmsLen) rfl
                          (by framecalc) (fun h => absurd h (by decide))
                          (fun _ ctx ⟨_, hinv0⟩ => ?_)
                        refine unsat_root_false ctx
                          (decodeFastFacts fs nVars stride maxFacts) nFacts
                          (decodeFastBStack bs nVars stride maxDepth) idBv.toNat hidLt
                          (by have hsp0' : (ms.getD 3 0#64).toNat = 0 := hsp0
                              rw [hsp0'] at hinv0; exact hinv0) ?_
                        rw [decodeFastFacts_getD _ _ _ _ idBv.toNat (by omega)]
                        exact hContra ctx
                    · tactic =>
                        rename_i m1 mp1 mp1Eq hmp1 hm1
                        have hspPos : 0 < sp := by
                          have h : ms[3]'(by omega) ≠ 0#64 := by assumption
                          rw [hms3] at h; exact bv64_pos_of_ne0 h
                        have hmp1Eq : mp1 = ms.set 6 (ms.getD 6 0#64 + 1#64) := by
                          rw [mp1Eq, hms6]
                        refine lia_unsat_fast_pop
                          (R := array64 cert cs ⋆ R) (ms := ms) (mp1 := mp1) (m1 := m1)
                          (spBv := ms[3]'(by omega)) (strBv := ms[5]'(by omega))
                          hmsLen (hmp1.trans hmsLen) hnvLe hmfLe hmdLe hstrEq hspPos hspLe hidLt
                          hnfLe hms3 rfl hms5 rfl hfsLen hbsLen hBsBnd hContra (by framecalc) ?_
                        intro savedNBv mp3 fsC m3 hsnLt hmp3Len hfsCLen hm3 hmp3Eq hPopSem
                        have hmp3Eq' : mp3 = ((ms.set 6 (ms.getD 6 0#64 + 1#64)).set
                            1 (savedNBv + 1#64)).set 3 (ms.getD 3 0#64 - 1#64) := by
                          rw [hmp3Eq, hmp1Eq, hms3]
                        exact hQ 1#64 mp3 fsC m3 (Or.inr (Or.inl rfl)) hmp3Len hfsCLen
                          (by framecalc) (fun _ =>
                            lia_unsat_fast_pop_post hmsLen hspPos hsnLt hmfLe hcsLt hoff1 hmp3Eq'
                              hPopSem rfl rfl rfl rfl rfl rfl rfl) (fun h => absurd h (by decide))
                · intro Jend hJend
                  clear hVZero hvLe hvGe hvEq hVRec Jv v
                  exact lia_unsat_fast_check_contra hcNeMin hCoeffsZero hFactKind hFactDiv
                    hFactConst (hFail0 ms fs mV hmsLen rfl hm)
                      (fun hContra => hJend () mV ⟨rfl, hContra⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
