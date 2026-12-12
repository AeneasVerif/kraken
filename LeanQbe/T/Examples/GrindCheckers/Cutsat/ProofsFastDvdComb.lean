/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastFarkas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# FrameCalc WP Proof for `lia_dvdcomb_fast` (`GrindCheckers.Cutsat.ProofsFastDvdComb`)

Complete FrameCalc WP soundness proof (`set_option framecalc.check true`, `<= std3`) for Mode 0
divisibility combination (`OP_DVD_COMB`: `lia_dvdcomb_fast`), unified onto `RuleSemantics`
(`GrindScalarCoeff.i64`, `dvdcomb_weight_step_holds`, `dvdcomb_rule_holds`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

private theorem fdc_sep_cmfa_fa {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ R) m) : (F ⋆ A ⋆ (C ⋆ M ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem fdc_sep_fa_cmfa {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (C ⋆ M ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

private theorem fdc_sep_cmfa_a {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ R) m) : (A ⋆ (C ⋆ M ⋆ F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem fdc_sep_a_cmfa {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (C ⋆ M ⋆ F ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

/-! ## 4. `lia_dvdcomb_fast_wp` -/

private theorem dvdcomb_accum_step_holds (ctx : Context) (f : Fact) (w dNew q : BitVec 64)
    (accOld : Int) (hfHolds : f.holds ctx) (hwNe : w ≠ 0x8000000000000000#64)
    (hok : (f.kind = 2 ∧
            (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
             (wmag.toNat : Int) * f.div = (q.toNat : Int) * (dNew.toNat : Int))) ∨
           f.kind = 1)
    (hInv : Int.ofNat dNew.toNat ∣ accOld) :
    Int.ofNat dNew.toNat ∣ accOld + w.toInt * f.eval ctx :=
  GrindScalarCoeff.dvdcomb_weight_step_holds ctx f w.toInt (Int.ofNat dNew.toNat) accOld hfHolds
    (hok.imp (fun ⟨hfk2, hmul⟩ => ⟨hfk2, by
      have ⟨hfPos, _⟩ : 0 < f.div ∧ f.div ∣ f.eval ctx := by simpa [Fact.holds, hfk2] using hfHolds
      have ⟨_, hwInt⟩ := bv64_toSignedInt w hwNe
      have hfdEq : f.div = (f.div.toNat : Int) :=
        (Int.toNat_of_nonneg (Int.le_of_lt hfPos)).symm
      rw [hwInt, hfdEq]
      exact signedInt_dvd_mul_of_mag_eq _ (Int.ofNat.inj (by
        change ((if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w).toNat * f.div.toNat : Nat) =
          ((q.toNat * dNew.toNat : Nat) : Int)
        rw [Int.natCast_mul, Int.natCast_mul, ← hfdEq]; exact hmul))⟩) id)
    hInv

private theorem lia_dvdcomb_fast_finish_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {cert mPtr facts acc : BitVec 64} {cs ms fs asJ : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts stride : Nat}
    {nfBv stBv nslotsBv dNew rflag offJ : BitVec 64}
    (hmsLen : ms.length = 8) (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536)
    (hstrEq : stride = nVars + 3) (hnfLt : nFacts < maxFacts)
    (hfsLen : fs.length = maxFacts * stride) (hasJLen : asJ.length = 4 * (nVars + 1) + 4)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hstBv : stBv.toNat = stride) (hnslots : nslotsBv.toNat = nVars + 1)
    (hdNewPos : 0 < dNew.toNat)
    (hmJ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hInv : ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
      Int.ofNat dNew.toNat ∣ acc128Eval ctx asJ nVars)
    (hFail : ∀ fs' m', fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offJ →
      (∀ idx, idx < nFacts → decodeFastFact fs' nVars stride idx =
        decodeFastFact fs nVars stride idx) →
      (∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (opMul (.var nfBv) (.var stBv)) fun p0 =>
      Expr.let_ (opMul (.var p0.fst) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
      Expr.store (t := i64) (.imm 2) (.var p2.fst)
      (Expr.let_ (opAdd (.var p0.fst) (.imm 1)) fun p3 =>
      Expr.let_ (opMul (.var p3.fst) (.imm 8)) fun p4 =>
      Expr.let_ (opAdd (.var facts) (.var p4.fst)) fun p5 =>
      Expr.store (t := i64) (.var dNew) (.var p5.fst)
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_ (opCmp .ult (.var p.fst) (.var nslotsBv)) fun p6 =>
              Expr.jnz (.var p6.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun pOk =>
                        Expr.let_ (opCmp .eq (.var pOk.fst) (.imm 0)) fun p15 =>
                        Expr.jnz (.var p15.fst) eDivRet0
                        (Expr.let_ (opAdd (.var p.fst) (.imm 1)) fun p16 =>
                        Expr.jump Js.fst (.var p16.fst, ())))
                      Blocks.nil)
                  fun Jok =>
                    Expr.let_ (opCmp .ne (.var rflag) (.imm 0)) fun pRf =>
                    Expr.jnz (.var pRf.fst)
                      (eFastFinishSlotAddr acc facts p0.fst p.fst fun aPtr fPtr =>
                        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
                          (.var aPtr, .var dNew, .var fPtr, ()) fun p14 =>
                        Expr.jump Jok.fst (.var p14.fst, ()))
                      (eFastFinishSlotAddr acc facts p0.fst p.fst fun aPtr fPtr =>
                        Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
                          (.var aPtr, .var fPtr, ()) fun p14 =>
                        Expr.jump Jok.fst (.var p14.fst, ())))
                (Expr.let_ (opMul (.imm 1) (.imm 8)) fun p16a =>
                Expr.let_ (opAdd (.var mPtr) (.var p16a.fst)) fun p18 =>
                Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun p17 =>
                Expr.store (t := i64) (.var p17.fst) (.var p18.fst)
                (Expr.let_ (opMul (.imm 6) (.imm 8)) fun p19a =>
                Expr.let_ (opAdd (.var mPtr) (.var p19a.fst)) fun p19 =>
                Expr.store (t := i64) (.var offJ) (.var p19.fst)
                (Expr.ret (.imm (t := i64) 1, ())))))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (.imm 0, ())))) mJ := by
  let slotPred : Nat → BitVec 64 → Prop := fun u v =>
    (rflag ≠ 0#64 → v.toInt = (acc128Val asJ u).emod (Int.ofNat dNew.toNat)) ∧
    (rflag = 0#64 → v.toInt = acc128Val asJ u)
  refine fast_acc_finish_skeleton (kindArg := .imm 2) (divArg := .var dNew)
    (kindVal := 2#64) (divVal := dNew) (slotPred := slotPred)
    (slotBody := fun dst s Jf =>
      Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun pOk =>
          Expr.let_ (opCmp .eq (.var pOk.fst) (.imm 0)) fun p15 =>
          Expr.jnz (.var p15.fst) eDivRet0
            (Expr.let_ (opAdd (.var s) (.imm 1)) fun p16 => Expr.jump Jf (.var p16.fst, ())))
          Blocks.nil)
        fun Jok =>
          Expr.let_ (opCmp .ne (.var rflag) (.imm 0)) fun pRf =>
          Expr.jnz (.var pRf.fst)
            (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
                (.var aPtr, .var dNew, .var fPtr, ()) fun p14 =>
              Expr.jump Jok.fst (.var p14.fst, ()))
            (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
                (.var aPtr, .var fPtr, ()) fun p14 =>
              Expr.jump Jok.fst (.var p14.fst, ())))
    (Or.inr rfl) (Or.inl rfl)
    hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen hnfBv hnfVal hstBv hnslots hmJ ?_ ?_
  · intro s fsF mF Jf hsLt hfsFLen hdstEq hmF hNext
    have hdstBnd : nFacts * stride + stride ≤ fsF.length := by
      rw [hfsFLen, hfsLen]; exact mul_step_le hnfLt
    let Jpost : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨ret, ()⟩ m' =>
      ∃ v' : BitVec 64, (ret = 0#64 ∨ ret = 1#64) ∧
        (array64 cert cs ⋆ array64 mPtr ms ⋆
          array64 facts (fsF.set (nFacts * stride + 2 + s.toNat) v') ⋆
          array64 acc asJ ⋆ R) m' ∧ (ret = 1#64 → slotPred s.toNat v')
    refine wp_join_tup _ _ Jpost ?_ ?_
    · rintro ⟨ret, ⟨⟩⟩ m' ⟨v', hret, hm', hok⟩
      refine wp_eq_imm_jnz (fun _ => hFail _ m' (by simp [hfsFLen]) hm')
        (fun hne => hNext v' m' hm' (hok (bv64_eq1 hret hne)))
    · intro Jok hJok
      refine wp_ne_imm_jnz (fun hrf => ?_) (fun hrf => ?_)
      · refine acc128_finish_mod_slot_step hFinMod (fsS := fsF)
          (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
          hnvLe hstrEq hasJLen hdstEq hdstBnd hsLt (fdc_sep_cmfa_fa hmF) ?_
        intro ret v' m' hret hm' hok
        exact hJok (ret, ()) m' ⟨v', hret, fdc_sep_fa_cmfa hm', fun h1 =>
          ⟨fun _ => (hok h1).2.2, fun h0 => absurd h0 hrf⟩⟩
      · refine acc128_finish_slot_jump hFin (fsS := fsF)
          (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
          hnvLe hstrEq hasJLen hdstEq hdstBnd hsLt (fdc_sep_cmfa_fa hmF) ?_
        intro ret v' m' hret hm' hok
        exact hJok (ret, ()) m' ⟨v', hret, fdc_sep_fa_cmfa hm', fun h1 =>
          ⟨fun hne => absurd hrf hne, fun _ => hok h1⟩⟩
  · intro ms' fsF m' hms'Len hfsFLen hm' hms'Eq hFPres hFk hFd hFvals
    refine hOk ms' fsF m' hms'Len hfsFLen hm' hms'Eq hFPres fun ctx hAll =>
      (GrindScalarCoeff.i64 nVars maxFacts 0 stride).dvdcomb_rule_holds ctx asJ fsF nFacts
        (Int.ofNat dNew.toNat) (decide (rflag ≠ 0#64)) (Int.ofNat_lt.mpr hdNewPos)
        (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hFk]; rfl)
        (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hFd])
        (by
          unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
          by_cases hrf : rflag = 0#64
          · simp only [hrf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            simpa only [Nat.add_zero] using (hFvals 0 (Nat.zero_lt_succ _)).2 hrf
          · simp only [hrf, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            simpa only [Nat.add_zero] using (hFvals 0 (Nat.zero_lt_succ _)).1 hrf)
        (fun v hv => by
          have hv' : v < nVars := hv
          unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv',
            Option.map_some, Option.getD_some]
          by_cases hrf : rflag = 0#64
          · simp only [hrf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            simpa [show nFacts * stride + 2 + (v + 1) = nFacts * stride + 3 + v by omega]
              using (hFvals (v + 1) (Nat.succ_lt_succ hv')).2 hrf
          · simp only [hrf, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            simpa [show nFacts * stride + 2 + (v + 1) = nFacts * stride + 3 + v by omega]
              using (hFvals (v + 1) (Nat.succ_lt_succ hv')).1 hrf)
        (hInv ctx hAll)

private abbrev eFastCheckDvd
    (w wShr fd q dNew : BitVec 64) (Jchk : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _ =>
      Blocks.cons
        (fun pWmag =>
          Expr.let_ { sig := [i64, i64], code := OpCode.umulw 64, args :=
            (Arg.var pWmag.fst, Arg.var fd, ()) } fun pL =>
          Expr.let_ { sig := [i64, i64], code := OpCode.umulw 64, args :=
            (Arg.var q, Arg.var dNew, ()) } fun pR =>
          Expr.let_ (opCmp .ne (.var pL.fst) (.var pR.fst)) fun pLoNe =>
          Expr.jnz (.var pLoNe.fst) eDivRet0
          (Expr.let_ (opCmp .ne (.var pL.snd.fst) (.var pR.snd.fst)) fun pHiNe =>
          Expr.jnz (.var pHiNe.fst) eDivRet0
          (Expr.jump Jchk ())))
        Blocks.nil)
    fun Jwm =>
      Expr.let_ (opCmp .ne (.var wShr) (.imm 0)) fun pWn =>
      Expr.jnz (.var pWn.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
          (Arg.imm 0, Arg.var w, ()) } fun pNegW =>
        Expr.jump Jwm.fst (.var pNegW.fst, ()))
        (Expr.jump Jwm.fst (.var w, ()))

private theorem lia_dvdcomb_fast_check_dvd {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mJ : Mem 64} {w q dNew fd : BitVec 64} {Jchk : Cont []}
    (hFail : Q (0#64, ()) mJ)
    (hOk : (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
            (wmag.toNat : Int) * Int.ofNat fd.toNat = (q.toNat : Int) * (dNew.toNat : Int)) →
      Jchk () mJ) :
    wp Γ Q X (eFastCheckDvd w (w >>> OfNat.ofNat 63) fd q dNew Jchk) mJ := by
  refine wp_join_tup _ _ (fun ⟨wm, ()⟩ m3 => mJ = m3 ∧
    wm = if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w) ?_ ?_
  · rintro ⟨wm, ⟨⟩⟩ m3 ⟨hm3, hwm⟩
    rcases hm3 with rfl
    sym =>
      fsteps_nogrp
      · tactic =>
          have hloEq : wm * fd = q * dNew := by assumption
          have hhiEq : BitVec.ofNat 64 (wm.toNat * fd.toNat / 2 ^ 64) =
              BitVec.ofNat 64 (q.toNat * dNew.toNat / 2 ^ 64) := by assumption
          rw [← hwm]
          have hloN : (wm.toNat * fd.toNat) % 2 ^ 64 = (q.toNat * dNew.toNat) % 2 ^ 64 := by
            simpa [BitVec.toNat_mul] using congrArg BitVec.toNat hloEq
          have hhiL : wm.toNat * fd.toNat / 2 ^ 64 < 2 ^ 64 :=
            Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' wm.isLt fd.isLt)
          have hhiR : q.toNat * dNew.toNat / 2 ^ 64 < 2 ^ 64 :=
            Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' q.isLt dNew.isLt)
          have hhiN : wm.toNat * fd.toNat / 2 ^ 64 = q.toNat * dNew.toNat / 2 ^ 64 := by
            have := congrArg BitVec.toNat hhiEq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhiL,
              Nat.mod_eq_of_lt hhiR] at this
            exact this
          have hnatEq : wm.toNat * fd.toNat = q.toNat * dNew.toNat := by
            have h1 := Nat.div_add_mod (wm.toNat * fd.toNat) (2 ^ 64)
            have h2 := Nat.div_add_mod (q.toNat * dNew.toNat) (2 ^ 64)
            omega
          change (wm.toNat : Int) * (fd.toNat : Int) = (q.toNat : Int) * (dNew.toNat : Int)
          rw [← Int.natCast_mul, ← Int.natCast_mul, hnatEq]
  · intro Jwm hJwm
    sym =>
      fsteps_nogrp
      · tactic =>
          have hne : w >>> 63#64 ≠ 0#64 := by assumption
          exact hJwm (0#64 - w, ()) mJ ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
      · tactic =>
          have heq : w >>> 63#64 = 0#64 := by assumption
          exact hJwm (w, ()) mJ ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

private theorem lia_dvdcomb_fast_j_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {cert mPtr facts acc : BitVec 64} {cs ms fs asJ : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts stride : Nat}
    {nfBv stBv nslotsBv dNew offJ j : BitVec 64} {Jj : Cont [i64, i64]}
    (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3)
    (hnfLe : nFacts ≤ maxFacts) (hfsLen : fs.length = maxFacts * stride)
    (hasJLen : asJ.length = 4 * (nVars + 1) + 4) (hcsLt : cs.length < 2 ^ 58)
    (hnfVal : nfBv.toNat = nFacts) (hstBv : stBv.toNat = stride)
    (hnslots : nslotsBv.toNat = nVars + 1)
    (hoffBnd : offJ.toNat + 3 ≤ cs.length)
    (hmJ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hFail : ∀ as' m', as'.length = asJ.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m')
    (hNext : ∀ (fid w q : BitVec 64) (asS : List (BitVec 64)) (mS : Mem 64),
      asS.length = asJ.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asS ⋆ R) mS →
      fid.toNat < nFacts →
      w ≠ 0x8000000000000000#64 →
      (((decodeFastFact fs nVars stride fid.toNat).kind = 2 ∧
        (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
         (wmag.toNat : Int) * (decodeFastFact fs nVars stride fid.toNat).div =
           (q.toNat : Int) * (dNew.toNat : Int))) ∨
       (decodeFastFact fs nVars stride fid.toNat).kind = 1) →
      (∀ u, u < nVars + 1 →
        acc128Val asS u = acc128Val asJ u + w.toInt * (fs.getD (fid.toNat * stride + 2 +
          u) 0#64).toInt) →
      Jj (offJ + 3#64, j + 1#64, ()) mS) :
    wp Γ Q X
      (Expr.let_ (opMul (.var offJ) (.imm 8)) fun p0 =>
      Expr.let_ (opAdd (.var cert) (.var p0.fst)) fun p1 =>
      Expr.load i64 (.var p1.fst) fun ldId =>
      Expr.let_ (opAdd (.var offJ) (.imm 1)) fun p2 =>
      Expr.let_ (opMul (.var p2.fst) (.imm 8)) fun p3 =>
      Expr.let_ (opAdd (.var cert) (.var p3.fst)) fun p4 =>
      Expr.load i64 (.var p4.fst) fun ldW =>
      Expr.let_ (opAdd (.var offJ) (.imm 2)) fun p2q =>
      Expr.let_ (opMul (.var p2q.fst) (.imm 8)) fun p3q =>
      Expr.let_ (opAdd (.var cert) (.var p3q.fst)) fun p4q =>
      Expr.load i64 (.var p4q.fst) fun ldQ =>
      Expr.let_ (opAdd (.var offJ) (.imm 3)) fun pOff =>
      Expr.let_ (opCmp .uge (.var ldId) (.var nfBv)) fun pBadId =>
      Expr.jnz (.var pBadId.fst) eDivRet0
      (Expr.let_ (opCmp .eq (.var ldW) (.imm (t := i64) 0x8000000000000000#64)) fun pBadW =>
      Expr.jnz (.var pBadW.fst) eDivRet0
      (Expr.let_ (opMul (.var ldId) (.var stBv)) fun pFb =>
      Expr.let_ (opMul (.var pFb.fst) (.imm 8)) fun pFb8 =>
      Expr.let_ (opAdd (.var facts) (.var pFb8.fst)) fun pFkP =>
      Expr.load i64 (.var pFkP.fst) fun ldFk =>
      Expr.group (sig := [[]])
        (fun _ =>
          Blocks.cons
            (fun _ =>
              eFastAccumLoop acc facts pFb.fst nslotsBv ldW
                (Expr.let_ (opAdd (.var j) (.imm 1)) fun pj1 =>
                Expr.jump Jj (.var pOff.fst, .var pj1.fst, ())))
            Blocks.nil)
        fun Jchk =>
          Expr.let_ (opCmp .eq (.var ldFk) (.imm 2)) fun pFk2 =>
          Expr.jnz (.var pFk2.fst)
            (Expr.let_ (opAdd (.var pFb.fst) (.imm 1)) fun pfd1 =>
            Expr.let_ (opMul (.var pfd1.fst) (.imm 8)) fun pfd2 =>
            Expr.let_ (opAdd (.var facts) (.var pfd2.fst)) fun pfd3 =>
            Expr.load i64 (.var pfd3.fst) fun ldFd =>
            Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
              (Arg.var ldW, Arg.imm 63, ()) } fun pWneg =>
            eFastCheckDvd ldW pWneg.fst ldFd ldQ dNew Jchk.fst)
            (Expr.let_ (opCmp .ne (.var ldFk) (.imm 1)) fun pFkN1 =>
            Expr.jnz (.var pFkN1.fst) eDivRet0
            (Expr.jump Jchk.fst ()))))) mJ := by
  have hoff58 : offJ.toNat < 2 ^ 58 := by omega
  obtain ⟨hc0, hcr0, hc1, hc2⟩ := bv_mul8_div8 (x := offJ) rfl hoff58
  have hcr1 : (offJ.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = offJ.toNat + 1 :=
    nat_add_k_mul8_div8 offJ.toNat 1 (by omega)
  sym =>
    fsteps_nogrp
    · tactic => exact hFail asJ mJ rfl hmJ
    · tactic => exact hFail asJ mJ rfl hmJ
    · tactic =>
        let fid : BitVec 64 := cs[offJ.toNat]'(by omega)
        let w : BitVec 64 := cs[offJ.toNat + 1]'(by omega)
        let q : BitVec 64 := cs[offJ.toNat + 2]'(by omega)
        have hidLt : fid.toNat < nFacts := by
          have h : ¬ nfBv.toNat ≤ (cs[offJ.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
              rw [hcr0]; omega)).toNat := by assumption
          simp only [hcr0, hnfVal] at h; exact Nat.lt_of_not_ge h
        have hwNe : w ≠ 0x8000000000000000#64 := by
          have h : cs[(offJ.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
              rw [hcr1]; omega) ≠ 0x8000000000000000#64 := by assumption
          simp only [hcr1] at h; exact h
        obtain ⟨hfbaseEq, hfbaseBnd, hfb80, hfb81, _⟩ := fast_slot_mul_props fid stBv
          nVars fid.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq (by omega) hfsLen rfl hstBv
        have hidMatch : cs[(offJ * 8#64).toNat / 8]'(by rw [hc0]; omega) = fid := by
          simp only [hc0]; rfl
        have hwMatch : cs[((offJ + 1#64) * 8#64).toNat / 8]'(by rw [hc1]; omega) = w := by
          simp only [hc1]; rfl
        have hqMatch : cs[((offJ + 2#64) * 8#64).toNat / 8]'(by rw [hc2]; omega) = q := by
          simp only [hc2]; rfl
        simp only [hidMatch, hwMatch, hqMatch]
        generalize hfbaseV : fid * stBv = fbaseBv at hfbaseEq hfb80 hfb81 ⊢
        have hfbRaw0 : fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = fid.toNat * stride :=
          (bv_mul8_div8 hfbaseEq (by
            have := Nat.mul_le_mul (show fid.toNat ≤ 65536 by omega) (show stride ≤ 65539 by omega)
            omega)).2.1
        clear hidMatch hwMatch hqMatch
        sym =>
          fsteps_nogrp
          · tactic =>
              have hfkFact : (decodeFastFact fs nVars stride fid.toNat).kind =
                  (fs[fid.toNat * stride]'(by omega)).toNat := by
                unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem fs _ (by omega)]
              refine wp_join_tup _ _ (fun _ m2 => mJ = m2 ∧
                (((decodeFastFact fs nVars stride fid.toNat).kind = 2 ∧
                  (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
                   (wmag.toNat : Int) * (decodeFastFact fs nVars stride fid.toNat).div =
                     (q.toNat : Int) * (dNew.toNat : Int))) ∨
                 (decodeFastFact fs nVars stride fid.toNat).kind = 1)) ?_ ?_
              · rintro ⟨⟩ m2 ⟨hm2, hOkKind⟩
                rcases hm2 with rfl
                refine acc128_mul_add_loop hMulAdd (fbaseBv := fbaseBv) (nslotsBv := nslotsBv)
                  (w := w) (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                  hnvLe hstrEq hasJLen hfbaseEq hfbaseBnd hnslots (fdc_sep_cmfa_fa hmJ)
                  (fun as' m' hal hm' => hFail as' m' hal (fdc_sep_fa_cmfa hm')) ?_
                intro asS mS hasSLen hmS hSdone
                change Jj (offJ + 3#64, j + 1#64, ()) mS
                exact hNext fid w q asS mS hasSLen (fdc_sep_fa_cmfa hmS) hidLt hwNe hOkKind hSdone
              · intro Jchk hJchk
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hfkEq2 : fs[fid.toNat * stride]'(by omega) = OfNat.ofNat 2 := by
                        simpa only [hfbRaw0] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            rw [hfbRaw0]; omega) = OfNat.ofNat 2)
                      have hkind2 : (decodeFastFact fs nVars stride fid.toNat).kind = 2 := by
                        rw [hfkFact, hfkEq2]; rfl
                      let fd := fs[fid.toNat * stride + 1]'(by omega)
                      have hdivEq : (decodeFastFact fs nVars stride fid.toNat).div =
                          Int.ofNat fd.toNat := by
                        unfold decodeFastFact; dsimp only
                        rw [getD0_eq_getElem fs _ (by omega)]
                      have hfdMatch : fs[((fbaseBv + 1#64) * 8#64).toNat / 8]'(by
                          rw [hfb81]; omega) = fd := by simp only [hfb81]; rfl
                      simp only [hfdMatch]
                      refine lia_dvdcomb_fast_check_dvd (w := w) (q := q) (dNew := dNew) (fd := fd)
                        (hFail asJ mJ rfl hmJ) fun hmul =>
                        hJchk () mJ ⟨rfl, Or.inl ⟨hkind2, by rw [hdivEq]; exact hmul⟩⟩
                  · tactic => exact hFail asJ mJ rfl hmJ
                  · tactic =>
                      have hfkEq1 : fs[fid.toNat * stride]'(by omega) = OfNat.ofNat 1 := by
                        simpa only [hfbRaw0] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            rw [hfbRaw0]; omega) = OfNat.ofNat 1)
                      exact hJchk () mJ ⟨rfl, Or.inr (by rw [hfkFact, hfkEq1]; rfl)⟩

/-- WP soundness of `lia_dvdcomb_fast`. -/
public theorem lia_dvdcomb_fast_wp (Γ : Env)
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec) :
    ∀ xs m Q X, liaStepFastAccSpec xs m Q X → Func.wp Γ lia_dvdcomb_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, ⟨⟩⟩ m Q X hPre
  rcases hPre with ⟨cs, ms, fs, as, R, hcw, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos,
    hnfLe, hstrEq, hfsLen, hasLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  obtain ⟨hms0, _, hms1, hms2, _, _, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_dvdcomb_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic =>
        have hnfLt : nFacts < maxFacts := by
          dsimp only [nFacts, maxFacts]
          rw [← hms1, ← hms2]; exact Nat.lt_of_not_ge ‹¬ (ms[16 / 8]'_).toNat ≤ (ms[8 / 8]'_).toNat›
        have hlt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff3 : off0 + 3 ≤ cs.length := by
          have h3 : BitVec.toNat (OfNat.ofNat 3 : BitVec 64) = 3 := rfl
          have hnot : ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat + 3) % 2 ^ 64 := by
            simpa only [h3] using (by assumption :
              ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat +
                BitVec.toNat (OfNat.ofNat 3 : BitVec 64)) % 2 ^ 64)
          rw [hms6, hcw, Nat.mod_eq_of_lt (by omega)] at hnot; exact Nat.le_of_not_lt hnot
        obtain ⟨hc80, hcr0, hc81, hc82⟩ :=
          bv_mul8_div8 (x := ms[48 / 8]'(by omega)) (n := off0) (by rw [hms6]) hlt58
        have hcr2 : ((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
            off0 + 2 := by rw [hms6]; exact nat_add_k_mul8_div8 off0 2 (by omega)
        let dNew : BitVec 64 := cs[off0]'(by omega)
        let rflag : BitVec 64 := cs[off0 + 1]'(by omega)
        let k : BitVec 64 := cs[off0 + 2]'(by omega)
        have hdNewPos : 0 < dNew.toNat := by
          have hne : cs[off0]'(by omega) ≠ 0 := by
            simpa only [hcr0] using (by assumption :
              cs[(ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                rw [hcr0]; omega) ≠ 0)
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        have hkPos : 1 ≤ k.toNat := by
          have hne : cs[off0 + 2]'(by omega) ≠ 0 := by
            simpa only [hcr2] using (by assumption :
              cs[((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                rw [hcr2]; omega) ≠ 0)
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        have hkMax : k.toNat ≤ 0x0fffffff := by
          have hgt : ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) < (cs[off0 + 2]'(by
            omega)).toNat := by
            simpa only [hcr2] using (by assumption :
              ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                (cs[((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  rw [hcr2]; omega)).toNat)
          change ¬ 0x0fffffff < k.toNat at hgt; exact Nat.le_of_not_lt hgt
        have hoffEnd : off0 + 3 + 3 * k.toNat ≤ cs.length := by
          have h3 : BitVec.toNat (OfNat.ofNat 3 : BitVec 64) = 3 := rfl
          have hovf : ¬ cwords.toNat <
              ((ms[48 / 8]'(by omega)).toNat + 3 + 3 * (cs[off0 + 2]'(by omega)).toNat) % 2 ^ 64 :=
                by
            simpa only [hcr2, h3] using (by assumption :
              ¬ cwords.toNat <
                ((ms[48 / 8]'(by omega)).toNat + BitVec.toNat (OfNat.ofNat 3 : BitVec 64) +
                  BitVec.toNat (OfNat.ofNat 3 : BitVec 64) *
                    (cs[((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 *
                      (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hcr2]; omega)).toNat) % 2 ^ 64)
          rw [hms6, hcw] at hovf
          have h258 : 2 ^ 58 + 3 + 3 * 0x0fffffff < 2 ^ 64 := by decide
          change ¬ cs.length < (off0 + 3 + 3 * k.toNat) % 2 ^ 64 at hovf
          rw [Nat.mod_eq_of_lt (by omega)] at hovf; exact Nat.le_of_not_lt hovf
        let nslotsBv := ms[0]'(by omega) + 1#64
        have hnslots : nslotsBv.toNat = nVars + 1 :=
          (bv64_add1_toNat (ms[0]'(by omega)) (by rw [hms0]; omega)).trans (by rw [hms0])
        refine acc128_zero_loop (acc := acc) (m := m) (nslotsBv := nslotsBv)
          (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R)
          hnvLe hasLen hnslots (fdc_sep_cmfa_a hm) ?_
        intro asZ mZ hasZLen hmZ0 hz0
        have hmZ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
            array64 acc asZ ⋆ R) mZ := fdc_sep_a_cmfa hmZ0
        have hEval0 : ∀ ctx, acc128Eval ctx asZ nVars = 0 :=
          fun ctx => acc128Eval_zero ctx asZ nVars hz0
        let I_j : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨offJ, j, ()⟩ mJ =>
          ∃ asJ : List (BitVec 64), asJ.length = as.length ∧
            (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ ∧
            j.toNat ≤ k.toNat ∧ offJ.toNat = off0 + 3 + 3 * j.toNat ∧
            ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
              Int.ofNat dNew.toNat ∣ acc128Eval ctx asJ nVars
        refine wp_while_record_mem id (fun p => k.toNat - p.2.1.toNat) I_j
          (fun Jj hJj => hJj (ms[48 / 8]'(by omega) + 3#64, 0#64, ()) mZ
            ⟨asZ, hasZLen, hmZ, Nat.zero_le _,
              (bv64_add_k_toNat (ms[48 / 8]'(by omega)) 3 (by rw [hms6]; omega)).trans
                (by rw [hms6]; exact (Nat.add_zero _).symm),
              fun ctx _ => by rw [hEval0 ctx]; exact Int.dvd_zero _⟩) ?_
        rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨asJ, hasJLen, hmJ, hjLe, hoffJ, hInvJ⟩ hJRec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hjLt0 => ?_) (fun hjGe0 => ?_)
        · have hjLt : j.toNat < k.toNat := by
            dsimp only at hjLt0; simp only [hc82] at hjLt0; exact hjLt0
          have hdMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by rw [hc80]; omega) =
              dNew := by simp only [hc80]; rfl
          simp only [hdMatch]
          refine lia_dvdcomb_fast_j_step hMulAdd
            (nfBv := ms[8 / 8]'(by omega)) (stBv := ms[40 / 8]'(by omega))
            (nslotsBv := nslotsBv) (dNew := dNew)
            hnvLe hmfLe hstrEq hnfLe hfsLen (hasJLen.trans hasLen) hcsLt
            (by rw [hms1]) (by rw [hms5]) hnslots (by omega) hmJ
            (fun as' m' hal hm' => hFail0 fs as' m' rfl (hal.trans hasJLen) hm') ?_
          intro fid w q asS mS hasSLen hmS hidLt hwNe hOkKind hSdone
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
          have ho3 : (offJ + 3#64).toNat = offJ.toNat + 3 := bv64_add_k_toNat offJ 3 (by omega)
          refine hJRec (offJ + 3#64, j + 1#64, ()) mS
            (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
            ⟨asS, hasSLen.trans hasJLen, hmS, hj1 ▸ hjLt, by rw [ho3, hj1, hoffJ]; omega, ?_⟩
          intro ctx hAll
          rw [acc128Eval_step_of_sdone ctx asJ asS fs nVars stride fid.toNat w hSdone]
          exact dvdcomb_accum_step_holds ctx (decodeFastFact fs nVars stride fid.toNat) w dNew q
            (acc128Eval ctx asJ nVars) (hAll fid.toNat hidLt) hwNe hOkKind (hInvJ ctx hAll)
        · have hjEq : j.toNat = k.toNat := by
            dsimp only at hjGe0; simp only [hc82] at hjGe0; exact Nat.le_antisymm hjLe hjGe0
          have hdMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by rw [hc80]; omega) =
              dNew := by simp only [hc80]; rfl
          have hrfMatch : cs[((ms[48 / 8]'(by omega) + 1#64) * 8#64).toNat / 8]'(by
              rw [hc81]; omega) = rflag := by simp only [hc81]; rfl
          simp only [hdMatch, hrfMatch]
          refine lia_dvdcomb_fast_finish_tail hFin hFinMod
            (nfBv := ms[8 / 8]'(by omega)) (stBv := ms[40 / 8]'(by omega))
            (nslotsBv := nslotsBv) (dNew := dNew) (rflag := rflag) (offJ := offJ)
            hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen (hasJLen.trans hasLen)
            hms1 (by rw [hms1]) (by rw [hms5]) hnslots hdNewPos hmJ hInvJ
            (fun fs' m' hfl hm' => hFail0 fs' asJ m' hfl hasJLen hm') ?_
          intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq hFPres hFholds
          refine hQ 1#64 ms' fs' asJ m' (Or.inr rfl) hms'Len hfs'Len hasJLen hm' (fun _ => ?_)
          have ⟨hCfg, hSp, hNf1, hOffGe, hOffLe⟩ := fast_meta_set16_post ms ms' offJ nFacts
            maxFacts cs.length hmsLen rfl hnfLt hmfLe (by omega) (by omega) (by rw [hms'Eq, hms1])
          exact ⟨⟨hms'Len, hCfg⟩, hSp, hNf1, by omega, hOffGe, hOffLe, hFPres, hFholds⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
