/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastFarkas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# FrameCalc WP Proof for `lia_dvdcomb_fast` (`GrindCheckers.Cutsat.ProofsFastDvdComb`)

Complete FrameCalc WP soundness proof (`set_option framecalc.check true`, `<= std3`) for Mode 0
divisibility combination (`OP_DVD_COMB`: `lia_dvdcomb_fast`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 4. `lia_dvdcomb_fast_wp` -/

private theorem acc128_finish_slot_jump {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    {facts acc : BitVec 64} {fsS as : List (BitVec 64)} {R : Mem 64 → Prop} {mS : Mem 64}
    {nVars stride nFacts : Nat} {dst s : BitVec 64} {J : Cont [i64]}
    (_hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hasLen : as.length = 4 * (nVars + 1) + 4)
    (hdstEq : dst.toNat = nFacts * stride) (hdstBnd : nFacts * stride + stride ≤ fsS.length)
    (hsLt : s.toNat < nVars + 1)
    (hmS : (array64 facts fsS ⋆ array64 acc as ⋆ R) mS)
    (hNext : ∀ (ret v' : BitVec 64) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 1#64) →
      (array64 facts (fsS.set (nFacts * stride + 2 + s.toNat) v') ⋆ array64 acc as ⋆ R) m' →
      (ret = 1#64 → v'.toInt = acc128Val as s.toNat) →
      J (ret, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 4, Arg.var s, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var p3.fst, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var dst, Arg.imm 8, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var p5.fst, ()) } fun p6 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 2, Arg.imm 8, ()) } fun p7 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p6.fst, Arg.var p7.fst, ()) } fun p8 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var s, Arg.imm 8, ()) } fun p8b =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p8.fst, Arg.var p8b.fst, ()) } fun p8c =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish" (Arg.var p4.fst,
        Arg.var p8c.fst, ()) fun p9 =>
      Expr.jump J (Arg.var p9.fst, ())) mS := by
  have hfsMax : fsS.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (by framecalc : (array64 facts fsS ⋆ (array64 acc as ⋆ R)) mS)
  have h4s8 : ((4 : BitVec 64) * s) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (4 * s.toNat)) := by
    apply BitVec.eq_of_toNat_eq; bv_omega
  have hdstAddr : facts + dst * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) + s *
    (8 : BitVec 64) =
      facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + s.toNat)) := by
    have h1 : dst * (8 : BitVec 64) + ((2 : BitVec 64) * (8 : BitVec 64) + s * (8 : BitVec 64)) =
        BitVec.ofNat 64 (8 * (nFacts * stride + 2 + s.toNat)) := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    rw [BitVec.add_assoc, BitVec.add_assoc, h1]
  have hidxLt : nFacts * stride + 2 + s.toNat < fsS.length := by omega
  sym =>
    fsteps
    · tactic =>
        apply wp_call_of_spec
        apply hFin
        dsimp only [liaAcc128FinishSpec, vals, Tup.map, Arg.val]
        have hslice := array64_slice_out acc as (4 * s.toNat) 4 (by omega)
        have hcell := array64_cell_out facts fsS (nFacts * stride + 2 + s.toNat) hidxLt
        have hmSplit : (array64 (acc + ((4 : BitVec 64) * s) * (8 : BitVec 64)) ((as.drop (4 *
          s.toNat)).take 4) ⋆
            cell64 (facts + dst * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) + s *
              (8 : BitVec 64))
              (fsS[nFacts * stride + 2 + s.toNat]'hidxLt) ⋆
            (array64 acc (as.take (4 * s.toNat)) ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat + 4))) (as.drop (4 * s.toNat + 4)) ⋆
              array64 facts (fsS.take (nFacts * stride + 2 + s.toNat)) ⋆
              array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + s.toNat + 1)))
                (fsS.drop (nFacts * stride + 2 + s.toNat + 1)) ⋆ R)) mS := by
          rw [h4s8, hdstAddr]
          have hm1 := hmS
          rw [hcell, hslice] at hm1
          clear hmS
          framecalc
        refine ⟨(as.drop (4 * s.toNat)).take 4, fsS[nFacts * stride + 2 + s.toNat]'hidxLt, _,
          by simp; omega, hmSplit, ?_⟩
        intro ret v' m' hret hm' hok
        have hmRe : (array64 facts (fsS.set (nFacts * stride + 2 + s.toNat) v') ⋆
            array64 acc as ⋆ R) m' := by
          rw [h4s8, hdstAddr] at hm'
          have h1 : ((cell64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + s.toNat))) v' ⋆
              (array64 facts (fsS.take (nFacts * stride + 2 + s.toNat)) ⋆
                array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + s.toNat + 1)))
                  (fsS.drop (nFacts * stride + 2 + s.toNat + 1)))) ⋆
              ((array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat))) ((as.drop (4 *
                s.toNat)).take 4) ⋆
                (array64 acc (as.take (4 * s.toNat)) ⋆
                  array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat + 4))) (as.drop (4 * s.toNat +
                    4)))) ⋆
                R)) m' := by framecalc
          rw [array64_cell_in facts fsS (nFacts * stride + 2 + s.toNat) v' hidxLt,
            ← hslice] at h1
          clear hm'
          framecalc
        change J (ret, ()) m'
        exact hNext ret v' m' hret hmRe (fun h1 => by
          have hv := hok h1
          rw [acc128Val_slice_take as s.toNat (by omega)] at hv
          exact hv)

private theorem dvdcomb_accum_step_holds (ctx : Context) (f : Fact) (w dNew q : BitVec 64)
    (accOld : Int)
    (hfHolds : f.holds ctx)
    (hwNe : w ≠ 0x8000000000000000#64)
    (hok : (f.kind = 2 ∧
            (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
             (wmag.toNat : Int) * f.div = (q.toNat : Int) * (dNew.toNat : Int))) ∨
           f.kind = 1)
    (hInv : Int.ofNat dNew.toNat ∣ accOld) :
    Int.ofNat dNew.toNat ∣ accOld + w.toInt * f.eval ctx := by
  apply Int.dvd_add hInv
  rcases hok with ⟨hfk2, hmul⟩ | hfk1
  · have ⟨_, hfdDvd⟩ : 0 < f.div ∧ f.div ∣ f.eval ctx := by
      simpa [Fact.holds, hfk2] using hfHolds
    have ⟨hneg, _, hwInt⟩ := bv64_signed_mag w hwNe
    have hdvdWfd : Int.ofNat dNew.toNat ∣ w.toInt * f.div := by
      let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
      have hmulZ : (Int.ofNat wmag.toNat) * f.div =
          Int.ofNat dNew.toNat * Int.ofNat q.toNat := by
        change (wmag.toNat : Int) * f.div = (dNew.toNat : Int) * (q.toNat : Int)
        rw [hmul, Int.mul_comm]
      rw [hwInt]
      rcases hneg with h0 | h1
      · simp only [wmag, h0, ↓reduceIte] at hmulZ ⊢
        exact ⟨Int.ofNat q.toNat, hmulZ⟩
      · have hne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
        simp only [wmag, h1, hne0, ↓reduceIte] at hmulZ ⊢
        refine ⟨-Int.ofNat q.toNat, ?_⟩
        rw [Int.neg_mul, Int.mul_neg, hmulZ]
    rcases hfdDvd with ⟨k, hk⟩
    rcases hdvdWfd with ⟨c, hc⟩
    exact ⟨c * k, by rw [hk, ← Int.mul_assoc, hc, Int.mul_assoc]⟩
  · have hfEq : f.eval ctx = 0 := by simpa [Fact.holds, hfk1] using hfHolds
    rw [hfEq, Int.mul_zero]
    exact Int.dvd_zero _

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
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var nfBv, Arg.var stBv, ()) } fun p0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p0.fst, Arg.imm 8, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var p1.fst, ()) } fun p2 =>
      Expr.store (t := i64) (Arg.imm 2) (Arg.var p2.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p0.fst, Arg.imm 1, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p3.fst, Arg.imm 8, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var p4.fst, ()) } fun p5 =>
      Expr.store (t := i64) (Arg.var dNew) (Arg.var p5.fst)
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var p.fst, Arg.var nslotsBv, ()) } fun p6 =>
              Expr.jnz (Arg.var p6.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun pOk =>
                        Expr.let_ { sig := [i64, i64], code :=
                          OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                            (Arg.var pOk.fst, Arg.imm 0, ()) } fun p15 =>
                        Expr.jnz (Arg.var p15.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var p.fst, Arg.imm 1, ()) } fun p16 =>
                        Expr.jump Js.fst (Arg.var p16.fst, ())))
                      Blocks.nil)
                  fun Jok =>
                    Expr.let_ { sig := [i64, i64], code :=
                      OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                        (Arg.var rflag, Arg.imm 0, ()) } fun pRf =>
                    Expr.jnz (Arg.var pRf.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.imm 4, Arg.var p.fst, ()) } fun p7 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var p7.fst, Arg.imm 8, ()) } fun p8 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var acc, Arg.var p8.fst, ()) } fun p9 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var p0.fst, Arg.imm 8, ()) } fun p10 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var p10.fst, ()) } fun p11 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.imm 2, Arg.imm 8, ()) } fun p12 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var p11.fst, Arg.var p12.fst, ()) } fun p13 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var p.fst, Arg.imm 8, ()) } fun p13b =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var p13.fst, Arg.var p13b.fst, ()) } fun p13c =>
                      Expr.call (as := [i64, i64, i64]) (bs :=
                        [i64]) "lia_acc128_finish_mod" (Arg.var p9.fst, Arg.var dNew,
                          Arg.var p13c.fst, ()) fun p14 =>
                      Expr.jump Jok.fst (Arg.var p14.fst, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.imm 4, Arg.var p.fst, ()) } fun p7 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var p7.fst, Arg.imm 8, ()) } fun p8 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var acc, Arg.var p8.fst, ()) } fun p9 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var p0.fst, Arg.imm 8, ()) } fun p10 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var p10.fst, ()) } fun p11 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.imm 2, Arg.imm 8, ()) } fun p12 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var p11.fst, Arg.var p12.fst, ()) } fun p13 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var p.fst, Arg.imm 8, ()) } fun p13b =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var p13.fst, Arg.var p13b.fst, ()) } fun p13c =>
                      Expr.call (as := [i64, i64]) (bs :=
                        [i64]) "lia_acc128_finish" (Arg.var p9.fst, Arg.var p13c.fst, ()) fun p14 =>
                      Expr.jump Jok.fst (Arg.var p14.fst, ())))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 1, Arg.imm 8, ()) } fun p16a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var p16a.fst, ()) } fun p18 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var nfBv, Arg.imm 1, ()) } fun p17 =>
                Expr.store (t := i64) (Arg.var p17.fst) (Arg.var p18.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 6, Arg.imm 8, ()) } fun p19a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var p19a.fst, ()) } fun p19 =>
                Expr.store (t := i64) (Arg.var offJ) (Arg.var p19.fst)
                (Expr.ret (Arg.imm (t := i64) 1, ())))))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())))) mJ := by
  have hdstEq : (nfBv * stBv).toNat = nFacts * stride := by
    rw [BitVec.toNat_mul, hnfVal, hstBv, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (show nFacts ≤ 65536 by omega) (show stride ≤ 65539 by omega)) (by decide)
  have hdstBnd : nFacts * stride + stride ≤ fs.length := by
    rw [hfsLen]
    calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hdstLt : nFacts * stride < 2 ^ 60 := by
    have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdst0 : (nfBv * stBv * 8#64).toNat / 8 = nFacts * stride := by
    rw [BitVec.toNat_mul, hdstEq]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show nFacts * stride * 8 < 2 ^ 64 by omega)]
    exact Nat.mul_div_cancel _ (by decide)
  have hdst1 : ((nfBv * stBv + 1#64) * 8#64).toNat / 8 = nFacts * stride + 1 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, hdstEq]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show nFacts * stride + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (nFacts * stride + 1) * 8 < 2 ^ 64 by omega)]
    exact Nat.mul_div_cancel _ (by decide)
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i m1 pk1 pk1Eq hpk1 hm1 m2 pk2 pk2Eq hpk2 hm2
        have hpk2Eq : pk2 = (fs.set (nFacts * stride) 2#64).set (nFacts * stride + 1) dNew := by
          rw [pk2Eq, pk1Eq, hdst0, hdst1]
        have hpk2Len : pk2.length = fs.length := by rw [hpk2, hpk1]
        have hpk2Pres : ∀ idx, idx < nFacts →
            decodeFastFact pk2 nVars stride idx = decodeFastFact fs nVars stride idx := by
          intro idx hidx
          have hle : (idx + 1) * stride ≤ nFacts * stride := Nat.mul_le_mul_right stride (by omega)
          rw [hpk2Eq,
            decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
            decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
        have hpk2Hdr : pk2.getD (nFacts * stride) 0#64 = 2#64 ∧
            pk2.getD (nFacts * stride + 1) 0#64 = dNew := by
          rw [hpk2Eq]
          refine ⟨?_, ?_⟩ <;>
            simp [List.getD_eq_getElem?_getD,
              show nFacts * stride < fs.length by omega,
              show nFacts * stride + 1 < fs.length by omega,
              List.getElem_set_ne, List.getElem_set_self]
        let I_fin : BitVec 64 × PUnit → Mem 64 → Prop :=
          fun ⟨s, ()⟩ mF =>
            ∃ fsF : List (BitVec 64),
              fsF.length = fs.length ∧
              (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆ R) mF ∧
              s.toNat ≤ nVars + 1 ∧
              (∀ idx, idx < nFacts →
                decodeFastFact fsF nVars stride idx = decodeFastFact fs nVars stride idx) ∧
              fsF.getD (nFacts * stride) 0#64 = 2#64 ∧
              fsF.getD (nFacts * stride + 1) 0#64 = dNew ∧
              ∀ u, u < s.toNat →
                (rflag ≠ 0#64 →
                  (fsF.getD (nFacts * stride + 2 + u) 0#64).toInt =
                    (acc128Val asJ u).emod (Int.ofNat dNew.toNat)) ∧
                (rflag = 0#64 →
                  (fsF.getD (nFacts * stride + 2 + u) 0#64).toInt = acc128Val asJ u)
        refine wp_while_record_mem id (fun p => (nVars + 1) - p.1.toNat) I_fin
          (fun Jf hJf => hJf (0#64, ()) m2
            ⟨pk2, hpk2Len, by framecalc, by bv_omega, hpk2Pres,
              hpk2Hdr.1, hpk2Hdr.2, fun _ hu => by bv_omega⟩) ?_
        rintro Jf ⟨s, ⟨⟩⟩ mF ⟨fsF, hfsFLen, hmF, hsLe, hFPres, hFk, hFd, hFvals⟩ hFRec
        simp only [Blocks.get, id_eq]
        change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 s nslotsBv = true →
          _) ∧
               (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 s nslotsBv = false →
                 _)
        constructor
        · intro hsCond
          have hsLt : s.toNat < nVars + 1 := by
            have h1 : s.toNat < nslotsBv.toNat := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hsCond
            omega
          let Jpost : BitVec 64 × PUnit → Mem 64 → Prop :=
            fun ⟨ret, ()⟩ m' =>
              ∃ v' : BitVec 64,
                (ret = 0#64 ∨ ret = 1#64) ∧
                (array64 cert cs ⋆ array64 mPtr ms ⋆
                  array64 facts (fsF.set (nFacts * stride + 2 + s.toNat) v') ⋆
                  array64 acc asJ ⋆ R) m' ∧
                (ret = 1#64 →
                  (rflag ≠ 0#64 → v'.toInt = (acc128Val asJ s.toNat).emod (Int.ofNat dNew.toNat)) ∧
                  (rflag = 0#64 → v'.toInt = acc128Val asJ s.toNat))
          refine wp_join_tup _ _ Jpost ?_ ?_
          · intro ⟨ret, ⟨⟩⟩ m' ⟨v', hret, hm', hok⟩
            change (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 ret 0#64 = true →
              _) ∧
                   (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 ret 0#64 = false →
                     _)
            constructor
            · intro _
              exact hFail _ m' (by simp [hfsFLen]) hm'
            · intro hne
              have hret1 : ret = 1#64 := by
                have hne0 : ret ≠ 0#64 := by
                  intro h0; subst h0; simp [liftCmp, CmpOp.evalBits] at hne
                rcases hret with rfl | rfl
                · exact absurd rfl hne0
                · rfl
              have hv' := hok hret1
              refine hFRec (s + 1#64, ()) m' (by bv_omega)
                ⟨fsF.set (nFacts * stride + 2 + s.toNat) v',
                  by simp [hfsFLen], hm', by bv_omega, ?_, ?_, ?_, ?_⟩
              · intro idx hidx
                have hle : (idx + 1) * stride ≤ nFacts * stride :=
                  Nat.mul_le_mul_right stride (by omega)
                rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
                exact hFPres idx hidx
              · simp [List.getD_eq_getElem?_getD, show nFacts * stride < fsF.length by omega,
                  List.getElem_set_ne (show nFacts * stride + 2 + s.toNat ≠ nFacts * stride by
                    omega)]
                simpa [List.getD_eq_getElem?_getD, show nFacts * stride < fsF.length by
                  omega] using hFk
              · simp [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fsF.length by omega,
                  List.getElem_set_ne (show nFacts * stride + 2 + s.toNat ≠ nFacts * stride + 1 by
                    omega)]
                simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fsF.length by
                  omega] using hFd
              · intro u hu
                have hu' : u < s.toNat + 1 := by bv_omega
                by_cases heq : u = s.toNat
                · rw [heq]
                  simp [List.getD_eq_getElem?_getD,
                    show nFacts * stride + 2 + s.toNat < fsF.length by omega]
                  exact hv'
                · simp [List.getD_eq_getElem?_getD, show nFacts * stride + 2 + u < fsF.length by
                  omega,
                    List.getElem_set_ne (show nFacts * stride + 2 + s.toNat ≠ nFacts * stride + 2 +
                      u by omega)]
                  simpa [List.getD_eq_getElem?_getD,
                    show nFacts * stride + 2 + u < fsF.length by omega] using hFvals u (by omega)
          · intro Jok hJok
            change (liftCmp (fun {n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64 rflag 0#64 = true →
              _) ∧
                   (liftCmp (fun {n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64 rflag 0#64 =
                     false → _)
            constructor
            · intro hrfNe
              have hrf : rflag ≠ 0#64 := by
                intro h0; subst h0; simp [liftCmp, CmpOp.evalBits] at hrfNe
              refine acc128_finish_mod_slot_step hFinMod (fsS := fsF)
                (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                hnvLe hstrEq hasJLen hdstEq (by omega) hsLt (by framecalc) ?_
              intro ret v' m' hret hm' hok
              exact hJok (ret, ()) m' ⟨v', hret, by framecalc, fun h1 =>
                ⟨fun _ => (hok h1).2.2, fun h0 => absurd h0 hrf⟩⟩
            · intro hrfEq
              have hrf : rflag = 0#64 := by
                have h1 : decide (rflag ≠ 0#64) = false := by
                  simpa [liftCmp, CmpOp.evalBits] using hrfEq
                exact Classical.byContradiction (of_decide_eq_false h1)
              refine acc128_finish_slot_jump hFin (fsS := fsF)
                (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                hnvLe hstrEq hasJLen hdstEq (by omega) hsLt (by framecalc) ?_
              intro ret v' m' hret hm' hok
              exact hJok (ret, ()) m' ⟨v', hret, by framecalc, fun h1 =>
                ⟨fun hne => absurd hrf hne, fun _ => hok h1⟩⟩
        · intro hsNotCond
          have hsEq : s.toNat = nVars + 1 := by
            have h1 : decide (s.toNat < nslotsBv.toNat) = false := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hsNotCond
            have h2 := of_decide_eq_false h1
            omega
          sym =>
            fsteps
            · tactic =>
                rename_i m3 mp3 mp3Eq hmp3 hm3 m4 mp4 mp4Eq hmp4 hm4
                have hmp4Eq : mp4 = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offJ := by
                  rw [mp4Eq, mp3Eq, hnfBv]
                refine hOk mp4 fsF m4 (by omega) hfsFLen (by framecalc) hmp4Eq hFPres ?_
                intro ctx hAll
                have hDvdAcc := hInv ctx hAll
                have hKind2 : (decodeFastFact fsF nVars stride nFacts).kind = 2 := by
                  unfold decodeFastFact; dsimp only; rw [hFk]; rfl
                have hDivEq : (decodeFastFact fsF nVars stride nFacts).div = Int.ofNat dNew.toNat :=
                  by
                  unfold decodeFastFact; dsimp only; rw [hFd]
                simp only [Fact.holds, hKind2, hDivEq, Nat.reduceEqDiff, ↓reduceIte]
                refine ⟨show (0 : Int) < (dNew.toNat : Int) by omega, ?_⟩
                by_cases hrf : rflag = 0#64
                · have heq := acc128Eval_eq_fact ctx asJ fsF nVars stride nFacts
                    (by simpa [Nat.add_zero] using (hFvals 0 (by omega)).2 hrf)
                    (fun v hv => by
                      have h := (hFvals (v + 1) (by omega)).2 hrf
                      have hidx : nFacts * stride + 2 + (v + 1) = nFacts * stride + 3 + v := by
                        omega
                      rwa [hidx] at h)
                  rw [heq]
                  exact hDvdAcc
                · exact acc128Eval_dvd_mod_fact ctx asJ fsF nVars stride nFacts
                    (Int.ofNat dNew.toNat)
                    (by simpa [Nat.add_zero] using (hFvals 0 (by omega)).1 hrf)
                    (fun v hv => by
                      have h := (hFvals (v + 1) (by omega)).1 hrf
                      have hidx : nFacts * stride + 2 + (v + 1) = nFacts * stride + 3 + v := by
                        omega
                      rwa [hidx] at h)
                    hDvdAcc

private theorem lia_dvdcomb_fast_check_dvd {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mJ : Mem 64} {w q dNew fd : BitVec 64} {Jchk : Cont []}
    (hFail : Q (0#64, ()) mJ)
    (hOk : (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
            (wmag.toNat : Int) * Int.ofNat fd.toNat = (q.toNat : Int) * (dNew.toNat : Int)) →
      Jchk () mJ) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ =>
          Blocks.cons
            (fun pWmag =>
              Expr.let_ { sig := [i64, i64], code := OpCode.umulw 64, args :=
                (Arg.var pWmag.fst, Arg.var fd, ()) } fun pL =>
              Expr.let_ { sig := [i64, i64], code := OpCode.umulw 64, args :=
                (Arg.var q, Arg.var dNew, ()) } fun pR =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                (Arg.var pL.fst, Arg.var pR.fst, ()) } fun pLoNe =>
              Expr.jnz (Arg.var pLoNe.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                (Arg.var pL.snd.fst, Arg.var pR.snd.fst, ()) } fun pHiNe =>
              Expr.jnz (Arg.var pHiNe.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.jump Jchk ())))
            Blocks.nil)
        fun Jwm =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
            (Arg.var (w >>> OfNat.ofNat 63), Arg.imm 0, ()) } fun pWn =>
          Expr.jnz (Arg.var pWn.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
              (Arg.imm 0, Arg.var w, ()) } fun pNegW =>
            Expr.jump Jwm.fst (Arg.var pNegW.fst, ()))
            (Expr.jump Jwm.fst (Arg.var w, ()))) mJ := by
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
            have := congrArg BitVec.toNat hloEq
            simpa [BitVec.toNat_mul] using this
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

private theorem acc128_mul_add_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {facts acc : BitVec 64} {fs asJ : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars stride fidNat : Nat} {fbaseBv nslotsBv w : BitVec 64}
    {K : Expr Val Cont [i64]}
    (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hasJLen : asJ.length = 4 * (nVars + 1) + 4)
    (hfbaseEq : fbaseBv.toNat = fidNat * stride)
    (hfbaseBnd : fidNat * stride + stride ≤ fs.length)
    (hnslots : nslotsBv.toNat = nVars + 1)
    (hmJ : (array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hFail : ∀ as' m', as'.length = asJ.length →
      (array64 facts fs ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (asS : List (BitVec 64)) (mS : Mem 64),
      asS.length = asJ.length →
      (array64 facts fs ⋆ array64 acc asS ⋆ R) mS →
      (∀ u, u < nVars + 1 →
        acc128Val asS u = acc128Val asJ u + w.toInt * (fs.getD (fidNat * stride + 2 +
          u) 0#64).toInt) →
      wp Γ Q X K mS) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun ps =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var ps.fst, Arg.var nslotsBv, ()) } fun psC =>
              Expr.jnz (Arg.var psC.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 4, Arg.var ps.fst, ()) } fun pa1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var pa1.fst, Arg.imm 8, ()) } fun pa2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var pa2.fst, ()) } fun pa3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var fbaseBv, Arg.imm 2, ()) } fun pf1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pf1.fst, Arg.var ps.fst, ()) } fun pf2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var pf2.fst, Arg.imm 8, ()) } fun pf3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var pf3.fst, ()) } fun pf4 =>
                Expr.load i64 (Arg.var pf4.fst) fun ldV =>
                Expr.call (as := [i64, i64, i64]) (bs :=
                  [i64]) "lia_acc128_mul_add" (Arg.var pa3.fst, Arg.var w, Arg.var ldV,
                    ()) fun pOk =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                  (Arg.var pOk.fst, Arg.imm 0, ()) } fun pOk0 =>
                Expr.jnz (Arg.var pOk0.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var ps.fst, Arg.imm 1, ()) } fun ps1 =>
                Expr.jump Js.fst (Arg.var ps1.fst, ())))
                K)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) mJ := by
  let I_s : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨s, ()⟩ mS =>
      ∃ asS : List (BitVec 64),
        asS.length = asJ.length ∧
        (array64 facts fs ⋆ array64 acc asS ⋆ R) mS ∧
        s.toNat ≤ nVars + 1 ∧
        (∀ u, u < s.toNat →
          acc128Val asS u = acc128Val asJ u +
            w.toInt * (fs.getD (fidNat * stride + 2 + u) 0#64).toInt) ∧
        (∀ u, s.toNat ≤ u → acc128Val asS u = acc128Val asJ u)
  refine wp_while_record_mem id (fun p => (nVars + 1) - p.1.toNat) I_s
    (fun Js hJs => hJs (0#64, ()) mJ
      ⟨asJ, rfl, hmJ, by bv_omega, fun _ hu => by bv_omega, fun _ _ => rfl⟩) ?_
  rintro Js ⟨s, ⟨⟩⟩ mS ⟨asS, hasSLen, hmS, hsLe, hSdone, hSrest⟩ hSRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 s nslotsBv = true → _) ∧
         (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 s nslotsBv = false → _)
  constructor
  · intro hsCond
    have hsLt : s.toNat < nVars + 1 := by
      have h1 : s.toNat < nslotsBv.toNat := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hsCond
      omega
    refine acc128_mul_add_slot_step hMulAdd (asS := asS) (R := R)
      hnvLe hstrEq (by omega) hfbaseEq hfbaseBnd hsLt hmS
      (fun as' m' hal hm' => hFail as' m' (by omega) hm') ?_
    intro as' m' hal hm' hself hother
    refine hSRec (s + 1#64, ()) m' (by bv_omega)
      ⟨as', by omega, hm', by bv_omega, ?_, ?_⟩
    · intro u hu
      have hu' : u < s.toNat + 1 := by bv_omega
      by_cases heq : u = s.toNat
      · rw [heq, hself, hSrest s.toNat (le_refl _)]
      · rw [hother u heq]; exact hSdone u (by omega)
    · intro u hge
      have hge' : s.toNat + 1 ≤ u := by bv_omega
      rw [hother u (by omega)]; exact hSrest u (by omega)
  · intro hsNotCond
    have hsEq : s.toNat = nVars + 1 := by
      have h1 : decide (s.toNat < nslotsBv.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hsNotCond
      have h2 := of_decide_eq_false h1
      omega
    exact hDone asS mS hasSLen hmS (fun u hu => hSdone u (by omega))

private theorem acc128_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {acc : BitVec 64} {as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {nVars : Nat} {nslotsBv : BitVec 64} {K : Expr Val Cont [i64]}
    (hnvLe : nVars ≤ 65536)
    (hasLen : as.length = 4 * (nVars + 1) + 4)
    (hnslots : nslotsBv.toNat = nVars + 1)
    (hm : (array64 acc as ⋆ R) m)
    (hDone : ∀ (asZ : List (BitVec 64)) (mZ : Mem 64),
      asZ.length = as.length →
      (array64 acc asZ ⋆ R) mZ →
      (∀ u, u < 4 * (nVars + 1) → asZ.getD u 0#64 = 0#64) →
      wp Γ Q X K mZ) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jz =>
          Blocks.cons
            (fun pz =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 4, Arg.var nslotsBv, ()) } fun p4 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pz.fst, Arg.var p4.fst, ()) } fun pC =>
              Expr.jnz (Arg.var pC.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var pz.fst, Arg.imm 8, ()) } fun p1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var p1.fst, ()) } fun p2 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p2.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pz.fst, Arg.imm 1, ()) } fun p3 =>
                Expr.jump Jz.fst (Arg.var p3.fst, ())))
                K)
            Blocks.nil)
        fun Jz => Expr.jump Jz.fst (Arg.imm 0, ())) m := by
  have h4nslots : (4#64 * nslotsBv).toNat = 4 * (nVars + 1) := by
    rw [BitVec.toNat_mul, hnslots]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  let I_z : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨z, ()⟩ mZ =>
      ∃ asZ : List (BitVec 64),
        asZ.length = as.length ∧
        (array64 acc asZ ⋆ R) mZ ∧
        z.toNat ≤ 4 * (nVars + 1) ∧
        ∀ u, u < z.toNat → asZ.getD u 0#64 = 0#64
  refine wp_while_record_mem id (fun p => 4 * (nVars + 1) - p.1.toNat) I_z
    (fun Jz hJz => hJz (0#64, ()) m ⟨as, rfl, hm, by bv_omega, fun _ hu => by bv_omega⟩) ?_
  rintro Jz ⟨z, ⟨⟩⟩ mZ ⟨asZ, hasZLen, hmZ, hzLe, hz0⟩ hZRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 z (4#64 * nslotsBv) =
    true → _) ∧
         (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 z (4#64 * nslotsBv) =
           false → _)
  constructor
  · intro hzCond
    have hzLt : z.toNat < 4 * (nVars + 1) := by
      have h1 : z.toNat < (4#64 * nslotsBv).toNat := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hzCond
      omega
    refine acc128_zero_step (R := R) (by omega) hmZ ?_
    intro m' hm'
    refine hZRec (z + 1#64, ()) m' (by bv_omega)
      ⟨asZ.set z.toNat 0#64, by simp [hasZLen], hm', by bv_omega, ?_⟩
    intro u hu
    have hu' : u < z.toNat + 1 := by bv_omega
    by_cases heq : u = z.toNat
    · rw [heq]; simp [List.getD_eq_getElem?_getD, show z.toNat < asZ.length by omega]
    · simp [List.getD_eq_getElem?_getD, show u < asZ.length by omega,
        List.getElem_set_ne (show z.toNat ≠ u by omega)]
      simpa [List.getD_eq_getElem?_getD, show u < asZ.length by omega] using hz0 u (by omega)
  · intro hzNotCond
    have hzEq : z.toNat = 4 * (nVars + 1) := by
      have h1 : decide (z.toNat < (4#64 * nslotsBv).toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hzNotCond
      have h2 := of_decide_eq_false h1
      omega
    exact hDone asZ mZ hasZLen hmZ (fun u hu => hz0 u (by omega))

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
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var offJ, Arg.imm 8, ()) } fun p0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var cert, Arg.var p0.fst, ()) } fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun ldId =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var offJ, Arg.imm 1, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var cert, Arg.var p3.fst, ()) } fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun ldW =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var offJ, Arg.imm 2, ()) } fun p2q =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p2q.fst, Arg.imm 8, ()) } fun p3q =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var cert, Arg.var p3q.fst, ()) } fun p4q =>
      Expr.load i64 (Arg.var p4q.fst) fun ldQ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var offJ, Arg.imm 3, ()) } fun pOff =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl, args :=
        (Arg.var ldId, Arg.var nfBv, ()) } fun pBadId =>
      Expr.jnz (Arg.var pBadId.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var ldW, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun pBadW =>
      Expr.jnz (Arg.var pBadW.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var ldId, Arg.var stBv, ()) } fun pFb =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var pFb.fst, Arg.imm 8, ()) } fun pFb8 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var pFb8.fst, ()) } fun pFkP =>
      Expr.load i64 (Arg.var pFkP.fst) fun ldFk =>
      Expr.group (sig := [[]])
        (fun _ =>
          Blocks.cons
            (fun _ =>
              Expr.group (sig := [[i64]])
                (fun Js =>
                  Blocks.cons
                    (fun ps =>
                      Expr.let_ { sig := [i64, i64], code :=
                        OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                          (Arg.var ps.fst, Arg.var nslotsBv, ()) } fun psC =>
                      Expr.jnz (Arg.var psC.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.imm 4, Arg.var ps.fst, ()) } fun pa1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var pa1.fst, Arg.imm 8, ()) } fun pa2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var acc, Arg.var pa2.fst, ()) } fun pa3 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pFb.fst, Arg.imm 2, ()) } fun pf1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pf1.fst, Arg.var ps.fst, ()) } fun pf2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var pf2.fst, Arg.imm 8, ()) } fun pf3 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var facts, Arg.var pf3.fst, ()) } fun pf4 =>
                        Expr.load i64 (Arg.var pf4.fst) fun ldV =>
                        Expr.call (as := [i64, i64, i64]) (bs :=
                          [i64]) "lia_acc128_mul_add" (Arg.var pa3.fst, Arg.var ldW, Arg.var ldV,
                            ()) fun pOk =>
                        Expr.let_ { sig := [i64, i64], code :=
                          OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                            (Arg.var pOk.fst, Arg.imm 0, ()) } fun pOk0 =>
                        Expr.jnz (Arg.var pOk0.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var ps.fst, Arg.imm 1, ()) } fun ps1 =>
                        Expr.jump Js.fst (Arg.var ps1.fst, ())))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var j, Arg.imm 1, ()) } fun pj1 =>
                        Expr.jump Jj (Arg.var pOff.fst, Arg.var pj1.fst, ())))
                    Blocks.nil)
                fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
            Blocks.nil)
        fun Jchk =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var ldFk, Arg.imm 2, ()) } fun pFk2 =>
          Expr.jnz (Arg.var pFk2.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
              (Arg.var pFb.fst, Arg.imm 1, ()) } fun pfd1 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
              (Arg.var pfd1.fst, Arg.imm 8, ()) } fun pfd2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
              (Arg.var facts, Arg.var pfd2.fst, ()) } fun pfd3 =>
            Expr.load i64 (Arg.var pfd3.fst) fun ldFd =>
            Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
              (Arg.var ldW, Arg.imm 63, ()) } fun pWneg =>
            Expr.group (sig := [[i64]])
              (fun _ =>
                Blocks.cons
                  (fun pWmag =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.umulw 64, args :=
                      (Arg.var pWmag.fst, Arg.var ldFd, ()) } fun pL =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.umulw 64, args :=
                      (Arg.var ldQ, Arg.var dNew, ()) } fun pR =>
                    Expr.let_ { sig := [i64, i64], code :=
                      OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                        (Arg.var pL.fst, Arg.var pR.fst, ()) } fun pLoNe =>
                    Expr.jnz (Arg.var pLoNe.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                    (Expr.let_
                      { sig := [i64, i64],
                        code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                        args := (Arg.var pL.snd.fst, Arg.var pR.snd.fst, ()) } fun pHiNe =>
                    Expr.jnz (Arg.var pHiNe.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                    (Expr.jump Jchk.fst ())))
                  Blocks.nil)
              fun Jwm =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                  (Arg.var pWneg.fst, Arg.imm 0, ()) } fun pWn =>
                Expr.jnz (Arg.var pWn.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                    (Arg.imm 0, Arg.var ldW, ()) } fun pNegW =>
                  Expr.jump Jwm.fst (Arg.var pNegW.fst, ()))
                  (Expr.jump Jwm.fst (Arg.var ldW, ())))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
              (Arg.var ldFk, Arg.imm 1, ()) } fun pFkN1 =>
            Expr.jnz (Arg.var pFkN1.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
            (Expr.jump Jchk.fst ()))))) mJ := by
  have hc0 : (offJ * 8#64).toNat / 8 = offJ.toNat := by bv_omega
  have hc1 : ((offJ + 1#64) * 8#64).toNat / 8 = offJ.toNat + 1 := by bv_omega
  have hc2 : ((offJ + 2#64) * 8#64).toNat / 8 = offJ.toNat + 2 := by bv_omega
  have hcr0 : offJ.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = offJ.toNat := by bv_omega
  have hcr1 : (offJ.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = offJ.toNat + 1 := by bv_omega
  sym =>
    fsteps_nogrp
    · tactic => exact hFail asJ mJ rfl hmJ
    · tactic => exact hFail asJ mJ rfl hmJ
    · tactic =>
        let fid : BitVec 64 := cs[offJ.toNat]'(by omega)
        let w : BitVec 64 := cs[offJ.toNat + 1]'(by omega)
        let q : BitVec 64 := cs[offJ.toNat + 2]'(by omega)
        have hidLt : fid.toNat < nFacts := by
          have : (cs[offJ.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
            rw [hcr0]; omega)).toNat < nfBv.toNat := by bv_omega
          simp only [hcr0] at this; dsimp only [fid]; omega
        have hwNe : w ≠ 0x8000000000000000#64 := by
          have h : cs[(offJ.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hcr1]; omega) ≠
              0x8000000000000000#64 := by assumption
          simp only [hcr1] at h; exact h
        have hfbaseEq : (fid * stBv).toNat = fid.toNat * stride := by
          rw [BitVec.toNat_mul, hstBv, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show fid.toNat ≤ 65536 by omega)
              (show stride ≤ 65539 by omega)) (by decide)
        have hfbaseBnd : fid.toNat * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc fid.toNat * stride + stride = (fid.toNat + 1) * stride := by
                  rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hfbaseLt : fid.toNat * stride < 2 ^ 60 := by
          have : fid.toNat * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hidMatch : cs[(offJ * 8#64).toNat / 8]'(by bv_omega) = fid := by simp only [hc0]; rfl
        have hwMatch : cs[((offJ + 1#64) * 8#64).toNat / 8]'(by bv_omega) = w := by
          simp only [hc1]; rfl
        have hqMatch : cs[((offJ + 2#64) * 8#64).toNat / 8]'(by bv_omega) = q := by
          simp only [hc2]; rfl
        simp only [hidMatch, hwMatch, hqMatch]
        generalize hfbaseV : fid * stBv = fbaseBv at hfbaseEq ⊢
        have hfbRaw0 : fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = fid.toNat * stride := by bv_omega
        have hfbRaw1 : (fbaseBv.toNat + 1) * (8 % 2 ^ 64) % 2 ^ 64 / 8 = fid.toNat * stride + 1 :=
          by bv_omega
        sym =>
          fsteps_nogrp
          · tactic =>
              have hfkFact : (decodeFastFact fs nVars stride fid.toNat).kind =
                  (fs[fid.toNat * stride]'(by omega)).toNat := by
                simp [decodeFastFact, List.getD_eq_getElem?_getD,
                  show fid.toNat * stride < fs.length by omega]
              refine wp_join_tup _ _ (fun _ m2 => mJ = m2 ∧
                (((decodeFastFact fs nVars stride fid.toNat).kind = 2 ∧
                  (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
                   (wmag.toNat : Int) * (decodeFastFact fs nVars stride fid.toNat).div =
                     (q.toNat : Int) * (dNew.toNat : Int))) ∨
                 (decodeFastFact fs nVars stride fid.toNat).kind = 1)) ?_ ?_
              · rintro ⟨⟩ m2 ⟨hm2, hOkKind⟩
                rcases hm2 with rfl
                refine acc128_mul_add_loop hMulAdd (fbaseBv := fbaseBv) (nslotsBv := nslotsBv) (w :=
                  w)
                  (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                  hnvLe hstrEq hasJLen hfbaseEq hfbaseBnd hnslots (by framecalc)
                  (fun as' m' hal hm' => hFail as' m' hal (by framecalc)) ?_
                intro asS mS hasSLen hmS hSdone
                change Jj (offJ + 3#64, j + 1#64, ()) mS
                exact hNext fid w q asS mS hasSLen (by framecalc) hidLt hwNe hOkKind hSdone
              · intro Jchk hJchk
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hfkEq2 : fs[fid.toNat * stride]'(by omega) = OfNat.ofNat 2 := by
                        simpa only [hfbRaw0] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            bv_omega) = OfNat.ofNat 2)
                      have hkind2 : (decodeFastFact fs nVars stride fid.toNat).kind = 2 := by
                        rw [hfkFact, hfkEq2]; rfl
                      have hfb81 : ((fbaseBv + 1#64) * 8#64).toNat / 8 = fid.toNat * stride + 1 :=
                        by
                        bv_omega
                      let fd := fs[fid.toNat * stride + 1]'(by omega)
                      have hdivEq : (decodeFastFact fs nVars stride fid.toNat).div =
                        Int.ofNat fd.toNat := by
                        simp only [fd, decodeFastFact, List.getD_eq_getElem?_getD,
                          show fid.toNat * stride + 1 < fs.length by omega,
                          List.getElem?_eq_getElem, Option.getD_some]
                      have hfdMatch : fs[((fbaseBv + 1#64) * 8#64).toNat / 8]'(by
                        rw [hfb81]; omega) = fd := by
                        simp only [hfb81]; rfl
                      simp only [hfdMatch]
                      refine lia_dvdcomb_fast_check_dvd (w := w) (q := q) (dNew := dNew) (fd := fd)
                        (hFail asJ mJ rfl hmJ) ?_
                      intro hmul
                      refine hJchk () mJ ⟨rfl, Or.inl ⟨hkind2, ?_⟩⟩
                      rw [hdivEq]; exact hmul
                  · tactic => exact hFail asJ mJ rfl hmJ
                  · tactic =>
                      have hfkEq1 : fs[fid.toNat * stride]'(by omega) = OfNat.ofNat 1 := by
                        simpa only [hfbRaw0] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            bv_omega) = OfNat.ofNat 1)
                      refine hJchk () mJ ⟨rfl, Or.inr ?_⟩
                      rw [hfkFact, hfkEq1]; rfl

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
  have hms0 : ms[0]'(by omega) = ms.getD 0 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms1 : ms[8 / 8]'(by omega) = ms.getD 1 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms2 : ms[16 / 8]'(by omega) = ms.getD 2 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms5 : ms[40 / 8]'(by omega) = ms.getD 5 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms6 : ms[48 / 8]'(by omega) = ms.getD 6 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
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
          have : (ms[8 / 8]'(by omega)).toNat < (ms[16 / 8]'(by omega)).toNat := by bv_omega
          simpa [hms1, hms2, nFacts, maxFacts] using this
        have hoff3 : off0 + 3 ≤ cs.length := by
          have h3 : BitVec.toNat (OfNat.ofNat 3 : BitVec 64) = 3 := rfl
          have hlt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
          have h258 : 2 ^ 58 + 3 < 2 ^ 64 := by decide
          have hnot : ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat + 3) % 2 ^ 64 := by
            simpa only [h3] using (by assumption :
              ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat +
                BitVec.toNat (OfNat.ofNat 3 : BitVec 64)) % 2 ^ 64)
          rw [hms6] at hnot
          omega
        have hc80 : (ms[48 / 8]'(by omega) * 8#64).toNat / 8 = off0 := by
          rw [hms6]; bv_omega
        have hc81 : ((ms[48 / 8]'(by omega) + 1#64) * 8#64).toNat / 8 = off0 + 1 := by
          rw [hms6]; bv_omega
        have hc82 : ((ms[48 / 8]'(by omega) + 2#64) * 8#64).toNat / 8 = off0 + 2 := by
          rw [hms6]; bv_omega
        have hcr0 : (ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
          rw [hms6]; bv_omega
        have hcr2 : ((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
            off0 + 2 := by rw [hms6]; bv_omega
        let dNew : BitVec 64 := cs[off0]'(by omega)
        let rflag : BitVec 64 := cs[off0 + 1]'(by omega)
        let k : BitVec 64 := cs[off0 + 2]'(by omega)
        have hdNewPos : 0 < dNew.toNat := by
          have hne : cs[off0]'(by omega) ≠ 0 := by
            simpa only [hcr0] using (by assumption :
              cs[(ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by bv_omega) ≠ 0)
          dsimp only [dNew]; bv_omega
        have hkPos : 1 ≤ k.toNat := by
          have hne : cs[off0 + 2]'(by omega) ≠ 0 := by
            simpa only [hcr2] using (by assumption :
              cs[((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                bv_omega) ≠ 0)
          dsimp only [k]; bv_omega
        have hkMax : k.toNat ≤ 0x0fffffff := by
          have hmax : BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) = 0x0fffffff := rfl
          have hgt : ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) < (cs[off0 + 2]'(by
            omega)).toNat := by
            simpa only [hcr2] using (by assumption :
              ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                (cs[((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  bv_omega)).toNat)
          dsimp only [k]; omega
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
                      (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by bv_omega)).toNat) % 2 ^ 64)
          rw [hms6] at hovf
          have hlt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
          have h258 : 2 ^ 58 + 3 + 3 * 0x0fffffff < 2 ^ 64 := by decide
          have hkVal : (cs[off0 + 2]'(by omega)).toNat = k.toNat := rfl
          omega
        have hnslots : (ms[0]'(by omega) + 1#64).toNat = nVars + 1 := by
          rw [hms0]; bv_omega
        have h4nslots : (4#64 * (ms[0]'(by omega) + 1#64)).toNat = 4 * (nVars + 1) := by
          rw [BitVec.toNat_mul, hnslots]; simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
        -- Loop 1: zero-initialize `acc[0 .. 4 * nslots - 1]`
        refine acc128_zero_loop (acc := acc) (m := m) (nslotsBv := ms[0]'(by omega) + 1#64)
          (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R)
          hnvLe hasLen hnslots (by framecalc) ?_
        intro asZ mZ hasZLen hmZ0 hz0
        have hmZ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asZ ⋆
          R) mZ := by
          framecalc
        have hEval0 : ∀ ctx, acc128Eval ctx asZ nVars = 0 :=
          fun ctx => acc128Eval_zero ctx asZ nVars hz0
        -- Loop 2: accumulate `k` weighted facts (`j < k`)
        let I_j : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop :=
          fun ⟨offJ, j, ()⟩ mJ =>
            ∃ asJ : List (BitVec 64),
              asJ.length = as.length ∧
              (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
                array64 acc asJ ⋆ R) mJ ∧
              j.toNat ≤ k.toNat ∧
              offJ.toNat = off0 + 3 + 3 * j.toNat ∧
              ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
                Int.ofNat dNew.toNat ∣ acc128Eval ctx asJ nVars
        refine wp_while_record_mem id (fun p => k.toNat - p.2.1.toNat) I_j
          (fun Jj hJj => hJj (ms[48 / 8]'(by omega) + 3#64, 0#64, ()) mZ
            ⟨asZ, hasZLen, hmZ, by bv_omega, by rw [hms6]; bv_omega, fun ctx _ => by
              rw [hEval0 ctx]; exact Int.dvd_zero _⟩) ?_
        rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨asJ, hasJLen, hmJ, hjLe, hoffJ, hInvJ⟩ hJRec
        simp only [Blocks.get, id_eq]
        change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j
                  (cs[((ms[48 / 8]'(by omega) + 2#64) * 8#64).toNat / 8]'(by
                    rw [hc82]; omega)) = true → _) ∧
               (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j
                  (cs[((ms[48 / 8]'(by omega) + 2#64) * 8#64).toNat / 8]'(by
                    rw [hc82]; omega)) = false → _)
        constructor
        · intro hjCond
          have hjLt : j.toNat < k.toNat := by
            have h1 : j.toNat < (cs[((ms[48 / 8]'(by omega) + 2#64) * 8#64).toNat / 8]'(by
              rw [hc82]; omega)).toNat := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hjCond
            simp only [hc82] at h1
            exact h1
          have hdMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by
            rw [hc80]; omega) = dNew := by
            simp only [hc80]; rfl
          simp only [hdMatch]
          refine lia_dvdcomb_fast_j_step hMulAdd
            (nfBv := ms[8 / 8]'(by omega)) (stBv := ms[40 / 8]'(by omega))
            (nslotsBv := ms[0]'(by omega) + 1#64) (dNew := dNew)
            hnvLe hmfLe hstrEq hnfLe hfsLen (by omega) hcsLt
            (by rw [hms1]) (by rw [hms5]) hnslots (by omega) hmJ
            (fun as' m' hal hm' => hFail0 fs as' m' rfl (by omega) hm') ?_
          intro fid w q asS mS hasSLen hmS hidLt hwNe hOkKind hSdone
          refine hJRec (offJ + 3#64, j + 1#64, ()) mS (by bv_omega)
            ⟨asS, by omega, hmS, by bv_omega, by bv_omega, ?_⟩
          intro ctx hAll
          let f := decodeFastFact fs nVars stride fid.toNat
          have hevalStep : acc128Eval ctx asS nVars =
              acc128Eval ctx asJ nVars + w.toInt * f.eval ctx := by
            apply acc128Eval_add_mul ctx asJ asS f w.toInt nVars
              (decodeFastFact_coeffs_length fs nVars stride fid.toNat)
              (by have h0 := hSdone 0 (by omega); simp only [Nat.add_zero] at h0; exact h0)
            intro v hv
            have h1 := hSdone (v + 1) (by omega)
            have h2 : f.coeffs.getD v 0 = (fs.getD (fid.toNat * stride + 3 + v) 0#64).toInt := by
              simp [f, decodeFastFact, List.getD_eq_getElem?_getD, hv]
            rw [h2]
            have hidx : fid.toNat * stride + 2 + (v + 1) = fid.toNat * stride + 3 + v := by omega
            rwa [hidx] at h1
          rw [hevalStep]
          exact dvdcomb_accum_step_holds ctx f w dNew q (acc128Eval ctx asJ nVars)
            (hAll fid.toNat hidLt) hwNe hOkKind (hInvJ ctx hAll)
        · intro hjNotCond
          have hjEq : j.toNat = k.toNat := by
            have h1 : decide (j.toNat < (cs[((ms[48 / 8]'(by omega) + 2#64) * 8#64).toNat / 8]'(by
              rw [hc82]; omega)).toNat) = false := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hjNotCond
            simp only [hc82] at h1
            have h2 := of_decide_eq_false h1
            have hkV : (cs[off0 + 2]'(by omega)).toNat = k.toNat := rfl
            omega
          have hdMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by
            rw [hc80]; omega) = dNew := by
            simp only [hc80]; rfl
          have hrfMatch : cs[((ms[48 / 8]'(by omega) + 1#64) * 8#64).toNat / 8]'(by
            rw [hc81]; omega) = rflag := by
            simp only [hc81]; rfl
          simp only [hdMatch, hrfMatch]
          refine lia_dvdcomb_fast_finish_tail hFin hFinMod
            (nfBv := ms[8 / 8]'(by omega)) (stBv := ms[40 / 8]'(by omega))
            (nslotsBv := ms[0]'(by omega) + 1#64) (dNew := dNew) (rflag := rflag) (offJ := offJ)
            hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen (by omega)
            hms1 (by rw [hms1]) (by rw [hms5]) (by rw [hms0]; bv_omega) hdNewPos hmJ hInvJ
            (fun fs' m' hfl hm' => hFail0 fs' asJ m' hfl hasJLen hm') ?_
          intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq hFPres hFholds
          refine hQ 1#64 ms' fs' asJ m' (Or.inr rfl) hms'Len hfs'Len hasJLen hm' (fun _ => ?_)
          refine ⟨?_, ?_, ?_, by omega, ?_, ?_, hFPres, hFholds⟩
          · rw [hms'Eq]
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
          · rw [hms'Eq]
            simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
          · rw [hms'Eq]
            simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
            have h1 : ms[1]'(by omega) = ms.getD 1 0#64 := hms1
            rw [h1]; change nFacts + 1 < 2 ^ 64; omega
          · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
            have h6 : ms[6]'(by omega) = ms.getD 6 0#64 := hms6
            rw [h6]; change off0 ≤ offJ.toNat; omega
          · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
            omega

end LeanQbe.T.Examples.GrindCheckers.Cutsat
