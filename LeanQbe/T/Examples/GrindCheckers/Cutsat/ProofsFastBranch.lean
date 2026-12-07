/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# Mode 0 WP Proofs: `lia_branch_fast` & `lia_unsat_fast` (`GrindCheckers.Cutsat.ProofsFastBranch`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`) branch-and-bound split and refutation/pop rules:
- `lia_branch_fast_wp` (`OP_BRANCH`)
- `lia_unsat_fast_wp` (`OP_UNSAT`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers for Branch Stack & Contradiction Checks -/

private theorem decodeFastFrame_set_other (bs : List (BitVec 64))
    (nVars stride j idx : Nat) (val : BitVec 64)
    (hstr : stride = nVars + 3)
    (hout : idx < j * (stride + 1) ∨ (j + 1) * (stride + 1) ≤ idx) :
    decodeFastFrame (bs.set idx val) nVars stride j = decodeFastFrame bs nVars stride j := by
  unfold decodeFastFrame
  have hget : ∀ k, k < stride + 1 →
      (bs.set idx val).getD (j * (stride + 1) + k) 0#64 = bs.getD (j * (stride + 1) + k) 0#64 := by
    intro k hk
    have hne : idx ≠ j * (stride + 1) + k := by
      rcases hout with h1 | h2
      · omega
      · rw [Nat.add_mul, Nat.one_mul] at h2; omega
    by_cases hlt : j * (stride + 1) + k < bs.length
    · simp [List.getD_eq_getElem?_getD, hlt, List.getElem_set_ne hne]
    · simp [List.getD_eq_getElem?_getD, hlt]
  have h0 := hget 0 (by omega)
  have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega)
  have h3 := hget 3 (by omega)
  simp only [Nat.add_zero] at h0
  dsimp only
  rw [h0, h1, h2, h3]
  congr 2
  apply List.map_congr_left
  intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  have hk := hget (4 + v) (by omega)
  exact congrArg BitVec.toInt (by simpa [Nat.add_assoc] using hk)

private theorem bv64_toInt_pos_of_ne_zero_msb0 (c : BitVec 64)
    (hne0 : c ≠ 0#64) (hmsb : c >>> 63#64 = 0#64) : 0 < c.toInt := by
  have hlt : c.toNat < 2 ^ 63 := by
    have hshift : c >>> 63 = 0#64 := hmsb
    have h := congrArg BitVec.toNat hshift
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [h0] at h
    omega
  have hpos : 0 < c.toNat := by bv_omega
  rw [bv64_toInt_of_lt_pow63 c hlt]
  exact Int.ofNat_lt.mpr hpos

private theorem bv64_toInt_ne_zero_of_ne (c : BitVec 64)
    (hneMin : c ≠ 0x8000000000000000#64) (hne0 : c ≠ 0#64) : c.toInt ≠ 0 := by
  have ⟨h01, _, hint⟩ := bv64_signed_mag c hneMin
  rw [hint]
  rcases h01 with h0 | h1
  · have hpos : 0 < c.toNat := by bv_omega
    have hm : (if c >>> 63#64 ≠ 0#64 then 0#64 - c else c) = c := by simp [h0]
    rw [hm]; simp only [h0, ↓reduceIte]
    intro h; have h0n : c.toNat = 0 := Int.ofNat.inj h; omega
  · have hne1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hpos : 0 < (0#64 - c).toNat := by bv_omega
    have hm : (if c >>> 63#64 ≠ 0#64 then 0#64 - c else c) = 0#64 - c := by simp [h1, hne1]
    rw [hm]; simp only [h1, hne1, ↓reduceIte]
    intro h
    have h0' : Int.ofNat (0#64 - c).toNat = 0 := by omega
    have h0n : (0#64 - c).toNat = 0 := Int.ofNat.inj h0'
    omega

private theorem bv64_not_dvd_of_umod_ne (c d : BitVec 64)
    (hneMin : c ≠ 0x8000000000000000#64) (_hdPos : 0 < d.toNat)
    (hmod : (if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c) % d ≠ 0#64) :
    ¬ (Int.ofNat d.toNat ∣ c.toInt) := by
  have ⟨h01, _, hint⟩ := bv64_signed_mag c hneMin
  let mag := if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c
  have hmodN : mag.toNat % d.toNat ≠ 0 := by
    intro h0; apply hmod; apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_umod, mag] using h0
  have hnotDvdN : ¬ (d.toNat ∣ mag.toNat) := fun hd => hmodN (Nat.mod_eq_zero_of_dvd hd)
  intro hdvd
  rw [hint] at hdvd
  rcases h01 with h0 | h1
  · have hmag : (if (0#64 : BitVec 64) ≠ 0#64 then 0#64 - c else c) = mag := by simp [mag, h0]
    simp only [h0, ↓reduceIte, hmag] at hdvd
    exact hnotDvdN (Int.ofNat_dvd.mp hdvd)
  · have hne1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hmag : (if (1#64 : BitVec 64) ≠ 0#64 then 0#64 - c else c) = mag := by simp [mag, h1]
    simp only [h1, hne1, ↓reduceIte, hmag] at hdvd
    exact hnotDvdN (Int.ofNat_dvd.mp (Int.dvd_neg.mp hdvd))

/-! ## 2. `lia_branch_fast` Loop Helpers & WP Proof -/

private theorem lia_branch_fast_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fs0 fs3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {nVars nFacts stride : Nat} {nVarsBv dstBv cVal : BitVec 64}
    {exitExpr : Expr Val Cont [i64]}
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hdstEq : dstBv.toNat = nFacts * stride) (hdstBnd : nFacts * stride + stride ≤ fs0.length)
    (hdstLt : nFacts * stride < 2 ^ 60) (hfs3Len : fs3.length = fs0.length)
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
        (fun Jv =>
          Blocks.cons
            (fun pv =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pv.fst, Arg.var nVarsBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dstBv, Arg.imm 3, ()) } fun d1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var d1.fst, Arg.var pv.fst, ()) } fun d2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var d2.fst, Arg.imm 8, ()) } fun d3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var d3.fst, ()) } fun d4 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var d4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pv.fst, Arg.imm 1, ()) } fun pvN =>
                Expr.jump Jv.fst (Arg.var pvN.fst, ())))
                exitExpr)
            Blocks.nil)
        fun Jv => Expr.jump Jv.fst (Arg.imm 0, ())) m3 := by
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v, ()⟩ mV =>
      ∃ fsV : List (BitVec 64),
        fsV.length = fs0.length ∧
        (array64 facts fsV ⋆ R) mV ∧
        v.toNat ≤ nVars ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
        fsV.getD (nFacts * stride) 0#64 = 0#64 ∧
        fsV.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
        fsV.getD (nFacts * stride + 2) 0#64 = cVal ∧
        ∀ u, u < v.toNat → fsV.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m3
      ⟨fs3, hfs3Len, hm3, by bv_omega, hfs3Pre, hk0, hd0, hc0, fun _ hu => by bv_omega⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hfsVLen, hmV, hvLe, hVPre, hVk, hVd, hVc, hVNe⟩ hVRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = false → _)
  constructor
  · intro hvCond
    have hvLt : v.toNat < nVars := by
      have h1 : v.toNat < nVarsBv.toNat := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvCond
      omega
    have hdv : ((dstBv + 3#64 + v) * 8#64).toNat / 8 = nFacts * stride + 3 + v.toNat := by bv_omega
    sym =>
      fsteps
      · tactic => bv_omega
      · tactic =>
          rename_i m' fs' fs'Eq hfs' hm'
          have hfs'Eq : fs' = fsV.set (nFacts * stride + 3 + v.toNat) 0#64 := by rw [fs'Eq, hdv]
          refine ⟨fs', by omega, by framecalc, by bv_omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            have hle : (idx + 1) * stride ≤ nFacts * stride :=
              Nat.mul_le_mul_right stride (by omega)
            rw [hfs'Eq, decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
            exact hVPre idx hidx
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride < fsV.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + v.toNat ≠ nFacts * stride by omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride < fsV.length by omega] using hVk
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride + 1 < fsV.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + v.toNat ≠ nFacts * stride + 1 by
                omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fsV.length by
              omega] using hVd
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride + 2 < fsV.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + v.toNat ≠ nFacts * stride + 2 by
                omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 2 < fsV.length by
              omega] using hVc
          · intro u hu
            have hu' : u < v.toNat + 1 := by bv_omega
            rw [hfs'Eq]
            by_cases heq : u = v.toNat
            · rw [heq]; simp [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + v.toNat < fsV.length by omega]
            · simp [List.getD_eq_getElem?_getD, show nFacts * stride + 3 + u < fsV.length by omega,
                List.getElem_set_ne (show nFacts * stride + 3 + v.toNat ≠
                  nFacts * stride + 3 + u by omega)]
              simpa [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + u < fsV.length by omega] using hVNe u (by omega)
  · intro hvNotCond
    have hvEq : v.toNat = nVars := by
      have h1 : decide (v.toNat < nVarsBv.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvNotCond
      have h2 := of_decide_eq_false h1; omega
    exact hExit fsV mV hfsVLen hmV hVPre hVk hVd hVc (fun u hu => hVNe u (by omega))

private theorem lia_branch_fast_term_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert facts : BitVec 64} {cs fs0 fsV : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts stride off0 : Nat} {nVarsBv dstBv cVal kVal offInit : BitVec 64}
    {exitExpr : BitVec 64 × BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hcsLt : cs.length < 2 ^ 58) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hstrEq : stride = nVars + 3) (hdstEq : dstBv.toNat = nFacts * stride)
    (hdstBnd : nFacts * stride + stride ≤ fs0.length) (hdstLt : nFacts * stride < 2 ^ 60)
    (hoffInit : offInit.toNat = off0 + 2) (hkLe : kVal.toNat ≤ 0x0fffffff)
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
        (fun Jj =>
          Blocks.cons
            (fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var p.snd.fst, Arg.var kVal, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var p.fst, Arg.imm 8, ()) } fun c0a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var cert, Arg.var c0a.fst, ()) } fun c0 =>
                Expr.load i64 (Arg.var c0.fst) fun ldVr =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var p.fst, Arg.imm 1, ()) } fun c1a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var c1a.fst, Arg.imm 8, ()) } fun c1b =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var cert, Arg.var c1b.fst, ()) } fun c1 =>
                Expr.load i64 (Arg.var c1.fst) fun ldCf =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var p.fst, Arg.imm 2, ()) } fun offN =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl, args :=
                  (Arg.var ldVr, Arg.var nVarsBv, ()) } fun vge =>
                Expr.jnz (Arg.var vge.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                  (Arg.var ldCf, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun cmin =>
                Expr.jnz (Arg.var cmin.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dstBv, Arg.imm 3, ()) } fun d1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var d1.fst, Arg.var ldVr, ()) } fun d2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var d2.fst, Arg.imm 8, ()) } fun d3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var d3.fst, ()) } fun d4 =>
                Expr.load i64 (Arg.var d4.fst) fun ldCur =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var ldCur, Arg.var ldCf, ()) } fun pSum =>
                Expr.let_ { sig := [i64, i64], code := OpCode.xor i64, args :=
                  (Arg.var ldCur, Arg.var pSum.fst, ()) } fun x1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.xor i64, args :=
                  (Arg.var ldCf, Arg.var pSum.fst, ()) } fun x2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.and i64, args :=
                  (Arg.var x1.fst, Arg.var x2.fst, ()) } fun x3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
                  (Arg.var x3.fst, Arg.imm 63, ()) } fun x4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                  (Arg.var x4.fst, Arg.imm 0, ()) } fun ovf =>
                Expr.jnz (Arg.var ovf.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                  (Arg.var pSum.fst, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun smin =>
                Expr.jnz (Arg.var smin.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dstBv, Arg.imm 3, ()) } fun s1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var s1.fst, Arg.var ldVr, ()) } fun s2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var s2.fst, Arg.imm 8, ()) } fun s3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var s3.fst, ()) } fun s4 =>
                Expr.store (t := i64) (Arg.var pSum.fst) (Arg.var s4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var p.snd.fst, Arg.imm 1, ()) } fun jN =>
                Expr.jump Jj.fst (Arg.var offN.fst, Arg.var jN.fst, ())))))))
                (exitExpr p))
            Blocks.nil)
        fun Jj => Expr.jump Jj.fst (Arg.var offInit, Arg.imm 0, ())) mV := by
  let I_j : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨offJ, j, ()⟩ mJ =>
      ∃ fsJ : List (BitVec 64),
        fsJ.length = fs0.length ∧
        (array64 cert cs ⋆ array64 facts fsJ ⋆ R) mJ ∧
        j.toNat ≤ kVal.toNat ∧
        offJ.toNat = off0 + 2 + 2 * j.toNat ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fsJ nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
        fsJ.getD (nFacts * stride) 0#64 = 0#64 ∧
        fsJ.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
        fsJ.getD (nFacts * stride + 2) 0#64 = cVal ∧
        ∀ u, u < nVars → fsJ.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64
  refine wp_while_record_mem id (fun p => kVal.toNat - p.2.1.toNat) I_j
    (fun Jj hJj => hJj (offInit, 0#64, ()) mV
      ⟨fsV, hfsVLen, hmV, by bv_omega, by simpa using hoffInit, hVPre, hVk, hVd, hVc, hVNe⟩) ?_
  rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨fsJ, hfsJLen, hmJ, hjLe, hoffJ, hJPre, hJk, hJd, hJc, hJNe⟩ hJRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j kVal = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j kVal = false → _)
  constructor
  · intro hjCond
    have hjLt : j.toNat < kVal.toNat := by
      simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hjCond
    have hjBnd : offJ.toNat + 2 ≤ cs.length := by omega
    have hjLt58 : offJ.toNat < 2 ^ 58 := Nat.lt_of_lt_of_le (by omega) hcsLt
    have hcJ0 : (offJ * 8#64).toNat / 8 = offJ.toNat := by bv_omega
    have hcJ1 : ((offJ + 1#64) * 8#64).toNat / 8 = offJ.toNat + 1 := by bv_omega
    sym =>
      fsteps_nogrp
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => exact hFail fsJ mJ hfsJLen hmJ
      · tactic => bv_omega
      · tactic =>
          rename_i hcVr _ _ m' fs' fs'Eq hfs' hm'
          let vr := cs[(offJ * 8#64).toNat / 8]'(by rw [hcJ0]; omega)
          have hvrLt : vr.toNat < nVars := by
            have heq : offJ.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = (offJ * 8#64).toNat / 8 := by
              bv_omega
            simp only [heq] at hcVr; dsimp only [vr]; omega
          have hvrBnd : nFacts * stride + 3 + vr.toNat < fsJ.length := by omega
          have hdvr : ((dstBv + 3#64 + vr) * 8#64).toNat / 8 = nFacts * stride + 3 + vr.toNat := by
            bv_omega
          have hsumNe : fsJ[nFacts * stride + 3 + vr.toNat]'hvrBnd +
              cs[((offJ + 1#64) * 8#64).toNat / 8]'(by rw [hcJ1]; omega) ≠ 0x8000000000000000#64 :=
                by
            have heq0 : offJ.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = (offJ * 8#64).toNat / 8 := by
              bv_omega
            have heq1 : (offJ.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                ((offJ + 1#64) * 8#64).toNat / 8 := by bv_omega
            have hdvr' : (dstBv.toNat + 3 + vr.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                nFacts * stride + 3 + vr.toNat := by bv_omega
            simp only [heq0, heq1] at hc
            dsimp only [vr] at hdvr'
            simpa only [hdvr'] using hc
          let sumVal := fsJ[nFacts * stride + 3 + vr.toNat]'hvrBnd +
              cs[((offJ + 1#64) * 8#64).toNat / 8]'(by rw [hcJ1]; omega)
          have hfs'Eq : fs' = fsJ.set (nFacts * stride + 3 + vr.toNat) sumVal := by
            rw [fs'Eq]
            have hget : fsJ[((dstBv + 3#64 + vr) * 8#64).toNat / 8]'(by rw [hdvr]; exact hvrBnd) =
                fsJ[nFacts * stride + 3 + vr.toNat]'hvrBnd := by congr 1
            rw [hget]; congr 1
          refine ⟨fs', by omega, by framecalc, by bv_omega, by bv_omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            have hle : (idx + 1) * stride ≤ nFacts * stride :=
              Nat.mul_le_mul_right stride (by omega)
            rw [hfs'Eq, decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
            exact hJPre idx hidx
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD, show nFacts * stride < fsJ.length by
            omega,
              List.getElem_set_ne (show nFacts * stride + 3 + vr.toNat ≠ nFacts * stride by omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride < fsJ.length by omega] using hJk
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride + 1 < fsJ.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + vr.toNat ≠ nFacts * stride + 1 by
                omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fsJ.length by
              omega] using hJd
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride + 2 < fsJ.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + vr.toNat ≠ nFacts * stride + 2 by
                omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 2 < fsJ.length by
              omega] using hJc
          · intro u hu
            rw [hfs'Eq]
            by_cases heq : u = vr.toNat
            · rw [heq]; simp [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + vr.toNat < fsJ.length by omega]
              exact hsumNe
            · simp [List.getD_eq_getElem?_getD, show nFacts * stride + 3 + u < fsJ.length by omega,
                List.getElem_set_ne (show nFacts * stride + 3 + vr.toNat ≠
                  nFacts * stride + 3 + u by omega)]
              simpa [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + u < fsJ.length by omega] using hJNe u hu
  · intro hjNotCond
    have hjEq : j.toNat = kVal.toNat := by
      have h1 : decide (j.toNat < kVal.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hjNotCond
      have h2 := of_decide_eq_false h1; omega
    exact hExit offJ j fsJ mJ (by omega) hfsJLen hmJ hJPre hJk hJd hJc hJNe

private theorem lia_branch_fast_push_bstack {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms fs0 fsJ bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth stride : Nat}
    {nVarsBv nfBv spBv strBv dstBv cVal offEnd : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hmdLe : maxDepth ≤ 4096) (hstrEq : stride = nVars + 3)
    (hnfLt : nFacts < maxFacts) (hspLt : sp < maxDepth)
    (hnfBv : nfBv = ms.getD 1 0#64) (hspBv : spBv = ms.getD 3 0#64)
    (hstrBv : strBv = ms.getD 5 0#64)
    (hnfVal : nFacts = (ms.getD 1 0#64).toNat) (hspVal : sp = (ms.getD 3 0#64).toNat)
    (hstrVal : stride = (ms.getD 5 0#64).toNat)
    (hdstEq : dstBv.toNat = nFacts * stride)
    (hfsLen : fsJ.length = fs0.length) (hfs0Len : fs0.length = maxFacts * stride)
    (hbsLen : bs.length = maxDepth * (stride + 1))
    (_hcNeMin : cVal ≠ 0x8000000000000000#64) (_hcNeMin1 : cVal ≠ 0x8000000000000001#64)
    (_hJPre : ∀ idx, idx < nFacts →
      decodeFastFact fsJ nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (_hJk : fsJ.getD (nFacts * stride) 0#64 = 0#64)
    (_hJd : fsJ.getD (nFacts * stride + 1) 0#64 = 0#64)
    (_hJc : fsJ.getD (nFacts * stride + 2) 0#64 = cVal)
    (_hJNe : ∀ u, u < nVars → fsJ.getD (nFacts * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64)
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
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var strBv, Arg.imm 1, ()) } fun bstr =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var spBv, Arg.var bstr.fst, ()) } fun bbase =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var bbase.fst, Arg.imm 8, ()) } fun b0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bstack, Arg.var b0a.fst, ()) } fun b0 =>
      Expr.store (t := i64) (Arg.var nfBv) (Arg.var b0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bbase.fst, Arg.imm 1, ()) } fun b1a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var b1a.fst, Arg.imm 8, ()) } fun b1b =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bstack, Arg.var b1b.fst, ()) } fun b1 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var b1.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bbase.fst, Arg.imm 2, ()) } fun b2a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var b2a.fst, Arg.imm 8, ()) } fun b2b =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bstack, Arg.var b2b.fst, ()) } fun b2 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var b2.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bbase.fst, Arg.imm 3, ()) } fun b3a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var b3a.fst, Arg.imm 8, ()) } fun b3b =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bstack, Arg.var b3b.fst, ()) } fun b3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
        (Arg.imm 0, Arg.var cVal, ()) } fun nc =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var nc.fst, Arg.imm 1, ()) } fun nc1 =>
      Expr.store (t := i64) (Arg.var nc1.fst) (Arg.var b3.fst)
      (Expr.group (sig := [[i64]])
        (fun J2 =>
          Blocks.cons
            (fun pv2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pv2.fst, Arg.var nVarsBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bbase.fst, Arg.imm 4, ()) } fun bd1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bd1.fst, Arg.var pv2.fst, ()) } fun bd2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var bd2.fst, Arg.imm 8, ()) } fun bd3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bstack, Arg.var bd3.fst, ()) } fun bd4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dstBv, Arg.imm 3, ()) } fun fd1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var fd1.fst, Arg.var pv2.fst, ()) } fun fd2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var fd2.fst, Arg.imm 8, ()) } fun fd3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var fd3.fst, ()) } fun fd4 =>
                Expr.load i64 (Arg.var fd4.fst) fun ldF =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                  (Arg.imm 0, Arg.var ldF, ()) } fun negF =>
                Expr.store (t := i64) (Arg.var negF.fst) (Arg.var bd4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pv2.fst, Arg.imm 1, ()) } fun pvN =>
                Expr.jump J2.fst (Arg.var pvN.fst, ())))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 1, Arg.imm 8, ()) } fun m1a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var m1a.fst, ()) } fun m1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var nfBv, Arg.imm 1, ()) } fun nf1 =>
                Expr.store (t := i64) (Arg.var nf1.fst) (Arg.var m1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 3, Arg.imm 8, ()) } fun m3a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var m3a.fst, ()) } fun m3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var spBv, Arg.imm 1, ()) } fun sp1 =>
                Expr.store (t := i64) (Arg.var sp1.fst) (Arg.var m3.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 6, Arg.imm 8, ()) } fun m6a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var m6a.fst, ()) } fun m6 =>
                Expr.store (t := i64) (Arg.var offEnd) (Arg.var m6.fst)
                (Expr.ret (Arg.imm (t := i64) 1, ()))))))
            Blocks.nil)
        fun J2 => Expr.jump J2.fst (Arg.imm 0, ())))))) mJ := by
  have hdstBnd : nFacts * stride + stride ≤ fsJ.length := by
    rw [hfsLen, hfs0Len]
    calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hdstLt : nFacts * stride < 2 ^ 60 := by
    have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hbstrEq : (strBv + 1#64).toNat = stride + 1 := by rw [hstrBv]; bv_omega
  have hbbaseEq : (spBv * (strBv + 1#64)).toNat = sp * (stride + 1) := by
    rw [BitVec.toNat_mul, hspBv, ← hspVal, hbstrEq, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (show sp ≤ 4096 by omega) (show stride + 1 ≤ 65540 by omega)) (by decide)
  have hbbaseBnd : sp * (stride + 1) + (stride + 1) ≤ bs.length := by
    rw [hbsLen]
    calc sp * (stride + 1) + (stride + 1) = (sp + 1) * (stride + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxDepth * (stride + 1) := Nat.mul_le_mul_right _ (by omega)
  have hbbaseLt : sp * (stride + 1) < 2 ^ 60 := by
    have : sp * (stride + 1) ≤ 4096 * 65540 := Nat.mul_le_mul (by omega) (by omega); omega
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i mb1 bs1 bs1Eq hbs1 hmb1 mb2 bs2 bs2Eq hbs2 hmb2
          mb3 bs3 bs3Eq hbs3 hmb3 mb4 bs4 bs4Eq hbs4 hmb4
        have hbb0 : ((spBv * (strBv + 1#64)) * 8#64).toNat / 8 = sp * (stride + 1) := by bv_omega
        have hbb1 : (((spBv * (strBv + 1#64)) + 1#64) * 8#64).toNat / 8 = sp * (stride + 1) + 1 :=
          by
          bv_omega
        have hbb2 : (((spBv * (strBv + 1#64)) + 2#64) * 8#64).toNat / 8 = sp * (stride + 1) + 2 :=
          by
          bv_omega
        have hbb3 : (((spBv * (strBv + 1#64)) + 3#64) * 8#64).toNat / 8 = sp * (stride + 1) + 3 :=
          by
          bv_omega
        have hbs4Eq : bs4 = (((bs.set (sp * (stride + 1)) nfBv).set
            (sp * (stride + 1) + 1) 0#64).set (sp * (stride + 1) + 2) 0#64).set
            (sp * (stride + 1) + 3) (0#64 - cVal + 1#64) := by
          rw [bs4Eq, bs3Eq, bs2Eq, bs1Eq, hbb0, hbb1, hbb2, hbb3]
        have hbs4Pre : ∀ idx, idx < sp →
            decodeFastFrame bs4 nVars stride idx = decodeFastFrame bs nVars stride idx := by
          intro idx hidx
          have hle : (idx + 1) * (stride + 1) ≤ sp * (stride + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [hbs4Eq,
            decodeFastFrame_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
            decodeFastFrame_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
            decodeFastFrame_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
            decodeFastFrame_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
        have hbs4Hdr : bs4.getD (sp * (stride + 1)) 0#64 = ms.getD 1 0#64 ∧
            bs4.getD (sp * (stride + 1) + 1) 0#64 = 0#64 ∧
            bs4.getD (sp * (stride + 1) + 2) 0#64 = 0#64 ∧
            bs4.getD (sp * (stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 := by
          rw [hbs4Eq, hnfBv]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [List.getD_eq_getElem?_getD, show sp * (stride + 1) < bs.length by omega,
              List.getElem_set_ne, List.getElem_set_self]
          · simp [List.getD_eq_getElem?_getD, show sp * (stride + 1) + 1 < bs.length by omega,
              List.getElem_set_ne, List.getElem_set_self]
          · simp [List.getD_eq_getElem?_getD, show sp * (stride + 1) + 2 < bs.length by omega,
              List.getElem_set_ne, List.getElem_set_self]
          · simp [List.getD_eq_getElem?_getD, show sp * (stride + 1) + 3 < bs.length by omega,
              List.getElem_set_self]
        let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop :=
          fun ⟨v2, ()⟩ m2 =>
            ∃ bs2 : List (BitVec 64),
              bs2.length = bs.length ∧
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
        refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2
          (fun J2 hJ2 => hJ2 (0#64, ()) mb4
            ⟨bs4, by omega, by framecalc, by bv_omega, hbs4Pre,
              hbs4Hdr.1, hbs4Hdr.2.1, hbs4Hdr.2.2.1, hbs4Hdr.2.2.2, fun _ hu => by bv_omega⟩) ?_
        rintro J2 ⟨v2, ⟨⟩⟩ m2
          ⟨bs2, hbs2Len, hm2, hv2Le, hB2Pre, hB2n, hB2k, hB2d, hB2c, hB2neg⟩ h2Rec
        simp only [Blocks.get, id_eq]
        change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v2 nVarsBv = true →
          _) ∧
          (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v2 nVarsBv = false → _)
        constructor
        · intro hv2Cond
          have hv2Lt : v2.toNat < nVars := by
            have h1 : v2.toNat < nVarsBv.toNat := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hv2Cond
            omega
          have hfd2 : ((dstBv + 3#64 + v2) * 8#64).toNat / 8 = nFacts * stride + 3 + v2.toNat := by
            bv_omega
          have hbd2 : (((spBv * (strBv + 1#64)) + 4#64 + v2) * 8#64).toNat / 8 =
              sp * (stride + 1) + 4 + v2.toNat := by bv_omega
          sym =>
            fsteps
            · tactic => bv_omega
            · tactic =>
                rename_i m' bs' bs'Eq hbs' hm'
                have hbs'Eq : bs' = bs2.set (sp * (stride + 1) + 4 + v2.toNat)
                    (0#64 - fsJ.getD (nFacts * stride + 3 + v2.toNat) 0#64) := by
                  rw [bs'Eq, hbd2]; congr 2
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]; simp only [hfd2]
                refine ⟨bs', by omega, by framecalc, by bv_omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro idx hidx
                  have hle : (idx + 1) * (stride + 1) ≤ sp * (stride + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [hbs'Eq, decodeFastFrame_set_other _ nVars stride idx _ _ hstrEq
                    (Or.inr (by omega))]
                  exact hB2Pre idx hidx
                · rw [hbs'Eq]; simp [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) < bs2.length by omega,
                    List.getElem_set_ne (show sp * (stride + 1) + 4 + v2.toNat ≠
                      sp * (stride + 1) by omega)]
                  simpa [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) < bs2.length by omega] using hB2n
                · rw [hbs'Eq]; simp [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) + 1 < bs2.length by omega,
                    List.getElem_set_ne (show sp * (stride + 1) + 4 + v2.toNat ≠
                      sp * (stride + 1) + 1 by omega)]
                  simpa [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) + 1 < bs2.length by omega] using hB2k
                · rw [hbs'Eq]; simp [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) + 2 < bs2.length by omega,
                    List.getElem_set_ne (show sp * (stride + 1) + 4 + v2.toNat ≠
                      sp * (stride + 1) + 2 by omega)]
                  simpa [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) + 2 < bs2.length by omega] using hB2d
                · rw [hbs'Eq]; simp [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) + 3 < bs2.length by omega,
                    List.getElem_set_ne (show sp * (stride + 1) + 4 + v2.toNat ≠
                      sp * (stride + 1) + 3 by omega)]
                  simpa [List.getD_eq_getElem?_getD,
                    show sp * (stride + 1) + 3 < bs2.length by omega] using hB2c
                · intro u hu
                  have hu' : u < v2.toNat + 1 := by bv_omega
                  rw [hbs'Eq]
                  by_cases heq : u = v2.toNat
                  · rw [heq]; simp [List.getD_eq_getElem?_getD,
                      show sp * (stride + 1) + 4 + v2.toNat < bs2.length by omega]
                  · simp [List.getD_eq_getElem?_getD,
                      show sp * (stride + 1) + 4 + u < bs2.length by omega,
                      List.getElem_set_ne (show sp * (stride + 1) + 4 + v2.toNat ≠
                        sp * (stride + 1) + 4 + u by omega)]
                    simpa [List.getD_eq_getElem?_getD,
                      show sp * (stride + 1) + 4 + u < bs2.length by omega] using hB2neg u (by
                        omega)
        · intro hv2NotCond
          have hv2Eq : v2.toNat = nVars := by
            have h1 : decide (v2.toNat < nVarsBv.toNat) = false := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hv2NotCond
            have h2 := of_decide_eq_false h1; omega
          sym =>
            fsteps
            · tactic =>
                rename_i mm1 mp1 mp1Eq hmp1 hmm1 mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
                have hmp3Eq : mp3 = ((ms.set 1 (ms.getD 1 0#64 + 1#64)).set
                    3 (ms.getD 3 0#64 + 1#64)).set 6 offEnd := by
                  rw [mp3Eq, mp2Eq, mp1Eq, hnfBv, hspBv]
                exact hDone mp3 bs2 mm3 (by omega) hbs2Len (by framecalc) hmp3Eq hB2Pre
                  hB2n hB2k hB2d hB2c (fun u hu => hB2neg u (by omega))

/-- WP soundness of `lia_branch_fast`. -/
public theorem lia_branch_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaBranchFastSpec xs m Q X → Func.wp Γ lia_branch_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have hms0 : ms[0]'(by omega) = ms.getD 0 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms1 : ms[8 / 8]'(by omega) = ms.getD 1 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms2 : ms[16 / 8]'(by omega) = ms.getD 2 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms3 : ms[24 / 8]'(by omega) = ms.getD 3 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms4 : ms[32 / 8]'(by omega) = ms.getD 4 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms5 : ms[40 / 8]'(by omega) = ms.getD 5 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms6 : ms[48 / 8]'(by omega) = ms.getD 6 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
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
          rw [hms1, hms2] at hcNf; dsimp only [nFacts, maxFacts]; omega
        have hspLt : sp < maxDepth := by
          rw [hms3, hms4] at hcSp; dsimp only [sp, maxDepth]; omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff2 : off0 + 2 ≤ cs.length := by
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
          rw [hms6, hcwords, h2, Nat.mod_eq_of_lt (show off0 + 2 < 2 ^ 64 by omega)] at hcOff
          omega
        have ho0 : off0 < cs.length := by omega
        have ho1 : off0 + 1 < cs.length := by omega
        let cVal := cs[off0]'ho0
        let kVal := cs[off0 + 1]'ho1
        have hcr0 : (ms[6]'hm6Lt).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
          rw [hms6']; have h8 : 8 % 2 ^ 64 = 8 := by decide
          rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
        have hcr1 : ((ms[6]'hm6Lt).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 + 1 := by
          rw [hms6']; have h8 : 8 % 2 ^ 64 = 8 := by decide
          rw [h8, Nat.mod_eq_of_lt (show off0 + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show (off0 + 1) * 8 < 2 ^ 64 by omega)]; omega
        have hcNeMin : cVal ≠ 0x8000000000000000#64 := by simp only [hcr0] at hcC0; exact hcC0
        have hcNeMin1 : cVal ≠ 0x8000000000000001#64 := by simp only [hcr0] at hcC1; exact hcC1
        have hkLe : kVal.toNat ≤ 0x0fffffff := by
          simp only [hcr1] at hcK
          have hm' : BitVec.toNat (268435455 : BitVec 64) = 0x0fffffff := rfl
          rw [hm'] at hcK; dsimp only [kVal]; omega
        have hoffEnd : off0 + 2 + 2 * kVal.toNat ≤ cs.length := by
          simp only [hcr1] at hc
          simp only [hms6, hcwords] at hc
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
          simp only [h2] at hc
          have h258 : 2 ^ 58 + 2 + 2 * 0x0fffffff < 2 ^ 64 := by decide
          dsimp only [kVal] at hkLe ⊢
          rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
        clear hcr0 hcr1 hcNf hcSp hcC0 hcC1 hcK
        have hc80 : ∀ h, cs[(ms[6]'hm6Lt * 8#64).toNat / 8]'h = cVal := fun _ => by
          have h1 : (ms[6]'hm6Lt * 8#64).toNat / 8 = off0 := by
            rw [hms6', BitVec.toNat_mul]
            have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
            rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
          simp only [h1]; rfl
        have hc81 : ∀ h, cs[((ms[6]'hm6Lt + 1#64) * 8#64).toNat / 8]'h = kVal := fun _ => by
          have h1 : ((ms[6]'hm6Lt + 1#64) * 8#64).toNat / 8 = off0 + 1 := by
            rw [hms6', BitVec.toNat_mul, BitVec.toNat_add]
            have h1' : (1#64 : BitVec 64).toNat = 1 := rfl
            have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
            rw [h1', h8, Nat.mod_eq_of_lt (show off0 + 1 < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show (off0 + 1) * 8 < 2 ^ 64 by omega)]; omega
          simp only [h1]; rfl
        have hdstEq : (ms[8 / 8]'(by omega) * ms[40 / 8]'(by omega)).toNat = nFacts * stride := by
          rw [BitVec.toNat_mul, hms1, hms5, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show nFacts ≤ 65536 by omega) (show stride ≤ 65539 by omega))
            (by decide)
        have hdstBnd : nFacts * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hdstLt : nFacts * stride < 2 ^ 60 := by
          have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
        simp only [hc80, hc81]
        clear hc80 hc81
        generalize hdstV : ms[8 / 8]'(by omega) * ms[40 / 8]'(by omega) = dstBv at hdstEq ⊢
        have hd0 : (dstBv * 8#64).toNat / 8 = nFacts * stride := by bv_omega
        have hd1 : ((dstBv + 1#64) * 8#64).toNat / 8 = nFacts * stride + 1 := by bv_omega
        have hd2 : ((dstBv + 2#64) * 8#64).toNat / 8 = nFacts * stride + 2 := by bv_omega
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 fs1 fs1Eq hfs1 hm1 m2 fs2 fs2Eq hfs2 hm2 m3 fs3 fs3Eq hfs3 hm3
              have hfs3Len : fs3.length = fs.length := by omega
              have hfs3Eq : fs3 = ((fs.set (nFacts * stride) 0#64).set
                  (nFacts * stride + 1) 0#64).set (nFacts * stride + 2) cVal := by
                rw [fs3Eq, fs2Eq, fs1Eq, hd0, hd1, hd2]
              have hfs3Pre : ∀ idx, idx < nFacts →
                  decodeFastFact fs3 nVars stride idx = decodeFastFact fs nVars stride idx := by
                intro idx hidx
                have hle : (idx + 1) * stride ≤ nFacts * stride :=
                  Nat.mul_le_mul_right stride (by omega)
                rw [hfs3Eq,
                  decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
                  decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
                  decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
              have hfs3Hdr : fs3.getD (nFacts * stride) 0#64 = 0#64 ∧
                  fs3.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
                  fs3.getD (nFacts * stride + 2) 0#64 = cVal := by
                rw [hfs3Eq]
                refine ⟨?_, ?_, ?_⟩
                · simp [List.getD_eq_getElem?_getD, show nFacts * stride < fs.length by omega,
                    List.getElem_set_ne, List.getElem_set_self]
                · simp [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fs.length by omega,
                    List.getElem_set_ne, List.getElem_set_self]
                · simp [List.getD_eq_getElem?_getD, show nFacts * stride + 2 < fs.length by omega,
                    List.getElem_set_self]
              refine lia_branch_fast_zero_loop
                (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 bstack bs ⋆ R)
                (fs0 := fs) (fs3 := fs3) (nVarsBv := ms[0]'(by omega)) (dstBv := dstBv) (cVal :=
                  cVal)
                (by rw [hms0]) hnvLe hstrEq hdstEq hdstBnd hdstLt hfs3Len
                hfs3Pre hfs3Hdr.1 hfs3Hdr.2.1 hfs3Hdr.2.2 (by framecalc) ?_
              intro fsV mV hfsVLen hmV hVPre hVk hVd hVc hVNe
              refine lia_branch_fast_term_loop
                (R := array64 mPtr ms ⋆ array64 bstack bs ⋆ R)
                (fs0 := fs) (fsV := fsV) (mV := mV) (nVarsBv := ms[0]'(by omega)) (dstBv := dstBv)
                (cVal := cVal) (kVal := kVal) (offInit := ms[48 / 8]'(by omega) + 2#64)
                hcsLt (by rw [hms0]) hnvLe hstrEq hdstEq hdstBnd hdstLt
                (by rw [hms6]; bv_omega) hkLe hoffEnd hfsVLen hVPre hVk hVd hVc hVNe
                (by framecalc) (fun fs' m' hfl hm' => hFail0 fs' bs m' hfl rfl (by framecalc)) ?_
              intro offEnd _jEnd fsJ mJ hoffEndEq hfsJLen hmJ hJPre hJk hJd hJc hJNe
              refine lia_branch_fast_push_bstack
                (R := array64 cert cs ⋆ R) (ms := ms) (fs0 := fs) (fsJ := fsJ) (bs := bs)
                (nVarsBv := ms[0]'(by omega)) (nfBv := ms[8 / 8]'(by omega))
                (spBv := ms[24 / 8]'(by omega)) (strBv := ms[40 / 8]'(by omega))
                (dstBv := dstBv) (cVal := cVal) (offEnd := offEnd)
                hmsLen (by rw [hms0]) hnvLe hmfLe hmdLe hstrEq hnfLt hspLt
                hms1 hms3 hms5 rfl rfl rfl hdstEq hfsJLen hfsLen hbsLen
                hcNeMin hcNeMin1 hJPre hJk hJd hJc hJNe (by framecalc) ?_
              intro mp3 bs2 mm3 hmp3Len hbs2Len hmm3 hmp3Eq hB2Pre hB2n hB2k hB2d hB2c hB2neg
              refine hQ 1#64 mp3 fsJ bs2 mm3 (Or.inr rfl) hmp3Len hfsJLen hbs2Len
                (by framecalc) (fun _ => ?_)
              have hCfg : FastMetaSameCfg ms mp3 := by
                rw [hmp3Eq]
                refine ⟨by simp [hmsLen], ?_, ?_, ?_, ?_⟩ <;>
                  simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
              have hmp1 : (mp3.getD 1 0#64).toNat = nFacts + 1 := by
                rw [hmp3Eq]; simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                have h1 : ms[1]'(by omega) = ms.getD 1 0#64 := hms1; rw [h1]; omega
              have hmp3s : (mp3.getD 3 0#64).toNat = sp + 1 := by
                rw [hmp3Eq]; simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                have h3 : ms[3]'(by omega) = ms.getD 3 0#64 := hms3; rw [h3]; omega
              have hmp6 : (mp3.getD 6 0#64).toNat = offEnd.toNat := by
                rw [hmp3Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
              refine ⟨hCfg, hmp1, by omega, hmp3s, by omega, by omega, by omega, ?_, ?_⟩
              · intro hBsPre j hj
                by_cases hlt : j < sp
                · have hfr := congrArg BranchFrame.savedN (hB2Pre j hlt)
                  dsimp only [decodeFastFrame] at hfr; rw [hfr]; exact hBsPre j hlt
                · have heq : j = sp := by omega
                  subst heq; rw [hB2n]; exact hnfLt
              intro ctx ⟨hwf0, hinv0⟩
              unfold FastSemInv; dsimp only
              rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s]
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
                (by simp [decodeFastFact, decodeFastFrame])
                (fun u hu => by
                  have huN : u < nVars := by simpa [decodeFastFact] using hu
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
                        dsimp only [decodeFastFrame] at h1; rw [hB2n] at h1; exact h1.symm
                      rw [hsn])

/-! ## 3. `lia_unsat_fast` Pop Helper & WP Proof -/

private theorem lia_unsat_fast_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms mp1 fs bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64}
    {nVars nFacts maxFacts sp maxDepth stride idN : Nat}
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
      (Expr.load i64 (Arg.var (bstack + (spBv - 1#64) * (strBv + 1#64) * 8#64,
        ()).fst) fun savedN =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var savedN, Arg.var strBv, ()) } fun dst =>
      Expr.group (sig := [[i64]])
        (fun Jc =>
          Blocks.cons
            (fun pj =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pj.fst, Arg.var strBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dst.fst, Arg.var pj.fst, ()) } fun d1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var d1.fst, Arg.imm 8, ()) } fun d2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var d2.fst, ()) } fun d3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var ((spBv - 1#64) * (strBv + 1#64), ()).fst, Arg.imm 1, ()) } fun s1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var s1.fst, Arg.var pj.fst, ()) } fun s2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var s2.fst, Arg.imm 8, ()) } fun s3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bstack, Arg.var s3.fst, ()) } fun s4 =>
                Expr.load i64 (Arg.var s4.fst) fun ldB =>
                Expr.store (t := i64) (Arg.var ldB) (Arg.var d3.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pj.fst, Arg.imm 1, ()) } fun pjN =>
                Expr.jump Jc.fst (Arg.var pjN.fst, ())))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 1, Arg.imm 8, ()) } fun m1a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var m1a.fst, ()) } fun m1p =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var savedN, Arg.imm 1, ()) } fun sn1 =>
                Expr.store (t := i64) (Arg.var sn1.fst) (Arg.var m1p.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 3, Arg.imm 8, ()) } fun m3a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var m3a.fst, ()) } fun m3p =>
                Expr.store (t := i64) (Arg.var (spBv - 1#64, ()).fst) (Arg.var m3p.fst)
                (Expr.ret (Arg.imm (t := i64) 1, ())))))
            Blocks.nil)
        fun Jc => Expr.jump Jc.fst (Arg.imm 0, ())) m1 := by
  have hnspEq : (spBv - 1#64).toNat = sp - 1 := by rw [hspBv]; bv_omega
  have hbstrEq : (strBv + 1#64).toNat = stride + 1 := by rw [hstrBv]; bv_omega
  have hbbEq : ((spBv - 1#64) * (strBv + 1#64)).toNat = (sp - 1) * (stride + 1) := by
    rw [BitVec.toNat_mul, hnspEq, hbstrEq, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (show sp - 1 ≤ 4096 by omega) (show stride + 1 ≤ 65540 by omega)) (by decide)
  have hbbBnd : (sp - 1) * (stride + 1) + (stride + 1) ≤ bs.length := by
    rw [hbsLen]
    calc (sp - 1) * (stride + 1) + (stride + 1) = (sp - 1 + 1) * (stride + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
      _ = sp * (stride + 1) := by congr 1; omega
      _ ≤ maxDepth * (stride + 1) := Nat.mul_le_mul_right _ (by omega)
  have hbbLt : (sp - 1) * (stride + 1) < 2 ^ 60 := by
    have : (sp - 1) * (stride + 1) ≤ 4096 * 65540 := Nat.mul_le_mul (by omega) (by omega); omega
  have hbb0 : (((spBv - 1#64) * (strBv + 1#64)) * 8#64).toNat / 8 = (sp - 1) * (stride + 1) := by
    bv_omega
  sym =>
    fsteps_nogrp
    · tactic =>
        let savedNBv := bs[(sp - 1) * (stride + 1)]'(by omega)
        have hsnLt : savedNBv.toNat < maxFacts := by
          have h := hBsBnd (sp - 1) (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
            omega), Option.getD_some] at h
          exact h
        have hdstEq : (savedNBv * strBv).toNat = savedNBv.toNat * stride := by
          rw [BitVec.toNat_mul, hstrBv, ← hstrVal, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show savedNBv.toNat ≤ 65536 by omega) (show stride ≤ 65539 by omega))
            (by decide)
        have hdstBnd : savedNBv.toNat * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc savedNBv.toNat * stride + stride = (savedNBv.toNat + 1) * stride := by
                rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hdstLt : savedNBv.toNat * stride < 2 ^ 60 := by
          have : savedNBv.toNat * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hsnMatch : bs[(((spBv - 1#64) * (strBv + 1#64)) * 8#64).toNat / 8]'(by
            rw [hbb0]; omega) = savedNBv := by simp only [hbb0]; rfl
        simp only [hsnMatch]
        generalize hbbV : (spBv - 1#64) * (strBv + 1#64) = bbaseBv at hbbEq ⊢
        generalize hdstV : savedNBv * strBv = dstBv at hdstEq ⊢
        let I_c : BitVec 64 × PUnit → Mem 64 → Prop :=
          fun ⟨j, ()⟩ mC =>
            ∃ fsC : List (BitVec 64),
              fsC.length = fs.length ∧
              (array64 mPtr mp1 ⋆ array64 facts fsC ⋆ array64 bstack bs ⋆ R) mC ∧
              j.toNat ≤ stride ∧
              (∀ idx, idx < savedNBv.toNat →
                decodeFastFact fsC nVars stride idx = decodeFastFact fs nVars stride idx) ∧
              ∀ k, k < j.toNat →
                fsC.getD (savedNBv.toNat * stride + k) 0#64 =
                  bs.getD ((sp - 1) * (stride + 1) + 1 + k) 0#64
        refine wp_while_record_mem id (fun p => stride - p.1.toNat) I_c
          (fun Jc hJc => hJc (0#64, ()) m1
            ⟨fs, rfl, hm1, by bv_omega, fun _ _ => rfl, fun _ hk => by bv_omega⟩) ?_
        rintro Jc ⟨j, ⟨⟩⟩ mC ⟨fsC, hfsCLen, hmC, hjLe, hCPre, hCCopy⟩ hCRec
        simp only [Blocks.get, id_eq]
        change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j strBv = true → _) ∧
          (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j strBv = false → _)
        constructor
        · intro hjCond
          have hjLt : j.toNat < stride := by
            have h1 : j.toNat < strBv.toNat := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hjCond
            rw [hstrBv, ← hstrVal] at h1; exact h1
          have hbj : ((bbaseBv + 1#64 + j) * 8#64).toNat / 8 =
              (sp - 1) * (stride + 1) + 1 + j.toNat := by bv_omega
          have hdj : ((dstBv + j) * 8#64).toNat / 8 = savedNBv.toNat * stride + j.toNat := by
            bv_omega
          sym =>
            fsteps
            · tactic => bv_omega
            · tactic =>
                rename_i m' fs' fs'Eq hfs' hm'
                have hfs'Eq : fs' = fsC.set (savedNBv.toNat * stride + j.toNat)
                    (bs.getD ((sp - 1) * (stride + 1) + 1 + j.toNat) 0#64) := by
                  rw [fs'Eq, hdj]; congr 1
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]; simp only [hbj]
                refine ⟨fs', by omega, by framecalc, by bv_omega, ?_, ?_⟩
                · intro idx hidx
                  have hle : (idx + 1) * stride ≤ savedNBv.toNat * stride :=
                    Nat.mul_le_mul_right stride (by omega)
                  rw [hfs'Eq, decodeFastFact_set_other _ nVars stride idx _ _ hstrEq
                    (Or.inr (by omega))]
                  exact hCPre idx hidx
                · intro k hk
                  have hk' : k < j.toNat + 1 := by bv_omega
                  rw [hfs'Eq]
                  by_cases heq : k = j.toNat
                  · rw [heq]; simp [List.getD_eq_getElem?_getD,
                      show savedNBv.toNat * stride + j.toNat < fsC.length by omega]
                  · simp [List.getD_eq_getElem?_getD,
                      show savedNBv.toNat * stride + k < fsC.length by omega,
                      List.getElem_set_ne (show savedNBv.toNat * stride + j.toNat ≠
                        savedNBv.toNat * stride + k by omega)]
                    simpa [List.getD_eq_getElem?_getD,
                      show savedNBv.toNat * stride + k < fsC.length by omega] using hCCopy k (by
                        omega)
        · intro hjNotCond
          have hjEq : j.toNat = stride := by
            have h1 : decide (j.toNat < strBv.toNat) = false := by
              simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hjNotCond
            have h2 := of_decide_eq_false h1; rw [hstrBv, ← hstrVal] at h2; omega
          sym =>
            fsteps
            · tactic =>
                rename_i mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
                have hmp3Eq : mp3 = (mp1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) := by
                  rw [mp3Eq, mp2Eq]
                refine hDone savedNBv mp3 fsC mm3 hsnLt (by omega) hfsCLen (by framecalc) hmp3Eq ?_
                intro ctx ⟨hwf0, hinv0⟩
                have hTopEq : (decodeFastBStack bs nVars stride maxDepth).getD
                    (sp - 1) ⟨0, ⟨99, 0, 0, []⟩⟩ = decodeFastFrame bs nVars stride (sp - 1) :=
                  decodeFastBStack_getD bs nVars stride maxDepth (sp - 1) (by omega)
                have hSavedN : (decodeFastFrame bs nVars stride (sp - 1)).savedN = savedNBv.toNat :=
                  by
                  unfold decodeFastFrame; dsimp only
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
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
                    have h0 := hCCopy 0 (by omega)
                    have h1 := hCCopy 1 (by omega)
                    have h2 := hCCopy 2 (by omega)
                    simp only [Nat.add_zero] at h0
                    rw [h0, h1, h2]; congr 1
                    apply List.map_congr_left; intro u hu
                    have huN : u < nVars := List.mem_range.mp hu
                    have hk := hCCopy (3 + u) (by omega)
                    exact congrArg BitVec.toInt (by
                      simpa [show 1 + (3 + u) = 4 + u by omega, Nat.add_assoc] using hk))
                simpa only [hTopEq, hSavedN] using hPop

/-- WP soundness of `lia_unsat_fast`. -/
public theorem lia_unsat_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaUnsatFastSpec xs m Q X → Func.wp Γ lia_unsat_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hBsBnd, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have hms0 : ms[0]'(by omega) = ms.getD 0 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms1 : ms[8 / 8]'(by omega) = ms.getD 1 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms3 : ms[24 / 8]'(by omega) = ms.getD 3 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms5 : ms[40 / 8]'(by omega) = ms.getD 5 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms6 : ms[48 / 8]'(by omega) = ms.getD 6 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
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
        have hoff1 : off0 + 1 ≤ cs.length := by
          have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
          rw [hms6, hcwords, h1, Nat.mod_eq_of_lt (show off0 + 1 < 2 ^ 64 by omega)] at hcOff
          omega
        have ho0 : off0 < cs.length := by omega
        let idBv := cs[off0]'ho0
        have hidLt : idBv.toNat < nFacts := by
          have hcr0 : (ms[6]'hm6Lt).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
            rw [hms6']; have h8 : 8 % 2 ^ 64 = 8 := by decide
            rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
          simp only [hcr0, hms1] at hc; dsimp only [idBv, nFacts]; omega
        clear hc
        have hc80 : ∀ h, cs[(ms[6]'hm6Lt * 8#64).toNat / 8]'h = idBv := fun _ => by
          have h1 : (ms[6]'hm6Lt * 8#64).toNat / 8 = off0 := by
            rw [hms6', BitVec.toNat_mul]
            have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
            rw [h8, Nat.mod_eq_of_lt (show off0 * 8 < 2 ^ 64 by omega)]; omega
          simp only [h1]; rfl
        have hbaseEq : (idBv * ms[40 / 8]'(by omega)).toNat = idBv.toNat * stride := by
          rw [BitVec.toNat_mul, hms5, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show idBv.toNat ≤ 65536 by omega) (show stride ≤ 65539 by omega))
            (by decide)
        have hbaseBnd : idBv.toNat * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc idBv.toNat * stride + stride = (idBv.toNat + 1) * stride := by
                rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hbaseLt : idBv.toNat * stride < 2 ^ 60 := by
          have : idBv.toNat * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
        simp only [hc80]
        clear hc80
        generalize hbaseV : idBv * ms[40 / 8]'(by omega) = baseBv at hbaseEq ⊢
        have hb0 : (baseBv * 8#64).toNat / 8 = idBv.toNat * stride := by bv_omega
        have hb1 : ((baseBv + 1#64) * 8#64).toNat / 8 = idBv.toNat * stride + 1 := by bv_omega
        have hb2 : ((baseBv + 2#64) * 8#64).toNat / 8 = idBv.toNat * stride + 2 := by bv_omega
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 ms fs m hmsLen rfl hm
          · tactic =>
              let kind := fs[idBv.toNat * stride]'(by omega)
              let div := fs[idBv.toNat * stride + 1]'(by omega)
              let cVal := fs[idBv.toNat * stride + 2]'(by omega)
              have hcNeMin : cVal ≠ 0x8000000000000000#64 := by
                have hb2r : (baseBv.toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                    idBv.toNat * stride + 2 := by bv_omega
                have h : fs[(baseBv.toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                    rw [hb2r]; omega) ≠ 0x8000000000000000#64 := by assumption
                simpa only [hb2r] using h
              have hkMatch : fs[(baseBv * 8#64).toNat / 8]'(by rw [hb0]; omega) = kind := by
                simp only [hb0]; rfl
              have hdMatch : fs[((baseBv + 1#64) * 8#64).toNat / 8]'(by rw [hb1]; omega) =
                  div := by simp only [hb1]; rfl
              have hcMatch : fs[((baseBv + 2#64) * 8#64).toNat / 8]'(by rw [hb2]; omega) =
                  cVal := by simp only [hb2]; rfl
              simp only [hkMatch, hdMatch, hcMatch]
              -- Loop 1: check all `n_vars` coefficients are `0`
              let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
                fun ⟨v, ()⟩ mV =>
                  mV = m ∧ v.toNat ≤ nVars ∧
                  ∀ u, u < v.toNat → fs.getD (idBv.toNat * stride + 3 + u) 0#64 = 0#64
              refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
                (fun Jv hJv => hJv (0#64, ()) m ⟨rfl, by bv_omega, fun _ hu => by bv_omega⟩) ?_
              rintro Jv ⟨v, ⟨⟩⟩ mV ⟨hmV, hvLe, hVZero⟩ hVRec
              subst hmV
              simp only [Blocks.get, id_eq]
              change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64
                  v (ms[0]'(by omega)) = true → _) ∧
                (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64
                  v (ms[0]'(by omega)) = false → _)
              constructor
              · intro hvCond
                have hvLt : v.toNat < nVars := by
                  have h1 : v.toNat < (ms[0]'(by omega)).toNat := by
                    simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvCond
                  rw [hms0] at h1; exact h1
                have hbv : ((baseBv + 3#64 + v) * 8#64).toNat / 8 =
                    idBv.toNat * stride + 3 + v.toNat := by bv_omega
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                  · tactic => bv_omega
                  · tactic =>
                      have h0 : fs[idBv.toNat * stride + 3 + v.toNat]'(by omega) = 0#64 := by
                        have hbvr : (baseBv.toNat + 3 + v.toNat) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                            idBv.toNat * stride + 3 + v.toNat := by bv_omega
                        exact (by simpa only [hbvr] using hc :
                          fs[idBv.toNat * stride + 3 + v.toNat]'(by omega) = (0 : BitVec 64))
                      refine ⟨rfl, by bv_omega, ?_⟩
                      intro u hu
                      have hu' : u < v.toNat + 1 := by bv_omega
                      by_cases heq : u = v.toNat
                      · rw [heq, List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by omega), Option.getD_some]; exact h0
                      · exact hVZero u (by omega)
              · intro hvNotCond
                have hvEq : v.toNat = nVars := by
                  have h1 : decide (v.toNat < (ms[0]'(by omega)).toNat) = false := by
                    simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvNotCond
                  have h2 := of_decide_eq_false h1; rw [hms0] at h2; omega
                have hCoeffsZero : ∀ u (hu : u < (decodeFastFact fs nVars stride
                  idBv.toNat).coeffs.length),
                    (decodeFastFact fs nVars stride idBv.toNat).coeffs[u]'hu = 0 := by
                  intro u hu
                  have huN : u < nVars := by simpa [decodeFastFact] using hu
                  simp only [decodeFastFact, List.getElem_map, List.getElem_range]
                  rw [hVZero u (by omega)]; rfl
                have hFactKind : (decodeFastFact fs nVars stride idBv.toNat).kind = kind.toNat := by
                  unfold decodeFastFact; dsimp only
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by omega) hbaseBnd)]; rfl
                have hFactDiv : (decodeFastFact fs nVars stride idBv.toNat).div =
                    Int.ofNat div.toNat := by
                  unfold decodeFastFact; dsimp only
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by omega) hbaseBnd)]; rfl
                have hFactConst : (decodeFastFact fs nVars stride idBv.toNat).const = cVal.toInt :=
                  by
                  unfold decodeFastFact; dsimp only
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by omega) hbaseBnd)]; rfl
                -- Join point after contradiction check
                refine wp_join_tup _ _ (fun _ mJ => mJ = mV ∧
                  ∀ ctx, ¬ (decodeFastFact fs nVars stride idBv.toNat).holds ctx) ?_ ?_
                · rintro ⟨⟩ mJ ⟨hmJ, hContra⟩
                  subst hmJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i m1 mp1 mp1Eq hmp1 hm1
                        have hsp0 : sp = 0 := by
                          have h : ms[24 / 8]'(by omega) = 0#64 := by assumption
                          rw [hms3] at h; dsimp only [sp]; rw [h]; rfl
                        refine hQ 2#64 mp1 fs m1 (Or.inr (Or.inr rfl)) (by omega) rfl (by framecalc)
                          (fun h => absurd h (by decide)) (fun _ ctx ⟨_, hinv0⟩ => ?_)
                        refine unsat_root_false ctx
                          (decodeFastFacts fs nVars stride maxFacts) nFacts
                          (decodeFastBStack bs nVars stride maxDepth) idBv.toNat hidLt
                          (by have hsp0' : (ms.getD 3 0#64).toNat = 0 :=
                            hsp0; rw [hsp0'] at hinv0; exact hinv0) ?_
                        rw [decodeFastFacts_getD _ _ _ _ idBv.toNat (by omega)]
                        exact hContra ctx
                    · tactic =>
                        rename_i m1 mp1 mp1Eq hmp1 hm1
                        have hspPos : 0 < sp := by
                          have h : ms[24 / 8]'(by omega) ≠ 0#64 := by assumption
                          rw [hms3] at h; dsimp only [sp]; bv_omega
                        have hmp1Eq : mp1 = ms.set 6 (ms.getD 6 0#64 + 1#64) := by
                          rw [mp1Eq, hms6]
                        refine lia_unsat_fast_pop
                          (R := array64 cert cs ⋆ R) (ms := ms) (mp1 := mp1) (m1 := m1)
                          (spBv := ms[24 / 8]'(by omega)) (strBv := ms[40 / 8]'(by omega))
                          hmsLen (by omega) hnvLe hmfLe hmdLe hstrEq hspPos hspLe hidLt hnfLe
                          hms3 rfl hms5 rfl hfsLen hbsLen hBsBnd hContra ?_ ?_
                        · framecalc
                        intro savedNBv mp3 fsC m3 hsnLt hmp3Len hfsCLen hm3 hmp3Eq hPopSem
                        have hmp3Eq' : mp3 = ((ms.set 6 (ms.getD 6 0#64 + 1#64)).set
                            1 (savedNBv + 1#64)).set 3 (ms.getD 3 0#64 - 1#64) := by
                          rw [hmp3Eq, hmp1Eq, hms3]
                        refine hQ 1#64 mp3 fsC m3 (Or.inr (Or.inl rfl)) hmp3Len hfsCLen
                          (by framecalc) (fun _ => ?_) (fun h => absurd h (by decide))
                        have hCfg : FastMetaSameCfg ms mp3 := by
                          rw [hmp3Eq']
                          refine ⟨by simp [hmsLen], ?_, ?_, ?_, ?_⟩ <;>
                            simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                        have hmp1 : (mp3.getD 1 0#64).toNat = savedNBv.toNat + 1 := by
                          rw [hmp3Eq']; simp [List.getD_eq_getElem?_getD, hmsLen,
                            List.getElem_set_ne]
                          omega
                        have hmp3s : (mp3.getD 3 0#64).toNat = sp - 1 := by
                          rw [hmp3Eq']; simp [List.getD_eq_getElem?_getD, hmsLen]
                          have h3 : ms[3]'(by omega) = ms.getD 3 0#64 := hms3; rw [h3]; bv_omega
                        have hmp6 : (mp3.getD 6 0#64).toNat = off0 + 1 := by
                          rw [hmp3Eq']; simp [List.getD_eq_getElem?_getD, hmsLen,
                            List.getElem_set_ne]
                          rw [hms6', Nat.mod_eq_of_lt (show off0 + 1 < 2 ^ 64 by omega)]
                        refine ⟨hCfg, by omega, by omega, by omega, by omega, ?_⟩
                        intro ctx hInv
                        unfold FastSemInv at hInv ⊢; dsimp only at hInv ⊢
                        rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s]
                        exact hPopSem ctx hInv
                · intro Jend hJend
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                    · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                    · tactic =>
                        have hk0 : kind = 0#64 := by assumption
                        have hcNe0 : cVal ≠ 0#64 := by assumption
                        have hmsb0 : cVal >>> 63#64 = 0#64 := by assumption
                        refine hJend () mV ⟨rfl, fun ctx => unsat_fact_false ctx _ hCoeffsZero ?_⟩
                        left; refine ⟨by rw [hFactKind, hk0]; rfl, ?_⟩
                        rw [hFactConst]; exact bv64_toInt_pos_of_ne_zero_msb0 cVal hcNe0 hmsb0
                    · tactic =>
                        refine wp_join_tup _ _ (fun _ mJ => mJ = mV ∧
                          ∀ ctx, ¬ (decodeFastFact fs nVars stride idBv.toNat).holds ctx)
                          (fun _ mJ h => hJend () mJ h) ?_
                        intro Jend1 hJend1
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                          · tactic =>
                              have hk1 : kind = 1#64 := by assumption
                              have hcNe0 : cVal ≠ 0#64 := by assumption
                              refine hJend1 () mV ⟨rfl, fun ctx =>
                                unsat_fact_false ctx _ hCoeffsZero ?_⟩
                              right; left; refine ⟨by rw [hFactKind, hk1]; rfl, ?_⟩
                              rw [hFactConst]; exact bv64_toInt_ne_zero_of_ne cVal hcNeMin hcNe0
                          · tactic => exact hFail0 ms fs mV hmsLen rfl hm
                          · tactic =>
                              have hk2 : kind = 2#64 := by assumption
                              have hdNe0 : div ≠ 0#64 := by assumption
                              have hdPos : 0 < div.toNat := by bv_omega
                              refine wp_join_tup _ _ (fun ⟨cm, ()⟩ m1 => m1 = mV ∧
                                cm = if (cVal >>> 63#64) ≠ 0#64 then 0#64 - cVal else cVal) ?_ ?_
                              · rintro ⟨cm, ⟨⟩⟩ m1 ⟨hm1', hcm⟩
                                subst hm1'
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hFail0 ms fs m1 hmsLen rfl hm
                                  · tactic =>
                                      have hremNe : cm % div ≠ 0#64 := by assumption
                                      refine hJend1 () m1 ⟨rfl, fun ctx =>
                                        unsat_fact_false ctx _ hCoeffsZero ?_⟩
                                      right; right
                                      refine ⟨by rw [hFactKind, hk2]; rfl,
                                        by rw [hFactDiv]; exact Int.ofNat_lt.mpr hdPos, ?_⟩
                                      rw [hFactDiv, hFactConst]; rw [hcm] at hremNe
                                      exact bv64_not_dvd_of_umod_ne cVal div hcNeMin hdPos hremNe
                              · intro Jcm hJcm
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hne : cVal >>> 63#64 ≠ 0#64 := by assumption
                                      exact hJcm (0#64 - cVal, ()) mV
                                        ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
                                  · tactic =>
                                      have heq : cVal >>> 63#64 = 0#64 := by assumption
                                      exact hJcm (cVal, ()) mV
                                        ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩
                          · tactic => exact hFail0 ms fs mV hmsLen rfl hm

end LeanQbe.T.Examples.GrindCheckers.Cutsat
