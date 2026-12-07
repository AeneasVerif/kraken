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
# Mode 0 WP Proof: `lia_dvdtight_fast` (`GrindCheckers.Cutsat.ProofsFastTight`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`/`i128`) divisibility tightening (`OP_DVD_TIGHT`: `dvd_le_tight_mod`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers for `acc[0..3]` + `acc[4]` and `dvdTight` Arithmetic -/

private theorem acc0_zero_val (as : List (BitVec 64)) (hlen : 4 ≤ as.length) :
    acc128Val (((((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64).take 4) 0 = 0 := by
  unfold acc128Val acc128Pos acc128Neg
  have htake : ((((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64).take 4 =
      [0#64, 0#64, 0#64, 0#64] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk4 : k < 4 := by simpa using hk2
      rw [List.getElem_take]
      match k with
      | 0 => simp [List.getElem_set_ne, List.getElem_set_self]
      | 1 => simp [List.getElem_set_ne, List.getElem_set_self]
      | 2 => simp [List.getElem_set_ne, List.getElem_set_self]
      | 3 => simp [List.getElem_set_self]
  rw [htake]; rfl

private theorem array64_split_4_1 (acc : BitVec 64) (as : List (BitVec 64))
    (hlen : 5 ≤ as.length) :
    array64 acc as =
      (array64 acc (as.take 4) ⋆ cell64 (acc + 32#64) (as[4]'(by omega)) ⋆
        array64 (acc + 40#64) (as.drop 5)) := by
  rw [array64_split_at acc as 4 (by omega)]
  have hd : 1 ≤ (as.drop 4).length := by simp; omega
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * 4)) (as.drop 4) 1 hd]
  have h1 : (as.drop 4).take 1 = [as[4]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  have h2 : (as.drop 4).drop 1 = as.drop 5 := by rw [List.drop_drop]
  have ha1 : acc + BitVec.ofNat 64 (8 * 4) = acc + 32#64 := rfl
  have ha2 : acc + 32#64 + BitVec.ofNat 64 (8 * 1) = acc + 40#64 := by bv_omega
  rw [ha1, h1, h2, ha2]
  simp only [array64, Std.ExtHashMap.sep_emp, sep_assoc]

private theorem array64_join_4_1 (acc : BitVec 64) (slot : List (BitVec 64))
    (v4 : BitVec 64) (rest : List (BitVec 64)) (hsl : slot.length = 4) :
    (array64 acc slot ⋆ cell64 (acc + 32#64) v4 ⋆ array64 (acc + 40#64) rest) =
      array64 acc (slot ++ v4 :: rest) := by
  have h1 : array64 acc (slot ++ v4 :: rest) =
      (array64 acc slot ⋆ array64 (acc + BitVec.ofNat 64 (8 * 4)) (v4 :: rest)) := by
    rw [array64_append, hsl]
  have ha1 : acc + BitVec.ofNat 64 (8 * 4) = acc + 32#64 := rfl
  have ha2 : acc + 32#64 + (8 : BitVec 64) = acc + 40#64 := by bv_omega
  rw [h1, ha1]
  simp only [array64, sep_assoc]
  rw [ha2]

private theorem dvd_of_emod_zero {a g : Int} (h : a.emod g = 0) : g ∣ a := by
  refine ⟨a / g, ?_⟩
  have hdm := Int.mul_ediv_add_emod a g
  have hmod : a % g = 0 := h
  omega

private theorem bv64_dvd_of_umod_zero (d g : BitVec 64) (h : d % g = 0#64) :
    Int.ofNat g.toNat ∣ Int.ofNat d.toNat := by
  have h0 : d.toNat % g.toNat = 0 := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_umod] using this
  exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)

private theorem bv64_delta_toInt (r g : BitVec 64)
    (hgLt : g.toNat < 2 ^ 63) (hrLt : r.toNat < g.toNat) :
    (if r = 0#64 then 0#64 else g - r).toInt =
      if r.toInt = 0 then 0 else Int.ofNat g.toNat - r.toInt := by
  have hrLt63 : r.toNat < 2 ^ 63 := Nat.lt_trans hrLt hgLt
  have hrInt : r.toInt = Int.ofNat r.toNat := bv64_toInt_of_lt_pow63 r hrLt63
  by_cases hr0 : r = 0#64
  · subst hr0; rfl
  · have hrNPos : 0 < r.toNat := by bv_omega
    have hrIntNe : r.toInt ≠ 0 := by
      rw [hrInt]; intro h0; have h0n : r.toNat = 0 := Int.ofNat.inj h0; omega
    simp only [hr0, hrIntNe, ↓reduceIte]
    have hsubNat : (g - r).toNat = g.toNat - r.toNat := by bv_omega
    have hsubLt : (g - r).toNat < 2 ^ 63 := by omega
    rw [bv64_toInt_of_lt_pow63 (g - r) hsubLt, hsubNat, hrInt]
    exact Int.ofNat_sub (Nat.le_of_lt hrLt)

private theorem bv64_mul8_div8_lt (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    (x * 8#64).toNat / 8 = x.toNat := by bv_omega

private theorem bv64_add_mul8_div8_lt (x : BitVec 64) (k : Nat)
    (hx : x.toNat < 2 ^ 60) (hk : k < 2 ^ 58) :
    ((x + BitVec.ofNat 64 k) * 8#64).toNat / 8 = x.toNat + k := by
  have hkBv : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, BitVec.toNat_add, hkBv]
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_raw_mul8_div8 (x k : Nat) (hx : x < 2 ^ 60) (hk : k < 2 ^ 58) :
    (x + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = x + k := by
  have h8 : 8 % 2 ^ 64 = 8 := by decide
  rw [h8, Nat.mod_eq_of_lt (show x + k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (x + k) * 8 < 2 ^ 64 by omega)]
  omega

private theorem bv64_raw_mul8_div8_0 (x : Nat) (hx : x < 2 ^ 60) :
    x * (8 % 2 ^ 64) % 2 ^ 64 / 8 = x := by
  have h8 : 8 % 2 ^ 64 = 8 := by decide
  rw [h8, Nat.mod_eq_of_lt (show x * 8 < 2 ^ 64 by omega)]
  omega

/-! ## 2. Coefficient-Divisibility Loop Helper (`lia_dvdtight_fast_v_loop`) -/

private theorem lia_dvdtight_fast_v_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {facts acc : BitVec 64} {fs as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {nVars stride idDvd idLe : Nat}
    {nVarsBv bDvdBv bLeBv tVal gVal : BitVec 64}
    {exitExpr : Expr Val Cont [i64]}
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (has5 : 5 ≤ as.length)
    (hbdEq : bDvdBv.toNat = idDvd * stride) (hblEq : bLeBv.toNat = idLe * stride)
    (hbdBnd : idDvd * stride + stride ≤ fs.length)
    (hblBnd : idLe * stride + stride ≤ fs.length)
    (hbdLt : idDvd * stride < 2 ^ 60) (hblLt : idLe * stride < 2 ^ 60)
    (htNeMin : tVal ≠ 0x8000000000000000#64)
    (hm : (array64 facts fs ⋆ array64 acc as ⋆ R) m)
    (hFail : ∀ as' m', as'.length = as.length →
      (array64 facts fs ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ asV mV, asV.length = as.length →
      (array64 facts fs ⋆ array64 acc asV ⋆ R) mV →
      (∀ u, u < nVars →
        Int.ofNat gVal.toNat ∣
          ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
            tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt)) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jv =>
          Blocks.cons
            (fun pv =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pv.fst, Arg.var nVarsBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 0, Arg.imm 8, ()) } fun a0a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var a0a.fst, ()) } fun a0 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var a0.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 1, Arg.imm 8, ()) } fun a1a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var a1a.fst, ()) } fun a1 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var a1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 2, Arg.imm 8, ()) } fun a2a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var a2a.fst, ()) } fun a2 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var a2.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 3, Arg.imm 8, ()) } fun a3a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var a3a.fst, ()) } fun a3 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var a3.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bLeBv, Arg.imm 3, ()) } fun fl1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var fl1.fst, Arg.var pv.fst, ()) } fun fl2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var fl2.fst, Arg.imm 8, ()) } fun fl3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var fl3.fst, ()) } fun fl4 =>
                Expr.load i64 (Arg.var fl4.fst) fun ldL =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
                  (Arg.var acc, Arg.imm 1, Arg.var ldL, ()) fun ok1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bDvdBv, Arg.imm 3, ()) } fun fd1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var fd1.fst, Arg.var pv.fst, ()) } fun fd2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var fd2.fst, Arg.imm 8, ()) } fun fd3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var fd3.fst, ()) } fun fd4 =>
                Expr.load i64 (Arg.var fd4.fst) fun ldD =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
                  (Arg.var acc, Arg.var (0#64 - tVal), Arg.var ldD, ()) fun ok2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                  (Arg.var ok1.fst, Arg.imm 0, ()) } fun o1z =>
                Expr.jnz (Arg.var o1z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                  (Arg.var ok2.fst, Arg.imm 0, ()) } fun o2z =>
                Expr.jnz (Arg.var o2z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 4, Arg.imm 8, ()) } fun a4a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var a4a.fst, ()) } fun a4 =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
                  (Arg.var acc, Arg.var gVal, Arg.var a4.fst, ()) fun ok3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                  (Arg.var ok3.fst, Arg.imm 0, ()) } fun o3z =>
                Expr.jnz (Arg.var o3z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 4, Arg.imm 8, ()) } fun r4a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var acc, Arg.var r4a.fst, ()) } fun r4 =>
                Expr.load i64 (Arg.var r4.fst) fun ldR =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                  (Arg.var ldR, Arg.imm 0, ()) } fun rnz =>
                Expr.jnz (Arg.var rnz.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pv.fst, Arg.imm 1, ()) } fun pv1 =>
                Expr.jump Jv.fst (Arg.var pv1.fst, ()))))))))))
                exitExpr)
            Blocks.nil)
        fun Jv => Expr.jump Jv.fst (Arg.imm 0, ())) m := by
  have hnegT : (0#64 - tVal).toInt = -tVal.toInt := bv64_neg_toInt tVal htNeMin
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v, ()⟩ mV =>
      ∃ asV : List (BitVec 64),
        asV.length = as.length ∧
        (array64 facts fs ⋆ array64 acc asV ⋆ R) mV ∧
        v.toNat ≤ nVars ∧
        ∀ u, u < v.toNat →
          Int.ofNat gVal.toNat ∣
            ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
              tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt)
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m ⟨as, rfl, hm, by bv_omega, fun _ hu => by bv_omega⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨asV, hasVLen, hmV, hvLe, hVDvd⟩ hVRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = false → _)
  constructor
  · intro hvCond
    have hvLt : v.toNat < nVars := by
      have h1 : v.toNat < nVarsBv.toNat := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvCond
      omega
    have hlv : ((bLeBv + 3#64 + v) * 8#64).toNat / 8 = idLe * stride + 3 + v.toNat := by bv_omega
    have hdv : ((bDvdBv + 3#64 + v) * 8#64).toNat / 8 = idDvd * stride + 3 + v.toNat := by bv_omega
    sym =>
      fsteps
      · tactic =>
          rename_i m1 a1 a1Eq ha1 hm1 m2 a2 a2Eq ha2 hm2 m3 a3 a3Eq ha3 hm3 m4 a4 a4Eq ha4 hm4
          have ha4Eq : a4 = (((asV.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64 := by
            rw [a4Eq, a3Eq, a2Eq, a1Eq]
          have ha4Len : a4.length = as.length := by omega
          have hm4' : (array64 acc (a4.take 4) ⋆
              (array64 (acc + BitVec.ofNat 64 (8 * 4)) (a4.drop 4) ⋆
                array64 facts fs ⋆ R)) m4 := by
            have h1 : (array64 acc a4 ⋆ (array64 facts fs ⋆ R)) m4 := by framecalc
            rw [array64_split_at acc a4 4 (by omega)] at h1
            clear hm4; framecalc
          apply wp_call_of_spec; apply hMulAdd
          dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
          refine ⟨a4.take 4, _, by simp; omega, hm4', ?_⟩
          intro ok1 sl1 m5 hok1 hsl1 hm5 hval1
          have hzero : acc128Val (a4.take 4) 0 = 0 := by
            rw [ha4Eq]; exact acc0_zero_val asV (by omega)
          sym =>
            fsteps
            · tactic =>
                apply wp_call_of_spec; apply hMulAdd
                dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
                refine ⟨sl1, _, hsl1, hm5, ?_⟩
                intro ok2 sl2 m6 hok2 hsl2 hm6 hval2
                let as6 := sl2 ++ a4.drop 4
                have has6Len : as6.length = as.length := by simp [as6, hsl2]; omega
                have hm6Re : (array64 facts fs ⋆ array64 acc as6 ⋆ R) m6 := by
                  have h1 : (array64 acc as6 ⋆ (array64 facts fs ⋆ R)) m6 := by
                    dsimp only [as6]; rw [array64_append, hsl2]; framecalc
                  clear hm6; framecalc
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail as6 m6 has6Len hm6Re
                  · tactic => exact hFail as6 m6 has6Len hm6Re
                  · tactic =>
                      have hok1E : ok1 = 1#64 := by
                        have hne : ok1 ≠ 0#64 := by assumption
                        rcases hok1 with rfl | rfl
                        · exact absurd rfl hne
                        · rfl
                      have hok2E : ok2 = 1#64 := by
                        have hne : ok2 ≠ 0#64 := by assumption
                        rcases hok2 with rfl | rfl
                        · exact absurd rfl hne
                        · rfl
                      have hsum : acc128Val sl2 0 =
                          (fs.getD (idLe * stride + 3 + v.toNat) 0#64).toInt -
                            tVal.toInt * (fs.getD (idDvd * stride + 3 + v.toNat) 0#64).toInt := by
                        have h1 := hval1 hok1E
                        have h2 := hval2 hok2E
                        rw [hzero] at h1
                        rw [h2, h1, hnegT]
                        have h1i : (1 : BitVec 64).toInt = 1 := rfl
                        rw [h1i, Int.zero_add, Int.one_mul, Int.neg_mul]
                        have hgl : fs[((bLeBv + 3#64 + v) * 8#64).toNat / 8]'(by rw [hlv]; omega) =
                            fs.getD (idLe * stride + 3 + v.toNat) 0#64 := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            Option.getD_some]; simp only [hlv]
                        have hgd' : fs[((bDvdBv + 3#64 + v) * 8#64).toNat / 8]'(by
                          rw [hdv]; omega) =
                            fs.getD (idDvd * stride + 3 + v.toNat) 0#64 := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            Option.getD_some]; simp only [hdv]
                        rw [hgl, hgd']; omega
                      have hm6Split : (array64 acc (as6.take 4) ⋆
                          cell64 (acc + 32#64) (as6[4]'(by omega)) ⋆
                          (array64 (acc + 40#64) (as6.drop 5) ⋆ array64 facts fs ⋆ R)) m6 := by
                        have h1 : (array64 acc as6 ⋆ (array64 facts fs ⋆ R)) m6 := by framecalc
                        rw [array64_split_4_1 acc as6 (by omega)] at h1
                        clear hm6Re; framecalc
                      have ht4 : as6.take 4 = sl2 := by simp [as6, hsl2]
                      rw [ht4] at hm6Split
                      apply wp_call_of_spec; apply hFinMod
                      dsimp only [liaAcc128FinishModSpec, vals, Tup.map, Arg.val]
                      refine ⟨sl2, as6[4]'(by omega), _, hsl2,
                        by simpa only [show (4 : BitVec 64) * (8 : BitVec 64) = 32#64 from rfl]
                             using hm6Split, ?_⟩
                      intro ok3 rVal m7 hok3 hm7 hmod
                      let as7 := sl2 ++ rVal :: as6.drop 5
                      have has7Len : as7.length = as.length := by simp [as7, hsl2]; omega
                      have mkHm7Re : (array64 facts fs ⋆ array64 acc as7 ⋆ R) m7 := by
                        have h1 : ((array64 acc sl2 ⋆ cell64 (acc + 32#64) rVal ⋆
                            array64 (acc + 40#64) (as6.drop 5)) ⋆ (array64 facts fs ⋆ R)) m7 := by
                          have h32 : (4 : BitVec 64) * (8 : BitVec 64) = 32#64 := rfl
                          rw [h32] at hm7; framecalc
                        rw [array64_join_4_1 acc sl2 rVal (as6.drop 5) hsl2] at h1
                        clear hm7; framecalc
                      clear hm7
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hFail as7 m7 has7Len mkHm7Re
                        · tactic => exact hFail as7 m7 has7Len mkHm7Re
                        · tactic => bv_omega
                        · tactic =>
                            have hok3E : ok3 = 1#64 := by
                              have hne : ok3 ≠ 0#64 := by assumption
                              rcases hok3 with rfl | rfl
                              · exact absurd rfl hne
                              · rfl
                            have hr0 : rVal = 0#64 := by
                              have h : as7[4]'(by rw [has7Len]; omega) = 0#64 := by assumption
                              have hget : as7[4]'(by rw [has7Len]; omega) = rVal := by
                                simp [as7, List.getElem_append_right (Nat.le_of_eq hsl2), hsl2]
                              rw [← hget]; exact h
                            have ⟨_, _, hmodEq, _⟩ := hmod hok3E
                            rw [hr0, hsum] at hmodEq
                            have hdvdV : Int.ofNat gVal.toNat ∣
                                ((fs.getD (idLe * stride + 3 + v.toNat) 0#64).toInt -
                                  tVal.toInt * (fs.getD (idDvd * stride + 3 +
                                    v.toNat) 0#64).toInt) :=
                              dvd_of_emod_zero hmodEq.symm
                            refine ⟨as7, has7Len, mkHm7Re, by bv_omega, ?_⟩
                            intro u hu
                            have hu' : u < v.toNat + 1 := by bv_omega
                            by_cases heq : u = v.toNat
                            · rw [heq]; exact hdvdV
                            · exact hVDvd u (by omega)
  · intro hvNotCond
    have hvEq : v.toNat = nVars := by
      have h1 : decide (v.toNat < nVarsBv.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvNotCond
      have h2 := of_decide_eq_false h1; omega
    exact hExit asV mV hasVLen hmV (fun u hu => hVDvd u (by omega))

/-! ## 3. Copy-Loop + Constant-Tightening Tail (`lia_dvdtight_fast_const_tail`) -/

private theorem lia_dvdtight_fast_copy_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts : BitVec 64} {ms fs0 ff2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {nVars nFacts maxFacts stride idLe : Nat}
    {nVarsBv nfBv bLeBv dstBv offNext newC : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3)
    (hnfLt : nFacts < maxFacts) (hidLeLt : idLe < nFacts)
    (hfsLen : ff2.length = fs0.length) (hfs0Len : fs0.length = maxFacts * stride)
    (hnfBv : nfBv = ms.getD 1 0#64)
    (hblEq : bLeBv.toNat = idLe * stride) (hdstEq : dstBv.toNat = nFacts * stride)
    (hPre : ∀ idx, idx < nFacts →
      decodeFastFact ff2 nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hk0 : ff2.getD (nFacts * stride) 0#64 = 0#64)
    (hd0 : ff2.getD (nFacts * stride + 1) 0#64 = 0#64)
    (hc0 : ff2.getD (nFacts * stride + 2) 0#64 = newC)
    (hm : (array64 mPtr ms ⋆ array64 facts ff2 ⋆ R) m)
    (hDone : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs0.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) →
      fs'.getD (nFacts * stride) 0#64 = 0#64 →
      fs'.getD (nFacts * stride + 1) 0#64 = 0#64 →
      fs'.getD (nFacts * stride + 2) 0#64 = newC →
      (∀ u, u < nVars → fs'.getD (nFacts * stride + 3 + u) 0#64 =
        fs0.getD (idLe * stride + 3 + u) 0#64) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun J2 =>
          Blocks.cons
            (fun pv2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pv2.fst, Arg.var nVarsBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dstBv, Arg.imm 3, ()) } fun pd1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pd1.fst, Arg.var pv2.fst, ()) } fun pd2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var pd2.fst, Arg.imm 8, ()) } fun pd3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var pd3.fst, ()) } fun pd4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bLeBv, Arg.imm 3, ()) } fun ps1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var ps1.fst, Arg.var pv2.fst, ()) } fun ps2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var ps2.fst, Arg.imm 8, ()) } fun ps3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var ps3.fst, ()) } fun ps4 =>
                Expr.load i64 (Arg.var ps4.fst) fun ldV =>
                Expr.store (t := i64) (Arg.var ldV) (Arg.var pd4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pv2.fst, Arg.imm 1, ()) } fun pvN =>
                Expr.jump J2.fst (Arg.var pvN.fst, ())))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 1, Arg.imm 8, ()) } fun pm1a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var pm1a.fst, ()) } fun pm1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var nfBv, Arg.imm 1, ()) } fun pnf1 =>
                Expr.store (t := i64) (Arg.var pnf1.fst) (Arg.var pm1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 6, Arg.imm 8, ()) } fun pm6a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var pm6a.fst, ()) } fun pm6 =>
                Expr.store (t := i64) (Arg.var offNext) (Arg.var pm6.fst)
                (Expr.ret (Arg.imm (t := i64) 1, ())))))
            Blocks.nil)
        fun J2 => Expr.jump J2.fst (Arg.imm 0, ())) m := by
  have hdstBnd : nFacts * stride + stride ≤ fs0.length := by
    rw [hfs0Len]
    calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hblBnd : idLe * stride + stride ≤ fs0.length := by
    rw [hfs0Len]
    calc idLe * stride + stride = (idLe + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hdstLt : nFacts * stride < 2 ^ 60 := by
    have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hblLt : idLe * stride < 2 ^ 60 := by
    have : idLe * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v2, ()⟩ m2 =>
      ∃ fs2 : List (BitVec 64),
        fs2.length = fs0.length ∧
        (array64 mPtr ms ⋆ array64 facts fs2 ⋆ R) m2 ∧
        v2.toNat ≤ nVars ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fs2 nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
        fs2.getD (nFacts * stride) 0#64 = 0#64 ∧
        fs2.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
        fs2.getD (nFacts * stride + 2) 0#64 = newC ∧
        ∀ u, u < v2.toNat →
          fs2.getD (nFacts * stride + 3 + u) 0#64 = fs0.getD (idLe * stride + 3 + u) 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2
    (fun J2 hJ2 => hJ2 (0#64, ()) m
      ⟨ff2, hfsLen, hm, by bv_omega, hPre, hk0, hd0, hc0, fun _ hu => by bv_omega⟩) ?_
  rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨fs2, hfs2Len, hm2, hv2Le, h2Pre, h2k, h2d, h2c, h2cp⟩ h2Rec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v2 nVarsBv = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v2 nVarsBv = false → _)
  constructor
  · intro hv2Cond
    have hv2Lt : v2.toNat < nVars := by
      have h1 : v2.toNat < nVarsBv.toNat := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hv2Cond
      omega
    have hbl2 : ((bLeBv + 3#64 + v2) * 8#64).toNat / 8 = idLe * stride + 3 + v2.toNat := by
      bv_omega
    have hdt2 : ((dstBv + 3#64 + v2) * 8#64).toNat / 8 = nFacts * stride + 3 + v2.toNat := by
      bv_omega
    sym =>
      fsteps
      · tactic => bv_omega
      · tactic =>
          rename_i m' fs' fs'Eq hfs' hm'
          have hsrcEq : fs2[idLe * stride + 3 + v2.toNat]'(by omega) =
              fs0.getD (idLe * stride + 3 + v2.toNat) 0#64 := by
            have hfact := h2Pre idLe hidLeLt
            have hget := congrArg (fun f => f.coeffs[v2.toNat]?) hfact
            have hint : (fs2.getD (idLe * stride + 3 + v2.toNat) 0#64).toInt =
                (fs0.getD (idLe * stride + 3 + v2.toNat) 0#64).toInt := by
              simpa [decodeFastFact, hv2Lt] using hget
            have hbv := BitVec.eq_of_toInt_eq hint
            rw [← hbv, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hfs'Eq : fs' = fs2.set (nFacts * stride + 3 + v2.toNat)
              (fs0.getD (idLe * stride + 3 + v2.toNat) 0#64) := by
            rw [fs'Eq, hdt2]; congr 1; simp only [hbl2]; exact hsrcEq
          refine ⟨fs', by omega, by framecalc, by bv_omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            have hle : (idx + 1) * stride ≤ nFacts * stride :=
              Nat.mul_le_mul_right stride (by omega)
            rw [hfs'Eq, decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
            exact h2Pre idx hidx
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride < fs2.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + v2.toNat ≠ nFacts * stride by omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride < fs2.length by omega] using h2k
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride + 1 < fs2.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + v2.toNat ≠ nFacts * stride + 1 by
                omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fs2.length by
              omega] using h2d
          · rw [hfs'Eq]; simp [List.getD_eq_getElem?_getD,
              show nFacts * stride + 2 < fs2.length by omega,
              List.getElem_set_ne (show nFacts * stride + 3 + v2.toNat ≠ nFacts * stride + 2 by
                omega)]
            simpa [List.getD_eq_getElem?_getD, show nFacts * stride + 2 < fs2.length by
              omega] using h2c
          · intro u hu
            have hu' : u < v2.toNat + 1 := by bv_omega
            rw [hfs'Eq]
            by_cases heq : u = v2.toNat
            · rw [heq]; simp [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + v2.toNat < fs2.length by omega]
            · simp [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + u < fs2.length by omega,
                List.getElem_set_ne (show nFacts * stride + 3 + v2.toNat ≠
                  nFacts * stride + 3 + u by omega)]
              simpa [List.getD_eq_getElem?_getD,
                show nFacts * stride + 3 + u < fs2.length by omega] using h2cp u (by omega)
  · intro hv2NotCond
    have hv2Eq : v2.toNat = nVars := by
      have h1 : decide (v2.toNat < nVarsBv.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hv2NotCond
      have h2 := of_decide_eq_false h1; omega
    sym =>
      fsteps
      · tactic =>
          rename_i mm1 mp1 mp1Eq hmp1 hmm1 mm2 mp2 mp2Eq hmp2 hmm2
          have hmp2Eq : mp2 = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext := by
            rw [mp2Eq, mp1Eq, hnfBv]
          exact hDone mp2 fs2 mm2 (by omega) hfs2Len (by framecalc) hmp2Eq h2Pre
            h2k h2d h2c (fun u hu => h2cp u (by omega))

private theorem lia_dvdtight_fast_fin_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    {mPtr facts acc : BitVec 64} {ms fs as7 : List (BitVec 64)} {R : Mem 64 → Prop} {m7 : Mem 64}
    {nVars nFacts maxFacts stride idDvd idLe : Nat}
    {nVarsBv nfBv strBv bLeBv tVal gVal rVal dlt offNext : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3) (hstrBv : strBv.toNat = stride)
    (hnfLt : nFacts < maxFacts) (hidDvdLt : idDvd < nFacts) (hidLeLt : idLe < nFacts)
    (hfsLen : fs.length = maxFacts * stride) (has5 : 5 ≤ as7.length)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hblEq : bLeBv.toNat = idLe * stride)
    (hgPos : 0 < gVal.toNat) (hgLt63 : gVal.toNat < 2 ^ 63) (hrLtG : rVal.toNat < gVal.toNat)
    (hdlt : dlt = if rVal = 0#64 then 0#64 else gVal - rVal)
    (hrModEq : rVal.toInt = ((fs.getD (idLe * stride + 2) 0#64).toInt -
      tVal.toInt * (fs.getD (idDvd * stride + 2) 0#64).toInt).emod (Int.ofNat gVal.toNat))
    (hDvdKind : fs.getD (idDvd * stride) 0#64 = 2#64)
    (hLeKind : fs.getD (idLe * stride) 0#64 = 0#64)
    (hgd : Int.ofNat gVal.toNat ∣ Int.ofNat (fs.getD (idDvd * stride + 1) 0#64).toNat)
    (hVDvd : ∀ u, u < nVars →
      Int.ofNat gVal.toNat ∣
        ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
          tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt))
    (hm7 : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as7 ⋆ R) m7)
    (hFail : ∀ fs' as' m', fs'.length = fs.length → as'.length = as7.length →
      (array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' as' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length → as'.length = as7.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx) →
      (∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun b0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var b0a.fst, ()) } fun b0 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var b0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 1, Arg.imm 8, ()) } fun b1a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var b1a.fst, ()) } fun b1 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var b1.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 2, Arg.imm 8, ()) } fun b2a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var b2a.fst, ()) } fun b2 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var b2.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 3, Arg.imm 8, ()) } fun b3a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var b3a.fst, ()) } fun b3 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var b3.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bLeBv, Arg.imm 2, ()) } fun cl1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var cl1.fst, Arg.imm 8, ()) } fun cl2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var cl2.fst, ()) } fun cl3 =>
      Expr.load i64 (Arg.var cl3.fst) fun ldCL2 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
        (Arg.var acc, Arg.imm 1, Arg.var ldCL2, ()) fun oks1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
        (Arg.var acc, Arg.imm 1, Arg.var dlt, ()) fun oks2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var oks1.fst, Arg.imm 0, ()) } fun s1z =>
      Expr.jnz (Arg.var s1z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var oks2.fst, Arg.imm 0, ()) } fun s2z =>
      Expr.jnz (Arg.var s2z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var nfBv, Arg.var strBv, ()) } fun dst =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var dst.fst, Arg.imm 8, ()) } fun dp1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var dp1.fst, ()) } fun dp2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 2, Arg.imm 8, ()) } fun dp3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var dp2.fst, Arg.var dp3.fst, ()) } fun dp4 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
        (Arg.var acc, Arg.var dp4.fst, ()) fun oks3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var oks3.fst, Arg.imm 0, ()) } fun s3z =>
      Expr.jnz (Arg.var s3z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var dst.fst, Arg.imm 8, ()) } fun f0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var f0a.fst, ()) } fun f0 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var f0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var dst.fst, Arg.imm 1, ()) } fun f1a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var f1a.fst, Arg.imm 8, ()) } fun f1b =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var f1b.fst, ()) } fun f1 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var f1.fst)
      (Expr.group (sig := [[i64]])
        (fun J2 =>
          Blocks.cons
            (fun pv2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var pv2.fst, Arg.var nVarsBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var dst.fst, Arg.imm 3, ()) } fun pd1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pd1.fst, Arg.var pv2.fst, ()) } fun pd2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var pd2.fst, Arg.imm 8, ()) } fun pd3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var pd3.fst, ()) } fun pd4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var bLeBv, Arg.imm 3, ()) } fun ps1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var ps1.fst, Arg.var pv2.fst, ()) } fun ps2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var ps2.fst, Arg.imm 8, ()) } fun ps3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var facts, Arg.var ps3.fst, ()) } fun ps4 =>
                Expr.load i64 (Arg.var ps4.fst) fun ldV =>
                Expr.store (t := i64) (Arg.var ldV) (Arg.var pd4.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var pv2.fst, Arg.imm 1, ()) } fun pvN =>
                Expr.jump J2.fst (Arg.var pvN.fst, ())))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 1, Arg.imm 8, ()) } fun pm1a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var pm1a.fst, ()) } fun pm1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var nfBv, Arg.imm 1, ()) } fun pnf1 =>
                Expr.store (t := i64) (Arg.var pnf1.fst) (Arg.var pm1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 6, Arg.imm 8, ()) } fun pm6a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var mPtr, Arg.var pm6a.fst, ()) } fun pm6 =>
                Expr.store (t := i64) (Arg.var offNext) (Arg.var pm6.fst)
                (Expr.ret (Arg.imm (t := i64) 1, ())))))
            Blocks.nil)
        fun J2 => Expr.jump J2.fst (Arg.imm 0, ()))))))))))) m7 := by
  have hblBnd : idLe * stride + stride ≤ fs.length := by
    rw [hfsLen]
    calc idLe * stride + stride = (idLe + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hdstBnd : nFacts * stride + stride ≤ fs.length := by
    rw [hfsLen]
    calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hblLt : idLe * stride < 2 ^ 60 := by
    have : idLe * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hdstLt : nFacts * stride < 2 ^ 60 := by
    have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hlc : ((bLeBv + 2#64) * 8#64).toNat / 8 = idLe * stride + 2 :=
    by rw [bv64_add_mul8_div8_lt bLeBv 2 (by omega) (by decide), hblEq]
  sym =>
    fsteps
    · tactic =>
        rename_i mb1 ab1 ab1Eq hab1 hmb1 mb2 ab2 ab2Eq hab2 hmb2
          mb3 ab3 ab3Eq hab3 hmb3 mb4 ab4 ab4Eq hab4 hmb4
        have hab4Eq : ab4 = (((as7.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64 := by
          rw [ab4Eq, ab3Eq, ab2Eq, ab1Eq]
        have hab4Len : ab4.length = as7.length := by omega
        have hmb4' : (array64 acc (ab4.take 4) ⋆
            (array64 (acc + BitVec.ofNat 64 (8 * 4)) (ab4.drop 4) ⋆
              array64 mPtr ms ⋆ array64 facts fs ⋆ R)) mb4 := by
          have h1 : (array64 acc ab4 ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) mb4 := by framecalc
          rw [array64_split_at acc ab4 4 (by omega)] at h1
          clear hmb4; framecalc
        apply wp_call_of_spec; apply hMulAdd
        dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
        refine ⟨ab4.take 4, _, by simp; omega, hmb4', ?_⟩
        intro oks1 sll1 m8 hoks1 hsll1 hm8 hvals1
        have hzero2 : acc128Val (ab4.take 4) 0 = 0 := by rw [hab4Eq]; exact acc0_zero_val as7 (by
          omega)
        sym =>
          fsteps
          · tactic =>
              apply wp_call_of_spec; apply hMulAdd
              dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
              refine ⟨sll1, _, hsll1, hm8, ?_⟩
              intro oks2 sll2 m9 hoks2 hsll2 hm9 hvals2
              let as9 := sll2 ++ ab4.drop 4
              have has9Len : as9.length = as7.length := by simp [as9, hsll2]; omega
              have hm9Re : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as9 ⋆ R) m9 := by
                have h1 : (array64 acc as9 ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m9 := by
                  dsimp only [as9]; rw [array64_append, hsll2]; framecalc
                clear hm9; framecalc
              sym =>
                fsteps_nogrp
                · tactic => exact hFail fs as9 m9 rfl has9Len hm9Re
                · tactic => exact hFail fs as9 m9 rfl has9Len hm9Re
                · tactic =>
                    have hoks1E : oks1 = 1#64 := by
                      have hne : oks1 ≠ 0#64 := by assumption
                      rcases hoks1 with rfl | rfl
                      · exact absurd rfl hne
                      · rfl
                    have hoks2E : oks2 = 1#64 := by
                      have hne : oks2 ≠ 0#64 := by assumption
                      rcases hoks2 with rfl | rfl
                      · exact absurd rfl hne
                      · rfl
                    have hdstEq : (nfBv * strBv).toNat = nFacts * stride := by
                      rw [BitVec.toNat_mul, hnfVal, hstrBv, Nat.mod_eq_of_lt]
                      exact Nat.lt_of_le_of_lt
                        (Nat.mul_le_mul (show nFacts ≤ 65536 by omega) (show stride ≤ 65539 by
                          omega))
                        (by decide)
                    have hdst2Addr : facts + (nfBv * strBv) * (8 : BitVec 64) +
                        (2 : BitVec 64) * (8 : BitVec 64) =
                        facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2)) := by
                      rw [BitVec.add_assoc]; congr 1
                      apply BitVec.eq_of_toNat_eq; bv_omega
                    have hm9Fin : (array64 acc sll2 ⋆
                        cell64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2)))
                          (fs[nFacts * stride + 2]'(by omega)) ⋆
                        (array64 facts (fs.take (nFacts * stride + 2)) ⋆
                          array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + 1)))
                            (fs.drop (nFacts * stride + 2 + 1)) ⋆
                          array64 (acc + BitVec.ofNat 64 (8 * 4)) (ab4.drop 4) ⋆
                          array64 mPtr ms ⋆ R)) m9 := by
                      have h1 : (array64 facts fs ⋆ array64 acc as9 ⋆ (array64 mPtr ms ⋆ R)) m9 :=
                        by
                        framecalc
                      rw [array64_cell_out facts fs (nFacts * stride + 2) (by omega)] at h1
                      have h2 : array64 acc as9 =
                          (array64 acc sll2 ⋆ array64 (acc + BitVec.ofNat 64 (8 *
                            4)) (ab4.drop 4)) := by
                        dsimp only [as9]; rw [array64_append, hsll2]
                      rw [h2] at h1; clear hm9 hm9Re; framecalc
                    apply wp_call_of_spec; apply hFin
                    dsimp only [liaAcc128FinishSpec, vals, Tup.map, Arg.val]
                    rw [hdst2Addr]
                    refine ⟨sll2, fs[nFacts * stride + 2]'(by omega), _, hsll2, hm9Fin, ?_⟩
                    intro oks3 newC m10 hoks3 hm10 hnewC
                    let fs10 := fs.set (nFacts * stride + 2) newC
                    have hfs10Len : fs10.length = fs.length := by simp [fs10]
                    have hm10Re : (array64 mPtr ms ⋆ array64 facts fs10 ⋆ array64 acc as9 ⋆
                      R) m10 := by
                      have h1 : ((cell64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride +
                        2))) newC ⋆
                          (array64 facts (fs.take (nFacts * stride + 2)) ⋆
                            array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + 1)))
                              (fs.drop (nFacts * stride + 2 + 1)))) ⋆
                          array64 acc as9 ⋆ (array64 mPtr ms ⋆ R)) m10 := by
                        dsimp only [as9]; rw [array64_append, hsll2]; framecalc
                      rw [array64_cell_in facts fs (nFacts * stride + 2) newC (by omega)] at h1
                      clear hm10; framecalc
                    clear hm10
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hFail fs10 as9 m10 hfs10Len has9Len hm10Re
                      · tactic =>
                          rename_i mf1 ff1 ff1Eq hff1 hmf1 mf2 ff2 ff2Eq hff2 hmf2
                          have hoks3E : oks3 = 1#64 := by
                            have hne : oks3 ≠ 0#64 := by assumption
                            rcases hoks3 with rfl | rfl
                            · exact absurd rfl hne
                            · rfl
                          have hnewCInt : newC.toInt =
                              (fs.getD (idLe * stride + 2) 0#64).toInt +
                                let r := ((fs.getD (idLe * stride + 2) 0#64).toInt -
                                  tVal.toInt * (fs.getD (idDvd * stride + 2) 0#64).toInt).emod
                                  (Int.ofNat gVal.toNat)
                                if r = 0 then 0 else Int.ofNat gVal.toNat - r := by
                            have h1 := hvals1 hoks1E
                            have h2 := hvals2 hoks2E
                            have h3 := hnewC hoks3E
                            rw [hzero2] at h1; rw [h3, h2, h1]
                            have h1i : (1 : BitVec 64).toInt = 1 := rfl
                            rw [h1i, Int.zero_add, Int.one_mul, Int.one_mul]
                            have hgl : fs[((bLeBv + 2#64) * 8#64).toNat / 8]'(by rw [hlc]; omega) =
                                fs.getD (idLe * stride + 2) 0#64 := by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                                Option.getD_some]; simp only [hlc]
                            rw [hgl, hdlt, bv64_delta_toInt rVal gVal hgLt63 hrLtG, hrModEq]
                          have hd0 : ((nfBv * strBv) * 8#64).toNat / 8 = nFacts * stride :=
                            by rw [bv64_mul8_div8_lt _ (by omega), hdstEq]
                          have hd1 : (((nfBv * strBv) + 1#64) * 8#64).toNat / 8 = nFacts * stride +
                            1 :=
                            by rw [bv64_add_mul8_div8_lt _ 1 (by omega) (by decide), hdstEq]
                          have hff2Eq : ff2 = ((fs.set (nFacts * stride + 2) newC).set
                              (nFacts * stride) 0#64).set (nFacts * stride + 1) 0#64 := by
                            rw [ff2Eq, ff1Eq, hd0, hd1]
                          have hff2Pre : ∀ idx, idx < nFacts →
                              decodeFastFact ff2 nVars stride idx =
                                decodeFastFact fs nVars stride idx := by
                            intro idx hidx
                            have hle : (idx + 1) * stride ≤ nFacts * stride :=
                              Nat.mul_le_mul_right stride (by omega)
                            rw [hff2Eq,
                              decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by
                                omega)),
                              decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by
                                omega)),
                              decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by
                                omega))]
                          have hff2Hdr : ff2.getD (nFacts * stride) 0#64 = 0#64 ∧
                              ff2.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
                              ff2.getD (nFacts * stride + 2) 0#64 = newC := by
                            rw [hff2Eq]
                            refine ⟨?_, ?_, ?_⟩
                            · simp [List.getD_eq_getElem?_getD, show nFacts * stride < fs.length by
                              omega,
                                List.getElem_set_ne, List.getElem_set_self]
                            · simp [List.getD_eq_getElem?_getD,
                              show nFacts * stride + 1 < fs.length by omega,
                                List.getElem_set_self]
                            · simp [List.getD_eq_getElem?_getD,
                              show nFacts * stride + 2 < fs.length by omega,
                                List.getElem_set_ne, List.getElem_set_self]
                          refine lia_dvdtight_fast_copy_loop (R := array64 acc as9 ⋆ R) (fs0 := fs)
                            (ff2 := ff2) (dstBv := nfBv * strBv) (newC := newC)
                            hmsLen hnvEq hnvLe hmfLe hstrEq hnfLt hidLeLt (by omega) hfsLen
                            hnfBv hblEq hdstEq hff2Pre hff2Hdr.1 hff2Hdr.2.1 hff2Hdr.2.2
                            (by framecalc) ?_
                          intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq h2Pre h2k h2d h2c h2cp
                          refine hOk ms' fs' as9 m' hms'Len hfs'Len has9Len
                            (by framecalc) hms'Eq h2Pre (fun ctx hAll => ?_)
                          refine dvdTight_sound ctx
                            (decodeFastFact fs nVars stride idDvd)
                            (decodeFastFact fs nVars stride idLe)
                            (decodeFastFact fs' nVars stride nFacts)
                            tVal.toInt (Int.ofNat gVal.toNat) (Int.ofNat_lt.mpr hgPos)
                            (by unfold decodeFastFact; dsimp only; rw [hDvdKind]; rfl)
                            (by unfold decodeFastFact; dsimp only; rw [hLeKind]; rfl)
                            (by unfold decodeFastFact; dsimp only; rw [h2k]; rfl)
                            (hAll idDvd hidDvdLt) (hAll idLe hidLeLt)
                            (by unfold decodeFastFact; dsimp only; exact hgd)
                            (by simp [decodeFastFact])
                            (by unfold decodeFastFact; dsimp only
                                apply List.map_congr_left; intro u hu
                                have huN : u < nVars := List.mem_range.mp hu
                                rw [h2cp u huN])
                            (fun u hu => by
                              have huN : u < nVars := by simpa [decodeFastFact] using hu
                              simp only [decodeFastFact, List.getElem_map, List.getElem_range]
                              exact hVDvd u huN)
                            (by unfold decodeFastFact; dsimp only; rw [h2c]; exact hnewCInt)

private theorem lia_dvdtight_fast_const_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {mPtr facts acc : BitVec 64} {ms fs asV : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts maxFacts stride idDvd idLe : Nat}
    {nVarsBv nfBv strBv bDvdBv bLeBv tVal gVal offNext : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3) (hstrBv : strBv.toNat = stride)
    (hnfLt : nFacts < maxFacts) (hidDvdLt : idDvd < nFacts) (hidLeLt : idLe < nFacts)
    (hfsLen : fs.length = maxFacts * stride) (has5 : 5 ≤ asV.length)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hbdEq : bDvdBv.toNat = idDvd * stride) (hblEq : bLeBv.toNat = idLe * stride)
    (htNeMin : tVal ≠ 0x8000000000000000#64) (hgPos : 0 < gVal.toNat) (hgLt63 : gVal.toNat < 2 ^ 63)
    (hDvdKind : fs.getD (idDvd * stride) 0#64 = 2#64)
    (hLeKind : fs.getD (idLe * stride) 0#64 = 0#64)
    (hgd : Int.ofNat gVal.toNat ∣ Int.ofNat (fs.getD (idDvd * stride + 1) 0#64).toNat)
    (hVDvd : ∀ u, u < nVars →
      Int.ofNat gVal.toNat ∣
        ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
          tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt))
    (hmV : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asV ⋆ R) mV)
    (hFail : ∀ fs' as' m', fs'.length = fs.length → as'.length = asV.length →
      (array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' as' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length → as'.length = asV.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx) →
      (∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun a0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var a0a.fst, ()) } fun a0 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var a0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 1, Arg.imm 8, ()) } fun a1a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var a1a.fst, ()) } fun a1 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var a1.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 2, Arg.imm 8, ()) } fun a2a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var a2a.fst, ()) } fun a2 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var a2.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 3, Arg.imm 8, ()) } fun a3a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var a3a.fst, ()) } fun a3 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var a3.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bLeBv, Arg.imm 2, ()) } fun fl1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var fl1.fst, Arg.imm 8, ()) } fun fl2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var fl2.fst, ()) } fun fl3 =>
      Expr.load i64 (Arg.var fl3.fst) fun ldCL =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
        (Arg.var acc, Arg.imm 1, Arg.var ldCL, ()) fun okc1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bDvdBv, Arg.imm 2, ()) } fun fd1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var fd1.fst, Arg.imm 8, ()) } fun fd2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var fd2.fst, ()) } fun fd3 =>
      Expr.load i64 (Arg.var fd3.fst) fun ldCD =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
        (Arg.var acc, Arg.var (0#64 - tVal), Arg.var ldCD, ()) fun okc2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var okc1.fst, Arg.imm 0, ()) } fun o1z =>
      Expr.jnz (Arg.var o1z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var okc2.fst, Arg.imm 0, ()) } fun o2z =>
      Expr.jnz (Arg.var o2z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 4, Arg.imm 8, ()) } fun a4a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var a4a.fst, ()) } fun a4 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
        (Arg.var acc, Arg.var gVal, Arg.var a4.fst, ()) fun okc3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var okc3.fst, Arg.imm 0, ()) } fun o3z =>
      Expr.jnz (Arg.var o3z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 4, Arg.imm 8, ()) } fun r4a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var r4a.fst, ()) } fun r4 =>
      Expr.load i64 (Arg.var r4.fst) fun ldR =>
      Expr.group (sig := [[i64]])
        (fun _ =>
          Blocks.cons
            (fun pDlt =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 0, Arg.imm 8, ()) } fun b0a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var acc, Arg.var b0a.fst, ()) } fun b0 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var b0.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 1, Arg.imm 8, ()) } fun b1a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var acc, Arg.var b1a.fst, ()) } fun b1 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var b1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 2, Arg.imm 8, ()) } fun b2a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var acc, Arg.var b2a.fst, ()) } fun b2 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var b2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 3, Arg.imm 8, ()) } fun b3a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var acc, Arg.var b3a.fst, ()) } fun b3 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var b3.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var bLeBv, Arg.imm 2, ()) } fun cl1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var cl1.fst, Arg.imm 8, ()) } fun cl2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var facts, Arg.var cl2.fst, ()) } fun cl3 =>
              Expr.load i64 (Arg.var cl3.fst) fun ldCL2 =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
                (Arg.var acc, Arg.imm 1, Arg.var ldCL2, ()) fun oks1 =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
                (Arg.var acc, Arg.imm 1, Arg.var pDlt.fst, ()) fun oks2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                (Arg.var oks1.fst, Arg.imm 0, ()) } fun s1z =>
              Expr.jnz (Arg.var s1z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                (Arg.var oks2.fst, Arg.imm 0, ()) } fun s2z =>
              Expr.jnz (Arg.var s2z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var nfBv, Arg.var strBv, ()) } fun dst =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var dst.fst, Arg.imm 8, ()) } fun dp1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var facts, Arg.var dp1.fst, ()) } fun dp2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 2, Arg.imm 8, ()) } fun dp3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var dp2.fst, Arg.var dp3.fst, ()) } fun dp4 =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
                (Arg.var acc, Arg.var dp4.fst, ()) fun oks3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                (Arg.var oks3.fst, Arg.imm 0, ()) } fun s3z =>
              Expr.jnz (Arg.var s3z.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var dst.fst, Arg.imm 8, ()) } fun f0a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var facts, Arg.var f0a.fst, ()) } fun f0 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var f0.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var dst.fst, Arg.imm 1, ()) } fun f1a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var f1a.fst, Arg.imm 8, ()) } fun f1b =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var facts, Arg.var f1b.fst, ()) } fun f1 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var f1.fst)
              (Expr.group (sig := [[i64]])
                (fun J2 =>
                  Blocks.cons
                    (fun pv2 =>
                      Expr.let_ { sig := [i64, i64], code :=
                        OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                          (Arg.var pv2.fst, Arg.var nVarsBv, ()) } fun pc =>
                      Expr.jnz (Arg.var pc.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var dst.fst, Arg.imm 3, ()) } fun pd1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pd1.fst, Arg.var pv2.fst, ()) } fun pd2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var pd2.fst, Arg.imm 8, ()) } fun pd3 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var facts, Arg.var pd3.fst, ()) } fun pd4 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var bLeBv, Arg.imm 3, ()) } fun ps1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var ps1.fst, Arg.var pv2.fst, ()) } fun ps2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var ps2.fst, Arg.imm 8, ()) } fun ps3 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var facts, Arg.var ps3.fst, ()) } fun ps4 =>
                        Expr.load i64 (Arg.var ps4.fst) fun ldV =>
                        Expr.store (t := i64) (Arg.var ldV) (Arg.var pd4.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pv2.fst, Arg.imm 1, ()) } fun pvN =>
                        Expr.jump J2.fst (Arg.var pvN.fst, ())))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.imm 1, Arg.imm 8, ()) } fun pm1a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var mPtr, Arg.var pm1a.fst, ()) } fun pm1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var nfBv, Arg.imm 1, ()) } fun pnf1 =>
                        Expr.store (t := i64) (Arg.var pnf1.fst) (Arg.var pm1.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.imm 6, Arg.imm 8, ()) } fun pm6a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var mPtr, Arg.var pm6a.fst, ()) } fun pm6 =>
                        Expr.store (t := i64) (Arg.var offNext) (Arg.var pm6.fst)
                        (Expr.ret (Arg.imm (t := i64) 1, ())))))
                    Blocks.nil)
                fun J2 => Expr.jump J2.fst (Arg.imm 0, ())))))))))))
            Blocks.nil)
        fun Jd =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var ldR, Arg.imm 0, ()) } fun rz =>
          Expr.jnz (Arg.var rz.fst) (Expr.jump Jd.fst (Arg.imm 0, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
              (Arg.var gVal, Arg.var ldR, ()) } fun gr =>
            Expr.jump Jd.fst (Arg.var gr.fst, ())))))))))) mV := by
  have hnegT : (0#64 - tVal).toInt = -tVal.toInt := bv64_neg_toInt tVal htNeMin
  have hbdBnd : idDvd * stride + stride ≤ fs.length := by
    rw [hfsLen]
    calc idDvd * stride + stride = (idDvd + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hblBnd : idLe * stride + stride ≤ fs.length := by
    rw [hfsLen]
    calc idLe * stride + stride = (idLe + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hdstBnd : nFacts * stride + stride ≤ fs.length := by
    rw [hfsLen]
    calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hbdLt : idDvd * stride < 2 ^ 60 := by
    have : idDvd * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hblLt : idLe * stride < 2 ^ 60 := by
    have : idLe * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hdstLt : nFacts * stride < 2 ^ 60 := by
    have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
  have hlc : ((bLeBv + 2#64) * 8#64).toNat / 8 = idLe * stride + 2 :=
    by rw [bv64_add_mul8_div8_lt bLeBv 2 (by omega) (by decide), hblEq]
  have hdc : ((bDvdBv + 2#64) * 8#64).toNat / 8 = idDvd * stride + 2 :=
    by rw [bv64_add_mul8_div8_lt bDvdBv 2 (by omega) (by decide), hbdEq]
  sym =>
    fsteps
    · tactic =>
        rename_i m1 a1 a1Eq ha1 hm1 m2 a2 a2Eq ha2 hm2 m3 a3 a3Eq ha3 hm3 m4 a4 a4Eq ha4 hm4
        have ha4Eq : a4 = (((asV.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64 := by
          rw [a4Eq, a3Eq, a2Eq, a1Eq]
        have ha4Len : a4.length = asV.length := by omega
        have hm4' : (array64 acc (a4.take 4) ⋆
            (array64 (acc + BitVec.ofNat 64 (8 * 4)) (a4.drop 4) ⋆
              array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m4 := by
          have h1 : (array64 acc a4 ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m4 := by framecalc
          rw [array64_split_at acc a4 4 (by omega)] at h1
          clear hm4; framecalc
        apply wp_call_of_spec; apply hMulAdd
        dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
        refine ⟨a4.take 4, _, by simp; omega, hm4', ?_⟩
        intro okc1 sl1 m5 hokc1 hsl1 hm5 hval1
        have hzero : acc128Val (a4.take 4) 0 = 0 := by rw [ha4Eq]; exact acc0_zero_val asV (by
          omega)
        sym =>
          fsteps
          · tactic =>
              apply wp_call_of_spec; apply hMulAdd
              dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
              refine ⟨sl1, _, hsl1, hm5, ?_⟩
              intro okc2 sl2 m6 hokc2 hsl2 hm6 hval2
              let as6 := sl2 ++ a4.drop 4
              have has6Len : as6.length = asV.length := by simp [as6, hsl2]; omega
              have hm6Re : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as6 ⋆ R) m6 := by
                have h1 : (array64 acc as6 ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m6 := by
                  dsimp only [as6]; rw [array64_append, hsl2]; framecalc
                clear hm6; framecalc
              sym =>
                fsteps_nogrp
                · tactic => exact hFail fs as6 m6 rfl has6Len hm6Re
                · tactic => exact hFail fs as6 m6 rfl has6Len hm6Re
                · tactic =>
                    have hokc1E : okc1 = 1#64 := by
                      have hne : okc1 ≠ 0#64 := by assumption
                      rcases hokc1 with rfl | rfl
                      · exact absurd rfl hne
                      · rfl
                    have hokc2E : okc2 = 1#64 := by
                      have hne : okc2 ≠ 0#64 := by assumption
                      rcases hokc2 with rfl | rfl
                      · exact absurd rfl hne
                      · rfl
                    have hcSum : acc128Val sl2 0 =
                        (fs.getD (idLe * stride + 2) 0#64).toInt -
                          tVal.toInt * (fs.getD (idDvd * stride + 2) 0#64).toInt := by
                      have h1 := hval1 hokc1E
                      have h2 := hval2 hokc2E
                      rw [hzero] at h1; rw [h2, h1, hnegT]
                      have h1i : (1 : BitVec 64).toInt = 1 := rfl
                      rw [h1i, Int.zero_add, Int.one_mul, Int.neg_mul]
                      have hgl : fs[((bLeBv + 2#64) * 8#64).toNat / 8]'(by rw [hlc]; omega) =
                          fs.getD (idLe * stride + 2) 0#64 := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                          Option.getD_some]; simp only [hlc]
                      have hgd' : fs[((bDvdBv + 2#64) * 8#64).toNat / 8]'(by rw [hdc]; omega) =
                          fs.getD (idDvd * stride + 2) 0#64 := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                          Option.getD_some]; simp only [hdc]
                      rw [hgl, hgd']; omega
                    have hm6Split : (array64 acc (as6.take 4) ⋆
                        cell64 (acc + 32#64) (as6[4]'(by omega)) ⋆
                        (array64 (acc + 40#64) (as6.drop 5) ⋆
                          array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m6 := by
                      have h1 : (array64 acc as6 ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m6 :=
                        by
                        framecalc
                      rw [array64_split_4_1 acc as6 (by omega)] at h1
                      clear hm6Re; framecalc
                    have ht4 : as6.take 4 = sl2 := by simp [as6, hsl2]
                    rw [ht4] at hm6Split
                    apply wp_call_of_spec; apply hFinMod
                    dsimp only [liaAcc128FinishModSpec, vals, Tup.map, Arg.val]
                    refine ⟨sl2, as6[4]'(by omega), _, hsl2,
                      by simpa only [show (4 : BitVec 64) * (8 : BitVec 64) = 32#64 from rfl]
                           using hm6Split, ?_⟩
                    intro okc3 rVal m7 hokc3 hm7 hmodC
                    let as7 := sl2 ++ rVal :: as6.drop 5
                    have has7Len : as7.length = asV.length := by simp [as7, hsl2]; omega
                    have hm7Re : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as7 ⋆ R) m7 := by
                      have h1 : ((array64 acc sl2 ⋆ cell64 (acc + 32#64) rVal ⋆
                          array64 (acc + 40#64) (as6.drop 5)) ⋆
                          (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m7 := by
                        have h32 : (4 : BitVec 64) * (8 : BitVec 64) = 32#64 := rfl
                        rw [h32] at hm7; framecalc
                      rw [array64_join_4_1 acc sl2 rVal (as6.drop 5) hsl2] at h1
                      clear hm7; framecalc
                    clear hm7
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hFail fs as7 m7 rfl has7Len hm7Re
                      · tactic =>
                          have hokc3E : okc3 = 1#64 := by
                            have hne : okc3 ≠ 0#64 := by assumption
                            rcases hokc3 with rfl | rfl
                            · exact absurd rfl hne
                            · rfl
                          have ⟨_, _, hrModEq, hrLtG⟩ := hmodC hokc3E
                          rw [hcSum] at hrModEq
                          have hrGet : as7[4]'(by rw [has7Len]; omega) = rVal := by
                            simp [as7, List.getElem_append_right (Nat.le_of_eq hsl2), hsl2]
                          refine wp_join_tup _ _ (fun ⟨dlt, ()⟩ mD => mD = m7 ∧
                            dlt = if rVal = 0#64 then 0#64 else gVal - rVal) ?_ ?_
                          · rintro ⟨dlt, ⟨⟩⟩ mD ⟨rfl, hdlt⟩
                            exact lia_dvdtight_fast_fin_tail hMulAdd hFin hmsLen hnvEq hnvLe hmfLe
                              hstrEq hstrBv hnfLt hidDvdLt hidLeLt hfsLen (by omega) hnfBv hnfVal
                              hblEq hgPos hgLt63 hrLtG hdlt hrModEq hDvdKind hLeKind hgd hVDvd
                              hm7Re (fun fs' as' m' hfl hal hm' => hFail fs' as' m' hfl (by
                                omega) hm')
                              (fun ms' fs' as' m' hml hfl hal hm' hmE hp hh =>
                                hOk ms' fs' as' m' hml hfl (by omega) hm' hmE hp hh)
                          · intro Jd hJd
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have h0 : rVal = 0#64 := by
                                    have h : as7[4]'(by omega) = 0#64 := by assumption
                                    rw [hrGet] at h; exact h
                                  exact hJd (0#64, ()) m7 ⟨rfl, by simp [h0]⟩
                              · tactic =>
                                  have hne : rVal ≠ 0#64 := by
                                    have h : as7[4]'(by omega) ≠ 0#64 := by assumption
                                    rw [hrGet] at h; exact h
                                  have hsub : gVal - as7[4]'(by omega) = gVal - rVal := by
                                    rw [hrGet]
                                  rw [hsub]
                                  exact hJd (gVal - rVal, ()) m7 ⟨rfl, by simp [hne]⟩

/-! ## 4. `lia_dvdtight_fast_wp` -/

/-- WP soundness of `lia_dvdtight_fast`. -/
public theorem lia_dvdtight_fast_wp (Γ : Env)
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec) :
    ∀ xs m Q X, liaStepFastAccSpec xs m Q X → Func.wp Γ lia_dvdtight_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos, hnfLe,
      hstrEq, hfsLen, hasLen, hoffLe, hm, hQ⟩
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
  have has5 : 5 ≤ as.length := by omega
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_dvdtight_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic =>
        rename_i hcNf hcOff hcIdD hcIdL hcT hcG0
        have hm6Lt : 6 < ms.length := hmsLen ▸ (by decide : 6 < 8)
        have hms6' : ms[6]'hm6Lt = ms.getD 6 0#64 := hms6
        have hnfLt : nFacts < maxFacts := by
          rw [hms1, hms2] at hcNf; dsimp only [nFacts, maxFacts]; omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoffLt60 : off0 < 2 ^ 60 := Nat.lt_trans hoffLt58 (by decide)
        have hoff4 : off0 + 4 ≤ cs.length := by
          have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
          rw [hms6, hcwords, h4, Nat.mod_eq_of_lt (show off0 + 4 < 2 ^ 64 by omega)] at hcOff
          omega
        have ho0 : off0 < cs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by
          decide)) hoff4
        have ho1 : off0 + 1 < cs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by
          decide) off0) hoff4
        have ho2 : off0 + 2 < cs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by
          decide) off0) hoff4
        have ho3 : off0 + 3 < cs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by
          decide) off0) hoff4
        let idDvd := cs[off0]'ho0
        let idLe := cs[off0 + 1]'ho1
        let tVal := cs[off0 + 2]'ho2
        let gVal := cs[off0 + 3]'ho3
        have hidDvdLt : idDvd.toNat < nFacts := by
          have hcr0 : (ms[6]'hm6Lt).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
            rw [hms6']; exact bv64_raw_mul8_div8_0 off0 hoffLt60
          simp only [hcr0, hms1] at hcIdD; dsimp only [idDvd, nFacts]
          exact Nat.lt_of_not_le hcIdD
        have hidLeLt : idLe.toNat < nFacts := by
          have hcr1 : ((ms[6]'hm6Lt).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 + 1 :=
            by
            rw [hms6']; exact bv64_raw_mul8_div8 off0 1 hoffLt60 (by decide)
          simp only [hcr1, hms1] at hcIdL; dsimp only [idLe, nFacts]
          exact Nat.lt_of_not_le hcIdL
        have htNeMin : tVal ≠ 0x8000000000000000#64 := by
          have hcr2 : ((ms[6]'hm6Lt).toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 + 2 :=
            by
            rw [hms6']; exact bv64_raw_mul8_div8 off0 2 hoffLt60 (by decide)
          simp only [hcr2] at hcT; exact hcT
        have hgPos : 0 < gVal.toNat := by
          have hcr3 : ((ms[6]'hm6Lt).toNat + 3) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 + 3 :=
            by
            rw [hms6']; exact bv64_raw_mul8_div8 off0 3 hoffLt60 (by decide)
          simp only [hcr3] at hcG0
          exact Nat.pos_of_ne_zero fun h0 => hcG0 (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hgLt63 : gVal.toNat < 2 ^ 63 := by
          have hcr3 : ((ms[6]'hm6Lt).toNat + 3) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 + 3 :=
            by
            rw [hms6']; exact bv64_raw_mul8_div8 off0 3 hoffLt60 (by decide)
          simp only [hcr3] at hc
          have hm' : BitVec.toNat (9223372036854775808 : BitVec 64) = 2 ^ 63 := by decide
          rw [hm'] at hc; exact Nat.lt_of_not_le hc
        clear hcNf hcIdD hcIdL hcT hcG0 hc
        have hcm0 : ∀ h, cs[(ms[6]'hm6Lt * 8#64).toNat / 8]'h = idDvd := fun _ => by
          have hc80 : (ms[6]'hm6Lt * 8#64).toNat / 8 = off0 := by
            rw [hms6']; exact bv64_mul8_div8_lt _ hoffLt60
          simp only [hc80]; rfl
        have hcm1 : ∀ h, cs[((ms[6]'hm6Lt + 1#64) * 8#64).toNat / 8]'h = idLe := fun _ => by
          have hc81 : ((ms[6]'hm6Lt + 1#64) * 8#64).toNat / 8 = off0 + 1 := by
            rw [hms6']; exact bv64_add_mul8_div8_lt _ 1 hoffLt60 (by decide)
          simp only [hc81]; rfl
        have hcm2 : ∀ h, cs[((ms[6]'hm6Lt + 2#64) * 8#64).toNat / 8]'h = tVal := fun _ => by
          have hc82 : ((ms[6]'hm6Lt + 2#64) * 8#64).toNat / 8 = off0 + 2 := by
            rw [hms6']; exact bv64_add_mul8_div8_lt _ 2 hoffLt60 (by decide)
          simp only [hc82]; rfl
        have hcm3 : ∀ h, cs[((ms[6]'hm6Lt + 3#64) * 8#64).toNat / 8]'h = gVal := fun _ => by
          have hc83 : ((ms[6]'hm6Lt + 3#64) * 8#64).toNat / 8 = off0 + 3 := by
            rw [hms6']; exact bv64_add_mul8_div8_lt _ 3 hoffLt60 (by decide)
          simp only [hc83]; rfl
        have hbdEq : (idDvd * ms[40 / 8]'(by omega)).toNat = idDvd.toNat * stride := by
          rw [BitVec.toNat_mul, hms5, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show idDvd.toNat ≤ 65536 by omega) (show stride ≤ 65539 by omega))
            (by decide)
        have hblEq : (idLe * ms[40 / 8]'(by omega)).toNat = idLe.toNat * stride := by
          rw [BitVec.toNat_mul, hms5, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show idLe.toNat ≤ 65536 by omega) (show stride ≤ 65539 by omega))
            (by decide)
        have hbdBnd : idDvd.toNat * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc idDvd.toNat * stride + stride = (idDvd.toNat + 1) * stride := by
                rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hblBnd : idLe.toNat * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc idLe.toNat * stride + stride = (idLe.toNat + 1) * stride := by
                rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hbdLt : idDvd.toNat * stride < 2 ^ 60 := by
          have : idDvd.toNat * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
        have hblLt : idLe.toNat * stride < 2 ^ 60 := by
          have : idLe.toNat * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega); omega
        simp only [hcm0, hcm1, hcm2, hcm3]
        clear hcm0 hcm1 hcm2 hcm3
        generalize hbdV : idDvd * ms[40 / 8]'(by omega) = bDvdBv at hbdEq ⊢
        generalize hblV : idLe * ms[40 / 8]'(by omega) = bLeBv at hblEq ⊢
        have hbd0r : bDvdBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = idDvd.toNat * stride := by
          rw [hbdEq]; exact bv64_raw_mul8_div8_0 (idDvd.toNat * stride) hbdLt
        have hbl0r : bLeBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = idLe.toNat * stride := by
          rw [hblEq]; exact bv64_raw_mul8_div8_0 (idLe.toNat * stride) hblLt
        have hbd1 : ((bDvdBv + 1#64) * 8#64).toNat / 8 = idDvd.toNat * stride + 1 := by
          rw [bv64_add_mul8_div8_lt bDvdBv 1 (by omega) (by decide), hbdEq]
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 fs as m rfl rfl hm
          · tactic => exact hFail0 fs as m rfl rfl hm
          · tactic => exact hFail0 fs as m rfl rfl hm
          · tactic =>
              have hDvdKind : fs.getD (idDvd.toNat * stride) 0#64 = 2#64 := by
                have h : fs[bDvdBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hbd0r]; omega) =
                    2#64 := by assumption
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
                  omega), Option.getD_some]
                simpa only [hbd0r] using h
              have hLeKind : fs.getD (idLe.toNat * stride) 0#64 = 0#64 := by
                have h : fs[bLeBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hbl0r]; omega) =
                    0#64 := by assumption
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
                  omega), Option.getD_some]
                simpa only [hbl0r] using h
              have hgd : Int.ofNat gVal.toNat ∣
                  Int.ofNat (fs.getD (idDvd.toNat * stride + 1) 0#64).toNat := by
                have h : fs[((bDvdBv + 1#64) * 8#64).toNat / 8]'(by rw [hbd1]; omega) % gVal =
                    0#64 := by assumption
                have h' : fs.getD (idDvd.toNat * stride + 1) 0#64 % gVal = 0#64 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
                    omega), Option.getD_some]
                  simpa only [hbd1] using h
                exact bv64_dvd_of_umod_zero _ gVal h'
              refine lia_dvdtight_fast_v_loop hMulAdd hFinMod
                (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                (nVarsBv := ms[0]'(by omega)) (tVal := tVal) (gVal := gVal)
                (by rw [hms0]) hnvLe hstrEq has5 hbdEq hblEq hbdBnd hblBnd hbdLt hblLt htNeMin
                (by framecalc) (fun as' m' hal hm' => hFail0 fs as' m' rfl hal (by framecalc)) ?_
              intro asV mV hasVLen hmV hVDvd
              refine lia_dvdtight_fast_const_tail hMulAdd hFin hFinMod
                (R := array64 cert cs ⋆ R) (ms := ms) (fs := fs) (asV := asV)
                (nVarsBv := ms[0]'(by omega)) (nfBv := ms[8 / 8]'(by omega))
                (strBv := ms[40 / 8]'(by omega)) (tVal := tVal) (gVal := gVal)
                (offNext := ms[48 / 8]'(by omega) + 4#64)
                hmsLen (by rw [hms0]) hnvLe hmfLe hstrEq (by rw [hms5])
                hnfLt hidDvdLt hidLeLt hfsLen (by omega) hms1 (by rw [hms1])
                hbdEq hblEq htNeMin hgPos hgLt63 hDvdKind hLeKind hgd hVDvd
                (by framecalc)
                (fun fs' as' m' hfl hal hm' => hFail0 fs' as' m' hfl (by omega) (by framecalc)) ?_
              intro ms' fs' as' m' hms'Len hfs'Len has'Len hm' hms'Eq hFPres hFHolds
              refine hQ 1#64 ms' fs' as' m' (Or.inr rfl) hms'Len hfs'Len (by omega)
                (by framecalc) (fun _ => ?_)
              have hCfg : FastMetaSameCfg ms ms' := by
                rw [hms'Eq]
                refine ⟨by simp [hmsLen], ?_, ?_, ?_, ?_⟩ <;>
                  simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
              refine ⟨hCfg, ?_, ?_, by omega, ?_, ?_, hFPres, hFHolds⟩
              · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
              · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                have h1 : ms[1]'(by omega) = ms.getD 1 0#64 := hms1; rw [h1]; omega
              · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
                rw [hms6', Nat.mod_eq_of_lt (show off0 + 4 < 2 ^ 64 by omega)]
                exact Nat.le_add_right _ _
              · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
                rw [hms6', Nat.mod_eq_of_lt (show off0 + 4 < 2 ^ 64 by omega)]
                exact hoff4

end LeanQbe.T.Examples.GrindCheckers.Cutsat
