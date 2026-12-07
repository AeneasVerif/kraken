/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# Loop & Boxed-Path WP Lemmas for `lcnf_nat_to_str` (`Runtime.Proofs.Strings.L4dLoop`)

Proves the `Γ`-parametric loop invariants and boxed-path WP lemmas (`nat_to_str_boxed_fill_wp`,
`nat_to_str_boxed_nonzero_wp`, `nat_to_str_zero_store_wp`, `nat_to_str_boxed_wp`,
`nat_to_str_trim_limbs_wp`, `nat_to_str_copy_loop_wp`, `nat_to_str_inner_div10_wp`,
`nat_to_str_outer_div_wp`, `nat_to_str_rev_loop_wp`).

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "l4d_lets" : tactic => `(tactic| (
  try dsimp only [Blocks.get_here, Blocks.get_there, vals]
  repeat (
    rw [wp_let]
    dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, Ty.bool, vals,
      Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
    try rw [ite_eq_right (by decide)])
  try dsimp only [lift2, Arg.val_var, Arg.val_imm]))

/-! ## 1. Boxed (`n &&& 1 ≠ 0`) Path & Digit Fill Loops -/

private theorem fc_mkStrObj (r : BitVec 64) (cap len : Nat) (payload : List UInt8)
    (hcap : FC.Later (cap ≤ strMaxCap)) (hfit : FC.Later (payload.length + 1 ≤ cap))
    (m : Mem 64)
    (hm : (cell64 r strHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 (payload.length + 1)) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (r + 24#64) (BitVec.ofNat 64 len) ⋆
      bytes (r + 32#64) payload ⋆
      bytes (r + 32#64 + BitVec.ofNat 64 payload.length) [(0 : UInt8)] ⋆
      region (r + 32#64 + BitVec.ofNat 64 payload.length + 1#64)
        (strAllocBytes cap - (32 + payload.length + 1))) m) :
    lcnfObjMem (mkStrObj r 1#32 cap payload len) m := by
  simpa only [sep_emp] using
    mkStrObj_mem_of_parts (R := emp) hcap hfit (by simpa only [sep_emp] using hm)

private theorem natDigitsRev_rev_take_step {val v : Nat} (hv : 0 < v)
    (hrem : (natDigitsRev v).length ≤ (natDigitsRev val).length)
    (htake : (natDigitsRev val).reverse.take (natDigitsRev v).length = (natDigitsRev v).reverse) :
    ((natDigitsRev val).reverse.take (natDigitsRev v).length).length - 1 =
        (natDigitsRev v).length - 1 ∧
      ((natDigitsRev val).reverse.take ((natDigitsRev v).length - 1) =
        (natDigitsRev (v / 10)).reverse) ∧
      (∃ hlt : (natDigitsRev v).length - 1 < (natDigitsRev val).reverse.length,
        (natDigitsRev val).reverse[(natDigitsRev v).length - 1]'hlt =
          UInt8.ofNat (48 + v % 10)) := by
  have hrev := natDigitsRev_ne (by omega : v ≠ 0)
  have hlenv : (natDigitsRev v).length = (natDigitsRev (v / 10)).length + 1 := by
    rw [hrev, List.length_cons]
  have hlt : (natDigitsRev v).length - 1 < (natDigitsRev val).reverse.length := by
    rw [List.length_reverse]; omega
  refine ⟨by rw [List.length_take_of_le (by rw [List.length_reverse]; exact hrem)], ?_, hlt, ?_⟩
  · have htake' : (natDigitsRev val).reverse.take ((natDigitsRev (v / 10)).length + 1) =
        (natDigitsRev (v / 10)).reverse ++ [UInt8.ofNat (48 + v % 10)] := by
      rw [← hlenv, htake, hrev, List.reverse_cons]
    have hpreLen : (natDigitsRev (v / 10)).reverse.length = (natDigitsRev v).length - 1 := by
      rw [List.length_reverse, hlenv]; omega
    have hsub1 : (natDigitsRev v).length - 1 = (natDigitsRev (v / 10)).length := by omega
    rw [hsub1]
    have htakeL : List.take (natDigitsRev (v / 10)).length (natDigitsRev val).reverse =
        List.take (natDigitsRev (v / 10)).length
          (List.take ((natDigitsRev (v / 10)).length + 1) (natDigitsRev val).reverse) := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
    rw [htakeL, htake', ← hsub1, ← hpreLen, List.take_left]
  · have hidx : (natDigitsRev val).reverse[(natDigitsRev v).length - 1]'hlt =
        ((natDigitsRev val).reverse.take (natDigitsRev v).length)[(natDigitsRev v).length - 1]'(by
          rw [List.length_take_of_le (by rw [List.length_reverse]; exact hrem)]; omega) := by
      simp [List.getElem_take]
    have hpreLen : (natDigitsRev (v / 10)).reverse.length = (natDigitsRev v).length - 1 := by
      rw [List.length_reverse, hlenv]; omega
    have hstep1 : ((natDigitsRev val).reverse.take (natDigitsRev v).length)[
          (natDigitsRev v).length - 1]'(by
            rw [List.length_take_of_le (by rw [List.length_reverse]; exact hrem)]; omega) =
        ((natDigitsRev (v / 10)).reverse ++
          [UInt8.ofNat (48 + v % 10)])[(natDigitsRev v).length - 1]'(by simp [hpreLen]) := by
      congr 1; rw [htake, hrev, List.reverse_cons]
    refine Eq.trans hidx (Eq.trans hstep1 ?_)
    rw [List.getElem_append_right (by omega)]; simp [hpreLen]

private theorem nat_to_str_boxed_fill_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {s cntBv valBv : Val i64} {sBs0 : List UInt8} {m : Mem 64}
    (_hpos : 0 < valBv.toNat) (hcnt : cntBv.toNat = (natDigitsRev valBv.toNat).length)
    (hcntLe : cntBv.toNat ≤ 19) (hlen : sBs0.length = cntBv.toNat)
    (hm : (bytes (s + 32#64) sBs0 ⋆ R) m)
    (hk : ∀ m', (bytes (s + 32#64) (natDigitsRev valBv.toNat).reverse ⋆ R) m' →
      Q (s, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun Js =>
          Blocks.cons
            (fun (p_9 : Tup Val [i64, i64]) =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool)
                (Arg.var p_9.snd.fst, Arg.imm 0, ()))
                fun p_10 =>
                Expr.jnz (Arg.var p_10.fst)
                  (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p_9.snd.fst, Arg.imm 1, ()))
                    fun p_11 =>
                    Expr.let_ (Op.mk (OpCode.urem 64) (Arg.var p_9.fst, Arg.imm 10, ()))
                      fun p_12 =>
                      Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var p_9.fst, Arg.imm 10, ()))
                        fun p_13 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var s, Arg.imm 32, ())) fun p =>
                          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_11.fst, ()))
                            fun p =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.imm 48, Arg.var p_12.fst, ()))
                              fun p_14 =>
                              Expr.let_ (Op.mk (OpCode.trunc 64 8) (Arg.var p_14.fst, ()))
                                fun p_15 =>
                                Expr.store (Arg.var p_15.fst) (Arg.var p.fst)
                                  (Expr.jump Js.fst (Arg.var p_13.fst, Arg.var p_11.fst, ())))
                  (Expr.ret (Arg.var s, ())))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var valBv, Arg.var cntBv, ()))) m := by
  let dec := (natDigitsRev valBv.toNat).reverse
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas xs mk =>
    match xs with
    | (v, rem, PUnit.unit) =>
      ∃ sBs : List UInt8,
        meas = rem.toNat ∧
        rem.toNat = (natDigitsRev v.toNat).length ∧
        rem.toNat ≤ dec.length ∧
        sBs.length = cntBv.toNat ∧
        dec.take rem.toNat = (natDigitsRev v.toNat).reverse ∧
        (∀ i (hi1 : i < sBs.length) (hi2 : i < dec.length),
          rem.toNat ≤ i → sBs[i] = dec[i]) ∧
        (bytes (s + 32#64) sBs ⋆ R) mk
  apply wp_loop_group Inv
  · intro J meas xs mk hIH hInv
    rcases xs with ⟨v, rem, ⟨⟩⟩
    rcases hInv with ⟨sBs, hmeas, hremLen, hremLe, hsLen, htake, hget, hmk⟩
    l4d_lets
    rw [wp_jnz]
    dsimp only [Arg.val_var]
    refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
    · rw [BitVec.ult, decide_eq_true_eq] at hgt
      have hremPos : 0 < rem.toNat := hgt
      have hvPos : 0 < v.toNat := by
        have hvNe : v.toNat ≠ 0 := by
          intro hv0
          rw [hv0, natDigitsRev_zero, List.length_nil] at hremLen
          omega
        omega
      have hrem1 : (rem - 1#64).toNat = rem.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
          (by rw [show (1#64).toNat = 1 from rfl]; omega))]
        rfl
      have hdiv : (v / 10#64).toNat = v.toNat / 10 := by
        rw [BitVec.toNat_udiv, show (10#64).toNat = 10 from rfl]
      have hmod : (v % 10#64).toNat = v.toNat % 10 := by
        rw [BitVec.toNat_umod, show (10#64).toNat = 10 from rfl]
      have hdecLen : dec.length = cntBv.toNat := by
        dsimp [dec]; rw [List.length_reverse, hcnt]
      have hin : (rem - 1#64).toNat < sBs.length := by omega
      have hdecStep := natDigitsRev_rev_take_step (val := valBv.toNat) hvPos
        (by rw [← hremLen, ← hcnt, ← hdecLen]; exact hremLe) (by rwa [← hremLen])
      rcases hdecStep with ⟨_, htakeNext, hltDec, hgetDec⟩
      rw [← hremLen] at htakeNext
      have hgetDec' : dec[rem.toNat - 1]'(by dsimp [dec]; rw [List.length_reverse]; omega) =
          UInt8.ofNat (48 + v.toNat % 10) := by
        dsimp [dec]
        exact Eq.trans (by congr 1; omega) hgetDec
      repeat rw [wp_let]
      dsimp only [Op.wp, vals, Arg.val_var, Arg.val_imm, lift2]
      refine ⟨by decide, by decide, by decide, ?_⟩
      dsimp only [vals, Arg.val_var, Arg.val_imm, lift2]
      rw [show (32 : BitVec 64) = 32#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
        show (48 : BitVec 64) = 48#64 from rfl, show (10 : BitVec 64) = 10#64 from rfl]
      let byteV : BitVec 8 := BitVec.setWidth 8 (48#64 + v % 10#64)
      have hst := bytes_set_store8_32 byteV hmk hin (by omega)
      rw [wp_store]
      simp only [Arg.val_var]
      refine ⟨hst.1, ?_⟩
      rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
      have hbyteEq : UInt8.ofNat byteV.toNat = UInt8.ofNat (48 + v.toNat % 10) := by
        have hlt10 : v.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
        have hadd : (48#64 + v % 10#64).toNat = 48 + v.toNat % 10 := by
          rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, hmod, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_setWidth, hadd, Nat.mod_eq_of_lt (by omega)]
      refine hIH (rem - 1#64).toNat (v / 10#64, rem - 1#64, ()) _ (by omega)
        ⟨sBs.set (rem - 1#64).toNat (UInt8.ofNat byteV.toNat), rfl, ?_, by omega,
          by simp [hsLen], ?_, ?_, hst.2⟩
      · rw [hrem1, hremLen, hdiv]
        have hrev := natDigitsRev_ne (by omega : v.toNat ≠ 0)
        rw [hrev, List.length_cons]
        omega
      · rw [hrem1, hdiv]; exact htakeNext
      · intro i hi1 hi2 hirem
        rw [hrem1] at hirem
        by_cases heqi : i = rem.toNat - 1
        · have hidx : (rem - 1#64).toNat = i := by omega
          have hset : (sBs.set (rem - 1#64).toNat (UInt8.ofNat byteV.toNat))[i]'hi1 =
              UInt8.ofNat byteV.toNat := by
            simp [hidx]
          rw [hset, hbyteEq, ← hgetDec']
          congr 1
          omega
        · rw [List.getElem_set_ne (by omega)]
          exact hget i (by simp [List.length_set] at hi1; exact hi1) hi2 (by omega)
    · rw [BitVec.ult, decide_eq_false_iff_not] at hle0
      have h0eq : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0eq] at hle0
      have hrem0 : rem.toNat = 0 := by omega
      rw [wp_ret]
      apply hk
      have hdecLen : dec.length = cntBv.toNat := by
        dsimp [dec]; rw [List.length_reverse, hcnt]
      have hEq : sBs = dec := by
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        exact hget i hi1 hi2 (by omega)
      rwa [hEq] at hmk
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    apply hJ cntBv.toNat
    have hdecLen : dec.length = cntBv.toNat := by
      dsimp [dec]; rw [List.length_reverse, hcnt]
    exact ⟨sBs0, rfl, hcnt, by omega, hlen,
      by rw [← hdecLen, List.take_length], fun _ _ hi2 hle => by omega, hm⟩

public theorem nat_to_str_boxed_nonzero_wp (Γ : Env)
    (hstr : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt valBv : Val i64} {st : RtC0State} {m : Mem 64}
    (hpos : 0 < valBv.toNat) (hlt : valBv.toNat < 2 ^ 63)
    (hfree : st.hasFree (strAllocBytes ((natDigitsRev valBv.toNat).length + 1)) ∨
      strAllocBytes ((natDigitsRev valBv.toNat).length + 1) ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ R) m)
    (hpost : ∀ (s : BitVec 64) (st' : RtC0State) (m' : Mem 64),
      s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      have dec := (natDigitsRev valBv.toNat).reverse;
      StrCanon (mkStrObj s (1#32) (dec.length + 1) dec dec.length) →
      (rtC0Inv rt st' ⋆ lcnfObjMem (mkStrObj s (1#32) (dec.length + 1) dec dec.length) ⋆ R) m' →
      Q (s, ()) m') :
    wp Γ Q X (boxedNonzeroExpr rt valBv) m := by
  unfold boxedNonzeroExpr
  have hlenLe19 : (natDigitsRev valBv.toNat).length ≤ 19 :=
    natDigitsRev_length_le (Nat.lt_trans hlt pow2_63_lt_pow10_19)
  have hlenPos : 1 ≤ (natDigitsRev valBv.toNat).length := natDigitsRev_length_pos hpos
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas xs mk =>
    match xs with
    | (v, dlen, PUnit.unit) =>
      mk = m ∧ meas = v.toNat ∧
      dlen.toNat + (natDigitsRev v.toNat).length = (natDigitsRev valBv.toNat).length
  apply wp_loop_group Inv
  · intro J meas xs mk hIH hInv
    rcases xs with ⟨v, dlen, ⟨⟩⟩
    rcases hInv with ⟨rfl, hmeas, hsum⟩
    l4d_lets
    rw [wp_jnz]
    dsimp only [Arg.val_var]
    refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
    · rw [BitVec.ult, decide_eq_true_eq] at hgt
      have hvPos : 0 < v.toNat := hgt
      have hdiv : (v / 10#64).toNat = v.toNat / 10 := by
        rw [BitVec.toNat_udiv, show (10#64).toNat = 10 from rfl]
      have hadd1 : (dlen + 1#64).toNat = dlen.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      repeat rw [wp_let]
      dsimp only [Op.wp, vals, Arg.val_var, Arg.val_imm, lift2]
      refine ⟨by decide, ?_⟩
      dsimp only [vals, Arg.val_var, Arg.val_imm, lift2]
      rw [wp_jump]
      simp only [vals, Arg.val_var]
      rw [show (1 : BitVec 64) = 1#64 from rfl, show (10 : BitVec 64) = 10#64 from rfl]
      refine hIH (v / 10#64).toNat (v / 10#64, dlen + 1#64, ()) mk
        (by rw [hdiv, hmeas]; exact Nat.div_lt_self hvPos (by decide : 1 < 10)) ⟨rfl, rfl, ?_⟩
      rw [hadd1, hdiv]
      have hrev := natDigitsRev_ne (by omega : v.toNat ≠ 0)
      rw [hrev, List.length_cons] at hsum
      omega
    · rw [BitVec.ult, decide_eq_false_iff_not] at hle0
      have h0eq : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0eq] at hle0
      have hv0 : v.toNat = 0 := by omega
      rw [hv0, natDigitsRev_zero, List.length_nil, Nat.add_zero] at hsum
      l4d_lets
      apply wp_call_of_spec
      apply hstr
      dsimp only [r2bStrAllocCapSpec, vals, Arg.val_var]
      have hcapVal : (dlen + 1#64).toNat = dlen.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hbounds : dlen.toNat < strMaxCap ∧ dlen.toNat < (dlen + 1#64).toNat ∧
          (dlen + 1#64).toNat ≤ strMaxCap := by
        simp only [strMaxCap]; omega
      have h1eq : (1 : BitVec 64) = 1#64 := rfl
      have hfree' : st.hasFree (strAllocBytes (dlen.toNat + 1)) ∨
          strAllocBytes (dlen.toNat + 1) ≤ st.rem := by
        rwa [hsum]
      rw [h1eq, ite_eq_left hbounds, hcapVal]
      refine ⟨st, R, hfree', hm, fun s st1 m1 hs0 hs8 hpr1 hrem1 _ hm1 => ?_⟩
      have hpop : ∃ sBs0 : List UInt8, sBs0.length = dlen.toNat ∧
          (bytes (s + 32#64) sBs0 ⋆
            (rtC0Inv rt st1 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (dlen + 1#64) ⋆
              cell64 (s + 16#64) (dlen + 1#64) ⋆ cell64 (s + 24#64) dlen ⋆
              bytes (s + 32#64 + dlen) [0] ⋆
              region (s + 32#64 + dlen + 1#64)
                (strAllocBytes (dlen.toNat + 1) - (32 + dlen.toNat + 1)) ⋆ R)) m1 := by
        have hreg := region_pop_bytes (k := dlen.toNat) (Nat.le_refl _) (by omega)
          (sep_cast hm1 (by ac_rfl) : (region (s + 32#64) dlen.toNat ⋆
            (rtC0Inv rt st1 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (dlen + 1#64) ⋆
              cell64 (s + 16#64) (dlen + 1#64) ⋆ cell64 (s + 24#64) dlen ⋆
              bytes (s + 32#64 + dlen) [0] ⋆
              region (s + 32#64 + dlen + 1#64)
                (strAllocBytes (dlen.toNat + 1) - (32 + dlen.toNat + 1)) ⋆ R)) m1)
        rcases hreg with ⟨sBs0, hsBs0Len, hsBs0Mem⟩
        rw [Nat.sub_self, region_zero] at hsBs0Mem
        refine ⟨sBs0, hsBs0Len, ?_⟩
        rw [Std.ExtHashMap.sep_emp] at hsBs0Mem
        exact sep_cast hsBs0Mem (by ac_rfl)
      rcases hpop with ⟨sBs0, hsBs0Len, hmPop⟩
      refine nat_to_str_boxed_fill_wp Γ hpos hsum (by omega) hsBs0Len hmPop fun m2 hm2 => ?_
      have hcapBv : BitVec.ofNat 64 (dlen.toNat + 1) = dlen + 1#64 := by bv_omega
      have hdlenBv : BitVec.ofNat 64 dlen.toNat = dlen := by bv_omega
      have hdecLen : (natDigitsRev valBv.toNat).reverse.length = dlen.toNat := by
        rw [List.length_reverse, hsum]
      have hmemStr : (rtC0Inv rt st1 ⋆
          lcnfObjMem (mkStrObj s (1#32) ((natDigitsRev valBv.toNat).reverse.length + 1)
            (natDigitsRev valBv.toNat).reverse (natDigitsRev valBv.toNat).reverse.length) ⋆
          R) m2 := by
        have hm2' : (cell64 s strHeaderWord ⋆
            cell64 (s + 8#64) (BitVec.ofNat 64 ((natDigitsRev valBv.toNat).reverse.length + 1)) ⋆
            cell64 (s + 16#64)
              (BitVec.ofNat 64 ((natDigitsRev valBv.toNat).reverse.length + 1)) ⋆
            cell64 (s + 24#64) (BitVec.ofNat 64 (natDigitsRev valBv.toNat).reverse.length) ⋆
            bytes (s + 32#64) (natDigitsRev valBv.toNat).reverse ⋆
            bytes (s + 32#64 + BitVec.ofNat 64 (natDigitsRev valBv.toNat).reverse.length) [0] ⋆
            region
              (s + 32#64 + BitVec.ofNat 64 (natDigitsRev valBv.toNat).reverse.length + 1#64)
              (strAllocBytes ((natDigitsRev valBv.toNat).reverse.length + 1) -
                (32 + (natDigitsRev valBv.toNat).reverse.length + 1)) ⋆
            (rtC0Inv rt st1 ⋆ R)) m2 := by
          rw [hdecLen, hcapBv, hdlenBv]
          exact sep_cast hm2 (by ac_rfl)
        exact sep_cast (mkStrObj_mem_of_parts (by simp only [strMaxCap]; omega)
          (Nat.le_refl _) hm2') (by ac_rfl)
      have hcanon : StrCanon (mkStrObj s (1#32) ((natDigitsRev valBv.toNat).reverse.length + 1)
          (natDigitsRev valBv.toNat).reverse (natDigitsRev valBv.toNat).reverse.length) :=
        mkStrObj_canon hs0 hs8 (by decide) (Nat.le_refl _) (by simp only [strMaxCap]; omega)
          (by omega)
      exact hpost s st1 m2 hs0 hs8 hpr1 hrem1 hcanon hmemStr
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJ valBv.toNat (valBv, 0#64, ()) m ⟨rfl, rfl, by simp⟩

public theorem nat_to_str_zero_store_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {rt s : Val i64} {st1 : RtC0State} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    (hm1 : (rtC0Inv rt st1 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (1#64 + 1#64) ⋆
      cell64 (s + 16#64) 2#64 ⋆ cell64 (s + 24#64) 1#64 ⋆ region (s + 32#64) 1 ⋆
      bytes (s + 32#64 + 1#64) [0] ⋆
      region (s + 32#64 + 1#64 + 1#64) (strAllocBytes 2 - (32 + 1 + 1)) ⋆ R) m1)
    (hk : ∀ m2, (rtC0Inv rt st1 ⋆ lcnfObjMem (mkStrObj s 1#32 2 [UInt8.ofNat 48] 1) ⋆ R) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var s, Arg.imm 32, ())) fun p_6 =>
        Expr.let_ (Op.mk (OpCode.trunc 64 8) (Arg.imm (t := i64) 48, ())) fun p_7 =>
        Expr.store (Arg.var p_7.fst) (Arg.var p_6.fst) k) m1 := by
  have ⟨sBs0, hsLen, hsMem⟩ : ∃ sBs0 : List UInt8, sBs0.length = 1 ∧
      (bytes (s + 32#64) sBs0 ⋆
        (rtC0Inv rt st1 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (1#64 + 1#64) ⋆
          cell64 (s + 16#64) 2#64 ⋆ cell64 (s + 24#64) 1#64 ⋆ bytes (s + 32#64 + 1#64) [0] ⋆
          region (s + 32#64 + 1#64 + 1#64) (strAllocBytes 2 - (32 + 1 + 1)) ⋆ R)) m1 := by
    framecalc [-FC.cell64_eq_bytes]
  l4d_lets
  refine ⟨by decide, ?_⟩
  rw [show BitVec.setWidth 8 48 = (48#8 : BitVec 8) from by decide,
    show (32 : BitVec 64) = 32#64 from rfl]
  let b48 : BitVec 8 := 48#8
  have hst := bytes_set_store8_32 (a := s) (i := 0#64) b48 hsMem
    (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, hsLen]; omega) (by rw [hsLen]; omega)
  rw [BitVec.add_zero] at hst; rw [wp_store]; dsimp only [Arg.val_var]
  refine ⟨hst.1, ?_⟩
  have hlist : sBs0.set 0 (UInt8.ofNat b48.toNat) = [UInt8.ofNat 48] := by
    rcases sBs0 with _ | ⟨x0, _ | _⟩ <;> simp at hsLen
    simp [show UInt8.ofNat b48.toNat = UInt8.ofNat 48 from by decide]
  have hm2 := hst.2
  rw [show (0#64 : BitVec 64).toNat = 0 from rfl, hlist] at hm2
  have hcap2 : 2 ≤ strMaxCap := by decide
  refine hk _ ?_
  framecalc [← fc_mkStrObj, -FC.cell64_eq_bytes, -FC.region_open]

public theorem nat_to_str_boxed_wp (Γ : Env)
    (hstr : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt n : Val i64} {st : RtC0State} {m : Mem 64}
    (hlt : (n >>> 1).toNat < 2 ^ 63)
    (hfree :
      let dec := natToDecimalBytes (n >>> 1).toNat
      st.hasFree (strAllocBytes (dec.length + 1)) ∨ strAllocBytes (dec.length + 1) ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ R) m)
    (hpost : ∀ s st' m',
      s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      let dec := natToDecimalBytes (n >>> 1).toNat
      let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
      StrCanon sObj → (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ R) m' → Q (s, ()) m') :
    wp Γ Q X (boxedExpr rt n) m := by
  unfold boxedExpr
  have hsext : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val_imm]
  refine ⟨by decide, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val_var, lift2]
  rw [hsext]
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val_var, Arg.val_imm, liftCmp,
    CmpOp.evalBits, CmpOp.evalBool]
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hz => ?_, fun hnz => ?_⟩
  · have hv0 : (n >>> 1) = 0#64 := by simpa using hz
    have hv0N : (n >>> 1).toNat = 0 := by rw [hv0]; rfl
    have hdec0 : natToDecimalBytes (n >>> 1).toNat = [UInt8.ofNat 48] := by
      rw [hv0N]
      unfold natToDecimalBytes
      simp
    rw [hdec0] at hfree
    dsimp only [List.length_singleton] at hfree
    apply wp_call_of_spec
    apply hstr
    dsimp only [r2bStrAllocCapSpec, vals, Arg.val_var, Arg.val_imm]
    have hbounds : (1 : BitVec 64).toNat < strMaxCap ∧
        (1 : BitVec 64).toNat < (2 : BitVec 64).toNat ∧ (2 : BitVec 64).toNat ≤ strMaxCap := by
      simp only [strMaxCap]; decide
    rw [ite_eq_left hbounds, show ((2 : BitVec 64).toNat) = 2 from rfl]
    refine ⟨st, R, hfree, hm, fun s st1 m1 hs0 hs8 hpr1 hrem1 _ hm1 => ?_⟩
    rw [show (1 : BitVec 64).toNat = 1 from rfl, show (1 : BitVec 64) = 1#64 from rfl] at hm1
    refine nat_to_str_zero_store_wp Γ hm1 fun m2 hstrMem => ?_
    rw [wp_ret]; dsimp only [vals, Arg.val_var]
    have hcanon : StrCanon (mkStrObj s 1#32 2 [UInt8.ofNat 48] 1) :=
      mkStrObj_canon hs0 hs8 (by decide) (by decide) (by decide) (by decide)
    have hgoal := hpost s st1 m2 hs0 hs8 hpr1 hrem1
    dsimp only at hgoal
    rw [hdec0] at hgoal
    exact hgoal hcanon hstrMem
  · have hvNe : (n >>> 1) ≠ 0#64 := by simpa using hnz
    have hvPos : 0 < (n >>> 1).toNat := by bv_omega
    have hdeq : natToDecimalBytes (n >>> 1).toNat = (natDigitsRev (n >>> 1).toNat).reverse := by
      unfold natToDecimalBytes; rw [ite_eq_right (by omega)]
    have hfree' :
        st.hasFree (strAllocBytes ((natDigitsRev (n >>> 1).toNat).length + 1)) ∨
          strAllocBytes ((natDigitsRev (n >>> 1).toNat).length + 1) ≤ st.rem := by
      simpa only [hdeq, List.length_reverse] using hfree
    let decRev := (natDigitsRev (n >>> 1).toNat).reverse
    have hpost' : ∀ s st' m',
        s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        StrCanon (mkStrObj s 1#32 (decRev.length + 1) decRev decRev.length) →
        (rtC0Inv rt st' ⋆
          lcnfObjMem (mkStrObj s 1#32 (decRev.length + 1) decRev decRev.length) ⋆ R) m' →
        Q (s, ()) m' := by
      intro s st' m' hs0 hs8 hpr hrem hcan hm'
      have hcan' : StrCanon (mkStrObj s 1#32 ((natToDecimalBytes (n >>> 1).toNat).length + 1)
          (natToDecimalBytes (n >>> 1).toNat) (natToDecimalBytes (n >>> 1).toNat).length) := by
        simpa only [decRev, ← hdeq] using hcan
      have hm'' : (rtC0Inv rt st' ⋆ lcnfObjMem (mkStrObj s 1#32
          ((natToDecimalBytes (n >>> 1).toNat).length + 1) (natToDecimalBytes (n >>> 1).toNat)
          (natToDecimalBytes (n >>> 1).toNat).length) ⋆ R) m' := by
        simpa only [decRev, ← hdeq] using hm'
      exact hpost s st' m' hs0 hs8 hpr hrem hcan' hm''
    exact nat_to_str_boxed_nonzero_wp Γ hstr hvPos hlt hfree' hm hpost'

/-! ## 2. MPZ Trim, Copy, Div-10, and Reversal Loops -/

public theorem nat_to_str_trim_limbs_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {addr sz : Val i64} {xs : List (BitVec 64)} {m : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hsz : sz.toNat ≤ xs.length) (_hxsLen : xs.length < 2 ^ 64)
    (hm : (array64 (addr + 16#64) xs ⋆ R) m)
    (hk : ∀ cnBv : Val i64,
      cnBv.toNat = trimZeroLimbsLen xs sz.toNat → cnBv.toNat ≤ sz.toNat →
      wp Γ Q X (k cnBv) m) :
    wp Γ Q X (trimLimbsExpr addr sz k) m := by
  unfold trimLimbsExpr
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas xsP mk =>
    match xsP with
    | (curLen, cont, PUnit.unit) =>
      mk = m ∧ curLen.toNat ≤ sz.toNat ∧
      (cont = 0#64 → curLen.toNat = trimZeroLimbsLen xs sz.toNat ∧ meas = 0) ∧
      (cont ≠ 0#64 →
        trimZeroLimbsLen xs curLen.toNat = trimZeroLimbsLen xs sz.toNat ∧
        meas = curLen.toNat + 1)
  apply wp_loop_group Inv
  · intro J meas xsP mk hIH hInv
    rcases xsP with ⟨curLen, cont, ⟨⟩⟩
    rcases hInv with ⟨rfl, hcurLe, h0, hnz⟩
    l4d_lets
    rw [wp_jnz]
    dsimp only [Arg.val_var]
    refine ⟨fun hcontNe => ?_, fun hcontEq0 => ?_⟩
    · have hcNe : cont ≠ 0#64 := by simpa [bne_iff_ne] using hcontNe
      obtain ⟨htrim, hmeas⟩ := hnz hcNe
      refine LeanQbe.T.wp_unroll_group fun Jc hJc => ?_
      l4d_lets
      rw [wp_jnz]
      dsimp only [Arg.val_var]
      refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
      · rw [BitVec.ult, decide_eq_true_eq] at hgt
        have h0eq : (0 : BitVec 64).toNat = 0 := rfl
        rw [h0eq] at hgt
        have hcurPos : 0 < curLen.toNat := hgt
        have hsub1 : (curLen - 1#64).toNat = curLen.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (by rw [show (1#64).toNat = 1 from rfl]; omega))]
          rfl
        have hlt : (curLen - 1#64).toNat < xs.length := by omega
        l4d_lets
        have hld := r2b_c0_load_array64_add16_mul8 (i := curLen - 1#64) hm hlt
        rw [show (16 : BitVec 64) = 16#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
          show (8 : BitVec 64) = 8#64 from rfl]
        refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (xs[(curLen - 1#64).toNat])
          (by simpa [Arg.val_var, lift2] using hld) ?_
        refine LeanQbe.T.wp_unroll_group fun Jc2 hJc2 => ?_
        l4d_lets
        rw [wp_jnz]
        dsimp only [Arg.val_var]
        have hstepEq : trimZeroLimbsLen xs curLen.toNat =
            if xs.getD (curLen.toNat - 1) 0#64 = 0#64
            then trimZeroLimbsLen xs (curLen.toNat - 1) else curLen.toNat := by
          conv => lhs; rw [show curLen.toNat = (curLen.toNat - 1) + 1 from by omega,
            trimZeroLimbsLen.eq_2]
          simp [Nat.sub_add_cancel hcurPos]
        have hgetD : xs.getD (curLen.toNat - 1) 0#64 = xs[(curLen - 1#64).toNat] := by
          simp only [List.getD,
            List.getElem?_eq_getElem (by omega : curLen.toNat - 1 < xs.length),
            Option.getD_some]
          congr 1
          exact hsub1.symm
        refine ⟨fun heq0 => ?_, fun hne0 => ?_⟩
        · have hx0 : xs[(curLen - 1#64).toNat] = 0#64 := by simpa using heq0
          rw [hgetD, hx0, ite_eq_left rfl] at hstepEq
          rw [wp_let]
          dsimp only [Op.wp, vals, Arg.val_var, Arg.val_imm, lift2]
          apply hJc2
          l4d_lets
          rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
          apply hJc
          l4d_lets
          rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
          exact hIH (curLen.toNat - 1 + 1) (curLen - 1#64, cont, ()) mk (by omega)
            ⟨rfl, by omega, fun hbad => absurd hbad hcNe, fun _ =>
              ⟨by rw [hsub1, ← hstepEq, htrim], by rw [hsub1]⟩⟩
        · have hxNe : xs[(curLen - 1#64).toNat] ≠ 0#64 := by simpa using hne0
          rw [hgetD, ite_eq_right hxNe] at hstepEq
          apply hJc2
          l4d_lets
          rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
          apply hJc
          l4d_lets
          rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
          exact hIH 0 (curLen, 0#64, ()) mk (by omega)
            ⟨rfl, hcurLe, fun _ => ⟨by rw [← hstepEq, htrim], rfl⟩, fun hbad => absurd rfl hbad⟩
      · rw [BitVec.ult, decide_eq_false_iff_not] at hle0
        have h0eq : (0 : BitVec 64).toNat = 0 := rfl
        rw [h0eq] at hle0
        have hcur0 : curLen.toNat = 0 := by omega
        have htrim0 : trimZeroLimbsLen xs sz.toNat = 0 := by
          rw [← htrim, hcur0, trimZeroLimbsLen.eq_1]
        apply hJc
        l4d_lets
        rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
        exact hIH 0 (curLen, 0#64, ()) mk (by omega)
          ⟨rfl, hcurLe, fun _ => ⟨by rw [hcur0, htrim0], rfl⟩, fun hbad => absurd rfl hbad⟩
    · have hc0 : cont = 0#64 := by simpa [bne_iff_ne] using hcontEq0
      exact hk curLen (h0 hc0).1 hcurLe
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJ (sz.toNat + 1) (sz, 1#64, ()) m
      ⟨rfl, Nat.le_refl _, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩

public theorem nat_to_str_copy_loop_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {tmp n cnBv : Val i64} {nXs tmpXs0 : List (BitVec 64)} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hcnLe : cnBv.toNat ≤ nXs.length) (htmpLen : tmpXs0.length = cnBv.toNat)
    (_hcnLt : cnBv.toNat < 2 ^ 64)
    (hm : (array64 (tmp + 16#64) tmpXs0 ⋆ array64 (n + 16#64) nXs ⋆ R) m)
    (hk : ∀ tmpXs m', tmpXs.length = cnBv.toNat → tmpXs = List.take cnBv.toNat nXs →
      (array64 (tmp + 16#64) tmpXs ⋆ array64 (n + 16#64) nXs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyLoopExpr tmp n cnBv k) m := by
  unfold copyLoopExpr
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun meas xsP mk =>
    match xsP with
    | (i, PUnit.unit) =>
      ∃ tmpXs : List (BitVec 64),
        meas = cnBv.toNat - i.toNat ∧
        i.toNat ≤ cnBv.toNat ∧
        tmpXs.length = cnBv.toNat ∧
        List.take i.toNat tmpXs = List.take i.toNat nXs ∧
        (array64 (tmp + 16#64) tmpXs ⋆ array64 (n + 16#64) nXs ⋆ R) mk
  apply wp_loop_group Inv
  · intro J meas xsP mk hIH hInv
    rcases xsP with ⟨i, ⟨⟩⟩
    rcases hInv with ⟨tmpXs, hmeas, hiLe, hlen, htake, hmk⟩
    l4d_lets
    rw [wp_jnz]
    dsimp only [Arg.val_var]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hiLt : i.toNat < cnBv.toNat := by simpa [BitVec.ult] using hlt
      l4d_lets
      have hmkN : (array64 (n + 16#64) nXs ⋆ (array64 (tmp + 16#64) tmpXs ⋆ R)) mk :=
        sep_cast hmk (by ac_rfl)
      have hld := r2b_c0_load_array64_add16_mul8 (i := i) hmkN (by omega)
      rw [show (16 : BitVec 64) = 16#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl]
      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (nXs[i.toNat])
        (by simpa [Arg.val_var, lift2] using hld) ?_
      have hmkTmp : (array64 (tmp + 16#64) tmpXs ⋆ (array64 (n + 16#64) nXs ⋆ R)) mk :=
        sep_cast hmk (by ac_rfl)
      have hst := r2b_c0_store_array64_add16_mul8 (i := i) nXs[i.toNat] hmkTmp (by omega)
      rw [wp_store]
      simp only [Arg.val_var]
      refine ⟨hst.1, ?_⟩
      l4d_lets
      rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
      have hadd1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hst2 : (array64 (tmp + 16#64) (tmpXs.set i.toNat nXs[i.toNat]) ⋆
          array64 (n + 16#64) nXs ⋆ R)
          (storeMem mk i64 (tmp + 16#64 + 8#64 * i) nXs[i.toNat]) :=
        sep_cast hst.2 (by ac_rfl)
      refine hIH (cnBv.toNat - (i.toNat + 1)) (i + 1#64, ()) _ (by omega)
        ⟨tmpXs.set i.toNat nXs[i.toNat], by rw [hadd1], by rw [hadd1]; omega, by simp [hlen],
          ?_, hst2⟩
      rw [hadd1,
        list_take_succ_append4 (tmpXs.set i.toNat nXs[i.toNat]) (by omega)
          (by simp only [List.length_set, hlen]; omega),
        list_take_succ_append4 nXs (by omega) (by omega), list_take_set_of_le4 tmpXs _ (by omega)]
      have hsetSelf : (tmpXs.set i.toNat nXs[i.toNat])[i.toNat]'(by simp [hlen]; omega) =
          nXs[i.toNat] :=
        List.getElem_set_self (by rw [List.length_set]; omega)
      simp only [Nat.add_sub_cancel, htake, hsetSelf]
    · have hiEq : i.toNat = cnBv.toNat := by
        have hnot : ¬ (i.toNat < cnBv.toNat) := by simpa [BitVec.ult] using hge
        omega
      rw [hiEq, List.take_of_length_le (Nat.le_of_eq hlen)] at htake
      exact hk tmpXs mk hlen htake hmk
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJ cnBv.toNat (0#64, ()) m ⟨tmpXs0, rfl, Nat.zero_le _, htmpLen, rfl, hm⟩

private theorem nat_to_str_inner_div10_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {tmp curLenBv : Val i64} {tmpXs0 : List (BitVec 64)} {m : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hcurLe : curLenBv.toNat ≤ tmpXs0.length) (_htmpLen : tmpXs0.length < 2 ^ 64)
    (hm : (array64 (tmp + 16#64) tmpXs0 ⋆ R) m)
    (hk : ∀ remBv tmpXs m', remBv.toNat < 10 → tmpXs.length = tmpXs0.length →
      tmpXs.drop curLenBv.toNat = tmpXs0.drop curLenBv.toNat →
      10 * mpzLimbsVal (tmpXs.take curLenBv.toNat) + remBv.toNat =
        mpzLimbsVal (tmpXs0.take curLenBv.toNat) →
      (array64 (tmp + 16#64) tmpXs ⋆ R) m' → wp Γ Q X (k remBv) m') :
    wp Γ Q X (innerDiv10Expr tmp curLenBv k) m := by
  unfold innerDiv10Expr
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas xsP mk =>
    match xsP with
    | (carry, j, PUnit.unit) =>
      ∃ tmpXs : List (BitVec 64),
        meas = j.toNat ∧ carry.toNat < 10 ∧ j.toNat ≤ curLenBv.toNat ∧
        tmpXs.length = tmpXs0.length ∧
        tmpXs.drop curLenBv.toNat = tmpXs0.drop curLenBv.toNat ∧
        mpzLimbsVal (tmpXs.take j.toNat) +
          (2 ^ 64) ^ j.toNat *
            (10 * mpzLimbsVal (List.drop j.toNat (tmpXs.take curLenBv.toNat)) + carry.toNat) =
          mpzLimbsVal (tmpXs0.take curLenBv.toNat) ∧
        (array64 (tmp + 16#64) tmpXs ⋆ R) mk
  apply wp_loop_group Inv
  · intro J meas xsP mk hIH hInv
    rcases xsP with ⟨carry, j, ⟨⟩⟩
    rcases hInv with ⟨tmpXs, hmeas, hcarry, hjLe, hlen, hdropEq, hinv, hmk⟩
    l4d_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
    · rw [BitVec.ult, decide_eq_true_eq] at hgt
      have h0eq : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0eq] at hgt
      have hjPos : 0 < j.toNat := hgt
      have hj1 : (j - 1#64).toNat = j.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
          (by rw [show (1#64).toNat = 1 from rfl]; omega))]
        rfl
      have hlt : (j - 1#64).toNat < tmpXs.length := by omega
      l4d_lets
      have hld := r2b_c0_load_array64_add16_mul8 (i := j - 1#64) hmk hlt
      try rw [show (16 : BitVec 64) = 16#64 from rfl]
      try rw [show (8 : BitVec 64) = 8#64 from rfl]
      try rw [show (1 : BitVec 64) = 1#64 from rfl]
      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (tmpXs[(j - 1#64).toNat])
        (by simpa [Arg.val_var, lift2] using hld) ?_
      repeat rw [wp_let]; dsimp only [Op.wp, vals, Arg.val_var, Arg.val_imm, lift2]
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, ?_⟩
      l4d_lets
      have h32s : (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 := by decide
      try rw [h32s]
      try rw [show (16 : BitVec 64) = 16#64 from rfl]
      try rw [show (8 : BitVec 64) = 8#64 from rfl]
      try rw [show (1 : BitVec 64) = 1#64 from rfl]
      try rw [show (10 : BitVec 64) = 10#64 from rfl]
      try rw [show (4294967295 : BitVec 64) = 4294967295#64 from rfl]
      let w := tmpXs[(j - 1#64).toNat]
      let hiBv := (carry <<< 32) ||| (w >>> 32)
      let q1 := hiBv / 10#64
      let r1 := hiBv % 10#64
      let loBv := (r1 <<< 32) ||| (w &&& 4294967295#64)
      let q2 := loBv / 10#64
      let r2 := loBv % 10#64
      let wNew := (q1 <<< 32) ||| q2
      have hst := r2b_c0_store_array64_add16_mul8 (i := j - 1#64) wNew hmk hlt
      rw [wp_store]; dsimp only [Arg.val_var]
      refine ⟨hst.1, ?_⟩
      rw [wp_jump]; dsimp only [vals, Arg.val_var]
      have hwSplit : w.toNat / 2 ^ 32 < 2 ^ 32 ∧ w.toNat % 2 ^ 32 < 2 ^ 32 ∧
          w.toNat = (w.toNat / 2 ^ 32) * 2 ^ 32 + w.toNat % 2 ^ 32 := by
        have hlt64 := w.isLt; omega
      have hsp := u32_split_div10_step carry.toNat (w.toNat / 2 ^ 32) (w.toNat % 2 ^ 32)
        hcarry hwSplit.1 hwSplit.2.1
      have hhiEq : hiBv.toNat = carry.toNat * 2 ^ 32 + w.toNat / 2 ^ 32 := by
        rw [bv64_pack32_toNat (by omega) (by rw [bv64_ushiftRight32]; exact hwSplit.1),
          bv64_ushiftRight32]
      have hq1Eq : q1.toNat = (carry.toNat * 2 ^ 32 + w.toNat / 2 ^ 32) / 10 := by
        rw [BitVec.toNat_udiv, show (10#64).toNat = 10 from rfl, hhiEq]
      have hr1Eq : r1.toNat = (carry.toNat * 2 ^ 32 + w.toNat / 2 ^ 32) % 10 := by
        rw [BitVec.toNat_umod, show (10#64).toNat = 10 from rfl, hhiEq]
      have hloEq : loBv.toNat = r1.toNat * 2 ^ 32 + w.toNat % 2 ^ 32 := by
        have hr1Lt : r1.toNat < 2 ^ 32 := by rw [hr1Eq]; omega
        rw [bv64_pack32_toNat hr1Lt (by rw [bv64_and_mask32]; exact hwSplit.2.1),
          bv64_and_mask32]
      have hq2Eq : q2.toNat = (r1.toNat * 2 ^ 32 + w.toNat % 2 ^ 32) / 10 := by
        rw [BitVec.toNat_udiv, show (10#64).toNat = 10 from rfl, hloEq]
      have hr2Eq : r2.toNat = (r1.toNat * 2 ^ 32 + w.toNat % 2 ^ 32) % 10 := by
        rw [BitVec.toNat_umod, show (10#64).toNat = 10 from rfl, hloEq]
      have hwNewEq : wNew.toNat = q1.toNat * 2 ^ 32 + q2.toNat := by
        apply bv64_pack32_toNat
        · rw [hq1Eq]; exact hsp.1
        · rw [hq2Eq, hr1Eq]; exact hsp.2.1
      have hstep : carry.toNat * 2 ^ 64 + (tmpXs[j.toNat - 1]'(by omega)).toNat =
          10 * wNew.toNat + r2.toNat := by
        have hweq : tmpXs[j.toNat - 1]'(by omega) = w := by
          dsimp [w]; congr 1; exact hj1.symm
        rw [hweq, hwSplit.2.2, hwNewEq, hq1Eq, hq2Eq, hr2Eq, hr1Eq]
        exact hsp.2.2.2
      have hinvNext := mpz_div10_invariant_step (len := curLenBv.toNat) wNew hjPos hjLe
        (by omega) hstep hinv
      have hsetIdx : tmpXs.set (j.toNat - 1) wNew = tmpXs.set (j - 1#64).toNat wNew := by
        rw [hj1]
      rw [hsetIdx] at hinvNext
      have hdropNext : (tmpXs.set (j - 1#64).toNat wNew).drop curLenBv.toNat =
          tmpXs0.drop curLenBv.toNat := by
        rw [← hdropEq]
        apply List.ext_getElem
        · simp [List.length_drop, List.length_set]
        · intro idx hi1 hi2
          simp only [List.getElem_drop]
          rw [List.getElem_set_ne (by omega)]
      refine hIH (j - 1#64).toNat (r2, j - 1#64, ()) _ (by rw [hj1, hmeas]; omega)
        ⟨tmpXs.set (j - 1#64).toNat wNew, rfl, ?_, by rw [hj1]; omega, by simp [hlen],
          hdropNext, ?_, hst.2⟩
      · rw [hr2Eq, hr1Eq]; exact hsp.2.2.1
      · dsimp only at hinvNext; rw [← hj1] at hinvNext; exact hinvNext
    · rw [BitVec.ult, decide_eq_false_iff_not] at hle0
      have h0eq : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0eq] at hle0
      have hj0 : j.toNat = 0 := by omega
      rw [hj0, List.take_zero, mpzLimbsVal_nil, Nat.pow_zero, Nat.zero_add, Nat.one_mul,
        List.drop_zero] at hinv
      exact hk carry tmpXs mk hcarry hlen hdropEq hinv hmk
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    have hdropEmpty : List.drop curLenBv.toNat (tmpXs0.take curLenBv.toNat) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take_of_le hcurLe]; exact Nat.le_refl _)
    refine hJ curLenBv.toNat (0#64, curLenBv, ()) m ⟨tmpXs0, rfl, by decide, Nat.le_refl _, rfl,
      rfl, ?_, hm⟩
    simp [hdropEmpty, mpzLimbsVal_nil]

public theorem nat_to_str_outer_div_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {tmp buf cnBv : Val i64} {tmpXs0 : List (BitVec 64)}
    {bufBs0 : List UInt8} {m : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
    (hcnPos : 1 ≤ cnBv.toNat) (hcnMax : cnBv.toNat ≤ mpzMaxLimbsNat)
    (htmpLen : tmpXs0.length = cnBv.toNat) (hbufLen : bufBs0.length = 20 * cnBv.toNat)
    (hlastNe : tmpXs0[cnBv.toNat - 1]'(by omega) ≠ 0#64)
    (hm : (array64 (tmp + 16#64) tmpXs0 ⋆ bytes (buf + 24#64) bufBs0 ⋆ R) m)
    (hk : ∀ dlenBv : Val i64, ∀ tmpXs bufBs m',
      let val := mpzLimbsVal (tmpXs0.take cnBv.toNat)
      dlenBv.toNat = (natDigitsRev val).length →
      1 ≤ dlenBv.toNat → dlenBv.toNat ≤ 20 * cnBv.toNat →
      tmpXs.length = cnBv.toNat → bufBs.length = 20 * cnBv.toNat →
      bufBs.take dlenBv.toNat = natDigitsRev val →
      (array64 (tmp + 16#64) tmpXs ⋆ bytes (buf + 24#64) bufBs ⋆ R) m' →
      wp Γ Q X (k dlenBv) m') :
    wp Γ Q X (outerDivExpr tmp buf cnBv (20#64 * cnBv) k) m := by
  unfold outerDivExpr
  let val := mpzLimbsVal (tmpXs0.take cnBv.toNat)
  have hvalPos : 0 < val := mpzLimbsVal_pos_of_last_ne hcnPos (by omega) hlastNe
  have hvalLtPow : val < (2 ^ 64) ^ cnBv.toNat := by
    have hlt := mpzLimbsVal_lt_pow (tmpXs0.take cnBv.toNat)
    rwa [List.length_take_of_le (by omega)] at hlt
  have hpow10 : val < 10 ^ (20 * cnBv.toNat) := by
    have hp := pow_64_lt_pow10_20 hcnPos
    rw [Nat.pow_mul]
    exact Nat.lt_trans hvalLtPow hp
  have hdigMax : (natDigitsRev val).length ≤ 20 * cnBv.toNat := natDigitsRev_length_le hpow10
  have hdigPos : 1 ≤ (natDigitsRev val).length := natDigitsRev_length_pos hvalPos
  have hmaxProd : (20#64 * cnBv).toNat = 20 * cnBv.toNat := by
    rw [BitVec.toNat_mul, show (20#64).toNat = 20 from rfl,
      Nat.mod_eq_of_lt (by unfold mpzMaxLimbsNat at hcnMax; omega)]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas xsP mk =>
    match xsP with
    | (dlen, curLen, PUnit.unit) =>
      ∃ (tmpXs : List (BitVec 64)) (bufBs : List UInt8),
        let V := mpzLimbsVal (tmpXs.take curLen.toNat)
        meas = V ∧
        curLen.toNat ≤ cnBv.toNat ∧
        tmpXs.length = cnBv.toNat ∧
        bufBs.length = 20 * cnBv.toNat ∧
        dlen.toNat ≤ (natDigitsRev val).length ∧
        (0 < curLen.toNat →
          ∃ h : curLen.toNat - 1 < tmpXs.length, tmpXs[curLen.toNat - 1]'h ≠ 0#64) ∧
        bufBs.take dlen.toNat = (natDigitsRev val).take dlen.toNat ∧
        (natDigitsRev val).take dlen.toNat ++ natDigitsRev V = natDigitsRev val ∧
        (array64 (tmp + 16#64) tmpXs ⋆ bytes (buf + 24#64) bufBs ⋆ R) mk
  apply wp_loop_group Inv
  · intro J meas xsP mk hIH hInv
    rcases xsP with ⟨dlen, curLen, ⟨⟩⟩
    rcases hInv with ⟨tmpXs, bufBs, hmeas, hcurLe, htmpL, hbufL, hdlenLe, hnz, hpref, hcat, hmk⟩
    l4d_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
    · rw [BitVec.ult, decide_eq_true_eq] at hgt
      have h0eq : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0eq] at hgt
      have hcurPos : 0 < curLen.toNat := hgt
      obtain ⟨_hltCur, hlastCur⟩ := hnz hcurPos
      have hVpos : 0 < mpzLimbsVal (tmpXs.take curLen.toNat) :=
        mpzLimbsVal_pos_of_last_ne hcurPos (by omega) hlastCur
      have hmkT : (array64 (tmp + 16#64) tmpXs ⋆ (bytes (buf + 24#64) bufBs ⋆ R)) mk :=
        sep_cast hmk (by ac_rfl)
      refine nat_to_str_inner_div10_wp Γ (by omega) (by unfold mpzMaxLimbsNat at hcnMax; omega)
        hmkT fun remBv tmpXs1 m1 hremLt htmp1L _ hdivEq hm1 => ?_
      refine LeanQbe.T.wp_unroll_group fun Jafter hJafter => ?_
      l4d_lets
      rw [wp_jnz]; dsimp only [Arg.val_var]
      have hdlenLt : dlen.toNat < (natDigitsRev val).length := by
        have hvp : 1 ≤ (natDigitsRev (mpzLimbsVal (tmpXs.take curLen.toNat))).length :=
          natDigitsRev_length_pos hVpos
        have hlenSum := congrArg List.length hcat
        rw [List.length_append, List.length_take_of_le hdlenLe] at hlenSum
        omega
      have hultTrue : BitVec.ult dlen (20#64 * cnBv) = true := by
        rw [BitVec.ult, decide_eq_true_eq, hmaxProd]
        omega
      refine ⟨fun _ => ?_, fun hbad => by simp [hultTrue] at hbad⟩
      l4d_lets
      refine ⟨by decide, ?_⟩
      rw [show (24 : BitVec 64) = 24#64 from rfl, show (48 : BitVec 64) = 48#64 from rfl,
        show (1 : BitVec 64) = 1#64 from rfl]
      have hmB : (bytes (buf + 24#64) bufBs ⋆ (array64 (tmp + 16#64) tmpXs1 ⋆ R)) m1 :=
        sep_cast hm1 (by ac_rfl)
      have hst := bytes_set_store8 (a := buf) (i := dlen) (48#64 + remBv) hmB
        (by rw [hbufL]; omega) (by unfold mpzMaxLimbsNat at hcnMax; omega)
      rw [wp_store]; dsimp only [Arg.val_var]
      refine ⟨hst.1, ?_⟩
      l4d_lets
      rw [wp_jump]; apply hJafter; l4d_lets
      rw [← BitVec.truncate_eq_setWidth]
      have hm2 : (array64 (tmp + 16#64) tmpXs1 ⋆
          (bytes (buf + 24#64)
            (bufBs.set dlen.toNat (UInt8.ofNat (BitVec.truncate 8 (48#64 + remBv)).toNat)) ⋆ R))
          (storeMem m1 i8 (buf + 24#64 + dlen) (BitVec.truncate 8 (48#64 + remBv))) :=
        sep_cast hst.2 (by ac_rfl)
      change wp Γ Q X (trimLimbsExpr tmp curLen
        (fun cnNext => Expr.jump J (Arg.var (dlen + 1#64), Arg.var cnNext, ()))) _
      refine nat_to_str_trim_limbs_wp Γ (Q := Q) (X := X)
        (k := fun cnNext => Expr.jump J (Arg.var (dlen + 1#64), Arg.var cnNext, ()))
        (xs := tmpXs1) (sz := curLen) (by omega)
        (by unfold mpzMaxLimbsNat at hcnMax; omega) hm2 fun cnNext hcnNextEq hcnNextLe => ?_
      have hdivExit := mpz_div10_exit_eq hremLt hdivEq
      have htrimVal : mpzLimbsVal (tmpXs1.take cnNext.toNat) =
          mpzLimbsVal (tmpXs.take curLen.toNat) / 10 := by
        rw [hcnNextEq, trimZeroLimbsLen_val, hdivExit.2]
      have hdigStep := natDigitsRev_take_step hVpos hcat hdlenLt
      have hadd1 : (dlen + 1#64).toNat = dlen.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold mpzMaxLimbsNat at hcnMax; omega)]
      have hbyteEq : UInt8.ofNat (BitVec.truncate 8 (48#64 + remBv)).toNat =
          UInt8.ofNat (48 + mpzLimbsVal (tmpXs.take curLen.toNat) % 10) := by
        have hlt256 : (48#64 + remBv).toNat = 48 + remBv.toNat := by
          rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hlt256,
          Nat.mod_eq_of_lt (by omega), hdivExit.1]
      let bufBs2 := bufBs.set dlen.toNat (UInt8.ofNat (BitVec.truncate 8 (48#64 + remBv)).toNat)
      have hbuf2L : bufBs2.length = 20 * cnBv.toNat := by simp [bufBs2, hbufL]
      have hpref2 : bufBs2.take (dlen + 1#64).toNat =
          (natDigitsRev val).take (dlen + 1#64).toNat := by
        rw [hadd1, list_take_succ_append4 bufBs2 (by omega) (by rw [hbuf2L]; omega),
          list_take_succ_append4 (natDigitsRev val) (by omega) (by omega),
          list_take_set_of_le4 bufBs _ (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [hpref]
        have hgetSelf : bufBs2[dlen.toNat]'(by omega) =
            UInt8.ofNat (BitVec.truncate 8 (48#64 + remBv)).toNat :=
          List.getElem_set_self (by rw [List.length_set]; omega)
        simp only [hgetSelf, hbyteEq, hdigStep.1]
      have hcat2 : (natDigitsRev val).take (dlen + 1#64).toNat ++
          natDigitsRev (mpzLimbsVal (tmpXs1.take cnNext.toNat)) = natDigitsRev val := by
        rw [hadd1, htrimVal]
        exact hdigStep.2
      have hVlt : mpzLimbsVal (tmpXs1.take cnNext.toNat) < meas := by
        rw [htrimVal, hmeas]
        exact Nat.div_lt_self hVpos (by decide : 1 < 10)
      refine hIH _ (dlen + 1#64, cnNext, ()) _ hVlt
        ⟨tmpXs1, bufBs2, rfl, by omega, by omega, hbuf2L, by rw [hadd1]; omega, ?_, hpref2,
          hcat2, by dsimp only [bufBs2]; exact sep_cast hm2 (by ac_rfl)⟩
      intro hposNext
      have htrPos : 0 < trimZeroLimbsLen tmpXs1 curLen.toNat := by omega
      have hlast := trimZeroLimbsLen_last_ne tmpXs1 curLen.toNat (by omega) htrPos hcnNextEq
      exact ⟨by omega, hlast.2.2.2⟩
    · rw [BitVec.ult, decide_eq_false_iff_not] at hle0
      have h0eq : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0eq] at hle0
      have hcur0 : curLen.toNat = 0 := by omega
      rw [hcur0, List.take_zero, mpzLimbsVal_nil, natDigitsRev_zero, List.append_nil] at hcat
      have hdlenEq : dlen.toNat = (natDigitsRev val).length := by
        have hlenCat := congrArg List.length hcat
        rw [List.length_take_of_le hdlenLe] at hlenCat
        exact hlenCat
      rw [hcat] at hpref
      exact hk dlen tmpXs bufBs mk hdlenEq (by omega) (by omega) htmpL hbufL hpref hmk
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    refine hJ val (0#64, cnBv, ()) m ⟨tmpXs0, bufBs0, rfl, Nat.le_refl _, htmpLen, hbufLen,
      Nat.zero_le _, fun _ => ⟨by omega, hlastNe⟩, by simp, by simp [val], hm⟩

public theorem nat_to_str_rev_loop_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop} {buf s dlenBv : Val i64} {bufBs sBs0 : List UInt8} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hdlenPos : 1 ≤ dlenBv.toNat) (hdlenBuf : dlenBv.toNat ≤ bufBs.length)
    (hbufFit : bufBs.length ≤ 2 ^ 64) (hsLen : sBs0.length = dlenBv.toNat)
    (hm : (bytes (buf + 24#64) bufBs ⋆ bytes (s + 32#64) sBs0 ⋆ R) m)
    (hk : ∀ m', (bytes (buf + 24#64) bufBs ⋆
        bytes (s + 32#64) (bufBs.take dlenBv.toNat).reverse ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (revLoopExpr buf s dlenBv k) m := by
  unfold revLoopExpr
  let rev := (bufBs.take dlenBv.toNat).reverse
  have hrevL : rev.length = dlenBv.toNat := by
    dsimp [rev]; rw [List.length_reverse, List.length_take_of_le hdlenBuf]
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun meas xsP mk =>
    match xsP with
    | (idx, PUnit.unit) =>
      ∃ sBs : List UInt8,
        meas = dlenBv.toNat - idx.toNat ∧
        idx.toNat ≤ dlenBv.toNat ∧
        sBs.length = dlenBv.toNat ∧
        sBs.take idx.toNat = rev.take idx.toNat ∧
        (bytes (buf + 24#64) bufBs ⋆ bytes (s + 32#64) sBs ⋆ R) mk
  apply wp_loop_group Inv
  · intro J meas xsP mk hIH hInv
    rcases xsP with ⟨idx, ⟨⟩⟩
    rcases hInv with ⟨sBs, hmeas, hidxLe, hsL, htake, hmk⟩
    l4d_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · rw [BitVec.ult, decide_eq_true_eq] at hlt
      have hiLt : idx.toNat < dlenBv.toNat := hlt
      l4d_lets
      rw [show (24 : BitVec 64) = 24#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
        show (32 : BitVec 64) = 32#64 from rfl]
      have hsrcSub : (dlenBv - 1#64 - idx).toNat = dlenBv.toNat - 1 - idx.toNat := by
        have h1 : (dlenBv - 1#64).toNat = dlenBv.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (by rw [show (1#64).toNat = 1 from rfl]; omega))]
          rfl
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; omega)), h1]
      have hmkB : (bytes (buf + 24#64) bufBs ⋆ (bytes (s + 32#64) sBs ⋆ R)) mk := by
        framecalc using hmk
      have hld := r2_load_bytes_bv (a := buf + 24#64) (i := dlenBv - 1#64 - idx) hmkB
        (by rw [hsrcSub]; omega) hbufFit
      refine FC.C0Stepper.wp_load_of _ _ _ i8 _ _ _
        (BitVec.ofNat 8 (bufBs[(dlenBv - 1#64 - idx).toNat]).toNat)
        (by simpa [Arg.val_var, lift2] using hld) ?_
      l4d_lets
      let bV := BitVec.ofNat 8 (bufBs[(dlenBv - 1#64 - idx).toNat]).toNat
      have hmS : (bytes (s + 32#64) sBs ⋆ (bytes (buf + 24#64) bufBs ⋆ R)) mk := by
        framecalc using hmk
      have hst := bytes_set_store8_32 (a := s) (i := idx) bV hmS
        (by rw [hsL]; exact hiLt) (by omega)
      rw [wp_store]; dsimp only [Arg.val_var]
      refine ⟨hst.1, ?_⟩
      l4d_lets
      rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
      have hadd1 : (idx + 1#64).toNat = idx.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (bytes (buf + 24#64) bufBs ⋆
          bytes (s + 32#64) (sBs.set idx.toNat (UInt8.ofNat bV.toNat)) ⋆ R)
          (storeMem mk i8 (s + 32#64 + idx) bV) := by
        have hst2 := hst.2
        framecalc using hst2
      refine hIH (dlenBv.toNat - (idx.toNat + 1)) (idx + 1#64, ()) _ (by omega)
        ⟨sBs.set idx.toNat (UInt8.ofNat bV.toNat), by rw [hadd1], by rw [hadd1]; omega,
          by simp [hsL], ?_, hm2⟩
      rw [hadd1,
        list_take_succ_append4 (sBs.set idx.toNat (UInt8.ofNat bV.toNat)) (by omega)
          (by simp [hsL]; omega),
        list_take_succ_append4 rev (by omega) (by rw [hrevL]; exact hiLt),
        list_take_set_of_le4 sBs _ (by omega)]
      have hsetSelf :
          (sBs.set idx.toNat (UInt8.ofNat bV.toNat))[idx.toNat]'(by simp [hsL]; omega) =
            UInt8.ofNat bV.toNat :=
        List.getElem_set_self (by rw [List.length_set]; omega)
      have hbEq : UInt8.ofNat bV.toNat = bufBs[(dlenBv - 1#64 - idx).toNat] := by
        have h1 : bV.toNat = (bufBs[(dlenBv - 1#64 - idx).toNat]).toNat := by
          dsimp [bV]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
        rw [h1]
        exact UInt8.ofNat_toNat
      have hrevGet : rev[idx.toNat]'(by rw [hrevL]; exact hiLt) =
          bufBs[(dlenBv - 1#64 - idx).toNat] := by
        dsimp [rev]
        rw [List.getElem_reverse
          (by rw [List.length_reverse, List.length_take_of_le hdlenBuf]; exact hiLt)]
        rw [List.getElem_take]
        congr 1
        rw [List.length_take_of_le hdlenBuf]
        have := dlenBv.isLt
        omega
      simp only [Nat.add_sub_cancel]
      rw [htake, hsetSelf, hbEq, hrevGet]
    · rw [BitVec.ult, decide_eq_false_iff_not] at hge
      have hiEq : idx.toNat = dlenBv.toNat := by
        have hnot : ¬ (idx.toNat < dlenBv.toNat) := hge
        omega
      have hsEq : sBs = rev := by
        have heq := htake
        rw [hiEq, List.take_of_length_le (Nat.le_of_eq hsL),
          List.take_of_length_le (Nat.le_of_eq hrevL)] at heq
        exact heq
      rw [hsEq] at hmk
      exact hk mk hmk
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJ dlenBv.toNat (0#64, ()) m ⟨sBs0, rfl, Nat.zero_le _, hsLen, by simp, hm⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
