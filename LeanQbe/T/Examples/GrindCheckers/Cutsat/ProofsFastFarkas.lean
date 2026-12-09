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
# FrameCalc WP Proofs for `lia_farkas_fast` & `lia_dvdcomb_fast`
(`GrindCheckers.Cutsat.ProofsFastFarkas`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `lia_farkas_fast_wp`
- `lia_dvdcomb_fast_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. `acc128` Array Evaluation & Slice Lemmas -/

/-- Semantic integer value of an `nVars + 1`-slot 128-bit accumulator array under `ctx`. -/
@[expose] public def acc128Eval (ctx : Context) (as : List (BitVec 64)) (nVars : Nat) : Int :=
  acc128Val as 0 + dotEval ctx ((List.range nVars).map fun v => acc128Val as (v + 1))

private theorem acc128Val_of_zero_slice (as : List (BitVec 64)) (s : Nat)
    (h0 : as.getD (4 * s) 0#64 = 0#64) (h1 : as.getD (4 * s + 1) 0#64 = 0#64)
    (h2 : as.getD (4 * s + 2) 0#64 = 0#64) (h3 : as.getD (4 * s + 3) 0#64 = 0#64) :
    acc128Val as s = 0 := by
  unfold acc128Val acc128Pos acc128Neg
  rw [h0, h1, h2, h3]
  rfl

public theorem acc128Eval_zero (ctx : Context) (as : List (BitVec 64)) (nVars : Nat)
    (hz : ∀ k, k < 4 * (nVars + 1) → as.getD k 0#64 = 0#64) :
    acc128Eval ctx as nVars = 0 := by
  unfold acc128Eval
  have h0 : acc128Val as 0 = 0 :=
    acc128Val_of_zero_slice as 0 (hz 0 (by omega)) (hz 1 (by omega))
      (hz 2 (by omega)) (hz 3 (by omega))
  have hd : dotEval ctx ((List.range nVars).map fun v => acc128Val as (v + 1)) = 0 := by
    apply dotEval_zero_of_forall
    intro v hv
    simp only [List.length_map, List.length_range] at hv
    simp only [List.getElem_map, List.getElem_range]
    exact acc128Val_of_zero_slice as (v + 1) (hz (4 * (v + 1)) (by omega))
      (hz (4 * (v + 1) + 1) (by omega)) (hz (4 * (v + 1) + 2) (by omega))
      (hz (4 * (v + 1) + 3) (by omega))
  rw [h0, hd]; rfl

public theorem acc128Val_slice_take (as : List (BitVec 64)) (s : Nat)
    (hbnd : 4 * s + 4 ≤ as.length) :
    acc128Val ((as.drop (4 * s)).take 4) 0 = acc128Val as s := by
  unfold acc128Val acc128Pos acc128Neg
  have hget : ∀ k, k < 4 → ((as.drop (4 * s)).take 4).getD k 0#64 = as.getD (4 * s + k) 0#64 := by
    intro k hk
    have hlt2 : 4 * s + k < as.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hk, List.getElem?_drop]
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  simp only [Nat.mul_zero, Nat.zero_add, h0, hget 1 (by omega),
    hget 2 (by omega), hget 3 (by omega)]

private theorem acc128Val_replace_self (as slot : List (BitVec 64)) (s : Nat)
    (hbnd : 4 * s + 4 ≤ as.length) (hslen : slot.length = 4) :
    acc128Val (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)) s = acc128Val slot 0 := by
  unfold acc128Val acc128Pos acc128Neg
  have hget : ∀ k, k < 4 →
      (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).getD (4 * s + k) 0#64 = slot.getD k 0#64 :=
        by
    intro k hk
    have ht : (as.take (4 * s)).length = 4 * s := List.length_take_of_le (by omega)
    have hlt1 : 4 * s + k < (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).length := by
      simp [ht, hslen]; omega
    have hlt2 : k < slot.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem hlt2, Option.getD_some]
    rw [List.getElem_append_left (by simp [ht, hslen]; omega),
      List.getElem_append_right (by omega)]
    simp [ht]
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  simp only [Nat.mul_zero, Nat.zero_add, h0, hget 1 (by omega),
    hget 2 (by omega), hget 3 (by omega)]

private theorem acc128Val_replace_other (as slot : List (BitVec 64)) (s s' : Nat)
    (hbnd : 4 * s + 4 ≤ as.length) (hslen : slot.length = 4) (hne : s' ≠ s) :
    acc128Val (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)) s' = acc128Val as s' := by
  unfold acc128Val acc128Pos acc128Neg
  have ht : (as.take (4 * s)).length = 4 * s := List.length_take_of_le (by omega)
  have htot : (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).length = as.length := by
    simp [ht, hslen]; omega
  have hget : ∀ k, k < 4 →
      (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).getD (4 * s' + k) 0#64 =
        as.getD (4 * s' + k) 0#64 := by
    intro k hk
    by_cases hlt : 4 * s' + k < as.length
    · have hlt' : 4 * s' + k < (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem hlt', Option.getD_some]
      by_cases hleft : s' < s
      · rw [List.getElem_append_left (by simp [ht, hslen]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [ht, hslen]; omega), List.getElem_drop]
        congr 1; simp [ht, hslen]; omega
    · have hge1 : (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).length ≤ 4 * s' + k := by omega
      have hge2 : as.length ≤ 4 * s' + k := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  simp only [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

public theorem acc128Eval_add_mul (ctx : Context) (as as' : List (BitVec 64))
    (f : Fact) (w : Int) (nVars : Nat) (hfLen : f.coeffs.length = nVars)
    (h0 : acc128Val as' 0 = acc128Val as 0 + w * f.const)
    (hv : ∀ v, v < nVars → acc128Val as' (v + 1) = acc128Val as (v + 1) + w * f.coeffs.getD v 0) :
    acc128Eval ctx as' nVars = acc128Eval ctx as nVars + w * f.eval ctx := by
  unfold acc128Eval Fact.eval
  have hdot : dotEval ctx ((List.range nVars).map fun v => acc128Val as' (v + 1)) =
      dotEval ctx ((List.range nVars).map fun v =>
        acc128Val as (v + 1)) + w * dotEval ctx f.coeffs := by
    apply dotEval_add_mul ctx w
      ((List.range nVars).map fun v => acc128Val as (v + 1)) f.coeffs
      ((List.range nVars).map fun v => acc128Val as' (v + 1))
      (by simp [hfLen]) (by simp [hfLen])
    intro v hvLt
    have hvN : v < nVars := hfLen ▸ hvLt
    simp only [List.getElem_map, List.getElem_range]
    have hget : f.coeffs.getD v 0 = f.coeffs[v]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show v < f.coeffs.length by omega]
    rw [← hget]
    exact hv v hvN
  rw [h0, hdot, Int.mul_add]
  omega

public theorem acc128Eval_eq_fact (ctx : Context) (as fs : List (BitVec 64))
    (nVars stride idx : Nat)
    (h0 : (fs.getD (idx * stride + 2) 0#64).toInt = acc128Val as 0)
    (hv : ∀ v, v < nVars → (fs.getD (idx * stride + 3 + v) 0#64).toInt = acc128Val as (v + 1)) :
    (decodeFastFact fs nVars stride idx).eval ctx = acc128Eval ctx as nVars := by
  unfold Fact.eval decodeFastFact acc128Eval
  dsimp only
  rw [h0]
  congr 1
  apply dotEval_ext ctx _ _ (by simp)
  intro v hvLt
  simp only [List.length_map, List.length_range] at hvLt
  simp only [List.getElem_map, List.getElem_range]
  exact hv v hvLt

public theorem acc128Eval_dvd_mod_fact (ctx : Context) (as fs : List (BitVec 64))
    (nVars stride idx : Nat) (d : Int)
    (h0 : (fs.getD (idx * stride + 2) 0#64).toInt = (acc128Val as 0).emod d)
    (hv : ∀ v, v < nVars →
      (fs.getD (idx * stride + 3 + v) 0#64).toInt = (acc128Val as (v + 1)).emod d)
    (hdvd : d ∣ acc128Eval ctx as nVars) :
    d ∣ (decodeFastFact fs nVars stride idx).eval ctx := by
  have heq : (decodeFastFact fs nVars stride idx).eval ctx =
      acc128Eval ctx as nVars +
        ((decodeFastFact fs nVars stride idx).eval ctx - acc128Eval ctx as nVars) := by omega
  rw [heq]
  apply Int.dvd_add hdvd
  unfold Fact.eval decodeFastFact acc128Eval
  dsimp only
  have hsub : ((fs.getD (idx * stride + 2) 0#64).toInt +
      dotEval ctx ((List.range nVars).map fun v => (fs.getD (idx * stride + 3 + v) 0#64).toInt)) -
      (acc128Val as 0 + dotEval ctx ((List.range nVars).map fun v => acc128Val as (v + 1))) =
      ((fs.getD (idx * stride + 2) 0#64).toInt - acc128Val as 0) +
      (dotEval ctx ((List.range nVars).map fun v => (fs.getD (idx * stride + 3 + v) 0#64).toInt) -
       dotEval ctx ((List.range nVars).map fun v => acc128Val as (v + 1))) := by omega
  rw [hsub]
  apply Int.dvd_add
  · rw [h0]
    have hq := Int.mul_ediv_add_emod (acc128Val as 0) d
    refine ⟨-(acc128Val as 0 / d), ?_⟩
    change (acc128Val as 0 % d) - acc128Val as 0 = d * -(acc128Val as 0 / d)
    rw [Int.mul_neg]; omega
  · apply dotEval_dvd_sub ctx d _ _ (by simp)
    intro v hvLt
    simp only [List.length_map, List.length_range] at hvLt
    simp only [List.getElem_map, List.getElem_range, hv v hvLt]
    have hq := Int.mul_ediv_add_emod (acc128Val as (v + 1)) d
    refine ⟨-(acc128Val as (v + 1) / d), ?_⟩
    change (acc128Val as (v + 1) % d) - acc128Val as (v + 1) = d * -(acc128Val as (v + 1) / d)
    rw [Int.mul_neg]; omega

/-! ## 2. Shared Accumulator Loop Helper Lemmas -/

public theorem acc128_zero_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {acc : BitVec 64} {asZ : List (BitVec 64)} {R : Mem 64 → Prop} {mZ : Mem 64}
    {z : BitVec 64} {Jz : Cont [i64]}
    (hzLt : z.toNat < asZ.length)
    (hmZ : (array64 acc asZ ⋆ R) mZ)
    (hNext : ∀ mZ1, (array64 acc (asZ.set z.toNat 0#64) ⋆ R) mZ1 → Jz (z + 1#64, ()) mZ1) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var z, Arg.imm 8, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var p2.fst, ()) } fun p3 =>
      Expr.store (Arg.imm (t := i64) 0) (Arg.var p3.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var z, Arg.imm 1, ()) } fun p4 =>
      Expr.jump Jz (Arg.var p4.fst, ()))) mZ := by
  have hmax : asZ.length ≤ 2 ^ 61 := array64_length_le_pow61 hmZ
  have h8 : (z * 8#64).toNat / 8 = z.toNat := by bv_omega
  sym =>
    fsteps
    · tactic =>
        rename_i mZ1 pkZ pkZEq hpkZ hmZ1
        rw [pkZEq, h8] at hmZ1
        exact hmZ1

public theorem acc128_mul_add_slot_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {facts acc : BitVec 64} {fs asS : List (BitVec 64)} {R : Mem 64 → Prop} {mS : Mem 64}
    {nVars stride id : Nat} {fbase w s : BitVec 64} {Js : Cont [i64]}
    (_hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hasLen : asS.length = 4 * (nVars + 1) + 4)
    (hfbaseEq : fbase.toNat = id * stride) (hfbaseBnd : id * stride + stride ≤ fs.length)
    (hsLt : s.toNat < nVars + 1)
    (hmS : (array64 facts fs ⋆ array64 acc asS ⋆ R) mS)
    (hFail : ∀ as' m', as'.length = asS.length →
      (array64 facts fs ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hNext : ∀ as' m', as'.length = asS.length →
      (array64 facts fs ⋆ array64 acc as' ⋆ R) m' →
      acc128Val as' s.toNat =
        acc128Val asS s.toNat + w.toInt * (fs.getD (id * stride + 2 + s.toNat) 0#64).toInt →
      (∀ s', s' ≠ s.toNat → acc128Val as' s' = acc128Val asS s') →
      Js (s + 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 4, Arg.var s, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var acc, Arg.var p3.fst, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var fbase, Arg.imm 2, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p5.fst, Arg.var s, ()) } fun p6 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p6.fst, Arg.imm 8, ()) } fun p7 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var p7.fst, ()) } fun p8 =>
      Expr.load i64 (Arg.var p8.fst) fun ld =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add" (Arg.var p4.fst,
        Arg.var w, Arg.var ld, ()) fun p9 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var p9.fst, Arg.imm 0, ()) } fun p10 =>
      Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var s, Arg.imm 1, ()) } fun p11 =>
      Expr.jump Js (Arg.var p11.fst, ()))) mS := by
  have hfsMax : fs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (by framecalc : (array64 facts fs ⋆ (array64 acc asS ⋆ R)) mS)
  have hpos8 : ((fbase + 2#64 + s) * 8#64).toNat / 8 = id * stride + 2 + s.toNat := by bv_omega
  have h4s8 : ((4 : BitVec 64) * s) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (4 * s.toNat)) := by
    apply BitVec.eq_of_toNat_eq; bv_omega
  sym =>
    fsteps
    · tactic =>
        apply wp_call_of_spec
        apply hMulAdd
        dsimp only [liaAcc128MulAddSpec, vals, Tup.map]; simp only [arg_val_var]
        have hslice := array64_slice_out acc asS (4 * s.toNat) 4 (by omega)
        have hmSplit : (array64 (acc + ((4 : BitVec 64) * s) * (8 : BitVec 64)) ((asS.drop (4 *
          s.toNat)).take 4) ⋆
            (array64 acc (asS.take (4 * s.toNat)) ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat + 4))) (asS.drop (4 * s.toNat + 4)) ⋆
              array64 facts fs ⋆ R)) mS := by
          rw [h4s8]
          have hm1 : (array64 acc asS ⋆ (array64 facts fs ⋆ R)) mS := by framecalc
          rw [hslice] at hm1
          clear hmS
          framecalc
        refine ⟨(asS.drop (4 * s.toNat)).take 4, _, by simp; omega, hmSplit, ?_⟩
        intro ret slot' m' hret hslotLen hm' hok
        let as' := asS.take (4 * s.toNat) ++ slot' ++ asS.drop (4 * s.toNat + 4)
        have has'Len : as'.length = asS.length := by
          simp [as', List.length_take_of_le (show 4 * s.toNat ≤ asS.length by
            omega), hslotLen]; omega
        have hmRe : (array64 facts fs ⋆ array64 acc as' ⋆ R) m' := by
          rw [h4s8] at hm'
          have h1 : ((array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat))) slot' ⋆
              (array64 acc (asS.take (4 * s.toNat)) ⋆
                array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat + 4))) (asS.drop (4 * s.toNat +
                  4)))) ⋆
              (array64 facts fs ⋆ R)) m' := by framecalc
          rw [array64_slice_in acc asS slot' (4 * s.toNat) 4 (by omega) hslotLen] at h1
          clear hm'
          framecalc
        change (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 ret 0#64 = true → _) ∧
               (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 ret 0#64 = false → _)
        constructor
        · intro _
          exact hFail as' m' has'Len hmRe
        · intro hne
          have hret1 : ret = 1#64 := by
            have hne0 : ret ≠ 0#64 := by
              intro h0; subst h0; simp [liftCmp, CmpOp.evalBits] at hne
            rcases hret with rfl | rfl
            · exact absurd rfl hne0
            · rfl
          have hval := hok hret1
          rw [acc128Val_slice_take asS s.toNat (by omega)] at hval
          have hval' : acc128Val as' s.toNat =
              acc128Val asS s.toNat + w.toInt * (fs.getD (id * stride + 2 + s.toNat) 0#64).toInt :=
                by
            rw [acc128Val_replace_self asS slot' s.toNat (by omega) hslotLen, hval]
            have hld : fs[((fbase + 2#64 + s) * 8#64).toNat / 8]'(by omega) =
                fs.getD (id * stride + 2 + s.toNat) 0#64 := by
              have hlt : id * stride + 2 + s.toNat < fs.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              congr 1
            rw [hld]
          change Js (s + 1#64, ()) m'
          exact hNext as' m' has'Len hmRe hval' (fun s' hs' =>
            acc128Val_replace_other asS slot' s.toNat s' (by omega) hslotLen hs')

public theorem acc128_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {acc : BitVec 64} {as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {nVars : Nat} {nslotsBv : BitVec 64} {K : Expr Val Cont [i64]}
    (hnvLe : nVars ≤ 65536) (hasLen : as.length = 4 * (nVars + 1) + 4)
    (hnslots : nslotsBv.toNat = nVars + 1) (hm : (array64 acc as ⋆ R) m)
    (hDone : ∀ (asZ : List (BitVec 64)) (mZ : Mem 64),
      asZ.length = as.length → (array64 acc asZ ⋆ R) mZ →
      (∀ u, u < 4 * (nVars + 1) → asZ.getD u 0#64 = 0#64) → wp Γ Q X K mZ) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jz => Blocks.cons (fun pz =>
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
            Expr.jump Jz.fst (Arg.var p3.fst, ()))) K) Blocks.nil)
        fun Jz => Expr.jump Jz.fst (Arg.imm 0, ())) m := by
  have h4nslots : (4#64 * nslotsBv).toNat = 4 * (nVars + 1) := by
    rw [BitVec.toNat_mul, hnslots]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  let I_z : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨z, ()⟩ mZ =>
    ∃ asZ : List (BitVec 64), asZ.length = as.length ∧ (array64 acc asZ ⋆ R) mZ ∧
      z.toNat ≤ 4 * (nVars + 1) ∧ ∀ u, u < z.toNat → asZ.getD u 0#64 = 0#64
  refine wp_while_record_mem id (fun p => 4 * (nVars + 1) - p.1.toNat) I_z
    (fun Jz hJz => hJz (0#64, ()) m
      ⟨as, rfl, hm, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jz ⟨z, ⟨⟩⟩ mZ ⟨asZ, hasZLen, hmZ, hzLe, hz0⟩ hZRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := z) (b := 4#64 * nslotsBv) (fun hzLt0 => ?_) (fun hzGe0 => ?_)
  · have hzLt : z.toNat < 4 * (nVars + 1) := by rwa [h4nslots] at hzLt0
    have hz1 : (z + 1#64).toNat = z.toNat + 1 := bv64_add1_toNat z (by omega)
    refine acc128_zero_step (R := R) (z := z) (by omega) hmZ fun m' hm' =>
      hZRec (z + 1#64, ()) m' (Nat.sub_lt_sub_left hzLt (hz1 ▸ Nat.lt_succ_self _))
        ⟨asZ.set z.toNat 0#64, by simp [hasZLen], hm', hz1 ▸ hzLt, fun u hu => ?_⟩
    rw [hz1] at hu
    by_cases heq : u = z.toNat
    · subst heq; exact getD0_set_self _ _ _ (by omega)
    · rw [getD0_set_ne _ _ _ _ heq]; exact hz0 u (by omega)
  · have hzEq : z.toNat = 4 * (nVars + 1) :=
      Nat.le_antisymm hzLe (by rwa [h4nslots] at hzGe0)
    exact hDone asZ mZ hasZLen hmZ (hzEq ▸ hz0)

public abbrev eFastAccumLoop
    (acc facts fbaseBv nslotsBv w : BitVec 64) (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun ps =>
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
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
          (Arg.var pa3.fst, Arg.var w, Arg.var ldV, ()) fun pOk =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
          (Arg.var pOk.fst, Arg.imm 0, ()) } fun pOk0 =>
        Expr.jnz (Arg.var pOk0.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var ps.fst, Arg.imm 1, ()) } fun ps1 =>
        Expr.jump Js.fst (Arg.var ps1.fst, ()))) K) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem acc128_mul_add_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {facts acc : BitVec 64} {fs asJ : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars stride fidNat : Nat} {fbaseBv nslotsBv w : BitVec 64} {K : Expr Val Cont [i64]}
    (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hasJLen : asJ.length = 4 * (nVars + 1) + 4) (hfbaseEq : fbaseBv.toNat = fidNat * stride)
    (hfbaseBnd : fidNat * stride + stride ≤ fs.length) (hnslots : nslotsBv.toNat = nVars + 1)
    (hmJ : (array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hFail : ∀ as' m', as'.length = asJ.length →
      (array64 facts fs ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (asS : List (BitVec 64)) (mS : Mem 64),
      asS.length = asJ.length → (array64 facts fs ⋆ array64 acc asS ⋆ R) mS →
      (∀ u, u < nVars + 1 →
        acc128Val asS u = acc128Val asJ u + w.toInt * (fs.getD (fidNat * stride + 2 +
          u) 0#64).toInt) → wp Γ Q X K mS) :
    wp Γ Q X (eFastAccumLoop acc facts fbaseBv nslotsBv w K) mJ := by
  let I_s : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨s, ()⟩ mS =>
    ∃ asS : List (BitVec 64), asS.length = asJ.length ∧
      (array64 facts fs ⋆ array64 acc asS ⋆ R) mS ∧ s.toNat ≤ nVars + 1 ∧
      (∀ u, u < s.toNat → acc128Val asS u = acc128Val asJ u +
        w.toInt * (fs.getD (fidNat * stride + 2 + u) 0#64).toInt) ∧
      (∀ u, s.toNat ≤ u → acc128Val asS u = acc128Val asJ u)
  refine wp_while_record_mem id (fun p => (nVars + 1) - p.1.toNat) I_s
    (fun Js hJs => hJs (0#64, ()) mJ
      ⟨asJ, rfl, hmJ, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _), fun _ _ => rfl⟩) ?_
  rintro Js ⟨s, ⟨⟩⟩ mS ⟨asS, hasSLen, hmS, hsLe, hSdone, hSrest⟩ hSRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hsLt0 => ?_) (fun hsGe0 => ?_)
  · have hsLt : s.toNat < nVars + 1 := by dsimp only at hsLt0; rwa [hnslots] at hsLt0
    have hs1 : (s + 1#64).toNat = s.toNat + 1 := bv64_add1_toNat s (by omega)
    refine acc128_mul_add_slot_step hMulAdd (asS := asS) (R := R)
      hnvLe hstrEq (hasSLen.trans hasJLen) hfbaseEq hfbaseBnd hsLt hmS
      (fun as' m' hl hm' => hFail as' m' (hl.trans hasSLen) hm') ?_
    intro as' m' hl hm' hself hother
    refine hSRec (s + 1#64, ()) m' (Nat.sub_lt_sub_left hsLt (hs1 ▸ Nat.lt_succ_self _))
      ⟨as', hl.trans hasSLen, hm', hs1 ▸ hsLt, ?_, ?_⟩
    · intro u hu; rw [hs1] at hu
      by_cases heq : u = s.toNat
      · rw [heq, hself, hSrest s.toNat (le_refl _)]
      · rw [hother u heq]; exact hSdone u (by omega)
    · intro u hge; rw [hs1] at hge
      rw [hother u (Nat.ne_of_gt hge)]; exact hSrest u (Nat.le_of_succ_le hge)
  · have hsEq : s.toNat = nVars + 1 :=
      Nat.le_antisymm hsLe (by dsimp only at hsGe0; rwa [hnslots] at hsGe0)
    exact hDone asS mS hasSLen hmS (hsEq ▸ hSdone)

public abbrev eFastFinishSlotAddr
    (acc facts dst s : BitVec 64) (call : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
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
  call p4.fst p8c.fst

public theorem acc128_finish_slot_jump {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
          (Arg.var aPtr, Arg.var fPtr, ()) fun p9 =>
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
        apply wp_call_of_spec; apply hFin
        dsimp only [liaAcc128FinishSpec, vals, Tup.map]; simp only [arg_val_var]
        have hslice := array64_slice_out acc as (4 * s.toNat) 4 (by omega)
        have hcell := array64_cell_out facts fsS (nFacts * stride + 2 + s.toNat) hidxLt
        have hmSplit : (array64 (acc + ((4 : BitVec 64) * s) * (8 : BitVec 64)) ((as.drop (4 *
          s.toNat)).take 4) ⋆
            cell64 (facts + dst * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) + s *
              (8 : BitVec 64)) (fsS[nFacts * stride + 2 + s.toNat]'hidxLt) ⋆
            (array64 acc (as.take (4 * s.toNat)) ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat + 4))) (as.drop (4 * s.toNat + 4)) ⋆
              array64 facts (fsS.take (nFacts * stride + 2 + s.toNat)) ⋆
              array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + s.toNat + 1)))
                (fsS.drop (nFacts * stride + 2 + s.toNat + 1)) ⋆ R)) mS := by
          rw [h4s8, hdstAddr]; have hm1 := hmS; rw [hcell, hslice] at hm1; clear hmS; framecalc
        refine ⟨(as.drop (4 * s.toNat)).take 4, fsS[nFacts * stride + 2 + s.toNat]'hidxLt, _,
          by simp; omega, hmSplit, fun ret v' m' hret hm' hok => ?_⟩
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
                    4)))) ⋆ R)) m' := by framecalc
          rw [array64_cell_in facts fsS (nFacts * stride + 2 + s.toNat) v' hidxLt,
            ← hslice] at h1
          clear hm'; framecalc
        change J (ret, ()) m'
        exact hNext ret v' m' hret hmRe fun h1 => by
          have hv := hok h1; rwa [acc128Val_slice_take as s.toNat (by omega)] at hv

private theorem acc128_finish_slot_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    {facts acc : BitVec 64} {fsS as : List (BitVec 64)} {R : Mem 64 → Prop} {mS : Mem 64}
    {nVars stride nFacts : Nat} {dst s : BitVec 64} {Js : Cont [i64]}
    (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hasLen : as.length = 4 * (nVars + 1) + 4)
    (hdstEq : dst.toNat = nFacts * stride) (hdstBnd : nFacts * stride + stride ≤ fsS.length)
    (hsLt : s.toNat < nVars + 1)
    (hmS : (array64 facts fsS ⋆ array64 acc as ⋆ R) mS)
    (hFail : ∀ fs' m', fs'.length = fsS.length →
      (array64 facts fs' ⋆ array64 acc as ⋆ R) m' → Q (0#64, ()) m')
    (hNext : ∀ (v' : BitVec 64) (m' : Mem 64),
      (array64 facts (fsS.set (nFacts * stride + 2 + s.toNat) v') ⋆ array64 acc as ⋆ R) m' →
      v'.toInt = acc128Val as s.toNat →
      Js (s + 1#64, ()) m') :
    wp Γ Q X
      (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
          (Arg.var aPtr, Arg.var fPtr, ()) fun p9 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
          (Arg.var p9.fst, Arg.imm 0, ()) } fun p10 =>
        Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var s, Arg.imm 1, ()) } fun p11 =>
        Expr.jump Js (Arg.var p11.fst, ()))) mS := by
  let K : Cont [i64] := fun p9 m' =>
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
      (Arg.var p9.fst, Arg.imm 0, ()) } fun p10 =>
      Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var s, Arg.imm 1, ()) } fun p11 =>
      Expr.jump Js (Arg.var p11.fst, ()))) m'
  change wp Γ Q X
    (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
        (Arg.var aPtr, Arg.var fPtr, ()) fun p9 =>
      Expr.jump K (Arg.var p9.fst, ())) mS
  refine acc128_finish_slot_jump (Q := Q) (X := X) (J := K) hFin
    hnvLe hstrEq hasLen hdstEq hdstBnd hsLt hmS ?_
  intro ret v' m' hret hm' hok
  dsimp only [K]
  change (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 ret 0#64 = true → _) ∧
         (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 ret 0#64 = false → _)
  refine ⟨fun _ => hFail _ m' (by simp) hm', fun hne => ?_⟩
  have hret1 : ret = 1#64 := by
    rcases hret with rfl | rfl
    · simp [liftCmp, CmpOp.evalBits] at hne
    · rfl
  exact hNext v' m' hm' (hok hret1)

public theorem acc128_finish_mod_slot_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {facts acc : BitVec 64} {fsS as : List (BitVec 64)} {R : Mem 64 → Prop} {mS : Mem 64}
    {nVars stride nFacts : Nat} {dst dNew s : BitVec 64} {J : Cont [i64]}
    (_hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hasLen : as.length = 4 * (nVars + 1) + 4)
    (hdstEq : dst.toNat = nFacts * stride) (hdstBnd : nFacts * stride + stride ≤ fsS.length)
    (hsLt : s.toNat < nVars + 1)
    (hmS : (array64 facts fsS ⋆ array64 acc as ⋆ R) mS)
    (hNext : ∀ (ret v' : BitVec 64) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 1#64) →
      (array64 facts (fsS.set (nFacts * stride + 2 + s.toNat) v') ⋆ array64 acc as ⋆ R) m' →
      (ret = 1#64 → 0 < dNew.toNat ∧ dNew.toNat < 2 ^ 63 ∧
        v'.toInt = (acc128Val as s.toNat).emod (Int.ofNat dNew.toNat)) →
      J (ret, ()) m') :
    wp Γ Q X
      (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
          (Arg.var aPtr, Arg.var dNew, Arg.var fPtr, ()) fun p9 =>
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
        apply hFinMod
        dsimp only [liaAcc128FinishModSpec, vals, Tup.map]; simp only [arg_val_var]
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
          have ⟨hdp, hdl, hv, _⟩ := hok h1
          rw [acc128Val_slice_take as s.toNat (by omega)] at hv
          exact ⟨hdp, hdl, hv⟩)

/-! ## 3. `lia_farkas_fast_wp` -/

private theorem farkas_accum_step_holds (ctx : Context) (f : Fact) (w : BitVec 64)
    (outKind : Nat) (accOld : Int)
    (hfHolds : f.holds ctx)
    (hok : (outKind = 0 ∧ ((f.kind = 0 ∧ (w >>> 63#64) = 0#64) ∨ f.kind = 1)) ∨
           (outKind = 1 ∧ f.kind = 1))
    (hInv : (outKind = 0 → accOld ≤ 0) ∧ (outKind = 1 → accOld = 0)) :
    (outKind = 0 → accOld + w.toInt * f.eval ctx ≤ 0) ∧
    (outKind = 1 → accOld + w.toInt * f.eval ctx = 0) := by
  constructor
  · intro hk0
    have hle := hInv.1 hk0
    rcases hok with ⟨_, ⟨hfk0, hw0⟩ | hfk1⟩ | ⟨hk1, _⟩
    · have hfLe : f.eval ctx ≤ 0 := by simpa [Fact.holds, hfk0] using hfHolds
      have hwGe : 0 ≤ w.toInt := by
        have hlt : w.toNat < 2 ^ 63 := by
          have hsh : w.toNat / 2 ^ 63 = 0 := by
            have : (w >>> (63 : Nat)).toNat = 0 := by
              rw [show w >>> (63 : Nat) = w >>> 63#64 from rfl, hw0]; rfl
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
            exact this
          omega
        rw [bv64_toInt_of_lt_pow63 w hlt]; exact Int.natCast_nonneg _
      have hmul : w.toInt * f.eval ctx ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hwGe hfLe
      omega
    · have hfEq : f.eval ctx = 0 := by simpa [Fact.holds, hfk1] using hfHolds
      rw [hfEq, Int.mul_zero]; omega
    · omega
  · intro hk1
    have heq := hInv.2 hk1
    rcases hok with ⟨hk0, _⟩ | ⟨_, hfk1⟩
    · omega
    · have hfEq : f.eval ctx = 0 := by simpa [Fact.holds, hfk1] using hfHolds
      rw [hfEq, Int.mul_zero, heq]; rfl

public theorem acc128Eval_step_of_sdone (ctx : Context) (asJ asS fs : List (BitVec 64))
    (nVars stride idNat : Nat) (w : BitVec 64)
    (hSdone : ∀ u, u < nVars + 1 →
      acc128Val asS u = acc128Val asJ u + w.toInt * (fs.getD (idNat * stride + 2 + u) 0#64).toInt) :
    acc128Eval ctx asS nVars =
      acc128Eval ctx asJ nVars + w.toInt * (decodeFastFact fs nVars stride idNat).eval ctx := by
  apply acc128Eval_add_mul ctx asJ asS (decodeFastFact fs nVars stride idNat) w.toInt nVars
    (decodeFastFact_coeffs_length fs nVars stride idNat)
    (by unfold decodeFastFact; simpa only [Nat.add_zero] using hSdone 0 (Nat.zero_lt_succ _))
  intro v hv
  have h1 := hSdone (v + 1) (Nat.succ_lt_succ hv)
  have h2 : (decodeFastFact fs nVars stride idNat).coeffs.getD v 0 =
      (fs.getD (idNat * stride + 3 + v) 0#64).toInt := by
    simp [decodeFastFact, List.getD_eq_getElem?_getD, hv]
  rw [h2]; rwa [show idNat * stride + 2 + (v + 1) = idNat * stride + 3 + v by omega] at h1

private theorem wp_store_arg_array64 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {a : Arg Val i64} {v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (ha : a = .var v ∨ a = .imm v) (hidx : (idxBv * 8#64).toNat / 8 = idx) (hlt : idx < xs.length)
    (hm : (array64 p xs ⋆ R) m)
    (hK : ∀ m', (array64 p (xs.set idx v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) a (.var (p + idxBv * (8 : BitVec 64))) k) m := by
  rcases ha with rfl | rfl <;>
    (sym =>
      fsteps_nogrp
      · tactic => rename_i m1 pk1 pk1Eq _ hm1; rw [pk1Eq, hidx] at hm1; exact hK m1 hm1)

public theorem fast_acc_finish_skeleton {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert mPtr facts acc : BitVec 64} {cs ms fs asJ : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts stride : Nat}
    {nfBv stBv nslotsBv offJ kindVal divVal : BitVec 64}
    {kindArg divArg : Arg Val i64} {slotPred : Nat → BitVec 64 → Prop}
    {slotBody : BitVec 64 → BitVec 64 → Cont [i64] → Expr Val Cont [i64]}
    (hkindArg : kindArg = .var kindVal ∨ kindArg = .imm kindVal)
    (hdivArg : divArg = .var divVal ∨ divArg = .imm divVal)
    (hmsLen : ms.length = 8) (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536)
    (hstrEq : stride = nVars + 3) (hnfLt : nFacts < maxFacts)
    (hfsLen : fs.length = maxFacts * stride)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hstBv : stBv.toNat = stride) (hnslots : nslotsBv.toNat = nVars + 1)
    (hmJ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hSlot : ∀ (s : BitVec 64) (fsF : List (BitVec 64)) (mF : Mem 64) (Jf : Cont [i64]),
      s.toNat < nVars + 1 → fsF.length = fs.length →
      (nfBv * stBv).toNat = nFacts * stride →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆ R) mF →
      (∀ (v' : BitVec 64) (m' : Mem 64),
        (array64 cert cs ⋆ array64 mPtr ms ⋆
          array64 facts (fsF.set (nFacts * stride + 2 + s.toNat) v') ⋆ array64 acc asJ ⋆ R) m' →
        slotPred s.toNat v' → Jf (s + 1#64, ()) m') →
      wp Γ Q X (slotBody (nfBv * stBv) s Jf) mF)
    (hOk : ∀ (ms' fsF : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fsF.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offJ →
      (∀ idx, idx < nFacts →
        decodeFastFact fsF nVars stride idx = decodeFastFact fs nVars stride idx) →
      fsF.getD (nFacts * stride) 0#64 = kindVal →
      fsF.getD (nFacts * stride + 1) 0#64 = divVal →
      (∀ u, u < nVars + 1 → slotPred u (fsF.getD (nFacts * stride + 2 + u) 0#64)) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (opMul (.var nfBv) (.var stBv)) fun p0 =>
      Expr.let_ (opMul (.var p0.fst) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
      Expr.store (t := i64) kindArg (.var p2.fst)
      (Expr.let_ (opAdd (.var p0.fst) (.imm 1)) fun p3 =>
      Expr.let_ (opMul (.var p3.fst) (.imm 8)) fun p4 =>
      Expr.let_ (opAdd (.var facts) (.var p4.fst)) fun p5 =>
      Expr.store (t := i64) divArg (.var p5.fst)
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (opCmp .ult (.var p.fst) (.var nslotsBv)) fun p6 =>
          Expr.jnz (.var p6.fst) (slotBody p0.fst p.fst Js.fst)
            (Expr.let_ (opMul (.imm 1) (.imm 8)) fun p16a =>
            Expr.let_ (opAdd (.var mPtr) (.var p16a.fst)) fun p18 =>
            Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun p17 =>
            Expr.store (t := i64) (.var p17.fst) (.var p18.fst)
            (Expr.let_ (opMul (.imm 6) (.imm 8)) fun p19a =>
            Expr.let_ (opAdd (.var mPtr) (.var p19a.fst)) fun p19 =>
            Expr.store (t := i64) (.var offJ) (.var p19.fst)
            (Expr.ret (.imm (t := i64) 1, ()))))) Blocks.nil)
        fun Js => Expr.jump Js.fst (.imm 0, ())))) mJ := by
  obtain ⟨hdstEq, hdstBnd, hdst0, hdst1, _⟩ := fast_slot_mul_props nfBv stBv nVars nFacts
    maxFacts stride fs.length hnvLe hmfLe hstrEq hnfLt hfsLen hnfVal hstBv
  refine wp_store_arg_array64 (p := facts) (idxBv := nfBv * stBv) (xs := fs)
    (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 acc asJ ⋆ R)
    hkindArg hdst0 (by omega) (by framecalc) fun m1 hm1 => ?_
  refine wp_store_arg_array64 (p := facts) (idxBv := nfBv * stBv + 1#64)
    (xs := fs.set (nFacts * stride) kindVal)
    (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 acc asJ ⋆ R)
    hdivArg hdst1 (by simp; omega) hm1 fun m2 hm2 => ?_
  let pk2 := (fs.set (nFacts * stride) kindVal).set (nFacts * stride + 1) divVal
  have hpk2Len : pk2.length = fs.length := by simp [pk2]
  have hpk2Pres : ∀ idx, idx < nFacts →
      decodeFastFact pk2 nVars stride idx = decodeFastFact fs nVars stride idx := by
    intro idx hidx
    have hle : (idx + 1) * stride ≤ nFacts * stride := Nat.mul_le_mul_right stride hidx
    dsimp only [pk2]
    rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
      decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
  have hpk2Hdr : pk2.getD (nFacts * stride) 0#64 = kindVal ∧
      pk2.getD (nFacts * stride + 1) 0#64 = divVal := by
    dsimp only [pk2]
    exact ⟨by rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ (by omega)],
           getD0_set_self _ _ _ (by simp; omega)⟩
  let I_fin : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨s, ()⟩ mF =>
    ∃ fsF : List (BitVec 64), fsF.length = fs.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆ R) mF ∧
      s.toNat ≤ nVars + 1 ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fsF nVars stride idx = decodeFastFact fs nVars stride idx) ∧
      fsF.getD (nFacts * stride) 0#64 = kindVal ∧
      fsF.getD (nFacts * stride + 1) 0#64 = divVal ∧
      ∀ u, u < s.toNat → slotPred u (fsF.getD (nFacts * stride + 2 + u) 0#64)
  have hm2' : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts pk2 ⋆
      array64 acc asJ ⋆ R) m2 := by dsimp only [pk2]; framecalc
  clear hmJ hm1 hm2 hdst0 hdst1 hkindArg hdivArg
  refine wp_while_record_mem id (fun p => (nVars + 1) - p.1.toNat) I_fin
    (fun Jf hJf => hJf (0#64, ()) m2
      ⟨pk2, hpk2Len, hm2', Nat.zero_le _, hpk2Pres, hpk2Hdr.1, hpk2Hdr.2,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jf ⟨s, ⟨⟩⟩ mF ⟨fsF, hfsFLen, hmF, hsLe, hFPres, hFk, hFd, hFvals⟩ hFRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hsLt0 => ?_) (fun hsGe0 => ?_)
  · have hsLt : s.toNat < nVars + 1 := by dsimp only at hsLt0; rwa [hnslots] at hsLt0
    have hs1 : (s + 1#64).toNat = s.toNat + 1 := bv64_add1_toNat s (by omega)
    refine hSlot s fsF mF Jf hsLt hfsFLen hdstEq hmF fun v' m' hm' hv' =>
      hFRec (s + 1#64, ()) m' (Nat.sub_lt_sub_left hsLt (hs1 ▸ Nat.lt_succ_self _))
        ⟨fsF.set (nFacts * stride + 2 + s.toNat) v',
          by simp [hfsFLen], hm', hs1 ▸ hsLt, ?_, ?_, ?_, ?_⟩
    · intro idx hidx
      have hle : (idx + 1) * stride ≤ nFacts * stride := Nat.mul_le_mul_right stride hidx
      rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
      exact hFPres idx hidx
    · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hFk
    · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hFd
    · intro u hu; rw [hs1] at hu
      by_cases heq : u = s.toNat
      · subst heq; rw [getD0_set_self _ _ _ (by omega)]; exact hv'
      · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hFvals u (by omega)
  · have hsEq : s.toNat = nVars + 1 :=
      Nat.le_antisymm hsLe (by dsimp only at hsGe0; rwa [hnslots] at hsGe0)
    clear hm2' hpk2Pres hpk2Hdr hpk2Len hSlot
    sym =>
      fsteps
      · tactic =>
          rename_i mm1 pkm1 pkm1Eq hpkm1 hmm1 mm2 pkm2 pkm2Eq hpkm2 hmm2
          have hm2Eq : pkm2 = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offJ := by
            rw [pkm2Eq, pkm1Eq, hnfBv]
          exact hOk pkm2 fsF mm2 (hpkm2.trans (hpkm1.trans hmsLen)) hfsFLen (by framecalc)
            hm2Eq hFPres hFk hFd (hsEq ▸ hFvals)

private theorem lia_farkas_fast_finish_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    {cert mPtr facts acc : BitVec 64} {cs ms fs asJ : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts stride : Nat}
    {nfBv stBv nslotsBv outKind offJ : BitVec 64}
    (hmsLen : ms.length = 8) (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536)
    (hstrEq : stride = nVars + 3) (hnfLt : nFacts < maxFacts)
    (hfsLen : fs.length = maxFacts * stride) (hasJLen : asJ.length = 4 * (nVars + 1) + 4)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hstBv : stBv.toNat = stride) (hnslots : nslotsBv.toNat = nVars + 1)
    (hokLe : outKind.toNat ≤ 1)
    (hmJ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hInv : ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
      (outKind.toNat = 0 → acc128Eval ctx asJ nVars ≤ 0) ∧
      (outKind.toNat = 1 → acc128Eval ctx asJ nVars = 0))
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
      Expr.store (t := i64) (.var outKind) (.var p2.fst)
      (Expr.let_ (opAdd (.var p0.fst) (.imm 1)) fun p3 =>
      Expr.let_ (opMul (.var p3.fst) (.imm 8)) fun p4 =>
      Expr.let_ (opAdd (.var facts) (.var p4.fst)) fun p5 =>
      Expr.store (.imm (t := i64) 0) (.var p5.fst)
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (opCmp .ult (.var p.fst) (.var nslotsBv)) fun p6 =>
          Expr.jnz (.var p6.fst)
            (eFastFinishSlotAddr acc facts p0.fst p.fst fun aPtr fPtr =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
                (.var aPtr, .var fPtr, ()) fun p14 =>
              Expr.let_ (opCmp .eq (.var p14.fst) (.imm 0)) fun p15 =>
              Expr.jnz (.var p15.fst) (Expr.ret (.imm (t := i64) 0, ()))
              (Expr.let_ (opAdd (.var p.fst) (.imm 1)) fun p16 =>
              Expr.jump Js.fst (.var p16.fst, ())))
            (Expr.let_ (opMul (.imm 1) (.imm 8)) fun p16a =>
            Expr.let_ (opAdd (.var mPtr) (.var p16a.fst)) fun p18 =>
            Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun p17 =>
            Expr.store (t := i64) (.var p17.fst) (.var p18.fst)
            (Expr.let_ (opMul (.imm 6) (.imm 8)) fun p19a =>
            Expr.let_ (opAdd (.var mPtr) (.var p19a.fst)) fun p19 =>
            Expr.store (t := i64) (.var offJ) (.var p19.fst)
            (Expr.ret (.imm (t := i64) 1, ()))))) Blocks.nil)
        fun Js => Expr.jump Js.fst (.imm 0, ())))) mJ := by
  refine fast_acc_finish_skeleton (kindArg := .var outKind) (divArg := .imm 0)
    (kindVal := outKind) (divVal := 0#64) (slotPred := fun u v => v.toInt = acc128Val asJ u)
    (slotBody := fun p0 s Jf =>
      eFastFinishSlotAddr acc facts p0 s fun aPtr fPtr =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
          (.var aPtr, .var fPtr, ()) fun p14 =>
        Expr.let_ (opCmp .eq (.var p14.fst) (.imm 0)) fun p15 =>
        Expr.jnz (.var p15.fst) (Expr.ret (.imm (t := i64) 0, ()))
        (Expr.let_ (opAdd (.var s) (.imm 1)) fun p16 => Expr.jump Jf (.var p16.fst, ())))
    (Or.inl rfl) (Or.inr rfl)
    hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen hnfBv hnfVal hstBv hnslots hmJ ?_ ?_
  · intro s fsF mF Jf hsLt hfsFLen hdstEq hmF hStep
    have hdstBnd : nFacts * stride + stride ≤ fsF.length :=
      hfsFLen ▸ hfsLen ▸ mul_step_le (k := stride) hnfLt
    refine acc128_finish_slot_step hFin (fsS := fsF)
      (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
      hnvLe hstrEq hasJLen hdstEq hdstBnd hsLt (by framecalc)
      (fun fs' m' hfl hm' => hFail fs' m' (hfl.trans hfsFLen) (by framecalc))
      (fun v' m' hm' hv' => hStep v' m' (by framecalc) hv')
  · intro ms' fsF m' hms'Len hfsFLen hm' hm2Eq hFPres hFk _ hFvals
    refine hOk ms' fsF m' hms'Len hfsFLen hm' hm2Eq hFPres fun ctx hAll => ?_
    have hEval : (decodeFastFact fsF nVars stride nFacts).eval ctx = acc128Eval ctx asJ nVars :=
      acc128Eval_eq_fact ctx asJ fsF nVars stride nFacts (hFvals 0 (Nat.zero_lt_succ _)) fun v hv =>
        by simpa [show nFacts * stride + 2 + (v + 1) = nFacts * stride + 3 + v by omega]
          using hFvals (v + 1) (Nat.succ_lt_succ hv)
    have hkF : (decodeFastFact fsF nVars stride nFacts).kind = outKind.toNat := by
      unfold decodeFastFact; dsimp only; rw [hFk]
    have ⟨hle, heq⟩ := hInv ctx hAll
    unfold Fact.holds; rw [hkF, hEval]
    by_cases hk0 : outKind.toNat = 0
    · simp [hk0, hle hk0]
    · have hk1 : outKind.toNat = 1 := by omega
      simp [hk1, heq hk1]

private theorem lia_farkas_fast_j_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {cert mPtr facts acc : BitVec 64} {cs ms fs asJ : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts stride : Nat}
    {nfBv stBv nslotsBv outKind offJ j : BitVec 64} {Jj : Cont [i64, i64]}
    (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3)
    (hnfLe : nFacts ≤ maxFacts) (hfsLen : fs.length = maxFacts * stride)
    (hasJLen : asJ.length = 4 * (nVars + 1) + 4) (hcsLt : cs.length < 2 ^ 58)
    (hnfVal : nfBv.toNat = nFacts) (hstVal : stBv.toNat = stride)
    (hnslots : nslotsBv.toNat = nVars + 1) (hokLe : outKind.toNat ≤ 1)
    (hoffJBnd : offJ.toNat + 2 ≤ cs.length)
    (hmJ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ)
    (hFail : ∀ as' m', as'.length = asJ.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m')
    (hNext : ∀ (id w : BitVec 64) (asS : List (BitVec 64)) (mS : Mem 64),
      asS.length = asJ.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asS ⋆ R) mS →
      id.toNat < nFacts →
      ((outKind.toNat = 0 ∧ (((decodeFastFact fs nVars stride id.toNat).kind = 0 ∧
          (w >>> 63#64) = 0#64) ∨ (decodeFastFact fs nVars stride id.toNat).kind = 1)) ∨
       (outKind.toNat = 1 ∧ (decodeFastFact fs nVars stride id.toNat).kind = 1)) →
      (∀ u, u < nVars + 1 →
        acc128Val asS u = acc128Val asJ u + w.toInt * (fs.getD (id.toNat * stride + 2 +
          u) 0#64).toInt) →
      Jj (offJ + 2#64, j + 1#64, ()) mS) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var offJ, Arg.imm 8, ()) } fun p0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var cert, Arg.var p0.fst, ()) } fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var offJ, Arg.imm 1, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var cert, Arg.var p3.fst, ()) } fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun ld1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var offJ, Arg.imm 2, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl, args :=
        (Arg.var ld, Arg.var nfBv, ()) } fun p6 =>
      Expr.jnz (Arg.var p6.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var ld1, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun p7 =>
      Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var ld, Arg.var stBv, ()) } fun p8 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p8.fst, Arg.imm 8, ()) } fun p9 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var p9.fst, ()) } fun p10 =>
      Expr.load i64 (Arg.var p10.fst) fun ld2 =>
      Expr.group (sig := [[]])
        (fun _Js =>
          Blocks.cons
            (fun _ =>
              eFastAccumLoop acc facts p8.fst nslotsBv ld1
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var j, Arg.imm 1, ()) } fun p12 =>
                Expr.jump Jj (Arg.var p5.fst, Arg.var p12.fst, ())))
            Blocks.nil)
        fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var outKind, Arg.imm 0, ()) } fun p11 =>
          Expr.jnz (Arg.var p11.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
              (Arg.var ld2, Arg.imm 1, ()) } fun p12 =>
            Expr.jnz (Arg.var p12.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
              (Arg.var ld2, Arg.imm 0, ()) } fun p13 =>
            Expr.jnz (Arg.var p13.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
                (Arg.var ld1, Arg.imm 63, ()) } fun p14 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                (Arg.var p14.fst, Arg.imm 0, ()) } fun p15 =>
              Expr.jnz (Arg.var p15.fst) (Expr.ret (Arg.imm (t :=
                i64) 0, ())) (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ())))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
              (Arg.var ld2, Arg.imm 1, ()) } fun p12 =>
            Expr.jnz (Arg.var p12.fst) (Expr.ret (Arg.imm (t :=
              i64) 0, ())) (Expr.jump Js.fst ()))))) mJ := by
  obtain ⟨hj80, hjr0, hj81, _⟩ := bv_mul8_div8 (x := offJ) rfl (by omega)
  sym =>
    fsteps_nogrp
    · tactic => exact hFail asJ mJ rfl hmJ
    · tactic => exact hFail asJ mJ rfl hmJ
    · tactic =>
        let fid := cs[offJ.toNat]'(by omega)
        let w := cs[offJ.toNat + 1]'(by omega)
        have hidLt : fid.toNat < nFacts := by
          have h1 : ¬ nfBv.toNat ≤ (cs[offJ.toNat]'(by omega)).toNat := by
            simpa only [hjr0] using (by assumption :
              ¬ nfBv.toNat ≤ (cs[offJ.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                rw [hjr0]; omega)).toNat)
          dsimp only [fid]; omega
        obtain ⟨hfbaseEq, hfbaseBnd, _, _, _⟩ := fast_slot_mul_props fid stBv nVars fid.toNat
          maxFacts stride fs.length hnvLe hmfLe hstrEq (Nat.lt_of_lt_of_le hidLt hnfLe) hfsLen
          rfl hstVal
        have hfkindEq : (fs[fid.toNat * stride]'(by omega)).toNat =
            (decodeFastFact fs nVars stride fid.toNat).kind := by
          unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem fs _ (by omega)]
        have hidMatch : cs[(offJ * 8#64).toNat / 8]'(by rw [hj80]; omega) = fid := by
          simp only [hj80]; rfl
        have hwMatch : cs[((offJ + 1#64) * 8#64).toNat / 8]'(by rw [hj81]; omega) = w := by
          simp only [hj81]; rfl
        simp only [hidMatch, hwMatch]
        generalize hfbaseV : fid * stBv = fbaseBv at hfbaseEq ⊢
        have hfbRaw := (bv_mul8_div8 hfbaseEq (by
          have := Nat.mul_le_mul (show fid.toNat ≤ 65536 by omega)
            (show stride ≤ 65539 by omega); omega)).2.1
        sym =>
          fsteps_nogrp
          · tactic =>
              refine wp_join_tup _ _ (fun _ mChk => mJ = mChk ∧
                ((outKind.toNat = 0 ∧ (((decodeFastFact fs nVars stride fid.toNat).kind = 0 ∧
                    (w >>> 63#64) = 0#64) ∨ (decodeFastFact fs nVars stride fid.toNat).kind = 1)) ∨
                 (outKind.toNat = 1 ∧ (decodeFastFact fs nVars stride fid.toNat).kind = 1))) ?_ ?_
              · rintro ⟨⟩ mChk ⟨hmChk, hWOk⟩
                rcases hmChk with rfl
                refine acc128_mul_add_loop hMulAdd (fbaseBv := fbaseBv) (nslotsBv := nslotsBv)
                  (w := w) (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                  hnvLe hstrEq hasJLen hfbaseEq hfbaseBnd hnslots (by framecalc)
                  (fun as' m' hal hm' => hFail as' m' hal (by framecalc)) ?_
                intro asS mS hasSLen hmS hSdone
                change Jj (offJ + 2#64, j + 1#64, ()) mS
                exact hNext fid w asS mS hasSLen (by framecalc) hidLt hWOk hSdone
              · intro Jc hJc
                sym =>
                  fsteps
                  · tactic => exact hFail asJ mJ rfl hmJ
                  · tactic => exact hFail asJ mJ rfl hmJ
                  · tactic =>
                      have hfk0 : fs[fid.toNat * stride]'(by omega) = 0 := by
                        simpa only [hfbRaw] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            rw [hfbRaw]; omega) = 0)
                      have hok0 : outKind = 0#64 := by assumption
                      have hw0 : w >>> OfNat.ofNat 63 = 0 := by assumption
                      refine hJc () mJ ⟨rfl, Or.inl ⟨by rw [hok0]; rfl, Or.inl ⟨?_, hw0⟩⟩⟩
                      rw [← hfkindEq, hfk0]; rfl
                  · tactic =>
                      have hfkGt : ¬ BitVec.toNat (OfNat.ofNat 1 : BitVec 64) < (fs[fid.toNat *
                        stride]'(by omega)).toNat := by
                        simpa only [hfbRaw] using (by assumption :
                          ¬ BitVec.toNat (OfNat.ofNat 1 : BitVec 64) < (fs[fbaseBv.toNat *
                            (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hfbRaw]; omega)).toNat)
                      have hfkNe0 : fs[fid.toNat * stride]'(by omega) ≠ 0 := by
                        simpa only [hfbRaw] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            rw [hfbRaw]; omega) ≠ 0)
                      have hok0 : outKind = 0#64 := by assumption
                      have hpos := Nat.pos_of_ne_zero fun h0 => hfkNe0 (BitVec.eq_of_toNat_eq h0)
                      refine hJc () mJ ⟨rfl, Or.inl ⟨by rw [hok0]; rfl, Or.inr ?_⟩⟩
                      have h1 : (fs[fid.toNat * stride]'(by omega)).toNat = 1 := by
                        change ¬ (1 : Nat) < _ at hfkGt; omega
                      rw [← hfkindEq, h1]
                  · tactic => exact hFail asJ mJ rfl hmJ
                  · tactic =>
                      have hfkEq1 : fs[fid.toNat * stride]'(by omega) = 1 := by
                        simpa only [hfbRaw] using (by assumption :
                          fs[fbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                            rw [hfbRaw]; omega) = 1)
                      have hokNe0 : outKind ≠ 0#64 := by assumption
                      have hokPos := Nat.pos_of_ne_zero fun h0 => hokNe0 (BitVec.eq_of_toNat_eq h0)
                      refine hJc () mJ ⟨rfl, Or.inr ⟨by omega, ?_⟩⟩
                      rw [← hfkindEq, hfkEq1]; rfl

/-- WP proof for `lia_farkas_fast(cert, cwords, meta, facts, acc)`. -/
public theorem lia_farkas_fast_wp (Γ : Env)
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec) :
    ∀ xs m Q X, liaStepFastAccSpec xs m Q X → Func.wp Γ lia_farkas_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos, hnfLe,
      hstrEq, hfsLen, hasLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  obtain ⟨hms0, _, hms1, hms2, _, _, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_farkas_fast_body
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
        have hoff2 : off0 + 2 ≤ cs.length := by
          have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
          have hnot : ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 := by
            simpa only [h2] using (by assumption :
              ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat +
                BitVec.toNat (OfNat.ofNat 2 : BitVec 64)) % 2 ^ 64)
          rw [hms6, hcwords, Nat.mod_eq_of_lt (by omega)] at hnot; exact Nat.le_of_not_lt hnot
        obtain ⟨hc80, hcr0, hc81, _⟩ :=
          bv_mul8_div8 (x := ms[48 / 8]'(by omega)) (n := off0) (by rw [hms6]) hlt58
        have hcr1 : ((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
            off0 + 1 := by rw [hms6]; exact nat_add_k_mul8_div8 off0 1 (by omega)
        let outKind := cs[off0]'(by omega); let k := cs[off0 + 1]'(by omega)
        have hokLe : outKind.toNat ≤ 1 := by
          have hgt : ¬ BitVec.toNat (OfNat.ofNat 1 : BitVec 64) < (cs[off0]'(by omega)).toNat := by
            simpa only [hcr0] using (by assumption :
              ¬ BitVec.toNat (OfNat.ofNat 1 : BitVec 64) <
                (cs[(ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  rw [hcr0]; omega)).toNat)
          change ¬ 1 < outKind.toNat at hgt; exact Nat.le_of_not_lt hgt
        have hkPos : 0 < k.toNat := by
          have hne : cs[off0 + 1]'(by omega) ≠ 0 := by
            simpa only [hcr1] using (by assumption :
              cs[((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                rw [hcr1]; omega) ≠ 0)
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        have hkLe : k.toNat ≤ 0x0fffffff := by
          have hgt : ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) < (cs[off0 + 1]'(by
            omega)).toNat := by
            simpa only [hcr1] using (by assumption :
              ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                (cs[((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  rw [hcr1]; omega)).toNat)
          change ¬ 0x0fffffff < k.toNat at hgt; exact Nat.le_of_not_lt hgt
        have hkBnd : off0 + 2 + 2 * k.toNat ≤ cs.length := by
          have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
          have hovf : ¬ cwords.toNat <
              ((ms[48 / 8]'(by omega)).toNat + 2 +
                2 * (cs[off0 + 1]'(by omega)).toNat) % 2 ^ 64 := by
            simpa only [hcr1, h2] using (by assumption :
              ¬ cwords.toNat <
                ((ms[48 / 8]'(by omega)).toNat + BitVec.toNat (OfNat.ofNat 2 : BitVec 64) +
                  BitVec.toNat (OfNat.ofNat 2 : BitVec 64) *
                    (cs[((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 *
                      (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hcr1]; omega)).toNat) % 2 ^ 64)
          rw [hms6, hcwords] at hovf
          have h258 : 2 ^ 58 + 2 + 2 * 0x0fffffff < 2 ^ 64 := by decide
          change ¬ cs.length < (off0 + 2 + 2 * k.toNat) % 2 ^ 64 at hovf
          rw [Nat.mod_eq_of_lt (by omega)] at hovf; exact Nat.le_of_not_lt hovf
        let nslotsBv := ms[0]'(by omega) + 1#64
        have hnslots : nslotsBv.toNat = nVars + 1 :=
          (bv64_add1_toNat (ms[0]'(by omega)) (by rw [hms0]; omega)).trans (by rw [hms0])
        refine acc128_zero_loop (acc := acc) (m := m) (nslotsBv := nslotsBv)
          (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R)
          hnvLe hasLen hnslots (by framecalc) ?_
        intro asZ mZ hasZLen hmZ0 hz0
        have hmZ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
            array64 acc asZ ⋆ R) mZ := by framecalc
        have hEval0 : ∀ ctx, acc128Eval ctx asZ nVars = 0 :=
          fun ctx => acc128Eval_zero ctx asZ nVars hz0
        let I_j : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨offJ, j, ()⟩ mJ =>
          ∃ asJ : List (BitVec 64), asJ.length = as.length ∧
            (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ ∧
            j.toNat ≤ k.toNat ∧ offJ.toNat = off0 + 2 + 2 * j.toNat ∧
            ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
              (outKind.toNat = 0 → acc128Eval ctx asJ nVars ≤ 0) ∧
              (outKind.toNat = 1 → acc128Eval ctx asJ nVars = 0)
        refine wp_while_record_mem id (fun p => k.toNat - p.2.1.toNat) I_j
          (fun Jj hJj => hJj (ms[48 / 8]'(by omega) + 2#64, 0#64, ()) mZ
            ⟨asZ, hasZLen, hmZ, Nat.zero_le _,
              (bv64_add_k_toNat (ms[48 / 8]'(by omega)) 2 (by rw [hms6]; omega)).trans
                (by rw [hms6]; exact (Nat.add_zero _).symm),
              fun ctx _ => by rw [hEval0 ctx]; exact ⟨fun _ => le_refl _, fun _ => rfl⟩⟩) ?_
        rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨asJ, hasJLen, hmJ, hjLe, hoffJ, hInvJ⟩ hJRec
        dsimp only [Blocks.get, id_eq]
        refine wp_ult_jnz (fun hjLt0 => ?_) (fun hjGe0 => ?_)
        · have hjLt : j.toNat < k.toNat := by
            dsimp only at hjLt0; simp only [hc81] at hjLt0; exact hjLt0
          have hokMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by rw [hc80]; omega) =
              outKind := by simp only [hc80]; rfl
          simp only [hokMatch]
          refine lia_farkas_fast_j_step hMulAdd hnvLe hmfLe hstrEq hnfLe hfsLen
            (hasJLen.trans hasLen) hcsLt (by rw [hms1]) (by rw [hms5]) hnslots hokLe (by omega) hmJ
            (fun as' m' hal hm' => hFail0 fs as' m' rfl (hal.trans hasJLen) hm') ?_
          intro id w asS mS hasSLen hmS hidLt hWOk hSdone
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
          have ho2 : (offJ + 2#64).toNat = offJ.toNat + 2 := bv64_add_k_toNat offJ 2 (by omega)
          refine hJRec (offJ + 2#64, j + 1#64, ()) mS
            (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
            ⟨asS, hasSLen.trans hasJLen, hmS, hj1 ▸ hjLt, by rw [ho2, hj1, hoffJ]; omega, ?_⟩
          intro ctx hAll
          rw [acc128Eval_step_of_sdone ctx asJ asS fs nVars stride id.toNat w hSdone]
          exact farkas_accum_step_holds ctx (decodeFastFact fs nVars stride id.toNat) w
            outKind.toNat (acc128Eval ctx asJ nVars) (hAll id.toNat hidLt) hWOk (hInvJ ctx hAll)
        · have hjEq : j.toNat = k.toNat := by
            dsimp only at hjGe0; simp only [hc81] at hjGe0; exact Nat.le_antisymm hjLe hjGe0
          have hokMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by rw [hc80]; omega) =
              outKind := by simp only [hc80]; rfl
          simp only [hokMatch]
          refine lia_farkas_fast_finish_tail hFin
            (nfBv := ms[8 / 8]'(by omega)) (stBv := ms[40 / 8]'(by omega))
            (nslotsBv := nslotsBv) (outKind := outKind) (offJ := offJ)
            hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen (hasJLen.trans hasLen)
            hms1 (by rw [hms1]) (by rw [hms5]) hnslots hokLe hmJ hInvJ
            (fun fs' m' hfl hm' => hFail0 fs' asJ m' hfl hasJLen hm') ?_
          intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq hFPres hFholds
          refine hQ 1#64 ms' fs' asJ m' (Or.inr rfl) hms'Len hfs'Len hasJLen hm' (fun _ => ?_)
          have ⟨hCfg, hSp, hNf1, hOffGe, hOffLe⟩ := fast_meta_set16_post ms ms' offJ nFacts
            maxFacts cs.length hmsLen rfl hnfLt hmfLe (by omega) (by omega) (by rw [hms'Eq, hms1])
          exact ⟨⟨hms'Len, hCfg⟩, hSp, hNf1, by omega, hOffGe, hOffLe, hFPres, hFholds⟩


end LeanQbe.T.Examples.GrindCheckers.Cutsat
