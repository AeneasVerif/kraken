/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# FrameCalc WP Proofs for `lia_farkas_fast` (`GrindCheckers.Cutsat.ProofsFastFarkas`)

Proves (`set_option framecalc.check true`, `<= std3`) `lia_farkas_fast_wp` and shared Mode 0
`acc128` loop / finish skeletons unified onto `RuleSemantics` (`GrindScalarCoeff.i64`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 0. Zero-`omega` Arithmetic, Address, & WP Helpers -/

private theorem mul4_add4_le {s n : Nat} (hs : s < n) : 4 * s + 4 ≤ 4 * n :=
  Nat.mul_succ 4 s ▸ Nat.mul_le_mul_left 4 hs

private theorem mul4_add_lt {s n k : Nat} (hs : s < n) (hk : k < 4) : 4 * s + k < 4 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (4 * s)) (mul4_add4_le hs)

private theorem mul4_add4_le_acc {s n len : Nat} (hs : s < n) (hl : len = 4 * n + 4) :
    4 * s + 4 ≤ len :=
  hl ▸ Nat.le_trans (mul4_add4_le hs) (Nat.le_add_right _ 4)

private theorem nslots_lt64 {nVars : Nat} (hnv : nVars ≤ 65536) : nVars + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ hnv) (by decide)

private theorem acc_slots_lt64 {nVars : Nat} (hnv : nVars ≤ 65536) : 4 * (nVars + 1) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hnv)) (by decide)

private theorem base_lt_of_stride {base nVars stride len : Nat}
    (hstr : stride = nVars + 3) (hbnd : base + stride ≤ len) : base < len :=
  Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (hstr ▸ Nat.add_pos_right nVars (by decide))) hbnd

private theorem base_add1_lt_of_stride {base nVars stride len : Nat}
    (hstr : stride = nVars + 3) (hbnd : base + stride ≤ len) : base + 1 < len :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left
      (hstr ▸ Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_left 3 nVars)) base)
    hbnd

private theorem slot_idx_lt {base nVars stride s len : Nat}
    (hstr : stride = nVars + 3) (hbnd : base + stride ≤ len) (hs : s < nVars + 1) :
    base + 2 + s < len := by
  have h1 : 2 + s < stride := by
    rw [hstr, ← Nat.add_assoc nVars 1 2, Nat.add_comm (nVars + 1) 2]
    exact Nat.add_lt_add_left hs 2
  exact Nat.lt_of_lt_of_le (Nat.add_assoc base 2 s ▸ Nat.add_lt_add_left h1 base) hbnd

private theorem add2_succ_eq_add3 (b v : Nat) : b + 2 + (v + 1) = b + 3 + v := by
  rw [Nat.add_assoc b 2 (v + 1), Nat.add_comm v 1, ← Nat.add_assoc 2 1 v, ← Nat.add_assoc]

private theorem off_add_2k_lt64 {off0 k : Nat} (ho : off0 < 2 ^ 58) (hk : k ≤ 0x0fffffff) :
    off0 + 2 + 2 * k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add_right (Nat.le_of_lt ho) 2) (Nat.mul_le_mul_left 2 hk))
    (by decide)

private theorem offJ_add2_le {off0 j k len : Nat}
    (hj : j < k) (hbnd : off0 + 2 + 2 * k ≤ len) : off0 + 2 + 2 * j + 2 ≤ len :=
  Nat.le_trans
    (Nat.add_assoc (off0 + 2) (2 * j) 2 ▸
      Nat.add_le_add_left (Nat.mul_succ 2 j ▸ Nat.mul_le_mul_left 2 hj) (off0 + 2))
    hbnd

private theorem replace4_length {α : Type _} (as slot : List α) (off : Nat)
    (hbnd : off + 4 ≤ as.length) (hslen : slot.length = 4) :
    (as.take off ++ slot ++ as.drop (off + 4)).length = as.length := by
  rw [List.length_append, List.length_append,
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right off 4) hbnd),
    hslen, List.length_drop, Nat.add_sub_of_le hbnd]

private theorem bv64_mul4_mul8 (s : BitVec 64) :
    ((4 : BitVec 64) * s) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (4 * s.toNat)) := by
  change (BitVec.ofNat 64 4 * s) * BitVec.ofNat 64 8 = _
  rw [Nat.mul_comm 8, BitVec.ofNat_mul, BitVec.ofNat_mul, Common.bv64_ofNat_toNat]

private theorem bv64_add_const_mul8 (p a : BitVec 64) (base k : Nat) (ha : a.toNat = base) :
    p + (a + BitVec.ofNat 64 k) * 8#64 = p + BitVec.ofNat 64 (8 * (base + k)) := by
  have ha' : BitVec.ofNat 64 base = a := ha ▸ Common.bv64_ofNat_toNat a
  change p + (a + BitVec.ofNat 64 k) * BitVec.ofNat 64 8 = _
  rw [Nat.mul_comm 8, BitVec.ofNat_mul, BitVec.ofNat_add, ha']

private theorem bv64_fbase_slot_addr (facts fbase s : BitVec 64) (base : Nat)
    (hfb : fbase.toNat = base) :
    facts + (fbase + (2 : BitVec 64) + s) * (8 : BitVec 64) =
      facts + BitVec.ofNat 64 (8 * (base + 2 + s.toNat)) := by
  have hfb' : BitVec.ofNat 64 base = fbase := hfb ▸ Common.bv64_ofNat_toNat fbase
  change facts + (fbase + BitVec.ofNat 64 2 + s) * BitVec.ofNat 64 8 = _
  rw [Nat.mul_comm 8, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, hfb',
    Common.bv64_ofNat_toNat s]

private theorem bv64_dst_slot_addr (facts dst s : BitVec 64) (base : Nat)
    (hdst : dst.toNat = base) :
    facts + dst * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) + s * (8 : BitVec 64) =
      facts + BitVec.ofNat 64 (8 * (base + 2 + s.toNat)) := by
  have hdst' : BitVec.ofNat 64 base = dst := hdst ▸ Common.bv64_ofNat_toNat dst
  change facts + dst * BitVec.ofNat 64 8 + BitVec.ofNat 64 2 * BitVec.ofNat 64 8 +
    s * BitVec.ofNat 64 8 = _
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 base, Nat.mul_comm 8 2, Nat.mul_comm 8 s.toNat,
    BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul, BitVec.ofNat_mul,
    hdst', Common.bv64_ofNat_toNat s, ← BitVec.add_assoc, ← BitVec.add_assoc]

private theorem arg_val_eq {a : Arg Val i64} {v : BitVec 64}
    (h : a = .var v ∨ a = .imm v) : a.val = v :=
  h.elim (fun h => h ▸ rfl) (fun h => h ▸ rfl)

private theorem wp_load64_off {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (ha : base + k.val * 8#64 = base + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hc : wp Γ Q X (cont (xs[idx]'hi)) m) :
    wp Γ Q X
      (Expr.let_ (opMul k (.imm 8)) fun p1 =>
       Expr.let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
       Expr.load i64 (.var p2.fst) cont) m :=
  Common.wp_step_mul_i64 (Common.wp_step_add_i64 (wp_load_array64 (i := idx) ha hi hm hc))

private theorem wp_store64_off {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} (idx : Nat) {k v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i64]}
    (ha : base + k.val * 8#64 = base + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hc : ∀ m', (array64 base (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.let_ (opMul k (.imm 8)) fun p1 =>
       Expr.let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
       Expr.store (t := i64) v (.var p2.fst) cont) m :=
  Common.wp_step_mul_i64 (Common.wp_step_add_i64 (wp_store_array64 (i := idx) ha hi hm hc))

/-! ## 1. `acc128` Array Evaluation & Slice Lemmas -/

/-- Semantic integer value of an `nVars + 1`-slot 128-bit accumulator array under `ctx`. -/
@[expose] public noncomputable def acc128Eval
    (ctx : Context) (as : List (BitVec 64)) (nVars : Nat) : Int :=
  (GrindScalarCoeff.i64 nVars 0 0 0).accEval ctx as

private theorem acc128Val_of_zero_slice (as : List (BitVec 64)) (s : Nat)
    (h0 : as.getD (4 * s) 0#64 = 0#64) (h1 : as.getD (4 * s + 1) 0#64 = 0#64)
    (h2 : as.getD (4 * s + 2) 0#64 = 0#64) (h3 : as.getD (4 * s + 3) 0#64 = 0#64) :
    acc128Val as s = 0 := by
  unfold acc128Val acc128Pos acc128Neg; rw [h0, h1, h2, h3]; rfl

public theorem acc128Eval_zero (ctx : Context) (as : List (BitVec 64)) (nVars : Nat)
    (hz : ∀ k, k < 4 * (nVars + 1) → as.getD k 0#64 = 0#64) :
    acc128Eval ctx as nVars = 0 :=
  (GrindScalarCoeff.i64 nVars 0 0 0).accEval_zero ctx as fun s hs =>
    have hs' : s < nVars + 1 := hs
    acc128Val_of_zero_slice as s
      (hz (4 * s) (Nat.mul_lt_mul_of_pos_left hs' (by decide)))
      (hz (4 * s + 1) (mul4_add_lt hs' (by decide)))
      (hz (4 * s + 2) (mul4_add_lt hs' (by decide)))
      (hz (4 * s + 3) (mul4_add_lt hs' (by decide)))

private theorem acc128Val_slice_take (as : List (BitVec 64)) (s : Nat) :
    acc128Val ((as.drop (4 * s)).take 4) 0 = acc128Val as s := by
  have hget : ∀ k, k < 4 → ((as.drop (4 * s)).take 4).getD k 0#64 = as.getD (4 * s + k) 0#64 :=
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hk, List.getElem?_drop]
  unfold acc128Val acc128Pos acc128Neg
  rw [Nat.mul_zero, Nat.zero_add, hget 0 (by decide), Nat.add_zero,
    hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private theorem acc128Val_replace_self (as slot : List (BitVec 64)) (s : Nat)
    (hbnd : 4 * s + 4 ≤ as.length) (hslen : slot.length = 4) :
    acc128Val (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)) s = acc128Val slot 0 := by
  have ht : (as.take (4 * s)).length = 4 * s :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ 4) hbnd)
  have h12 : (as.take (4 * s) ++ slot).length = 4 * s + 4 := by
    rw [List.length_append, ht, hslen]
  have hget : ∀ k, k < 4 →
      (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).getD (4 * s + k) 0#64 = slot.getD k 0#64 :=
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (h12.symm ▸ Nat.add_lt_add_left hk (4 * s)),
        List.getElem?_append_right (ht.symm ▸ Nat.le_add_right (4 * s) k),
        ht, Nat.add_sub_cancel_left]
  have h0 : (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).getD (4 * s) 0#64 =
      slot.getD 0 0#64 := hget 0 (by decide)
  unfold acc128Val acc128Pos acc128Neg
  rw [Nat.mul_zero, Nat.zero_add, h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private theorem acc128Val_replace_other (as slot : List (BitVec 64)) (s s' : Nat)
    (hbnd : 4 * s + 4 ≤ as.length) (hslen : slot.length = 4) (hne : s' ≠ s) :
    acc128Val (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)) s' = acc128Val as s' := by
  have ht : (as.take (4 * s)).length = 4 * s :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ 4) hbnd)
  have h12 : (as.take (4 * s) ++ slot).length = 4 * s + 4 := by
    rw [List.length_append, ht, hslen]
  have hget : ∀ k, k < 4 →
      (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).getD (4 * s' + k) 0#64 =
        as.getD (4 * s' + k) 0#64 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hlt4 : 4 * s' + k < 4 * s := mul4_add_lt hlt hk
      rw [List.getElem?_append_left (h12.symm ▸ Nat.lt_of_lt_of_le hlt4 (Nat.le_add_right _ 4)),
        List.getElem?_append_left (ht.symm ▸ hlt4), List.getElem?_take_of_lt hlt4]
    · have hge4 : 4 * s + 4 ≤ 4 * s' + k :=
        Nat.le_trans (mul4_add4_le hgt) (Nat.le_add_right _ k)
      rw [List.getElem?_append_right (h12.symm ▸ hge4), h12, List.getElem?_drop,
        Nat.add_sub_of_le hge4]
  have h0 : (as.take (4 * s) ++ slot ++ as.drop (4 * s + 4)).getD (4 * s') 0#64 =
      as.getD (4 * s') 0#64 := hget 0 (by decide)
  unfold acc128Val acc128Pos acc128Neg
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private theorem acc128Eval_add_mul (ctx : Context) (as as' : List (BitVec 64))
    (f : Fact) (w : Int) (nVars : Nat) (hfLen : f.coeffs.length = nVars)
    (h0 : acc128Val as' 0 = acc128Val as 0 + w * f.const)
    (hv : ∀ v, v < nVars → acc128Val as' (v + 1) = acc128Val as (v + 1) + w * f.coeffs.getD v 0) :
    acc128Eval ctx as' nVars = acc128Eval ctx as nVars + w * f.eval ctx :=
  (GrindScalarCoeff.i64 nVars 0 0 0).accEval_add_mul ctx as as' f w hfLen h0 hv

/-! ## 2. Shared Accumulator Loop Helper Lemmas -/

private theorem carve_acc_and_fact {facts acc : BitVec 64} {fs as : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {s idx : Nat}
    (h4s : 4 * s + 4 ≤ as.length) (hidx : idx < fs.length)
    (hm : (array64 facts fs ⋆ array64 acc as ⋆ R) m) :
    (array64 (acc + BitVec.ofNat 64 (8 * (4 * s))) ((as.drop (4 * s)).take 4) ⋆
      cell64 (facts + BitVec.ofNat 64 (8 * idx)) (fs[idx]'hidx) ⋆
      (array64 acc (as.take (4 * s)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (4 * s + 4))) (as.drop (4 * s + 4)) ⋆
        array64 facts (fs.take idx) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (idx + 1))) (fs.drop (idx + 1)) ⋆ R)) m := by
  rw [array64_cell_out facts fs idx hidx, array64_slice_out acc as (4 * s) 4 h4s] at hm
  fperm hm

private theorem uncarve_acc_and_fact {facts acc v' : BitVec 64} {fs as : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {s idx : Nat}
    (h4s : 4 * s + 4 ≤ as.length) (hidx : idx < fs.length)
    (hm' : (array64 (acc + BitVec.ofNat 64 (8 * (4 * s))) ((as.drop (4 * s)).take 4) ⋆
      cell64 (facts + BitVec.ofNat 64 (8 * idx)) v' ⋆
      (array64 acc (as.take (4 * s)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (4 * s + 4))) (as.drop (4 * s + 4)) ⋆
        array64 facts (fs.take idx) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (idx + 1))) (fs.drop (idx + 1)) ⋆ R)) m') :
    (array64 facts (fs.set idx v') ⋆ array64 acc as ⋆ R) m' := by
  rw [← array64_cell_in facts fs idx v' hidx, array64_slice_out acc as (4 * s) 4 h4s]
  fperm hm'

private theorem acc128_mul_add_slot_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {facts acc : BitVec 64} {fs asS : List (BitVec 64)} {R : Mem 64 → Prop} {mS : Mem 64}
    {nVars stride id : Nat} {fbase w s : BitVec 64} {Js : Cont [i64]}
    (hstrEq : stride = nVars + 3) (hasLen : asS.length = 4 * (nVars + 1) + 4)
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
  have h4sBnd : 4 * s.toNat + 4 ≤ asS.length := mul4_add4_le_acc hsLt hasLen
  have hidxLt : id * stride + 2 + s.toNat < fs.length := slot_idx_lt hstrEq hfbaseBnd hsLt
  refine Common.wp_step_mul_i64 (Common.wp_step_mul_i64 (Common.wp_step_add_i64
    (Common.wp_step_add_i64 (Common.wp_step_add_i64 ?_))))
  refine wp_load64_off (id * stride + 2 + s.toNat)
    (bv64_fbase_slot_addr facts fbase s (id * stride) hfbaseEq) hidxLt (Common.sep2_1 hmS) ?_
  refine Common.call_step hMulAdd ?_
  dsimp only [liaAcc128MulAddSpec, vals, Tup.map, Arg.val]
  have hslice := array64_slice_out acc asS (4 * s.toNat) 4 h4sBnd
  have hmSplit : (array64 (acc + ((4 : BitVec 64) * s) * (8 : BitVec 64))
      ((asS.drop (4 * s.toNat)).take 4) ⋆
      (array64 acc (asS.take (4 * s.toNat)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (4 * s.toNat + 4))) (asS.drop (4 * s.toNat + 4)) ⋆
        array64 facts fs ⋆ R)) mS := by
    rw [bv64_mul4_mul8 s]; rw [hslice] at hmS; fperm hmS
  refine ⟨(asS.drop (4 * s.toNat)).take 4, _, take_drop_len h4sBnd, hmSplit, ?_⟩
  intro ret slot' m' hret hslotLen hm' hok
  let as' := asS.take (4 * s.toNat) ++ slot' ++ asS.drop (4 * s.toNat + 4)
  have has'Len : as'.length = asS.length := replace4_length asS slot' (4 * s.toNat) h4sBnd hslotLen
  have hmRe : (array64 facts fs ⋆ array64 acc as' ⋆ R) m' := by
    rw [bv64_mul4_mul8 s] at hm'
    rw [← array64_slice_in acc asS slot' (4 * s.toNat) 4 h4sBnd hslotLen]; fperm hm'
  refine Common.wp_jnz_eq (fun _ => hFail as' m' has'Len hmRe) fun hne => ?_
  have hval := hok (bv64_eq1 hret hne)
  rw [acc128Val_slice_take asS s.toNat] at hval
  have hval' : acc128Val as' s.toNat =
      acc128Val asS s.toNat + w.toInt * (fs.getD (id * stride + 2 + s.toNat) 0#64).toInt := by
    rw [acc128Val_replace_self asS slot' s.toNat h4sBnd hslotLen, hval,
      getD0_eq_getElem fs _ hidxLt]
  exact Common.wp_step_add_i64 (hNext as' m' has'Len hmRe hval' fun s' hs' =>
    acc128Val_replace_other asS slot' s.toNat s' h4sBnd hslotLen hs')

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
    rw [BitVec.toNat_mul, hnslots, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (acc_slots_lt64 hnvLe)]
  let I_z : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨z, ()⟩ mZ =>
    ∃ asZ : List (BitVec 64), asZ.length = as.length ∧ (array64 acc asZ ⋆ R) mZ ∧
      z.toNat ≤ 4 * (nVars + 1) ∧ ∀ u, u < z.toNat → asZ.getD u 0#64 = 0#64
  refine wp_while_record_mem id (fun p => 4 * (nVars + 1) - p.1.toNat) I_z
    (fun Jz hJz => hJz (0#64, ()) m
      ⟨as, rfl, hm, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jz ⟨z, ⟨⟩⟩ mZ ⟨asZ, hasZLen, hmZ, hzLe, hz0⟩ hZRec
  dsimp only [Blocks.get, id_eq]
  refine Common.wp_step_mul_i64 (wp_ult_jnz (a := z) (b := 4#64 * nslotsBv)
    (fun hzLt0 => ?_) (fun hzGe0 => ?_))
  · have hzLt : z.toNat < 4 * (nVars + 1) := h4nslots ▸ hzLt0
    have hzLtA : z.toNat < asZ.length :=
      (hasZLen.trans hasLen) ▸ Nat.lt_of_lt_of_le hzLt (Nat.le_add_right _ 4)
    have hz1 : (z + 1#64).toNat = z.toNat + 1 :=
      bv64_add1_toNat z (Nat.lt_of_le_of_lt hzLt (acc_slots_lt64 hnvLe))
    refine wp_store64_off z.toNat (Common.addr_mul8_var acc z) hzLtA hmZ fun m' hm' =>
      Common.wp_step_add_i64 (hZRec (z + 1#64, ()) m'
        (Nat.sub_lt_sub_left hzLt (hz1 ▸ Nat.lt_succ_self _))
        ⟨asZ.set z.toNat 0#64, List.length_set.trans hasZLen, hm', hz1 ▸ hzLt, fun u hu => ?_⟩)
    rw [hz1] at hu
    by_cases heq : u = z.toNat
    · exact heq ▸ getD0_set_self asZ z.toNat 0#64 hzLtA
    · rw [getD0_set_ne _ _ _ _ heq]
      exact hz0 u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
  · exact hDone asZ mZ hasZLen hmZ (Nat.le_antisymm hzLe (h4nslots ▸ hzGe0) ▸ hz0)

public noncomputable abbrev eFastAccumLoop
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
  · have hsLt : s.toNat < nVars + 1 := hnslots ▸ hsLt0
    have hs1 : (s + 1#64).toNat = s.toNat + 1 :=
      bv64_add1_toNat s (Nat.lt_of_le_of_lt hsLt (nslots_lt64 hnvLe))
    refine acc128_mul_add_slot_step hMulAdd (asS := asS) (R := R)
      hstrEq (hasSLen.trans hasJLen) hfbaseEq hfbaseBnd hsLt hmS
      (fun as' m' hl hm' => hFail as' m' (hl.trans hasSLen) hm') ?_
    intro as' m' hl hm' hself hother
    refine hSRec (s + 1#64, ()) m' (Nat.sub_lt_sub_left hsLt (hs1 ▸ Nat.lt_succ_self _))
      ⟨as', hl.trans hasSLen, hm', hs1 ▸ hsLt, ?_, ?_⟩
    · intro u hu; rw [hs1] at hu
      by_cases heq : u = s.toNat
      · rw [heq, hself, hSrest s.toNat (le_refl _)]
      · rw [hother u heq]; exact hSdone u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
    · intro u hge; rw [hs1] at hge
      rw [hother u (Nat.ne_of_gt hge)]; exact hSrest u (Nat.le_of_succ_le hge)
  · exact hDone asS mS hasSLen hmS (Nat.le_antisymm hsLe (hnslots ▸ hsGe0) ▸ hSdone)

public noncomputable abbrev eFastFinishSlotAddr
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

private theorem wp_fast_finish_slot_addr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {acc facts dst s : BitVec 64} {call : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {base : Nat} (hdst : dst.toNat = base)
    (hk : wp Γ Q X (call (acc + BitVec.ofNat 64 (8 * (4 * s.toNat)))
      (facts + BitVec.ofNat 64 (8 * (base + 2 + s.toNat)))) m) :
    wp Γ Q X (eFastFinishSlotAddr acc facts dst s call) m := by
  refine Common.wp_step_mul_i64 (Common.wp_step_mul_i64 (Common.wp_step_add_i64
    (Common.wp_step_mul_i64 (Common.wp_step_add_i64 (Common.wp_step_mul_i64
      (Common.wp_step_add_i64 (Common.wp_step_mul_i64 (Common.wp_step_add_i64 ?_))))))))
  dsimp only [Arg.val]
  rw [bv64_mul4_mul8 s, bv64_dst_slot_addr facts dst s base hdst]
  exact hk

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
  have h4sBnd : 4 * s.toNat + 4 ≤ as.length := mul4_add4_le_acc hsLt hasLen
  have hidxLt : nFacts * stride + 2 + s.toNat < fsS.length := slot_idx_lt hstrEq hdstBnd hsLt
  refine wp_fast_finish_slot_addr hdstEq (Common.call_step hFin ?_)
  dsimp only [liaAcc128FinishSpec, vals, Tup.map, Arg.val]
  refine ⟨(as.drop (4 * s.toNat)).take 4, fsS[nFacts * stride + 2 + s.toNat]'hidxLt, _,
    take_drop_len h4sBnd, carve_acc_and_fact h4sBnd hidxLt hmS, fun ret v' m' hret hm' hok => ?_⟩
  exact hNext ret v' m' hret (uncarve_acc_and_fact h4sBnd hidxLt hm') fun h1 =>
    acc128Val_slice_take as s.toNat ▸ hok h1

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
    hnvLe hstrEq hasLen hdstEq hdstBnd hsLt hmS fun ret v' m' hret hm' hok => ?_
  exact Common.wp_jnz_eq (fun _ => hFail _ m' List.length_set hm') fun hne =>
    Common.wp_step_add_i64 (hNext v' m' hm' (hok (bv64_eq1 hret hne)))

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
  have h4sBnd : 4 * s.toNat + 4 ≤ as.length := mul4_add4_le_acc hsLt hasLen
  have hidxLt : nFacts * stride + 2 + s.toNat < fsS.length := slot_idx_lt hstrEq hdstBnd hsLt
  refine wp_fast_finish_slot_addr hdstEq (Common.call_step hFinMod ?_)
  dsimp only [liaAcc128FinishModSpec, vals, Tup.map, Arg.val]
  refine ⟨(as.drop (4 * s.toNat)).take 4, fsS[nFacts * stride + 2 + s.toNat]'hidxLt, _,
    take_drop_len h4sBnd, carve_acc_and_fact h4sBnd hidxLt hmS, fun ret v' m' hret hm' hok => ?_⟩
  exact hNext ret v' m' hret (uncarve_acc_and_fact h4sBnd hidxLt hm') fun h1 =>
    let ⟨hdp, hdl, hv, _⟩ := hok h1
    ⟨hdp, hdl, acc128Val_slice_take as s.toNat ▸ hv⟩

/-! ## 3. `lia_farkas_fast_wp` -/

private theorem farkas_accum_step_holds (ctx : Context) (f : Fact) (w : BitVec 64)
    (outKind : Nat) (accOld : Int) (hfHolds : f.holds ctx)
    (hok : (outKind = 0 ∧ ((f.kind = 0 ∧ (w >>> 63#64) = 0#64) ∨ f.kind = 1)) ∨
           (outKind = 1 ∧ f.kind = 1))
    (hInv : (outKind = 0 → accOld ≤ 0) ∧ (outKind = 1 → accOld = 0)) :
    (outKind = 0 → accOld + w.toInt * f.eval ctx ≤ 0) ∧
    (outKind = 1 → accOld + w.toInt * f.eval ctx = 0) :=
  GrindScalarCoeff.farkas_weight_step_holds ctx f w.toInt outKind accOld hfHolds
    (hok.imp (fun ⟨hk0, h⟩ => ⟨hk0, h.imp (fun ⟨hfk, hw0⟩ => ⟨hfk, by
      have hsh : w.toNat / 2 ^ 63 = 0 := by
        have : (w >>> (63 : Nat)).toNat = 0 := by
          rw [show w >>> (63 : Nat) = w >>> 63#64 from rfl, hw0]; rfl
        rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      have hlt63 : w.toNat < 2 ^ 63 :=
        Nat.lt_of_not_ge fun hge => Nat.ne_of_gt (Nat.div_pos hge (by decide)) hsh
      rw [bv64_toInt_of_lt_pow63 w hlt63]; exact Int.natCast_nonneg _⟩) id⟩) id)
    hInv

public theorem acc128Eval_step_of_sdone (ctx : Context) (asJ asS fs : List (BitVec 64))
    (nVars stride idNat : Nat) (w : BitVec 64)
    (hSdone : ∀ u, u < nVars + 1 →
      acc128Val asS u = acc128Val asJ u + w.toInt * (fs.getD (idNat * stride + 2 + u) 0#64).toInt) :
    acc128Eval ctx asS nVars =
      acc128Eval ctx asJ nVars + w.toInt * (decodeFastFact fs nVars stride idNat).eval ctx := by
  apply acc128Eval_add_mul ctx asJ asS (decodeFastFact fs nVars stride idNat) w.toInt nVars
    (decodeFastFact_coeffs_length fs nVars stride idNat)
    (by
      have h0 := hSdone 0 (Nat.zero_lt_succ _)
      rw [Nat.add_zero] at h0; exact h0)
  intro v hv
  have h1 := add2_succ_eq_add3 (idNat * stride) v ▸ hSdone (v + 1) (Nat.succ_lt_succ hv)
  have h2 : (decodeFastFact fs nVars stride idNat).coeffs.getD v 0 =
      (fs.getD (idNat * stride + 3 + v) 0#64).toInt := by
    unfold decodeFastFact; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
      Option.map_some, Option.getD_some]
  rwa [h2]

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
  obtain ⟨hdstEq, hdstBnd, _, _, _⟩ := fast_slot_mul_props nfBv stBv nVars nFacts
    maxFacts stride fs.length hnvLe hmfLe hstrEq hnfLt hfsLen hnfVal hstBv
  have hdst0Lt : nFacts * stride < fs.length := base_lt_of_stride hstrEq hdstBnd
  have hdst1Lt : nFacts * stride + 1 < fs.length := base_add1_lt_of_stride hstrEq hdstBnd
  have hkVal : kindArg.val = kindVal := arg_val_eq hkindArg
  have hdVal : divArg.val = divVal := arg_val_eq hdivArg
  refine Common.wp_step_mul_i64 ?_
  refine wp_store64_off (nFacts * stride) (addr_mul8 facts (nfBv * stBv) _ hdstEq)
    hdst0Lt (Common.sep4_3 hmJ) fun m1 hm1 => ?_
  refine Common.wp_step_add_i64 ?_
  refine wp_store64_off (nFacts * stride + 1)
    (bv64_add_const_mul8 facts (nfBv * stBv) (nFacts * stride) 1 hdstEq)
    (Common.set_lt hdst1Lt) hm1 fun m2 hm2 => ?_
  rw [hkVal, hdVal] at hm2
  let pk2 := (fs.set (nFacts * stride) kindVal).set (nFacts * stride + 1) divVal
  have hpk2Len : pk2.length = fs.length := List.length_set.trans List.length_set
  have hpk2Pres : ∀ idx, idx < nFacts →
      decodeFastFact pk2 nVars stride idx = decodeFastFact fs nVars stride idx := fun idx hidx => by
    dsimp only [pk2]
    rw [decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_add_right _ 1) idx hidx,
      decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_refl _) idx hidx]
  have hpk2Hdr : pk2.getD (nFacts * stride) 0#64 = kindVal ∧
      pk2.getD (nFacts * stride + 1) 0#64 = divVal :=
    ⟨by rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),
          getD0_set_self _ _ _ hdst0Lt],
     getD0_set_self _ _ _ (Common.set_lt hdst1Lt)⟩
  let I_fin : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨s, ()⟩ mF =>
    ∃ fsF : List (BitVec 64), fsF.length = fs.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆ R) mF ∧
      s.toNat ≤ nVars + 1 ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fsF nVars stride idx = decodeFastFact fs nVars stride idx) ∧
      fsF.getD (nFacts * stride) 0#64 = kindVal ∧
      fsF.getD (nFacts * stride + 1) 0#64 = divVal ∧
      ∀ u, u < s.toNat → slotPred u (fsF.getD (nFacts * stride + 2 + u) 0#64)
  refine wp_while_record_mem id (fun p => (nVars + 1) - p.1.toNat) I_fin
    (fun Jf hJf => hJf (0#64, ()) m2
      ⟨pk2, hpk2Len, Common.sep4_3_back hm2, Nat.zero_le _, hpk2Pres, hpk2Hdr.1, hpk2Hdr.2,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jf ⟨s, ⟨⟩⟩ mF ⟨fsF, hfsFLen, hmF, hsLe, hFPres, hFk, hFd, hFvals⟩ hFRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hsLt0 => ?_) (fun hsGe0 => ?_)
  · have hsLt : s.toNat < nVars + 1 := hnslots ▸ hsLt0
    have hs1 : (s + 1#64).toNat = s.toNat + 1 :=
      bv64_add1_toNat s (Nat.lt_of_le_of_lt hsLt (nslots_lt64 hnvLe))
    refine hSlot s fsF mF Jf hsLt hfsFLen hdstEq hmF fun v' m' hm' hv' =>
      hFRec (s + 1#64, ()) m' (Nat.sub_lt_sub_left hsLt (hs1 ▸ Nat.lt_succ_self _))
        ⟨fsF.set (nFacts * stride + 2 + s.toNat) v',
          List.length_set.trans hfsFLen, hm', hs1 ▸ hsLt, ?_, ?_, ?_, ?_⟩
    · intro idx hidx
      rw [decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq
        (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) idx hidx]
      exact hFPres idx hidx
    · rw [getD0_set_ne _ _ _ _
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
          (Nat.le_add_right _ _)))]
      exact hFk
    · rw [getD0_set_ne _ _ _ _
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
          (Nat.le_add_right _ _)))]
      exact hFd
    · intro u hu; rw [hs1] at hu
      by_cases heq : u = s.toNat
      · rw [heq, getD0_set_self _ _ _ (slot_idx_lt hstrEq (hfsFLen.symm ▸ hdstBnd) hsLt)]
        exact hv'
      · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
        exact hFvals u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
  · have hsEq : s.toNat = nVars + 1 := Nat.le_antisymm hsLe (hnslots ▸ hsGe0)
    refine Common.wp_step_mul_i64 (Common.wp_step_add_i64 (Common.wp_step_add_i64 ?_))
    refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl) (hmsLen ▸ by decide)
      (Common.sep4_2 hmF) fun mm1 hmm1 => ?_
    refine wp_store64_off 6 (by dsimp only [Arg.val]; rfl)
      (List.length_set.trans hmsLen ▸ by decide) hmm1 fun mm2 hmm2 => ?_
    exact hOk _ fsF mm2 (List.length_set.trans (List.length_set.trans hmsLen)) hfsFLen
      (Common.sep4_2_back hmm2) (hnfBv ▸ rfl) hFPres hFk hFd (hsEq ▸ hFvals)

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
      hnvLe hstrEq hasJLen hdstEq hdstBnd hsLt (by fperm hmF)
      (fun fs' m' hfl hm' => hFail fs' m' (hfl.trans hfsFLen) (by fperm hm'))
      (fun v' m' hm' hv' => hStep v' m' (by fperm hm') hv')
  · intro ms' fsF m' hms'Len hfsFLen hm' hm2Eq hFPres hFk _ hFvals
    refine hOk ms' fsF m' hms'Len hfsFLen hm' hm2Eq hFPres fun ctx hAll =>
      (GrindScalarCoeff.i64 nVars maxFacts 0 stride).farkas_rule_holds ctx asJ fsF nFacts
        outKind.toNat hokLe (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hFk])
        (hFvals 0 (Nat.zero_lt_succ _))
        (fun v hv => by
          have hv' : v < nVars := hv
          unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv',
            Option.map_some, Option.getD_some]
          exact add2_succ_eq_add3 (nFacts * stride) v ▸ hFvals (v + 1) (Nat.succ_lt_succ hv'))
        (hInv ctx hAll)

private theorem lia_farkas_fast_j_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {cert mPtr facts acc : BitVec 64} {cs ms fs asJ : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} {nVars nFacts maxFacts stride : Nat}
    {nfBv stBv nslotsBv outKind offJ j : BitVec 64} {Jj : Cont [i64, i64]}
    (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3)
    (hnfLe : nFacts ≤ maxFacts) (hfsLen : fs.length = maxFacts * stride)
    (hasJLen : asJ.length = 4 * (nVars + 1) + 4)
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
  have hoff0Lt : offJ.toNat < cs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hoffJBnd
  have hoff1Lt : offJ.toNat + 1 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hoffJBnd
  refine wp_load64_off offJ.toNat (Common.addr_mul8_var cert offJ) hoff0Lt (Common.sep4_1 hmJ) ?_
  let fid := cs[offJ.toNat]'hoff0Lt
  refine Common.wp_step_add_i64 ?_
  refine wp_load64_off (offJ.toNat + 1) (bv64_add_const_mul8 cert offJ offJ.toNat 1 rfl)
    hoff1Lt (Common.sep4_1 hmJ) ?_
  let w := cs[offJ.toNat + 1]'hoff1Lt
  refine Common.wp_step_add_i64 ?_
  refine Common.wp_jnz_uge (fun _ => hFail asJ mJ rfl hmJ) fun hidLt0 => ?_
  have hidLt : fid.toNat < nFacts := hnfVal ▸ hidLt0
  refine Common.wp_jnz_eq (fun _ => hFail asJ mJ rfl hmJ) fun _ => ?_
  obtain ⟨hfbaseEq, hfbaseBnd, _, _, _⟩ := fast_slot_mul_props fid stBv nVars fid.toNat
    maxFacts stride fs.length hnvLe hmfLe hstrEq (Nat.lt_of_lt_of_le hidLt hnfLe) hfsLen
    rfl hstVal
  have hfkLt : fid.toNat * stride < fs.length := base_lt_of_stride hstrEq hfbaseBnd
  refine Common.wp_step_mul_i64 ?_
  refine wp_load64_off (fid.toNat * stride) (addr_mul8 facts (fid * stBv) _ hfbaseEq)
    hfkLt (Common.sep4_3 hmJ) ?_
  let fkind := fs[fid.toNat * stride]'hfkLt
  have hfkindEq : fkind.toNat = (decodeFastFact fs nVars stride fid.toNat).kind := by
    unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem fs _ hfkLt]
  refine Common.gc_wp_join_tup _ _ (fun _ mChk => mJ = mChk ∧
    ((outKind.toNat = 0 ∧ (((decodeFastFact fs nVars stride fid.toNat).kind = 0 ∧
        (w >>> 63#64) = 0#64) ∨ (decodeFastFact fs nVars stride fid.toNat).kind = 1)) ∨
     (outKind.toNat = 1 ∧ (decodeFastFact fs nVars stride fid.toNat).kind = 1))) ?_ ?_
  · rintro ⟨⟩ mChk ⟨rfl, hWOk⟩
    refine acc128_mul_add_loop hMulAdd (fbaseBv := fid * stBv) (nslotsBv := nslotsBv) (w := w)
      (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
      hnvLe hstrEq hasJLen hfbaseEq hfbaseBnd hnslots (by fperm hmJ)
      (fun as' m' hal hm' => hFail as' m' hal (by fperm hm')) fun asS mS hasSLen hmS hSdone =>
      Common.wp_step_add_i64 (hNext fid w asS mS hasSLen (by fperm hmS) hidLt hWOk hSdone)
  · intro Js hJs
    refine Common.wp_jnz_eq (fun hok0 => ?_) (fun hokNe0 => ?_)
    · change outKind = 0#64 at hok0
      refine Common.wp_jnz_ugt (fun _ => hFail asJ mJ rfl hmJ) fun hfkLe1 => ?_
      refine Common.wp_jnz_eq (fun hfk0 => ?_) (fun hfkNe0 => ?_)
      · change fkind = 0#64 at hfk0
        refine Common.wp_step_lshr_i64 ?_
        refine Common.wp_jnz_ne (fun _ => hFail asJ mJ rfl hmJ) fun hw0 => ?_
        exact hJs () mJ ⟨rfl, Or.inl ⟨hok0 ▸ rfl, Or.inl ⟨hfkindEq ▸ hfk0 ▸ rfl, hw0⟩⟩⟩
      · have hfk1 : fkind.toNat = 1 := Nat.le_antisymm hfkLe1 (bv64_pos_of_ne0 hfkNe0)
        exact hJs () mJ ⟨rfl, Or.inl ⟨hok0 ▸ rfl, Or.inr (hfkindEq ▸ hfk1)⟩⟩
    · refine Common.wp_jnz_ne (fun _ => hFail asJ mJ rfl hmJ) fun hfk1 => ?_
      change fkind = 1#64 at hfk1
      have hok1 : outKind.toNat = 1 := Nat.le_antisymm hokLe (bv64_pos_of_ne0 hokNe0)
      exact hJs () mJ ⟨rfl, Or.inr ⟨hok1, hfkindEq ▸ hfk1 ▸ rfl⟩⟩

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
  have hmsGet : ∀ i (hi : i < 8), ms[i]'(hmsLen ▸ hi) = ms.getD i 0#64 :=
    fun i hi => (getD0_eq_getElem ms i (hmsLen ▸ hi)).symm
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_farkas_fast_body]
  refine wp_load64_off 0 (by dsimp only [Arg.val]; rfl) (hmsLen ▸ by decide) (Common.sep4_2 hm) ?_
  refine wp_load64_off 1 (by dsimp only [Arg.val]; rfl) (hmsLen ▸ by decide) (Common.sep4_2 hm) ?_
  refine wp_load64_off 2 (by dsimp only [Arg.val]; rfl) (hmsLen ▸ by decide) (Common.sep4_2 hm) ?_
  refine wp_load64_off 5 (by dsimp only [Arg.val]; rfl) (hmsLen ▸ by decide) (Common.sep4_2 hm) ?_
  refine wp_load64_off 6 (by dsimp only [Arg.val]; rfl) (hmsLen ▸ by decide) (Common.sep4_2 hm) ?_
  have hms0 := hmsGet 0 (by decide); have hms1 := hmsGet 1 (by decide)
  have hms2 := hmsGet 2 (by decide); have hms5 := hmsGet 5 (by decide)
  have hms6 := hmsGet 6 (by decide)
  refine Common.wp_jnz_uge (fun _ => hFail0 fs as m rfl rfl hm) fun hnfLt0 => ?_
  have hnfLt : nFacts < maxFacts := by
    dsimp only [nFacts, maxFacts]; rwa [← hms1, ← hms2]
  have hlt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoff2Lt64 : off0 + 2 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right hlt58 2) (by decide)
  have hoff2ToNat : (ms[6]'(hmsLen ▸ by decide) + 2#64).toNat = off0 + 2 :=
    (bv64_add_k_toNat _ 2 (by rw [hms6]; exact hoff2Lt64)).trans (by rw [hms6])
  refine Common.wp_step_add_i64 ?_
  refine Common.wp_jnz_ugt (fun _ => hFail0 fs as m rfl rfl hm) fun hoff2Le => ?_
  have hoff2 : off0 + 2 ≤ cs.length := by
    change (ms[6]'(hmsLen ▸ by decide) + 2#64).toNat ≤ cwords.toNat at hoff2Le
    rwa [hoff2ToNat, hcwords] at hoff2Le
  have hoff0Lt : off0 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hoff2
  have hoff1Lt : off0 + 1 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hoff2
  refine wp_load64_off off0 (addr_mul8 cert _ off0 (by dsimp only [Arg.val]; rw [hms6]))
    hoff0Lt (Common.sep4_1 hm) ?_
  let outKind := cs[off0]'hoff0Lt
  refine Common.wp_step_add_i64 ?_
  refine wp_load64_off (off0 + 1)
    (bv64_add_const_mul8 cert _ off0 1 (by dsimp only [Arg.val]; rw [hms6]))
    hoff1Lt (Common.sep4_1 hm) ?_
  let k := cs[off0 + 1]'hoff1Lt
  refine Common.wp_step_add_i64 ?_
  refine Common.wp_jnz_ugt (fun _ => hFail0 fs as m rfl rfl hm) fun hokLe0 => ?_
  have hokLe : outKind.toNat ≤ 1 := hokLe0
  refine Common.wp_jnz_eq (fun _ => hFail0 fs as m rfl rfl hm) fun hkNe0 => ?_
  have hkPos : 0 < k.toNat := bv64_pos_of_ne0 hkNe0
  refine Common.wp_jnz_ugt (fun _ => hFail0 fs as m rfl rfl hm) fun hkLe0 => ?_
  have hkLe : k.toNat ≤ 0x0fffffff := hkLe0
  refine Common.wp_step_mul_i64 (Common.wp_step_add_i64 ?_)
  refine Common.wp_jnz_ugt (fun _ => hFail0 fs as m rfl rfl hm) fun hkBnd0 => ?_
  have h2kToNat : (2#64 * k).toNat = 2 * k.toNat :=
    bv64_mul_toNat 2#64 k (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hkLe) (by decide))
  have hkBnd : off0 + 2 + 2 * k.toNat ≤ cs.length := by
    change ((ms[6]'(hmsLen ▸ by decide) + 2#64) + 2#64 * k).toNat ≤ cwords.toNat at hkBnd0
    have hsum : ((ms[6]'(hmsLen ▸ by decide) + 2#64) + 2#64 * k).toNat =
        off0 + 2 + 2 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hoff2ToNat, h2kToNat]; exact off_add_2k_lt64 hlt58 hkLe),
        hoff2ToNat, h2kToNat]
    rwa [hsum, hcwords] at hkBnd0
  refine Common.wp_step_add_i64 ?_
  let nslotsBv := ms[0]'(hmsLen ▸ by decide) + 1#64
  have hnslots : nslotsBv.toNat = nVars + 1 :=
    (bv64_add1_toNat _ (by rw [hms0]; exact nslots_lt64 hnvLe)).trans (by rw [hms0])
  refine acc128_zero_loop (acc := acc) (m := m) (nslotsBv := nslotsBv)
    (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R)
    hnvLe hasLen hnslots (Common.sep4_4 hm) ?_
  intro asZ mZ hasZLen hmZ0 hz0
  have hmZ : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
      array64 acc asZ ⋆ R) mZ := Common.sep4_4_back hmZ0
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
    (fun Jj hJj => hJj (ms[6]'(hmsLen ▸ by decide) + 2#64, 0#64, ()) mZ
      ⟨asZ, hasZLen, hmZ, Nat.zero_le _, hoff2ToNat.trans (Nat.add_zero _).symm,
        fun ctx _ => by rw [hEval0 ctx]; exact ⟨fun _ => le_refl _, fun _ => rfl⟩⟩) ?_
  rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨asJ, hasJLen, hmJ, hjLe, hoffJ, hInvJ⟩ hJRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hjLt => ?_) (fun hjGe => ?_)
  · have hoffJBnd : offJ.toNat + 2 ≤ cs.length := hoffJ ▸ offJ_add2_le hjLt hkBnd
    refine lia_farkas_fast_j_step hMulAdd hnvLe hmfLe hstrEq hnfLe hfsLen
      (hasJLen.trans hasLen) (by rw [hms1]) (by rw [hms5]) hnslots hokLe hoffJBnd hmJ
      (fun as' m' hal hm' => hFail0 fs as' m' rfl (hal.trans hasJLen) hm') ?_
    intro id w asS mS hasSLen hmS hidLt hWOk hSdone
    have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
      bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hjLt hkLe) (by decide))
    have ho2 : (offJ + 2#64).toNat = offJ.toNat + 2 :=
      bv64_add_k_toNat offJ 2 (Nat.lt_trans (Nat.lt_of_le_of_lt hoffJBnd hcsLt) (by decide))
    refine hJRec (offJ + 2#64, j + 1#64, ()) mS
      (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
      ⟨asS, hasSLen.trans hasJLen, hmS, hj1 ▸ hjLt,
        by rw [ho2, hj1, hoffJ, Nat.mul_succ, Nat.add_assoc], ?_⟩
    intro ctx hAll
    rw [acc128Eval_step_of_sdone ctx asJ asS fs nVars stride id.toNat w hSdone]
    exact farkas_accum_step_holds ctx (decodeFastFact fs nVars stride id.toNat) w
      outKind.toNat (acc128Eval ctx asJ nVars) (hAll id.toNat hidLt) hWOk (hInvJ ctx hAll)
  · have hjEq : j.toNat = k.toNat := Nat.le_antisymm hjLe hjGe
    refine lia_farkas_fast_finish_tail hFin
      (nfBv := ms[1]'(hmsLen ▸ by decide)) (stBv := ms[5]'(hmsLen ▸ by decide))
      (nslotsBv := nslotsBv) (outKind := outKind) (offJ := offJ)
      hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen (hasJLen.trans hasLen)
      hms1 (by rw [hms1]) (by rw [hms5]) hnslots hokLe hmJ hInvJ
      (fun fs' m' hfl hm' => hFail0 fs' asJ m' hfl hasJLen hm') ?_
    intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq hFPres hFholds
    refine hQ 1#64 ms' fs' asJ m' (Or.inr rfl) hms'Len hfs'Len hasJLen hm' fun _ => ?_
    have hoffGe : off0 ≤ offJ.toNat :=
      hoffJ ▸ Nat.le_trans (Nat.le_add_right off0 2) (Nat.le_add_right _ _)
    have hoffLeEnd : offJ.toNat ≤ cs.length := hoffJ ▸ hjEq ▸ hkBnd
    have ⟨hCfg, hSp, hNf1, hOffGe, hOffLe⟩ := fast_meta_set16_post ms ms' offJ nFacts
      maxFacts cs.length hmsLen rfl hnfLt hmfLe hoffGe hoffLeEnd (by rw [hms'Eq, hms1])
    exact ⟨⟨hms'Len, hCfg⟩, hSp, hNf1, hnfLt, hOffGe, hOffLe, hFPres, hFholds⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
